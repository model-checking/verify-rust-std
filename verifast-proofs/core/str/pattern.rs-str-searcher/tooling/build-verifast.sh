#!/bin/bash
# Build the pinned StrSearcher proof toolchain. See README.md and PROVENANCE.json.
# Adapted from Anthony Gair's PR #827 build-verifast.sh, preserved under upstream/.
set -euo pipefail

script_dir=$(cd "$(dirname "$0")" && pwd)
VF_REPO=https://github.com/verifast/verifast
VF_COMMIT=f76012fb518703b1d98e243ac4f487f16877cfcb
VF_BASE_TREE=d7e55e183ecabfdb0a79cfe600fd0f2419124926
VF_UPSTREAM_PATCHED_TREE=039758d8fd49043f56b9897420372aa285fa2542
VF_A3_TREE=c88e5afaf7ba073ca3d3610ac7829eb5cd40a9c4
VF_CLOSURE_TREE=3d54c4a6550694988904031c94b462db5b028e6b
VF_FINAL_TREE=ab8652c76d298a5274ac7c05b48aa9a458040720
RUST=nightly-2026-09-25
RUST_MANIFEST=https://static.rust-lang.org/dist/2026-09-25/channel-rust-nightly.toml
RUST_MANIFEST_SHA256=de893791a35cf258434a767d6d9009c261e052b741f420b99be64907014f5a70
VFDEPS=vfdeps-adf88dc
VFDEPS_URL=https://github.com/verifast/vfdeps/releases/download/25.01
DECODER_REPO=https://github.com/btj/capnpc-ocaml-decoder
DECODER_COMMIT=2d6606d9b59cd0c88a66729f3f076c10c0c8e0b2
BUILD_MARKER="strsearcher-toolchain:$VF_FINAL_TREE:$RUST"

step() { printf '== %s\n' "$*"; }
die() { printf 'error: %s\n' "$*" >&2; exit 1; }
usage() {
    printf 'usage: %s [--source-only] [--source-repo PATH_OR_URL] DIRECTORY\n' "$0" >&2
    exit 2
}
sha256_of() {
    if command -v sha256sum >/dev/null; then
        sha256sum < "$1"
    else
        shasum -a 256 < "$1"
    fi | cut -d ' ' -f 1
}
check_hash() {
    local actual
    actual=$(sha256_of "$1")
    [ "$actual" = "$2" ] || die "$1 has SHA-256 $actual, expected $2"
}
download() {
    curl --fail --silent --show-error --location --proto '=https' --proto-redir '=https' \
        --retry 3 --output "$2" "$1"
    check_hash "$2" "$3"
}

source_only=false
source_repo=$VF_REPO
while [ "$#" -gt 0 ]; do
    case "$1" in
        --source-only) source_only=true; shift ;;
        --source-repo) [ "$#" -ge 2 ] || usage; source_repo=$2; shift 2 ;;
        --) shift; break ;;
        -*) usage ;;
        *) break ;;
    esac
done
[ "$#" = 1 ] || usage
mkdir -p "$1"
build_dir=$(cd "$1" && pwd)
source_dir=$build_dir/source

# Check the delivered patch bytes before touching the destination's source.
while read -r expected relative; do
    [ -n "$expected" ] || continue
    check_hash "$script_dir/$relative" "$expected"
done < "$script_dir/patches.sha256"

check_final_source() {
    local tree expected relative
    [ "$(git -C "$source_dir" rev-parse HEAD)" = "$VF_COMMIT" ] || die "source HEAD changed"
    tree=$(git -C "$source_dir" write-tree)
    [ "$tree" = "$VF_FINAL_TREE" ] || die "source index tree $tree differs from $VF_FINAL_TREE"
    git -C "$source_dir" diff --quiet || die "source worktree differs from its checked index"
    while read -r expected relative; do
        [ -n "$expected" ] || continue
        check_hash "$source_dir/$relative" "$expected"
    done < "$script_dir/expected-source.sha256"
}

check_finished_binaries() {
    local expected tool
    [ -s "$build_dir/built-binaries.sha256" ] || die "finished build lacks binary identities"
    while read -r expected tool; do
        [ -x "$source_dir/bin/$tool" ] || die "missing executable $tool"
        check_hash "$source_dir/bin/$tool" "$expected"
        [ -x "$build_dir/bin/$tool" ] || die "missing runtime wrapper $tool"
    done < "$build_dir/built-binaries.sha256"
}

if [ -e "$build_dir/finished" ]; then
    [ "$(cat "$build_dir/finished")" = "$BUILD_MARKER" ] || die "destination contains a different completed build; use another directory"
    check_final_source
    check_finished_binaries
    step "Matching completed toolchain: $build_dir/bin"
    exit 0
fi

if [ -e "$build_dir/source-ready" ]; then
    [ "$(cat "$build_dir/source-ready")" = "$VF_FINAL_TREE" ] || die "destination has a different prepared source tree"
    check_final_source
else
    [ -z "$(ls -A "$build_dir")" ] || die "destination is not empty and has no matching prepared source"
    step "Fetching VeriFast release 26.10 commit $VF_COMMIT"
    git init --quiet "$source_dir"
    git -C "$source_dir" config core.autocrlf false
    git -C "$source_dir" fetch --quiet --depth 1 -- "$source_repo" "$VF_COMMIT"
    git -C "$source_dir" checkout --quiet --detach FETCH_HEAD
    [ "$(git -C "$source_dir" rev-parse HEAD)" = "$VF_COMMIT" ] || die "fetched commit differs from the release pin"
    [ "$(git -C "$source_dir" rev-parse 'HEAD^{tree}')" = "$VF_BASE_TREE" ] || die "release tree differs from the pin"

    apply_stage() {
        local patch expected tree
        patch=$1
        expected=$2
        step "Applying $patch"
        git -C "$source_dir" apply --index --whitespace=nowarn "$script_dir/patches/$patch"
        tree=$(git -C "$source_dir" write-tree)
        [ "$tree" = "$expected" ] || die "$patch produced tree $tree, expected $expected"
        git -C "$source_dir" diff --quiet || die "patched worktree differs from its checked index"
    }
    apply_stage 00-verifast-26.10.patch "$VF_UPSTREAM_PATCHED_TREE"
    apply_stage 10-parameter_free_enum_variance.patch "$VF_A3_TREE"
    apply_stage 20-closure_annotation_routing.patch "$VF_CLOSURE_TREE"
    apply_stage 30-slice_iter_contract.patch "$VF_FINAL_TREE"
    check_final_source
    printf '%s\n' "$VF_FINAL_TREE" > "$build_dir/source-ready"
fi

if "$source_only"; then
    step "Source-only validation passed: $VF_FINAL_TREE"
    step "No compiler build or dependency download was performed"
    exit 0
fi

case "$(uname -s)-$(uname -m)" in
    Linux-x86_64)
        VFDEPS_FILE=$VFDEPS-linux.txz
        VFDEPS_SHA256=8d022c93d51a1d13ec1e782d767c60462405f6865d5ee416f82d6234e93ee580
        libpath=LD_LIBRARY_PATH ;;
    Darwin-arm64)
        VFDEPS_FILE=$VFDEPS-macos-aarch64.txz
        VFDEPS_SHA256=8bd48b02aa1887321d28b8490fe5803ea045845324f5d2adf49e72ddb6643bc1
        libpath=DYLD_LIBRARY_PATH
        export MACOSX_DEPLOYMENT_TARGET=14.0 ;;
    *) die "supported build hosts are Linux x86_64 and macOS arm64" ;;
esac

step "Installing pinned Rust toolchain $RUST"
download "$RUST_MANIFEST" "$build_dir/rust-manifest.toml" "$RUST_MANIFEST_SHA256"
rustup toolchain install "$RUST" --no-self-update --profile minimal --component rustc-dev,llvm-tools-preview \
    --target x86_64-unknown-linux-gnu,aarch64-unknown-linux-gnu
export RUSTUP_TOOLCHAIN=$RUST

step "Fetching pinned $VFDEPS_FILE"
download "$VFDEPS_URL/$VFDEPS_FILE" "$build_dir/$VFDEPS_FILE" "$VFDEPS_SHA256"
tar -xjf "$build_dir/$VFDEPS_FILE" -C "$build_dir"
rm "$build_dir/$VFDEPS_FILE"
deps_dir=$build_dir/$VFDEPS
cat > "$build_dir/findlib.conf" <<CONF
destdir="$deps_dir/lib/ocaml"
path="$deps_dir/lib/ocaml"
ocamlc="ocamlc.opt"
ocamlopt="ocamlopt.opt"
ocamldep="ocamldep.opt"
ocamldoc="ocamldoc.opt"
CONF
export OCAMLFIND_CONF=$build_dir/findlib.conf OCAMLLIB=$deps_dir/lib/ocaml OCAMLPATH=$deps_dir/lib/ocaml
export CAPNP_BIN=$deps_dir/bin CAPNP_INCLUDE=$deps_dir/include CAPNP_LIBS=$deps_dir/lib
export WITHOUT_LABLGTK=yes
export "$libpath=$deps_dir/lib"
export PATH=$build_dir/decoder/bin:$deps_dir/bin:$PATH

step "Building pinned capnpc-ocaml-decoder $DECODER_COMMIT"
cargo install --quiet --locked --git "$DECODER_REPO" --rev "$DECODER_COMMIT" --root "$build_dir/decoder"

step "Building the three tool executables"
for target in ../bin/verifast ../bin/refinement-checker build-vf-rust-mir-exporter; do
    make -C "$source_dir/src" "$target" >> "$build_dir/build.log" 2>&1 || {
        tail -n 50 "$build_dir/build.log"
        die "building $target failed"
    }
done
check_final_source

mkdir -p "$build_dir/bin"
: > "$build_dir/built-binaries.sha256"
for tool in verifast refinement-checker vf-rust-mir-exporter; do
    [ -x "$source_dir/bin/$tool" ] || die "build did not produce executable $tool"
    printf '%s  %s\n' "$(sha256_of "$source_dir/bin/$tool")" "$tool" >> "$build_dir/built-binaries.sha256"
    {
        printf '#!/bin/bash\nset -euo pipefail\n'
        printf 'export RUSTUP_TOOLCHAIN=%q\n' "$RUST"
        printf 'export %s=%q\n' "$libpath" "$deps_dir/lib"
        printf 'exec %q "$@"\n' "$source_dir/bin/$tool"
    } > "$build_dir/bin/$tool"
    chmod +x "$build_dir/bin/$tool"
done
check_finished_binaries
printf '%s\n' "$BUILD_MARKER" > "$build_dir/finished"
step "Built verifast, refinement-checker and vf-rust-mir-exporter wrappers in $build_dir/bin"
step "Actual executables and specifications: $source_dir/bin"
