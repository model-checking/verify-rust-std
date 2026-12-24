#!/usr/bin/env bash
# Portable reproduction of the Challenge20 tool profiles. See README.md.
set -euo pipefail
script_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
VF_REPO=https://github.com/tonygair/verifast.git
VF_COMMIT=bce5ba5c5319dce2664406b6dce8f31c27fbe6c2
VF_BASE_TREE=074bca975a397a26091a1d9a0789dcfe763841d0
VF_ENUM_TREE=f4298f53a5e843cffaa4c6d3b0220a6113623f19
VF_PORTS_TREE=ffd62c4732fd163d6b64582d039233d19a8ac1fd
VF_DERIVED_TREE=4cfa42ccef3ded064314fbed4698db2c8d1cc605
VF_PROOFMODES_TREE=ca27a4d9077d6ac012f2962108e0d286e8aa9fa4
VF_ARRAY_TREE=10bc7c6035be54dd71d5ebfe4edfe09371bc4b2f
RUST=nightly-2026-09-25
RUST_MANIFEST=https://static.rust-lang.org/dist/2026-09-25/channel-rust-nightly.toml
RUST_MANIFEST_SHA256=de893791a35cf258434a767d6d9009c261e052b741f420b99be64907014f5a70
RUSTUP_VERSION=1.29.3
RUSTUP_URL=https://static.rust-lang.org/rustup/archive/1.29.3/x86_64-unknown-linux-gnu/rustup-init
RUSTUP_SHA256=b1c8cb14e30889e7e2999e6b69e62d9e9b9ffc0f4df8180564d306d9680e6c55
VFDEPS=vfdeps-adf88dc
VFDEPS_URL=https://github.com/verifast/vfdeps/releases/download/25.01/vfdeps-adf88dc-linux.txz
VFDEPS_SHA256=8d022c93d51a1d13ec1e782d767c60462405f6865d5ee416f82d6234e93ee580
DECODER_REPO=https://github.com/btj/capnpc-ocaml-decoder
DECODER_COMMIT=2d6606d9b59cd0c88a66729f3f076c10c0c8e0b2
step() { printf '== %s\n' "$*"; }
die() { printf 'error: %s\n' "$*" >&2; exit 1; }
usage() { printf 'usage: %s [--profile pinned|ports|derived|proofmodes|array-support] [--source-only] [--source-repo PATH_OR_URL] DIRECTORY\n' "$0" >&2; exit 2; }
sha256_of() { sha256sum < "$1" | cut -d ' ' -f 1; }
check_hash() { local actual; actual=$(sha256_of "$1"); [ "$actual" = "$2" ] || die "$1 has SHA-256 $actual, expected $2"; }
download() {
    if [ -f "$2" ] && [ "$(sha256_of "$2")" = "$3" ]; then return; fi
    curl --fail --silent --show-error --location --proto '=https' --proto-redir '=https' --retry 3 --output "$2.part" "$1"
    check_hash "$2.part" "$3"
    mv "$2.part" "$2"
}
profile=array-support
source_only=false
source_repo=$VF_REPO
while [ "$#" -gt 0 ]; do
    case "$1" in
        --profile) [ "$#" -ge 2 ] || usage; profile=$2; shift 2 ;;
        --source-only) source_only=true; shift ;;
        --source-repo) [ "$#" -ge 2 ] || usage; source_repo=$2; shift 2 ;;
        --) shift; break ;;
        -*) usage ;;
        *) break ;;
    esac
done
[ "$#" = 1 ] || usage
case "$profile" in
    pinned) final_tree=$VF_BASE_TREE ;;
    ports) final_tree=$VF_PORTS_TREE ;;
    derived) final_tree=$VF_DERIVED_TREE ;;
    proofmodes) final_tree=$VF_PROOFMODES_TREE ;;
    array-support) final_tree=$VF_ARRAY_TREE ;;
    *) usage ;;
esac
for command in bash git sha256sum curl tar make gcc; do command -v "$command" >/dev/null || die "missing host prerequisite $command"; done
mkdir -p "$1"
build_dir=$(cd "$1" && pwd)
source_dir=$build_dir/source
build_marker="challenge20-toolchain:$profile:$final_tree:$RUST"
while read -r expected relative; do [ -z "$expected" ] || check_hash "$script_dir/$relative" "$expected"; done < "$script_dir/patches.sha256"
check_source() {
    [ "$(git -C "$source_dir" rev-parse HEAD)" = "$VF_COMMIT" ] || die 'source HEAD changed'
    [ "$(git -C "$source_dir" write-tree)" = "$final_tree" ] || die 'source index tree differs from profile pin'
    git -C "$source_dir" diff --quiet || die 'source worktree differs from checked index'
    while read -r expected relative; do [ -z "$expected" ] || check_hash "$source_dir/$relative" "$expected"; done < "$script_dir/expected-source-$profile.sha256"
}
check_binaries() {
    [ -s "$build_dir/built-binaries.sha256" ] || die 'binary identity manifest missing'
    while read -r expected tool; do
        [ -x "$source_dir/bin/$tool" ] || die "missing executable $tool"
        check_hash "$source_dir/bin/$tool" "$expected"
        [ -x "$build_dir/bin/$tool" ] || die "missing wrapper $tool"
    done < "$build_dir/built-binaries.sha256"
}
if [ -e "$build_dir/finished" ]; then
    [ "$(cat "$build_dir/finished")" = "$build_marker" ] || die 'different completed build; use a new directory'
    check_source; check_binaries
    step "Matching completed profile $profile: $build_dir/bin"; exit 0
fi
if [ -e "$build_dir/source-ready" ]; then
    [ "$(cat "$build_dir/source-ready")" = "$build_marker" ] || die 'different prepared source; use a new directory'
    check_source
else
    [ -z "$(ls -A "$build_dir")" ] || die 'destination is not empty and has no matching prepared source'
    step "Fetching exact source $VF_COMMIT"
    git init --quiet "$source_dir"
    git -C "$source_dir" config core.autocrlf false
    git -C "$source_dir" fetch --quiet --depth 1 -- "$source_repo" "$VF_COMMIT"
    git -C "$source_dir" checkout --quiet --detach FETCH_HEAD
    [ "$(git -C "$source_dir" rev-parse HEAD)" = "$VF_COMMIT" ] || die 'fetched commit differs from pin'
    [ "$(git -C "$source_dir" rev-parse 'HEAD^{tree}')" = "$VF_BASE_TREE" ] || die 'base tree differs from pin'
    apply_stage() {
        step "Applying $1"
        git -C "$source_dir" apply --index --whitespace=nowarn "$script_dir/patches/$1"
        [ "$(git -C "$source_dir" write-tree)" = "$2" ] || die "$1 produced an unexpected tree"
        git -C "$source_dir" diff --quiet || die 'patch worktree/index disagreement'
    }
    if [ "$profile" != pinned ]; then
        apply_stage 10-parameter_free_enum_variance.patch "$VF_ENUM_TREE"
        apply_stage 20-closure_annotation_routing.patch "$VF_PORTS_TREE"
    fi
    if [ "$profile" = derived ] || [ "$profile" = proofmodes ] || [ "$profile" = array-support ]; then
        apply_stage 40-derived-support.patch "$VF_DERIVED_TREE"
    fi
    if [ "$profile" = proofmodes ] || [ "$profile" = array-support ]; then apply_stage 50-contract-proof-modes.patch "$VF_PROOFMODES_TREE"; fi
    if [ "$profile" = array-support ]; then apply_stage 60-array-and-pointer-support.patch "$VF_ARRAY_TREE"; fi
    check_source
    printf '%s\n' "$build_marker" > "$build_dir/source-ready"
fi
if "$source_only"; then step "Source-only validation passed: $profile $final_tree"; exit 0; fi
[ "$(uname -s)-$(uname -m)" = Linux-x86_64 ] || die 'this recipe is validated for Linux x86_64 hosts; proofs target AArch64'
mkdir -p "$build_dir/downloads"
export RUSTUP_HOME=$build_dir/rustup
export CARGO_HOME=$build_dir/cargo
export RUSTUP_TOOLCHAIN=$RUST
export RUSTUP_DIST_SERVER=https://static.rust-lang.org
export RUSTUP_UPDATE_ROOT=https://static.rust-lang.org/rustup
export PATH=$CARGO_HOME/bin:$PATH
step "Bootstrapping task-local rustup $RUSTUP_VERSION"
download "$RUSTUP_URL" "$build_dir/downloads/rustup-init" "$RUSTUP_SHA256"
chmod +x "$build_dir/downloads/rustup-init"
if [ ! -x "$CARGO_HOME/bin/rustup" ]; then
    "$build_dir/downloads/rustup-init" --yes --no-modify-path --default-toolchain none >> "$build_dir/dependencies.log" 2>&1
fi
check_hash "$CARGO_HOME/bin/rustup" "$RUSTUP_SHA256"
"$CARGO_HOME/bin/rustup" --version >> "$build_dir/dependencies.log" 2>&1
step "Installing pinned Rust $RUST and both targets"
download "$RUST_MANIFEST" "$build_dir/downloads/rust-manifest.toml" "$RUST_MANIFEST_SHA256"
"$CARGO_HOME/bin/rustup" toolchain install "$RUST" --no-self-update --profile minimal --component rustc-dev,llvm-tools-preview --target x86_64-unknown-linux-gnu,aarch64-unknown-linux-gnu >> "$build_dir/dependencies.log" 2>&1
step 'Fetching pinned OCaml, Z3 and Capn Proto dependencies'
download "$VFDEPS_URL" "$build_dir/downloads/vfdeps-linux.txz" "$VFDEPS_SHA256"
if [ ! -d "$build_dir/$VFDEPS" ]; then tar -xf "$build_dir/downloads/vfdeps-linux.txz" -C "$build_dir"; fi
deps_dir=$build_dir/$VFDEPS
cat > "$build_dir/findlib.conf" <<CONF
destdir="$deps_dir/lib/ocaml"
path="$deps_dir/lib/ocaml"
ocamlc="ocamlc.opt"
ocamlopt="ocamlopt.opt"
ocamldep="ocamldep.opt"
ocamldoc="ocamldoc.opt"
CONF
cat > "$build_dir/env.sh" <<'ENV'
# Source this file for the task-local build and runtime environment.
_vf_c20_root=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
export RUSTUP_HOME=$_vf_c20_root/rustup
export CARGO_HOME=$_vf_c20_root/cargo
export RUSTUP_TOOLCHAIN=nightly-2026-09-25
export OCAMLFIND_CONF=$_vf_c20_root/findlib.conf
export OCAMLLIB=$_vf_c20_root/vfdeps-adf88dc/lib/ocaml
export OCAMLPATH=$_vf_c20_root/vfdeps-adf88dc/lib/ocaml
export CAPNP_BIN=$_vf_c20_root/vfdeps-adf88dc/bin
export CAPNP_INCLUDE=$_vf_c20_root/vfdeps-adf88dc/include
export CAPNP_LIBS=$_vf_c20_root/vfdeps-adf88dc/lib
export WITHOUT_LABLGTK=yes
export LD_LIBRARY_PATH=$_vf_c20_root/vfdeps-adf88dc/lib
export CARGO_PROFILE_DEV_DEBUG=0
export CARGO_PROFILE_TEST_DEBUG=0
export CARGO_BUILD_JOBS=${CARGO_BUILD_JOBS:-2}
export PATH=$_vf_c20_root/bin:$_vf_c20_root/cargo/bin:$_vf_c20_root/decoder/bin:$_vf_c20_root/vfdeps-adf88dc/bin:$PATH
unset _vf_c20_root
ENV
source "$build_dir/env.sh"
step "Building pinned decoder $DECODER_COMMIT"
cargo install --locked --git "$DECODER_REPO" --rev "$DECODER_COMMIT" --root "$build_dir/decoder" >> "$build_dir/dependencies.log" 2>&1
step 'Fetching exporter dependencies from its pinned Cargo.lock'
cargo fetch --locked --manifest-path "$source_dir/src/rust_frontend/vf_mir_exporter/Cargo.toml" >> "$build_dir/dependencies.log" 2>&1
step 'Building verifier, refinement checker and MIR exporter'
for target in ../bin/verifast ../bin/refinement-checker build-vf-rust-mir-exporter; do
    printf '\nmake -C source/src -j2 %s\n' "$target" >> "$build_dir/build.log"
    make -C "$source_dir/src" -j2 "$target" >> "$build_dir/build.log" 2>&1 || { tail -n 50 "$build_dir/build.log"; die "build failed: $target"; }
done
check_source
mkdir -p "$build_dir/bin"
: > "$build_dir/built-binaries.sha256"
for tool in verifast refinement-checker vf-rust-mir-exporter; do
    [ -x "$source_dir/bin/$tool" ] || die "missing built $tool"
    printf '%s  %s\n' "$(sha256_of "$source_dir/bin/$tool")" "$tool" >> "$build_dir/built-binaries.sha256"
    cat > "$build_dir/bin/$tool" <<'WRAPPER'
#!/usr/bin/env bash
set -euo pipefail
_vf_c20_bin=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
source "$_vf_c20_bin/../env.sh"
exec "$_vf_c20_bin/../source/bin/$(basename "$0")" "$@"
WRAPPER
    chmod +x "$build_dir/bin/$tool"
done
check_binaries
{
    rustc --version --verbose
    cargo --version
    "$deps_dir/bin/ocamlc.opt" -version
    git --version
    make --version
    gcc --version
} > "$build_dir/build-environment.txt"
printf '%s\n' "$build_marker" > "$build_dir/finished"
step "Built profile $profile: $build_dir/bin"
step 'Run verification with --target aarch64-unknown-linux-gnu -C target-feature=-neon -C panic=unwind'
