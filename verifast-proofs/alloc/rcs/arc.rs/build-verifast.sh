#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
proof_dir=$PWD
cache=${VF_ARC_CACHE:-${RUNNER_TEMP:-$(cd ../../../.. && pwd -P)/library/target}/vf_verifast_arc}
mkdir -p "$cache"
exec 9>"$cache/build.lock"
flock 9
work=$(mktemp -d "$cache/.build.XXXXXXXX")
source_dir=$(mktemp -d /tmp/vf-arc-source.XXXXXXXX)
deps_tmp=
cleanup() {
    rm -rf -- "$work" "$source_dir"
    if [[ -n $deps_tmp ]]; then rm -rf -- "$deps_tmp"; fi
}
trap cleanup EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM

source_hash=d8ac9f2f744216460c440560e2b23de81d57fcdf5384689e4983adca0fadc37a
deps_hash=8d022c93d51a1d13ec1e782d767c60462405f6865d5ee416f82d6234e93ee580
decoder_rev=2d6606d9b59cd0c88a66729f3f076c10c0c8e0b2
decoder_hash=29c8025b7fbf96213db5a07fef707e214a4f7547b84a89faf9816cd0ad117b59
export RUSTUP_TOOLCHAIN=nightly-2026-09-25

ensure_exporter_toolchain() {
    if ! rustup run "$RUSTUP_TOOLCHAIN" rustc --version >/dev/null 2>&1; then
        rustup toolchain install "$RUSTUP_TOOLCHAIN" --profile minimal >&2
    fi
    local installed component
    installed=$(rustup component list --toolchain "$RUSTUP_TOOLCHAIN" --installed)
    for component in rustc-dev rust-src llvm-tools-preview; do
        if ! grep -Eq "^${component%-preview}(-|$)" <<< "$installed"; then
            rustup component add --toolchain "$RUSTUP_TOOLCHAIN" "$component" >&2
        fi
    done
}

check_hash() {
    local actual
    read -r actual _ < <(sha256sum -- "$1")
    [[ $actual == "$2" ]] || { echo "Wrong SHA-256 for $1" >&2; return 1; }
}

download() {
    if [[ ! -f $1 ]]; then
        curl --fail --location --silent --show-error --retry 3 --proto '=https' "$2" -o "$work/download"
        check_hash "$work/download" "$3"
        mv -- "$work/download" "$1"
    fi
    check_hash "$1" "$3"
}

ensure_exporter_toolchain
if [[ -n ${VF_ARC_SOURCE_ARCHIVE:-} ]]; then
    archive=$(realpath -- "$VF_ARC_SOURCE_ARCHIVE")
    check_hash "$archive" "$source_hash"
else
    archive=$cache/verifast-26.10.tar.gz
    download "$archive" https://codeload.github.com/verifast/verifast/tar.gz/refs/tags/26.10 "$source_hash"
fi
# The prebuilt OCaml tools inside vfdeps-adf88dc hardcode `/tmp/vfdeps-adf88dc`.
deps=${VF_ARC_DEPS:-/tmp/vfdeps-adf88dc}
if [[ ! -x $deps/bin/dune && -z ${VF_ARC_DEPS:-} ]]; then
    exec 8>>"$deps.lock"
    flock 8
    if [[ ! -x $deps/bin/dune ]]; then
        download "$cache/vfdeps.txz" https://github.com/verifast/vfdeps/releases/download/25.01/vfdeps-adf88dc-linux.txz "$deps_hash"
        deps_tmp=$(mktemp -d /tmp/vf-arc-vfdeps.XXXXXXXX)
        tar -xpf "$cache/vfdeps.txz" -C "$deps_tmp"
        mv -T "$deps_tmp/vfdeps-adf88dc" "$deps"
    fi
    flock -u 8
fi
deps=$(cd "$deps" && pwd -P)
export PATH="$deps/bin:$PATH" OCAMLPATH="$deps/lib/ocaml" OCAMLLIB="$deps/lib/ocaml"
export CAPNP_INC_DIR="$deps/include" CAPNP_INCLUDE="$deps/include" Z3_DLL_DIR="$deps/lib"
export LD_LIBRARY_PATH="$deps/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export OCAMLOPT_CCLIB_FLAGS='-Wl,-rpath,$ORIGIN'
export DUNE_CACHE=disabled CARGO_INCREMENTAL=0
jobs=${VF_ARC_JOBS:-2}
decoder=${VF_ARC_DECODER:-$cache/decoder-$decoder_rev/bin/capnpc-ocaml-decoder}
if [[ ! -x $decoder && -z ${VF_ARC_DECODER:-} ]]; then
    decoder_archive=$cache/capnpc-ocaml-decoder-$decoder_rev.tar.gz
    download "$decoder_archive" "https://codeload.github.com/btj/capnpc-ocaml-decoder/tar.gz/$decoder_rev" "$decoder_hash"
    mkdir "$source_dir/decoder-src" "$work/decoder-install"
    tar -xzf "$decoder_archive" --strip-components=1 -C "$source_dir/decoder-src"
    cargo build --release --locked -j "$jobs" --manifest-path "$source_dir/decoder-src/Cargo.toml" >&2
    mkdir -p "$work/decoder-install/bin"
    install -m 755 "$source_dir/decoder-src/target/release/capnpc-ocaml-decoder" "$work/decoder-install/bin/capnpc-ocaml-decoder"
    rm -rf -- "$cache/decoder-$decoder_rev"
    mv -- "$work/decoder-install" "$cache/decoder-$decoder_rev"
fi
decoder=$(realpath -- "$decoder")
patches=("$proof_dir"/patches/verifast-26.10/*.patch)
key=$({
    printf '%s\n' "$source_hash"
    rustc -vV
    sha256sum -- "$decoder" "$deps/bin/dune" "$deps/bin/ocamlopt.opt" "$deps/bin/capnp" \
        "$deps/lib/libz3.so" "$proof_dir/build-verifast.sh" "${patches[@]}" | awk '{print $1}'
} | sha256sum | cut -d' ' -f1)
if [[ -d $cache/$key/bin ]]; then
    printf '%s\n' "$cache/$key/bin"
    exit 0
fi

mkdir "$work/tools"
ln -s "$decoder" "$work/tools/capnpc-ocaml-decoder"
export PATH="$work/tools:$PATH"
tar -xzf "$archive" -C "$source_dir" --exclude='*.py' verifast-26.10/src
cd "$source_dir/verifast-26.10"
for change in "${patches[@]}"; do
    patch --batch --forward --fuzz=0 -p1 < "$change" >&2
done
(
    cd src
    dune build -j "$jobs" vfconsole/vfconsole.exe refinement_checker/main.exe
) >&2
(
    cd src/rust_frontend/vf_mir_exporter
    export RUSTFLAGS="-C link-arg=-L$(rustc --print sysroot)/lib"
    cargo build --release --locked -j "$jobs"
) >&2
mkdir -p "$work/install/bin"
install -m 755 src/_build/default/vfconsole/vfconsole.exe "$work/install/bin/verifast"
install -m 755 src/_build/default/refinement_checker/main.exe "$work/install/bin/refinement-checker"
install -m 755 src/rust_frontend/vf_mir_exporter/target/release/vf_mir_exporter "$work/install/bin/vf-rust-mir-exporter"
cp -L -- "$deps/lib/libz3.so" "$work/install/bin/"
mv -- "$work/install" "$cache/$key"
printf '%s\n' "$cache/$key/bin"
