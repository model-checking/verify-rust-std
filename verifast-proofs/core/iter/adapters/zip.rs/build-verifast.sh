#!/usr/bin/env bash
set -euo pipefail

# The stock download helper also serves the existing proofs. Give it a private
# destination when bootstrapping so that a patch build never installs over stock.
zip_stock_home() {
    local scratch=$1 stock=${VERIFAST_STOCK_HOME:-${VFTOOLCHAINS:-$HOME/.verifast/toolchains}/verifast-26.10}
    if [[ -d $stock/bin/rust ]]; then realpath -e -- "$stock"; return; fi
    zip_need_network "stock VeriFast 26.10" || return
    mkdir -p -- "$scratch/downloads" "$scratch/stock"
    TMPDIR="$scratch/downloads" VFVERSION=26.10 VFTOOLCHAINS="$scratch/stock" VERIFAST_HOME="$scratch/stock/verifast-26.10" \
        bash "$zip_dir/../../../../setup-verifast-home" >&2 || return
    realpath -e -- "$scratch/stock/verifast-26.10"
}

zip_need_network() {
    if [[ ${CARGO_NET_OFFLINE:-} == true ]]; then
        echo "Offline build requires a local copy of $1" >&2
        return 1
    fi
}

# Keep scratch files, caches and logs outside both read-only inputs.
zip_check_output() {
    local target input
    target=$(realpath -m -- "$1")
    for input in "$HOME/.verifast/toolchains/verifast-26.10" \
        "${VERIFAST_STOCK_HOME:-${VFTOOLCHAINS:-$HOME/.verifast/toolchains}/verifast-26.10}" \
        "$zip_dir/../../../../../../verifast" ${VERIFAST_SRC:+"$VERIFAST_SRC"}; do
        [[ $target/ != "$(realpath -m -- "$input")/"* ]] || { echo "Output overlaps a read-only input: $input" >&2; return 2; }
    done
}

zip_archive() {
    local checkout=$1 revision=$2 url=$3 dest=$4
    mkdir -- "$dest"
    if [[ -z $checkout ]]; then
        zip_need_network "$url at $revision"
        checkout="$dest.git"
        git init --quiet --bare "$checkout"
        git -C "$checkout" fetch --quiet --depth=1 --no-tags "$url" "$revision"
    fi
    git -C "$checkout" archive "$revision" | tar -x -C "$dest"
}

zip_build() (
    local revision=f76012fb518703b1d98e243ac4f487f16877cfcb decoder_rev=2d6606d9b59cd0c88a66729f3f076c10c0c8e0b2
    local zip_dir work name build stock deps source decoder cached decoder_flag exporter_flag component
    zip_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
    work=$(realpath -m -- "${ZIP_VERIFAST_BUILD_ROOT:-${TMPDIR:-/tmp}/ch16-zip-work}")
    name=${1:-verifast-26.10-zip-stage4}
    [[ $# -le 1 && $name =~ ^[[:alnum:]][[:alnum:]._-]*$ ]] || { echo 'Expected one output directory name' >&2; exit 2; }
    zip_check_output "$work"
    zip_check_output "$work/$name"
    source=${VERIFAST_SRC:-}
    if [[ -z $source ]]; then
        cached="$zip_dir/../../../../../../verifast"
        if git -C "$cached" cat-file -e "$revision^{commit}" 2>/dev/null; then source=$cached; fi
    fi
    [[ ! -e $work/$name && ! -L $work/$name ]] || { echo "Output already exists: $work/$name" >&2; exit 1; }
    mkdir -p -- "$work"
    build=$(mktemp -d "$work/build.XXXXXXXX")
    trap 'rm -rf -- "$build"' EXIT
    stock=$(zip_stock_home "$build")
    deps=${VFDEPS_DIR:-/tmp/vfdeps-adf88dc}
    if [[ ! -d $deps ]]; then
        zip_need_network 'vfdeps-adf88dc'
        curl --fail --location --retry 3 --output "$build/vfdeps.txz" https://github.com/verifast/vfdeps/releases/download/25.01/vfdeps-adf88dc-linux.txz
        # SHA256 from setup-build.sh at the pinned VeriFast revision.
        (cd -- "$build" && echo '8d022c93d51a1d13ec1e782d767c60462405f6865d5ee416f82d6234e93ee580  vfdeps.txz' | sha256sum -c)
        tar -xf "$build/vfdeps.txz" -C "$build"
        deps="$build/vfdeps-adf88dc"
    fi
    deps=$(realpath -e -- "$deps")
    [[ -x $deps/bin/dune && -x $deps/bin/capnp ]] || { echo "Incomplete vfdeps: $deps" >&2; exit 1; }
    decoder=${CAPNPC_OCAML_DECODER_SRC:-}
    if [[ -z $decoder ]]; then
        for cached in "${CARGO_HOME:-$HOME/.cargo}"/git/checkouts/capnpc-ocaml-decoder-*/2d6606d*; do
            if git -C "$cached" cat-file -e "$decoder_rev^{commit}" 2>/dev/null; then decoder=$cached; break; fi
        done
    fi
    zip_archive "$source" "$revision" https://github.com/verifast/verifast.git "$build/src"
    zip_archive "$decoder" "$decoder_rev" https://github.com/btj/capnpc-ocaml-decoder.git "$build/decoder"
    cd -- "$build/src"
    export GIT_CEILING_DIRECTORIES="$build"
    git apply --check "$zip_dir/verifast-patches/minimal.patch"
    git apply "$zip_dir/verifast-patches/minimal.patch"

    export RUSTUP_TOOLCHAIN=nightly-2026-09-25
    if ! rustup run "$RUSTUP_TOOLCHAIN" rustc --version; then
        zip_need_network "$RUSTUP_TOOLCHAIN"
        rustup toolchain install "$RUSTUP_TOOLCHAIN" --profile minimal
    fi
    for component in rustc-dev llvm-tools; do
        if ! rustup component list --installed --toolchain "$RUSTUP_TOOLCHAIN" | grep -E "^$component(-|$)" >/dev/null; then
            zip_need_network "$component for $RUSTUP_TOOLCHAIN"
            rustup component add "$component" --toolchain "$RUSTUP_TOOLCHAIN"
        fi
    done
    unset OCAMLFIND_TOOLCHAIN OCAMLFIND_CONF OPAM_SWITCH_PREFIX OCAMLPARAM DUNE_WORKSPACE DUNE_BUILD_DIR CARGO_BUILD_TARGET
    export CARGO_TARGET_DIR="$build/cargo" PATH="$build/cargo/release:$deps/bin:$PATH"
    export OCAMLLIB="$deps/lib/ocaml" OCAMLPATH="$deps/lib/ocaml" CAML_LD_LIBRARY_PATH="$deps/lib/ocaml/stublibs"
    export CAPNP_INC_DIR="$deps/include" CAPNP_INCLUDE="$deps/include" Z3_DLL_DIR="$deps/lib"
    export LIBRARY_PATH="$deps/lib${LIBRARY_PATH:+:$LIBRARY_PATH}" OCAMLOPT_CCLIB_FLAGS='-Wl,-rpath=$ORIGIN'
    export LD_LIBRARY_PATH="$deps/lib:$(rustc --print sysroot)/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
    decoder_flag=--frozen
    if [[ ${CARGO_NET_OFFLINE:-} != true ]] && ! cargo metadata --frozen --format-version 1 --manifest-path "$build/decoder/Cargo.toml" >/dev/null 2>&1; then
        decoder_flag=--locked
    fi
    cargo build "$decoder_flag" --release --manifest-path "$build/decoder/Cargo.toml"
    local exporter=src/rust_frontend/vf_mir_exporter/Cargo.toml
    exporter_flag=--frozen
    if [[ ${CARGO_NET_OFFLINE:-} != true ]] && ! cargo metadata --frozen --format-version 1 --manifest-path "$exporter" >/dev/null 2>&1; then
        exporter_flag=--locked
    fi
    cargo build "$exporter_flag" --release --manifest-path "$exporter"
    (cd src && dune build vfconsole/vfconsole.exe refinement_checker/main.exe)
    mkdir "$build/pkg"
    cp -a -- "$stock/bin" "$build/pkg/bin"
    install -m 755 src/_build/default/vfconsole/vfconsole.exe "$build/pkg/bin/verifast"
    install -m 755 src/_build/default/refinement_checker/main.exe "$build/pkg/bin/refinement-checker"
    install -m 755 "$CARGO_TARGET_DIR/release/vf_mir_exporter" "$build/pkg/bin/vf-rust-mir-exporter"
    diff -qr "$stock/bin/rust" "$build/pkg/bin/rust"
    mv -T -- "$build/pkg" "$work/$name"
    printf '%s\n' "$work/$name"
)

if [[ ${BASH_SOURCE[0]} == "$0" ]]; then zip_build "$@"; fi
