#!/usr/bin/env bash
set -euo pipefail

patch_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
destination=${1:?Pass a tool installation directory}
mkdir -p -- "$destination"
destination=$(cd -- "$destination" && pwd -P)
build_dir=$(mktemp -d)
vfdeps_link=""
cleanup() {
    if [[ -n "$vfdeps_link" ]]; then
        rm -f -- "$vfdeps_link"
    fi
    rm -rf -- "$build_dir"
}
trap cleanup EXIT

pin=f76012fb518703b1d98e243ac4f487f16877cfcb
nightly=nightly-2026-09-25
jobs=${VERIFAST_BUILD_JOBS:-$(nproc 2>/dev/null || echo 2)}
offline=${VERIFAST_OFFLINE:-0}
source_dir="$build_dir/verifast"
cargo_args=(--locked)
if [[ $offline == 1 ]]; then
    : "${VERIFAST_SOURCE:?Offline build requires a Git checkout containing the pinned VeriFast revision}"
    : "${VERIFAST_DEPS:?Offline build requires the unpacked pinned vfdeps archive}"
    : "${VERIFAST_DECODER_BIN:?Offline build requires the cached capnpc-ocaml-decoder bin directory}"
    cargo_args+=(--offline)
else
    rustup toolchain install "$nightly" --profile minimal \
        --component rustc-dev --component llvm-tools-preview --component rust-src
fi

mkdir "$source_dir"
if [[ -n ${VERIFAST_SOURCE:-} ]]; then
    git -C "$VERIFAST_SOURCE" archive "$pin" | tar -xf - -C "$source_dir"
else
    git clone --quiet --depth 1 --branch 26.10 https://github.com/verifast/verifast.git "$build_dir/checkout"
    test "$(git -C "$build_dir/checkout" rev-parse HEAD)" = "$pin"
    git -C "$build_dir/checkout" archive "$pin" | tar -xf - -C "$source_dir"
fi

# Seed bin/ before applying tool patches. Local installations can use the release
# tree, including distributed assets that are absent from the source archive.
mkdir "$build_dir/bin"
cp -a "$source_dir/bin/." "$build_dir/bin/"
stock_rust=${VERIFAST_STOCK_RUST:-"$HOME/.verifast/toolchains/verifast-26.10/bin/rust"}
if [[ -d $stock_rust ]]; then
    cp -a "$stock_rust/." "$build_dir/bin/rust/"
    diff -r "$stock_rust" "$build_dir/bin/rust"
fi
if [[ -e "$destination/bin/rust" ]]; then
    diff -r "$build_dir/bin/rust" "$destination/bin/rust"
fi

# Work on the archive independently of any parent Git work tree.
export GIT_CEILING_DIRECTORIES="$build_dir"
cd -- "$source_dir"
for patch in "$patch_dir"/[0-9]*.patch; do
    git -c core.whitespace=cr-at-eol apply --check "$patch"
    git -c core.whitespace=cr-at-eol apply "$patch"
done

. ./config.sh
vfdeps_prefix="/tmp/$VFDEPS_NAME"
deps=${VERIFAST_DEPS:-"$vfdeps_prefix"}
if [[ ! -x "$deps/bin/dune" ]]; then
    test "$offline" != 1
    test -z "${VERIFAST_DEPS:-}"
    deps="$build_dir/$VFDEPS_NAME"
    archive="$build_dir/$VFDEPS_NAME-linux.txz"
    curl -fLsS --retry 3 "https://github.com/verifast/vfdeps/releases/download/25.01/$VFDEPS_NAME-linux.txz" -o "$archive"
    printf '8d022c93d51a1d13ec1e782d767c60462405f6865d5ee416f82d6234e93ee580  %s\n' "$archive" |
        sha256sum --check
    tar -xf "$archive" -C "$build_dir"
fi
# The upstream Linux vfdeps archive hardcodes /tmp/$VFDEPS_NAME in OCaml and findlib configs.
if [[ "$deps" != "$vfdeps_prefix" && ! -e "$vfdeps_prefix" && ! -L "$vfdeps_prefix" ]]; then
    ln -s -- "$deps" "$vfdeps_prefix"
    vfdeps_link="$vfdeps_prefix"
    deps="$vfdeps_prefix"
fi

decoder_bin=${VERIFAST_DECODER_BIN:-"$build_dir/decoder/bin"}
if [[ ! -d $decoder_bin ]]; then
    test "$offline" != 1
    test -z "${VERIFAST_DECODER_BIN:-}"
    cargo +"$nightly" install --locked --root "$build_dir/decoder" \
        --git https://github.com/btj/capnpc-ocaml-decoder --rev 2d6606d9b59cd0c88a66729f3f076c10c0c8e0b2
fi
export PATH="$decoder_bin:$deps/bin:$PATH"
export OCAMLLIB="$deps/lib/ocaml"
export OCAMLFIND_CONF="$deps/etc/findlib.conf"
export CAPNP="$deps/bin/capnp"
export CAPNP_INC_DIR="$deps/include" CAPNP_INCLUDE="$deps/include"
export LIBRARY_PATH="$deps/lib${LIBRARY_PATH:+:$LIBRARY_PATH}"
export LD_LIBRARY_PATH="$deps/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"

target_dir=${VERIFAST_CARGO_TARGET_DIR:-"$build_dir/target"}
if [[ -n ${VERIFAST_CARGO_TARGET_DIR:-} ]]; then
    patch_digest=$(sha256sum "$patch_dir"/[0-9]*.patch | cut -d " " -f 1 | sha256sum | cut -d " " -f 1)
    target_dir="$target_dir/$pin-$patch_digest"
fi
(cd src && dune build -j "$jobs" vfconsole/vfconsole.exe refinement_checker/main.exe)
cargo +"$nightly" build "${cargo_args[@]}" --release --jobs "$jobs" --target-dir "$target_dir" \
    --manifest-path src/rust_frontend/vf_mir_exporter/Cargo.toml

install -m 755 src/_build/default/vfconsole/vfconsole.exe "$build_dir/bin/verifast"
install -m 755 src/_build/default/refinement_checker/main.exe "$build_dir/bin/refinement-checker"
install -m 755 "$target_dir/release/vf_mir_exporter" "$build_dir/bin/vf-rust-mir-exporter"
install -m 755 "$deps/lib/libz3.so" "$build_dir/bin/libz3.so"
if [[ -d "$destination/bin" ]]; then
    if [[ ! -d "$destination/bin/rust" ]]; then
        cp -a "$build_dir/bin/rust" "$destination/bin/rust"
    fi
    for artifact in verifast refinement-checker vf-rust-mir-exporter libz3.so; do
        install -m 755 "$build_dir/bin/$artifact" "$destination/bin/$artifact"
    done
else
    mv -- "$build_dir/bin" "$destination/bin"
fi
