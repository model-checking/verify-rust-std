#!/usr/bin/env bash
# Rebuild the proposed CH24 checker and verify the exact staged targets offline.
set -euo pipefail
umask 077
here=$(cd -- "$(dirname -- "$0")" && pwd)
suite=$(dirname -- "$here")
[[ $# == 2 && $(id -u) != 0 && $(uname -m) == x86_64 ]]
[[ $(awk -F: 'NR>2 {gsub(/[ \t]/, "", $1); print $1}' /proc/net/dev) = lo ]]
inputs=$(realpath -e -- "$1")
mkdir -- "$2"
out=$(realpath -e -- "$2")
src="$inputs/source"
runtime="$inputs/replay_runtime"
deps="$inputs/vfdeps"
rust="$runtime/rustup/toolchains/nightly-2026-09-25-x86_64-unknown-linux-gnu"
export RUSTUP_TOOLCHAIN=nightly-2026-09-25 RUSTUP_HOME="$runtime/rustup" CARGO_HOME="$runtime/cargo"
export RUSTC="$rust/bin/rustc" RUSTC_BOOTSTRAP=1 CARGO_NET_OFFLINE=true CARGO_PROFILE_DEV_DEBUG=0 CARGO_BUILD_JOBS=2
export RUSTUP_AUTO_INSTALL=0 OCAMLRUNPARAM=s=256k,o=50 DUNE_CACHE=disabled
export PATH="$deps/bin:$rust/bin:$PATH" LD_LIBRARY_PATH="$rust/lib:$deps/lib"
export CAPNP_BIN="$deps/bin" CAPNP_INCLUDE="$deps/include" CAPNP_INC_DIR="$deps/include" CAPNP_LIBS="$deps/lib"
unset GH_TOKEN GITHUB_TOKEN GITHUB_PAT RUSTFLAGS CARGO_ENCODED_RUSTFLAGS RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER
unset CAMLRUNPARAM CAML_LD_LIBRARY_PATH CH24_NATIVE_EXPORTER

log() {
    local name=$1
    shift
    printf '== %s ==\n' "$name"
    if ! "$@" > "$out/$name.log" 2>&1; then
        tail -n 40 "$out/$name.log" >&2
        return 1
    fi
}

python3 -B "$here/check-replay.py" preflight "$inputs" "$out"
export CARGO_TARGET_DIR="$out/exporter-target"
log build-exporter "$rust/bin/cargo" build --locked --offline --manifest-path "$src/src/rust_frontend/vf_mir_exporter/Cargo.toml"
export CARGO_TARGET_DIR="$out/decoder-target"
log build-decoder "$rust/bin/cargo" build --locked --offline --manifest-path "$inputs/decoder/Cargo.toml"
export OCAMLLIB="$deps/lib/ocaml" OCAMLPATH="$deps/lib/ocaml" OCAMLFIND_CONF="$out/findlib.conf" Z3_DLL_DIR="$deps/lib"
export PATH="$out/decoder-target/debug:$PATH"
(cd -- "$src/src" && log build-ocaml-checkers dune build -j 1 vfconsole/vfconsole.exe refinement_checker/main.exe)
(cd -- "$src" && sha256sum --check --quiet "$here/SOURCE-PATCHED.sha256")

tool="$out/tool"
mkdir -- "$tool"
cp -R -- "$src/bin/rust" "$tool/rust"
cp -- "$deps/lib/libz3.so" "$tool/libz3.so"
install -m 755 "$src/src/_build/default/vfconsole/vfconsole.exe" "$tool/verifast"
install -m 755 "$src/src/_build/default/refinement_checker/main.exe" "$tool/refinement-checker"
install -m 755 "$out/exporter-target/debug/vf_mir_exporter" "$tool/vf-rust-mir-exporter.native"
python3 -B "$here/check-replay.py" exporter "$inputs" "$out"
chmod +x "$tool/vf-rust-mir-exporter"

stage="$out/stage"
ref="$out/replay-driver"
mkdir -- "$ref"
cp -- "$here/replay_targets.py" "$here/proof_profile.py" "$ref/"
ln -s -- "$runtime" "$ref/replay_runtime"
bash "$suite/prepare-stage.sh" "$stage"
log build-safety-stub "$RUSTC" --crate-type=proc-macro --crate-name=safety "$here/safety_stub.rs" -o "$stage/libsafety.so"
export CH24_MIR_SPOOL_DIR="$out"
pin=$(sha256sum "$tool/verifast" | cut -d' ' -f1)
log replay-strict-targets python3 -I -S -B "$here/replay_backed_targets.py" "$tool/verifast" "$ref" "$stage" "$out/targets" "$pin"
python3 -B "$here/check-replay.py" validate "$inputs" "$out"
