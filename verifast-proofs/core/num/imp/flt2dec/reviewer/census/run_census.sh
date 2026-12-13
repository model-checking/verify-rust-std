#!/usr/bin/env bash
# Read-only proof input; only verbose logging differs from the selected gate.
set -euo pipefail
if [[ $# != 4 ]]; then
  printf 'Usage: %s <checkout> <selected-compiler> <completed-gate-output> <new-census-output>\n' "$0" >&2
  exit 2
fi
[[ "$EUID" != 0 && $(awk -F: 'NR>2 {gsub(/[ \t]/, "", $1); print $1}' /proc/net/dev) == lo ]] || {
  echo 'Run non-root in a loopback-only network namespace.' >&2; exit 2;
}
unset GH_TOKEN GITHUB_TOKEN GITHUB_PAT CAMLRUNPARAM CAML_LD_LIBRARY_PATH RUSTFLAGS CARGO_ENCODED_RUSTFLAGS RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER
here=$(cd -- "$(dirname -- "$0")" && pwd)
checkout=$(realpath -- "$1")
compiler=$(realpath -- "$2")
gate=$(realpath -- "$3")
out=$(realpath -m -- "$4")
case "$out/" in "$checkout/"*|"$compiler/"*|"$gate/"*) echo 'Census output must be outside inputs' >&2; exit 2;; esac
mkdir -- "$out"
python3 -B "$here/../replay/check_inputs.py" --checkout "$checkout" --compiler "$compiler" --gate "$gate" --output "$out/binding.json"
src="$checkout/verifast-proofs/core/num/imp/flt2dec/verified/lib.rs"
export RUSTUP_TOOLCHAIN=nightly-2026-09-25 RUSTUP_AUTO_INSTALL=0 CARGO_NET_OFFLINE=true
export CARGO_HOME="$compiler/cargo" RUSTUP_HOME="$compiler/rustup"
export LD_LIBRARY_PATH="$compiler/vfdeps-adf88dc/lib" OCAMLRUNPARAM='o=50,v=0x400' PATH="$compiler/cargo/bin:$PATH"
flags='--edition 2024 -C target-feature=-neon --target aarch64-unknown-linux-gnu -C panic=unwind -C debug-assertions=off -C overflow-checks=off'
cd -- "$out"
cmd=("$gate/runtime/verifast" -wrapping_arithmetic -rustc_args "$flags" -allow_dead_code -verbose 1 "$src")
printf '%q ' "${cmd[@]}" > command.txt; printf '\n' >> command.txt
rc=0; timeout --signal=TERM --kill-after=5s 330 "${cmd[@]}" > census.stdout 2> census.stderr || rc=$?
printf '%s\n' "$rc" > census.exit
if [[ "$rc" != 0 ]]; then tail -10 census.stderr >&2; exit "$rc"; fi
python3 -B "$here/check_census.py" --checkout "$checkout" --run "$out" --output "$out/CENSUS.json"
