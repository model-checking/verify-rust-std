#!/usr/bin/env bash
# Execute the exact public #850 gate in a non-root, loopback-only namespace.
set -euo pipefail
if [[ $# != 3 ]]; then
  printf 'Usage: %s <PR850 checkout> <provisioned-public-input-dir> <new-gate-output>\n' "$0" >&2
  exit 2
fi
[[ "$EUID" != 0 ]] || { echo 'Run as non-root inside a network namespace.' >&2; exit 2; }
[[ $(awk -F: 'NR>2 {gsub(/[ \t]/, "", $1); print $1}' /proc/net/dev) == lo ]] || {
  echo 'Network namespace must have loopback only.' >&2; exit 2;
}
here=$(cd -- "$(dirname -- "$0")" && pwd)
checkout=$(realpath -- "$1")
inputs=$(realpath -- "$2")
output=$(realpath -m -- "$3")
[[ ! -e "$output" ]] || { echo 'Refusing existing gate output.' >&2; exit 2; }
case "$output/" in "$checkout/"*|"$inputs/"*) echo 'Gate output must be outside inputs.' >&2; exit 2;; esac
unset GITHUB_TOKEN GH_TOKEN GITHUB_PAT
ci="$checkout/verifast-proofs/core/num/imp/flt2dec/ci/public-source-v6"
python3 -B "$here/check_inputs.py" --checkout "$checkout" --checkout-only
python3 -B "$ci/strict_offline_gate.py" --checkout-root "$checkout" \
  --source-root "$inputs/reconstructed/source" \
  --decoder-source-root "$inputs/logs/decoder_checkout" \
  --compiler-root "$inputs/selected_compiler" \
  --vfdeps-root "$inputs/vfdeps_extract/vfdeps-adf88dc" \
  --cargo-home "$inputs/cargo_home" \
  --cargo-executable "$inputs/rust_install/rustup/toolchains/nightly-2026-09-25-x86_64-unknown-linux-gnu/bin/cargo" \
  --out "$output"
