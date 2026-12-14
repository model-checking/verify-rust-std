#!/usr/bin/env bash
# CH24 integration-profile runner (19-target stock profile).
# Usage: bash replay-stock.sh <stage_dir> [whole|targets FROM TO|refine|all]
# Pins: VeriFast 26.10 linux release (tarball sha256 5ad2a65997457fd5996a27f93107ef7e52c90c0d12b63b6e67f7acbc73e90efd),
#       rustc nightly-2026-09-25, stock bin/rust/*.rsspec, proof-local alloc-intrinsics.rsspec.
set -uo pipefail
STAGE=${1:?stage dir}; MODE=${2:-all}; HERE=$(cd "$(dirname "$0")" && pwd)
VFHOME=${VFTOOLCHAINS:-$HOME/.verifast/toolchains}/verifast-26.10
VF=$VFHOME/bin/verifast; RC=$VFHOME/bin/refinement-checker
[ -x "$VF" ] || { echo "VeriFast 26.10 not installed (verifast-proofs/setup-verifast-home)"; exit 2; }
cd "$STAGE"
[ -f libsafety.so ] || rustc +nightly-2026-09-25 --edition 2021 --crate-type proc-macro --crate-name safety "$HERE/safety_stub.rs" -o libsafety.so || exit 2
RUSTARGS="--edition=2024 --crate-name=alloc --extern=safety=libsafety.so -Cpanic=abort -Awarnings -Zcrate-attr=feature(register_tool) -Zcrate-attr=register_tool(lint) -Aincomplete_include"
FLAGS="-skip_specless_fns -ignore_unwind_paths -allow_dead_code -allow_assume -extern_spec std=alloc-intrinsics.rsspec"
rc=0
if [ "$MODE" = whole ] || [ "$MODE" = all ]; then
  echo "== whole crate (flags: $FLAGS)"
  "$VF" $FLAGS -rustc_args "$RUSTARGS" verified/lib.rs > whole.log 2>&1; st=$?
  echo "exit=$st  $(tail -1 whole.log)"; [ $st -eq 0 ] || rc=1
fi
if [ "$MODE" = targets ] || [ "$MODE" = all ]; then
  FROM=${3:-1}; TO=${4:-22}
  echo "== per-target: id | body | file:line | exit | result"
  while IFS=$'\t' read -r id file pat name status; do
    [ "$id" -ge "$FROM" ] && [ "$id" -le "$TO" ] || continue
    if [ "$status" != checked ]; then echo "$id | $name | - | - | NOT CHECKED — $status"; continue; fi
    line=$(grep -n -F -- "$pat" "verified/vec/$file" | head -1 | cut -d: -f1)
    [ -n "$line" ] || { echo "$id | $name | NOT FOUND | - | -"; rc=1; continue; }
    "$VF" $FLAGS -rustc_args "$RUSTARGS" -focus "verified/vec/$file:$line" verified/lib.rs > "target_$id.log" 2>&1; st=$?
    out=$(tail -1 "target_$id.log")
    stm=$(echo "$out" | grep -o '([0-9]* statements verified)')
    echo "$id | $name | $file:$line | $st | ${stm:-$out}"
    [ $st -eq 0 ] || rc=1
    case "$out" in "0 errors found (0 statements"*) rc=1;; "0 errors found"*) ;; *) rc=1;; esac
  done < "$HERE/targets.tsv"
fi
if [ "$MODE" = refine ] || [ "$MODE" = all ]; then
  echo "== refinement edge 2: with-directives -> verified (machine-checked, gating)"
  "$RC" --rustc-args "$RUSTARGS" with-directives/lib.rs verified/lib.rs > refine2.log 2>&1; st=$?
  echo "exit=$st  $(tail -1 refine2.log)"; [ $st -eq 0 ] || rc=1
  echo "== refinement edge 1: original -> with-directives (reported; expected to stop at the first audited bridge, see BRIDGES.md)"
  "$RC" --ignore-directives --rustc-args "$RUSTARGS" original/lib.rs with-directives/lib.rs > refine1.log 2>&1; st=$?
  echo "exit=$st  $(grep -m1 -E '^ERROR|No refinement errors' refine1.log | cut -c1-160)"
  echo "== original/ vs repository library (byte identity of the nine staged sources)"
  if [ -n "${LIBRARY:-}" ]; then for f in vec/into_iter.rs vec/spec_extend.rs vec/spec_from_elem.rs vec/spec_from_iter.rs vec/spec_from_iter_nested.rs vec/extract_if.rs vec/mod.rs raw_vec/mod.rs collections/vec_deque/mod.rs; do cmp -s "original/$f" "$LIBRARY/$f" && echo "identical  $f" || { echo "DIFFERS    $f"; rc=1; }; done; else echo "(set LIBRARY=<repo>/library/alloc/src to check)"; fi
fi
exit $rc
