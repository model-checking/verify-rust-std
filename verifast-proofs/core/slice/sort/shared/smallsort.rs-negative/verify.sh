#!/bin/bash
set -euo pipefail

export VFVERSION=26.10

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
SRC_DIR="$(cd "$SCRIPT_DIR/../smallsort.rs" && pwd)"
WORKDIR="$(mktemp -d)"
trap 'rm -rf "$WORKDIR"' EXIT

# Copy the verified proof directory (resolving symlinks into self-contained files in temp copy)
cp -RL "$SRC_DIR" "$WORKDIR/smallsort.rs"
cd "$WORKDIR/smallsort.rs"

VF_BASE=(verifast -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume -allow_dead_code -extern_spec std=std_extra.rsspec)
RC_BASE=(refinement-checker --rustc-args "--edition 2024")

find_fn_line() {
  local pattern="$1"
  local file="$2"
  grep -n -m 1 "$pattern" "$file" | cut -d: -f1
}

# 0. Positive control FIRST: unmutated copy MUST pass refinement-checker AND all focused VeriFast checks.
echo "=== [POSITIVE CONTROL] Unmutated proof MUST pass ==="
"${RC_BASE[@]}" with-directives/lib.rs verified/default_impls/lib.rs > /dev/null
for fn_pat in \
  "^unsafe fn swap_if_less<" \
  "^pub unsafe fn sort4_stable<" \
  "^fn small_sort_general_with_scratch<" \
  "^unsafe fn insert_tail<" \
  "^unsafe fn merge_up<" \
  "^fn sort9_optimal<" \
  "^fn small_sort_network<"; do
  L="$(find_fn_line "$fn_pat" verified/default_impls/smallsort.rs)"
  test -n "$L"
  "${VF_BASE[@]}" -focus "verified/default_impls/smallsort.rs:$L" verified/default_impls/lib.rs > /dev/null
done
echo "POSITIVE CONTROL PASSED"

# Helper: run one 1-line mutant and assert rejection by BOTH VeriFast (verification error, not compile error/timeout)
# AND refinement-checker.
run_mutant() {
  local name="$1"
  local fn_pat="$2"
  local py_patch="$3"
  local mdir="$WORKDIR/mut_${name}"

  echo "=== [MUTANT: $name] ==="
  cp -R "$WORKDIR/smallsort.rs" "$mdir"
  python3 - "$mdir/verified/default_impls/smallsort.rs" "$py_patch" <<'PYEOF'
import sys
path, spec = sys.argv[1], sys.argv[2]
old, new = spec.split("===>", 1)
with open(path, "r") as f:
    src = f.read()
assert old in src, f"Pattern not found in {path}: {old!r}"
mut = src.replace(old, new, 1)
assert mut != src
with open(path, "w") as f:
    f.write(mut)
PYEOF

  pushd "$mdir" > /dev/null
  local L
  L="$(find_fn_line "$fn_pat" verified/default_impls/smallsort.rs)"
  test -n "$L"

  # Must fail VeriFast with a genuine proof/safety error (not exit 124 timeout, not rustc compilation failure).
  local vf_log="$WORKDIR/vf_${name}.log"
  local vf_rc=0
  timeout 60 "${VF_BASE[@]}" -focus "verified/default_impls/smallsort.rs:$L" verified/default_impls/lib.rs > "$vf_log" 2>&1 || vf_rc=$?
  if [[ "$vf_rc" -eq 0 ]]; then
    echo "FAIL: Mutant '$name' unexpectedly PASSED VeriFast!"
    exit 1
  fi
  if [[ "$vf_rc" -eq 124 ]]; then
    echo "FAIL: Mutant '$name' TIMED OUT in VeriFast instead of failing cleanly!"
    exit 1
  fi
  if grep -q "error\[E" "$vf_log"; then
    echo "FAIL: Mutant '$name' failed rustc compilation instead of VeriFast verification:"
    grep -n "error\[E" "$vf_log" | head -n 5
    exit 1
  fi
  if ! grep -q "error:" "$vf_log"; then
    echo "FAIL: Mutant '$name' produced no VeriFast error message:"
    tail -n 20 "$vf_log"
    exit 1
  fi
  echo "  VeriFast rejected '$name': $(grep -m1 'error:' "$vf_log")"

  # Must also fail refinement-checker against with-directives/lib.rs.
  local rc_log="$WORKDIR/rc_${name}.log"
  local rc_rc=0
  "${RC_BASE[@]}" with-directives/lib.rs verified/default_impls/lib.rs > "$rc_log" 2>&1 || rc_rc=$?
  if [[ "$rc_rc" -eq 0 ]]; then
    echo "FAIL: Mutant '$name' unexpectedly PASSED refinement-checker!"
    exit 1
  fi
  echo "  refinement-checker rejected '$name' (exit $rc_rc)"
  popd > /dev/null
}

# 5 genuine UB / memory-safety mutants + 3 genuine sorting-correctness mutants:
run_mutant "ub_swap_if_less_oob" \
  "^unsafe fn swap_if_less<" \
  "let v_a = v_base.add(a_pos);===>let v_a = v_base.add(a_pos + 1);"

run_mutant "correctness_swap_if_less_inverted" \
  "^unsafe fn swap_if_less<" \
  "let should_swap = call_is_less__VeriFast_wrapper(is_less, &*v_b, &*v_a);===>let should_swap = !call_is_less__VeriFast_wrapper(is_less, &*v_b, &*v_a);"

run_mutant "ub_sort4_stable_oob" \
  "^pub unsafe fn sort4_stable<" \
  "let c2 = call_is_less__VeriFast_wrapper(is_less, &*v_base.add(3), &*v_base.add(2));===>let c2 = call_is_less__VeriFast_wrapper(is_less, &*v_base.add(4), &*v_base.add(2));"

run_mutant "ub_general_undersized_scratch" \
  "^fn small_sort_general_with_scratch<" \
  "if scratch.len() < unsafe { add_16_checked__VeriFast_wrapper(len) } {===>if scratch.len() < len {"

run_mutant "ub_insert_tail_underflow" \
  "^unsafe fn insert_tail<" \
  "sift = sift.sub(1);===>sift = sift.sub(2);"

run_mutant "correctness_merge_up_flipped_cmp" \
  "^unsafe fn merge_up<" \
  "let is_l = !call_is_less_freeze__VeriFast_wrapper(is_less, &*right_src, &*left_src);===>let is_l = call_is_less_freeze__VeriFast_wrapper(is_less, &*right_src, &*left_src);"

run_mutant "correctness_sort9_dropped_gate" \
  "^fn sort9_optimal<" \
  "swap_if_less(v_base, 3, 4, is_less);===>swap_if_less(v_base, 3, 3, is_less);"

run_mutant "ub_network_stack_overflow" \
  "^fn small_sort_network<" \
  "if len > SMALL_SORT_NETWORK_SCRATCH_LEN {===>if len > SMALL_SORT_NETWORK_SCRATCH_LEN + 1 {"

# Ensure original/smallsort.rs still matches library/.
diff "$SRC_DIR/original/smallsort.rs" "$SRC_DIR/../../../../../../library/core/src/slice/sort/shared/smallsort.rs"

echo "ALL 8 NEGATIVE MUTANTS + POSITIVE CONTROL VERIFIED!"
