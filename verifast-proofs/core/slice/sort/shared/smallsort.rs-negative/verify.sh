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

find_fn_line_after() {
  local after_pat="$1"
  local fn_pat="$2"
  local file="$3"
  python3 - "$file" "$after_pat" "$fn_pat" <<'PYEOF'
import sys
path, after_pat, fn_pat = sys.argv[1], sys.argv[2], sys.argv[3]
lines = open(path).read().splitlines()
seen = False
for idx, line in enumerate(lines, 1):
    if not seen:
        if after_pat in line:
            seen = True
    else:
        if fn_pat in line:
            print(idx)
            sys.exit(0)
sys.exit(1)
PYEOF
}

# 0. Positive control FIRST: unmutated copy MUST pass refinement-checker AND all focused VeriFast checks
#    across BOTH verified/default_impls AND verified/specialized_impls.
echo "=== [POSITIVE CONTROL] Unmutated proof MUST pass ==="
"${RC_BASE[@]}" with-directives/lib.rs verified/default_impls/lib.rs > /dev/null
"${RC_BASE[@]}" with-directives/lib.rs verified/specialized_impls/lib.rs > /dev/null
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
L_SPEC_STABLE="$(find_fn_line_after "impl<T: FreezeMarker> StableSmallSortTypeImpl for T {" "fn small_sort<" verified/specialized_impls/smallsort.rs)"
L_SPEC_UNSTABLE_THR="$(find_fn_line_after "impl<T: FreezeMarker + CopyMarker> UnstableSmallSortFreezeTypeImpl for T {" "fn small_sort_threshold()" verified/specialized_impls/smallsort.rs)"
L_SPEC_UNSTABLE_SORT="$(find_fn_line_after "impl<T: FreezeMarker + CopyMarker> UnstableSmallSortFreezeTypeImpl for T {" "fn small_sort<F>" verified/specialized_impls/smallsort.rs)"
for L in "$L_SPEC_STABLE" "$L_SPEC_UNSTABLE_THR" "$L_SPEC_UNSTABLE_SORT"; do
  test -n "$L"
  "${VF_BASE[@]}" -focus "verified/specialized_impls/smallsort.rs:$L" verified/specialized_impls/lib.rs > /dev/null
done
echo "POSITIVE CONTROL PASSED"

# Helper: run one 1-line mutant on a target crate (`default_impls` or `specialized_impls`)
# and assert rejection by BOTH VeriFast (verification error, not compile error/timeout)
# AND refinement-checker.
run_mutant() {
  local name="$1"
  local crate="$2"
  local after_pat="$3"
  local fn_pat="$4"
  local py_patch="$5"
  local mdir="$WORKDIR/mut_${name}"
  local target_rs="verified/${crate}/smallsort.rs"
  local target_lib="verified/${crate}/lib.rs"

  echo "=== [MUTANT: $name ($crate)] ==="
  cp -R "$WORKDIR/smallsort.rs" "$mdir"
  python3 - "$mdir/$target_rs" "$py_patch" <<'PYEOF'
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
  if [[ -z "$after_pat" ]]; then
    L="$(find_fn_line "$fn_pat" "$target_rs")"
  else
    L="$(find_fn_line_after "$after_pat" "$fn_pat" "$target_rs")"
  fi
  test -n "$L"

  # Must fail VeriFast with a genuine proof/safety error (not exit 124 timeout, not rustc compilation failure).
  local vf_log="$WORKDIR/vf_${name}.log"
  local vf_rc=0
  timeout 60 "${VF_BASE[@]}" -focus "${target_rs}:${L}" "$target_lib" > "$vf_log" 2>&1 || vf_rc=$?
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
  "${RC_BASE[@]}" with-directives/lib.rs "$target_lib" > "$rc_log" 2>&1 || rc_rc=$?
  if [[ "$rc_rc" -eq 0 ]]; then
    echo "FAIL: Mutant '$name' unexpectedly PASSED refinement-checker!"
    exit 1
  fi
  echo "  refinement-checker rejected '$name' (exit $rc_rc)"
  popd > /dev/null
}

# 8 genuine 1-line UB / correctness mutants on verified/default_impls:
run_mutant "ub_swap_if_less_oob" "default_impls" "" \
  "^unsafe fn swap_if_less<" \
  "let v_a = v_base.add(a_pos);===>let v_a = v_base.add(a_pos + 1);"

run_mutant "correctness_swap_if_less_inverted" "default_impls" "" \
  "^unsafe fn swap_if_less<" \
  "let should_swap = call_is_less__VeriFast_wrapper(is_less, &*v_b, &*v_a);===>let should_swap = !call_is_less__VeriFast_wrapper(is_less, &*v_b, &*v_a);"

run_mutant "ub_sort4_stable_oob" "default_impls" "" \
  "^pub unsafe fn sort4_stable<" \
  "let c2 = call_is_less__VeriFast_wrapper(is_less, &*v_base.add(3), &*v_base.add(2));===>let c2 = call_is_less__VeriFast_wrapper(is_less, &*v_base.add(4), &*v_base.add(2));"

run_mutant "ub_general_undersized_scratch" "default_impls" "" \
  "^fn small_sort_general_with_scratch<" \
  "if scratch.len() < unsafe { add_16_checked__VeriFast_wrapper(len) } {===>if scratch.len() < len {"

run_mutant "ub_insert_tail_underflow" "default_impls" "" \
  "^unsafe fn insert_tail<" \
  "sift = sift.sub(1);===>sift = sift.sub(2);"

run_mutant "correctness_merge_up_flipped_cmp" "default_impls" "" \
  "^unsafe fn merge_up<" \
  "let is_l = !call_is_less_freeze__VeriFast_wrapper(is_less, &*right_src, &*left_src);===>let is_l = call_is_less_freeze__VeriFast_wrapper(is_less, &*right_src, &*left_src);"

run_mutant "correctness_sort9_dropped_gate" "default_impls" "" \
  "^fn sort9_optimal<" \
  "swap_if_less(v_base, 3, 4, is_less);===>swap_if_less(v_base, 3, 3, is_less);"

run_mutant "ub_network_stack_overflow" "default_impls" "" \
  "^fn small_sort_network<" \
  "if len > SMALL_SORT_NETWORK_SCRATCH_LEN {===>if len > SMALL_SORT_NETWORK_SCRATCH_LEN + 1 {"

# 3 genuine 1-line correctness mutants on verified/specialized_impls:
run_mutant "spec_stable_skip_sort" "specialized_impls" \
  "impl<T: FreezeMarker> StableSmallSortTypeImpl for T {" \
  "fn small_sort<" \
  "small_sort_general_with_scratch(v, scratch, is_less);===>let _ = (v, scratch, is_less);"

run_mutant "spec_unstable_freeze_wrong_threshold" "specialized_impls" \
  "impl<T: FreezeMarker + CopyMarker> UnstableSmallSortFreezeTypeImpl for T {" \
  "fn small_sort_threshold()" \
  "SMALL_SORT_NETWORK_THRESHOLD===>SMALL_SORT_NETWORK_THRESHOLD + 1"

run_mutant "spec_unstable_freeze_skip_network" "specialized_impls" \
  "impl<T: FreezeMarker + CopyMarker> UnstableSmallSortFreezeTypeImpl for T {" \
  "fn small_sort<F>" \
  "small_sort_network(v, is_less);===>let _ = (v, is_less);"

# Ensure original/smallsort.rs still matches library/.
diff "$SRC_DIR/original/smallsort.rs" "$SRC_DIR/../../../../../../library/core/src/slice/sort/shared/smallsort.rs"

echo "ALL 11 NEGATIVE MUTANTS (8 DEFAULT + 3 SPECIALIZED) + POSITIVE CONTROLS VERIFIED!"
