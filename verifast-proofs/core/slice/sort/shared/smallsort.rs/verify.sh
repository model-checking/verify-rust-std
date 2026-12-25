#!/bin/bash

set -e -x

export VFVERSION=26.10

# Helper: run VeriFast, always print output before returning on error, and assert at least
# MIN_STMTS statements were verified (never pass silently on 0).
run_vf_checked() {
  local min_stmts="$1"
  shift
  local out
  local rc=0
  out="$(verifast "$@" 2>&1)" || rc=$?
  printf '%s\n' "$out"
  if [ "$rc" -ne 0 ]; then
    echo "ERROR: VeriFast exited with status $rc" >&2
    return "$rc"
  fi
  local stmts
  stmts="$(printf '%s\n' "$out" | sed -n 's/^0 errors found (\([0-9][0-9]*\) statements verified).*$/\1/p' | tail -n 1)"
  if [ -z "$stmts" ] || [ "$stmts" -lt "$min_stmts" ]; then
    echo "ERROR: VeriFast verified ${stmts:-0} statements (required >= $min_stmts)" >&2
    return 1
  fi
}

# Helper: find the 1-based line number of a line starting with FN_PREFIX (optionally inside
# the impl block whose header starts with IMPL_PREFIX). Anchored at column 1 so comments cannot
# shadow declarations.
find_item_line() {
  local file="$1"
  local impl_prefix="$2"
  local fn_prefix="$3"
  awk -v imp="$impl_prefix" -v fn="$fn_prefix" '
    BEGIN { in_blk = (imp == ""); found = 0 }
    !in_blk && index($0, imp) == 1 { in_blk = 1; next }
    in_blk && imp != "" && $0 == "}" { in_blk = 0; next }
    in_blk && index($0, fn) == 1 { print NR; found = 1; exit }
    END { if (!found) exit 1 }
  ' "$file"
}

check_focused_target() {
  local lib="$1"
  local file="$2"
  local impl_prefix="$3"
  local fn_prefix="$4"
  local min_stmts="$5"
  local line
  line="$(find_item_line "$file" "$impl_prefix" "$fn_prefix")" || {
    echo "ERROR: target not found in $file: impl='$impl_prefix' fn='$fn_prefix'" >&2
    exit 1
  }
  run_vf_checked "$min_stmts" -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume -allow_dead_code -focus "$file:$line" "$lib"
}

# Ensure the two mathematical library copies never silently drift apart.
if ! diff -u verified/lib.rs verified_default/lib.rs; then
  echo "ERROR: verified/lib.rs and verified_default/lib.rs differ" >&2
  exit 1
fi

# Enforce exact trust-boundary allowlist so no required target can be marked `assume_correct`
# or have an undisclosed `assume(...)` added silently.
check_trust_boundary() {
  local dir="$1"
  local expected_ac="$2"
  local expected_as="$3"
  local ac as bad
  if grep -rn "assume(false)" "$dir" non_vacuity_client.rs; then
    echo "ERROR: assume(false) found in $dir" >&2
    exit 1
  fi
  ac="$(grep -rn "assume_correct" "$dir" | wc -l)"
  if [ "$ac" -ne "$expected_ac" ]; then
    echo "ERROR: $dir has $ac assume_correct entries (expected exactly $expected_ac)" >&2
    exit 1
  fi
  as="$(grep -rn "assume(" "$dir" | grep -v "assume_correct\|intrinsics::assume\|pub unsafe fn assume" | wc -l)"
  if [ "$as" -ne "$expected_as" ]; then
    echo "ERROR: $dir has $as assume(...) entries (expected exactly $expected_as)" >&2
    exit 1
  fi
  # Every assume_correct in smallsort.rs must belong to a *__VeriFast_wrapper shim, never a target.
  bad="$(awk '
    /fn / { last_fn = $0 }
    /assume_correct/ && last_fn !~ /__VeriFast_wrapper/ { print NR ": " last_fn }
  ' "$dir/slice/sort/shared/smallsort.rs")"
  if [ -n "$bad" ]; then
    echo "ERROR: assume_correct on non-wrapper function in $dir/slice/sort/shared/smallsort.rs: $bad" >&2
    exit 1
  fi
}
check_trust_boundary verified 24 13
check_trust_boundary verified_default 24 9

# Enforce exact structural pins on `insert_tail` (guaranteeing `gap_guard` drop is never skipped)
# and on `extend_both_halves__VeriFast_wrapper` (exact body + contract equality with the
# zero-assume verified two-step proof `extend_both_halves_steps__VeriFast_wrapper`).
python3 check_pins.py

# Pass 1: all core algorithms, sorting networks, dispatchers, and specialized trait impls.
run_vf_checked 3000 -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume verified/lib.rs

# Pass 2: overlapping `default` specialization trait impls (verified in a second pass because
# stock VeriFast 26.10 rejects duplicate prototypes across overlapping specialization impls).
run_vf_checked 3000 -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume verified_default/lib.rs

# Per-target non-zero statement enforcement for EVERY required Challenge 8 target across both
# passes (including all 6 trait impls + thresholds), so deleting any target spec fails CI.
PASS1_SS="verified/slice/sort/shared/smallsort.rs"
check_focused_target verified/lib.rs "$PASS1_SS" "impl<T: FreezeMarker> StableSmallSortTypeImpl for T" "    fn small_sort_threshold(" 1
check_focused_target verified/lib.rs "$PASS1_SS" "impl<T: FreezeMarker> StableSmallSortTypeImpl for T" "    fn small_sort<" 1
check_focused_target verified/lib.rs "$PASS1_SS" "impl<T: FreezeMarker> UnstableSmallSortTypeImpl for T" "    fn small_sort_threshold(" 1
check_focused_target verified/lib.rs "$PASS1_SS" "impl<T: FreezeMarker> UnstableSmallSortTypeImpl for T" "    fn small_sort<" 1
check_focused_target verified/lib.rs "$PASS1_SS" "impl<T: FreezeMarker + CopyMarker> UnstableSmallSortFreezeTypeImpl for T" "    fn small_sort_threshold(" 1
check_focused_target verified/lib.rs "$PASS1_SS" "impl<T: FreezeMarker + CopyMarker> UnstableSmallSortFreezeTypeImpl for T" "    fn small_sort<" 1
check_focused_target verified/lib.rs "$PASS1_SS" "" "unsafe fn swap_if_less<" 1
check_focused_target verified/lib.rs "$PASS1_SS" "" "pub fn insertion_sort_shift_left<" 1
check_focused_target verified/lib.rs "$PASS1_SS" "" "pub unsafe fn sort4_stable<" 1
check_focused_target verified/lib.rs "$PASS1_SS" "" "pub(crate) const fn has_efficient_in_place_swap<" 1
check_focused_target verified/lib.rs "$PASS1_SS" "" "unsafe fn extend_both_halves_steps__VeriFast_wrapper<" 1

PASS2_SS="verified_default/slice/sort/shared/smallsort.rs"
check_focused_target verified_default/lib.rs "$PASS2_SS" "impl<T> StableSmallSortTypeImpl for T" "    default fn small_sort_threshold(" 1
check_focused_target verified_default/lib.rs "$PASS2_SS" "impl<T> StableSmallSortTypeImpl for T" "    default fn small_sort<" 1
check_focused_target verified_default/lib.rs "$PASS2_SS" "impl<T> UnstableSmallSortTypeImpl for T" "    default fn small_sort_threshold(" 1
check_focused_target verified_default/lib.rs "$PASS2_SS" "impl<T> UnstableSmallSortTypeImpl for T" "    default fn small_sort<" 1
check_focused_target verified_default/lib.rs "$PASS2_SS" "impl<T: FreezeMarker> UnstableSmallSortFreezeTypeImpl for T" "    default fn small_sort_threshold(" 1
check_focused_target verified_default/lib.rs "$PASS2_SS" "impl<T: FreezeMarker> UnstableSmallSortFreezeTypeImpl for T" "    default fn small_sort<" 1
check_focused_target verified_default/lib.rs "$PASS2_SS" "" "unsafe fn extend_both_halves_steps__VeriFast_wrapper<" 1

# Non-vacuity client: constructs StrictWeakOrder<i32>(i32_lt) from scratch and exercises public
# contracts with zero `assume` statements. Resolve item line numbers dynamically by name (anchored
# at column 1) and assert every non-empty item actually verifies >= 1 statement.
TMP_CLIENT="$(mktemp -d)"
trap 'rm -rf "$TMP_CLIENT"' EXIT
cp -r verified/* "$TMP_CLIENT/"
cp non_vacuity_client.rs "$TMP_CLIENT/non_vacuity_client.rs"
printf '\npub mod non_vacuity_client;\n' >> "$TMP_CLIENT/lib.rs"
# All 10 client checks (3 ordering lemmas + 7 client functions); each MUST verify >= 1 statement:
CLIENT_ITEMS=(
  "lem i32_lt_irrefl"
  "lem i32_lt_trans"
  "lem i32_lt_neg_trans"
  "pub fn client_prove_i32_lt_is_strict_weak_order"
  "pub fn client_has_efficient_in_place_swap"
  "pub unsafe fn client_insertion_sort_shift_left_i32"
  "pub fn client_insertion_sort_shift_left_generic"
  "pub unsafe fn client_sort4_stable_i32"
  "pub unsafe fn client_sort4_stable_generic"
  "pub unsafe fn client_trait_preconditions_non_vacuous"
)
for ITEM in "${CLIENT_ITEMS[@]}"; do
  check_focused_target "$TMP_CLIENT/lib.rs" "$TMP_CLIENT/non_vacuity_client.rs" "" "$ITEM" 1
done

# Refinement checks: original -> with-directives -> verified (Pass 1) and verified_default (Pass 2).
refinement-checker --rustc-args "--edition 2024" --ignore-directives original/lib.rs with-directives/lib.rs > /dev/null
refinement-checker --rustc-args "--edition 2024" with-directives/lib.rs verified/lib.rs > /dev/null
refinement-checker --rustc-args "--edition 2024" with-directives/lib.rs verified_default/lib.rs > /dev/null

# Ensure original/ copy stays byte-identical to library/core/src/slice/sort/shared/smallsort.rs.
if ! diff original/slice/sort/shared/smallsort.rs ../../../../../../library/core/src/slice/sort/shared/smallsort.rs; then
  echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
  false
fi
