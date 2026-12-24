#!/bin/bash

set -e -x

export VFVERSION=26.10

# Helper: run VeriFast and assert at least MIN_STMTS statements were verified (never pass silently on 0).
run_vf_checked() {
  local min_stmts="$1"
  shift
  local out
  out="$(verifast "$@" 2>&1)"
  printf '%s\n' "$out"
  local stmts
  stmts="$(printf '%s\n' "$out" | sed -n 's/^0 errors found (\([0-9][0-9]*\) statements verified).*$/\1/p' | tail -n 1)"
  if [ -z "$stmts" ] || [ "$stmts" -lt "$min_stmts" ]; then
    echo "ERROR: VeriFast verified ${stmts:-0} statements (required >= $min_stmts)" >&2
    return 1
  fi
}

# Pass 1: all core algorithms, sorting networks, dispatchers, and specialized trait impls.
run_vf_checked 3000 -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume verified/lib.rs

# Pass 2: overlapping `default` specialization trait impls (verified in a second pass because
# stock VeriFast 26.10 rejects duplicate prototypes across overlapping specialization impls).
run_vf_checked 3000 -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume verified_default/lib.rs

# Non-vacuity client: constructs StrictWeakOrder<i32>(i32_lt) from scratch and exercises public
# contracts with zero `assume` statements. Resolve item line numbers dynamically by name and
# assert every non-empty item actually verifies >= 1 statement (preventing silent 0-statement drift).
TMP_CLIENT="$(mktemp -d)"
trap 'rm -rf "$TMP_CLIENT"' EXIT
cp -r verified/* "$TMP_CLIENT/"
cp non_vacuity_client.rs "$TMP_CLIENT/non_vacuity_client.rs"
printf '\npub mod non_vacuity_client;\n' >> "$TMP_CLIENT/lib.rs"
# Pure empty-body arithmetic lemmas (verified with 0 errors; 0 body statements):
for ITEM in "lem i32_lt_irrefl" "lem i32_lt_trans" "lem i32_lt_neg_trans"; do
  LINE="$(grep -n -F "$ITEM" "$TMP_CLIENT/non_vacuity_client.rs" | head -n 1 | cut -d: -f1)"
  if [ -z "$LINE" ]; then
    echo "ERROR: client lemma not found: $ITEM" >&2
    exit 1
  fi
  run_vf_checked 0 -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume -allow_dead_code -focus "$TMP_CLIENT/non_vacuity_client.rs:$LINE" "$TMP_CLIENT/lib.rs"
done
# Non-empty client functions (each MUST verify >= 1 statement):
CLIENT_ITEMS=(
  "pub fn client_prove_i32_lt_is_strict_weak_order"
  "pub fn client_has_efficient_in_place_swap"
  "pub unsafe fn client_insertion_sort_shift_left_i32"
  "pub fn client_insertion_sort_shift_left_generic"
  "pub unsafe fn client_sort4_stable_i32"
  "pub unsafe fn client_sort4_stable_generic"
  "pub unsafe fn client_trait_preconditions_non_vacuous"
)
for ITEM in "${CLIENT_ITEMS[@]}"; do
  LINE="$(grep -n -F "$ITEM" "$TMP_CLIENT/non_vacuity_client.rs" | head -n 1 | cut -d: -f1)"
  if [ -z "$LINE" ]; then
    echo "ERROR: client item not found: $ITEM" >&2
    exit 1
  fi
  run_vf_checked 1 -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume -allow_dead_code -focus "$TMP_CLIENT/non_vacuity_client.rs:$LINE" "$TMP_CLIENT/lib.rs"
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
