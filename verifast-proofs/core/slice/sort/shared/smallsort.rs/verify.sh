#!/bin/bash

set -e -x

export VFVERSION=26.10

# Pass 1: all core algorithms, sorting networks, dispatchers, and specialized trait impls.
verifast -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume verified/lib.rs

# Pass 2: overlapping `default` specialization trait impls (verified in a second pass because
# stock VeriFast 26.10 rejects duplicate prototypes across overlapping specialization impls).
verifast -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume verified_default/lib.rs

# Non-vacuity client: proves StrictWeakOrder<i32>(i32_lt) from scratch and exercises public
# contracts with zero `assume` statements.
TMP_CLIENT="$(mktemp -d)"
trap 'rm -rf "$TMP_CLIENT"' EXIT
cp -r verified/* "$TMP_CLIENT/"
cp non_vacuity_client.rs "$TMP_CLIENT/non_vacuity_client.rs"
printf '\npub mod non_vacuity_client;\n' >> "$TMP_CLIENT/lib.rs"
for LINE in 22 27 32 39 75 84 121 150 187 213; do
  verifast -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume -allow_dead_code -focus "$TMP_CLIENT/non_vacuity_client.rs:$LINE" "$TMP_CLIENT/lib.rs"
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
