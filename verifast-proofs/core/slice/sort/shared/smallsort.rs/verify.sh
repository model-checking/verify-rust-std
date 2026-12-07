#!/bin/bash
set -e -x

export VFVERSION=26.10

# Guardrail: forbid `assume(false)` anywhere in the proof artifacts.
if grep -rn "assume(false)" sort_theory.rs std_extra.rsspec verified/default_impls/ verified/specialized_impls/; then
  echo "ERROR: assume(false) is forbidden in smallsort proofs"
  false
fi

# 1. Verify all helper functions and the 3 default trait impls (arbitrary slice length,
#    memory safety + permutation/sortedness contracts, zero -ignore_ref_creation).
verifast -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume \
  -extern_spec std=std_extra.rsspec verified/default_impls/lib.rs

# 2. Verify all helper functions and the 3 specialized trait impls (FreezeMarker / CopyMarker).
verifast -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume \
  -extern_spec std=std_extra.rsspec verified/specialized_impls/lib.rs

# 3. Refinement check: with-directives refines both verified crates.
refinement-checker --rustc-args "--edition 2024" with-directives/lib.rs verified/default_impls/lib.rs > /dev/null
refinement-checker --rustc-args "--edition 2024" with-directives/lib.rs verified/specialized_impls/lib.rs > /dev/null

# 4. Audit with-directives/smallsort.rs against original/smallsort.rs via exact pinned patch.
TMP_PATCH="$(mktemp)"
trap 'rm -f "$TMP_PATCH"' EXIT
DIFF_RC=0
diff -u --label original/smallsort.rs --label with-directives/smallsort.rs \
  original/smallsort.rs with-directives/smallsort.rs > "$TMP_PATCH" || DIFF_RC=$?
test "$DIFF_RC" -eq 1
diff -u "$TMP_PATCH" with-directives.patch

# 5. Ensure original/smallsort.rs matches library/core/src/slice/sort/shared/smallsort.rs byte-for-byte.
if ! diff original/smallsort.rs ../../../../../../library/core/src/slice/sort/shared/smallsort.rs; then
  echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
  false
fi
