set -e

export VFVERSION=26.10

# This proof needs VeriFast changes that are not yet in a released VeriFast (see README.md), so it is not yet called from
# check-verifast-proofs.sh. Put the `bin` directory of the VeriFast named in README.md on the PATH.
#
# On a host other than aarch64, run with
#   VFTARGET=aarch64-unknown-linux-gnu bash verify.sh
# after `rustup target add aarch64-unknown-linux-gnu` for the toolchain of that VeriFast.

cd "$(dirname "$0")"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }

F=slice/sort/shared/smallsort.rs
cmp original/$F ../../../../../../library/core/src/$F || stop "original/$F is not the library's file."
echo "ok: original/$F is the library's file"

RUSTC_ARGS="--edition 2021${VFTARGET:+ --target $VFTARGET}"
# -wrapping_arithmetic: `len + 16` in small_sort_general_with_scratch can overflow for zero-sized types. So the result is for builds
# without overflow checks; with them, such a sum panics, and paths after a panic aren't covered (-ignore_unwind_paths).
OUT=$TMP/verifast
verifast -verbose 1 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -wrapping_arithmetic verified/lib.rs > "$OUT" 2>&1 \
  || { tail -n 20 "$OUT"; stop "VeriFast refuses the proof."; }
grep '^0 errors found' "$OUT" || stop "VeriFast did not report 0 errors."

# -skip_specless_fns skips a function without a contract. So each of the seven functions of the challenge has to be among the
# functions that VeriFast says it verifies. Each small_sort is checked in both of its impls: the default one and the specialized
# one (#1).
M=slice::sort::shared::smallsort
N=0
for FN in \
  "<T as $M::StableSmallSortTypeImpl>::small_sort" "<T as $M::StableSmallSortTypeImpl>::small_sort#1" \
  "<T as $M::UnstableSmallSortTypeImpl>::small_sort" "<T as $M::UnstableSmallSortTypeImpl>::small_sort#1" \
  "<T as $M::UnstableSmallSortFreezeTypeImpl>::small_sort" "<T as $M::UnstableSmallSortFreezeTypeImpl>::small_sort#1" \
  swap_if_less insertion_sort_shift_left sort4_stable has_efficient_in_place_swap; do
  grep -qF "Verifying function '$M::$FN'" "$OUT" || stop "Not verified: $FN"
  N=$((N + 1))
done
[ "$N" = 10 ] || stop "10 names expected"
echo "ok: the seven functions of the challenge are verified (the three small_sort in both impls)"

# with-directives/ is original/ plus two annotations for VeriFast, `let /*@~mut@*/ v_b_swap_tmp` and `let /*@~mut@*/ tmp`. The
# refinement checker takes them in a step of their own.
refinement-checker --rustc-args "$RUSTC_ARGS" --ignore-directives original/lib.rs with-directives/lib.rs > "$TMP/rc1" 2>&1 \
  || { tail -n 20 "$TMP/rc1"; stop "with-directives/ does not refine original/."; }
grep '^No refinement errors found' "$TMP/rc1" || stop "The refinement checker did not report success (step 1)."
refinement-checker --rustc-args "$RUSTC_ARGS" with-directives/lib.rs verified/lib.rs > "$TMP/rc2" 2>&1 \
  || { tail -n 20 "$TMP/rc2"; stop "verified/ does not refine with-directives/."; }
grep '^No refinement errors found' "$TMP/rc2" || stop "The refinement checker did not report success (step 2)."

# The only assume in verified/ is the library's own call of intrinsics::assume.
[ "$(grep -c 'assume_correct\|assume(' verified/$F)" = 1 ] && [ "$(grep -c 'intrinsics::assume(' verified/$F)" = 1 ] \
  || stop "An assume statement or an assumed function in verified/."
echo "ok: no assume statement and no assumed function body (other than the library's own intrinsics::assume)"
echo "ALL CHECKS PASSED"
