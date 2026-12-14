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
# First run: every function, but not what happens after a panic (-ignore_unwind_paths).
# -wrapping_arithmetic: `len + 16` in small_sort_general_with_scratch can overflow for zero-sized types. So the result is for builds
# without overflow checks; with them, such a sum panics, and this run doesn't cover that.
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

# Second run: without those two options, so with every path after a panic, and without overflow. One function at a time (-focus), because
# the other functions don't pass this run (see README.md). The lemmas are in it too.
panic_run() { # LINE NAME
  verifast -verbose 1 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -allow_dead_code -focus "verified/$F:$1" verified/lib.rs > "$TMP/one" 2>&1 \
    || { tail -n 20 "$TMP/one"; stop "VeriFast refuses $2 with the paths after a panic."; }
  grep -q '^0 errors found' "$TMP/one" || stop "VeriFast did not report 0 errors for $2."
  grep -qF "Verifying function '$2'" "$TMP/one" || stop "Not verified with the paths after a panic: $2"
}
N=0
for FN in swap_if_less sort4_stable merge_up merge_down insert_tail panic_on_ord_violation has_efficient_in_place_swap \
  "<$M::CopyOnDrop<T> as core::ops::Drop>::drop" \
  "<T as $M::StableSmallSortTypeImpl>::small_sort_threshold" "<T as $M::StableSmallSortTypeImpl>::small_sort_threshold#1" \
  "<T as $M::UnstableSmallSortTypeImpl>::small_sort_threshold"; do
  LINE=$(grep -F "Verifying function '$M::$FN'" "$OUT" | head -n 1 | sed -n 's/.*smallsort\.rs(\([0-9]*\),.*/\1/p')
  [ -n "$LINE" ] || stop "No line for $FN"
  panic_run "$LINE" "$M::$FN"
  N=$((N + 1))
done
[ "$N" = 11 ] || stop "11 names expected"
grep -nE '^ *lem ' verified/$F | sed 's/^\([0-9]*\): *lem \([A-Za-z0-9_]*\).*/\1 \2/' > "$TMP/lemmas"
L=0
while read -r LINE FN; do
  panic_run "$LINE" "$M::$FN"
  L=$((L + 1))
done < "$TMP/lemmas"
[ "$L" -gt 0 ] || stop "No lemmas found"
echo "ok: $N functions and $L lemmas are verified with the paths after a panic"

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
