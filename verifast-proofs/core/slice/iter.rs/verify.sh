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

# original/ is the library's iter.rs and iter/macros.rs with the changes listed in README.md ("How original/ differs from the
# library"). These are exactly the differences recorded in original-iter.rs.diff and original-macros.rs.diff.
LIB=../../../../library/core/src/slice
diff $LIB/iter.rs original/slice/iter.rs > "$TMP/d1" || true
cmp -s "$TMP/d1" original-iter.rs.diff || { diff "$TMP/d1" original-iter.rs.diff; stop "original/slice/iter.rs differs from the library in other ways than original-iter.rs.diff."; }
diff $LIB/iter/macros.rs original/slice/iter/macros.rs > "$TMP/d2" || true
cmp -s "$TMP/d2" original-macros.rs.diff || { diff "$TMP/d2" original-macros.rs.diff; stop "original/slice/iter/macros.rs differs from the library in other ways than original-macros.rs.diff."; }
# The second arm of `iterator!` (for IterMut) is the library's arm, the first one, word for word, except its first line (`@mut`)
# and its last (no `;`).
diff <(sed -n '67,504p' original/slice/iter/macros.rs) <(sed -n '508,944p' original/slice/iter/macros.rs) > "$TMP/d3" || true
[ "$(grep -c '^[<>]' "$TMP/d3")" = 3 ] && grep -q '^> *@mut struct \$name:ident' "$TMP/d3" \
  || { cat "$TMP/d3"; stop "The IterMut arm of iterator! in original/ is not a copy of the library's arm."; }
echo "ok: original/ differs from the library only as recorded, and the IterMut arm is the library's"

SPECS="-extern_spec std=proved_ch17.rsspec -extern_spec std=proved_split.rsspec -extern_spec std=iter_len.rsspec"

for DEBUG in on off; do
  RUSTC_ARGS="--edition 2024 -C debug-assertions=$DEBUG -C overflow-checks=$DEBUG${VFTARGET:+ --target $VFTARGET}"
  OUT=$TMP/verifast-$DEBUG

  verifast -verbose 1 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_dead_code -track_ref_mut $SPECS verified/lib.rs > "$OUT" 2>&1 \
    || { tail -n 20 "$OUT"; stop "VeriFast refuses the proof (debug assertions $DEBUG)."; }
  grep '^0 errors found' "$OUT" || stop "VeriFast did not report 0 errors (debug assertions $DEBUG)."

  # -skip_specless_fns skips a function without a contract. So each of the 65 functions has to be among the functions that
  # VeriFast says it verifies.
  N=0
  while IFS= read -r FN; do
    grep -qF "Verifying function 'slice::iter::$FN'" "$OUT" || stop "Not verified (debug assertions $DEBUG): $FN"
    N=$((N + 1))
  done < functions.txt
  [ "$N" = 65 ] || stop "functions.txt has $N names instead of 65."
  echo "ok: the 65 functions are verified (debug assertions $DEBUG)"

  refinement-checker --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs > "$TMP/rc" 2>&1 \
    || { tail -n 20 "$TMP/rc"; stop "verified/ does not refine original/ (debug assertions $DEBUG)."; }
  grep '^No refinement errors found' "$TMP/rc" || stop "The refinement checker did not report success (debug assertions $DEBUG)."
done

# kani::assume is in the library's own Kani harnesses (#[cfg(kani)], not compiled here).
if grep -rnE '(^|[^_[:alnum:]])assume\(|assume_correct' verified | grep -v 'kani::assume('; then stop "An assume statement or an assumed function."; fi
echo "ok: no assume statement and no assumed function body (other than the library's Kani harnesses)"
echo "ALL CHECKS PASSED"
