set -e

export VFVERSION=26.10

# This proof needs VeriFast changes that are not yet in a released VeriFast (see README.md), so it is not yet called from
# check-verifast-proofs.sh. Put the `bin` directory of the VeriFast named in README.md on the PATH.
# TOOLCHAIN is the Rust toolchain that this VeriFast uses.
#
# The proof is for aarch64 without NEON. On another host, run with
#   VFTARGET=aarch64-unknown-linux-gnu bash verify.sh
# after `rustup target add aarch64-unknown-linux-gnu` for that toolchain.
TOOLCHAIN=${TOOLCHAIN:-nightly-2026-09-25}

cd "$(dirname "$0")"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }

# iter.rs uses the attribute `requires` of the crate `safety`. This stand-in does nothing, as the real one without Kani.
rustc "+$TOOLCHAIN" --crate-type proc-macro --out-dir "$TMP" safety-stub/safety.rs
SAFETY=$(ls "$TMP"/libsafety.*)

# original/str/iter.rs is the library's file, unchanged.
diff original/str/iter.rs ../../../../library/core/src/str/iter.rs || stop "original/str/iter.rs differs from library/core/src/str/iter.rs."
echo "ok: original/str/iter.rs is library/core/src/str/iter.rs"

for DEBUG in on off; do
  RUSTC_ARGS="--edition 2024 -C target-feature=-neon -C debug-assertions=$DEBUG --extern safety=$SAFETY${VFTARGET:+ --target $VFTARGET}"
  OUT=$TMP/verifast-$DEBUG

  verifast -verbose 1 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume -wrapping_arithmetic -track_ref_mut verified/lib.rs > "$OUT" 2>&1 || { tail -n 20 "$OUT"; stop "VeriFast refuses the proof (debug assertions $DEBUG)."; }
  grep '^0 errors found' "$OUT" || stop "VeriFast did not report 0 errors (debug assertions $DEBUG)."

  # -skip_specless_fns skips a function without a contract, and lists only some of those. So each of the 16 functions of the
  # challenge has to be among the functions that VeriFast says it verifies.
  N=0
  while IFS= read -r FN; do
    grep -qF "Verifying function 'str::iter::$FN'" "$OUT" || stop "Not verified (debug assertions $DEBUG): $FN"
    N=$((N + 1))
  done <<'EOF'
<str::iter::Chars<'a> as core::iter::Iterator>::next
<str::iter::Chars<'a> as core::iter::Iterator>::advance_by
<str::iter::Chars<'a> as core::iter::DoubleEndedIterator>::next_back
Chars::<'a>::as_str
SplitInternal::<'a, P>::get_end
SplitInternal::<'a, P>::next
SplitInternal::<'a, P>::next_inclusive
SplitInternal::<'a, P>::next_back
SplitInternal::<'a, P>::next_back_inclusive
SplitInternal::<'a, P>::remainder
MatchIndicesInternal::<'a, P>::next
MatchIndicesInternal::<'a, P>::next_back
MatchesInternal::<'a, P>::next
MatchesInternal::<'a, P>::next_back
SplitAsciiWhitespace::<'a>::remainder
<str::iter::Bytes<'_> as core::iter::Iterator>::__iterator_get_unchecked
EOF
  [ "$N" = 16 ] || stop "The list of functions has $N names instead of 16."
  echo "ok: all 16 functions are verified (debug assertions $DEBUG)"

  refinement-checker --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs > "$TMP/refinement" 2>&1 || { tail -n 20 "$TMP/refinement"; stop "verified/ does not refine original/ (debug assertions $DEBUG)."; }
  grep '^No refinement errors found' "$TMP/refinement" || stop "The refinement checker did not report success (debug assertions $DEBUG)."
done

# The only assumed bodies are those of three functions of validations.rs (README.md, "Assumptions").
[ "$(grep -c 'assume_correct' verified/str/validations.rs)" = 3 ] || stop "validations.rs should have three assumed functions."
if grep -n 'assume_correct' verified/lib.rs verified/str/mod.rs verified/str/iter.rs; then stop "An assumed function outside validations.rs."; fi
if grep -nE '(^|[^_[:alnum:]])assume\(' verified/lib.rs verified/str/*.rs; then stop "An assume statement."; fi
echo "ok: three assumed functions, all in validations.rs, and no assume statement"
echo "ALL CHECKS PASSED"
