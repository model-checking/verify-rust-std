set -e -x

export VFVERSION=26.10

# This proof needs VeriFast changes that are not yet in a released VeriFast (see README.md), so it is not yet
# called from check-verifast-proofs.sh. Put the `bin` directory of the VeriFast named in README.md on the PATH.
#
# The proof is for aarch64 without NEON. On another host, run with
#   VFTARGET=aarch64-unknown-linux-gnu bash verify.sh
# after `rustup target add aarch64-unknown-linux-gnu` for the VeriFast Rust toolchain.
RUSTC_ARGS="--edition 2021 -C target-feature=-neon${VFTARGET:+ --target $VFTARGET}"

OUT=$(mktemp)
trap 'rm -f "$OUT"' EXIT

verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume -allow_dead_code verified/lib.rs > "$OUT" 2>&1 || { cat "$OUT"; false; }
# A function that loses its contract is skipped without a message, but then fewer statements are verified. If the proof
# changes, update this number and the one in README.md.
grep '^0 errors found (2407 statements verified)' "$OUT" || { cat "$OUT"; false; }

# -skip_specless_fns lists the trait methods it skipped. None of them may belong to a searcher of Challenge 20, except
# the one that prints a CharPredicateSearcher. Only that name is taken out: the same line can have others.
if grep -E 'skipped|UNCHECKED' "$OUT" | sed "s/<str::pattern::CharPredicateSearcher<'_, F> as core::fmt::Debug>::fmt//g" | grep -E 'CharSearcher|MultiCharEqSearcher|CharArraySearcher|CharArrayRefSearcher|CharSliceSearcher|CharPredicateSearcher'; then
  echo "::error::A searcher method of Challenge 20 was skipped."
  false
fi

refinement-checker --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs > "$OUT" 2>&1 || { cat "$OUT"; false; }
grep 'No refinement errors found' "$OUT"

# original/str/pattern.rs is library/core/src/str/pattern.rs except for 8 lines (README.md, "The eight adjusted
# lines"). Undo those and check that nothing else differs.
if ! sed -e 's/iter\.as_str()\.len()/iter.iter.len()/' -e 's/ s\.as_str()\.len()/ s.iter.iter.len()/' original/str/pattern.rs | diff - ../../../../library/core/src/str/pattern.rs; then
  echo "::error title=Please update verifast-proofs/core/str/pattern.rs-char-searchers::original/str/pattern.rs differs from library/core/src/str/pattern.rs in more than the 8 adjusted lines."
  false
fi

# One assumed lemma and one function with an assumed body, both outside Challenge 20 (README.md, "Assumptions").
for d in verified verified-unwind verified-calm; do
  [ "$(cat $d/*.rs $d/str/*.rs | grep -v 'kani::assume' | grep -c 'assume(')" = 1 ]
  [ "$(cat $d/*.rs $d/str/*.rs | grep -c 'assume_correct')" = 1 ]
done

# The refinement checker ignores unwinding, so it does not see a change in what is dropped, or when, if a call panics. So
# also compare the code as text, without the comments: only the lines in the two .expected-diff files may differ
# (README.md, "The code is the library's").
code_diff() { diff <(bash strip-ghost.sh "$1/str/pattern.rs") <(bash strip-ghost.sh "$2/str/pattern.rs") | grep '^[<>]' | diff - "$2.expected-diff"; }
code_diff original verified
code_diff verified verified-unwind

# Panic paths, with debug assertions on (the default) and off.
RUSTC_ARGS="$RUSTC_ARGS -C debug-assertions=on" bash verify-panics.sh
RUSTC_ARGS="$RUSTC_ARGS -C debug-assertions=off" bash verify-panics.sh
