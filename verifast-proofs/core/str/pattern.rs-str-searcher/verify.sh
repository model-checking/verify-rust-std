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

verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume -allow_dead_code -extern_spec upcast_rule=upcast_rule.rsspec verified/lib.rs > "$OUT" 2>&1 || { cat "$OUT"; false; }
# A function that loses its contract is skipped without a message, but then fewer statements are verified. If the proof
# changes, update this number and the one in README.md.
grep '^0 errors found (2285 statements verified)' "$OUT" || { cat "$OUT"; false; }

# -skip_specless_fns lists the trait methods it skipped. None of them may belong to StrSearcher.
if grep -E 'skipped|UNCHECKED' "$OUT" | grep 'StrSearcher'; then
  echo "::error::A StrSearcher method was skipped."
  false
fi

refinement-checker --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs > "$OUT" 2>&1 || { cat "$OUT"; false; }
grep 'No refinement errors found' "$OUT"

# original/str/pattern.rs is library/core/src/str/pattern.rs except for 8 lines (README.md, "The eight adjusted
# lines"). Undo those and check that nothing else differs.
if ! sed -e 's/iter\.as_str()\.len()/iter.iter.len()/' -e 's/ s\.as_str()\.len()/ s.iter.iter.len()/' original/str/pattern.rs | diff - ../../../../library/core/src/str/pattern.rs; then
  echo "::error title=Please update verifast-proofs/core/str/pattern.rs-str-searcher::original/str/pattern.rs differs from library/core/src/str/pattern.rs in more than the 8 adjusted lines."
  false
fi

# No assume is left (A3 is now the rule in upcast_rule.rsspec, which must hold exactly one lemma), and the one function
# with an assumed body (README.md, T1).
[ "$(cat verified/lib.rs verified/str/*.rs | grep -v 'kani::assume' | grep -c 'assume(')" = 0 ]
[ "$(grep -c '^lem ' upcast_rule.rsspec)" = 1 ]
[ "$(cat verified/lib.rs verified/str/*.rs | grep -c 'assume_correct')" = 1 ]
