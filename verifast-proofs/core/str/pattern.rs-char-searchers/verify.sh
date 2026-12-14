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

# The option that skips the paths after a panic may be used in one place only: for the eight functions that verify-panics.sh names.
if [ "$(grep -rn 'ignore_unwind[_]paths' --include='*.sh' --include='*.rs' . | wc -l)" -ne 1 ] || [ "$(grep -cx '    skip_panics=-ignore_unwind[_]paths' verify-panics.sh)" -ne 1 ]; then
  echo "::error::The option that skips the paths after a panic is used where it is not expected."
  false
fi

# What each function promises about panics.
if ! bash panic-contracts.sh verified/str/pattern.rs verified-unwind/str/pattern.rs verified-unwind/client.rs | diff panic-contracts.txt -; then
  echo "::error::What a function promises about panics has changed. See panic-contracts.txt."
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

# One assumed lemma and one function with an assumed body, both outside Challenge 20 (README.md, "Taken on trust").
for d in verified verified-unwind verified-calm; do
  [ "$(cat $d/*.rs $d/str/*.rs | grep -v 'kani::assume' | grep -c 'assume(')" = 1 ]
  [ "$(cat $d/*.rs $d/str/*.rs | grep -c 'assume_correct')" = 1 ]
done

# The refinement checker ignores unwinding, so it does not see a change in what is dropped, or when, if a call panics. So
# also compare the code as text, without the comments: only the lines in the two .expected-diff files may differ
# (README.md, "Panics").
code_diff() { diff <(bash strip-ghost.sh "$1/str/pattern.rs") <(bash strip-ghost.sh "$2/str/pattern.rs") | grep '^[<>]' | diff - "$2.expected-diff"; }
code_diff original verified
code_diff verified verified-unwind

# The VeriFast runs, with debug assertions on (the default) and off. STATEMENTS is for verified/. If the proof changes, update
# these numbers and the ones in README.md.
RUSTC_ARGS="$RUSTC_ARGS -C debug-assertions=on" STATEMENTS=2571 bash verify-panics.sh
RUSTC_ARGS="$RUSTC_ARGS -C debug-assertions=off" STATEMENTS=2567 bash verify-panics.sh
