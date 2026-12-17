set -e -x

export VFVERSION=26.10

# This proof needs VeriFast changes that are not yet in a released VeriFast (see README.md), so it is not yet
# called from check-verifast-proofs.sh. Put the `bin` directory of the VeriFast named in README.md on the PATH.
#
# The proof is for aarch64 without NEON. On another host, run with
#   VFTARGET=aarch64-unknown-linux-gnu bash verify.sh
# after `rustup target add aarch64-unknown-linux-gnu` for the VeriFast Rust toolchain.
# With DEBUG_ASSERTIONS=off, the code is checked as it is compiled without debug assertions.
RUSTC_ARGS="--edition 2021 -C target-feature=-neon${VFTARGET:+ --target $VFTARGET}${DEBUG_ASSERTIONS:+ -C debug-assertions=$DEBUG_ASSERTIONS}"

# The number of verified statements. A function that loses its contract is skipped without a message, but then fewer
# statements are verified. If the proof changes, update these numbers and the ones in README.md.
STATEMENTS=2431
[ "$DEBUG_ASSERTIONS" != off ] || STATEMENTS=2427

HERE=$PWD
OUT=$(mktemp)
WORK=$(mktemp -d)
trap 'rm -rf "$OUT" "$WORK"' EXIT

# Paths after a panic must be checked: VeriFast's option to skip them may not be used, here or in the proof.
if grep -rn 'ignore_unwind[_]paths' verify.sh verified client; then
  echo "::error::Paths after a panic are not checked."
  false
fi

# What each function says about panics. Any change in a clause, in the function it belongs to, or in `may_panic` shows here.
panic_contracts() {
  awk '
    /^[ \t]*(pub )?(default )?(unsafe )?fn / { name = $0; sub(/^[ \t]*/, "", name); sub(/ *\{$/, "", name) }
    /on_unwind_ens/ && !/^[ \t]*\/\/[^@]/ { print FILENAME ": " name; clause = 1 }
    clause { line = $0; sub(/^[ \t]*/, "", line); print "    " line; if (line ~ /;$/) clause = 0 }
    /^(pred never_holds|fix .*may_panic|type_pred_(decl|def).*may_panic)/ { print FILENAME ": " $0 }
  ' verified/lib.rs verified/str/pattern.rs client/after_panic.rs
}
if ! panic_contracts | diff panic-contracts.txt -; then
  echo "::error::What a function says about panics has changed. See panic-contracts.txt."
  false
fi

# VeriFast runs on a copy, to which the client is added (the refinement checker accepts no extra function).
cp -R verified upcast_rule.rsspec "$WORK"
cp client/after_panic.rs "$WORK/verified/after_panic.rs"
echo 'mod after_panic;' >> "$WORK/verified/lib.rs"
cd "$WORK"
verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -allow_assume -allow_dead_code -extern_spec upcast_rule=upcast_rule.rsspec verified/lib.rs > "$OUT" 2>&1 || { cat "$OUT"; false; }
grep "0 errors found ($STATEMENTS statements verified)" "$OUT" || { grep 'errors found' "$OUT"; false; }
# -skip_specless_fns lists the trait methods it skipped. None of them may belong to StrSearcher.
if grep -E 'skipped|UNCHECKED' "$OUT" | grep 'StrSearcher'; then
  echo "::error::A StrSearcher method was skipped."
  false
fi
cd "$HERE"

refinement-checker --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs > "$OUT" 2>&1 || { cat "$OUT"; false; }
grep 'No refinement errors found' "$OUT"

# The refinement checker does not compare what happens while unwinding. So also compare the text of the two crates:
# rustc prints them without the comments of str/pattern.rs, and so without the annotations. text.diff lists every
# difference; README.md explains them. (rustc reports errors about the `safety` crate here, after it has printed.)
text() { rustup run nightly-2026-09-25 rustc $RUSTC_ARGS --crate-type lib -Zunpretty=expanded "$1/lib.rs" 2> /dev/null | sed -n '/^pub mod str {/,$p'; }
text original > "$WORK/original.txt"
text verified > "$WORK/verified.txt"
[ "$(wc -l < "$WORK/original.txt")" -gt 1800 ]
if ! diff -U0 "$WORK/original.txt" "$WORK/verified.txt" | grep '^[-+] ' | diff text.diff -; then
  echo "::error::verified/ differs from original/ in other places than those listed in text.diff."
  false
fi

# original/str/pattern.rs is library/core/src/str/pattern.rs except for 8 lines (README.md, "The eight adjusted
# lines"). Undo those and check that nothing else differs.
if ! sed -e 's/iter\.as_str()\.len()/iter.iter.len()/' -e 's/ s\.as_str()\.len()/ s.iter.iter.len()/' original/str/pattern.rs | diff - ../../../../library/core/src/str/pattern.rs; then
  echo "::error title=Please update verifast-proofs/core/str/pattern.rs-str-searcher::original/str/pattern.rs differs from library/core/src/str/pattern.rs in more than the 8 adjusted lines."
  false
fi

# No assume is left (A3 is now the rule in upcast_rule.rsspec, which must hold exactly one lemma), and no function has an
# assumed body (T1, byteset_create's, is now proved).
[ "$(cat verified/lib.rs verified/str/*.rs client/*.rs | grep -v 'kani::assume' | grep -c 'assume(')" = 0 ]
[ "$(grep -c '^lem ' upcast_rule.rsspec)" = 1 ]
[ "$(cat verified/lib.rs verified/str/*.rs client/*.rs | grep -c 'assume_correct')" = 0 ]
