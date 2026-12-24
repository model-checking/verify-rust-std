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
STATEMENTS=2558
[ "$DEBUG_ASSERTIONS" != off ] || STATEMENTS=2537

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
    /^[ \t]*(pub )?(default )?(const )?(unsafe )?fn / { name = $0; sub(/^[ \t]*/, "", name); sub(/ *\{$/, "", name) }
    /on_unwind_ens/ && !/^[ \t]*\/\/[^@]/ { print FILENAME ": " name; clause = 1 }
    clause { line = $0; sub(/^[ \t]*/, "", line); print "    " line; if (line ~ /;$/) clause = 0 }
    /^(pred never_holds|fix .*may_panic|type_pred_(decl|def).*may_panic)/ { print FILENAME ": " $0 }
  ' verified/lib.rs verified/str/pattern.rs client/after_panic.rs client/library_bodies.rs
}
if ! panic_contracts | diff panic-contracts.txt -; then
  echo "::error::What a function says about panics has changed. See panic-contracts.txt."
  false
fi

# client/library_bodies.rs proves three contracts of VeriFast's library (floor_char_boundary, ceil_char_boundary and
# char::len_utf8) from core's own code. Check that its bodies are core's, and its contracts are the library's, line for line.
# body FILE START [OPEN]: the lines after the line START, or after the line OPEN that follows it, up to the line that closes
# the function, without VeriFast's annotations (lines that start with //@, and /*@ ... @*/ blocks).
body() {
  awk -v start="$2" -v open="$3" '
    !on && $0 == start { on = 1; waiting = (open != ""); last = start; sub(/[^ ].*$/, "}", last); next }
    on && waiting { if ($0 == open) waiting = 0; next }
    on && $0 == last { exit }
    on && /^[ \t]*\/\*@/ { ghost = 1 }
    on && ghost { if ($0 ~ /@\*\/[ \t]*$/) ghost = 0; next }
    on && /^[ \t]*\/\/@/ { next }
    on { print }
  ' "$1"
}
# contract FILE START: the contract after the line START, without leading spaces, up to its on_unwind_ens clause.
contract() {
  awk -v start="$2" '
    { line = $0; sub(/^[ \t]*/, "", line) }
    !on && line == start { on = 1; next }
    on { print line; if (line ~ /^\/\/@ on_unwind_ens /) exit }
  ' "$1"
}
LIB=../../../../library/core/src
VFBIN=$(dirname "$(command -v verifast)")
LIBSPEC=$VFBIN/rust/std/lib.rsspec
[ -f "$LIBSPEC" ] || LIBSPEC=$VFBIN/../source/bin/rust/std/lib.rsspec
same() { # WHAT TEXT1 TEXT2
  [ -n "$2" ] && [ "$2" = "$3" ] || { echo "::error::client/library_bodies.rs: $1 differs."; diff <(echo "$2") <(echo "$3"); false; }
}
same "the body of floor_char_boundary" "$(body $LIB/str/mod.rs '    pub const fn floor_char_boundary(&self, index: usize) -> usize {')" \
  "$(body client/library_bodies.rs '    unsafe fn floor_char_boundary(&self, index: usize) -> usize' '    {')"
same "the body of ceil_char_boundary" "$(body $LIB/str/mod.rs '    pub const fn ceil_char_boundary(&self, index: usize) -> usize {')" \
  "$(body client/library_bodies.rs '    unsafe fn ceil_char_boundary(&self, index: usize) -> usize' '    {')"
same "the body of u8::is_utf8_char_boundary" "$(body $LIB/num/mod.rs '    pub(crate) const fn is_utf8_char_boundary(self) -> bool {')" \
  "$(body client/library_bodies.rs '    unsafe fn is_utf8_char_boundary(self) -> bool' '    {')"
same "the body of char::len_utf8" "$(body $LIB/char/methods.rs '    pub const fn len_utf8(self) -> usize {')" \
  "$(body client/library_bodies.rs '    unsafe fn len_utf8(self) -> usize' '    {')"
same "the body of the free function len_utf8" "$(body $LIB/char/methods.rs 'const fn len_utf8(code: u32) -> usize {')" \
  "$(body client/library_bodies.rs 'const fn len_utf8(code: u32) -> usize' '{')"
same "a constant MAX_*_B" "$(grep -E '^const MAX_(ONE|TWO|THREE)_B: ' $LIB/char/mod.rs)" \
  "$(grep -E '^const MAX_(ONE|TWO|THREE)_B: ' client/library_bodies.rs)"
same "the contract of floor_char_boundary" "$(contract "$LIBSPEC" "fn floor_char_boundary<'a>(self: &'a str, index: usize) -> usize;")" \
  "$(contract client/library_bodies.rs 'unsafe fn floor_char_boundary(&self, index: usize) -> usize')"
same "the contract of ceil_char_boundary" "$(contract "$LIBSPEC" "fn ceil_char_boundary<'a>(self: &'a str, index: usize) -> usize;")" \
  "$(contract client/library_bodies.rs 'unsafe fn ceil_char_boundary(&self, index: usize) -> usize')"
same "the contract of char::len_utf8" "$(contract "$LIBSPEC" 'fn len_utf8(self: char) -> usize;')" \
  "$(contract client/library_bodies.rs 'unsafe fn len_utf8(self) -> usize')"

# VeriFast runs on a copy, to which the clients are added (the refinement checker accepts no extra function).
cp -R verified upcast_rule.rsspec "$WORK"
cp client/after_panic.rs client/library_bodies.rs "$WORK/verified/"
printf 'mod after_panic;\nmod library_bodies;\n' >> "$WORK/verified/lib.rs"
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
