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

# The refinement checker ignores unwinding. So the text of the code, without comments and ghost code, is compared as well: every difference
# from original/ has to be in verified-differences.txt, and nothing else: with those differences applied, the text of original/ has to be that of
# verified/. (Two versions of `diff` can write the same differences in different ways.) README.md lists them in words.
runtime_text() { sed -E -e 's|/\*@[^@]*@\*/||g' -e '/\/\*@/,/@\*\//d' "$1" | sed -E -e 's|[[:space:]]*//.*$||' -e '/^[[:space:]]*$/d'; }
for F in lib.rs str/mod.rs str/validations.rs str/iter.rs; do
  runtime_text "original/$F" > "$TMP/original"
  runtime_text "verified/$F" > "$TMP/verified"
  awk -v f="=== $F" '/^=== / { p = ($0 == f); next } p { print }' verified-differences.txt > "$TMP/differences"
  [ -s "$TMP/differences" ] || stop "verified-differences.txt has nothing about $F."
  patch -s -o "$TMP/patched" "$TMP/original" "$TMP/differences" || stop "The differences in verified-differences.txt don't fit original/$F."
  diff "$TMP/patched" "$TMP/verified" || stop "The code of verified/$F differs from original/$F in another way than verified-differences.txt says."
done
echo "ok: the code differs from the library's only as verified-differences.txt says"

# The verified copy of next_code_point has the library's body, and the two assumed functions that are only read haven't changed in the library.
body() { runtime_text "$1" | awk -v f="$2" 'index($0, "fn " f) {p = 1} p && /^    / {print} p && /^}/ {exit}'; }
VALIDATIONS=../../../../library/core/src/str/validations.rs
body "$VALIDATIONS" 'next_code_point<' > "$TMP/body"
[ "$(wc -l < "$TMP/body")" -gt 15 ] || stop "The body of next_code_point wasn't found."
body verified/str/validations.rs 'next_code_point_slice_iter__VeriFast_wrapper<' | diff "$TMP/body" - || stop "The verified copy of next_code_point differs from the library's."
for FN in 'next_code_point<' 'next_code_point_reverse<' 'utf8_char_width('; do
  body "$VALIDATIONS" "$FN" > "$TMP/body"
  [ -s "$TMP/body" ] || stop "Not found in the library: $FN"
  body verified/str/validations.rs "$FN" | diff "$TMP/body" - || stop "An assumed body differs from the library's: $FN"
done
echo "ok: the verified copy of next_code_point, and the three assumed bodies, are the library's"

# What every contract says about a panic is in panic-contracts.txt, so it can't change unnoticed.
panic_contracts() {
  for F in lib.rs str/mod.rs str/validations.rs str/iter.rs; do
    echo "=== $F"
    awk '
      !p && /^ *(pub(\([a-z]*\))? )?(const )?(unsafe )?fn / { sub(/^ */, ""); fn = $0 }
      /^ *(\/\/@ )?on_unwind_ens/ { print fn; p = 1 }
      p { sub(/^ */, ""); print "  " $0; if (/@\*\// || /^\/\/@/) p = 0 }' "$1/$F"
  done
}
panic_contracts verified | diff panic-contracts.txt - || stop "A contract says something else about a panic than panic-contracts.txt."
echo "ok: what the contracts say about a panic is as in panic-contracts.txt"

# A copy of verified/ in which advance_by has no contract, so that it is skipped, and without the two clients that call it.
LINE=$(grep -n '^    fn advance_by(&mut self, mut remainder' verified/str/iter.rs | cut -d: -f1)
[ -n "$LINE" ] || stop "advance_by wasn't found."
mkdir "$TMP/rest" "$TMP/searcher" "$TMP/control"
cp -R verified/. "$TMP/rest"
awk -v l="$LINE" 'NR > l && !done { if (/^    \{$/) done = 1; else next } { print }' verified/str/iter.rs > "$TMP/rest/str/iter.rs"
awk '/^\/\/ Challenge 22, panics: what a program/ { exit } { print }' verified/str/mod.rs > "$TMP/rest/str/mod.rs"

# From that, a copy with a hypothesis: the searcher's methods never panic. The four functions that call them say so without a proof
# (assume_correct, only in this copy). Then every other function that may panic in verified/ has to be shown never to panic.
cp -R "$TMP/rest/." "$TMP/searcher"
awk '
  /^ *\/\*@$/ { held = $0; next }
  held != "" { if ($0 ~ /^ *on_unwind_ens$/) { print "    //@ on_unwind_ens false;"; held = ""; skip = 1; next } print held; held = "" }
  skip { if (/@\*\//) skip = 0; next }
  /^    \/\/@ on_unwind_ens \[g\]ref_initialized\(m\);/ { print "    //@ on_unwind_ens false;"; next }
  /^\/\/@ on_unwind_ens (\[g\]ref_initialized\(s\)|ref_mut_end_token\(\?p, s\));/ { print "//@ on_unwind_ens false;"; print "//@ assume_correct"; next }
  { print }' "$TMP/rest/str/iter.rs" > "$TMP/searcher/str/iter.rs"
if panic_contracts "$TMP/searcher" | grep 'on_unwind_ens' | grep -v 'on_unwind_ens false;$' | grep -v '^  //@ on_unwind_ens thread_token(t);$'; then stop "In the copy with the hypothesis, another function may still panic."; fi
[ "$(grep -c '^//@ assume_correct$' "$TMP/searcher/str/iter.rs")" = 4 ] || stop "The hypothesis should be about four functions."

# A control: the same claim without assume_correct. VeriFast has to refuse it. It would accept it if it ignored the paths after a panic.
cp -R verified/. "$TMP/control"
awk '/^\/\/@ on_unwind_ens ref_mut_end_token\(\?p, s\);/ { print "//@ on_unwind_ens false;"; next } { print }' verified/str/iter.rs > "$TMP/control/str/iter.rs"
CONTROL=$(grep -n '^unsafe fn next_match__VeriFast_wrapper' "$TMP/control/str/iter.rs" | cut -d: -f1)

# Runs VeriFast, or stops. $1: name. $2: number of statements. $3: root file. The rest: more options.
OUT=$TMP/out
OPTIONS="-skip_specless_fns -allow_assume -track_ref_mut -allow_dead_code"
verify() {
  NAME="$1 (debug assertions $DEBUG)"; STATEMENTS=$2; ROOT=$3; shift 3
  case "$NAME: $OPTIONS $*" in
    4.*) ;;
    *-ignore_unwind_paths*) stop "Only run 4 may ignore the paths after a panic." ;;
  esac
  verifast -verbose 1 -rustc_args "$RUSTC_ARGS" $OPTIONS "$@" "$ROOT" > "$OUT" 2>&1 || { tail -n 20 "$OUT"; stop "VeriFast refuses: $NAME."; }
  echo "$NAME: $(grep '^0 errors found' "$OUT")"
  grep -q "^0 errors found ($STATEMENTS statements verified)" "$OUT" || stop "Not 0 errors and $STATEMENTS statements: $NAME."
}

# -skip_specless_fns skips a function without a contract, and lists only some of those. So the functions of the challenge have to be among
# the functions that VeriFast says it verifies. $1: how many. $2: the function that is left out, if any.
all_verified() {
  N=0
  while IFS= read -r FN; do
    [ "$FN" != "${2:-}" ] || continue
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
  [ "$N" = "$1" ] || stop "The list of functions has $N names instead of $1."
  echo "ok: $N functions of the challenge are verified in that run"
}
ADVANCE_BY="<str::iter::Chars<'a> as core::iter::Iterator>::advance_by"

for DEBUG in on off; do
  RUSTC_ARGS="--edition 2024 -C target-feature=-neon -C panic=unwind -C debug-assertions=$DEBUG --extern safety=$SAFETY${VFTARGET:+ --target $VFTARGET}"

  # 1. Everything, with the paths after a panic. -disable_overflow_check is for one subtraction in advance_by (README.md, assumption 5).
  verify "1. all functions, with panics" 1728 verified/lib.rs -disable_overflow_check
  all_verified 16

  # The control, with the same options.
  if verifast -rustc_args "$RUSTC_ARGS" $OPTIONS -disable_overflow_check -focus "$TMP/control/str/iter.rs:$CONTROL" "$TMP/control/lib.rs" > "$OUT" 2>&1; then stop "VeriFast accepts that a searcher can't panic, so it doesn't check panics (debug assertions $DEBUG)."; fi
  grep -q 'error: Cannot prove condition. (Cannot prove false.)' "$OUT" || { tail -n 20 "$OUT"; stop "The control fails for another reason (debug assertions $DEBUG)."; }
  echo "ok: the false claim that a searcher can't panic is refused"

  # 2. Everything but advance_by, with the paths after a panic, and nothing overflows.
  verify "2. all but advance_by, with panics, no overflow" 1524 "$TMP/rest/lib.rs"
  all_verified 15 "$ADVANCE_BY"

  # rustc makes cleanup code for panics that can't happen. That is the only dead code (-allow_dead_code accepts any).
  verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -allow_assume -track_ref_mut "$TMP/rest/lib.rs" > "$OUT" 2>&1 || true
  for FN in split_internal matches_internal; do
    awk -v f="fn $FN<" 'index($0, f) {p = 1} p && /^}/ {print "str/mod.rs(" NR ",1-2): dead code"; exit}' "$TMP/rest/str/mod.rs"
  done | sort > "$TMP/dead"
  grep -E 'dead code|error' "$OUT" | sed "s|^$TMP/rest/||" | sort -u | diff "$TMP/dead" - || stop "Unexpected dead code (debug assertions $DEBUG)."
  echo "ok: the only dead code is cleanup code for panics that can't happen"

  # 3. With the hypothesis that the searcher's methods never panic, no function does.
  verify "3. if the searcher can't panic, none of these can" 1514 "$TMP/searcher/lib.rs"
  all_verified 15 "$ADVANCE_BY"

  # 4. advance_by as in a build without overflow checks: the subtraction wraps.
  verify "4. advance_by, wrapping, without panics" 196 verified/lib.rs -ignore_unwind_paths -wrapping_arithmetic -focus "verified/str/iter.rs:$LINE"
  grep -qF "Verifying function 'str::iter::$ADVANCE_BY'" "$OUT" || stop "Not verified: advance_by (debug assertions $DEBUG)."

  refinement-checker --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs > "$TMP/refinement" 2>&1 || { tail -n 20 "$TMP/refinement"; stop "verified/ does not refine original/ (debug assertions $DEBUG)."; }
  grep '^No refinement errors found' "$TMP/refinement" || stop "The refinement checker did not report success (debug assertions $DEBUG)."
done

# The only assumed bodies are those of three functions of validations.rs (README.md, "Assumptions").
[ "$(grep -c 'assume_correct' verified/str/validations.rs)" = 3 ] || stop "validations.rs should have three assumed functions."
if grep -n 'assume_correct' verified/lib.rs verified/str/mod.rs verified/str/iter.rs; then stop "An assumed function outside validations.rs."; fi
if grep -nE '(^|[^_[:alnum:]])assume\(' verified/lib.rs verified/str/*.rs; then stop "An assume statement."; fi
echo "ok: three assumed functions, all in validations.rs, and no assume statement"
echo "ALL CHECKS PASSED"
