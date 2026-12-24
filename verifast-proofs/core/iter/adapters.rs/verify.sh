set -e

# Checks the proof of the `__iterator_get_unchecked` functions of library/core/src/iter/adapters (Challenge 16).
#
# This proof needs a VeriFast that is not yet released (see README.md), so it is not yet called from
# check-verifast-proofs.sh. Put the `bin` directory of the VeriFast named in README.md on the PATH.
# TOOLCHAIN is the Rust toolchain that this VeriFast uses.
TOOLCHAIN=${TOOLCHAIN:-nightly-2026-09-25}

cd "$(dirname "$0")"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }

# The adapters use the attribute `requires` of the crate `safety`. This stand-in does nothing, as the real one without Kani.
if rustup which --toolchain "$TOOLCHAIN" rustc > /dev/null 2>&1 && [ "$(command -v rustc)" != "$(rustup which --toolchain "$TOOLCHAIN" rustc)" ]; then RUSTC="rustc +$TOOLCHAIN"; else RUSTC=rustc; fi # without rustup: that toolchain's bin first on PATH
$RUSTC --crate-type proc-macro --out-dir "$TMP" safety-stub/safety.rs
SAFETY=$(ls "$TMP"/libsafety.*)

# original/iter/adapters/*.rs are the library's files. enumerate.rs lacks one line: the attribute
# `#[rustc_diagnostic_item = "Enumerate"]`, which only names the struct for rustc's lints, and which rustc refuses in a
# crate other than core ("duplicate diagnostic item").
LIB=../../../../library/core/src/iter/adapters
for F in cloned copied fuse map skip step_by; do
  diff "original/iter/adapters/$F.rs" "$LIB/$F.rs" || stop "original/iter/adapters/$F.rs differs from library/core/src/iter/adapters/$F.rs."
done
diff "original/iter/adapters/enumerate.rs" "$LIB/enumerate.rs" > "$TMP/enumerate.diff" || true
printf '20a21\n> #[rustc_diagnostic_item = "Enumerate"]\n' | diff - "$TMP/enumerate.diff" ||
  stop "original/iter/adapters/enumerate.rs differs from the library's in more than the diagnostic item."
echo "ok: original/iter/adapters/*.rs are the library's files (enumerate.rs without its diagnostic item)"

# original/lib.rs copies two pieces of library text: module `zip` holds try_get_unchecked, SpecTrustedRandomAccess and its
# two impls from zip.rs (indented by 12 spaces), and the macro impl_fold_via_try_fold is that of iter/mod.rs.
awk '/^pub\(in crate::iter::adapters\) unsafe fn try_get_unchecked/ {p = 1} /^trait SpecFold/ {p = 0} p' "$LIB/zip.rs" | sed '/^$/d' > "$TMP/library"
[ "$(wc -l < "$TMP/library")" -gt 20 ] || stop "try_get_unchecked and SpecTrustedRandomAccess weren't found in library/core/src/iter/adapters/zip.rs."
awk '/pub\(in crate::iter::adapters\) unsafe fn try_get_unchecked/ {p = 1} p && /^        }$/ {exit} p' original/lib.rs |
  sed -e 's/^            //' -e '/^$/d' | diff "$TMP/library" - || stop "The zip module of original/lib.rs differs from library/core/src/iter/adapters/zip.rs."
macro_text() { awk '/^macro_rules! impl_fold_via_try_fold/ {p = 1} p {print} p && /^}$/ {exit}' "$1"; }
macro_text "$LIB/../mod.rs" > "$TMP/library"
[ "$(wc -l < "$TMP/library")" -gt 20 ] || stop "impl_fold_via_try_fold wasn't found in library/core/src/iter/mod.rs."
macro_text original/lib.rs | diff "$TMP/library" - || stop "impl_fold_via_try_fold in original/lib.rs differs from library/core/src/iter/mod.rs."
echo "ok: the zip module and impl_fold_via_try_fold of original/lib.rs are the library's text"

# The text of the code, without comments and ghost code: every difference from original/ has to be in
# verified-differences.txt, and nothing else. README.md lists them in words.
#
# runtime_text takes out each ghost comment /*@ ... @*/ and each // comment, and nothing else of its line, then the empty
# lines. It reads the file as rustc does: strings, raw strings, chars and nested /* */ comments, so a // or a /*@ in a
# string is code. A line with code beside the /*@ that opens, or the @*/ that closes, a ghost comment over several lines
# is refused (exit 1), as is a file that ends inside a comment or a string.
RUNTIME_TEXT='
BEGIN { depth = 0; ghost = 0; instr = 0; rawh = -1; bad = 0; sq = sprintf("%c", 39) }
{
  line = $0; n = length(line); out = ""; code = 0; opened = 0; closed = 0; i = 1
  while (i <= n) {
    c = substr(line, i, 1); c2 = substr(line, i, 2)
    if (depth > 0) {
      if (c2 == "/*") { depth++; if (!ghost) out = out c2; i += 2; continue }
      if (c2 == "*/") {
        depth--; if (!ghost) out = out c2; i += 2
        if (depth == 0 && ghost) { ghost = 0; if (ghostline != NR) closed = 1 }
        continue
      }
      if (!ghost) out = out c
      i++; continue
    }
    if (instr) {
      code = 1
      if (rawh >= 0) {
        h = ""; for (k = 0; k < rawh; k++) h = h "#"
        if (c == "\"" && substr(line, i + 1, rawh) == h) { out = out c h; i += 1 + rawh; instr = 0; rawh = -1; continue }
        out = out c; i++; continue
      }
      if (c == "\\") { out = out c2; i += 2; continue }
      if (c == "\"") instr = 0
      out = out c; i++; continue
    }
    if (c2 == "//") { sub(/[ \t]+$/, "", out); break }
    if (substr(line, i, 3) == "/*@") { depth = 1; ghost = 1; ghostline = NR; i += 3; continue }
    if (c2 == "/*") { depth = 1; ghost = 0; out = out c2; i += 2; continue }
    if (c == "\"") { instr = 1; rawh = -1; out = out c; i++; code = 1; continue }
    p = (i > 1) ? substr(line, i - 1, 1) : " "
    if ((c == "r" || c == "b" || c == "c") && p !~ /[A-Za-z0-9_]/ && match(substr(line, i), /^[bc]?r#*"/)) {
      tok = substr(line, i, RLENGTH); h = tok; gsub(/[^#]/, "", h)
      out = out tok; i += RLENGTH; instr = 1; rawh = length(h); code = 1; continue
    }
    if (c == sq) {
      if (substr(line, i + 1, 1) == "\\") {
        j = index(substr(line, i + 3), sq)
        tok = (j > 0) ? substr(line, i, j + 3) : c
      } else {
        k = i + 1; ch = substr(line, k, 1); k++
        if (ch >= "\200") while (k <= n && substr(line, k, 1) >= "\200" && substr(line, k, 1) < "\300") k++
        tok = (ch != "" && substr(line, k, 1) == sq) ? substr(line, i, k - i + 1) : c
      }
      out = out tok; i += length(tok); code = 1; continue
    }
    if (c !~ /[ \t]/) code = 1
    out = out c; i++
  }
  if (ghost && ghostline == NR) opened = 1
  if ((opened || closed) && code) { bad = 1; print "::error::code beside a ghost comment over several lines: " FILENAME ":" NR ": " line > "/dev/stderr" }
  if (out !~ /^[ \t]*$/) print out
}
END { if (depth > 0 || instr) { bad = 1; print "::error::" FILENAME " ends inside a comment or a string" > "/dev/stderr" } exit bad }'
runtime_text() { LC_ALL=C awk "$RUNTIME_TEXT" "$1"; }

# A test of runtime_text. Code beside a ghost comment over several lines is refused, at either end (a loop hidden so once
# passed this check). A @ in a ghost comment on one line, and a // in a string, hide nothing.
printf '%s\n' 'fn f() {' '    if n > 3 { loop { /*@ inv true; @*/ } } /*@' '    lemma();' '    @*/' '}' > "$TMP/plant.rs"
if runtime_text "$TMP/plant.rs" > /dev/null 2>&1; then stop "runtime_text accepts code before a /*@ that opens a ghost comment over several lines."; fi
printf '%s\n' 'fn f() {' '    /*@' '    lemma();' '    @*/ loop {}' '}' > "$TMP/plant.rs"
if runtime_text "$TMP/plant.rs" > /dev/null 2>&1; then stop "runtime_text accepts code after a @*/ that closes a ghost comment over several lines."; fi
printf '%s\n' '    let s = "a//b"; /*@ assert x@y; @*/ g(); // c' '    /*@ assert a@b; @*/' '    h();' > "$TMP/plant.rs"
[ "$(runtime_text "$TMP/plant.rs")" = "$(printf '%s\n' '    let s = "a//b";  g();' '    h();')" ] || stop "runtime_text hides code after a @ in a ghost comment or a // in a string."
echo "ok: runtime_text refuses code beside a ghost comment over several lines"

for F in lib.rs iter/adapters/cloned.rs iter/adapters/copied.rs iter/adapters/enumerate.rs iter/adapters/fuse.rs iter/adapters/map.rs iter/adapters/skip.rs iter/adapters/step_by.rs; do
  runtime_text "original/$F" > "$TMP/original" || stop "runtime_text refuses original/$F."
  runtime_text "verified/$F" > "$TMP/verified" || stop "runtime_text refuses verified/$F."
  awk -v f="=== $F" '/^=== / { p = ($0 == f); next } p { print }' verified-differences.txt > "$TMP/differences"
  if [ -s "$TMP/differences" ]; then
    patch -s -o "$TMP/patched" "$TMP/original" "$TMP/differences" || stop "The differences in verified-differences.txt don't fit original/$F."
  else
    cp "$TMP/original" "$TMP/patched"
  fi
  diff "$TMP/patched" "$TMP/verified" || stop "The code of verified/$F differs from original/$F in another way than verified-differences.txt says."
done
echo "ok: the code differs from the library's only as verified-differences.txt says"

# No assumed function, no assume statement, no trusted lemma in the proof.
if grep -rnE 'assume_correct|(^|[^_[:alnum:]])assume\(|-trust_fn' verified; then stop "Something is assumed."; fi
if grep -rnE '^[[:space:]]*lem [a-z_]*[^;]*;[[:space:]]*$' verified; then stop "A lemma without a body."; fi
echo "ok: nothing assumed"

OUT=$TMP/out
OPTIONS="-skip_specless_fns -allow_dead_code"
# Runs VeriFast, or stops. $1: name. $2: number of statements. $3: the functions that have to be verified, one per line.
# The rest: more options.
verify() {
  NAME="$1 (debug assertions $DEBUG)"; STATEMENTS=$2; FNS=$3; shift 3
  verifast -verbose 1 -rustc_args "$RUSTC_ARGS" $OPTIONS "$@" verified/lib.rs > "$OUT" 2>&1 || { tail -n 20 "$OUT"; stop "VeriFast refuses: $NAME."; }
  echo "$NAME: $(grep '^0 errors found' "$OUT")"
  grep -q "^0 errors found ($STATEMENTS statements verified)" "$OUT" || stop "Not 0 errors and $STATEMENTS statements: $NAME."
  while IFS= read -r FN; do
    grep -qF "Verifying function '$FN'" "$OUT" || stop "Not verified in $NAME: $FN"
  done <<< "$FNS"
  # The one implementation that is not checked: the specialized try_get_unchecked of zip.rs, which calls the
  # inner iterator's __iterator_get_unchecked (README.md, "What is not proved").
  grep -c '^WARNING: 1 UNCHECKED implementations: .*SpecTrustedRandomAccess>::try_get_unchecked#1$' "$OUT" > /dev/null ||
    stop "Another set of unchecked implementations than README.md says: $NAME."
  # The impls of trait fns with a contract that are skipped: that one, and the ten integer-range impls of
  # SpecRangeSetup::setup in step_by.rs (README.md, "What is not proved").
  SKIPPED=$(grep '^[0-9]* impls of specified trait fns skipped' "$OUT")
  [ "$(printf '%s\n' "$SKIPPED" | cut -d' ' -f1)" = 11 ] || stop "Not 11 skipped impls of specified trait fns: $NAME."
  [ "$(printf '%s\n' "$SKIPPED" | grep -o 'SpecRangeSetup<core::ops::Range<u[0-9a-z]*>> for core::ops::Range<u[0-9a-z]*>>::setup\|SpecRangeSetup<range::stand_in::RangeIter<u[0-9a-z]*>> for range::stand_in::RangeIter<u[0-9a-z]*>>::setup' | wc -l | tr -d ' ')" = 10 ] ||
    stop "The skipped impls are not the ten integer-range impls of setup and try_get_unchecked: $NAME."
}

ZIP="iter::adapters::zip::try_get_unchecked
iter::adapters::zip::<I as iter::adapters::zip::SpecTrustedRandomAccess>::try_get_unchecked"
MAP="iter::adapters::map::<iter::adapters::map::Map<I, F> as core::iter::Iterator>::__iterator_get_unchecked"
SKIP="iter::adapters::skip::<iter::adapters::skip::Skip<I> as core::iter::Iterator>::__iterator_get_unchecked"
ENUMERATE="iter::adapters::enumerate::<iter::adapters::enumerate::Enumerate<I> as core::iter::Iterator>::__iterator_get_unchecked"
FUSE="iter::adapters::fuse::<iter::adapters::fuse::Fuse<I> as core::iter::Iterator>::__iterator_get_unchecked"
COPIED="iter::adapters::copied::<iter::adapters::copied::Copied<I> as core::iter::Iterator>::__iterator_get_unchecked"
CLONED="iter::adapters::cloned::<iter::adapters::cloned::Cloned<I> as core::iter::Iterator>::__iterator_get_unchecked"
# The obligations of StepBy's own and share predicates (its type invariant `step_minus_one < usize::MAX`), `new`, which
# establishes it, and `original_step`, which uses it.
STEPBY="iter::adapters::step_by::StepBy_drop
iter::adapters::step_by::StepBy_own_mono
iter::adapters::step_by::StepBy_send
iter::adapters::step_by::StepBy_share_mono
iter::adapters::step_by::StepBy_share_full
iter::adapters::step_by::init_ref_StepBy
iter::adapters::step_by::StepBy_sync
iter::adapters::step_by::StepBy_share_upcast
iter::adapters::step_by::StepBy::<I>::new
iter::adapters::step_by::StepBy::<I>::original_step
iter::adapters::step_by::SpecRangeSetup::setup#spec_follows_from_generated_contract
iter::adapters::step_by::<T as iter::adapters::step_by::SpecRangeSetup<T>>::setup"

for DEBUG in on off; do
  BASE="--edition 2024 -C panic=unwind -C debug-assertions=$DEBUG -C overflow-checks=$DEBUG --extern safety=$SAFETY"

  # One run: all seven adapter files, with the paths after a panic. With debug assertions on, the build has overflow
  # checks, so `self.count + idx` in Enumerate (a fn with #[rustc_inherit_overflow_checks]) panics on overflow; with them
  # off, it wraps.
  RUSTC_ARGS=$BASE
  # Without overflow checks, Enumerate's overflow assert is not executed: one statement fewer.
  if [ "$DEBUG" = on ]; then STATEMENTS=399; else STATEMENTS=398; fi
  verify "zip helpers, Map, Skip, Enumerate, Fuse, Copied, Cloned, StepBy's own and share, with panics" $STATEMENTS "$ZIP
$MAP
$SKIP
$ENUMERATE
$FUSE
$COPIED
$CLONED
$STEPBY"
  refinement-checker --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs > "$TMP/refinement" 2>&1 || { tail -n 20 "$TMP/refinement"; stop "verified/ does not refine original/ (debug assertions $DEBUG)."; }
  grep '^No refinement errors found' "$TMP/refinement" || stop "The refinement checker did not report success (debug assertions $DEBUG)."
done
echo "ALL CHECKS PASSED"
