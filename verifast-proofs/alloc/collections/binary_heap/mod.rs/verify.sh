set -e

# Challenge 31 (BinaryHeap), partial: Hole. This proof needs VeriFast changes that are not yet in a released VeriFast (see
# README.md), so it is not yet called from check-verifast-proofs.sh. Put the `bin` directory of the VeriFast that
# build-verifast.sh builds on the PATH. TOOLCHAIN is the Rust toolchain of that VeriFast.
#
# The crate is built with `--cfg test`: otherwise rustc refuses the library's `rustc_diagnostic_item` attributes in a crate of
# its own (alloc already has them), see README.md.
TOOLCHAIN=${TOOLCHAIN:-nightly-2026-09-25}

cd "$(dirname "$0")"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }
export RUSTUP_TOOLCHAIN=$TOOLCHAIN

# original/collections/binary_heap/mod.rs is the library's file, unchanged. The other files of original/ stand in for the rest of alloc.
diff original/collections/binary_heap/mod.rs ../../../../../library/alloc/src/collections/binary_heap/mod.rs \
  || stop "original/collections/binary_heap/mod.rs differs from library/alloc/src/collections/binary_heap/mod.rs."
echo "ok: the original is the library's file"

# No byte of a file of verified/ may be a NUL or another control character (other than tab and line feed): text that a tool reads in one
# way and a person in another. Bytes of 0x80 and above (UTF-8 in comments) are allowed.
for F in $(cd verified && find . -name '*.rs' | LC_ALL=C sort); do
  N=$(LC_ALL=C tr -d '\011\012\040-\176\200-\377' < "verified/$F" | wc -c | tr -d ' ')
  [ "$N" = 0 ] || stop "verified/$F has $N NUL or control bytes."
done
printf 'fn f() {}\n\000//@ assume(false);\n' > "$TMP/nul.rs"
[ "$(LC_ALL=C tr -d '\011\012\040-\176\200-\377' < "$TMP/nul.rs" | wc -c | tr -d ' ')" != 0 ] || stop "Self-test: a NUL byte was not noticed."
echo "ok: no NUL or control bytes in verified/ (self-test ok)"

# The refinement checker ignores unwinding. So the text of the code, without comments and ghost code, is compared as well: every difference
# from original/ has to be in verified-differences.txt, and nothing else. A file that verified-differences.txt does not name must have the
# same code text as in original/.
#
# runtime_text takes out each ghost comment /*@ ... @*/ and each // comment, and nothing else of its line, then the empty
# lines. It reads the file as rustc does: strings, raw strings, chars and nested /* */ comments, so a // or a /*@ in a
# string is code. A line with code beside the /*@ that opens, or the @*/ that closes, a ghost comment over several lines
# is refused (exit 1), as is a file that ends inside a comment or a string. (The same text as in the proofs of Challenges 22 and 24.)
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

# A test of runtime_text. Code beside a ghost comment over several lines is refused, at either end. A @ in a ghost comment on one
# line, and a // in a string, hide nothing.
printf '%s\n' 'fn f() {' '    if n > 3 { loop { /*@ inv true; @*/ } } /*@' '    lemma();' '    @*/' '}' > "$TMP/plant.rs"
if runtime_text "$TMP/plant.rs" > /dev/null 2>&1; then stop "runtime_text accepts code before a /*@ that opens a ghost comment over several lines."; fi
printf '%s\n' 'fn f() {' '    /*@' '    lemma();' '    @*/ loop {}' '}' > "$TMP/plant.rs"
if runtime_text "$TMP/plant.rs" > /dev/null 2>&1; then stop "runtime_text accepts code after a @*/ that closes a ghost comment over several lines."; fi
printf '%s\n' '    let s = "a//b"; /*@ assert x@y; @*/ g(); // c' '    /*@ assert a@b; @*/' '    h();' > "$TMP/plant.rs"
[ "$(runtime_text "$TMP/plant.rs")" = "$(printf '%s\n' '    let s = "a//b";  g();' '    h();')" ] || stop "runtime_text hides code after a @ in a ghost comment or a // in a string."
echo "ok: runtime_text refuses code beside a ghost comment over several lines"

[ "$(cd original && find . -name '*.rs' | LC_ALL=C sort)" = "$(cd verified && find . -name '*.rs' | LC_ALL=C sort)" ] || stop "original/ and verified/ have different files."
for F in $(cd original && find . -name '*.rs' | LC_ALL=C sort | sed 's|^\./||'); do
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

# No assumed function and no assume statement.
if grep -rn 'assume_correct' verified; then stop "An assumed function."; fi
# VeriFast runs with -allow_assume, which lets every ghost `assume(e);` through, so this check carries weight. It looks for
# every whole-word token `assume` in every file of verified/, wherever it is (code, ghost code or a comment) and whatever follows it
# (spaces, a tab, a line break, a comment): a grep for `assume(` misses `assume<TAB>(`. Each line with one is listed, with the
# number of tokens on it, and the list has to be exactly EXPECTED_ASSUME (here: empty). `assume_correct` is another token (checked above).
assume_lines() {
  (cd "$1" && find . -name '*.rs' | LC_ALL=C sort | while IFS= read -r F; do
    awk -v f="${F#./}" '{ t = " " $0 " "; n = 0
      while (match(t, /[^_[:alnum:]]assume[^_[:alnum:]]/)) { n++; t = substr(t, RSTART + 7) }
      if (n) { l = $0; sub(/^[[:space:]]+/, "", l); print f ": " n ": " l } }' "$F"
  done)
}
EXPECTED_ASSUME=''
[ "$(assume_lines verified)" = "$EXPECTED_ASSUME" ] || { assume_lines verified; stop "An assume token in verified/ (see the lines above)."; }
# Self-test: an assume statement with a tab before its `(` has to be noticed.
cp -R verified "$TMP/assume-selftest"
awk '!d && /^ *\/\/@ (open|close) / { print "        //@ assume\t(false);"; d = 1 } { print } END { if (!d) exit 1 }' \
  verified/collections/binary_heap/mod.rs > "$TMP/assume-selftest/collections/binary_heap/mod.rs" || stop "Self-test: no ghost line to put an assume before."
[ "$(assume_lines "$TMP/assume-selftest")" != "$EXPECTED_ASSUME" ] || stop "Self-test: an assume with a tab before ( was not noticed."
echo "ok: no assumed function and no assume token (self-test with a tab ok)"

OUT=$TMP/out
for DEBUG in on off; do
  RUSTC_ARGS="--edition 2024 --cfg test -C panic=unwind -C debug-assertions=$DEBUG"
  # All functions with a contract, with the paths after a panic.
  verifast -verbose 1 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -allow_assume -allow_dead_code verified/lib.rs > "$OUT" 2>&1 || { tail -n 20 "$OUT"; stop "VeriFast refuses (debug assertions $DEBUG)."; }
  echo "debug assertions $DEBUG: $(grep '^0 errors found' "$OUT")"
  case $DEBUG in on) STATEMENTS=296 ;; off) STATEMENTS=278 ;; esac
  grep -q "^0 errors found ($STATEMENTS statements verified)" "$OUT" || stop "Not 0 errors and $STATEMENTS statements (debug assertions $DEBUG)."
  # -skip_specless_fns skips a function without a contract, so the functions of the challenge that are claimed have to be among
  # the functions that VeriFast says it verifies.
  N=0
  while IFS= read -r FN; do
    grep -qF "Verifying function 'collections::binary_heap::$FN'" "$OUT" || stop "Not verified (debug assertions $DEBUG): $FN"
    N=$((N + 1))
  done <<'EOF'
Hole::<'a, T>::new
Hole::<'a, T>::get
Hole::<'a, T>::move_to
<collections::binary_heap::Hole<'_, T> as core::ops::Drop>::drop
EOF
  echo "ok: $N functions of the challenge are verified"

  # Dead code: code that VeriFast never reaches. It is reported, and it has to be exactly this list: the branch of each debug_assert! that
  # fails (proved unreachable), with debug assertions off the code of each debug_assert!, and the clean-up after a panic in Hole::new, which
  # is never reached because nothing after ptr::read there can panic. Anything else unreached would be a sign of a contract that is false.
  verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -allow_assume verified/lib.rs > "$TMP/dead" 2>&1 || true
  grep ': dead code$' "$TMP/dead" | sed 's|^.*/library/core/|core/|' | LC_ALL=C sort -u > "$TMP/dead-found"
  case $DEBUG in
    on) cat > "$TMP/dead-expected" <<'EOF'
core/src/macros/mod.rs(292,9-294,10): dead code
core/src/macros/mod.rs(293,13-38): dead code
verified/collections/binary_heap/mod.rs(1741,5-1757,6): dead code
verified/collections/binary_heap/mod.rs(1757,5-6): dead code
EOF
    ;;
    off) cat > "$TMP/dead-expected" <<'EOF'
core/src/macros/mod.rs(292,9-294,10): dead code
core/src/macros/mod.rs(293,13-38): dead code
verified/collections/binary_heap/mod.rs(1741,5-1757,6): dead code
verified/collections/binary_heap/mod.rs(1745,23-26): dead code
verified/collections/binary_heap/mod.rs(1745,23-39): dead code
verified/collections/binary_heap/mod.rs(1745,29-33): dead code
verified/collections/binary_heap/mod.rs(1745,29-39): dead code
verified/collections/binary_heap/mod.rs(1757,5-6): dead code
verified/collections/binary_heap/mod.rs(1789,23-28): dead code
verified/collections/binary_heap/mod.rs(1789,23-40): dead code
verified/collections/binary_heap/mod.rs(1789,32-40): dead code
verified/collections/binary_heap/mod.rs(1790,23-28): dead code
verified/collections/binary_heap/mod.rs(1790,23-46): dead code
verified/collections/binary_heap/mod.rs(1790,31-40): dead code
verified/collections/binary_heap/mod.rs(1790,31-46): dead code
verified/collections/binary_heap/mod.rs(1811,23-28): dead code
verified/collections/binary_heap/mod.rs(1811,23-40): dead code
verified/collections/binary_heap/mod.rs(1811,32-40): dead code
verified/collections/binary_heap/mod.rs(1812,23-28): dead code
verified/collections/binary_heap/mod.rs(1812,23-46): dead code
verified/collections/binary_heap/mod.rs(1812,31-40): dead code
verified/collections/binary_heap/mod.rs(1812,31-46): dead code
EOF
    ;;
  esac
  diff "$TMP/dead-expected" "$TMP/dead-found" || stop "The dead code is not exactly the expected list (debug assertions $DEBUG)."
  echo "ok: the dead code is exactly the expected list ($(wc -l < "$TMP/dead-found" | tr -d ' ') places)"

  refinement-checker --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs > "$TMP/refinement" 2>&1 || { tail -n 20 "$TMP/refinement"; stop "verified/ does not refine original/ (debug assertions $DEBUG)."; }
  grep '^No refinement errors found' "$TMP/refinement" || stop "The refinement checker did not report success (debug assertions $DEBUG)."
done
echo "ALL CHECKS PASSED"
