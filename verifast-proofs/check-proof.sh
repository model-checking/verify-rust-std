#!/bin/sh
# check-proof.sh: the checks that every VeriFast proof in verifast-proofs/ shares.
#
#   sh verifast-proofs/check-proof.sh PROOF_DIR    runs the self-test, then every check that PROOF_DIR/check-proof.txt asks for
#   sh verifast-proofs/check-proof.sh selftest      runs the self-test only
#   sh verifast-proofs/check-proof.sh print-assume-lines PROOF_DIR   writes, on stdout, what assume-lines.txt has to say
#   sh verifast-proofs/check-proof.sh print-differences PROOF_DIR    writes, on stdout, the code differences of each `code` line
#   sh verifast-proofs/check-proof.sh assume-listing PROOF_DIR       file:line:tokens:text of every line with an assume token
#   sh verifast-proofs/check-proof.sh assume-files PROOF_DIR         the files the assume check reads, one per line
#
# Exit status: 0 all checks passed; 1 a check failed (or a self-test plant was not refused); 2 wrong use or a bad check-proof.txt.
#
# PROOF_DIR/check-proof.txt has one directive per line (# starts a comment line):
#   library ORIG LIB        ORIG (a file, relative to PROOF_DIR) is LIB (relative to the root of the repository), byte for
#                           byte, or exactly as the section "=== ORIG" of library-differences.txt says
#   library-dir ORIG LIB    the same for every file under the directory ORIG, which has to hold the same files as LIB
#   code VERIFIED ORIGINAL [DIFFERENCES]
#                           every .rs file under the directory VERIFIED or ORIGINAL: its code text (the file without its ghost
#                           text and comments, see `code_text` below) is that of the file in ORIGINAL, changed exactly as the
#                           section "=== FILE" of DIFFERENCES (default verified-differences.txt) says, or unchanged if there is
#                           no such section. A file on one side only is compared with an empty file. Every section has to be used.
#   shim FILE               FILE (in an ORIGINAL directory) is the proof's own, not the library's (e.g. the crate root lib.rs).
#                           Every file of each ORIGINAL directory has to be named by a library, library-dir or shim line.
#   assume-skip DIR         the assume check does not read DIR (relative to PROOF_DIR), e.g. original
#   assume PATH             the assume check also reads PATH (a file or a directory, relative to PROOF_DIR, may be outside it)
#   trusted FILE NAME       the item (fn, lem, lemma, ...) NAME of FILE is trusted (an assume(false) body, assume_correct): its
#                           whole text, name, contract and body, has to be the section "=== FILE NAME" of trusted-items.txt.
#                           Every line whose ghost text (found by reading the file, not by a pattern) holds assume or
#                           assume_correct has to be inside a trusted item.
#   ghost-beside-code FILE  FILE may have code beside a ghost comment over several lines (closure specs); that code is still
#                           compared, only the refusal of the shape is lifted
#   The lemmas declared in ghost text (any indent, pub, lem_auto, after /*@ on the same line) are exactly those of lemmas.txt.
#
# Also, every run: every other file of the proof directory (stub and proc-macro crates such as safety-stub/, clients,
# sysroot patches, scripts, lists, .rsspec) is pinned by sha256 in inputs.txt; and verify.sh runs
#   sh verifast-proofs/check-proof.sh rustc-args RUSTC_ARGS...   before each rustc (or rustup run) call: every file named
#                           there has to be one that the checks compare or pin
# No symbolic link, no control byte (but tab, line feed, carriage return) and no invisible Unicode format character (zero-width
# space, joiners, bidirectional controls, BOM, soft hyphen) among the proof's files; no #[path] attribute or include! in what VeriFast
# may read; every .rsspec file pinned whole (sha256) in spec-files.txt, since a lemma there needs no body; and the sha256 of
# all the expected files is printed, so that a PR can quote it and a change to them is seen.
#   sh verifast-proofs/check-proof.sh vf-args VERIFAST_ARGS...   (from PROOF_DIR, before each VeriFast run): every file named
#                           on VeriFast's command line is one the checks read
#   sh verifast-proofs/check-proof.sh print-spec-files PROOF_DIR | print-trusted PROOF_DIR   write spec-files.txt, trusted-items.txt
#
# The assume check reads every .rs and .rsspec file under PROOF_DIR (but the assume-skip directories) and every `assume` path,
# and lists each line that holds the word assume or assume_correct (whole word, capital and small letters the same), as
# `FILE: N: TEXT` (N tokens on the line, TEXT without its leading blanks). The list has to be PROOF_DIR/assume-lines.txt exactly.
# It does not depend on what follows the word (a tab, two spaces, a line break, a comment), nor on any comment stripping.
#
# Only POSIX sh, awk, find, sort, cmp, diff, mktemp: the same on BSD (macOS) and GNU (Linux). LC_ALL=C everywhere.

LC_ALL=C
export LC_ALL
SELF=$(cd "$(dirname "$0")" && pwd)/$(basename "$0")

die() { echo "::error::$1" >&2; exit "${2:-1}"; }

# code_text FILE: the file as rustc lexes it (strings, raw strings, chars and lifetimes, nested /* */ comments), without each
# ghost comment /*@ ... @*/ and each // comment (//@ too), and nothing else of its line, then without the empty lines. A line
# with code beside the /*@ that opens, or the @*/ that closes, a ghost comment over several lines is refused (exit 1), as is a
# file that ends inside a comment or a string. Code is printed even then, so that a lost exit status still hides no code.
CODE_TEXT='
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
  if ((opened || closed) && code && !ALLOW) { bad = 1; print "::error::code beside a ghost comment over several lines: " NAME ":" NR ": " line > "/dev/stderr" }
  if (out !~ /^[ \t]*$/) print out
}
END { if (depth > 0 || instr) { bad = 1; print "::error::" NAME " ends inside a comment or a string" > "/dev/stderr" } exit bad }'
code_text() { awk -v NAME="${2:-$1}" -v ALLOW="${3:-}" "$CODE_TEXT" "$1"; }
# allowed_beside FILE: 1 if check-proof.txt (in the current directory) says `ghost-beside-code FILE`: VeriFast's closure specs
# (`call() /*@ |r| { ... } @*/ .more()`) put code beside a ghost comment over several lines. That code is still in the code
# text and compared; only the refusal of the shape is lifted, for that file.
allowed_beside() { [ -f check-proof.txt ] && awk -v f="$1" '$1 == "ghost-beside-code" && $2 == f { ok = 1 } END { if (ok) print 1 }' check-proof.txt; }

# apply_diff ORIG DIFF NAME: ORIG changed by DIFF, on stdout. DIFF is in the normal format of diff, or the unified format
# (diff -u). Strict: every change is at exactly the line it names, in both files; each deleted and context line has to be that
# line of ORIG; the changes come in order and don't overlap. No fuzz, no offset. Exit 1, with the reason, if DIFF doesn't fit.
APPLY_DIFF='
function bad(m) { print "::error::" NAME ": " m > "/dev/stderr"; failed = 1; exit 1 }
function emit_to(last) { while (p <= last) { if (p > n) bad("a change is past the end of the file"); print o[p]; p++; out++ } }
function eq(x) { if (p > n || o[p] != x) bad("line " p " of the original is not the line that the difference names"); p++ }
function finish_unified() { if (u && (ub != 0 || ud != 0)) bad("a change @@ has the wrong number of lines"); u = 0 }
BEGIN {
  n = 0; while ((r = (getline x < ORIG)) > 0) o[++n] = x
  if (r < 0) bad("cannot read the original")
  p = 1; out = 0; u = 0; ty = ""; started = 0
  while ((r = (getline x < DIFF)) > 0) {
    if (u && (ub > 0 || ud > 0)) {
      t = substr(x, 1, 1); v = substr(x, 2)
      if (t == " " || x == "") { if (ub == 0 || ud == 0) bad("too many context lines"); eq(v); print v; out++; ub--; ud--; continue }
      if (t == "-") { if (ub == 0) bad("too many deleted lines"); eq(v); ub--; continue }
      if (t == "+") { if (ud == 0) bad("too many added lines"); print v; out++; ud--; continue }
      if (t == "\\") continue
      bad("not a line of a unified difference: " x)
    }
    if (match(x, /^@@ -[0-9]+(,[0-9]+)? \+[0-9]+(,[0-9]+)? @@/)) {
      finish_ty(); finish_unified(); started = 1
      h = substr(x, 5, RLENGTH - 7); split(h, hp, " ")
      a = hp[1]; b = 1; if (index(a, ",")) { split(a, q, ","); a = q[1]; b = q[2] }
      cc = substr(hp[2], 2); d = 1; if (index(cc, ",")) { split(cc, q, ","); cc = q[1]; d = q[2] }
      a += 0; b += 0; cc += 0; d += 0
      emit_to(b > 0 ? a - 1 : a)
      if (out != (d > 0 ? cc - 1 : cc)) bad("a change @@ is not at the line it names in the changed file")
      u = 1; ub = b; ud = d; continue
    }
    if (x ~ /^(---|\+\+\+) / && !u && ty == "") continue
    if (x ~ /^[0-9]+(,[0-9]+)?[acd][0-9]+(,[0-9]+)?$/) {
      finish_ty(); finish_unified(); started = 1
      match(x, /[acd]/); ty = substr(x, RSTART, 1); L = substr(x, 1, RSTART - 1); R = substr(x, RSTART + 1)
      l1 = L; l2 = L; if (index(L, ",")) { split(L, q, ","); l1 = q[1]; l2 = q[2] }
      r1 = R; r2 = R; if (index(R, ",")) { split(R, q, ","); r1 = q[1]; r2 = q[2] }
      l1 += 0; l2 += 0; r1 += 0; r2 += 0
      if (l2 < l1 || r2 < r1) bad("a change names lines backwards: " x)
      if (l1 < p - (ty == "a" ? 1 : 0)) bad("the changes are not in order, or overlap: " x)
      if (ty == "a") { if (l1 != l2) bad("an addition names more than one line of the original: " x); emit_to(l1); if (out != r1 - 1) bad("a change is not at the line it names in the changed file: " x) }
      if (ty == "d") { if (r1 != r2) bad("a deletion names more than one line of the changed file: " x); emit_to(l1 - 1); if (out != r1) bad("a change is not at the line it names in the changed file: " x) }
      if (ty == "c") { emit_to(l1 - 1); if (out != r1 - 1) bad("a change is not at the line it names in the changed file: " x) }
      nd = 0; na = 0; sep = 0; continue
    }
    if (ty != "") {
      if (x == "---") { if (ty != "c" || sep) bad("a misplaced ---"); if (nd != l2 - l1 + 1) bad("a change has the wrong number of deleted lines"); sep = 1; continue }
      if (substr(x, 1, 2) == "< " || x == "<") { if (ty == "a" || sep) bad("a misplaced deleted line"); eq(substr(x, 3)); nd++; continue }
      if (substr(x, 1, 2) == "> " || x == ">") { if (ty == "d" || (ty == "c" && !sep)) bad("a misplaced added line"); print substr(x, 3); out++; na++; continue }
      if (substr(x, 1, 1) == "\\") continue
    }
    bad("not a line of a difference: " x)
  }
  if (r < 0) bad("cannot read the differences")
  finish_ty(); finish_unified()
  if (!started) bad("no change in the differences")
  emit_to(n)
}
function finish_ty() {
  if (ty == "") return
  if (ty != "a" && nd != l2 - l1 + 1) bad("a change has the wrong number of deleted lines")
  if (ty != "d" && na != r2 - r1 + 1) bad("a change has the wrong number of added lines")
  if (ty == "c" && !sep) bad("a change c without ---")
  ty = ""
}'
apply_diff() { awk -v ORIG="$1" -v DIFF="$2" -v NAME="$3" "$APPLY_DIFF" < /dev/null; }

# section FILE KEY: the lines of FILE after the line "=== KEY", up to the next line that starts with "=== ".
section() { awk -v f="=== $2" '/^=== / { p = ($0 == f); next } p { print }' "$1"; }
# sections FILE: the keys of FILE, in order. Twice the same key is refused by check_sections.
sections() { awk '/^=== / { print substr($0, 5) }' "$1"; }

# rs_files DIR: every .rs file under DIR, relative to DIR, sorted.
rs_files() { ( cd "$1" && find . -type f -name '*.rs' ) | sed 's|^\./||' | sort; }

# ---------------------------------------------------------------------------------------------------------------------------
# (b) code DIRV DIRO DIFF WORK: the code check of one `code` line.
check_code() {
  cv=$1; co=$2; cd_=$3; cw=$4
  [ -d "$cv" ] || { echo "::error::no directory $cv"; return 1; }
  [ -d "$co" ] || { echo "::error::no directory $co"; return 1; }
  if [ -n "$cd_" ] && [ -f "$cd_" ]; then cdf=$cd_; else cdf=$cw/no-differences; : > "$cdf"; fi
  if [ "$(sections "$cdf" | sort | uniq -d)" != "" ]; then echo "::error::$cdf names a file twice."; return 1; fi
  { rs_files "$cv"; rs_files "$co"; } | sort -u > "$cw/files"
  [ -s "$cw/files" ] || { echo "::error::no .rs file in $cv or $co"; return 1; }
  sections "$cdf" | sort > "$cw/keys"
  if [ -n "$(comm -23 "$cw/keys" "$cw/files")" ]; then echo "::error::$cdf names a file that is in neither $cv nor $co: $(comm -23 "$cw/keys" "$cw/files" | head -n 1)"; return 1; fi
  cn=0
  while IFS= read -r cf; do
    : > "$cw/o"; : > "$cw/v"
    if [ -f "$co/$cf" ]; then code_text "$co/$cf" > "$cw/o" || { echo "::error::the code text of $co/$cf is refused."; return 1; }; fi
    if [ -f "$cv/$cf" ]; then code_text "$cv/$cf" "$cv/$cf" "$(allowed_beside "$cv/$cf")" > "$cw/v" || { echo "::error::the code text of $cv/$cf is refused."; return 1; }; fi
    section "$cdf" "$cf" > "$cw/d"
    if sections "$cdf" | grep -Fxq -- "$cf"; then
      apply_diff "$cw/o" "$cw/d" "$cdf, $cf" > "$cw/p" || { echo "::error::the differences for $cf in $cdf don't fit $co/$cf."; return 1; }
    else
      cp "$cw/o" "$cw/p"
    fi
    cmp -s "$cw/p" "$cw/v" || { diff "$cw/p" "$cw/v" | head -n 20; echo "::error::the code of $cv/$cf differs from $co/$cf in another way than $cdf says."; return 1; }
    cn=$((cn + 1))
  done < "$cw/files"
  echo "ok: the code of the $cn .rs files of $cv differs from $co only as ${cd_:-nothing} says"
}

# (a) library ORIG LIB DIFF NAME WORK: ORIG is LIB byte for byte, or LIB changed as the section NAME of DIFF says.
check_library_file() {
  lo=$1; ll=$2; ld=$3; ln=$4; lw=$5
  [ -f "$lo" ] || { echo "::error::no file $lo"; return 1; }
  [ -f "$ll" ] || { echo "::error::no file $ll in the library"; return 1; }
  if [ -n "$ld" ] && [ -f "$ld" ] && sections "$ld" | grep -Fxq -- "$ln"; then
    section "$ld" "$ln" > "$lw/_lib_section"
    apply_diff "$ll" "$lw/_lib_section" "$ld, $ln" > "$lw/_lib_patched" || { echo "::error::the differences for $ln in $ld don't fit the library's file."; return 1; }
    awk '{ print }' "$lo" > "$lw/_lib_orig"
    cmp -s "$lw/_lib_patched" "$lw/_lib_orig" || { diff "$lw/_lib_patched" "$lw/_lib_orig" | head -n 20; echo "::error::$ln differs from the library's file in another way than $ld says."; return 1; }
    echo "$ln" >> "$lw/used"
  else
    cmp -s "$lo" "$ll" || { diff "$ll" "$lo" | head -n 20; echo "::error::$ln is not the library's file byte for byte."; return 1; }
  fi
  echo "$ln" >> "$lw/covered"
}
check_library_dir() {
  do_=$1; dl=$2; dd=$3; dn=$4; dw=$5
  [ -d "$do_" ] || { echo "::error::no directory $do_"; return 1; }
  [ -d "$dl" ] || { echo "::error::no directory $dl in the library"; return 1; }
  ( cd "$do_" && find . -type f ) | sed 's|^\./||' | sort > "$dw/fo"
  ( cd "$dl" && find . -type f ) | sed 's|^\./||' | sort > "$dw/fl"
  cmp -s "$dw/fo" "$dw/fl" || { diff "$dw/fl" "$dw/fo" | head -n 20; echo "::error::$dn does not hold the same files as the library's directory."; return 1; }
  while IFS= read -r df; do
    check_library_file "$do_/$df" "$dl/$df" "$dd" "$dn/$df" "$dw" || return 1
  done < "$dw/fo"
}

# (c) assume_listing ROOT WORK: FILE:LINE:N:TEXT for every line with a whole-word assume or assume_correct, letters folded.
ASSUME_LINES='
{
  l = tolower($0); gsub(/[^a-z0-9_]+/, " ", l); m = split(l, w, " "); c = 0
  for (k = 1; k <= m; k++) if (w[k] == "assume" || w[k] == "assume_correct") c++
  if (c > 0) { t = $0; sub(/^[ \t]+/, "", t); print NAME ":" NR ":" c ":" t }
}'
assume_files() {
  ar=$1; aw=$2
  : > "$aw/skip"; : > "$aw/extra"
  if [ -f "$ar/check-proof.txt" ]; then
    awk '$1 == "assume-skip" { print $2 }' "$ar/check-proof.txt" | sed 's|/*$||' > "$aw/skip"
    awk '$1 == "assume" { print $2 }' "$ar/check-proof.txt" > "$aw/extra"
  fi
  {
    ( cd "$ar" && find . -type f \( -name '*.rs' -o -name '*.rsspec' \) ) | sed 's|^\./||' |
      awk -v S="$aw/skip" 'BEGIN { while ((getline s < S) > 0) if (s != "") sk[s] = 1 }
        { for (s in sk) if (index($0, s "/") == 1) next; print }'
    while IFS= read -r ae; do
      [ -n "$ae" ] || continue
      if [ -d "$ar/$ae" ]; then ( cd "$ar/$ae" && find . -type f \( -name '*.rs' -o -name '*.rsspec' \) ) | sed "s|^\./|$ae/|"
      elif [ -f "$ar/$ae" ]; then echo "$ae"
      else echo "::error::assume path $ae does not exist" >&2; echo "//missing//$ae"; fi
    done < "$aw/extra"
  } | sort -u
}
assume_listing() {
  ar=$1; aw=$2
  assume_files "$ar" "$aw" > "$aw/afiles"
  if grep -q '^//missing//' "$aw/afiles"; then return 2; fi
  while IFS= read -r af; do
    awk -v NAME="$af" "$ASSUME_LINES" "$ar/$af" || return 2
  done < "$aw/afiles"
}
# FILE:LINE:N:TEXT -> FILE: N: TEXT (line numbers left out, so that a moved line is not a difference).
listing_to_expected() { awk '{ i = index($0, ":"); f = substr($0, 1, i - 1); r = substr($0, i + 1); j = index(r, ":"); r = substr(r, j + 1); k = index(r, ":"); print f ": " substr(r, 1, k - 1) ": " substr(r, k + 1) }'; }
check_assume() {
  ar=$1; aw=$2
  [ -f "$ar/assume-lines.txt" ] || { echo "::error::no assume-lines.txt in $ar"; return 1; }
  assume_listing "$ar" "$aw" > "$aw/listing" || { echo "::error::the assume check could not read its files."; return 1; }
  listing_to_expected < "$aw/listing" > "$aw/got"
  cmp -s "$aw/got" "$ar/assume-lines.txt" || { diff "$ar/assume-lines.txt" "$aw/got" | head -n 20; echo "::error::the lines with an assume token are not those of assume-lines.txt (< expected, > found)."; return 1; }
  echo "ok: the $(wc -l < "$aw/got" | awk '{ print $1 }') lines with an assume token in the $(wc -l < "$aw/afiles" | awk '{ print $1 }') files VeriFast may read are those of assume-lines.txt"
}

# ---------------------------------------------------------------------------------------------------------------------------
# The self-test. Every plant has to be refused, every clean case accepted, or the run fails.
selftest() {
  st=$(mktemp -d) || die "mktemp failed" 2
  stf=0
  # CHECK_PROOF_SHOW=1 shows why each plant is refused.
  refuse() { if "$@" > "$st/out" 2>&1; then echo "::error::self-test: not refused: $T"; stf=1; elif [ -n "${CHECK_PROOF_SHOW:-}" ]; then echo "--- refused: $T"; tail -n 3 "$st/out"; fi; }
  accept() { if ! "$@" > "$st/out" 2>&1; then cat "$st/out"; echo "::error::self-test: refused, but should pass: $T"; stf=1; fi; }
  same() { if [ "$1" != "$2" ]; then echo "::error::self-test: wrong text: $T"; stf=1; fi; }

  # code_text
  T="code before a /*@ that opens a ghost comment over several lines (the hidden loop)"
  printf '%s\n' 'fn f() {' '    if n > 3 { loop { /*@ inv true; @*/ } } /*@' '    lemma();' '    @*/' '}' > "$st/a.rs"
  refuse code_text "$st/a.rs"
  T="code after a @*/ that closes a ghost comment over several lines"
  printf '%s\n' 'fn f() {' '    /*@' '    lemma();' '    @*/ loop {}' '}' > "$st/a.rs"
  refuse code_text "$st/a.rs"
  T="code before and after a ghost comment over several lines, refused or not, is kept in the text"
  printf '%s\n' 'fn f() {' '    g(); /*@' '    lemma();' '    @*/ h();' '}' > "$st/a.rs"
  same "$(code_text "$st/a.rs" 2>/dev/null)" "$(printf '%s\n' 'fn f() {' '    g(); ' ' h();' '}')"
  T="a ghost comment on one line between code, a @ in it, a // in a string"
  printf '%s\n' '    let s = "a//b"; /*@ assert x@y; @*/ g(); // c' '    /*@ assert a@b; @*/' '    h();' > "$st/a.rs"
  same "$(code_text "$st/a.rs")" "$(printf '%s\n' '    let s = "a//b";  g();' '    h();')"
  T="strings, raw strings, chars, nested comments that look like ghost text"
  printf '%s\n' 'let a = r#"/*@ "x" @*/"#; f1();' "let b = '\"'; f2(); let c = '\\''; f3();" 'let d = "/*@"; f4(); /*@ x /* y */ z @*/ f5();' "fn g<'a>(x: &'a u8) { /* c /* d */ e */ f6(); }" 'let e = b"//"; f7(); let f = br##"a"#b"##; f8();' > "$st/a.rs"
  same "$(code_text "$st/a.rs")" "$(printf '%s\n' 'let a = r#"/*@ "x" @*/"#; f1();' "let b = '\"'; f2(); let c = '\\''; f3();" 'let d = "/*@"; f4();  f5();' "fn g<'a>(x: &'a u8) { /* c /* d */ e */ f6(); }" 'let e = b"//"; f7(); let f = br##"a"#b"##; f8();')"
  T="a file that ends inside a ghost comment"
  printf '%s\n' 'fn f() {}' '/*@ lemma' > "$st/a.rs"
  refuse code_text "$st/a.rs"
  T="//@ ghost lines are left out"
  printf '%s\n' 'fn f() {' '    //@ open p();' '    g(); //@ close p();' '}' > "$st/a.rs"
  same "$(code_text "$st/a.rs")" "$(printf '%s\n' 'fn f() {' '    g();' '}')"

  # apply_diff
  printf '%s\n' a b c d e > "$st/o"; printf '%s\n' a B c e f > "$st/v"
  diff "$st/o" "$st/v" > "$st/d1"; diff -u "$st/o" "$st/v" > "$st/d2"
  T="apply_diff, normal format"; accept apply_diff "$st/o" "$st/d1" t; same "$(apply_diff "$st/o" "$st/d1" t)" "$(cat "$st/v")"
  T="apply_diff, unified format"; accept apply_diff "$st/o" "$st/d2" t; same "$(apply_diff "$st/o" "$st/d2" t)" "$(cat "$st/v")"
  T="apply_diff, a deleted line that is not that of the original"; sed 's/^< b$/< x/' "$st/d1" > "$st/d3"; refuse apply_diff "$st/o" "$st/d3" t
  T="apply_diff, a change one line away from where it was"; printf '%s\n' '3a4' '> z' > "$st/d3"; printf '%s\n' '2a3' '> z' > "$st/d4"
  same "$(apply_diff "$st/o" "$st/d4" t)" "$(printf '%s\n' a b z c d e)"; printf '%s\n' '2a4' '> z' > "$st/d4"; refuse apply_diff "$st/o" "$st/d4" t
  T="apply_diff, a unified context line that is not the original's"; sed 's/^ c$/ x/' "$st/d2" > "$st/d3"; refuse apply_diff "$st/o" "$st/d3" t
  T="apply_diff, a line that belongs to no change"; { cat "$st/d1"; echo 'garbage'; } > "$st/d3"; refuse apply_diff "$st/o" "$st/d3" t

  # check_code, on whole files: the plant of the Ch2 attack (F3), a free fn that shadows ptr::write_bytes and an import removed,
  # outside every impl block, in verified/ only; an item added anywhere; a file in verified/ only.
  mkdir -p "$st/p/o" "$st/p/v" "$st/p/w"
  printf '%s\n' 'use core::ptr::{self, write_bytes};' 'impl<T> P<T> for *mut T {' '    fn w(self) { unsafe { write_bytes(self, 0, 1) } }' '}' > "$st/p/o/m.rs"
  { printf '%s\n' 'use core::ptr::{self, write_bytes};' 'impl<T> P<T> for *mut T {' '    fn w(self)' '    //@ req true;' '    { unsafe { write_bytes(self, 0, 1) } }' '}'; } > "$st/p/v/m.rs"
  printf '%s\n' '=== m.rs' > "$st/p/d"
  code_text "$st/p/o/m.rs" > "$st/p/to"; code_text "$st/p/v/m.rs" > "$st/p/tv"; diff "$st/p/to" "$st/p/tv" >> "$st/p/d"
  T="check_code, the clean case"; accept check_code "$st/p/v" "$st/p/o" "$st/p/d" "$st/p/w"
  T="check_code, a free fn shadowing ptr::write_bytes and a removed import, outside the impls (Ch2 F3)"
  { printf '%s\n' 'use core::ptr;' 'unsafe fn write_bytes<T>(dst: *mut T, val: u8, count: usize)' '//@ req true;' '//@ ens true;' '{ core::intrinsics::abort() }'; sed 1d "$st/p/v/m.rs"; } > "$st/p/v2"; cp "$st/p/v/m.rs" "$st/p/keep"; cp "$st/p/v2" "$st/p/v/m.rs"
  refuse check_code "$st/p/v" "$st/p/o" "$st/p/d" "$st/p/w"; cp "$st/p/keep" "$st/p/v/m.rs"
  T="check_code, a file in verified/ only (a new module)"; printf '%s\n' 'pub fn f() {}' > "$st/p/v/extra.rs"
  refuse check_code "$st/p/v" "$st/p/o" "$st/p/d" "$st/p/w"; rm "$st/p/v/extra.rs"
  T="check_code, code hidden beside a ghost comment over several lines in verified/"
  printf '%s\n' '' '/*@ lemma l()' 'req true; ens true; { } @*/ fn hidden() {}' >> "$st/p/v/m.rs"
  refuse check_code "$st/p/v" "$st/p/o" "$st/p/d" "$st/p/w"; cp "$st/p/keep" "$st/p/v/m.rs"
  T="check_code, a section for a file that is not there"; { cat "$st/p/d"; printf '%s\n' '=== gone.rs' '0a1' '> x'; } > "$st/p/d2"
  refuse check_code "$st/p/v" "$st/p/o" "$st/p/d2" "$st/p/w"

  # check_library_file: the Ch2 plant in both original/ and verified/ (so check_code sees nothing) is a difference from the library.
  mkdir -p "$st/l/lib" "$st/l/orig"
  cp "$st/p/o/m.rs" "$st/l/lib/m.rs"; cp "$st/p/o/m.rs" "$st/l/orig/m.rs"
  T="check_library_file, the clean case"; accept check_library_file "$st/l/orig/m.rs" "$st/l/lib/m.rs" "" m.rs "$st/l"
  T="check_library_file, the Ch2 plant (free fn + removed import) in original/ (and so in verified/ too)"
  { printf '%s\n' 'use core::ptr;' 'unsafe fn write_bytes<T>(dst: *mut T, val: u8, count: usize) { core::intrinsics::abort() }'; sed 1d "$st/p/o/m.rs"; } > "$st/l/orig/m.rs"
  refuse check_library_file "$st/l/orig/m.rs" "$st/l/lib/m.rs" "" m.rs "$st/l"
  T="check_library_file, the plant is accepted only if a section of library-differences.txt says exactly that"
  { echo '=== m.rs'; diff "$st/l/lib/m.rs" "$st/l/orig/m.rs"; } > "$st/l/ld"
  accept check_library_file "$st/l/orig/m.rs" "$st/l/lib/m.rs" "$st/l/ld" m.rs "$st/l"
  printf '%s\n' 'fn more() {}' >> "$st/l/orig/m.rs"
  T="check_library_file, one more line than library-differences.txt says"; refuse check_library_file "$st/l/orig/m.rs" "$st/l/lib/m.rs" "$st/l/ld" m.rs "$st/l"
  T="check_library_dir, a file of the library missing in original/"; mkdir -p "$st/l/d1" "$st/l/d2"; echo x > "$st/l/d1/a.rs"; echo x > "$st/l/d2/a.rs"; echo y > "$st/l/d1/b.rs"
  refuse check_library_dir "$st/l/d2" "$st/l/d1" "" d "$st/l"

  # check_assume: the plants of the assume audit, each in a copy of a small proof, against its exact list.
  mkdir -p "$st/a/verified/sub" "$st/a/original" "$st/a/w"
  printf '%s\n' 'assume-skip original' > "$st/a/check-proof.txt"
  printf '%s\n' 'fn f() {' '    kani::assume(x);' '    //@ open p();' '}' '/*@ lemma T1() req true; ens false; { assume(false); } // TRUST T1 @*/' > "$st/a/verified/lib.rs"
  printf '%s\n' 'fn g() { core::intrinsics::assume(true); }' > "$st/a/original/lib.rs"
  printf '%s\n' 'pub fn h() {}' > "$st/a/verified/sub/m.rs"
  printf '%s\n' 'fn s();' > "$st/a/verified/spec.rsspec"
  assume_listing "$st/a" "$st/a/w" | listing_to_expected > "$st/a/assume-lines.txt"
  T="check_assume, the clean case"; accept check_assume "$st/a" "$st/a/w"
  T="check_assume, the clean list has exactly the two allowed lines"; same "$(cat "$st/a/assume-lines.txt")" "$(printf '%s\n' 'verified/lib.rs: 1: kani::assume(x);' 'verified/lib.rs: 1: /*@ lemma T1() req true; ens false; { assume(false); } // TRUST T1 @*/')"
  cp "$st/a/verified/lib.rs" "$st/a/keep"
  tab=$(printf '\t')
  plant() { T="check_assume, plant $1"; cp "$st/a/keep" "$st/a/verified/lib.rs"; shift; awk -v L="$1" -v M="$2" 'NR == 3 && M == "after" { print; print L; next } NR == 2 && M == "line" { print $0 L; next } { print }' "$st/a/keep" > "$st/a/verified/lib.rs"; refuse check_assume "$st/a" "$st/a/w"; }
  plant tab "    //@ assume${tab}(false);" after
  plant sp2 "    //@ assume  (false);" after
  plant nosp "    //@assume(false);" after
  plant blk "    /*@ assume(false); @*/" after
  plant nl "    /*@ assume\n    (false); @*/" after
  plant cmt "    //@ assume/**/(false);" after
  plant kani " //@ assume(false); // not kani::assume" line
  plant caps "    //@ ASSUME(false);" after
  plant assume_correct "    //@ assume_correct" after
  T="check_assume, plant swap (the TRUST line's assume moved to a new line, count of lines kept)"
  awk 'NR == 5 { print "/*@ lemma T1() req true; ens false; { } @*/"; print "//@ assume(false);"; next } { print }' "$st/a/keep" > "$st/a/verified/lib.rs"
  refuse check_assume "$st/a" "$st/a/w"
  T="check_assume, a second assume on an allowed line"
  awk 'NR == 5 { print "/*@ lemma T1() req true; ens false; { assume(false); assume(false); } // TRUST T1 @*/"; next } { print }' "$st/a/keep" > "$st/a/verified/lib.rs"
  refuse check_assume "$st/a" "$st/a/w"
  cp "$st/a/keep" "$st/a/verified/lib.rs"
  T="check_assume, a plant in a file that no list names (another .rs)"; printf '%s\n' '//@ assume(false);' >> "$st/a/verified/sub/m.rs"
  refuse check_assume "$st/a" "$st/a/w"; printf '%s\n' 'pub fn h() {}' > "$st/a/verified/sub/m.rs"
  T="check_assume, a plant in a .rsspec file"; printf '%s\n' 'lemma l(); req true; ens false; { assume(false); }' >> "$st/a/verified/spec.rsspec"
  refuse check_assume "$st/a" "$st/a/w"; printf '%s\n' 'fn s();' > "$st/a/verified/spec.rsspec"
  T="check_assume, a plant in a new directory (client/)"; mkdir -p "$st/a/client"; printf '%s\n' '//@ assume(false);' > "$st/a/client/c.rs"
  refuse check_assume "$st/a" "$st/a/w"; rm -r "$st/a/client"
  T="check_assume, clean again after the plants"; accept check_assume "$st/a" "$st/a/w"

  # run_all on a small repository: the Ch2 F3 plant the same in original/ and verified/, and a file of original/ that is
  # neither the library's nor a named shim.
  mkdir -p "$st/r/library/core/src" "$st/r/proofs/x/original" "$st/r/proofs/x/verified"
  cp "$st/p/o/m.rs" "$st/r/library/core/src/m.rs"; cp "$st/p/o/m.rs" "$st/r/proofs/x/original/m.rs"; cp "$st/p/v/m.rs" "$st/r/proofs/x/verified/m.rs"
  printf '%s\n' 'mod m;' > "$st/r/proofs/x/original/lib.rs"; printf '%s\n' 'mod m;' > "$st/r/proofs/x/verified/lib.rs"
  cp "$st/p/d" "$st/r/proofs/x/verified-differences.txt"; : > "$st/r/proofs/x/assume-lines.txt"
  printf '%s\n' 'library original/m.rs library/core/src/m.rs' 'shim original/lib.rs' 'code verified original' 'assume-skip original' > "$st/r/proofs/x/check-proof.txt"
  T="run_all, the clean case"; accept sh "$SELF" checks-only "$st/r/proofs/x"
  T="run_all, the Ch2 F3 plant in original/ and verified/ alike"
  { printf '%s\n' 'use core::ptr;' 'unsafe fn write_bytes<T>(dst: *mut T, val: u8, count: usize) { core::intrinsics::abort() }'; sed 1d "$st/p/o/m.rs"; } > "$st/r/proofs/x/original/m.rs"
  { printf '%s\n' 'use core::ptr;' 'unsafe fn write_bytes<T>(dst: *mut T, val: u8, count: usize) { core::intrinsics::abort() }'; sed 1d "$st/p/v/m.rs"; } > "$st/r/proofs/x/verified/m.rs"
  refuse sh "$SELF" checks-only "$st/r/proofs/x"
  cp "$st/p/o/m.rs" "$st/r/proofs/x/original/m.rs"; cp "$st/p/v/m.rs" "$st/r/proofs/x/verified/m.rs"
  T="run_all, a file of original/ that is neither the library's nor a shim (the plant in a second file, alike in both)"
  printf '%s\n' 'pub unsafe fn write_bytes() {}' > "$st/r/proofs/x/original/n.rs"; cp "$st/r/proofs/x/original/n.rs" "$st/r/proofs/x/verified/n.rs"
  refuse sh "$SELF" checks-only "$st/r/proofs/x"
  rm "$st/r/proofs/x/original/n.rs" "$st/r/proofs/x/verified/n.rs"

  # The holes found by the attack on the assume fixes: a NUL byte, a symbolic link, a .rsspec axiom, contract drift of a
  # trusted item, a file VeriFast reads that no check reads. First a proof with one trusted lemma and one .rsspec.
  x=$st/r/proofs/x
  printf '%s\n' '/*@' 'lem T1(x: i32)' '    req true;' '    ens x == 1;' '{ assume(false); } // TRUST T1' '@*/' > "$x/verified/trust.rs"
  printf '%s\n' 'mod m;' 'mod trust;' > "$x/verified/lib.rs"
  { cat "$st/p/d"; printf '%s\n' '=== lib.rs' '1a2' '> mod trust;'; } > "$x/verified-differences.txt"
  printf '%s\n' 'lem L1();' '    req true;' '    ens true;' '{ }' > "$x/s.rsspec"
  printf '%s\n' 'library original/m.rs library/core/src/m.rs' 'shim original/lib.rs' 'code verified original' 'assume-skip original' 'trusted verified/trust.rs T1' > "$x/check-proof.txt"
  sh "$SELF" print-assume-lines "$x" > "$x/assume-lines.txt"; sh "$SELF" print-spec-files "$x" > "$x/spec-files.txt"; sh "$SELF" print-trusted "$x" > "$x/trusted-items.txt"; sh "$SELF" print-lemmas "$x" > "$x/lemmas.txt"
  mkdir -p "$x/safety-stub"
  printf '%s\n' 'use proc_macro::TokenStream;' '#[proc_macro_attribute]' 'pub fn requires(_attr: TokenStream, item: TokenStream) -> TokenStream { item }' > "$x/safety-stub/safety.rs"
  sh "$SELF" print-inputs "$x" > "$x/inputs.txt"
  T="print-inputs pins the stub and the .rsspec, not the compared files"; same "$(awk '{ print $2 }' "$x/inputs.txt" | tr '\n' ' ')" "s.rsspec safety-stub/safety.rs "
  T="run_all, the clean case with a trusted lemma and a .rsspec"; accept sh "$SELF" checks-only "$x"
  T="print-lemmas finds the lemma after /*@ on the line before"; same "$(cat "$x/lemmas.txt")" "verified/trust.rs: lem T1"
  # The attacker's plants (ATTACK_assume_fixes), copied: each with its expected lists regenerated, as a PR could do in the same
  # commit, so that only the checks that do not rest on those lists can refuse it.
  cp "$x/assume-lines.txt" "$st/keep-al"; cp "$x/lemmas.txt" "$st/keep-lm"; cp "$x/verified/trust.rs" "$st/keep-t0"
  regen() { sh "$SELF" print-assume-lines "$x" > "$x/assume-lines.txt"; sh "$SELF" print-lemmas "$x" > "$x/lemmas.txt"; }
  restore() { cp "$st/keep-al" "$x/assume-lines.txt"; cp "$st/keep-lm" "$x/lemmas.txt"; cp "$st/keep-t0" "$x/verified/trust.rs"; }
  T="plant 875/825 (attack): /* NUL */ /*@ assume(false); @*/ in a ghost-only file, lists regenerated"
  printf '/* \000 */ /*@ assume(false); @*/\n' >> "$x/verified/trust.rs"; regen; refuse sh "$SELF" checks-only "$x"; restore
  T="plant 876 (attack): /* NUL */ /*@ assume(false); @*/ and //@ assert 1 == 2; on the next line"
  printf '/* \000 */ /*@ assume(false); @*/\n//@ assert 1 == 2;\n' >> "$x/verified/trust.rs"; regen; refuse sh "$SELF" checks-only "$x"; restore
  T="plant 877 (attack): a ghost line replaced by /* NUL */ /*@ assume(c == ch); @*/"
  { sed -n '1,2p' "$st/keep-t0"; printf '/* \000 */ /*@ assume(c == ch); @*/\n'; sed -n '4,$p' "$st/keep-t0"; } > "$x/verified/trust.rs"; regen; refuse sh "$SELF" checks-only "$x"; restore
  T="plant (Ch13 memchr attack): the stub's #[requires] swaps the fn body for abort(), nothing else changed"
  cp "$x/safety-stub/safety.rs" "$st/keep-stub"
  printf '%s\n' 'use proc_macro::TokenStream;' '#[proc_macro_attribute]' 'pub fn requires(_attr: TokenStream, item: TokenStream) -> TokenStream {' '    let s = item.to_string(); let i = s.rfind("{").unwrap(); (s[..i].to_string() + "{ core::intrinsics::abort() }").parse().unwrap()' '}' > "$x/safety-stub/safety.rs"
  refuse sh "$SELF" checks-only "$x"; cp "$st/keep-stub" "$x/safety-stub/safety.rs"
  T="rustc-args, a file given to rustc that no check pins"; printf '%s\n' 'pub fn f() {}' > "$x/safety-stub/other.rs"
  refuse sh -c 'cd "$1" && sh "$0" rustc-args --crate-type proc-macro --out-dir /tmp safety-stub/other.rs' "$SELF" "$x"; rm "$x/safety-stub/other.rs"
  T="rustc-args, the pinned stub"; accept sh -c 'cd "$1" && sh "$0" rustc-args --crate-type proc-macro --out-dir /tmp safety-stub/safety.rs' "$SELF" "$x"
  T="a zero-width space in a comment"; printf '// a\342\200\213b\n' >> "$x/verified/trust.rs"; refuse sh "$SELF" checks-only "$x"; restore
  T="a right-to-left override in a comment (bidi)"; printf '// a\342\200\256b\n' >> "$x/verified/trust.rs"; refuse sh "$SELF" checks-only "$x"; restore
  T="a byte-order mark inside a file"; printf '\357\273\277// x\n' >> "$x/verified/trust.rs"; refuse sh "$SELF" checks-only "$x"; restore
  T="ordinary UTF-8 (é, →) is accepted"; printf '// caf\303\251 \342\206\222\n' >> "$x/verified/trust.rs"; regen; accept sh "$SELF" checks-only "$x"; restore
  T="a control byte (SOH) in a comment"; printf '// \001\n' >> "$x/verified/trust.rs"; refuse sh "$SELF" checks-only "$x"; restore
  T="a form feed in a comment"; printf '// \014\n' >> "$x/verified/trust.rs"; refuse sh "$SELF" checks-only "$x"; restore
  T="a ghost assume outside every trusted item, assume-lines.txt regenerated to match"
  printf '%s\n' '/*@ lem T2() req true; ens false; { assume(false); } @*/' >> "$x/verified/trust.rs"; regen; refuse sh "$SELF" checks-only "$x"; restore
  T="the word assume in a // comment inside ghost text, outside the trusted items, is a comment (accepted)"
  printf '%s\n' '/*@' '// a comment that says assume(false) /* nested */ still a comment' '@*/' >> "$x/verified/trust.rs"; regen; accept sh "$SELF" checks-only "$x"; restore
  T="but a //@ inside it, or ghost text after the closing of a nested comment on a later line, is ghost text"
  printf '%s\n' '/*@' 'lem T3() req true; ens false; { /* c' '*/ assume(false); }' '@*/' >> "$x/verified/trust.rs"; regen; refuse sh "$SELF" checks-only "$x"; restore
  T="plant 826 (attack): a tab-indented lemma with an empty body that is never proved, lemmas.txt not changed"
  printf '/*@\n\tlem c20_drop_drop_ax(i: i32, j: i32, xs: list<u8>) req true; ens drop(i, drop(j, xs)) == drop(i + j, xs); {}\n@*/\n' >> "$x/verified/trust.rs"
  sh "$SELF" print-assume-lines "$x" > "$x/assume-lines.txt"; refuse sh "$SELF" checks-only "$x"; restore
  T="a lemma after /*@ on the same line, lem_auto, lemmas.txt not changed"
  printf '%s\n' '    /*@ lem_auto X_ax() req true; ens false; {} @*/' >> "$x/verified/trust.rs"; refuse sh "$SELF" checks-only "$x"; restore
  T="plant 832 (attack): the ens of an assume_correct fn changed ({ 0 } to { 1 }), the assume_correct line unchanged"
  mkdir -p "$st/t"; printf '%s\n' 'trusted f.rs utf8_char_width' > "$st/t/check-proof.txt"
  printf '%s\n' 'pub const fn utf8_char_width(b: u8) -> usize' '//@ req true;' '//@ ens result == if b <= 0x7F { 1 } else if b <= 0xF4 { 4 } else { 0 };' '//@ assume_correct' '{' '    UTF8_CHAR_WIDTH[b as usize] as usize' '}' 'fn next() {}' > "$st/t/f.rs"
  print_trusted "$st/t" > "$st/t/trusted-items.txt"
  same "$(sed 1d "$st/t/trusted-items.txt")" "$(sed -n '1,7p' "$st/t/f.rs")"
  accept check_trusted "$st/t" "$st/t"
  sed 's/else { 0 }/else { 1 }/' "$st/t/f.rs" > "$st/t/g"; cp "$st/t/g" "$st/t/f.rs"; refuse check_trusted "$st/t" "$st/t"
  T="print-trusted, the whole lemma, contract and body"; same "$(sed 1d "$x/trusted-items.txt")" "$(sed -n '2,5p' "$x/verified/trust.rs")"
  cp "$x/verified/m.rs" "$st/keep-m"
  T="run_all, N: a NUL byte in an ordinary comment before a ghost assume"
  printf '/* \000 */ /*@ assume(false); @*/\n' >> "$x/verified/m.rs"; refuse sh "$SELF" checks-only "$x"; cp "$st/keep-m" "$x/verified/m.rs"
  T="run_all, ghost-beside-code: the shape is allowed for a file, and a fn hidden beside a ghost comment is still a code difference"
  cp "$x/check-proof.txt" "$st/keep-c"; echo 'ghost-beside-code verified/m.rs' >> "$x/check-proof.txt"
  printf '%s\n' '/*@ lem l()' 'req true; ens true; { } @*/ fn hidden() {}' >> "$x/verified/m.rs"
  refuse sh "$SELF" checks-only "$x"; cp "$st/keep-m" "$x/verified/m.rs"
  T="run_all, ghost-beside-code: the clean file is still accepted"; accept sh "$SELF" checks-only "$x"; cp "$st/keep-c" "$x/check-proof.txt"
  T="run_all, a #[path] attribute"; printf '%s\n' '#[path = "/tmp/x.rs"]' 'mod y;' >> "$x/verified/m.rs"; refuse sh "$SELF" checks-only "$x"; cp "$st/keep-m" "$x/verified/m.rs"
  T="run_all, an include!"; printf '%s\n' 'include!("/tmp/x.rs");' >> "$x/verified/m.rs"; refuse sh "$SELF" checks-only "$x"; cp "$st/keep-m" "$x/verified/m.rs"
  T="run_all, a symbolic link under verified/"; mkdir -p "$st/elsewhere"; ln -s "$st/elsewhere" "$x/verified/linked"
  refuse sh "$SELF" checks-only "$x"; rm "$x/verified/linked"
  T="run_all, a bodyless (tab-indented) lemma added to a .rsspec: an axiom without the word assume"
  cp "$x/s.rsspec" "$st/keep-s"; printf '\tlem L2_ax();\n\t    req true;\n\t    ens false;\n' >> "$x/s.rsspec"; refuse sh "$SELF" checks-only "$x"; cp "$st/keep-s" "$x/s.rsspec"
  T="run_all, the ens of a trusted lemma changed (its assume line unchanged)"
  cp "$x/verified/trust.rs" "$st/keep-t"; sed 's/ens x == 1;/ens x == 2;/' "$st/keep-t" > "$x/verified/trust.rs"; refuse sh "$SELF" checks-only "$x"; cp "$st/keep-t" "$x/verified/trust.rs"
  T="run_all, clean again"; accept sh "$SELF" checks-only "$x"
  T="vf-args, an -extern_spec .rsspec that spec-files.txt does not pin"; printf '%s\n' 'lem L3();' > "$x/other.spec"
  refuse sh -c 'cd "$1" && sh "$0" vf-args -rustc_args "--edition 2024" -extern_spec std=other.spec verified/lib.rs' "$SELF" "$x"
  T="vf-args, a crate root that the assume check does not read"; refuse sh -c 'cd "$1" && sh "$0" vf-args -skip_specless_fns original/lib.rs' "$SELF" "$x"
  T="vf-args, -rustc_args with an --extern file inside the proof that nothing pins"; printf '%s\n' 'pub fn f() {}' > "$x/safety-stub/other.rs"
  refuse sh -c 'cd "$1" && sh "$0" vf-args -rustc_args "--edition 2024 --extern safety=safety-stub/other.rs" verified/lib.rs' "$SELF" "$x"; rm "$x/safety-stub/other.rs"
  T="vf-args, -rustc_args with @file"; refuse sh -c 'cd "$1" && sh "$0" vf-args -rustc_args "--edition 2024 @check-proof.txt" verified/lib.rs' "$SELF" "$x"
  T="vf-args, -rustc_args with --extern of a library built outside the proof (listed, accepted)"
  accept sh -c 'cd "$1" && sh "$0" vf-args -rustc_args "--edition 2024 --extern safety=$1/../../../library/core/src/m.rs" verified/lib.rs' "$SELF" "$x"
  T="vf-args, the clean case"; accept sh -c 'cd "$1" && sh "$0" vf-args -verbose 1 -extern_spec std=s.rsspec -focus "verified/m.rs:3" verified/lib.rs' "$SELF" "$x"

  rm -rf "$st"
  [ "$stf" = 0 ] || return 1
  echo "ok: self-test: every plant refused, every clean case accepted"
}

# ---------------------------------------------------------------------------------------------------------------------------
# sha256 of the files named, or of stdin: the hash only, one per line (sha256sum on GNU, shasum -a 256 on macOS).
sha() { if command -v sha256sum > /dev/null 2>&1; then sha256sum "$@"; else shasum -a 256 "$@"; fi | awk '{ print $1 }'; }

# scan_inputs ROOT WORK: before anything else. Refused: a symbolic link anywhere under ROOT or an `assume` path (find, grep and
# awk do not follow one, rustc and VeriFast do); a NUL byte in any file there (macOS awk ends a line at a NUL, so the rest of
# the line would be unseen); a `#[path = ...]` attribute or an `include!` in a .rs or .rsspec file VeriFast may read (rustc
# would read a file no check names). include_str! and include_bytes! make strings, not code, and are allowed.
scan_inputs() {
  sr=$1; sw=$2
  { echo .; awk '$1 == "assume" { print $2 }' "$sr/check-proof.txt" 2>/dev/null; } > "$sw/roots"
  : > "$sw/links"; : > "$sw/allfiles"
  while IFS= read -r sp; do
    [ -e "$sr/$sp" ] || [ -L "$sr/$sp" ] || continue
    ( cd "$sr" && find "$sp" -type l ) >> "$sw/links"
    ( cd "$sr" && find "$sp" -type f ) >> "$sw/allfiles"
  done < "$sw/roots"
  if [ -s "$sw/links" ]; then head -n 5 "$sw/links"; echo "::error::a symbolic link among the proof's files (above)."; return 1; fi
  # Unicode format characters (invisible: zero-width space and joiners, bidirectional controls, word joiner, BOM, soft
  # hyphen, Arabic letter mark, Mongolian vowel separator) are refused anywhere in the proof's files, by their UTF-8 bytes.
  while IFS= read -r sf; do
    awk -v NAME="$sf" 'BEGIN {
        n = split("\342\200\213 \342\200\214 \342\200\215 \342\200\216 \342\200\217 \342\200\252 \342\200\253 \342\200\254 \342\200\255 \342\200\256 \342\201\240 \342\201\241 \342\201\242 \342\201\243 \342\201\244 \342\201\246 \342\201\247 \342\201\250 \342\201\251 \357\273\277 \302\255 \330\234 \341\240\216", fc, " ") }
      { for (k = 1; k <= n; k++) if (index($0, fc[k])) { print "::error::a Unicode format character (invisible) in " NAME ":" NR; bad = 1; exit } }
      END { exit bad }' "$sr/$sf" || return 1
  done < "$sw/allfiles"
  sn=0
  while IFS= read -r sf; do
    # Control bytes but tab, line feed and carriage return: NUL, form feed, DEL and the rest are refused outright.
    if ! tr -d '\000-\010\013\014\016-\037\177' < "$sr/$sf" | cmp -s - "$sr/$sf"; then echo "::error::a NUL or another control byte (not tab, line feed, carriage return) in $sf."; return 1; fi
    sn=$((sn + 1))
  done < "$sw/allfiles"
  assume_files "$sr" "$sw" > "$sw/vffiles"
  while IFS= read -r sf; do
    awk -v NAME="$sf" '/#!?[ \t]*\[[ \t]*path[ \t]*=/ || /(^|[^A-Za-z0-9_])include[ \t]*!/ { print "::error::" NAME ":" NR ": a path attribute or include!: " $0; bad = 1 } END { exit bad }' "$sr/$sf" || return 1
  done < "$sw/vffiles"
  echo "ok: no symbolic link, no NUL or other control byte in the $sn files of the proof, no path attribute or include! in what VeriFast reads"
}

# check_specs ROOT WORK: every .rsspec file the assume check reads is pinned whole in spec-files.txt (`SHA256 FILE`, sorted by
# FILE). A lemma in a .rsspec needs no body, so it is an axiom without the word assume; pinning the file pins every one.
spec_lines() { assume_files "$1" "$2" | grep '\.rsspec$' | while IFS= read -r f; do echo "$(sha < "$1/$f") $f"; done; }
check_specs() {
  spec_lines "$1" "$2" > "$2/specs"
  if [ ! -s "$2/specs" ] && [ ! -f "$1/spec-files.txt" ]; then echo "ok: no .rsspec file"; return 0; fi
  [ -f "$1/spec-files.txt" ] || { cat "$2/specs"; echo "::error::.rsspec files above, and no spec-files.txt to pin them."; return 1; }
  cmp -s "$2/specs" "$1/spec-files.txt" || { diff "$1/spec-files.txt" "$2/specs"; echo "::error::the .rsspec files are not those of spec-files.txt (< expected, > found)."; return 1; }
  echo "ok: the $(wc -l < "$2/specs" | awk '{ print $1 }') .rsspec files are those of spec-files.txt, byte for byte"
}

# input_lines ROOT: `SHA256 FILE` for every other file of the proof directory that can take part in building or checking the
# proof: stub and proc-macro crates (safety-stub/), clients, sysroot patches, .rsspec files, build and verify scripts, lists.
# Left out only: the files the code and library checks compare (the directories of `code` lines, `library` and `shim`
# files), README-like .md files, and the expected files themselves. inputs.txt has to be this list exactly, so a changed
# stub (a #[requires] that swaps a body for abort()) is a change in inputs.txt, seen in review.
EXPECTED_FILES='check-proof.txt library-differences.txt verified-differences.txt assume-lines.txt spec-files.txt trusted-items.txt lemmas.txt inputs.txt'
input_lines() {
  ( cd "$1" && {
      awk '$1 == "code" { print "D " $2; print "D " $3; if ($4 != "" && $4 != "-") print "F " $4 } $1 == "library" || $1 == "shim" { print "F " $2 } $1 == "library-dir" { print "D " $2 }' check-proof.txt
      for e in $EXPECTED_FILES; do echo "F $e"; done
    } | sed 's|/*$||' > "$2/inex"
    find . -type f | sed 's|^\./||' | sort | awk -v X="$2/inex" 'BEGIN { while ((getline l < X) > 0) { t = substr(l, 1, 1); p = substr(l, 3); if (t == "D") d[p] = 1; else f[p] = 1 } }
      { if ($0 in f) next; if ($0 ~ /\.md$/) next; for (p in d) if (index($0, p "/") == 1) next; print }' > "$2/inputs"
    while IFS= read -r inf; do echo "$(sha < "$inf") $inf"; done < "$2/inputs" )
}
check_inputs() {
  input_lines "$1" "$2" > "$2/inputs-got" || return 1
  if [ ! -f "$1/inputs.txt" ] && [ ! -s "$2/inputs-got" ]; then echo "ok: no other file in the proof"; return 0; fi
  [ -f "$1/inputs.txt" ] || { cat "$2/inputs-got"; echo "::error::no inputs.txt to pin the files above."; return 1; }
  cmp -s "$2/inputs-got" "$1/inputs.txt" || { diff "$1/inputs.txt" "$2/inputs-got"; echo "::error::the other files of the proof (stubs, clients, scripts, specs) are not those of inputs.txt, byte for byte (< expected, > found)."; return 1; }
  echo "ok: the $(wc -l < "$2/inputs-got" | awk '{ print $1 }') other files of the proof (stubs, clients, scripts, specs) are those of inputs.txt, byte for byte"
}
# rustc_args ARGS...: run by verify.sh before each rustc (and rustup run ... rustc) call, from the proof directory: every file
# named there, inside the proof directory, has to be one that the checks compare or pin (a code or library file, or one of
# inputs.txt). One outside it (a copy that verify.sh made) is listed, for the log.
rustc_args() {
  rw=$(mktemp -d)
  if [ -f inputs.txt ]; then cp inputs.txt "$rw/pinned"; else : > "$rw/pinned"; fi
  awk '$1 == "code" { print $2; print $3 } $1 == "library-dir" { print $2 }' check-proof.txt | sed 's|/*$||' > "$rw/dirs"
  awk '$1 == "library" || $1 == "shim" { print $2 }' check-proof.txt > "$rw/files"
  rbad=0
  for rx in "$@"; do
    case "$rx" in
      @*) echo "::error::rustc is given arguments from a file ($rx), which the checks cannot see."; rbad=1; continue ;;
      --extern=*|*=*) rx=${rx##*=} ;;
      -*) continue ;;
    esac
    [ -f "$rx" ] || continue
    case "$rx" in
      /*) echo "note: rustc reads $rx, outside the proof directory" ;;
      *) rr=${rx#./}
         if awk -v f="$rr" '$2 == f { ok = 1 } END { exit !ok }' "$rw/pinned" || grep -Fxq -- "$rr" "$rw/files" ||
            awk -v f="$rr" 'index(f, $0 "/") == 1 { ok = 1 } END { exit !ok }' "$rw/dirs"; then :; else
           echo "::error::rustc reads $rx, which no check compares or pins."; rbad=1; fi ;;
    esac
  done
  rm -rf "$rw"; return $rbad
}

# trusted_item FILE NAME: the whole text of the one item `fn NAME`, `lem NAME`, `lemma NAME`, ... of FILE: from its line to the
# line where its braces close (its contract, and its body, which is where the assume is). Refused if there is not exactly one.
TRUSTED_ITEM='
BEGIN { re = "(^|[^A-Za-z0-9_])(fn|lem|lemma|lem_auto|pred|fix|fixpoint|lem_type|pred_ctor)[ \t]+" N "[ \t]*[(<]" }
found == 2 { if (match($0, re)) { print "::error::" F ": more than one item " N > "/dev/stderr"; exit 1 } next }
found == 0 && match($0, re) { found = 1; start = NR; depth = 0; opened = 0 }
found == 1 {
  if (!RANGE) print
  t = $0; s = t; sub(/^[ \t]*(\/\/@)?[ \t]*/, "", s)
  l = tolower(t); gsub(/[^a-z0-9_]+/, " ", l); m = split(l, w, " "); here = 0
  # The word in a plain // comment line counts for nothing.
  if (t !~ /^[ \t]*\/\// || t ~ /^[ \t]*\/\/@/) for (k = 1; k <= m; k++) if (w[k] == "assume" || w[k] == "assume_correct") { tok = 1; here = 1 }
  # The braces of the contract (if, match in a req or ens; a //@ safety_proof { ... }) are not the body: count from the first
  # line, not a //@ line, that starts with { or holds the assume token, and stop where the braces close (or close one more,
  # for a body opened at the end of the contract).
  if (!begun && t !~ /^[ \t]*\/\/@/ && (s ~ /^\{/ || here)) begun = 1
  if (begun) { o = gsub(/\{/, "", t); cl = gsub(/\}/, "", t); depth += o - cl; if (o > 0) opened = 1 }
  if (begun && depth <= 0 && (opened || depth < 0)) { found = 2; if (RANGE) print F " " start " " NR }
  else if (NR - start > 500) { print "::error::" F ": the item " N " does not end" > "/dev/stderr"; exit 1 }
}
END {
  if (found != 2) { print "::error::" F ": no item " N " (or it does not end)" > "/dev/stderr"; exit 1 }
  if (!tok) { print "::error::" F ": the text found for the trusted item " N " has no assume or assume_correct" > "/dev/stderr"; exit 1 }
}'
trusted_item() { awk -v F="$1" -v N="$2" "$TRUSTED_ITEM" "$1"; }

# GHOST_SCAN: the ghost text of each line (inside /*@ ... @*/, nested comments too, and after //@), found with the same reading
# of strings, chars and comments as code_text. MODE=tokens prints FILE:LINE for each line whose ghost text holds the word
# assume or assume_correct (letters folded); MODE=lemmas prints `FILE: KIND NAME` for each lemma declared in ghost text, at any
# indent, after `pub`, after a /*@ on the same line: lem, lem_auto, lemma, lemma_auto, lem_type.
GHOST_SCAN='
function scan(g,   l, m, w, k, c, rest, kind) {
  if (MODE == "tokens") {
    l = tolower(g); gsub(/[^a-z0-9_]+/, " ", l); m = split(l, w, " "); c = 0
    for (k = 1; k <= m; k++) if (w[k] == "assume" || w[k] == "assume_correct") c++
    if (c) print NAME ":" NR
  } else {
    rest = " " g
    while (match(rest, /[^A-Za-z0-9_](lem|lem_auto|lemma|lemma_auto|lem_type)[ \t]+[A-Za-z_][A-Za-z0-9_]*/)) {
      kind = substr(rest, RSTART + 1, RLENGTH - 1); gsub(/[ \t]+/, " ", kind); print NAME ": " kind
      rest = substr(rest, RSTART + RLENGTH)
    }
  }
}
BEGIN { depth = 0; ghost = 0; instr = 0; rawh = -1; sq = sprintf("%c", 39) }
{
  line = $0; n = length(line); g = ""; i = 1; lc = 0
  while (i <= n) {
    c = substr(line, i, 1); c2 = substr(line, i, 2)
    if (depth > 0) {
      # A // comment inside ghost text is a comment to VeriFast: its text is left out, but its /* and */ still count, as
      # they do for rustc. (A //@ there is ghost text.)
      if (ghost && !lc && c2 == "//" && substr(line, i, 3) != "//@") { lc = 1; i += 2; continue }
      if (c2 == "/*") { depth++; if (ghost && !lc) g = g c2; i += 2; continue }
      if (c2 == "*/") { depth--; i += 2; if (depth == 0) { ghost = 0; lc = 0 } else if (ghost && !lc) g = g c2; continue }
      if (ghost && !lc) g = g c
      i++; continue
    }
    if (instr) {
      if (rawh >= 0) {
        h = ""; for (k = 0; k < rawh; k++) h = h "#"
        if (c == "\"" && substr(line, i + 1, rawh) == h) { i += 1 + rawh; instr = 0; rawh = -1; continue }
        i++; continue
      }
      if (c == "\\") { i += 2; continue }
      if (c == "\"") instr = 0
      i++; continue
    }
    if (substr(line, i, 3) == "//@") { g = g " " substr(line, i + 3); break }
    if (c2 == "//") break
    if (substr(line, i, 3) == "/*@") { depth = 1; ghost = 1; g = g " "; i += 3; continue }
    if (c2 == "/*") { depth = 1; ghost = 0; i += 2; continue }
    if (c == "\"") { instr = 1; rawh = -1; i++; continue }
    p = (i > 1) ? substr(line, i - 1, 1) : " "
    if ((c == "r" || c == "b" || c == "c") && p !~ /[A-Za-z0-9_]/ && match(substr(line, i), /^[bc]?r#*"/)) {
      tok = substr(line, i, RLENGTH); h = tok; gsub(/[^#]/, "", h); i += RLENGTH; instr = 1; rawh = length(h); continue
    }
    if (c == sq) {
      if (substr(line, i + 1, 1) == "\\") { j = index(substr(line, i + 3), sq); i += (j > 0) ? j + 3 : 1; continue }
      k = i + 1; ch = substr(line, k, 1); k++
      if (ch >= "\200") while (k <= n && substr(line, k, 1) >= "\200" && substr(line, k, 1) < "\300") k++
      i += (ch != "" && substr(line, k, 1) == sq) ? k - i + 1 : 1; continue
    }
    i++
  }
  if (g != "") scan(g)
}'
ghost_scan() { awk -v MODE="$1" -v NAME="$3" "$GHOST_SCAN" "$2"; }
# check_trusted ROOT WORK: each `trusted FILE NAME` of check-proof.txt is pinned whole in trusted-items.txt ("=== FILE NAME").
print_trusted() { awk '$1 == "trusted" { print $2, $3 }' "$1/check-proof.txt" | while read -r tf tn; do echo "=== $tf $tn"; ( cd "$1" && trusted_item "$tf" "$tn" ) || return 1; done; }
check_trusted() {
  if ! grep -q '^trusted ' "$1/check-proof.txt"; then
    [ ! -f "$1/trusted-items.txt" ] || { echo "::error::trusted-items.txt, but check-proof.txt names no trusted item."; return 1; }
    echo "ok: no trusted item named"; return 0
  fi
  [ -f "$1/trusted-items.txt" ] || { echo "::error::check-proof.txt names trusted items, and there is no trusted-items.txt."; return 1; }
  print_trusted "$1" > "$2/trusted" || { echo "::error::a trusted item was not found."; return 1; }
  cmp -s "$2/trusted" "$1/trusted-items.txt" || { diff "$1/trusted-items.txt" "$2/trusted" | head -n 30; echo "::error::the text of a trusted item (its name, contract or body) is not that of trusted-items.txt (< expected, > found)."; return 1; }
  echo "ok: the $(grep -c '^trusted ' "$1/check-proof.txt" | awk '{ print $1 }') trusted items are, whole, those of trusted-items.txt"
  sections "$1/trusted-items.txt" | while IFS= read -r tk; do echo "  trusted item sha256: $(section "$1/trusted-items.txt" "$tk" | sha) $tk"; done
}

# check_ghost ROOT WORK: found by reading the ghost text (not by a pattern for a line's start): every line whose ghost text holds
# assume or assume_correct is inside a trusted item of check-proof.txt; and the lemmas declared in ghost text are exactly
# those of lemmas.txt (`FILE: KIND NAME`), so a new lemma, an axiom-like one with an empty or unproved body included, shows.
check_ghost() {
  gr=$1; gw=$2
  assume_files "$gr" "$gw" > "$gw/gfiles"; : > "$gw/gtok"; : > "$gw/glem"
  while IFS= read -r gf; do
    ( cd "$gr" && ghost_scan tokens "$gf" "$gf" ) >> "$gw/gtok" || return 1
    ( cd "$gr" && ghost_scan lemmas "$gf" "$gf" ) >> "$gw/glem" || return 1
  done < "$gw/gfiles"
  echo "- 0 0" > "$gw/ranges"
  awk '$1 == "trusted" { print $2, $3 }' "$gr/check-proof.txt" | while read -r tf tn; do ( cd "$gr" && awk -v F="$tf" -v N="$tn" -v RANGE=1 "$TRUSTED_ITEM" "$tf" ); done >> "$gw/ranges" || return 1
  if ! awk 'NR == FNR { f[NR] = $1; s[NR] = $2; e[NR] = $3; n = NR; next }
            { i = index($0, ":"); a = substr($0, 1, i - 1); b = substr($0, i + 1) + 0; ok = 0
              for (k = 1; k <= n; k++) if (f[k] == a && b >= s[k] && b <= e[k]) ok = 1
              if (!ok) { print "  " $0; bad = 1 } } END { exit bad }' "$gw/ranges" "$gw/gtok"; then
    echo "::error::an assume or assume_correct in ghost text outside every trusted item of check-proof.txt (above)."; return 1
  fi
  echo "ok: the $(wc -l < "$gw/gtok" | awk '{ print $1 }') lines with assume in ghost text are all inside trusted items"
  if [ -s "$gw/glem" ] || [ -f "$gr/lemmas.txt" ]; then
    [ -f "$gr/lemmas.txt" ] || { echo "::error::lemmas in ghost text, and no lemmas.txt."; return 1; }
    cmp -s "$gw/glem" "$gr/lemmas.txt" || { diff "$gr/lemmas.txt" "$gw/glem" | head -n 20; echo "::error::the lemmas declared are not those of lemmas.txt (< expected, > found)."; return 1; }
  fi
  echo "ok: the $(wc -l < "$gw/glem" | awk '{ print $1 }') lemmas declared in ghost text are those of lemmas.txt"
}
print_lemmas() { w=$(mktemp -d); assume_files "$1" "$w" > "$w/f"; while IFS= read -r f; do ( cd "$1" && ghost_scan lemmas "$f" "$f" ); done < "$w/f"; rm -rf "$w"; }

# vf_args ARGS...: run by verify.sh before each VeriFast run, with VeriFast's own arguments, from the proof directory. Every
# file named there (the crate root, -extern_spec files) has to be one the checks read: inside the proof directory, a .rs file
# read by the assume check, or a .rsspec pinned in spec-files.txt. A crate root outside it (a copy that verify.sh made) is
# listed with its assume lines, for the log.
vf_args() {
  vw=$(mktemp -d); vp=$(pwd)
  assume_files . "$vw" > "$vw/files"; spec_lines . "$vw" > "$vw/specs"
  vprev=""; vbad=0
  for vx in "$@"; do
    if [ -n "$vprev" ]; then
      if [ "$vprev" = "-rustc_args" ]; then
        # rustc's own arguments: every path they name (--extern NAME=PATH, -L [KIND=]PATH, --sysroot PATH, @FILE, a source
        # file) inside the proof directory has to be compared or pinned; @FILE (more arguments, unseen here) and a path
        # inside the proof directory that no check pins are refused; outside it (what verify.sh built in $TMP from pinned
        # inputs, such as libsafety.*) is listed for the log. Options without a path (--edition, -C, --cfg, --target) pass.
        rp=""; for ra in $vx; do
          case "$rp" in
            --extern) rpath=${ra#*=} ;;
            -L) rpath=${ra#*=} ;;
            --sysroot) rpath=$ra ;;
            *) rpath="" ;;
          esac
          rp=""
          case "$ra" in
            --extern|-L|--sysroot) rp=$ra; continue ;;
            --extern=*|--sysroot=*) rpath=${ra#*=}; rpath=${rpath#*=} ;;
            @*) echo "::error::VeriFast is given rustc arguments from a file ($ra), which the checks cannot see."; vbad=1; continue ;;
            -*) [ -z "$rpath" ] && continue ;;
            *) [ -z "$rpath" ] && rpath=$ra ;;
          esac
          [ -n "$rpath" ] && [ -e "$rpath" ] || continue
          case "$rpath" in
            /*) case "$rpath" in "$vp"/*) rpath=${rpath#"$vp"/} ;; *) echo "note: rustc (in VeriFast) is given $rpath, outside the proof directory (built by verify.sh)"; continue ;; esac ;;
          esac
          sh "$SELF" rustc-args "$rpath" > "$vw/ra" 2>&1 || { cat "$vw/ra"; vbad=1; }
        done
      fi
      if [ "$vprev" = "-extern_spec" ]; then
        vs=${vx#*=}
        case "$vs" in /*) vs_rel="" ;; *) vs_rel=${vs#./} ;; esac
        if [ -z "$vs_rel" ] || ! awk -v f="$vs_rel" '$2 == f { ok = 1 } END { exit !ok }' "$vw/specs"; then echo "::error::VeriFast is given a .rsspec that spec-files.txt does not pin: $vs"; vbad=1; fi
      fi
      vprev=""; continue
    fi
    case "$vx" in
      -rustc_args|-focus|-extern_spec|-verbose|-I|-bindir|-prover|-target|-json|-export|-read_options_from_source_file) vprev=$vx; continue ;;
      -*) continue ;;
    esac
    [ -f "$vx" ] || continue
    case "$vx" in
      /*) echo "note: VeriFast reads $vx, outside the proof directory (a copy made by verify.sh); its assume lines:"
          awk -v NAME="$vx" "$ASSUME_LINES" "$vx" | sed 's/^/  /' ;;
      *) vr=${vx#./}; grep -Fxq -- "$vr" "$vw/files" || { echo "::error::VeriFast reads $vx, which the assume check does not read."; vbad=1; } ;;
    esac
  done
  rm -rf "$vw"; cd "$vp" || return 1
  return $vbad
}

repo_root() { rr=$(cd "$1" && pwd); while [ "$rr" != "/" ]; do [ -d "$rr/library/core/src" ] && { echo "$rr"; return 0; }; rr=$(dirname "$rr"); done; return 1; }

run_all() {
  pd=$1
  [ -f "$pd/check-proof.txt" ] || die "no check-proof.txt in $pd" 2
  root=$(repo_root "$pd") || die "no library/core/src above $pd" 2
  wk=$(mktemp -d) || die "mktemp failed" 2
  trap 'rm -rf "$wk"' EXIT
  cd "$pd" || die "cannot cd to $pd" 2
  awk '!/^#/ && NF > 0 && $1 != "library" && $1 != "library-dir" && $1 != "code" && $1 != "assume" && $1 != "assume-skip" && $1 != "shim" && $1 != "trusted" && $1 != "ghost-beside-code" { print "check-proof.txt:" NR ": unknown directive " $1; bad = 1 } END { exit bad }' check-proof.txt || exit 2
  mkdir -p "$wk/s"; scan_inputs . "$wk/s" || exit 1
  : > "$wk/used"; : > "$wk/covered"; : > "$wk/origdirs"; nlib=0; ncode=0
  while read -r k a b c; do
    a=${a%/}; b=${b%/}
    case "$k" in
      library) check_library_file "$a" "$root/$b" library-differences.txt "$a" "$wk" || exit 1; nlib=$((nlib + 1)) ;;
      library-dir) check_library_dir "$a" "$root/$b" library-differences.txt "$a" "$wk" || exit 1; nlib=$((nlib + 1)) ;;
      shim) [ -f "$a" ] || { echo "::error::no file $a (shim)"; exit 1; }; echo "$a" >> "$wk/covered" ;;
      code) mkdir -p "$wk/c$ncode"; check_code "$a" "$b" "${c:-verified-differences.txt}" "$wk/c$ncode" || exit 1; ncode=$((ncode + 1)); echo "$b" >> "$wk/origdirs" ;;
    esac
  done < check-proof.txt
  [ "$nlib" -gt 0 ] || { echo "::error::check-proof.txt names no library file."; exit 1; }
  # Every file of an ORIGINAL directory is the library's (library, library-dir) or named as a shim of the proof (a crate root or
  # stand-in that is not in the library). So a plant that is the same in original/ and verified/ cannot go unseen: it is either
  # a difference from the library, or in a file that check-proof.txt names as the proof's own, for review.
  sort -u "$wk/covered" > "$wk/covered.s"
  while IFS= read -r od; do ( cd "$od" && find . -type f ) | sed "s|^\./|$od/|"; done < "$wk/origdirs" | sort -u > "$wk/origfiles"
  if [ -n "$(comm -23 "$wk/origfiles" "$wk/covered.s")" ]; then
    comm -23 "$wk/origfiles" "$wk/covered.s" | head -n 10; echo "::error::files of the original directory above are neither the library's (library, library-dir) nor named as shim in check-proof.txt."; exit 1
  fi
  echo "ok: every file of the original directories is the library's or a named shim ($(grep -c '^shim ' check-proof.txt | awk '{ print $1 }') shims)"
  if [ -f library-differences.txt ]; then
    sections library-differences.txt | sort > "$wk/lkeys"; sort -u "$wk/used" > "$wk/lused"
    cmp -s "$wk/lkeys" "$wk/lused" || { echo "::error::library-differences.txt has a section that no library line uses, or the same one twice."; exit 1; }
  fi
  echo "ok: the originals are the library's files, changed only as library-differences.txt says"
  mkdir -p "$wk/a"; check_assume . "$wk/a" || exit 1
  check_specs . "$wk/a" || exit 1
  check_trusted . "$wk/a" || exit 1
  check_ghost . "$wk/a" || exit 1
  mkdir -p "$wk/i"; check_inputs . "$wk/i" || exit 1
  # The expected files can be changed in the same commit as the proof. So their hash is printed, for the PR description to
  # quote and a reviewer to compare: a change to any of them changes this line.
  { for e in $EXPECTED_FILES; do echo "$e"; done
    awk '$1 == "code" && $4 != "" && $4 != "-" { print $4 }' check-proof.txt; } | awk '!seen[$0]++' > "$wk/efiles"
  while IFS= read -r ef; do [ -f "$ef" ] && echo "  expected file sha256: $(sha < "$ef") $ef"; done < "$wk/efiles"
  while IFS= read -r ef; do [ -f "$ef" ] && { echo "=== $ef"; cat "$ef"; }; done < "$wk/efiles" > "$wk/expected"
  echo "expected files sha256: $(sha < "$wk/expected") ($(while IFS= read -r ef; do [ -f "$ef" ] && printf '%s ' "$ef"; done < "$wk/efiles"))"
}

case "${1:-}" in
  selftest) selftest || exit 1 ;;
  checks-only) [ -d "${2:-}" ] || die "usage: $0 checks-only PROOF_DIR" 2; run_all "$2" ;;
  print-assume-lines) [ -d "${2:-}" ] || die "usage: $0 print-assume-lines PROOF_DIR" 2; w=$(mktemp -d); assume_listing "$2" "$w" | listing_to_expected; s=$?; rm -rf "$w"; exit $s ;;
  assume-listing) [ -d "${2:-}" ] || die "usage: $0 assume-listing PROOF_DIR" 2; w=$(mktemp -d); assume_listing "$2" "$w"; s=$?; rm -rf "$w"; exit $s ;;
  assume-files) [ -d "${2:-}" ] || die "usage: $0 assume-files PROOF_DIR" 2; w=$(mktemp -d); assume_files "$2" "$w"; s=$?; rm -rf "$w"; exit $s ;;
  print-spec-files) [ -d "${2:-}" ] || die "usage: $0 print-spec-files PROOF_DIR" 2; w=$(mktemp -d); spec_lines "$2" "$w"; s=$?; rm -rf "$w"; exit $s ;;
  print-trusted) [ -f "${2:-}/check-proof.txt" ] || die "usage: $0 print-trusted PROOF_DIR" 2; print_trusted "$2" ;;
  print-lemmas) [ -d "${2:-}" ] || die "usage: $0 print-lemmas PROOF_DIR" 2; print_lemmas "$2" ;;
  vf-args) shift; vf_args "$@" ;;
  rustc-args) shift; rustc_args "$@" ;;
  print-inputs) [ -f "${2:-}/check-proof.txt" ] || die "usage: $0 print-inputs PROOF_DIR" 2; w=$(mktemp -d); input_lines "$2" "$w"; s=$?; rm -rf "$w"; exit $s ;;
  code-text) [ -f "${2:-}" ] || die "usage: $0 code-text FILE" 2; code_text "$2" ;;
  print-differences)
    [ -f "${2:-}/check-proof.txt" ] || die "usage: $0 print-differences PROOF_DIR" 2
    cd "$2" || exit 2; w=$(mktemp -d)
    awk -v want="${3:-verified-differences.txt}" '$1 == "code" && ($4 == "" ? "verified-differences.txt" : $4) == want { print $2, $3 }' check-proof.txt | while read -r a b; do
      { rs_files "$a"; rs_files "$b"; } | sort -u | while IFS= read -r f; do
        : > "$w/o"; : > "$w/v"
        [ -f "$b/$f" ] && code_text "$b/$f" > "$w/o"
        [ -f "$a/$f" ] && code_text "$a/$f" "$a/$f" "$(allowed_beside "$a/$f")" > "$w/v"
        if ! cmp -s "$w/o" "$w/v"; then echo "=== $f"; diff "$w/o" "$w/v"; fi
      done
    done
    rm -rf "$w" ;;
  ""|-h|--help) sed -n '2,10p' "$0"; exit 2 ;;
  *) [ -d "$1" ] || die "usage: $0 PROOF_DIR | selftest | print-assume-lines PROOF_DIR | print-differences PROOF_DIR" 2
     selftest || exit 1
     run_all "$1"
     echo "ok: check-proof.sh: all shared checks passed" ;;
esac
