set -e

# Challenge 13 (CStr). Put the `bin` directory of the VeriFast that build-verifast.sh builds (README.md) on the PATH. `rustc`
# below has to be the Rust toolchain of that VeriFast, nightly-2026-09-25: with rustup, RUSTUP_TOOLCHAIN selects it; without,
# put that toolchain's `bin` first on the PATH.
export RUSTUP_TOOLCHAIN=${RUSTUP_TOOLCHAIN:-nightly-2026-09-25}
# The proof is for aarch64-unknown-linux-gnu, where c_char is u8. The trusted contract of C's strlen (README.md, "Trusted
# text") is stated for that target only, so no other target is taken.
VFTARGET=aarch64-unknown-linux-gnu

cd "$(dirname "$0")"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }
sha256() { if command -v sha256sum > /dev/null; then sha256sum; else shasum -a 256; fi | awk '{ print $1 }'; }
# PRINT_ASSUME_LINES, PRINT_TRUSTED and PRINT_CODE_DIFF (below) print an expected text on file descriptor 3 = standard output;
# the other output then goes to standard error.
exec 3>&1
if [ -n "${PRINT_ASSUME_LINES:-}${PRINT_TRUSTED:-}${PRINT_CODE_DIFF:-}" ]; then exec 1>&2; fi

# ---- The files: no symlink, plain names, no control byte ----
# Every file of this proof and of ../c_str.rs-negative: no symlink, a name of [A-Za-z0-9._/-] only, and no control byte but
# tab, line feed and carriage return. A NUL ends a line for some awk (macOS's), so the text after it would be hidden from the
# checks below, while rustc takes a NUL in a comment and VeriFast then reads the ghost code after it.
inputs_ok() { # DIR...: prints why, and fails, if one is not so
  L=$(find "$@" -type l)
  [ -z "$L" ] || { echo "a symlink: $L"; return 1; }
  find "$@" -type f > "$TMP/files"
  [ "$(find "$@" ! -type d ! -type f)" = "" ] || { echo "a file that is not a plain file or a directory"; return 1; }
  if LC_ALL=C grep -v '^[A-Za-z0-9._/-]*$' "$TMP/files" > /dev/null; then echo "a file name with another character"; return 1; fi
  while IFS= read -r F; do
    [ -f "$F" ] || { echo "not a file: $F"; return 1; }
    LC_ALL=C tr -d '\000-\010\013\014\016-\037\177' < "$F" | cmp -s - "$F" || { echo "a control byte in $F"; return 1; }
    [ "$(LC_ALL=C awk "$OTHER_THAN_KNOWN_UTF8" "$F" | LC_ALL=C tr -d '\000-\177' | wc -c | tr -d ' ')" = 0 ] || { echo "a non-ASCII character other than the known six in $F"; return 1; }
  done < "$TMP/files"
}
# Non-ASCII text: only the six characters the library's file and README.md have (— … U+FFFD and three emoji in comments) are
# taken. OTHER_THAN_KNOWN_UTF8 prints each line with those six taken out; any byte >= 0x80 left is refused. So a zero-width
# space, a bidi control, a no-break space, any other format character or look-alike letter is refused before VeriFast runs.
KNOWN_UTF8=$(printf '%s ' "$(printf '\342\200\224')" "$(printf '\342\200\246')" "$(printf '\357\277\275')" \
  "$(printf '\360\237\222\200')" "$(printf '\360\237\232\250')" "$(printf '\360\237\231\217')")
OTHER_THAN_KNOWN_UTF8='
BEGIN { n = split(ENVIRON["KNOWN_UTF8"], k, " ") }
{ s = $0; for (j = 1; j <= n; j++) { t = ""; while ((p = index(s, k[j])) > 0) { t = t substr(s, 1, p - 1); s = substr(s, p + length(k[j])) } s = t s } print s }'
export KNOWN_UTF8
WHY=$(inputs_ok . ../c_str.rs-negative) || stop "The files: $WHY"
echo "ok: no symlink, no odd file name, no control byte but tab, line feed and carriage return, no other non-ASCII character than six known ones"

# ---- What VeriFast reads: the assume check ----
# VeriFast reads the crate verified/ (rustc's list of its files is checked below to be verified/lib.rs and
# verified/ffi/c_str.rs), the proc macro of safety-stub/, and its own specs (bin/rust of the VeriFast commit, which
# build-verifast.sh pins by its Git tree). assume_lines lists every line of every file under verified/ and safety-stub/ that
# holds the word assume or assume_correct, as `FILE: N: LINE`, N the number of such words on the line. A word is a longest
# run of [A-Za-z0-9_], letters taken in either case; what is beside it (a tab, two spaces, a line break, a comment) does not
# matter, and no comment is taken out first. The list has to be expected-assume-lines.txt exactly, so a new assume, a second
# one on a line that has one, or an assume put in for another one taken out, is refused.
ASSUME_LINES='{
  s = tolower($0); n = 0
  while (match(s, /[a-z0-9_]+/)) {
    w = substr(s, RSTART, RLENGTH); if (w == "assume" || w == "assume_correct") n++
    s = substr(s, RSTART + RLENGTH)
  }
  if (n) print F ": " n ": " $0
}'
assume_lines() { # DIR (with verified/ and safety-stub/ in it)
  (cd "$1" && find verified safety-stub -type f | LC_ALL=C sort) | while IFS= read -r F; do
    LC_ALL=C awk -v F="$F" "$ASSUME_LINES" "$1/$F"
  done
}
assume_ok() { # DIR: the inputs check, then the list
  inputs_ok "$1/verified" "$1/safety-stub" > /dev/null || return 1
  assume_lines "$1" > "$TMP/assume-lines" && cmp -s "$TMP/assume-lines" expected-assume-lines.txt
}
# PRINT_ASSUME_LINES=1 prints the list (to write expected-assume-lines.txt), and checks nothing else.
if [ -n "${PRINT_ASSUME_LINES:-}" ]; then assume_lines . >&3; exit 0; fi

# The trusted fn c_strlen__VeriFast_trusted: its whole text (signature, req, ens, on_unwind_ens, assume_correct and body), and
# the definition of is_cstr, which its contract uses, are pinned by SHA-256. A change of a word of either is refused.
TRUSTED_SHA256=9f2a756bc6230f63b964e31576bf63956d42d0ed70cd981df56bfe184e585779
IS_CSTR_SHA256=a29a2a8cc5e1f016d40d52d6d4c0bb808619eaa1af704426e97bbf70f7524c6e
item_text() { # FILE FIRST-LINE-PATTERN: from the one line that matches to the next line `}`
  awk -v pat="$2" 'index($0, pat) == 1 { p = 1; n++ } p { print } p && /^}$/ { p = 0 } END { if (n != 1) exit 1 }' "$1"
}
trusted_ok() { # DIR
  T=$(item_text "$1/verified/ffi/c_str.rs" 'unsafe fn c_strlen__VeriFast_trusted(') || return 1
  [ "$(printf '%s\n' "$T" | sha256)" = "$TRUSTED_SHA256" ] || return 1
  T=$(item_text "$1/verified/ffi/c_str.rs" 'fix is_cstr(') || return 1
  [ "$(printf '%s\n' "$T" | sha256)" = "$IS_CSTR_SHA256" ]
}
# Everything else that takes part in compiling the crate VeriFast reads. The two command lines are below: `rustc
# --crate-type proc-macro safety-stub/safety.rs` (its dep-info must list that one file) and `verifast -rustc_args "... --extern
# safety=<that proc macro> ..." verified/lib.rs` (its dep-info: lib.rs and ffi/c_str.rs). There is no build script, no Cargo
# and no other --extern; the rest is the Rust toolchain (nightly-2026-09-25, whose manifest build-verifast.sh pins) and
# VeriFast's own files (pinned by its Git tree). The proc macro runs on the items it is attached to (#[requires] on strlen,
# from_ptr and from_bytes_with_nul_unchecked) and could rewrite their bodies, so its source is pinned whole by SHA-256, and
# safety-stub/ must hold nothing else. ../c_str.rs-negative/verify.sh checks the same value (it reads it from here).
SAFETY_STUB_SHA256=44865874324517aea358bea671ea60d41fe602a8367f1977deda05c872fa70aa
stub_ok() { # DIR
  [ "$(cd "$1/safety-stub" && find . ! -type d)" = "./safety.rs" ] || return 1
  [ "$(sha256 < "$1/safety-stub/safety.rs")" = "$SAFETY_STUB_SHA256" ]
}
# PRINT_TRUSTED=1 prints the two texts and their SHA-256, and the SHA-256 of safety-stub/safety.rs (to write the values
# above), and checks nothing else.
if [ -n "${PRINT_TRUSTED:-}" ]; then
  for P in 'unsafe fn c_strlen__VeriFast_trusted(' 'fix is_cstr('; do
    item_text verified/ffi/c_str.rs "$P"; echo "sha256: $(item_text verified/ffi/c_str.rs "$P" | sha256)"
  done >&3
  echo "safety-stub/safety.rs sha256: $(sha256 < safety-stub/safety.rs)" >&3
  exit 0
fi

assume_ok . || { diff expected-assume-lines.txt "$TMP/assume-lines" || true; stop "The lines with an assume are not those of expected-assume-lines.txt."; }
trusted_ok . || stop "c_strlen__VeriFast_trusted or is_cstr is not the pinned text (README.md, Trusted text)."
stub_ok . || stop "safety-stub/ is not the pinned safety.rs alone (a proc macro could rewrite the bodies VeriFast verifies)."
# The one assume_correct is on c_strlen__VeriFast_trusted (the line 4 after its head), as the list above says.
FNLINE=$(grep -n '^unsafe fn c_strlen__VeriFast_trusted(' verified/ffi/c_str.rs | cut -d: -f1)
[ -n "$FNLINE" ] && [ "$(sed -n "$((FNLINE + 4))p" verified/ffi/c_str.rs)" = '//@ assume_correct' ] || stop "The assume_correct is not on c_strlen__VeriFast_trusted."
echo "ok: the lines with an assume are those of expected-assume-lines.txt; the trusted texts and safety-stub/safety.rs are the pinned ones"

# A test of the two checks, on copies of the proof (which has just passed them): each plant must be refused.
mkdir "$TMP/st"
fresh() { rm -rf "$TMP/st/verified" "$TMP/st/safety-stub"; cp -R verified safety-stub "$TMP/st/"; }
C=$TMP/st/verified/ffi/c_str.rs
edit_line() { # OLD NEW: in $C, the line OLD (exactly) becomes NEW
  awk -v o="$1" -v n="$2" '$0 == o { print n; k++; next } { print } END { if (k != 1) exit 1 }' "$C" > "$TMP/edit" || stop "self-test: no line $1"
  cat "$TMP/edit" > "$C"
}
fresh
assume_ok "$TMP/st" || stop "self-test: the assume check refuses the proof's own copy."
trusted_ok "$TMP/st" || stop "self-test: the trusted texts of the proof's own copy differ from the pinned ones."
for PLANT in tab sp2 nosp blk nl cmt caps cr nul kani second swap other-file rsspec stub; do
  fresh
  case $PLANT in
    tab) printf '//@ assume\t(false);\n' >> "$C" ;;
    sp2) printf '//@ assume  (false);\n' >> "$C" ;;
    nosp) printf '//@assume(false);\n' >> "$C" ;;
    blk) printf '/*@ assume(false); @*/\n' >> "$C" ;;
    nl) printf '/*@ assume\n(false); @*/\n' >> "$C" ;;
    cmt) printf '//@ assume/**/(false);\n' >> "$C" ;;
    caps) printf '//@ ASSUME(false);\n' >> "$C" ;;
    cr) printf '//@ assume\r(false);\n' >> "$C" ;;
    nul) printf '/* \000 */ /*@ assume(false); @*/\n' >> "$C" ;;
    kani) edit_line '        kani::assume(start < len);' '        kani::assume(start < len); //@ assume(false);' ;;
    second) edit_line '//@ assume_correct' '//@ assume_correct /*@ assume(false); @*/' ;;
    swap) edit_line '        // the nul terminator, which is guaranteed to exist, we can assume that' '        // the nul terminator, which is guaranteed to exist, we can take it that'
          printf '//@ assume(false);\n' >> "$C" ;;
    other-file) printf '//@ assume(false);\n' > "$TMP/st/verified/ffi/other.rs" ;;
    rsspec) printf 'lem x()\n    req true;\n    ens false;\n{ assume(false); }\n' > "$TMP/st/verified/x.rsspec" ;;
    stub) printf '// assume\n' >> "$TMP/st/safety-stub/safety.rs" ;;
  esac
  if assume_ok "$TMP/st"; then stop "self-test: the assume check takes the plant $PLANT."; fi
done
for PLANT in ens req is_cstr; do
  fresh
  case $PLANT in
    ens) edit_line '//@ ens [f]s[..n] |-> bs &*& result == n - 1;' '//@ ens [f]s[..n] |-> bs &*& result == n;' ;;
    req) edit_line '//@ req [?f]s[..?n] |-> ?bs &*& is_cstr(bs) == true;' '//@ req [?f]s[..?n] |-> ?bs;' ;;
    is_cstr) edit_line '        cons(b, bs0) => if b == 0 { bs0 == nil } else { is_cstr(bs0) }' '        cons(b, bs0) => if b == 0 { true } else { is_cstr(bs0) }' ;;
  esac
  if trusted_ok "$TMP/st"; then stop "self-test: the trusted-text pin takes the plant $PLANT."; fi
done
# The proc macro: a #[requires] that swaps from_ptr's body for abort() (an attack that once passed every other check, with a
# false ens and padding to the statement counts), a second file (a build script), and the same text with a space more.
S=$TMP/st/safety-stub/safety.rs
for PLANT in rewrite-body build-script space; do
  fresh
  case $PLANT in
    rewrite-body)
      awk '$0 == "pub fn requires(_attr: TokenStream, item: TokenStream) -> TokenStream { item }" {
             print "pub fn requires(_attr: TokenStream, item: TokenStream) -> TokenStream {"
             print "    if !item.to_string().contains(\"from_ptr\") { return item; }"
             print "    \"pub const unsafe fn from_ptr<'"'"'a>(ptr: *const c_char) -> &'"'"'a CStr { unsafe { core::intrinsics::abort() } }\".parse().unwrap()"
             print "}"; k++; next } { print } END { if (k != 1) exit 1 }' "$S" > "$TMP/edit" || stop "self-test: no #[requires] line in safety.rs"
      cat "$TMP/edit" > "$S" ;;
    build-script) printf 'fn main() {}\n' > "$TMP/st/safety-stub/build.rs" ;;
    space) printf ' \n' >> "$S" ;;
  esac
  if stub_ok "$TMP/st"; then stop "self-test: the safety-stub pin takes the plant $PLANT."; fi
done
# Non-ASCII: a zero-width space inside `assume`, a no-break space, a right-to-left override, and a byte-order mark.
for PLANT in zwsp nbsp rlo bom; do
  fresh
  case $PLANT in
    zwsp) printf '//@ ass\342\200\213ume(false);\n' >> "$C" ;;
    nbsp) printf '//@ assume\302\240(false);\n' >> "$C" ;;
    rlo) printf '// \342\200\256 x\n' >> "$C" ;;
    bom) printf '\357\273\277// x\n' >> "$C" ;;
  esac
  if inputs_ok "$TMP/st/verified" > /dev/null; then stop "self-test: the file check takes the plant $PLANT."; fi
done
echo "ok: self-test: the assume check refuses 15 plants, the trusted-text pin 3, the safety-stub pin 3, the non-ASCII check 4"

# The proc macro, from the pinned safety.rs; rustc's dep-info must list that one file.
rustc --crate-type proc-macro --emit=link,dep-info --out-dir "$TMP" safety-stub/safety.rs
SAFETY=$(ls "$TMP"/libsafety.*)
[ "$(awk 'NR == 1 { sub(/^[^:]*: */, ""); print }' "$TMP/safety.d")" = "safety-stub/safety.rs" ] || { cat "$TMP/safety.d"; stop "The proc macro is compiled from other files than safety-stub/safety.rs."; }
echo "ok: the proc macro is compiled from the pinned safety-stub/safety.rs alone"

# original/ffi/c_str.rs is the library's file, unchanged.
diff original/ffi/c_str.rs ../../../../library/core/src/ffi/c_str.rs || stop "original/ffi/c_str.rs differs from library/core/src/ffi/c_str.rs."
echo "ok: original/ffi/c_str.rs is library/core/src/ffi/c_str.rs"

# The code of verified/ffi/c_str.rs, without comments and ghost code, differs from original/ only as verified-differences.txt says.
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

# Every file of verified/ is compared: ffi/c_str.rs with original/ffi/c_str.rs, and lib.rs (the crate root, which original/
# has no counterpart of) with nothing, so all of its code is listed in verified-differences.txt. That file has a section
# `=== FILE` for each, in that order.
[ "$(cd verified && find . -type f | LC_ALL=C sort)" = "$(printf '%s\n' ./ffi/c_str.rs ./lib.rs)" ] || stop "verified/ has other files than ffi/c_str.rs and lib.rs."
section() { awk -v f="=== $1" '/^=== / { p = ($0 == f); next } p' verified-differences.txt; }
runtime_text original/ffi/c_str.rs > "$TMP/original" || stop "runtime_text refuses original/ffi/c_str.rs."
runtime_text verified/ffi/c_str.rs > "$TMP/verified" || stop "runtime_text refuses verified/ffi/c_str.rs."
runtime_text verified/lib.rs > "$TMP/lib" || stop "runtime_text refuses verified/lib.rs."
LIBN=$(awk 'END { print NR }' "$TMP/lib")
lib_section() {
  printf '%s\n' '--- (nothing: verified/lib.rs is the crate root, and original/ has no counterpart)' '+++ verified/lib.rs (code only)' "@@ -0,0 +1,$LIBN @@"
  sed 's/^/+/' "$TMP/lib"
}
# PRINT_CODE_DIFF=1 prints verified-differences.txt as it has to be, and checks nothing else.
if [ -n "${PRINT_CODE_DIFF:-}" ]; then
  {
    echo '=== ffi/c_str.rs'
    diff -u "$TMP/original" "$TMP/verified" | sed -e '1s|^--- .*|--- original/ffi/c_str.rs (code only)|' -e '2s|^+++ .*|+++ verified/ffi/c_str.rs (code only)|' || true
    echo '=== lib.rs'; lib_section
  } >&3
  exit 0
fi
[ "$(grep '^=== ' verified-differences.txt)" = "$(printf '%s\n' '=== ffi/c_str.rs' '=== lib.rs')" ] || stop "verified-differences.txt has not exactly the sections ffi/c_str.rs and lib.rs."
# ffi/c_str.rs: apply_diff ORIGINAL DIFF prints ORIGINAL changed by the unified diff DIFF, strictly: each hunk exactly at the
# lines its header names, in both files, its context and deleted lines equal to the original's, the hunks in order and not
# overlapping, and nothing but hunks after the two header lines. (patch is not used: macOS's patch applies a hunk at other
# lines than it names, and says nothing.)
APPLY_DIFF='
function fail(m) { print "::error::" m > "/dev/stderr"; bad = 1; exit 1 }
function close_hunk() { if (h && (oc != ob || vc != vb)) fail("hunk " h " has not the number of lines its header says") }
BEGIN { next_o = 1 }
FILENAME == ARGV[1] { o[++no] = $0; next }
!started && !/^@@ / {
  pre++
  if ((pre == 1 && !/^--- /) || (pre == 2 && !/^\+\+\+ /) || pre > 2) fail("not a --- or +++ header line before the first hunk: " $0)
  next
}
/^@@ / {
  started = 1; close_hunk()
  if ($0 !~ /^@@ -[0-9]+(,[0-9]+)? \+[0-9]+(,[0-9]+)? @@$/) fail("not a hunk header: " $0)
  split(substr($2, 2), A, ","); split(substr($3, 2), B, ",")
  a = A[1] + 0; ob = (2 in A) ? A[2] + 0 : 1; c = B[1] + 0; vb = (2 in B) ? B[2] + 0 : 1
  os = (ob == 0) ? a + 1 : a; vs = (vb == 0) ? c + 1 : c
  if (os < next_o) fail("hunk " h + 1 " overlaps the one before it, or is out of order")
  for (i = next_o; i < os; i++) { if (i > no) fail("hunk " h + 1 " starts past the end of the original"); out[++nout] = o[i] }
  if (nout + 1 != vs) fail("hunk " h + 1 " does not start at the line of the new file that its header says")
  h++; next_o = os; oc = 0; vc = 0; next
}
/^ / || /^-/ {
  if (next_o > no || o[next_o] != substr($0, 2)) fail("hunk " h ": a line that is not line " next_o " of the original: " $0)
  next_o++; oc++
  if (/^ /) { out[++nout] = substr($0, 2); vc++ }
  next
}
/^\+/ { out[++nout] = substr($0, 2); vc++; next }
{ fail("a line in a hunk that is not context, deletion or addition: " $0) }
END {
  if (bad) exit 1
  close_hunk(); if (bad) exit 1
  for (i = next_o; i <= no; i++) out[++nout] = o[i]
  for (i = 1; i <= nout; i++) print out[i]
}'
apply_diff() { LC_ALL=C awk "$APPLY_DIFF" "$1" "$2"; }
# A test of apply_diff: a hunk at the right lines applies; the same hunk one line off, a wrong context line, a wrong deleted
# line, and a stray line are refused.
printf '%s\n' a b c d e f g h > "$TMP/t.orig"
printf '%s\n' a b c X e f g h > "$TMP/t.new"
printf '%s\n' '--- t' '+++ t' '@@ -3,3 +3,3 @@' ' c' '-d' '+X' ' e' > "$TMP/t.diff"
[ "$(apply_diff "$TMP/t.orig" "$TMP/t.diff")" = "$(cat "$TMP/t.new")" ] || stop "apply_diff does not apply a right hunk."
for BAD in '@@ -2,3 +2,3 @@| c|-d|+X| e' '@@ -3,3 +3,3 @@| c|-d|+X| f' '@@ -3,3 +3,3 @@| c|-e|+X| e' '@@ -3,3 +3,3 @@| c|-d|+X| e|stray'; do
  { printf '%s\n' '--- t' '+++ t'; printf '%s\n' "$BAD" | tr '|' '\n'; } > "$TMP/t.diff"
  if apply_diff "$TMP/t.orig" "$TMP/t.diff" > /dev/null 2>&1; then stop "apply_diff takes a wrong hunk: $BAD"; fi
done
echo "ok: apply_diff applies a hunk only at the lines it names"
section ffi/c_str.rs > "$TMP/c_str.diff"
apply_diff "$TMP/original" "$TMP/c_str.diff" > "$TMP/patched" || stop "verified-differences.txt does not fit original/ffi/c_str.rs at the lines it names."
diff "$TMP/patched" "$TMP/verified" || stop "verified/ffi/c_str.rs differs from original/ in another way than verified-differences.txt says."
# lib.rs: its section is all of its code, line for line.
section lib.rs | cmp -s - <(lib_section) || stop "verified/lib.rs differs from its section of verified-differences.txt."
echo "ok: the code differs from the library's only as verified-differences.txt says (ffi/c_str.rs, and all of lib.rs's $LIBN lines)"

# The copies have the bodies of the library's code: to_bytes_with_nul, to_bytes (its copy calls the copy of to_bytes_with_nul),
# and the `if const` branch of from_bytes_with_nul_unchecked.
body() { runtime_text "$1" | awk -v f="$2" 'index($0, "fn " f "(") || index($0, "fn " f "<") {p = 1; next} p && /^    }$/ {exit} p && /^        / {print}'; }
body original/ffi/c_str.rs to_bytes_with_nul > "$TMP/body"
[ "$(wc -l < "$TMP/body")" -ge 3 ] || stop "Not found in the library: to_bytes_with_nul"
body verified/ffi/c_str.rs to_bytes_with_nul__VeriFast_copy | diff "$TMP/body" - || stop "The copy of to_bytes_with_nul differs from the library's body."
body original/ffi/c_str.rs to_bytes | sed 's/self\.to_bytes_with_nul()/self.to_bytes_with_nul__VeriFast_copy()/' > "$TMP/body"
[ "$(wc -l < "$TMP/body")" -ge 2 ] || stop "Not found in the library: to_bytes"
body verified/ffi/c_str.rs to_bytes__VeriFast_copy | diff "$TMP/body" - || stop "The copy of to_bytes differs from the library's body."
const_branch() { runtime_text "$1" | awk 'index($0, "fn from_bytes_with_nul_unchecked(") {f = 1} f && /^            if const \{$/ {p = 1; next} p && /^            \} else \{$/ {exit} p {print}'; }
const_branch original/ffi/c_str.rs > "$TMP/body"
[ "$(wc -l < "$TMP/body")" -ge 8 ] || stop "Not found in the library: the if const branch of from_bytes_with_nul_unchecked"
body verified/ffi/c_str.rs from_bytes_with_nul_unchecked_compiletime__VeriFast_copy | diff "$TMP/body" - || stop "The copy of the if const branch of from_bytes_with_nul_unchecked differs from the library's."
body original/ffi/c_str.rs from_bytes_until_nul > "$TMP/body"
[ "$(wc -l < "$TMP/body")" -ge 8 ] || stop "Not found in the library: from_bytes_until_nul"
body verified/ffi/c_str.rs from_bytes_until_nul__VeriFast_copy | diff "$TMP/body" - || stop "The copy of from_bytes_until_nul differs from the library's body."
body original/ffi/c_str.rs from_bytes_with_nul > "$TMP/body"
[ "$(grep -c '^            Some(nul_pos) if nul_pos + 1 == bytes.len() => {$' "$TMP/body")" = 1 ] || stop "Not found in the library: from_bytes_with_nul's match guard"
body verified/ffi/c_str.rs from_bytes_with_nul__VeriFast_copy | diff "$TMP/body" - || stop "The copy of from_bytes_with_nul differs from the library's body."
# from_ptr with strlen's run-time branch: the one change is the callee.
body original/ffi/c_str.rs from_ptr | sed 's/ strlen(ptr) / strlen_runtime__VeriFast_copy(ptr) /' > "$TMP/body"
[ "$(grep -c 'strlen_runtime__VeriFast_copy(ptr)' "$TMP/body")" = 1 ] || stop "Not found in the library: from_ptr's call of strlen"
body verified/ffi/c_str.rs from_ptr_runtime__VeriFast_copy | diff "$TMP/body" - || stop "The run-time copy of from_ptr differs from the library's body."
# strlen's run-time branch (its else block): the extern block is in c_strlen__VeriFast_trusted, and the rest of the block is
# strlen_runtime__VeriFast_copy's, with the call of the extern strlen going to c_strlen__VeriFast_trusted.
else_branch() { runtime_text "$1" | awk 'index($0, "const unsafe fn strlen(") {f = 1} f && /^        \} else \{$/ {p = 1; next} p && /^        \}$/ {exit} p {print}'; }
tbody() { runtime_text "$1" | awk -v f="$2" 'index($0, "fn " f "(") {p = 1; next} p && /^}$/ {exit} p {print}'; }
else_branch original/ffi/c_str.rs > "$TMP/else"
[ "$(wc -l < "$TMP/else" | tr -d ' ')" = 4 ] || stop "Not found in the library: strlen's run-time branch (4 lines of code)"
head -n 3 "$TMP/else" | sed 's/^ *//' > "$TMP/body"
tbody verified/ffi/c_str.rs c_strlen__VeriFast_trusted | sed 's/^ *//' | awk 'NR > 1' | head -n 3 | diff "$TMP/body" - || stop "c_strlen__VeriFast_trusted's extern block differs from strlen's."
[ "$(tbody verified/ffi/c_str.rs c_strlen__VeriFast_trusted | sed 's/^ *//' | awk 'NR > 1')" = "$(printf '%s\n' 'unsafe extern "C" {' 'fn strlen(s: *const c_char) -> usize;' '}' 'unsafe { strlen(s) }')" ] || stop "c_strlen__VeriFast_trusted does more than call the extern strlen."
tail -n 1 "$TMP/else" | sed 's/strlen(s)/c_strlen__VeriFast_trusted(s)/' > "$TMP/body"
[ "$(tbody verified/ffi/c_str.rs strlen_runtime__VeriFast_copy | awk 'NR > 1')" = "$(printf '%s\n' '    let s: *const c_char = ptr;' '    {' "$(cat "$TMP/body")" '    }')" ] || stop "strlen_runtime__VeriFast_copy differs from strlen's run-time branch."
echo "ok: the copies have the library's bodies"


# The functions of the challenge that are proved. The safe ones are checked against their types (no copy).
FUNCTIONS="ffi::c_str::strlen
ffi::c_str::CStr::from_ptr
ffi::c_str::CStr::from_bytes_with_nul_unchecked
ffi::c_str::CStr::from_bytes_with_nul_unchecked_compiletime__VeriFast_copy
ffi::c_str::CStr::as_ptr
ffi::c_str::CStr::count_bytes
ffi::c_str::CStr::is_empty
ffi::c_str::CStr::to_bytes_with_nul
ffi::c_str::CStr::to_bytes_with_nul__VeriFast_copy
ffi::c_str::CStr::to_bytes__VeriFast_copy
ffi::c_str::CStr::from_bytes_until_nul__VeriFast_copy
ffi::c_str::CStr::from_bytes_with_nul__VeriFast_copy
ffi::c_str::CStr::from_ptr_runtime__VeriFast_copy
ffi::c_str::strlen_runtime__VeriFast_copy
ffi::c_str::CStr_share_mono
ffi::c_str::CStr_share_full
ffi::c_str::init_ref_CStr"

OUT=$TMP/out
for DEBUG in on off; do
  case $DEBUG in on) STATEMENTS=706 ;; off) STATEMENTS=699 ;; esac
  RUSTC_ARGS="--edition 2024 -C panic=unwind -C debug-assertions=$DEBUG --extern safety=$SAFETY --target $VFTARGET"
  # rustc's own list of the files of the crate, with the arguments VeriFast gives it (its MIR exporter adds
  # --crate-type=lib and -Coverflow_checks=off): exactly the two files the checks above read.
  rustc $RUSTC_ARGS --crate-type=lib -Coverflow_checks=off --emit=dep-info -o "$TMP/deps.d" verified/lib.rs || stop "rustc refuses the crate (debug assertions $DEBUG)."
  [ "$(awk 'NR == 1 { sub(/^[^:]*: */, ""); print }' "$TMP/deps.d")" = "verified/lib.rs verified/ffi/c_str.rs" ] || { cat "$TMP/deps.d"; stop "The crate has other files than verified/lib.rs and verified/ffi/c_str.rs (debug assertions $DEBUG)."; }
  verifast -verbose 1 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -allow_dead_code -allow_assume verified/lib.rs > "$OUT" 2>&1 || { tail -n 20 "$OUT"; stop "VeriFast refuses (debug assertions $DEBUG)."; }
  grep -q "^0 errors found ($STATEMENTS statements verified)" "$OUT" || stop "Not 0 errors and $STATEMENTS statements (debug assertions $DEBUG)."
  while IFS= read -r FN; do
    grep -qF "Verifying function '$FN'" "$OUT" || stop "Not verified (debug assertions $DEBUG): $FN"
  done <<< "$FUNCTIONS"
  echo "debug assertions $DEBUG: $(grep '^0 errors found' "$OUT")"
done
echo "ALL CHECKS PASSED"
