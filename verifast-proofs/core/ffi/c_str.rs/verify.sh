set -e

# Challenge 13 (CStr). Put the `bin` directory of the VeriFast named in README.md on the PATH, and the `bin` directory of
# the Rust toolchain that this VeriFast uses (nightly-2026-09-25) before it: `rustc` below is that one. The proof is for
# aarch64-unknown-linux-gnu, where c_char is u8.
VFTARGET=${VFTARGET:-aarch64-unknown-linux-gnu}

cd "$(dirname "$0")"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }

rustc --crate-type proc-macro --out-dir "$TMP" safety-stub/safety.rs
SAFETY=$(ls "$TMP"/libsafety.*)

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

runtime_text original/ffi/c_str.rs > "$TMP/original" || stop "runtime_text refuses original/ffi/c_str.rs."
runtime_text verified/ffi/c_str.rs > "$TMP/verified" || stop "runtime_text refuses verified/ffi/c_str.rs."
patch -s -o "$TMP/patched" "$TMP/original" verified-differences.txt || stop "verified-differences.txt does not fit original/ffi/c_str.rs."
diff "$TMP/patched" "$TMP/verified" || stop "verified/ffi/c_str.rs differs from original/ in another way than verified-differences.txt says."
echo "ok: the code differs from the library's only as verified-differences.txt says"

# The four copies have the bodies of the library's methods.
body() { runtime_text "$1" | awk -v f="$2" 'index($0, "fn " f "(") {p = 1; next} p && /^    }$/ {exit} p && /^        / {print}'; }
for FN in as_ptr count_bytes is_empty to_bytes_with_nul; do
  body original/ffi/c_str.rs "$FN" > "$TMP/body"
  [ -s "$TMP/body" ] || stop "Not found in the library: $FN"
  body verified/ffi/c_str.rs "${FN}__VeriFast_copy" | diff "$TMP/body" - || stop "The copy of $FN differs from the library's body."
done
echo "ok: the four copies have the library's bodies"

OUT=$TMP/out
for DEBUG in on off; do
  RUSTC_ARGS="--edition 2024 -C panic=unwind -C debug-assertions=$DEBUG --extern safety=$SAFETY --target $VFTARGET"
  verifast -verbose 1 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -allow_dead_code verified/lib.rs > "$OUT" 2>&1 || { tail -n 20 "$OUT"; stop "VeriFast refuses (debug assertions $DEBUG)."; }
  grep -q '^0 errors found (237 statements verified)' "$OUT" || stop "Not 0 errors and 237 statements (debug assertions $DEBUG)."
  for FN in "ffi::c_str::strlen" "ffi::c_str::CStr::as_ptr__VeriFast_copy" "ffi::c_str::CStr::count_bytes__VeriFast_copy" \
            "ffi::c_str::CStr::is_empty__VeriFast_copy" "ffi::c_str::CStr::to_bytes_with_nul__VeriFast_copy"; do
    grep -qF "Verifying function '$FN'" "$OUT" || stop "Not verified (debug assertions $DEBUG): $FN"
  done
  echo "debug assertions $DEBUG: $(grep '^0 errors found' "$OUT")"
done
echo "ALL CHECKS PASSED"
