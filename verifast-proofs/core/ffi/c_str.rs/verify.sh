set -e

# Challenge 13 (CStr). Put the `bin` directory of the VeriFast that build-verifast.sh builds (README.md) on the PATH. `rustc`
# below has to be the Rust toolchain of that VeriFast, nightly-2026-09-25: with rustup, RUSTUP_TOOLCHAIN selects it; without,
# put that toolchain's `bin` first on the PATH. The proof is for aarch64-unknown-linux-gnu, where c_char is u8.
export RUSTUP_TOOLCHAIN=${RUSTUP_TOOLCHAIN:-nightly-2026-09-25}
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
# PRINT_CODE_DIFF=1 prints the differences of the code (to write verified-differences.txt), and checks nothing else.
if [ -n "${PRINT_CODE_DIFF:-}" ]; then diff -u "$TMP/original" "$TMP/verified" || true; exit 0; fi
patch -s -o "$TMP/patched" "$TMP/original" verified-differences.txt || stop "verified-differences.txt does not fit original/ffi/c_str.rs."
diff "$TMP/patched" "$TMP/verified" || stop "verified/ffi/c_str.rs differs from original/ in another way than verified-differences.txt says."
echo "ok: the code differs from the library's only as verified-differences.txt says"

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

# The one trusted part is c_strlen__VeriFast_trusted (C's strlen): its assume_correct is the only one, and there is no assume.
# -allow_assume, below, is for that one line.
# Every mention of assume_correct outside a plain // comment; it must be the one line 4 after c_strlen__VeriFast_trusted's head.
AC=$(grep -rn 'assume_correct' verified | grep -v -E '^[^:]*:[0-9]+: *//( |$)')
FNLINE=$(grep -n '^unsafe fn c_strlen__VeriFast_trusted(' verified/ffi/c_str.rs | cut -d: -f1)
[ -n "$FNLINE" ] && [ "$AC" = "verified/ffi/c_str.rs:$((FNLINE + 4))://@ assume_correct" ] || stop "assume_correct is used elsewhere than on c_strlen__VeriFast_trusted: $AC"
# A ghost assume statement (`assume(...)`, or `assume` in a ghost comment over several lines). kani::assume, in the Kani
# harnesses (cfg(kani), not compiled here), is not one.
if grep -rn -E '(^|[^A-Za-z0-9_:])assume *\(' verified | grep -q .; then stop "verified/ has an assume."; fi
if grep -rn -E '^[[:space:]]*assume([^A-Za-z0-9_]|$)' verified | grep -q .; then stop "verified/ has an assume."; fi
echo "ok: the only trusted code is c_strlen__VeriFast_trusted (one assume_correct, no assume)"

# The functions of the challenge that are proved. The safe ones are checked against their types (no copy).
FUNCTIONS="ffi::c_str::strlen
ffi::c_str::CStr::from_ptr
ffi::c_str::CStr::from_bytes_with_nul_unchecked
ffi::c_str::CStr::from_bytes_with_nul_unchecked_compiletime__VeriFast_copy
ffi::c_str::CStr::as_ptr
ffi::c_str::CStr::count_bytes
ffi::c_str::CStr::is_empty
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
  case $DEBUG in on) STATEMENTS=537 ;; off) STATEMENTS=530 ;; esac
  RUSTC_ARGS="--edition 2024 -C panic=unwind -C debug-assertions=$DEBUG --extern safety=$SAFETY --target $VFTARGET"
  verifast -verbose 1 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -allow_dead_code -allow_assume verified/lib.rs > "$OUT" 2>&1 || { tail -n 20 "$OUT"; stop "VeriFast refuses (debug assertions $DEBUG)."; }
  grep -q "^0 errors found ($STATEMENTS statements verified)" "$OUT" || stop "Not 0 errors and $STATEMENTS statements (debug assertions $DEBUG)."
  while IFS= read -r FN; do
    grep -qF "Verifying function '$FN'" "$OUT" || stop "Not verified (debug assertions $DEBUG): $FN"
  done <<< "$FUNCTIONS"
  echo "debug assertions $DEBUG: $(grep '^0 errors found' "$OUT")"
done
echo "ALL CHECKS PASSED"
