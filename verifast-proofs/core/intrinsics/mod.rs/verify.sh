set -e

# Proof of the methods of core in verified/lib.rs that call the intrinsic `ptr_offset_from` or the functions `ptr::copy`,
# `ptr::copy_nonoverlapping` and `ptr::write_bytes` (Challenge 2). It needs the VeriFast that README.md names, which is not a
# release, so it is not yet called from check-verifast-proofs.sh. Put the `bin` directory of that VeriFast on the PATH, and the
# `bin` directory of TOOLCHAIN before any other `rustc` (VeriFast's Rust front end loads that toolchain's rustc_driver):
#
#   export PATH=<verifast>/bin:$HOME/.rustup/toolchains/nightly-2026-09-25-<host>/bin:$PATH
#   bash verify.sh
TOOLCHAIN=${TOOLCHAIN:-nightly-2026-09-25}

cd "$(dirname "$0")"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }
LIB=../../../../library/core/src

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

# A test of runtime_text. Code beside a ghost comment over several lines is refused, at either end. A @ in a ghost comment on
# one line, and a // in a string, hide nothing.
printf '%s\n' 'fn f() {' '    if n > 3 { loop { /*@ inv true; @*/ } } /*@' '    lemma();' '    @*/' '}' > "$TMP/plant.rs"
if runtime_text "$TMP/plant.rs" > /dev/null 2>&1; then stop "runtime_text accepts code before a /*@ that opens a ghost comment over several lines."; fi
printf '%s\n' 'fn f() {' '    /*@' '    lemma();' '    @*/ loop {}' '}' > "$TMP/plant.rs"
if runtime_text "$TMP/plant.rs" > /dev/null 2>&1; then stop "runtime_text accepts code after a @*/ that closes a ghost comment over several lines."; fi
printf '%s\n' '    let s = "a//b"; /*@ assert x@y; @*/ g(); // c' '    /*@ assert a@b; @*/' '    h();' > "$TMP/plant.rs"
[ "$(runtime_text "$TMP/plant.rs")" = "$(printf '%s\n' '    let s = "a//b";  g();' '    h();')" ] || stop "runtime_text hides code after a @ in a ghost comment or a // in a string."
echo "ok: runtime_text refuses code beside a ghost comment over several lines"

# original/lib.rs is verified/lib.rs without its ghost code: the code is the same, character for character.
runtime_text original/lib.rs > "$TMP/original" || stop "runtime_text refuses original/lib.rs."
runtime_text verified/lib.rs > "$TMP/verified" || stop "runtime_text refuses verified/lib.rs."
diff "$TMP/original" "$TMP/verified" || stop "The code of verified/lib.rs differs from that of original/lib.rs."
if grep -n '@' original/lib.rs; then stop "original/lib.rs has ghost code."; fi
echo "ok: original/lib.rs is verified/lib.rs without ghost code"

# The whole code of verified/lib.rs, without comments and ghost code, is rebuilt here, and the two have to be the same, line for
# line. It is: the crate attributes and `use` lines below; the three traits, whose methods are the signatures of the table; and
# the three impl blocks, whose methods are core's, taken from library/core/src/ptr/ (the signature without `pub const`, which a
# trait method cannot have, the where clause and the body). So verified/lib.rs has no other item (a function, a `use`, a macro,
# an attribute) than these: a call in a body can only reach core's functions and the methods of the table.
# The library's signature is found by its full text, at the indent of a method, and is there once.
method() { awk -v s="$1" 'index($0, s) == 1 && length($0) == length(s) && !p { p = 1 } p { print } p && /^    }$/ { exit }'; }
cat > "$TMP/table" <<'EOF'
ConstPtr|impl<T> ConstPtr<T> for *const T {|const_ptr.rs|offset_from(self, origin: *const T) -> isize
ConstPtr|impl<T> ConstPtr<T> for *const T {|const_ptr.rs|copy_to(self, dest: *mut T, count: usize)
ConstPtr|impl<T> ConstPtr<T> for *const T {|const_ptr.rs|copy_to_nonoverlapping(self, dest: *mut T, count: usize)
MutPtr|impl<T> MutPtr<T> for *mut T {|mut_ptr.rs|offset_from(self, origin: *const T) -> isize
MutPtr|impl<T> MutPtr<T> for *mut T {|mut_ptr.rs|copy_to(self, dest: *mut T, count: usize)
MutPtr|impl<T> MutPtr<T> for *mut T {|mut_ptr.rs|copy_to_nonoverlapping(self, dest: *mut T, count: usize)
MutPtr|impl<T> MutPtr<T> for *mut T {|mut_ptr.rs|copy_from(self, src: *const T, count: usize)
MutPtr|impl<T> MutPtr<T> for *mut T {|mut_ptr.rs|copy_from_nonoverlapping(self, src: *const T, count: usize)
MutPtr|impl<T> MutPtr<T> for *mut T {|mut_ptr.rs|write_bytes(self, val: u8, count: usize)
NonNullPtr|impl<T> NonNullPtr<T> for NonNull<T> {|non_null.rs|offset_from(self, origin: NonNull<T>) -> isize
NonNullPtr|impl<T> NonNullPtr<T> for NonNull<T> {|non_null.rs|copy_to(self, dest: NonNull<T>, count: usize)
NonNullPtr|impl<T> NonNullPtr<T> for NonNull<T> {|non_null.rs|copy_to_nonoverlapping(self, dest: NonNull<T>, count: usize)
NonNullPtr|impl<T> NonNullPtr<T> for NonNull<T> {|non_null.rs|copy_from(self, src: NonNull<T>, count: usize)
NonNullPtr|impl<T> NonNullPtr<T> for NonNull<T> {|non_null.rs|copy_from_nonoverlapping(self, src: NonNull<T>, count: usize)
NonNullPtr|impl<T> NonNullPtr<T> for NonNull<T> {|non_null.rs|write_bytes(self, val: u8, count: usize)
EOF
cat > "$TMP/expected" <<'EOF'
#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![feature(core_intrinsics)]
use core::intrinsics;
use core::ptr::{self, NonNull, copy, copy_nonoverlapping, write_bytes};
EOF
TRAITS='ConstPtr MutPtr NonNullPtr'
for TRAIT in $TRAITS; do
  echo "pub trait $TRAIT<T> {"
  while IFS='|' read -r TR HEADER FILE SIG; do
    [ "$TR" = "$TRAIT" ] || continue
    printf '    unsafe fn %s\n    where\n        T: Sized;\n' "$SIG"
  done < "$TMP/table"
  echo "}"
done >> "$TMP/expected"
N=0
for TRAIT in $TRAITS; do
  awk -F'|' -v t="$TRAIT" '$1 == t { print $2; exit }' "$TMP/table" >> "$TMP/expected"
  while IFS='|' read -r TR HEADER FILE SIG; do
    [ "$TR" = "$TRAIT" ] || continue
    [ "$(grep -cF -x -- "    pub const unsafe fn $SIG" "$LIB/ptr/$FILE")" = 1 ] || stop "Not once in library/core/src/ptr/$FILE: $SIG"
    runtime_text "$LIB/ptr/$FILE" > "$TMP/lib" || stop "runtime_text refuses library/core/src/ptr/$FILE."
    method "    pub const unsafe fn $SIG" < "$TMP/lib" | sed -e '1s/^    pub const unsafe fn /    unsafe fn /' > "$TMP/core"
    [ "$(wc -l < "$TMP/core")" -ge 5 ] || stop "The method wasn't found in library/core/src/ptr/$FILE: $SIG"
    cat "$TMP/core" >> "$TMP/expected"
    N=$((N + 1))
  done < "$TMP/table"
  echo "}" >> "$TMP/expected"
done
[ "$N" = 15 ] || stop "$N methods taken from the library instead of 15."
check_text() { runtime_text "$1" > "$TMP/text" || return 1; diff "$TMP/expected" "$TMP/text"; }

# A test of check_text: a free function in place of an imported one, and an extra item, are refused.
mkdir "$TMP/plant"
awk '$0 == "use core::ptr::{self, NonNull, copy, copy_nonoverlapping, write_bytes};" {
       print "use core::ptr::{self, NonNull, copy, copy_nonoverlapping};"
       print "unsafe fn write_bytes<T>(dst: *mut T, val: u8, count: usize) { let _ = (dst, val, count); }"; next }
     { print }' verified/lib.rs > "$TMP/plant/lib.rs"
! cmp -s verified/lib.rs "$TMP/plant/lib.rs" || stop "The plant of check_text changes nothing."
if check_text "$TMP/plant/lib.rs" > /dev/null 2>&1; then stop "check_text accepts a free write_bytes in place of core's."; fi
{ cat verified/lib.rs; echo 'fn extra() {}'; } > "$TMP/plant/lib.rs"
if check_text "$TMP/plant/lib.rs" > /dev/null 2>&1; then stop "check_text accepts an extra item."; fi
echo "ok: check_text refuses a free function in place of an import, and an extra item"

check_text verified/lib.rs || stop "The code of verified/lib.rs is not the scaffolding above and core's 15 methods."
echo "ok: the whole code of verified/lib.rs is the scaffolding and core's 15 methods (signatures, where clauses, bodies)"

# Nothing is assumed in this crate.
if grep -nE 'assume_correct|(^|[^_[:alnum:]])assume\(|-trust_fn|lem_auto|^ *//@ *lem |^ *lem ' verified/lib.rs; then stop "Something is assumed or a lemma is declared in verified/lib.rs."; fi
echo "ok: nothing assumed, no lemma declared"

OUT=$TMP/out
for DEBUG in on off; do
  RUSTC_ARGS="--edition 2024 -C panic=unwind -C debug-assertions=$DEBUG"
  verifast -verbose 1 -rustc_args "$RUSTC_ARGS" -skip_specless_fns verified/lib.rs > "$OUT" 2>&1 || { tail -n 20 "$OUT"; stop "VeriFast refuses the proof (debug assertions $DEBUG)."; }
  echo "VeriFast (debug assertions $DEBUG): $(grep '^0 errors found' "$OUT")"
  grep -q '^0 errors found (192 statements verified)' "$OUT" || stop "Not 0 errors and 192 statements (debug assertions $DEBUG)."
  # -skip_specless_fns skips a function without a contract. So each of the 15 has to be among those VeriFast says it verifies.
  M=0
  for TY in '*const T as ConstPtr<T>' '*mut T as MutPtr<T>' 'core::ptr::NonNull<T> as NonNullPtr<T>'; do
    case "$TY" in
      '*const T'*) FNS='offset_from copy_to copy_to_nonoverlapping' ;;
      *) FNS='offset_from copy_to copy_to_nonoverlapping copy_from copy_from_nonoverlapping write_bytes' ;;
    esac
    for FN in $FNS; do
      grep -qF "Verifying function '<$TY>::$FN'" "$OUT" || stop "Not verified (debug assertions $DEBUG): <$TY>::$FN"
      M=$((M + 1))
    done
  done
  [ "$M" = 15 ] || stop "$M functions verified instead of 15."
  echo "ok: the 15 functions are verified (debug assertions $DEBUG)"

  refinement-checker --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs > "$TMP/refinement" 2>&1 || { tail -n 20 "$TMP/refinement"; stop "verified/ does not refine original/ (debug assertions $DEBUG)."; }
  grep '^No refinement errors found' "$TMP/refinement" || stop "The refinement checker did not report success (debug assertions $DEBUG)."
done
echo "ALL CHECKS PASSED"
