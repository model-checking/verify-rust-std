set -e

# Proof of functions of library/core/src/slice/mod.rs (Challenge 17) in verified/lib.rs. It needs the VeriFast that README.md
# names, which is not a release, so it is not yet called from check-verifast-proofs.sh. Put the `bin` directory of that VeriFast
# on the PATH, and the `bin` directory of TOOLCHAIN before any other `rustc` (VeriFast's Rust front end loads that toolchain's
# rustc_driver):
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

# The compile inputs are exactly original/lib.rs and verified/lib.rs: no other file (a module, a spec file) is read.
[ "$(cd original && find . -type f | LC_ALL=C sort)" = "./lib.rs" ] || stop "original/ has other files than lib.rs."
[ "$(cd verified && find . -type f | LC_ALL=C sort)" = "./lib.rs" ] || stop "verified/ has other files than lib.rs."
# Both are plain ASCII text: tab, newline and the printable characters, nothing else (no NUL, carriage return, other control
# characters, or format characters such as those that change the direction of text).
for F in original/lib.rs verified/lib.rs; do
  if LC_ALL=C grep -n "$(printf '[^\t -~]')" "$F"; then stop "$F has a character other than tab, newline and printable ASCII."; fi
done
echo "ok: the compile inputs are original/lib.rs and verified/lib.rs, in plain ASCII"

# The whole code of original/lib.rs is rebuilt here from the template below and the library, and the two have to be the same,
# line for line, without comments. A template line `@@FILE|SIGNATURE` stands for the function of library/core/src/FILE whose
# signature line is SIGNATURE (once in the file): its attributes (the `    #[` lines just above it; doc comments are comments)
# and its text up to its closing `    }`. The rest of the template is the scaffolding: the crate attributes, the `use` lines of
# the library's module that the functions need, and a copy of `assert_unsafe_precondition!` (core's is private to core; see
# README.md). So original/lib.rs has no other item than these.
cat > "$TMP/template" <<'EOF'
#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![allow(unexpected_cfgs)]
#![allow(unstable_name_collisions)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![feature(core_intrinsics)]
#![feature(panic_internals)]
#![rustc_coherence_is_core]
#![stable(feature = "rust1", since = "1.0.0")]
mod ub_checks {
    macro_rules! assert_unsafe_precondition {
        ($kind:ident, $message:expr, ($($name:ident:$ty:ty = $arg:expr),*$(,)?) => $e:expr $(,)?) => {
            {
                #[rustc_no_mir_inline]
                #[inline]
                #[rustc_nounwind]
                #[track_caller]
                const fn precondition_check($($name:$ty),*) {
                    if !$e {
                        ::core::panicking::panic_nounwind($message);
                    }
                }
                if crate::ub_checks::$kind() {
                    precondition_check($($arg,)*);
                }
            }
        };
    }
    pub(crate) use assert_unsafe_precondition;
    pub(crate) use core::intrinsics::ub_checks as check_library_ub;
}
mod ptr {
impl<T> *const T {
@@ptr/const_ptr.rs|    pub const fn cast_array<const N: usize>(self) -> *const [T; N] {
}
impl<T> *mut T {
@@ptr/mut_ptr.rs|    pub const fn cast_array<const N: usize>(self) -> *mut [T; N] {
}
}
mod slice {
use core::intrinsics::unchecked_sub;
use core::slice::{from_raw_parts, from_raw_parts_mut};
use crate::ub_checks::assert_unsafe_precondition;
impl<T> [T] {
@@slice/mod.rs|    pub const fn first_chunk<const N: usize>(&self) -> Option<&[T; N]> {
@@slice/mod.rs|    pub const fn first_chunk_mut<const N: usize>(&mut self) -> Option<&mut [T; N]> {
@@slice/mod.rs|    pub const unsafe fn split_at_unchecked(&self, mid: usize) -> (&[T], &[T]) {
@@slice/mod.rs|    pub const unsafe fn split_at_mut_unchecked(&mut self, mid: usize) -> (&mut [T], &mut [T]) {
}
}
EOF
# fn_text SIGNATURE < FILE: the function, from the runtime text of a library file.
fn_text() {
  awk -v s="$1" '
    { line[NR] = $0 }
    index($0, s) == 1 && length($0) == length(s) { if (at) dup = 1; at = NR }
    END {
      if (!at || dup) exit 1
      b = at; while (b > 1 && line[b - 1] ~ /^    #\[/) b--
      for (i = b; i <= NR; i++) { print line[i]; if (i > at && line[i] == "    }") exit }
      exit 1
    }'
}
N=0
while IFS= read -r L; do
  case "$L" in
    @@*)
      FILE=${L#@@}; FILE=${FILE%%|*}; SIG=${L#*|}
      runtime_text "$LIB/$FILE" > "$TMP/lib" || stop "runtime_text refuses library/core/src/$FILE."
      fn_text "$SIG" < "$TMP/lib" > "$TMP/fn" || stop "Not once in library/core/src/$FILE, or without its end: $SIG"
      [ "$(wc -l < "$TMP/fn")" -ge 3 ] || stop "Too short in library/core/src/$FILE: $SIG"
      cat "$TMP/fn"; N=$((N + 1)) ;;
    *) printf '%s\n' "$L" ;;
  esac
done < "$TMP/template" > "$TMP/expected"
[ "$N" = 6 ] || stop "$N functions taken from the library instead of 6."
check_text() { runtime_text "$1" > "$TMP/text" || return 1; diff "$TMP/expected" "$TMP/text"; }
[ "${1:-}" = --print-expected ] && { cat "$TMP/expected"; exit 0; }

# A test of check_text: a changed body, and an extra item, are refused.
mkdir "$TMP/plant"
awk '!d && index($0, "if self.len() < N {") { sub(/self.len\(\) < N/, "self.len() < N + 1"); d = 1 } { print }' original/lib.rs > "$TMP/plant/lib.rs"
! cmp -s original/lib.rs "$TMP/plant/lib.rs" || stop "The plant of check_text changes nothing."
if check_text "$TMP/plant/lib.rs" > /dev/null 2>&1; then stop "check_text accepts a changed body."; fi
{ cat original/lib.rs; echo 'fn extra() {}'; } > "$TMP/plant/lib.rs"
if check_text "$TMP/plant/lib.rs" > /dev/null 2>&1; then stop "check_text accepts an extra item."; fi
echo "ok: check_text refuses a changed body and an extra item"

check_text original/lib.rs || stop "The code of original/lib.rs is not the scaffolding above and the library's 6 functions."
if grep -n '@' original/lib.rs; then stop "original/lib.rs has ghost code."; fi
echo "ok: the whole code of original/lib.rs is the scaffolding and the library's 6 functions (attributes, signatures, bodies)"

# Nothing is assumed in verified/lib.rs: no assume, no trusted function, no lemma without a body, no lem_auto.
if grep -nE 'assume_correct|(^|[^_[:alnum:]])assume([[:space:](]|$)|-trust_fn|lem_auto|^ *(//@ *)?lem [^{]*;[ ]*$' verified/lib.rs; then stop "Something is assumed in verified/lib.rs."; fi
echo "ok: nothing assumed"

# The whole code of verified/lib.rs (without comments and ghost code) is that of original/lib.rs, except for the differences in
# verified-code.diff, which is the exact output of `diff` between the two: each `{` of a body on its own line after the contract,
# and the three bindings that give ghost code a place to run (README.md). Any other code (an item, a string, a space) is refused.
runtime_text verified/lib.rs > "$TMP/vcode" || stop "runtime_text refuses verified/lib.rs."
runtime_text original/lib.rs > "$TMP/ocode" || stop "runtime_text refuses original/lib.rs."
diff "$TMP/ocode" "$TMP/vcode" > "$TMP/codediff" && stop "The code of verified/lib.rs is that of original/lib.rs: verified-code.diff expects differences."
awk '{ print } /^    pub const unsafe fn split_at_unchecked/ && !d { print "        let _ = \"x\";"; d = 1 }' verified/lib.rs > "$TMP/plant/lib.rs"
runtime_text "$TMP/plant/lib.rs" > "$TMP/pcode" || stop "runtime_text refuses the plant."
diff "$TMP/ocode" "$TMP/pcode" | cmp -s - verified-code.diff && stop "The code check accepts an extra string in verified/lib.rs."
diff verified-code.diff "$TMP/codediff" || stop "The code of verified/lib.rs differs from original/lib.rs in other ways than verified-code.diff."
echo "ok: the code of verified/lib.rs is that of original/lib.rs with exactly the differences of verified-code.diff"

# Ghost declarations (predicates, fixpoints, inductives, lemmas, type predicates) are only in the ghost block before `mod ptr`, at the
# top level, so none can shadow, inside a module, a name that a contract uses.
if awk '/^mod ptr \{$/ { m = 1 } m && /^[[:space:]]*(\/\/@[[:space:]]*)?(inductive|fix|fix_auto|pred|pred_ctor|pred_fam|lem|lem_auto|lem_type|type_pred_decl|type_pred_def|abstract_type)[[:space:]]/ { print FILENAME ":" NR ": " $0; f = 1 } END { exit !f }' verified/lib.rs; then
  stop "verified/lib.rs declares ghost items inside its modules."
fi
echo "ok: ghost declarations only before mod ptr"

# The contracts are pinned: contracts.txt has, for each of the six functions, its signature line and every line after it up to the
# `    {` that opens its body, as in verified/lib.rs (contract, safety proof and comments). They must be the same, so a contract can
# only change with contracts.txt, which a reviewer reads. (A contract can be made vacuous in ways that no mutant shows, e.g. with a
# precondition that a ghost function makes false.)
contracts() {
  # The block is found by its signature line, so that line has to be the code's: once in the code without comments and ghost
  # code, and once in the file. No line ends in white space, and there is no comment /* */ other than ghost code /*@ @*/, so
  # a copy of a signature cannot hide in a comment while the real one differs by a space.
  if grep -nE '[[:space:]]$' "$1"; then echo "::error::a line of $1 ends in white space"; return 1; fi
  if grep -nE '/\*([^@]|$)' "$1"; then echo "::error::$1 has a comment /* */ that is not ghost code"; return 1; fi
  # No comment or ghost code on a line of code: a line is code only, or starts with // or /*@ (or is inside ghost code), so a
  # signature line cannot carry a `// ...` that hides it from an exact match.
  if grep -nE '^[[:space:]]*[^/[:space:]].*(//|/\*@)' "$1"; then echo "::error::$1 has a comment or ghost code beside code"; return 1; fi
  # mod ub_checks (core's macro, never verified: precondition_check has no contract) is that of original/lib.rs, byte for byte,
  # so no ghost text can hide in it.
  awk '/^mod ub_checks \{$/ { p = 1 } p { print } p && /^}$/ { exit }' "$1" > "$TMP/ub1"
  awk '/^mod ub_checks \{$/ { p = 1 } p { print } p && /^}$/ { exit }' original/lib.rs > "$TMP/ub2"
  [ -s "$TMP/ub2" ] && cmp -s "$TMP/ub1" "$TMP/ub2" || { echo "::error::mod ub_checks of $1 is not that of original/lib.rs"; return 1; }
  runtime_text "$1" > "$TMP/ctext" || return 1
  for S in "    pub const fn cast_array<const N: usize>(self) -> *const [T; N]" \
           "    pub const fn cast_array<const N: usize>(self) -> *mut [T; N]" \
           "    pub const fn first_chunk<const N: usize>(&self) -> Option<&[T; N]>" \
           "    pub const fn first_chunk_mut<const N: usize>(&mut self) -> Option<&mut [T; N]>" \
           "    pub const unsafe fn split_at_unchecked(&self, mid: usize) -> (&[T], &[T])" \
           "    pub const unsafe fn split_at_mut_unchecked(&mut self, mid: usize) -> (&mut [T], &mut [T])"; do
    [ "$(grep -cxF -- "$S" "$1")" = 1 ] || { echo "::error::not once in $1: $S"; return 1; }
    [ "$(grep -cxF -- "$S" "$TMP/ctext")" = 1 ] || { echo "::error::not once in the code of $1: $S"; return 1; }
    awk -v s="$S" '$0 == s { p = 1 } p { print } p && $0 == "    {" { exit }' "$1"
  done
}
contracts verified/lib.rs > "$TMP/contracts" || stop "A signature is not once in verified/lib.rs."
awk '{ sub(/&\*& mid <= self.len\(\);$/, "\\&*\\& mid <= self.len() \\&*\\& 1 == 1;") } { print }' verified/lib.rs > "$TMP/plant/lib.rs"
! cmp -s verified/lib.rs "$TMP/plant/lib.rs" || stop "The plant of the contract check changes nothing."
contracts "$TMP/plant/lib.rs" | diff -q contracts.txt - > /dev/null && stop "The contract check accepts a changed precondition."
diff contracts.txt "$TMP/contracts" || stop "The contracts in verified/lib.rs are not those of contracts.txt."
echo "ok: the contracts are those of contracts.txt"

# Code can only come from verified/lib.rs itself. Its code (without comments and ghost code) names no `path` and no `include`, in
# any spelling of an attribute or macro, and its only modules are the three inline ones of the template.
runtime_text verified/lib.rs > "$TMP/vtext" || stop "runtime_text refuses verified/lib.rs."
if grep -nwE 'path|include|include_str|include_bytes' "$TMP/vtext"; then stop "The code of verified/lib.rs names path or include."; fi
if grep -nw 'mod' "$TMP/vtext" | grep -vxE '[0-9]+:mod (ub_checks|ptr|slice) \{'; then stop "verified/lib.rs has a module other than ub_checks, ptr and slice."; fi
echo "ok: no path, no include, and only the modules ub_checks, ptr and slice"

# The functions VeriFast must say it verifies. -skip_specless_fns skips a function without a contract, so each has to be listed.
FNS='ptr::<impl *const T>::cast_array|ptr::<impl *mut T>::cast_array|slice::<impl [T]>::first_chunk|slice::<impl [T]>::first_chunk_mut|slice::<impl [T]>::split_at_unchecked|slice::<impl [T]>::split_at_mut_unchecked'
# -allow_dead_code: VeriFast says that ub_checks() is false, so the code of assert_unsafe_precondition! is dead. VeriFast lists the
# code it found dead. That list, each entry written as the text of its line and its columns, has to be exactly this: the call in the
# macro, and the condition of each of the two uses (two pieces each). Any other dead code (say, a body that a false precondition
# makes dead) is refused.
cat > "$TMP/dead-expected" <<'EOF'
17-36|                if crate::ub_checks::$kind() {
21-50|                    precondition_check($($arg,)*);
27-30|            (mid: usize = mid, len: usize = len) => mid <= len,
27-30|            (mid: usize = mid, len: usize = len) => mid <= len,
45-48|            (mid: usize = mid, len: usize = len) => mid <= len,
45-48|            (mid: usize = mid, len: usize = len) => mid <= len,
EOF
# The code in verified/lib.rs is only in the crate's own file: no other source file can be read into it.
if grep -nE 'include(_str|_bytes)?!|#\[path|^[[:space:]]*(pub(\([a-z]+\))?[[:space:]]+)?mod[[:space:]]+[A-Za-z_][A-Za-z0-9_]*[[:space:]]*;' verified/lib.rs original/lib.rs; then
  stop "A file reads another source file (include!, #[path] or mod x;)."
fi
echo "ok: no include!, #[path] or mod x;"
OUT=$TMP/out
for DEBUG in on off; do
  RUSTC_ARGS="--edition 2024 -C panic=unwind -C debug-assertions=$DEBUG -C overflow-checks=$DEBUG"
  verifast -verbose 1 -allow_dead_code -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths verified/lib.rs > "$OUT" 2>&1 || { tail -n 20 "$OUT"; stop "VeriFast refuses the proof (debug assertions $DEBUG)."; }
  echo "VeriFast (debug assertions $DEBUG): $(grep '^0 errors found' "$OUT")"
  grep -q '^0 errors found (354 statements verified)' "$OUT" || stop "Not 0 errors and 354 statements (debug assertions $DEBUG)."
  # Without -allow_dead_code VeriFast lists the dead code, and fails for that reason only.
  if verifast -verbose 1 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths verified/lib.rs > "$TMP/deadrun" 2>&1; then
    stop "VeriFast finds no dead code (debug assertions $DEBUG): the UB checks are expected to be dead."
  fi
  if grep -n ': error: ' "$TMP/deadrun"; then stop "VeriFast reports an error without -allow_dead_code (debug assertions $DEBUG)."; fi
  # Every line that says `dead code`, whatever its file, is listed; each must have the form verified/lib.rs(LINE,COLUMNS).
  [ "$(grep -c 'dead code' "$TMP/deadrun")" = "$(grep -c '^verified/lib.rs([0-9]*,[0-9,-]*): dead code$' "$TMP/deadrun")" ] \
    || stop "VeriFast reports dead code in another form or file (debug assertions $DEBUG)."
  grep '^verified/lib.rs([0-9]*,[0-9,-]*): dead code$' "$TMP/deadrun" | sort -u \
    | sed -e 's/^verified\/lib.rs(\([0-9]*\),\([0-9-]*\).*/\1 \2/' \
    | while read -r DL COLS; do printf '%s|%s\n' "$COLS" "$(sed -n "${DL}p" verified/lib.rs)"; done | LC_ALL=C sort > "$TMP/dead"
  LC_ALL=C sort "$TMP/dead-expected" | diff - "$TMP/dead" || stop "The dead code is not exactly that of the UB checks (debug assertions $DEBUG)."
  echo "ok: the only dead code is that of the UB checks (debug assertions $DEBUG)"
  M=0
  IFS='|'
  for FN in $FNS; do
    grep -qF "Verifying function '$FN'" "$OUT" || stop "Not verified (debug assertions $DEBUG): $FN"
    M=$((M + 1))
  done
  unset IFS
  [ "$M" = 6 ] || stop "$M functions verified instead of 6."
  echo "ok: the 6 functions are verified (debug assertions $DEBUG)"

  refinement-checker --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs > "$TMP/refinement" 2>&1 || { tail -n 20 "$TMP/refinement"; stop "verified/ does not refine original/ (debug assertions $DEBUG)."; }
  grep '^No refinement errors found' "$TMP/refinement" || stop "The refinement checker did not report success (debug assertions $DEBUG)."
done
echo "ALL CHECKS PASSED"
