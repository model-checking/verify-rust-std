set -e

# Proof of the functions of library/core/src/num/imp/int_log10.rs (Challenge 30): the helpers u8_impl, less_than_5, u16_impl,
# u32_impl, u64_impl and u128_impl, the wrappers u8, u16, u32, u64, u128, usize, i8, i16, i32, i64 and i128, and
# panic_for_nonpositive_argument: every function of the file; and copies of the 60 methods ilog10, checked_ilog10, ilog2 and
# checked_ilog2 of the integer types and ilog10 and ilog2 of NonZero (see README.md). It needs the VeriFast that README.md names, which is not a release, so it is not yet called from
# check-verifast-proofs.sh. Put the `bin` directory of that VeriFast on the PATH, and the `bin` directory of TOOLCHAIN before any
# other `rustc` (VeriFast's Rust front end loads that toolchain's rustc_driver):
#
#   export PATH=<verifast>/bin:$HOME/.rustup/toolchains/nightly-2026-09-25-<host>/bin:$PATH
#   bash verify.sh
#
# `bash verify.sh print-original` prints the text that original/lib.rs must have, and nothing else is done.
TOOLCHAIN=${TOOLCHAIN:-nightly-2026-09-25}

cd "$(dirname "$0")"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }
LIB=../../../../../library/core/src/num/imp/int_log10.rs
NUM=../../../../../library/core/src/num

# ---- original/lib.rs: the library file, made into a crate ----
#
# The file of the library is copied into a module `crate::num::imp::int_log10`, so that its paths (`crate::num::NonZero`,
# `crate::hint::assert_unchecked`, `pub(in crate::num)`) mean what they mean in core, with this change, and no other:
# each invocation of the two macros `define_unsigned_ilog10!` and `define_signed_ilog10!` is replaced by its expansion: for each
# `ty => impl_fn,` of the invocation, the lines of the macro's body (taken from the library), with `$ty` and `$impl_fn` replaced
# and the indent of the body (8 spaces) taken off, and a blank line after each. The macro definitions stay.
expand() {
  LC_ALL=C awk '
    function fail(m) { print "::error::" m > "/dev/stderr"; bad = 1; exit 1 }
    # The body of a macro: the lines between "    ($($ty:ident => $impl_fn:ident,)*) => {$(" and "    )*};".
    $0 ~ /^macro_rules! define_(un)?signed_ilog10 \{$/ {
      name = $2; print; getline
      if ($0 != "    ($($ty:ident => $impl_fn:ident,)*) => {$(") fail("unexpected macro header: " $0)
      print; nb = 0
      while ((getline) > 0 && $0 != "    )*};") { print; body[name, ++nb] = $0 }
      if ($0 != "    )*};") fail("macro " name " has no end")
      nbody[name] = nb; print; next
    }
    $0 ~ /^define_(un)?signed_ilog10! \{$/ {
      name = substr($1, 1, length($1) - 1)
      if (!(name in nbody)) fail("invocation of an unknown macro: " name)
      if (name in done) fail("second invocation of " name)
      done[name] = 1; n = 0
      while ((getline) > 0 && $0 != "}") {
        if ($0 !~ /^    [a-z0-9]+ => [a-z0-9_]+,$/) fail("unexpected line in an invocation: " $0)
        ty = $1; f = $3; sub(/,$/, "", f)
        for (i = 1; i <= nbody[name]; i++) {
          l = body[name, i]
          if (l != "" && substr(l, 1, 8) != "        ") fail("a line of the body of " name " is not indented by 8: " l)
          l = substr(l, 9)
          gsub(/\$ty/, ty, l); gsub(/\$impl_fn/, f, l)
          if (index(l, "$")) fail("a $ is left: " l)
          print l
        }
        print ""; n++
      }
      if (n != 5) fail(name ": " n " instances instead of 5")
      next
    }
    { print }
    END { if (bad) exit 1; if (length(done) != 2) { print "::error::not both macros were invoked" > "/dev/stderr"; exit 1 } }'
}
# method FILE SIGNATURE prints the method of FILE whose first line is SIGNATURE (at the indent of a method in core's macros, 8
# spaces), through its closing `        }`, with `pub const fn` made `fn` (a trait method cannot be `pub` or `const`). The signature has
# to be in the file once.
method() {
  [ "$(LC_ALL=C grep -cxF -- "        $2" "$1")" = 1 ] || { echo "::error::Not once in $1: $2" >&2; return 1; }
  LC_ALL=C awk -v s="        $2" '
    $0 == s { p = 1; sub(/^        pub const fn /, "        fn ") }
    p { print; n++ }
    p && $0 == "        }" { exit }
    END { if (n < 3) { print "::error::the method was not found" > "/dev/stderr"; exit 1 } }' "$1"
}
# The ActualT of each signed type, as library/core/src/num/mod.rs gives it in `impl T { int_impl! { Self = T, ActualT = A, ...`; for
# isize, the impl for 64-bit targets.
actual_t() {
  LC_ALL=C awk -v t="$1" '
    $0 ~ /^#\[cfg\(/ { cfg = $0 }
    $0 ~ /^}/ { cfg = ""; inimpl = 0 }
    $0 == "impl " t " {" { inimpl = (t != "isize" || cfg == "#[cfg(target_pointer_width = \"64\")]"); self = 0; next }
    inimpl && $0 == "        Self = " t "," { self = 1; next }
    inimpl && self && $0 ~ /^        ActualT = [a-z0-9]+,$/ { a = $3; sub(/,$/, "", a); print a; n++; inimpl = 0 }
    END { if (n != 1) { print "::error::no single ActualT for " t > "/dev/stderr"; exit 1 } }' "$NUM/mod.rs"
}
# The methods of core verified here, each as the method of a local trait implemented for the type, with core's body: the
# `ilog10` of `impl NonZero<$Int>` for the six unsigned types (nonzero.rs), and the `checked_ilog10` of the six signed types
# (int_macros.rs). In their bodies, `imp::int_log10::...` is the module above, as in core.
# group TRAIT FILE SIGNATURE KIND DOC TYPES: the trait TRAIT, with the doc line DOC and one method (core's SIGNATURE in FILE, without
# `pub const`), and its impl for each of TYPES with core's body: `$Int` replaced by the type, `$ActualT` by its ActualT. KIND is
# `num` (in `crate::num`, indented as there) or `root` (at the crate root, 4 spaces less; see below). For NonZero groups the impls are
# for `NonZero<T>`.
group() {
  local TRAIT=$1 FILE=$2 SIG=$3 KIND=$4 DOC=$5 TYPES=$6 IND='    ' CUT=0 T A FOR
  [ "$KIND" = root ] && { IND=''; CUT=4; }
  method "$NUM/$FILE" "$SIG" > "$TMP/method" || return 1
  printf '%s\n' '' "$IND/// $DOC" "${IND}pub trait $TRAIT {" "$IND    $(LC_ALL=C awk 'NR == 1 { sub(/^ +/, ""); sub(/ \{$/, ";"); print }' "$TMP/method")" "$IND}" ''
  for T in $TYPES; do
    A=; case "$T" in i*) A=$(actual_t "$T") || return 1 ;; esac
    FOR=$T; case "$TRAIT" in NonZero*) FOR="NonZero<$T>" ;; esac
    echo "${IND}impl $TRAIT for $FOR {"
    LC_ALL=C awk -v t="$T" -v a="$A" -v cut="$CUT" '{ gsub(/\$Int/, t); gsub(/\$ActualT/, a); print substr($0, cut + 1) }' "$TMP/method"
    printf '%s\n' "$IND}" ''
  done
}
# The methods of core verified here, each as the method of a local trait implemented for the type, with core's body. In their bodies,
# `imp::int_log10::...` is the module above and `intrinsics` is core's, as in core. The `checked_ilog10` and `checked_ilog2` of the
# unsigned types are at the crate root (VeriFast's ghost commands after an expression work there only); their bodies name only
# `NonZero`, which the root imports, as core's file does.
U='u8 u16 u32 u64 u128 usize'
S='i8 i16 i32 i64 i128 isize'
methods_text() {
  group NonZeroIlog10 nonzero.rs 'pub const fn ilog10(self) -> u32 {' num \
    'The method `ilog10` of `impl NonZero<$Int>` (library/core/src/num/nonzero.rs, unsigned types).' "$U" || return 1
  group SignedCheckedIlog10 int_macros.rs 'pub const fn checked_ilog10(self) -> Option<u32> {' num \
    'The method `checked_ilog10` of the signed integer types (library/core/src/num/int_macros.rs).' "$S" || return 1
  group SignedIlog10 int_macros.rs 'pub const fn ilog10(self) -> u32 {' num \
    'The method `ilog10` of the signed integer types (library/core/src/num/int_macros.rs).' "$S" || return 1
  group UnsignedIlog10 uint_macros.rs 'pub const fn ilog10(self) -> u32 {' num \
    'The method `ilog10` of the unsigned integer types (library/core/src/num/uint_macros.rs).' "$U" || return 1
  group NonZeroIlog2 nonzero.rs 'pub const fn ilog2(self) -> u32 {' num \
    'The method `ilog2` of `impl NonZero<$Int>` (library/core/src/num/nonzero.rs, unsigned types).' "$U" || return 1
  group SignedCheckedIlog2 int_macros.rs 'pub const fn checked_ilog2(self) -> Option<u32> {' num \
    'The method `checked_ilog2` of the signed integer types (library/core/src/num/int_macros.rs).' "$S" || return 1
  group SignedIlog2 int_macros.rs 'pub const fn ilog2(self) -> u32 {' num \
    'The method `ilog2` of the signed integer types (library/core/src/num/int_macros.rs).' "$S" || return 1
  group UnsignedIlog2 uint_macros.rs 'pub const fn ilog2(self) -> u32 {' num \
    'The method `ilog2` of the unsigned integer types (library/core/src/num/uint_macros.rs).' "$U" || return 1
}
root_text() {
  printf '%s\n' '' 'use core::num::NonZero;'
  group UnsignedCheckedIlog10 uint_macros.rs 'pub const fn checked_ilog10(self) -> Option<u32> {' root \
    'The method `checked_ilog10` of the unsigned integer types (library/core/src/num/uint_macros.rs).' "$U" || return 1
  group UnsignedCheckedIlog2 uint_macros.rs 'pub const fn checked_ilog2(self) -> Option<u32> {' root \
    'The method `checked_ilog2` of the unsigned integer types (library/core/src/num/uint_macros.rs).' "$U" || return 1
}
original_text() {
  printf '%s\n' '#![no_std]' '#![allow(internal_features)]' '#![allow(unused_macros)]' '#![allow(dead_code)]' \
    '#![feature(core_intrinsics)]' '' 'use core::hint;' '' 'mod num {' '    pub use core::num::NonZero;' '    use core::intrinsics;' \
    '' '    pub mod imp {' '' 'pub mod int_log10 {'
  expand < "$LIB" || return 1
  printf '%s\n' '}' '    }'
  methods_text || return 1
  printf '%s\n' '}'
  root_text || return 1
}
if [ "${1:-}" = print-original ]; then original_text; exit; fi

# The library's file has only printable ASCII, tabs and line ends, as have the two crates: no NUL or other control character, which
# a text tool might read differently from rustc.
for F in "$LIB" original/lib.rs verified/lib.rs; do
  if LC_ALL=C tr -d '\11\12\40-\176' < "$F" | LC_ALL=C grep -q .; then stop "$F has a byte that is not printable ASCII, a tab or a line end."; fi
done
echo "ok: the files are printable ASCII"

original_text > "$TMP/original" || stop "The library's file is not as expected (see above)."
cmp "$TMP/original" original/lib.rs || { diff "$TMP/original" original/lib.rs | head -n 20; stop "original/lib.rs is not the library's file, as described above."; }
echo "ok: original/lib.rs is library/core/src/num/imp/int_log10.rs with its two macro invocations expanded, and core's 60 methods"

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

# norm takes the indent off each line, the blanks before a `,` that ends a line (where a ghost command after an expression was), and
# puts a line that is only `{` at the end of the line before it (VeriFast's contract of a function stands between its signature and its
# `{`). None of this changes what rustc reads.
norm() { LC_ALL=C awk '{ sub(/^[ \t]+/, ""); sub(/[ \t]+,$/, ",") } $0 == "{" && NR > 1 { prev = prev " {"; next } NR > 1 { print prev } { prev = $0 } END { if (NR) print prev }'; }

# verified/lib.rs is original/lib.rs with ghost code, and with these four changes, each made once, and no other: the private
# helper less_than_5 is `unsafe`, so that it can have the precondition val < 100_000 (outside it, its bit trick no longer gives the logarithm, and near 2^32 its additions overflow), and
# its three calls are in `unsafe` blocks. The refinement checker (below) checks that this changes nothing that runs.
cat > "$TMP/edits" <<'EOF'
const fn less_than_5(val: u32) -> u32 {|const unsafe fn less_than_5(val: u32) -> u32 {
less_than_5(val as u32)|unsafe { less_than_5(val as u32) }
log + less_than_5(val)|log + unsafe { less_than_5(val) }
log + less_than_5(val as u32)|log + unsafe { less_than_5(val as u32) }
EOF
runtime_text original/lib.rs > "$TMP/original-code" || stop "runtime_text refuses original/lib.rs."
norm < "$TMP/original-code" > "$TMP/expected"
while IFS='|' read -r FROM TO; do
  [ "$(LC_ALL=C grep -cxF -- "$FROM" "$TMP/expected")" = 1 ] || stop "Not once in the code of original/lib.rs: $FROM"
  LC_ALL=C awk -v from="$FROM" -v to="$TO" '$0 == from { print to; next } { print }' "$TMP/expected" > "$TMP/expected.new"
  mv "$TMP/expected.new" "$TMP/expected"
done < "$TMP/edits"
check_text() { runtime_text "$1" > "$TMP/text" || return 1; norm < "$TMP/text" | diff "$TMP/expected" -; }

# A test of check_text: an extra item, a changed constant, and a fifth `unsafe` are refused.
mkdir "$TMP/plant"
{ cat verified/lib.rs; echo 'fn extra() {}'; } > "$TMP/plant/lib.rs"
if check_text "$TMP/plant/lib.rs" > /dev/null 2>&1; then stop "check_text accepts an extra item."; fi
LC_ALL=C sed -e 's/const C1: u32 = 0b11_00000000 - 10;/const C1: u32 = 0b11_00000000 - 11;/' verified/lib.rs > "$TMP/plant/lib.rs"
! cmp -s verified/lib.rs "$TMP/plant/lib.rs" || stop "The plant of check_text changes nothing."
if check_text "$TMP/plant/lib.rs" > /dev/null 2>&1; then stop "check_text accepts a changed constant."; fi
LC_ALL=C sed -e 's/^const fn u32_impl(mut val: u32) -> u32$/const unsafe fn u32_impl(mut val: u32) -> u32/' verified/lib.rs > "$TMP/plant/lib.rs"
! cmp -s verified/lib.rs "$TMP/plant/lib.rs" || stop "The plant of check_text changes nothing."
if check_text "$TMP/plant/lib.rs" > /dev/null 2>&1; then stop "check_text accepts another unsafe function."; fi
echo "ok: check_text refuses an extra item, a changed constant and another unsafe function"

check_text verified/lib.rs || stop "The code of verified/lib.rs is not that of original/lib.rs with the four changes above."
echo "ok: the code of verified/lib.rs is that of original/lib.rs, with less_than_5 unsafe and its three calls in unsafe blocks"

# Nothing is assumed in this crate: no assume, no trusted function, no automatic lemma, and no VeriFast option in the file
# but skip_specless_fns.
if grep -nE 'assume_correct|(^|[^_[:alnum:]])assume(_[a-z_]*)?\(|-trust_fn|trust_fn|lem_auto|-allow_assume|disable_overflow_check' verified/lib.rs; then stop "Something is assumed in verified/lib.rs."; fi
[ "$(grep -c 'verifast_options' verified/lib.rs)" = 1 ] && [ "$(head -n 1 verified/lib.rs)" = '// verifast_options{skip_specless_fns}' ] || stop "verified/lib.rs sets a VeriFast option other than skip_specless_fns."
echo "ok: nothing assumed"

# A copy's body calls core's own methods (a method of core's type comes before a trait method), so VeriFast's std/lib.rsspec has a
# contract for each core method that a copy calls: `checked_ilog10` and `checked_ilog2` of each integer type, and `ilog10` and `ilog2`
# of `NonZero<T>` for each unsigned T. Each has to be, line for line (indents aside), the contract proved here for the copy of that
# method, except that for the `NonZero` methods `req <std::num::NonZero<T>>.own(?t, self);` (which the copies, safe methods, have to
# ask for) is `req true;` there: owning a NonZero takes nothing (close_NonZero_<T>_own). So VeriFast uses no contract for these methods
# that is not proved here. The specs are those of the VeriFast on the PATH (in CI, the one build-verifast.sh builds).
VF=$(command -v verifast) || stop "No verifast on the PATH."
if [ "$(head -c 2 "$VF")" = '#!' ]; then VF=$(sed -n 's/^exec "\(.*\)" "\$@"$/\1/p' "$VF"); fi
SPEC=$(dirname "$VF")/rust/std/lib.rsspec
[ -f "$SPEC" ] || stop "No $SPEC."
# contract FILE FIRST: the three contract lines after the one line FIRST (which has to be in FILE once), indents taken off.
contract() {
  [ "$(LC_ALL=C grep -cxF -- "$2" "$1")" = 1 ] || { echo "::error::Not once in $1: $2" >&2; return 1; }
  LC_ALL=C awk -v s="$2" '$0 == s { p = 1; next } p && n < 3 { sub(/^[ \t]+/, ""); print; n++ } n == 3 { exit }' "$1"
}
L=0
for T in $U $S; do
  case "$T" in u*) R=UnsignedChecked; IN='' ;; *) R=SignedChecked; IN='    ' ;; esac
  for F in checked_ilog10 checked_ilog2; do
    case "$F" in checked_ilog10) TR=${R}Ilog10 ;; *) TR=${R}Ilog2 ;; esac
    LC_ALL=C awk -v s="${IN}impl $TR for $T {" '$0 == s { getline; print; exit }' verified/lib.rs | grep -qxF "$IN    fn $F(self) -> Option<u32>" ||
      stop "The impl of $TR for $T does not start with fn $F."
    LC_ALL=C awk -v s="${IN}impl $TR for $T {" '$0 == s { getline; p = 1; next } p && n < 3 { sub(/^[ \t]+/, ""); print; n++ } n == 3 { exit }' verified/lib.rs > "$TMP/c-copy"
    contract "$SPEC" "        fn $F(self: $T) -> std::option::Option<u32>;" > "$TMP/c-spec" || stop "No single contract of $T::$F in $SPEC."
    diff "$TMP/c-copy" "$TMP/c-spec" || stop "The contract of $T::$F in VeriFast's specs is not the one proved for its copy."
    L=$((L + 1))
  done
done
for T in $U; do
  for F in ilog10 ilog2; do
    case "$F" in ilog10) TR=NonZeroIlog10 ;; *) TR=NonZeroIlog2 ;; esac
    LC_ALL=C awk -v s="    impl $TR for NonZero<$T> {" '$0 == s { getline; p = 1; next } p && n < 3 { sub(/^[ \t]+/, ""); print; n++ } n == 3 { exit }' verified/lib.rs |
      LC_ALL=C awk -v t="$T" 'NR == 1 && $0 == "//@ req <std::num::NonZero<" t ">>.own(?t, self);" { print "//@ req true;"; next } { print }' > "$TMP/c-copy"
    contract "$SPEC" "        fn $F(self: NonZero<$T>) -> u32;" > "$TMP/c-spec" || stop "No single contract of NonZero<$T>::$F in $SPEC."
    diff "$TMP/c-copy" "$TMP/c-spec" || stop "The contract of NonZero<$T>::$F in VeriFast's specs is not the one proved for its copy."
    L=$((L + 1))
  done
done
[ "$L" = 36 ] || stop "$L contracts compared instead of 36."
echo "ok: the 36 contracts of core's methods in VeriFast's specs are the ones proved for the copies"

FNS='u8_impl less_than_5 u16_impl u32_impl u64_impl u128_impl u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 panic_for_nonpositive_argument'
OUT=$TMP/out
for DEBUG in on off; do
  RUSTC_ARGS="--edition 2024 -C panic=unwind -C debug-assertions=$DEBUG"
  verifast -verbose 1 -rustc_args "$RUSTC_ARGS" -skip_specless_fns verified/lib.rs > "$OUT" 2>&1 || { grep -v '^ *|\|^[0-9]* |' "$OUT" | tail -n 20; stop "VeriFast refuses the proof (debug assertions $DEBUG)."; }
  echo "VeriFast (debug assertions $DEBUG): $(grep '^0 errors found' "$OUT")"
  grep -q '^0 errors found (1321 statements verified)' "$OUT" || stop "Not 0 errors and 1321 statements (debug assertions $DEBUG)."
  # -skip_specless_fns skips a function without a contract. So each of the 78 has to be among those VeriFast says it verifies.
  M=0
  for FN in $FNS; do
    grep -qF "Verifying function 'num::imp::int_log10::$FN'" "$OUT" || stop "Not verified (debug assertions $DEBUG): $FN"
    M=$((M + 1))
  done
  for X in NonZeroIlog10:ilog10 NonZeroIlog2:ilog2; do
    for T in $U; do
      grep -qF "Verifying function 'num::<core::num::NonZero<$T> as num::${X%%:*}>::${X#*:}'" "$OUT" || stop "Not verified (debug assertions $DEBUG): NonZero<$T>::${X#*:}"
      M=$((M + 1))
    done
  done
  for X in SignedCheckedIlog10:checked_ilog10:S SignedIlog10:ilog10:S UnsignedIlog10:ilog10:U SignedCheckedIlog2:checked_ilog2:S \
           SignedIlog2:ilog2:S UnsignedIlog2:ilog2:U; do
    TR=${X%%:*}; R=${X#*:}; F=${R%%:*}; case "${R#*:}" in S) TS=$S ;; U) TS=$U ;; esac
    for T in $TS; do
      grep -qF "Verifying function 'num::<$T as num::$TR>::$F'" "$OUT" || stop "Not verified (debug assertions $DEBUG): <$T as $TR>::$F"
      M=$((M + 1))
    done
  done
  for X in UnsignedCheckedIlog10:checked_ilog10 UnsignedCheckedIlog2:checked_ilog2; do
    for T in $U; do
      grep -qF "Verifying function '<$T as ${X%%:*}>::${X#*:}'" "$OUT" || stop "Not verified (debug assertions $DEBUG): <$T as ${X%%:*}>::${X#*:}"
      M=$((M + 1))
    done
  done
  [ "$M" = 78 ] || stop "$M functions verified instead of 78."
  echo "ok: the 78 functions are verified (debug assertions $DEBUG)"

  refinement-checker --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs > "$TMP/refinement" 2>&1 || { grep -v '^Called from\|^Raised' "$TMP/refinement" | tail -n 20; stop "verified/ does not refine original/ (debug assertions $DEBUG)."; }
  grep '^No refinement errors found' "$TMP/refinement" || stop "The refinement checker did not report success (debug assertions $DEBUG)."
done
echo "ALL CHECKS PASSED"
