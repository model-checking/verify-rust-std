set -e

# Proof of split_first_chunk and split_first_chunk_mut of library/core/src/slice/mod.rs (Challenge 17) in verified/lib.rs, with the
# two `cast_array` of library/core/src/ptr/ that they call. They call core's split_at_checked and split_at_mut_checked, whose
# contracts come from ../mod.rs-callers/linked.rsspec: the contracts that ../mod.rs-callers proves for its copies of those two
# functions (README.md). It needs the VeriFast of ../mod.rs/README.md, on the PATH as there:
#
#   export PATH=<verifast>/bin:$HOME/.rustup/toolchains/nightly-2026-09-25-<host>/bin:$PATH
#   bash verify.sh
TOOLCHAIN=${TOOLCHAIN:-nightly-2026-09-25}

cd "$(dirname "$0")"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }
LIB=../../../../library/core/src
LOWER=../mod.rs-callers
LOWEST=../mod.rs
LINKED=$LOWER/linked.rsspec

# ---- 1. The proof of the two functions that linked.rsspec gives the contracts used here, first and in this run, on this library
# text. ../mod.rs-callers/verify.sh runs ../mod.rs/verify.sh first; it checks that its copies are the library's text, proves them
# against their contracts, checks that those contracts are the ones in ../mod.rs-callers/contracts.txt, and checks linked.rsspec.
bash "$LOWER/verify.sh" > "$TMP/lower" 2>&1 || { tail -n 20 "$TMP/lower"; stop "../mod.rs-callers/verify.sh fails, so the contracts in linked.rsspec are not proved."; }
[ "$(tail -n 1 "$TMP/lower")" = "ALL CHECKS PASSED" ] || { tail -n 20 "$TMP/lower"; stop "../mod.rs-callers/verify.sh does not end with ALL CHECKS PASSED."; }
grep -qxF "ok: the 2 functions are verified (debug assertions on)" "$TMP/lower" || stop "../mod.rs-callers/verify.sh did not verify its 2 functions."
grep -qxF "ok: the 2 functions are verified (debug assertions off)" "$TMP/lower" || stop "../mod.rs-callers/verify.sh did not verify its 2 functions."
echo "ok: ../mod.rs-callers/verify.sh passes, in this run (it runs ../mod.rs/verify.sh first)"

# ---- 2. ../mod.rs-callers/linked.rsspec is exactly the file built here, again and on its own, from two things only: the fixed
# text below, with one signature line for each function, and that function's contract lines, unchanged but for 4 more spaces of
# indentation and without the lines that are only a // comment: for split_at_unchecked and split_at_mut_unchecked those in
# ../mod.rs/contracts.txt, and for split_at_checked and split_at_mut_checked, which this proof uses, the req, ens and
# on_unwind_ens lines in ../mod.rs-callers/contracts.txt, without their safety_proof. It is compared byte for byte, so it holds
# nothing else: no other function, no lemma, no predicate. VeriFast does not compare a signature line in a spec file with core's
# function (only the number of arguments and of generic parameters), so the signature lines are fixed here, for a reviewer to read:
SIG_SPLIT_AT_UNCHECKED="        unsafe fn split_at_unchecked<'a>(self: &'a [T], mid: usize) -> (&'a [T], &'a [T]);"
SIG_SPLIT_AT_MUT_UNCHECKED="        unsafe fn split_at_mut_unchecked<'a>(self: &'a mut [T], mid: usize) -> (&'a mut [T], &'a mut [T]);"
SIG_SPLIT_AT_CHECKED="        fn split_at_checked<'a>(self: &'a [T], mid: usize) -> std::option::Option<(&'a [T], &'a [T])>;"
SIG_SPLIT_AT_MUT_CHECKED="        fn split_at_mut_checked<'a>(self: &'a mut [T], mid: usize) -> std::option::Option<(&'a mut [T], &'a mut [T])>;"
# lowest_contract SIGNATURE: the contract lines after SIGNATURE in ../mod.rs/contracts.txt, up to the `    {` of the body.
lowest_contract() {
  awk -v s="$1" '
    $0 == s { n++; p = 1; next }
    p && $0 == "    {" { p = 0; next }
    p && /^    \/\/([^@]|$)/ { next }
    p { print "    " $0 }
    END { exit n != 1 }' "$LOWEST/contracts.txt"
}
# lower_contract SIGNATURE: the contract lines after SIGNATURE in ../mod.rs-callers/contracts.txt, up to and with its
# `    //@ on_unwind_ens false;`. What follows, up to the `    {` of the body, has to be its safety_proof block and nothing else, and
# is left out.
lower_contract() {
  awk -v s="$1" '
    $0 == s { n++; p = 1; next }
    p == 1 && $0 == "    {" { bad = 1; p = 0; next }
    p == 1 && /^    \/\/([^@]|$)/ { next }
    p == 1 { print "    " $0; if ($0 == "    //@ on_unwind_ens false;") p = 2; next }
    p == 2 { if ($0 != "    /*@") bad = 1; p = 3; next }
    p == 3 { if ($0 != "    safety_proof {") bad = 1; p = 4; next }
    p == 4 && $0 == "    {" { if (last != "    @*/") bad = 1; p = 0; done++; next }
    p == 4 { last = $0; next }
    END { exit n != 1 || done != 1 || bad }' "$LOWER/contracts.txt"
}
{
  printf '%s\n' 'mod slice {' '' '    impl<T> [T] {' ''
  printf '%s\n' "$SIG_SPLIT_AT_UNCHECKED"
  lowest_contract "    pub const unsafe fn split_at_unchecked(&self, mid: usize) -> (&[T], &[T])" || stop "split_at_unchecked is not once in ../mod.rs/contracts.txt."
  printf '%s\n' '' "$SIG_SPLIT_AT_MUT_UNCHECKED"
  lowest_contract "    pub const unsafe fn split_at_mut_unchecked(&mut self, mid: usize) -> (&mut [T], &mut [T])" || stop "split_at_mut_unchecked is not once in ../mod.rs/contracts.txt."
  printf '%s\n' '' "$SIG_SPLIT_AT_CHECKED"
  lower_contract "    pub const fn split_at_checked(&self, mid: usize) -> Option<(&[T], &[T])>" || stop "split_at_checked is not once in ../mod.rs-callers/contracts.txt, or not with only a safety_proof after its on_unwind_ens."
  printf '%s\n' '' "$SIG_SPLIT_AT_MUT_CHECKED"
  lower_contract "    pub const fn split_at_mut_checked(&mut self, mid: usize) -> Option<(&mut [T], &mut [T])>" || stop "split_at_mut_checked is not once in ../mod.rs-callers/contracts.txt, or not with only a safety_proof after its on_unwind_ens."
  printf '%s\n' '' '    }' '' '}'
} > "$TMP/linked"
check_linked() { cmp -s "$TMP/linked" "$1"; }
# A test of check_linked: changed signature lines of the two functions this proof uses (a 'static result, &'a mut for &'a, &'a for
# &'a mut, all of which VeriFast accepts), changed ens and req lines, and an extra lemma, are refused. Each plant has to change
# the file.
plant() {
  sed -e "$1" "$LINKED" > "$TMP/plant"
  ! cmp -s "$LINKED" "$TMP/plant" || stop "The plant of $2 changes nothing."
  if check_linked "$TMP/plant"; then stop "check_linked accepts $2."; fi
}
plant "s/-> std::option::Option<(&'a \[T\], &'a \[T\])>;/-> std::option::Option<(\&'static [T], \&'static [T])>;/" "a split_at_checked line with a 'static result"
plant "s/-> std::option::Option<(&'a mut \[T\], &'a mut \[T\])>;/-> std::option::Option<(\&'static mut [T], \&'static mut [T])>;/" "a split_at_mut_checked line with a 'static result"
plant "s/fn split_at_checked<'a>(self: &'a \[T\]/fn split_at_checked<'a>(self: \&'a mut [T]/" "a split_at_checked line with &'a mut self"
plant "s/fn split_at_mut_checked<'a>(self: &'a mut \[T\]/fn split_at_mut_checked<'a>(self: \&'a [T]/" "a split_at_mut_checked line with a shared self"
plant "s/std::option::Option<(&'a mut \[T\], &'a mut \[T\])>;/std::option::Option<(\&'a mut [T], \&'a [T])>;/" "a split_at_mut_checked line with a shared second part"
plant "s/fn split_at_checked<'a>/unsafe fn split_at_checked<'a>/" "a split_at_checked line made unsafe"
plant 's/r.0.len() == mid &\*&/r.0.len() == mid + 1 \&*\&/' "a changed ens line of split_at_checked"
plant 's/Option::None => self.len() < mid,/Option::None => true,/' "a changed None case of split_at_checked"
plant 's/\/\/@ req thread_token(?t) &\*& full_borrow(?k/\/\/@ req thread_token(?t) \&*\& [_]full_borrow(?k/' "a changed req line of split_at_mut_checked"
{ cat "$LINKED"; printf '%s\n' '/*@' 'lem extra();' '    req true;' '    ens false;' '@*/'; } > "$TMP/plant"
if check_linked "$TMP/plant"; then stop "check_linked accepts an extra lemma at the end."; fi
awk '{ print } $0 == "    impl<T> [T] {" { print "        /*@ lem extra(); req true; ens false; @*/" }' "$LINKED" > "$TMP/plant"
if check_linked "$TMP/plant"; then stop "check_linked accepts an extra lemma inside the impl."; fi
echo "ok: check_linked refuses changed signature lines, changed req and ens lines and an extra lemma"
check_linked "$LINKED" || { diff "$TMP/linked" "$LINKED"; stop "../mod.rs-callers/linked.rsspec is not the fixed text with the contracts of ../mod.rs/contracts.txt and ../mod.rs-callers/contracts.txt."; }
echo "ok: ../mod.rs-callers/linked.rsspec is the fixed text with the contracts of ../mod.rs/contracts.txt and ../mod.rs-callers/contracts.txt, byte for byte"

# ---- 3. original/lib.rs is the library's text.
# runtime_text is that of ../mod.rs/verify.sh (which tests it, in step 1): the text of a file without comments and ghost code.
RUNTIME_TEXT=$(awk '
  $0 == "RUNTIME_TEXT='\''" { p = 1; next }
  p && /^END .*exit bad }'\''$/ { print substr($0, 1, length($0) - 1); n++; exit }
  p { print }
  END { exit n != 1 }' "$LOWEST/verify.sh") || stop "runtime_text is not found in ../mod.rs/verify.sh."
runtime_text() { LC_ALL=C awk "$RUNTIME_TEXT" "$1"; }

# The compile inputs are exactly original/lib.rs, verified/lib.rs and ../mod.rs-callers/linked.rsspec, in plain ASCII.
[ "$(cd original && find . -type f | LC_ALL=C sort)" = "./lib.rs" ] || stop "original/ has other files than lib.rs."
[ "$(cd verified && find . -type f | LC_ALL=C sort)" = "./lib.rs" ] || stop "verified/ has other files than lib.rs."
for F in original/lib.rs verified/lib.rs "$LINKED"; do
  if LC_ALL=C grep -n "$(printf '[^\t -~]')" "$F"; then stop "$F has a character other than tab, newline and printable ASCII."; fi
done
echo "ok: the compile inputs are original/lib.rs, verified/lib.rs and ../mod.rs-callers/linked.rsspec, in plain ASCII"

# The whole code of original/lib.rs is rebuilt from this template and the library, as in ../mod.rs/verify.sh: a line
# `@@FILE|SIGNATURE` stands for the function of library/core/src/FILE with that signature line, with its attributes. The rest is the
# crate attributes. The calls of split_at_checked and split_at_mut_checked reach core's functions: this crate has no copy of them.
# The calls of cast_array reach the copies here, as in ../mod.rs: core's is unstable, its feature is off, and
# unstable_name_collisions lets rustc pick ours.
cat > "$TMP/template" <<'EOF'
#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![allow(unexpected_cfgs)]
#![allow(unstable_name_collisions)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![rustc_coherence_is_core]
#![stable(feature = "rust1", since = "1.0.0")]
mod ptr {
impl<T> *const T {
@@ptr/const_ptr.rs|    pub const fn cast_array<const N: usize>(self) -> *const [T; N] {
}
impl<T> *mut T {
@@ptr/mut_ptr.rs|    pub const fn cast_array<const N: usize>(self) -> *mut [T; N] {
}
}
mod slice {
impl<T> [T] {
@@slice/mod.rs|    pub const fn split_first_chunk<const N: usize>(&self) -> Option<(&[T; N], &[T])> {
@@slice/mod.rs|    pub const fn split_first_chunk_mut<const N: usize>(
}
}
EOF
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
[ "$N" = 4 ] || stop "$N functions taken from the library instead of 4."
check_text() { runtime_text "$1" > "$TMP/text" || return 1; diff "$TMP/expected" "$TMP/text"; }
[ "${1:-}" = --print-expected ] && { cat "$TMP/expected"; exit 0; }

# A test of check_text: a changed body, and an extra item, are refused.
mkdir "$TMP/plant.d"
awk '!d && index($0, "self.split_at_checked(N)") { sub(/split_at_checked\(N\)/, "split_at_checked(N - 1)"); d = 1 } { print }' original/lib.rs > "$TMP/plant.d/lib.rs"
! cmp -s original/lib.rs "$TMP/plant.d/lib.rs" || stop "The plant of check_text changes nothing."
if check_text "$TMP/plant.d/lib.rs" > /dev/null 2>&1; then stop "check_text accepts a changed body."; fi
{ cat original/lib.rs; echo 'fn extra() {}'; } > "$TMP/plant.d/lib.rs"
if check_text "$TMP/plant.d/lib.rs" > /dev/null 2>&1; then stop "check_text accepts an extra item."; fi
echo "ok: check_text refuses a changed body and an extra item"

check_text original/lib.rs || stop "The code of original/lib.rs is not the crate attributes and the library's 4 functions."
if grep -n '@' original/lib.rs; then stop "original/lib.rs has ghost code."; fi
echo "ok: the whole code of original/lib.rs is the crate attributes and the library's 4 functions (attributes, signatures, bodies)"

# ---- 4. verified/lib.rs: nothing assumed, its code pinned, its contracts pinned.
if grep -nE 'assume_correct|(^|[^_[:alnum:]])assume([[:space:](]|$)|-trust_fn|lem_auto|^ *(//@ *)?lem [^{]*;[ ]*$' verified/lib.rs; then stop "Something is assumed in verified/lib.rs."; fi
echo "ok: nothing assumed"

# The whole code of verified/lib.rs is that of original/lib.rs, except for the differences in verified-code.diff: each `{` of a body
# on its own line after the contract, and the bindings `r` (split_first_chunk) and `p` (split_first_chunk_mut) that give ghost
# code a place to run.
runtime_text verified/lib.rs > "$TMP/vcode" || stop "runtime_text refuses verified/lib.rs."
runtime_text original/lib.rs > "$TMP/ocode" || stop "runtime_text refuses original/lib.rs."
diff "$TMP/ocode" "$TMP/vcode" > "$TMP/codediff" && stop "The code of verified/lib.rs is that of original/lib.rs: verified-code.diff expects differences."
awk '{ print } /^    pub const fn split_first_chunk</ && !d { print "        let _ = \"x\";"; d = 1 }' verified/lib.rs > "$TMP/plant.d/lib.rs"
runtime_text "$TMP/plant.d/lib.rs" > "$TMP/pcode" || stop "runtime_text refuses the plant."
diff "$TMP/ocode" "$TMP/pcode" | cmp -s - verified-code.diff && stop "The code check accepts an extra string in verified/lib.rs."
diff verified-code.diff "$TMP/codediff" || stop "The code of verified/lib.rs differs from original/lib.rs in other ways than verified-code.diff."
echo "ok: the code of verified/lib.rs is that of original/lib.rs with exactly the differences of verified-code.diff"

# Ghost declarations only in the ghost block before `mod ptr`, at the top level.
if awk '/^mod ptr \{$/ { m = 1 } m && /^[[:space:]]*(\/\/@[[:space:]]*)?(inductive|fix|fix_auto|pred|pred_ctor|pred_fam|lem|lem_auto|lem_type|type_pred_decl|type_pred_def|abstract_type)[[:space:]]/ { print FILENAME ":" NR ": " $0; f = 1 } END { exit !f }' verified/lib.rs; then
  stop "verified/lib.rs declares ghost items inside its modules."
fi
echo "ok: ghost declarations only before mod ptr"

# The contracts are pinned in contracts.txt: for each function, its signature line and every line after it up to the `    {` of
# its body (contract, safety proof and comments), as in ../mod.rs/verify.sh.
contracts() {
  if grep -nE '[[:space:]]$' "$1"; then echo "::error::a line of $1 ends in white space"; return 1; fi
  if grep -nE '/\*([^@]|$)' "$1"; then echo "::error::$1 has a comment /* */ that is not ghost code"; return 1; fi
  if grep -nE '^[[:space:]]*[^/[:space:]].*(//|/\*@)' "$1"; then echo "::error::$1 has a comment or ghost code beside code"; return 1; fi
  runtime_text "$1" > "$TMP/ctext" || return 1
  for S in "    pub const fn cast_array<const N: usize>(self) -> *const [T; N]" \
           "    pub const fn cast_array<const N: usize>(self) -> *mut [T; N]" \
           "    pub const fn split_first_chunk<const N: usize>(&self) -> Option<(&[T; N], &[T])>" \
           "    pub const fn split_first_chunk_mut<const N: usize>("; do
    [ "$(grep -cxF -- "$S" "$1")" = 1 ] || { echo "::error::not once in $1: $S"; return 1; }
    [ "$(grep -cxF -- "$S" "$TMP/ctext")" = 1 ] || { echo "::error::not once in the code of $1: $S"; return 1; }
    awk -v s="$S" '$0 == s { p = 1 } p { print } p && $0 == "    {" { exit }' "$1"
  done
}
contracts verified/lib.rs > "$TMP/contracts" || stop "A signature is not once in verified/lib.rs."
awk '!d { d = sub(/Option::None => self.len\(\) < int_of_const\(typeid\(N\)\),$/, "Option::None => self.len() < int_of_const(typeid(N)) \\&*\\& 1 == 1,") } { print }' verified/lib.rs > "$TMP/plant.d/lib.rs"
! cmp -s verified/lib.rs "$TMP/plant.d/lib.rs" || stop "The plant of the contract check changes nothing."
contracts "$TMP/plant.d/lib.rs" | diff -q contracts.txt - > /dev/null && stop "The contract check accepts a changed postcondition."
diff contracts.txt "$TMP/contracts" || stop "The contracts in verified/lib.rs are not those of contracts.txt."
echo "ok: the contracts are those of contracts.txt"

# Code only from verified/lib.rs itself, and only the modules ptr and slice.
runtime_text verified/lib.rs > "$TMP/vtext" || stop "runtime_text refuses verified/lib.rs."
if grep -nwE 'path|include|include_str|include_bytes' "$TMP/vtext"; then stop "The code of verified/lib.rs names path or include."; fi
if grep -nw 'mod' "$TMP/vtext" | grep -vxE '[0-9]+:mod (ptr|slice) \{'; then stop "verified/lib.rs has a module other than ptr and slice."; fi
if grep -nE 'include(_str|_bytes)?!|#\[path|^[[:space:]]*(pub(\([a-z]+\))?[[:space:]]+)?mod[[:space:]]+[A-Za-z_][A-Za-z0-9_]*[[:space:]]*;' verified/lib.rs original/lib.rs; then
  stop "A file reads another source file (include!, #[path] or mod x;)."
fi
echo "ok: no path, no include, and only the modules ptr and slice"

# ---- 5. VeriFast, with ../mod.rs-callers/linked.rsspec as the only spec file added, and without -allow_dead_code.
FNS='ptr::<impl *const T>::cast_array|ptr::<impl *mut T>::cast_array|slice::<impl [T]>::split_first_chunk|slice::<impl [T]>::split_first_chunk_mut'
OUT=$TMP/out
for DEBUG in on off; do
  RUSTC_ARGS="--edition 2024 -C panic=unwind -C debug-assertions=$DEBUG -C overflow-checks=$DEBUG"
  # Without linked.rsspec, VeriFast has no contract for the functions that the two call: the calls reach core's functions.
  if verifast -verbose 1 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths verified/lib.rs > "$OUT" 2>&1; then
    stop "VeriFast accepts the proof without linked.rsspec (debug assertions $DEBUG)."
  fi
  grep -qF 'error: No such function: std::slice::<impl [T]>::split_at_checked' "$OUT" || { tail -n 20 "$OUT"; stop "Without linked.rsspec VeriFast fails for another reason (debug assertions $DEBUG)."; }
  echo "ok: without linked.rsspec, VeriFast has no contract for core's split_at_checked (debug assertions $DEBUG)"
  verifast -verbose 1 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -extern_spec "std=$LINKED" verified/lib.rs > "$OUT" 2>&1 || { tail -n 20 "$OUT"; stop "VeriFast refuses the proof (debug assertions $DEBUG)."; }
  echo "VeriFast (debug assertions $DEBUG): $(grep '^0 errors found' "$OUT")"
  grep -q '^0 errors found (243 statements verified)' "$OUT" || stop "Not 0 errors and 243 statements (debug assertions $DEBUG)."
  M=0
  IFS='|'
  for FN in $FNS; do
    grep -qF "Verifying function '$FN'" "$OUT" || stop "Not verified (debug assertions $DEBUG): $FN"
    M=$((M + 1))
  done
  unset IFS
  [ "$M" = 4 ] || stop "$M functions verified instead of 4."
  echo "ok: the 4 functions are verified (debug assertions $DEBUG)"

  refinement-checker --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs > "$TMP/refinement" 2>&1 || { tail -n 20 "$TMP/refinement"; stop "verified/ does not refine original/ (debug assertions $DEBUG)."; }
  grep '^No refinement errors found' "$TMP/refinement" || stop "The refinement checker did not report success (debug assertions $DEBUG)."
done
echo "ALL CHECKS PASSED"
