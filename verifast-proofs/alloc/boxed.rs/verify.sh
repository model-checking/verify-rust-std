set -e

# Proof of functions of library/alloc/src/boxed.rs (Challenge 29), partial.
#
# Box is the lang item "owned_box", so its functions can only be compiled in the crate that defines it: the crate here is a
# copy of the `alloc` of the Rust toolchain that VeriFast uses (nightly-2026-09-25), the one in VeriFast's own tests
# (tests/rust/safe_abstraction/vec/original), in which boxed.rs and boxed/ are this repository's library/alloc/src/boxed.rs and
# library/alloc/src/boxed/, with the changes that library-edits.txt lists (attributes the older compiler does not know, and one
# call of a function that its core does not have), and nothing else. copy-edits.txt lists the changes to the rest of the copy.
#
# This proof needs the VeriFast that README.md names, which is not a release, so it is not yet called from
# check-verifast-proofs.sh. Put the `bin` directory of the VeriFast that build-verifast.sh builds on the PATH, and the `bin`
# directory of TOOLCHAIN before any other `rustc` (VeriFast's Rust front end loads that toolchain's rustc_driver):
#
#   export PATH=<verifast>/bin:$HOME/.rustup/toolchains/nightly-2026-09-25-<host>/bin:$PATH
#   bash verify.sh
#
# VERIFAST_SOURCE is the source tree of that VeriFast (by default the `source` folder next to its `bin`, as build-verifast.sh
# makes it): its tests/rust/safe_abstraction/vec/original is the copy that original/ is checked against.
TOOLCHAIN=${TOOLCHAIN:-nightly-2026-09-25}

cd "$(dirname "$0")"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }
LIB=../../../library/alloc/src
VF_BIN=$(dirname "$(command -v verifast)") || stop "verifast is not on the PATH."
VERIFAST_SOURCE=${VERIFAST_SOURCE:-$VF_BIN/../source}
COPY=$VERIFAST_SOURCE/tests/rust/safe_abstraction/vec/original
[ -f "$COPY/lib.rs" ] || stop "No copy of alloc at $COPY: set VERIFAST_SOURCE to the source tree of the VeriFast on the PATH."

# The files of this proof have no byte that is a control character other than the line feed (no NUL, no tab, no carriage
# return): every check below reads them as lines of text.
BAD=$( (find original verified -type f; ls library-edits.txt copy-edits.txt contracts.txt) | LC_ALL=C sort | while IFS= read -r F; do
  [ "$(LC_ALL=C tr -d '\012\040-\176\200-\377' < "$F" | wc -c | tr -d ' ')" = 0 ] || echo "$F"
done)
[ -z "$BAD" ] || stop "A file of this proof has a control character other than the line feed: $BAD"
echo "ok: no control characters"

# edits_of FILE NAME: the section `=== NAME` of FILE (library-edits.txt or copy-edits.txt).
edits_of() { awk -v f="=== $2" '/^=== / { p = ($0 == f); next } p { print }' "$1"; }
# check_edits FROM TO LIST NAME: `diff FROM/NAME TO/NAME` is exactly the section NAME of LIST.
check_edits() {
  edits_of "$3" "$4" > "$TMP/expected"
  diff "$1/$4" "$2/$4" > "$TMP/actual" || [ $? = 1 ] || stop "diff failed on $4."
  cmp -s "$TMP/expected" "$TMP/actual" || { diff "$TMP/expected" "$TMP/actual"; stop "$2/$4 differs from $1/$4 in another way than $3 says."; }
}

# original/boxed.rs and original/boxed/ are the library's, with the changes in library-edits.txt and no other.
BOXED='boxed.rs boxed/convert.rs boxed/iter.rs boxed/thin.rs'
[ "$(ls "$LIB/boxed" | LC_ALL=C sort | tr '\n' ' ')" = "convert.rs iter.rs thin.rs " ] || stop "library/alloc/src/boxed has other files than original/boxed."
[ "$(ls original/boxed | LC_ALL=C sort | tr '\n' ' ')" = "convert.rs iter.rs thin.rs " ] || stop "original/boxed has other files."
[ "$(grep -c '^=== ' library-edits.txt)" = 4 ] || stop "library-edits.txt has other sections than the four files."
for F in $BOXED; do check_edits "$LIB" original library-edits.txt "$F"; done
echo "ok: original/boxed.rs and original/boxed/ are the library's, changed only as library-edits.txt says"

# The rest of original/ is VeriFast's copy of alloc, changed only as copy-edits.txt says, with the same files.
(cd "$COPY" && find . -type f | LC_ALL=C sort) > "$TMP/copy-files"
(cd original && find . -type f | LC_ALL=C sort) > "$TMP/original-files"
cmp -s "$TMP/copy-files" "$TMP/original-files" || { diff "$TMP/copy-files" "$TMP/original-files"; stop "original/ has other files than VeriFast's copy of alloc."; }
EDITED=$(grep '^=== ' copy-edits.txt | sed -e 's/^=== //')
while IFS= read -r F; do
  F=${F#./}
  case " $BOXED " in *" $F "*) continue ;; esac
  case " $(echo $EDITED) " in
    *" $F "*) check_edits "$COPY" original copy-edits.txt "$F" ;;
    *) cmp -s "$COPY/$F" "original/$F" || stop "original/$F differs from VeriFast's copy, and copy-edits.txt does not name it." ;;
  esac
done < "$TMP/original-files"
echo "ok: the rest of original/ is VeriFast's copy of alloc, changed only as copy-edits.txt says"

# verified/ has the same files as original/, and only boxed.rs differs.
(cd verified && find . -type f | LC_ALL=C sort) > "$TMP/verified-files"
cmp -s "$TMP/original-files" "$TMP/verified-files" || { diff "$TMP/original-files" "$TMP/verified-files"; stop "verified/ has other files than original/."; }
while IFS= read -r F; do
  F=${F#./}
  [ "$F" = boxed.rs ] && continue
  cmp -s "original/$F" "verified/$F" || stop "verified/$F differs from original/$F (only boxed.rs has the proof)."
done < "$TMP/original-files"
echo "ok: verified/ is original/ but for boxed.rs"

# runtime_text takes out each ghost comment /*@ ... @*/ and each // comment, and nothing else of its line, then the empty
# lines. It reads the file as rustc does: strings, raw strings, chars and nested /* */ comments, so a // or a /*@ in a
# string is code. A line with code beside the /*@ that opens, or the @*/ that closes, a ghost comment over several lines
# is refused (exit 1), as is a file that ends inside a comment or a string. (The same text as in the proofs of Challenges 2
# and 24.)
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

# A contract goes between a function's signature and its body, so in verified/ the `{` that opens such a body is on a line of
# its own. join_braces puts each line that is only a `{` (after its indent) back at the end of the line before it, after one
# space: that is the only change of layout that the comparison below lets through.
join_braces() { awk 'NR > 1 && /^[ ]*\{$/ { prev = prev " {"; next } NR > 1 { print prev } { prev = $0 } END { if (NR) print prev }'; }

# A test of runtime_text. Code beside a ghost comment over several lines is refused, at either end. A @ in a ghost comment on
# one line, and a // in a string, hide nothing.
printf '%s\n' 'fn f() {' '    if n > 3 { loop { /*@ inv true; @*/ } } /*@' '    lemma();' '    @*/' '}' > "$TMP/plant.rs"
if runtime_text "$TMP/plant.rs" > /dev/null 2>&1; then stop "runtime_text accepts code before a /*@ that opens a ghost comment over several lines."; fi
printf '%s\n' 'fn f() {' '    /*@' '    lemma();' '    @*/ loop {}' '}' > "$TMP/plant.rs"
if runtime_text "$TMP/plant.rs" > /dev/null 2>&1; then stop "runtime_text accepts code after a @*/ that closes a ghost comment over several lines."; fi
printf '%s\n' '    let s = "a//b"; /*@ assert x@y; @*/ g(); // c' '    /*@ assert a@b; @*/' '    h();' > "$TMP/plant.rs"
[ "$(runtime_text "$TMP/plant.rs")" = "$(printf '%s\n' '    let s = "a//b";  g();' '    h();')" ] || stop "runtime_text hides code after a @ in a ghost comment or a // in a string."
# A test of join_braces: a `{` on its own line goes back to the line before; one with code beside it does not.
[ "$(printf '%s\n' '    fn f() -> u8' '    {' '        { 1 }' '    }' | join_braces)" = "$(printf '%s\n' '    fn f() -> u8 {' '        { 1 }' '    }')" ] || stop "join_braces does not join a lone { to the line before."
echo "ok: runtime_text refuses code beside a ghost comment over several lines; join_braces joins only a lone {"

# The code of verified/boxed.rs is that of original/boxed.rs, character for character but for where the `{` of a body with a
# contract is.
runtime_text original/boxed.rs | join_braces > "$TMP/original" || stop "runtime_text refuses original/boxed.rs."
runtime_text verified/boxed.rs | join_braces > "$TMP/verified" || stop "runtime_text refuses verified/boxed.rs."
diff "$TMP/original" "$TMP/verified" || stop "The code of verified/boxed.rs differs from that of original/boxed.rs."
# A test of the comparison: a changed character of code in verified/boxed.rs is noticed.
awk '!d && /Box\(unsafe \{ BoxRaw::new_unchecked\(raw\) \}, alloc\)/ { sub(/new_unchecked\(raw\)/, "new_unchecked(raw.wrapping_add(0))"); d = 1 } { print } END { if (!d) exit 1 }' \
  verified/boxed.rs > "$TMP/plant.rs" || stop "Self-test: the body of from_raw_in is not in verified/boxed.rs."
runtime_text "$TMP/plant.rs" | join_braces > "$TMP/plant" || stop "runtime_text refuses the plant."
if diff "$TMP/original" "$TMP/plant" > /dev/null; then stop "Self-test: a change of the code of verified/boxed.rs is not noticed."; fi
echo "ok: the code of verified/boxed.rs is that of original/boxed.rs (self-test: a changed body is noticed)"

# The whole ghost text of verified/boxed.rs (each line with //@, and each /*@ ... @*/ comment) is exactly contracts.txt: the contracts
# of BoxRaw::new_unchecked, from_raw, from_non_null, from_raw_in, from_non_null_in and into_raw_with_allocator; the predicate
# Box_owns, the definition of what a valid box owns (<Box<T, A>>.own) and the two trusted lemmas; the ghost statement of from_raw_in
# (it closes Box_owns) and those of into_raw_with_allocator. So a contract cannot be made weaker, or another one added, without this
# file showing it. (Some parts of a precondition, such as the alignment, are not used by the body; only this check holds them.)
ghost_text() { awk '/\/\*@/ { g = 1 } g || /\/\/@/ { print } /@\*\// { g = 0 }' "$1"; }
ghost_text verified/boxed.rs > "$TMP/ghost"
diff contracts.txt "$TMP/ghost" || stop "The ghost text of verified/boxed.rs is not contracts.txt."
echo "ok: the contracts of verified/boxed.rs are contracts.txt"

# Only the two trusted lemmas are assumed. VeriFast runs with -allow_assume, as their bodies are `assume(false);`; and the files
# have no `assume_correct`, no `-trust_fn` and no other options for VeriFast than `skip_specless_fns`. This looks for every
# whole-word token `assume` in every file of verified/, wherever it is (code, ghost code or a comment) and whatever follows it: the
# list of lines that have one has to be exactly EXPECTED_ASSUME. Two are the bodies of the trusted lemmas Box_own_mono and Box_send
# in verified/boxed.rs, whose whole text is TRUSTED_LEMMAS below (so their contracts cannot be made stronger either); all the
# others are the library's own text (comments, a Kani harness, which is not compiled here, and the intrinsic `assume` of
# vec/mod.rs, a hint to the code generator in a function without a contract), none of it ghost code.
assume_lines() {
  (cd "$1" && find . -type f | LC_ALL=C sort | while IFS= read -r F; do
    awk -v f="${F#./}" '{ t = " " $0 " "; n = 0
      while (match(t, /[^_[:alnum:]]assume[^_[:alnum:]]/)) { n++; t = substr(t, RSTART + 7) }
      if (n) { l = $0; sub(/^[[:space:]]+/, "", l); print f ": " n ": " l } }' "$F"
  done)
}
EXPECTED_ASSUME='alloc.rs: 1: /// cannot assume anything about what the allocator does, other than the documented requirements.
alloc.rs: 1: /// cannot assume anything about what the allocator does, other than the documented requirements.
alloc.rs: 1: /// cannot assume anything about what the allocator does, other than the documented requirements.
alloc.rs: 1: /// function cannot assume anything about what the allocator does, other than the documented
boxed.rs: 1: assume(false);
boxed.rs: 1: assume(false);
boxed.rs: 1: // `check_assume_init_{i32,zst,bool}` harnesses in `mod verify` assume the precondition
boxed.rs: 1: // on it), so these are plain proofs that mirror the contract: assume the precondition,
boxed.rs: 1: kani::assume(ub_checks::can_dereference((&*slot as *const MaybeUninit<T>).cast::<T>()));
ffi/c_str.rs: 1: // but using `checked_add` allows LLVM to assume that capacity never overflows
io/buffered/bufreader.rs: 1: // it should be safe to assume that remainder fits within an i64 as the alternative
io/read.rs: 1: /// Correspondingly, however, *callers* of this method in unsafe code must not assume
rc.rs: 1: /// would otherwise add a cost to all equality checks on refs. We assume that `Rc`s are used to
rc.rs: 1: // We insert an `assume` here to hint LLVM at an otherwise
rc.rs: 1: // We insert an `assume` here to hint LLVM at an otherwise
sync.rs: 1: /// would otherwise add a cost to all equality checks on refs. We assume that `Arc`s are used to
vec/mod.rs: 1: unsafe { intrinsics::assume(len <= T::MAX_SLICE_LEN) };'
[ "$(assume_lines verified)" = "$EXPECTED_ASSUME" ] || { assume_lines verified; stop "An assume token in verified/ (see the lines above)."; }
if grep -rn -e 'assume_correct' -e 'trust_fn' -e 'lem_auto' verified; then stop "Something is assumed in verified/."; fi
[ "$(grep -rn 'verifast_options' verified)" = 'verified/lib.rs:1:// verifast_options{skip_specless_fns}' ] || { grep -rn 'verifast_options' verified; stop "verified/ asks VeriFast for other options than skip_specless_fns."; }
cp -R verified "$TMP/assume-selftest"
awk '!d && /^ *\/\/@ ens / { print "    //@ assume\t(false);"; d = 1 } { print } END { if (!d) exit 1 }' verified/boxed.rs > "$TMP/assume-selftest/boxed.rs" \
  || stop "Self-test: no //@ ens line in verified/boxed.rs."
[ "$(assume_lines "$TMP/assume-selftest")" != "$EXPECTED_ASSUME" ] || stop "Self-test: an assume with a tab before ( was not noticed."
echo "ok: only the two trusted lemmas assume anything (self-test: an assume with a tab before ( is noticed)"

# The two trusted lemmas, whole, and the definition of <Box<T, A>>.own, which gives them their meaning. VeriFast checks a written lemma only against the obligation it generates, by implication, so it
# would also accept a stronger, false lemma (for instance one without `is_subtype_of::<A0, A1>() == true` or without
# `is_Send(typeid(Box<T, A>)) == true` in its precondition). So their text is pinned here as well as in contracts.txt: the lines
# of verified/boxed.rs from `pred<T, A> <Box<T, A>>.own` to the `}` that closes Box_send are exactly TRUSTED_LEMMAS, and there is no other
# `lem` in verified/boxed.rs. See README.md, "Assumptions", for why each is true.
cat > "$TMP/trusted-lemmas" <<'TRUSTED_LEMMAS'
pred<T, A> <Box<T, A>>.own(t, b) =
    std::alloc::Allocator::<A>(t, b.1, ?alloc_id) &*&
    points_to_at_lft(alloc_id.lft, b.0.pointer.as_ptr(), ?value) &*& <T>.own(t, value) &*&
    (b.0.pointer.as_ptr() as pointer).address % std::mem::align_of_val(b.0.pointer.as_ptr()) == 0 &*&
    if std::mem::size_of_val(b.0.pointer.as_ptr()) == 0 { true } else {
        std::alloc::alloc_block_in(alloc_id, strip_pointer_metadata(b.0.pointer.as_ptr() as pointer) as *u8, std::alloc::Layout::for_value(b.0.pointer.as_ptr()))
    };

lem Box_own_mono<T0: ?Sized, T1: ?Sized, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& Box_own::<T0, A0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& Box_own::<T1, A1>(t, Box::<T1, A1> { 0: upcast(v.0), 1: upcast(v.1) });
{
    assume(false);
}

lem Box_send<T: ?Sized, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Send(typeid(Box<T, A>)) == true &*& Box_own::<T, A>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<A>() &*& Box_own::<T, A>(t1, v);
{
    assume(false);
}
TRUSTED_LEMMAS
awk '/^pred<T, A> <Box<T, A>>\.own\(t, b\) =$/ { p = 1 } p { print } p && /^}$/ { if (++n == 2) exit }' verified/boxed.rs > "$TMP/lemmas"
cmp -s "$TMP/trusted-lemmas" "$TMP/lemmas" || { diff "$TMP/trusted-lemmas" "$TMP/lemmas" || true; stop "The own definition and the trusted lemmas of verified/boxed.rs are not TRUSTED_LEMMAS."; }
[ "$(grep -c -E '^[[:space:]]*(lem|lem_auto|lemma)[[:space:]]' verified/boxed.rs)" = 2 ] || { grep -n -E '^[[:space:]]*(lem|lem_auto|lemma)[[:space:]]' verified/boxed.rs; stop "verified/boxed.rs has other lemmas than the two trusted ones."; }
echo "ok: <Box<T, A>>.own and the two trusted lemmas are exactly TRUSTED_LEMMAS, and there is no other lemma"

# The stand-in for the crate `safety`, whose attributes `requires` and `ensures` the library's boxed.rs uses (for Kani). Each returns
# the item unchanged, as the real crate does without Kani; it is checked here, byte for byte, as it could change the code.
cat > "$TMP/safety.rs" <<'STUB'
//! No-op `safety` attribute macros: same behaviour as verify-rust-std
//! library/contracts/safety/src/runtime.rs (non-Kani build), without its crates.io dependencies.
extern crate proc_macro;
use proc_macro::TokenStream;

/// `#[requires(..)]`: returns the item unchanged.
#[proc_macro_attribute]
pub fn requires(_attr: TokenStream, item: TokenStream) -> TokenStream { item }
/// `#[ensures(..)]`: returns the item unchanged.
#[proc_macro_attribute]
pub fn ensures(_attr: TokenStream, item: TokenStream) -> TokenStream { item }
STUB
cmp -s "$TMP/safety.rs" safety-stub/safety.rs || stop "safety-stub/safety.rs is not the stand-in that returns each item unchanged."
[ "$(ls safety-stub)" = safety.rs ] || stop "safety-stub has other files."
echo "ok: safety-stub/safety.rs returns each item unchanged"
RUSTUP_TOOLCHAIN=$TOOLCHAIN rustc --crate-type proc-macro --edition 2024 --out-dir "$TMP" safety-stub/safety.rs
SAFETY=$(ls "$TMP"/libsafety.*)

# The functions that this proof claims, as VeriFast names them, the helper it also verifies, and the lemmas: the two trusted ones
# (above) and Box_upcast, which VeriFast itself generates for a struct whose `own` the crate defines, and whose body VeriFast
# assumes (the generated body is `assume(false)`; it is not text of this crate): the upcast of a Box is the Box of the upcasts of
# its fields.
CLAIMED="boxed::Box::<T, A>::from_raw_in
boxed::Box::<T, A>::from_non_null_in
boxed::Box::<T>::from_raw
boxed::Box::<T>::from_non_null
boxed::Box::<T, A>::into_raw_with_allocator"
HELPERS="boxed::BoxRaw::<T>::new_unchecked
boxed::Box_own_mono
boxed::Box_send
boxed::Box_upcast"

# The code that VeriFast finds it never reaches: the cleanup, after a panic, of from_raw_in and from_non_null_in (which drop
# `alloc` if a call in them panics; no call in them can panic) and of into_raw_with_allocator (which drops `b`; no call in it can
# panic either). A proof whose precondition could not hold would make all of a function's code unreachable, so this list is
# checked exactly, by a run without -allow_dead_code; the run that counts then allows it. (The negative suite has a wrong
# postcondition of each of these functions refused, so their bodies are reached.)
EXPECTED_DEAD='boxed.rs(1794,5-1806,6): dead code
boxed.rs(1806,5-6): dead code
boxed.rs(1864,5-1875,6): dead code
boxed.rs(1875,5-6): dead code
boxed.rs(1875,5-6): dead code
boxed.rs(1929,5-1980,6): dead code
boxed.rs(1980,5-6): dead code
boxed.rs(1980,5-6): dead code'

OUT=$TMP/out
for DEBUG in on off; do
  RUSTC_ARGS="--edition 2024 --crate-name alloc -C panic=unwind -C debug-assertions=$DEBUG --extern safety=$SAFETY"
  (cd verified && verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -allow_assume lib.rs) > "$OUT" 2>&1 && stop "VeriFast finds no unreachable code (debug assertions $DEBUG): EXPECTED_DEAD is out of date."
  if grep -q ': error' "$OUT"; then grep -A 8 ': error' "$OUT" | head -n 30; stop "VeriFast refuses the proof (debug assertions $DEBUG)."; fi
  [ "$(grep 'dead code' "$OUT")" = "$EXPECTED_DEAD" ] || { grep 'dead code' "$OUT"; stop "VeriFast finds other unreachable code than EXPECTED_DEAD (debug assertions $DEBUG)."; }
  echo "ok: the only unreachable code is the cleanup after a panic in from_raw_in, from_non_null_in and into_raw_with_allocator (debug assertions $DEBUG)"
  # All functions with a contract, with the paths after a panic.
  (cd verified && verifast -verbose 1 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -allow_dead_code -allow_assume lib.rs) > "$OUT" 2>&1 || { grep -A 8 ': error' "$OUT" | head -n 30; stop "VeriFast refuses the proof (debug assertions $DEBUG)."; }
  echo "VeriFast (debug assertions $DEBUG): $(grep '^0 errors found' "$OUT")"
  case $DEBUG in on) STATEMENTS=259 ;; off) STATEMENTS=259 ;; esac
  grep -q "^0 errors found ($STATEMENTS statements verified)" "$OUT" || stop "Not 0 errors and $STATEMENTS statements (debug assertions $DEBUG)."
  # -skip_specless_fns skips a function without a contract. So the functions with a body in the crate (not in VeriFast's own
  # .rsspec files) that VeriFast verifies have to be exactly the claimed ones, the helpers and lemmas above, and the lemmas that
  # VeriFast makes itself for each struct (is_Send_..., open_ref_..., and so on).
  GENERATED='(^|::)(is_(Send|Sync|plain_enum)_[A-Za-z0-9_]+_(lemma|def)|(open|close|init|end)_ref_[A-Za-z0-9_]+|close_shareable_place_[A-Za-z0-9_]+)$'
  grep "Verifying function '" "$OUT" | grep -v '\.rsspec(' | sed -e "s/^.*Verifying function '//" -e "s/'\$//" \
    | grep -v -E "$GENERATED" | LC_ALL=C sort -u > "$TMP/verified-fns"
  printf '%s\n%s\n' "$CLAIMED" "$HELPERS" | LC_ALL=C sort -u > "$TMP/expected-fns"
  diff "$TMP/expected-fns" "$TMP/verified-fns" || stop "VeriFast verified other functions of the crate than the claimed ones and the helpers (debug assertions $DEBUG)."
  echo "ok: the claimed functions and only they are verified (debug assertions $DEBUG)"

  # The refinement checker: verified/ has the same code as original/ (it compares the compiled bodies).
  (cd verified && refinement-checker --rustc-args "$RUSTC_ARGS" ../original/lib.rs lib.rs) > "$TMP/refinement" 2>&1 || { tail -n 20 "$TMP/refinement"; stop "verified/ does not refine original/ (debug assertions $DEBUG)."; }
  grep '^No refinement errors found' "$TMP/refinement" || stop "The refinement checker did not report success (debug assertions $DEBUG)."
done
echo "ALL CHECKS PASSED"
