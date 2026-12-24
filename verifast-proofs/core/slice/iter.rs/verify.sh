set -e

export VFVERSION=26.10

# This proof needs VeriFast changes that are not yet in a released VeriFast (see README.md), so it is not yet called from
# check-verifast-proofs.sh. Put the `bin` directory of the VeriFast named in README.md on the PATH.
#
# On a host other than aarch64, run with
#   VFTARGET=aarch64-unknown-linux-gnu bash verify.sh
# after `rustup target add aarch64-unknown-linux-gnu` for the toolchain of that VeriFast.

cd "$(dirname "$0")"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }

# original/ is the library's iter.rs and iter/macros.rs with the changes listed in README.md ("How original/ differs from the
# library"). Undo exactly those changes, and the result must be the library's file, byte for byte. (original-iter.rs.diff and
# original-macros.rs.diff show the changes for reading; they are not used here.)
LIB=../../../../library/core/src/slice
ORPHAN='#[cfg(any())] // PREP: orphan rule (core'"'"'s own impl is used)'
awk -v o="$ORPHAN" '
  (NR == 21 || NR == 25 || NR == 36) && $0 == o { next }
  NR == 74 && $0 == "#[doc = \"PREP: rustc_diagnostic_item = SliceIter\"]" { print "#[rustc_diagnostic_item = \"SliceIter\"]"; next }
  { print }' original/slice/iter.rs > "$TMP/iter.rs"
cmp "$TMP/iter.rs" $LIB/iter.rs || stop "original/slice/iter.rs differs from the library in other ways than README.md lists."

M=original/slice/iter/macros.rs
PREP='                $name::new(& $( $mut_ )? []) // PREP: was (& $( $mut_ )? []).into_iter(), the same call inlined'
UP='                (& $( $mut_ )? []).into_iter()'
# Lines 65-66: a comment and the line that sends IterMut to the second arm. Line 504: the first arm now ends with `};`, as
# another arm follows. Lines 505-945: three comments and the second arm.
awk -v p="$PREP" -v u="$UP" '
  NR == 66 && index($0, "(struct IterMut -> $($rest:tt)*) => { iterator! {@mut struct IterMut") != 5 { bad = 1 }
  NR == 65 || NR == 66 || (NR >= 505 && NR <= 945) { next }
  NR == 501 && $0 == p { print u; next }
  NR == 504 && $0 == "    };" { print "    }"; next }
  { print }
  END { if (bad) exit 1 }' $M > "$TMP/macros.rs" || stop "Line 66 of $M is not the IterMut redirect."
cmp "$TMP/macros.rs" $LIB/iter/macros.rs || stop "$M differs from the library in other ways than README.md lists."

# The second arm of `iterator!` (lines 508-945, for IterMut) is the first arm (lines 67-504, the library's arm with the PREP
# line), word for word, except its second line (`@mut struct` for `struct`) and the first arm's `;` at its end.
awk 'NR >= 67 && NR <= 504 { if (NR == 504) sub(/};$/, "}"); print }' $M > "$TMP/arm1"
awk 'NR >= 508 && NR <= 945 { if (NR == 509) sub(/@mut struct/, "struct"); print }' $M > "$TMP/arm2"
cmp "$TMP/arm1" "$TMP/arm2" || stop "The IterMut arm of iterator! in original/ is not a copy of the library's arm."
echo "ok: original/ is the library's text with only the changes README.md lists, and the IterMut arm is the library's"

# proved_split/lib.rs proves the contract of `<[T]>::split_at_mut_checked` in proved_split.rsspec for the library's body. These checks
# compare rustc's tokens, not lines of text: rust-tokens.awk splits a file into tokens as rustc does (comments nest; ghost text,
# `//@ ...` and `/*@ ... @*/`, is a comment, wherever it is on a line), and rust-fn.awk finds `fn split_at_mut_checked` by its place
# among the code tokens (once, directly inside `impl<T> [T]`), so a copy in a comment, in ghost text or in a string does not count.
#  1. The code of proved_split/lib.rs, every token that is not a comment, is exactly the crate attributes below, `mod slice {
#     impl<T> [T] {`, the library's function (its attributes, signature and body, from library/core/src/slice/mod.rs) and `} }`.
#     So rustc compiles the library's function and nothing else, whatever ghost text and comments the file has.
#  2. The contract of that function (the comments between its signature and its body) is the contract of split_at_mut_checked in
#     proved_split.rsspec, comment for comment and character for character, followed by nothing but a `/*@ safety_proof ... @*/`
#     (which VeriFast checks).
#  3. Its first line is its only verifast_options line, and it is `// verifast_options{skip_specless_fns}`.
#  4. No file read here has a NUL or another control byte than tab, line feed and carriage return (an awk may drop the rest of a
#     line after a NUL, which rustc does not), and the tokenizer has read every byte of each file (`wc -c`).
toks() {
  local b
  b=$(LC_ALL=C wc -c < "$1" | tr -d ' ')
  [ "$(LC_ALL=C tr -d '\000-\010\013\014\016-\037\177' < "$1" | LC_ALL=C wc -c | tr -d ' ')" = "$b" ] \
    || stop "$1 has a NUL or another control byte than tab, line feed and carriage return."
  LC_ALL=C awk -v bytes="$b" -f rust-tokens.awk "$1" > "$2" || stop "rust-tokens.awk cannot split $1 into tokens."
}
fnof() { LC_ALL=C awk -f rust-fn.awk -v name=split_at_mut_checked -v outer="$2" -v mode="$3" "$1" > "$4" || stop "$5"; }
toks $LIB/mod.rs "$TMP/mod.tok"
toks proved_split/lib.rs "$TMP/copy.tok"
toks proved_split.rsspec "$TMP/spec.tok"
fnof "$TMP/mod.tok" 'impl < T > [ T ]' code "$TMP/samc-lib" "split_at_mut_checked is not found once, as code inside impl<T> [T], in $LIB/mod.rs."
[ -s "$TMP/samc-lib" ] || stop "split_at_mut_checked not found in $LIB/mod.rs."
cat > "$TMP/head.rs" <<'EOF'
#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![allow(unexpected_cfgs)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![rustc_coherence_is_core]
#![stable(feature = "rust1", since = "1.0.0")]
mod slice {
    impl<T> [T] {
EOF
printf '    }\n}\n' > "$TMP/tail.rs"
toks "$TMP/head.rs" "$TMP/head.tok"; toks "$TMP/tail.rs" "$TMP/tail.tok"
{ LC_ALL=C awk -f rust-fn.awk -v mode=all "$TMP/head.tok"; cat "$TMP/samc-lib"; LC_ALL=C awk -f rust-fn.awk -v mode=all "$TMP/tail.tok"; } > "$TMP/samc-want"
LC_ALL=C awk -f rust-fn.awk -v mode=all "$TMP/copy.tok" > "$TMP/samc-copy"
# Where the first token that differs is (line of proved_split/lib.rs), for the message.
WHERE=$(LC_ALL=C awk -F '\t' 'NR == FNR { w[FNR] = $1 "\t" $2; nw = FNR; next }
  $1 == "K" { next } { m++; if (w[m] != $1 "\t" $2) { print "line " $3 ": `" $2 "`"; printed = 1; exit } }
  END { if (!printed) print "the end of the file" }' "$TMP/samc-want" "$TMP/copy.tok")
cmp -s "$TMP/samc-want" "$TMP/samc-copy" \
  || stop "proved_split/lib.rs: its code (comments and ghost text aside) is not the library's split_at_mut_checked and the fixed lines around it; first difference at $WHERE."
fnof "$TMP/copy.tok" 'mod slice|impl < T > [ T ]' contract "$TMP/samc-c1" "proved_split/lib.rs: no single split_at_mut_checked inside mod slice / impl<T> [T]."
fnof "$TMP/spec.tok" 'mod slice|impl < T > [ T ]' contract "$TMP/samc-c2" "proved_split.rsspec: no single split_at_mut_checked inside mod slice / impl<T> [T]."
N2=$(wc -l < "$TMP/samc-c2" | tr -d ' ')
[ "$N2" -gt 0 ] || stop "proved_split.rsspec: split_at_mut_checked has no contract."
head -n "$N2" "$TMP/samc-c1" | cmp -s - "$TMP/samc-c2" \
  || stop "The contract of split_at_mut_checked in proved_split/lib.rs is not that of proved_split.rsspec."
tail -n +"$((N2 + 1))" "$TMP/samc-c1" | grep -vE '^/\*@(%0A| |%09)*safety_proof[ {]' \
  && stop "proved_split/lib.rs: after the contract of proved_split.rsspec, split_at_mut_checked has more than a safety_proof."
# VeriFast's ghost lexer does not nest /* */, so `/*@ safety_proof { ... } /* /* */ assume_correct // */ @*/` is one comment here but
# an assumed body for VeriFast. No assume_correct anywhere in the contract or the safety_proof.
grep -qF assume_correct "$TMP/samc-c1" "$TMP/samc-c2" \
  && stop "proved_split/lib.rs or proved_split.rsspec: assume_correct in the contract of split_at_mut_checked or its safety_proof."
[ "$(head -n 1 proved_split/lib.rs)" = '// verifast_options{skip_specless_fns}' ] && [ "$(grep -c verifast_options proved_split/lib.rs)" = 1 ] \
  || stop "proved_split/lib.rs: its verifast_options line is not the first line, \`// verifast_options{skip_specless_fns}\`, alone."
echo "ok: proved_split/lib.rs has the library's split_at_mut_checked (rustc's tokens, comments aside), with the contract of proved_split.rsspec"

SPECS="-extern_spec std=proved_ch17.rsspec -extern_spec std=proved_split.rsspec -extern_spec std=iter_len.rsspec -extern_spec std=double_ended.rsspec"

for DEBUG in on off; do
  RUSTC_ARGS="--edition 2024 -C debug-assertions=$DEBUG -C overflow-checks=$DEBUG${VFTARGET:+ --target $VFTARGET}"
  OUT=$TMP/verifast-$DEBUG

  verifast -verbose 1 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -track_ref_mut $SPECS verified/lib.rs > "$OUT" 2>&1 \
    || { tail -n 20 "$OUT"; stop "VeriFast refuses the proof (debug assertions $DEBUG)."; }
  grep '^0 errors found' "$OUT" || stop "VeriFast did not report 0 errors (debug assertions $DEBUG)."

  # -skip_specless_fns skips a function without a contract. So each of the 72 functions has to be among the functions that
  # VeriFast says it verifies.
  N=0
  while IFS= read -r FN; do
    grep -qF "Verifying function 'slice::iter::$FN'" "$OUT" || stop "Not verified (debug assertions $DEBUG): $FN"
    N=$((N + 1))
  done < functions.txt
  [ "$N" = 72 ] || stop "functions.txt has $N names instead of 72."
  echo "ok: the 72 functions are verified (debug assertions $DEBUG)"

  # Paths after a panic. The run above has -ignore_unwind_paths: VeriFast cannot yet check the whole crate without it (see README.md,
  # "Paths after a panic"). The functions of unwind-functions.txt are checked without it, one at a time (-focus at the place where the
  # run above says it verifies the function): every path on which a call or an arithmetic check panics, against the function's
  # on_unwind_ens (none is `on_unwind_ens` false unless VeriFast proves it). The helpers of unwind-helpers.txt (unsafe functions of
  # `Iter` and `IterMut` that are not among the 72, whose `on_unwind_ens false` the others rely on) are checked in the same way.
  N=0; H=0
  while IFS= read -r FN; do
    if grep -qxF "$FN" unwind-helpers.txt; then
      H=$((H + 1))
    else
      grep -qxF "$FN" functions.txt || stop "unwind-functions.txt names a function that is not in functions.txt: $FN"
      N=$((N + 1))
    fi
    LOC=$(grep -F "Verifying function 'slice::iter::$FN'" "$OUT" | head -n 1 | sed -E 's/^ *[0-9.]+s: ([^(]+)\(([0-9]+),.*$/\1:\2/')
    [ -n "$LOC" ] || stop "No place found for $FN."
    verifast -verbose 1 -allow_dead_code -rustc_args "$RUSTC_ARGS" -skip_specless_fns -track_ref_mut $SPECS -focus "$LOC" verified/lib.rs > "$TMP/uw" 2>&1 \
      || { grep -m 1 ': error:' "$TMP/uw"; stop "VeriFast refuses a path after a panic (debug assertions $DEBUG): $FN"; }
    grep -qF "Verifying function 'slice::iter::$FN'" "$TMP/uw" || stop "-focus $LOC did not verify $FN (debug assertions $DEBUG)."
    grep -q '^0 errors found' "$TMP/uw" || stop "VeriFast did not report 0 errors for the paths after a panic of $FN (debug assertions $DEBUG)."
  done < <(cat unwind-functions.txt unwind-helpers.txt)
  [ "$N" = 70 ] || stop "unwind-functions.txt has $N names instead of 70."
  [ "$H" = 6 ] || stop "unwind-helpers.txt has $H names instead of 6."
  echo "ok: the 70 functions of unwind-functions.txt, and the 6 helpers of unwind-helpers.txt, are verified on the paths after a panic too (debug assertions $DEBUG)"

  refinement-checker --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs > "$TMP/rc" 2>&1 \
    || { tail -n 20 "$TMP/rc"; stop "verified/ does not refine original/ (debug assertions $DEBUG)."; }
  grep '^No refinement errors found' "$TMP/rc" || stop "The refinement checker did not report success (debug assertions $DEBUG)."

  # The proof of split_at_mut_checked's contract (see above), on the paths after a panic too, given split_at_mut_unchecked's contract.
  verifast -verbose 1 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -track_ref_mut -extern_spec std=proved_split.rsspec proved_split/lib.rs > "$TMP/samc" 2>&1 \
    || { tail -n 20 "$TMP/samc"; stop "VeriFast refuses proved_split/lib.rs (debug assertions $DEBUG)."; }
  grep '^0 errors found' "$TMP/samc" || stop "VeriFast did not report 0 errors for proved_split/lib.rs (debug assertions $DEBUG)."
  grep -qF "Verifying function 'slice::<impl [T]>::split_at_mut_checked'" "$TMP/samc" || stop "split_at_mut_checked was not verified (debug assertions $DEBUG)."
  echo "ok: proved_split/lib.rs verifies split_at_mut_checked against its contract (debug assertions $DEBUG)"
done

# kani::assume is in the library's own Kani harnesses (#[cfg(kani)], not compiled here).
if grep -rnE '(^|[^_[:alnum:]])assume\(|assume_correct' verified proved_split | grep -v 'kani::assume('; then stop "An assume statement or an assumed function."; fi
echo "ok: no assume statement and no assumed function body (other than the library's Kani harnesses)"
echo "ALL CHECKS PASSED"
