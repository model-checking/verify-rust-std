set -e

# Checks the proof of the `__iterator_get_unchecked` functions of library/core/src/iter/adapters (Challenge 16).
#
# This proof needs a VeriFast that is not yet released (see README.md), so it is not yet called from
# check-verifast-proofs.sh. Put the `bin` directory of the VeriFast named in README.md on the PATH.
# TOOLCHAIN is the Rust toolchain that this VeriFast uses.
TOOLCHAIN=${TOOLCHAIN:-nightly-2026-09-25}

cd "$(dirname "$0")"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }

# The adapters use the attribute `requires` of the crate `safety`. This stand-in does nothing, as the real one without Kani.
if rustup which --toolchain "$TOOLCHAIN" rustc > /dev/null 2>&1 && [ "$(command -v rustc)" != "$(rustup which --toolchain "$TOOLCHAIN" rustc)" ]; then RUSTC="rustc +$TOOLCHAIN"; else RUSTC=rustc; fi # without rustup: that toolchain's bin first on PATH
$RUSTC --crate-type proc-macro --out-dir "$TMP" safety-stub/safety.rs
SAFETY=$(ls "$TMP"/libsafety.*)

# original/iter/adapters/*.rs are the library's files. enumerate.rs lacks one line: the attribute
# `#[rustc_diagnostic_item = "Enumerate"]`, which only names the struct for rustc's lints, and which rustc refuses in a
# crate other than core ("duplicate diagnostic item").
LIB=../../../../library/core/src/iter/adapters
for F in cloned copied fuse map skip; do
  diff "original/iter/adapters/$F.rs" "$LIB/$F.rs" || stop "original/iter/adapters/$F.rs differs from library/core/src/iter/adapters/$F.rs."
done
diff "original/iter/adapters/enumerate.rs" "$LIB/enumerate.rs" > "$TMP/enumerate.diff" || true
printf '20a21\n> #[rustc_diagnostic_item = "Enumerate"]\n' | diff - "$TMP/enumerate.diff" ||
  stop "original/iter/adapters/enumerate.rs differs from the library's in more than the diagnostic item."
echo "ok: original/iter/adapters/*.rs are the library's files (enumerate.rs without its diagnostic item)"

# The text of the code, without comments and ghost code: every difference from original/ has to be in
# verified-differences.txt, and nothing else. README.md lists them in words.
runtime_text() { sed -E -e 's|/\*@[^@]*@\*/||g' -e '/\/\*@/,/@\*\//d' "$1" | sed -E -e 's|[[:space:]]*//.*$||' -e '/^[[:space:]]*$/d'; }
for F in lib.rs iter/adapters/cloned.rs iter/adapters/copied.rs iter/adapters/enumerate.rs iter/adapters/fuse.rs iter/adapters/map.rs iter/adapters/skip.rs; do
  runtime_text "original/$F" > "$TMP/original"
  runtime_text "verified/$F" > "$TMP/verified"
  awk -v f="=== $F" '/^=== / { p = ($0 == f); next } p { print }' verified-differences.txt > "$TMP/differences"
  if [ -s "$TMP/differences" ]; then
    patch -s -o "$TMP/patched" "$TMP/original" "$TMP/differences" || stop "The differences in verified-differences.txt don't fit original/$F."
  else
    cp "$TMP/original" "$TMP/patched"
  fi
  diff "$TMP/patched" "$TMP/verified" || stop "The code of verified/$F differs from original/$F in another way than verified-differences.txt says."
done
echo "ok: the code differs from the library's only as verified-differences.txt says"

# No assumed function, no assume statement, no trusted lemma in the proof.
if grep -rnE 'assume_correct|(^|[^_[:alnum:]])assume\(|-trust_fn' verified; then stop "Something is assumed."; fi
if grep -rnE '^[[:space:]]*lem [a-z_]*[^;]*;[[:space:]]*$' verified; then stop "A lemma without a body."; fi
echo "ok: nothing assumed"

OUT=$TMP/out
OPTIONS="-skip_specless_fns -allow_dead_code"
# Runs VeriFast, or stops. $1: name. $2: number of statements. $3: the functions that have to be verified, one per line.
# The rest: more options.
verify() {
  NAME="$1 (debug assertions $DEBUG)"; STATEMENTS=$2; FNS=$3; shift 3
  verifast -verbose 1 -rustc_args "$RUSTC_ARGS" $OPTIONS "$@" verified/lib.rs > "$OUT" 2>&1 || { tail -n 20 "$OUT"; stop "VeriFast refuses: $NAME."; }
  echo "$NAME: $(grep '^0 errors found' "$OUT")"
  grep -q "^0 errors found ($STATEMENTS statements verified)" "$OUT" || stop "Not 0 errors and $STATEMENTS statements: $NAME."
  while IFS= read -r FN; do
    grep -qF "Verifying function '$FN'" "$OUT" || stop "Not verified in $NAME: $FN"
  done <<< "$FNS"
  # The one implementation that is not checked: the specialized try_get_unchecked of zip.rs, which calls the
  # inner iterator's __iterator_get_unchecked (README.md, "What is not proved").
  grep -c '^WARNING: 1 UNCHECKED implementations: .*SpecTrustedRandomAccess>::try_get_unchecked#1$' "$OUT" > /dev/null ||
    stop "Another set of unchecked implementations than README.md says: $NAME."
}

ZIP="iter::adapters::zip::try_get_unchecked
iter::adapters::zip::<I as iter::adapters::zip::SpecTrustedRandomAccess>::try_get_unchecked"
MAP="iter::adapters::map::<iter::adapters::map::Map<I, F> as core::iter::Iterator>::__iterator_get_unchecked"
SKIP="iter::adapters::skip::<iter::adapters::skip::Skip<I> as core::iter::Iterator>::__iterator_get_unchecked"
ENUMERATE="iter::adapters::enumerate::<iter::adapters::enumerate::Enumerate<I> as core::iter::Iterator>::__iterator_get_unchecked"

for DEBUG in on off; do
  BASE="--edition 2024 -C panic=unwind -C debug-assertions=$DEBUG --extern safety=$SAFETY"

  # 1. cloned, copied, fuse, map: everything, with the paths after a panic, and nothing overflows.
  RUSTC_ARGS=$BASE
  verify "1. zip helpers and Map, with panics" 120 "$ZIP
$MAP"
  refinement-checker --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs > "$TMP/refinement" 2>&1 || { tail -n 20 "$TMP/refinement"; stop "verified/ does not refine original/ (debug assertions $DEBUG)."; }
  grep '^No refinement errors found' "$TMP/refinement" || stop "The refinement checker did not report success (debug assertions $DEBUG)."

  # 2. Skip, nothing overflows, without the paths after a panic: VeriFast does not yet support leaving a loop that has
  # a loop spec by a panic (README.md).
  RUSTC_ARGS="$BASE --cfg overflow_attr_run"
  LINE=$(grep -n 'unsafe fn __iterator_get_unchecked' verified/iter/adapters/skip.rs | cut -d: -f1)
  verify "2. Skip, without panics" 24 "$SKIP" -ignore_unwind_paths -focus "verified/iter/adapters/skip.rs:$LINE"

  # 3. Enumerate, with the paths after a panic, as in a build without overflow checks: `self.count + idx` wraps.
  RUSTC_ARGS="$BASE --cfg overflow_attr_run -C overflow-checks=off"
  LINE=$(grep -n 'unsafe fn __iterator_get_unchecked' verified/iter/adapters/enumerate.rs | cut -d: -f1)
  verify "3. Enumerate, with panics, wrapping" 11 "$ENUMERATE" -wrapping_arithmetic -focus "verified/iter/adapters/enumerate.rs:$LINE"
done
echo "ALL CHECKS PASSED"
