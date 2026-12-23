set -e

export VFVERSION=26.10

# Proof of functions of library/alloc/src/vec/mod.rs (Challenge 23).
#
# The crate is a copy of the toolchain's own `alloc` (Rust nightly-2026-09-25, as in VeriFast's
# tests/rust/safe_abstraction/vec/original), in which vec/ and raw_vec/mod.rs are this repository's
# library/alloc/src/vec and library/alloc/src/raw_vec/mod.rs, unchanged. README.md lists the other changes to the copy.
#
# This proof needs the VeriFast named in README.md, so it is not yet called from check-verifast-proofs.sh. Put the
# `bin` directory of that VeriFast on the PATH. TOOLCHAIN is the Rust toolchain that this VeriFast uses.
TOOLCHAIN=${TOOLCHAIN:-nightly-2026-09-25}

cd "$(dirname "$0")"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }

# vec/ and raw_vec/mod.rs of original/ and with-directives/ are the library's files.
LIB=../../../../library/alloc/src
for F in vec/cow.rs vec/drain.rs vec/extract_if.rs vec/in_place_collect.rs vec/in_place_drop.rs vec/into_iter.rs \
         vec/is_zero.rs vec/mod.rs vec/partial_eq.rs vec/peek_mut.rs vec/set_len_on_drop.rs vec/spec_extend.rs \
         vec/spec_extend_with.rs vec/spec_from_elem.rs vec/spec_from_iter.rs vec/spec_from_iter_nested.rs \
         vec/splice.rs vec/sve_retain.rs raw_vec/mod.rs; do
  diff "original/$F" "$LIB/$F" || stop "original/$F differs from library/alloc/src/$F: the proof has to be brought up to date with it."
done
[ "$(ls original/vec | wc -l)" = "$(ls "$LIB/vec" | wc -l)" ] || stop "library/alloc/src/vec has other files than original/vec."
echo "ok: original/vec and original/raw_vec/mod.rs are the library's"

# vec/mod.rs uses the attribute `requires` of the crate `safety`. This stand-in does nothing, as the real one without Kani.
rustup run "$TOOLCHAIN" rustc --crate-type proc-macro --out-dir "$TMP" safety-stub/safety.rs
SAFETY=$(ls "$TMP"/libsafety.*)

OPTIONS="-skip_specless_fns -ignore_unwind_paths -allow_assume -allow_dead_code"
# Debug assertions on only: RawVec's proof (raw_vec/mod.rs, from VeriFast's tests) takes a fact in the postcondition of
# layout_array from a `debug_assert!`, so it is refused with debug assertions off. See README.md.
for DEBUG in on; do
  RUSTC_ARGS="--edition 2024 --crate-name alloc -C debug-assertions=$DEBUG --extern safety=$SAFETY"
  verifast -rustc_args "$RUSTC_ARGS" $OPTIONS verified/lib.rs > "$TMP/out" 2>&1 || { grep -A5 ': error' "$TMP/out" | head -n 20; stop "VeriFast refuses the proof (debug assertions $DEBUG)."; }
  grep '^0 errors found' "$TMP/out" || stop "VeriFast does not report 0 errors (debug assertions $DEBUG)."
  echo "ok: VeriFast, debug assertions $DEBUG"
done

RUSTC_ARGS="--edition 2024 --crate-name alloc --extern safety=$SAFETY"
refinement-checker --rustc-args "$RUSTC_ARGS" with-directives/lib.rs verified/lib.rs > "$TMP/out" 2>&1 || { head -n 20 "$TMP/out"; stop "verified/ does not refine with-directives/."; }
refinement-checker --rustc-args "$RUSTC_ARGS" --ignore-directives original/lib.rs with-directives/lib.rs > "$TMP/out" 2>&1 || { head -n 20 "$TMP/out"; stop "with-directives/ does not refine original/."; }
echo "ok: refinement checker"
echo "ALL CHECKS PASSED"
