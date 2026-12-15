#!/usr/bin/env bash
# Complete verification script for Challenge 16 (core::iter::adapters).
# Verifies:
#   1. Byte-identity of all 13 original/iter/adapters/*.rs files vs library/core/src/iter/adapters/
#   2. Zero assume_correct, zero __VeriFast_wrapper, zero #[verifast::trusted], zero ignore_ref_creation,
#      zero assume(...), and zero bodyless lemmas in verified/**/*.rs
#   3. VeriFast (WITHOUT -allow_assume and WITHOUT -allow_dead_code) under BOTH
#      -C debug-assertions=on AND -C debug-assertions=off
#   4. Completeness check: all 25 live Challenge 16 targets (8 Part 1 + 17 Part 2) plus all
#      helper closures and Drop guards appear in VeriFast -verbose 1 output (debug-assertions=on run only)
#   5. refinement-checker under BOTH -C debug-assertions=on AND -C debug-assertions=off
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../../.." && pwd)"
cd "$SCRIPT_DIR"

ADAPTER_FILES=(
  array_chunks.rs
  cloned.rs
  copied.rs
  enumerate.rs
  filter.rs
  filter_map.rs
  fuse.rs
  map.rs
  map_windows.rs
  skip.rs
  step_by.rs
  take.rs
  zip.rs
)

echo "=== 1. Checking byte-identity against library/core/src/iter/adapters/ ==="
for f in "${ADAPTER_FILES[@]}"; do
  if ! diff -u "$REPO_ROOT/library/core/src/iter/adapters/$f" "original/iter/adapters/$f"; then
    echo "ERROR: original/iter/adapters/$f differs from library/core/src/iter/adapters/$f!" >&2
    exit 1
  fi
done
echo "OK: All ${#ADAPTER_FILES[@]} files in original/iter/adapters/ are byte-identical to library/core/src/iter/adapters/."

echo "=== 2. Checking zero forbidden directives / zero assume(...) in verified/, zero bodyless lemmas in verified/**/*.rs (std_extra.rsspec is not scanned for lemmas) ==="
if grep -rnE 'assume_correct|__VeriFast_wrapper|#\[verifast::trusted\]|ignore_ref_creation|allow_ignore_ref_creation|-allow_assume|-allow_dead_code|trusted_safe_trait_contract' verified/; then
  echo "ERROR: Forbidden directive found in verified/!" >&2
  exit 1
fi
if grep -rn '\bassume(' verified/ | grep -v 'kani::assume('; then
  echo "ERROR: VeriFast assume(...) found in verified/!" >&2
  exit 1
fi
python3 - <<'PY'
import glob, re, sys
count = 0
for p in sorted(glob.glob("verified/**/*.rs", recursive=True)):
    s = open(p).read()
    for blk in re.findall(r"/\*@(.*?)@\*/", s, re.S):
        for m in re.finditer(r"\blem(?:_auto(?:\([^)]*\))?)?\s+([A-Za-z0-9_:]+)[^{;]*\([^)]*\)(?:\s*->[^;{\n]+)?\s*(?:nonghost_callers_only\s*)?(?:req\s+[^;]+;\s*)?(?:ens\s+[^;]+;\s*)([;{])", blk, re.S):
            if m.group(2) == ";":
                print(f"ERROR: Bodyless lemma {m.group(1)} in {p}", file=sys.stderr)
                count += 1
if count:
    sys.exit(1)
print("OK: Zero assume_correct, zero __VeriFast_wrapper, zero #[verifast::trusted], zero ignore_ref_creation, zero assume(...), and zero bodyless lemmas in verified/**/*.rs.")
PY

echo "=== 3. Ensuring patched VeriFast 26.10 toolchain and sysroot ==="
VF_CH16_HOME="${VF_OUT_DIR:-$HOME/.verifast/toolchains/verifast-26.10-ch16}"
bash "$SCRIPT_DIR/verifast-patches/build.sh" "$VF_CH16_HOME"
VERIFAST_BIN="$VF_CH16_HOME/bin/verifast"
REFINEMENT_CHECKER_BIN="$VF_CH16_HOME/bin/refinement-checker"
export PATH="$VF_CH16_HOME/bin:$PATH"
export LD_LIBRARY_PATH="$VF_CH16_HOME/bin${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"

# Explicit specs on safe methods of public traits that are trusted to hold for
# implementations in other crates (see trusted-safe-trait-contracts.txt).
TRUSTED_TRAIT_CONTRACT_ARGS=()
while read -r m; do
  case "$m" in ''|'#'*) continue ;; esac
  TRUSTED_TRAIT_CONTRACT_ARGS+=(-trusted_safe_trait_contract "$m")
done < "$SCRIPT_DIR/trusted-safe-trait-contracts.txt"

TOOLCHAIN="${VF_RUST_TOOLCHAIN:-nightly-2026-09-25}"
export RUSTUP_TOOLCHAIN="$TOOLCHAIN"
RUSTC="$(rustup which --toolchain "$TOOLCHAIN" rustc)"
HOST_TRIPLE="$("$RUSTC" -vV | sed -n 's/^host: //p')"
SYSROOT_DIR="${VF_SYSROOT_DIR:-$REPO_ROOT/library/target/vf_sysroot_iter_adapters}"
SYSROOT_LIB="$SYSROOT_DIR/lib/rustlib/$HOST_TRIPLE/lib"
bash "$SCRIPT_DIR/build-sysroot.sh"

BASE_RUSTC_ARGS="--edition=2024 --crate-type=lib --extern core=$SYSROOT_LIB/libcore_noenum.rlib --extern safety=$SYSROOT_LIB/libsafety.so -L dependency=$SYSROOT_LIB -Z force-unstable-if-unmarked -A warnings"

TMPLOG="$(mktemp)"
trap 'rm -f "$TMPLOG"' EXIT

for DBG in on off; do
  RUSTC_ARGS="$BASE_RUSTC_ARGS -C debug-assertions=$DBG"
  echo "=== 4. Running VeriFast (WITHOUT -allow_assume / -allow_dead_code, -C debug-assertions=$DBG) ==="
  "$VERIFAST_BIN" -verbose 1 -rustc_args "$RUSTC_ARGS" -extern_spec "std=verified/std_extra.rsspec" -skip_specless_fns -ignore_unwind_paths "${TRUSTED_TRAIT_CONTRACT_ARGS[@]}" verified/lib.rs > "$TMPLOG" 2>&1 || {
    if grep -q "error:\|dead code" "$TMPLOG"; then
      grep -n -C 4 "error:\|dead code" "$TMPLOG" | head -n 80 >&2
    else
      tail -n 60 "$TMPLOG" >&2
    fi
    exit 1
  }
  SUMMARY="$(grep '0 errors found' "$TMPLOG" | tail -n 1 || true)"
  if [ -z "$SUMMARY" ]; then
    tail -n 60 "$TMPLOG" >&2
    echo "ERROR: VeriFast did not report '0 errors found' (debug-assertions=$DBG)!" >&2
    exit 1
  fi
  echo "OK: $SUMMARY (debug-assertions=$DBG)"

  if [ "$DBG" = "on" ]; then
    echo "=== 5. Checking completeness of all 25 live Challenge 16 targets + closures/guards ==="
    python3 - "$TMPLOG" <<'PY'
import sys
vf_out = open(sys.argv[1]).read()
targets = [
    # Part 1: 8 live unsafe trait methods (Cloned/Map::next_unchecked removed upstream in #687)
    "iter::adapters::cloned::<iter::adapters::cloned::Cloned<I> as iter::Iterator>::__iterator_get_unchecked",
    "iter::adapters::copied::<iter::adapters::copied::Copied<I> as iter::Iterator>::__iterator_get_unchecked",
    "iter::adapters::enumerate::<iter::adapters::enumerate::Enumerate<I> as iter::Iterator>::__iterator_get_unchecked",
    "iter::adapters::fuse::<iter::adapters::fuse::Fuse<I> as iter::Iterator>::__iterator_get_unchecked",
    "iter::adapters::map::<iter::adapters::map::Map<I, F> as iter::Iterator>::__iterator_get_unchecked",
    "iter::adapters::skip::<iter::adapters::skip::Skip<I> as iter::Iterator>::__iterator_get_unchecked",
    "iter::adapters::zip::<iter::adapters::zip::Zip<A, B> as iter::Iterator>::__iterator_get_unchecked",
    "iter::adapters::zip::<iter::adapters::zip::Zip<A, B> as iter::adapters::zip::ZipImpl<A, B>>::get_unchecked",
    # Part 2: 17 live safe functions containing unsafe blocks
    "iter::adapters::step_by::StepBy::<I>::original_step",
    "iter::adapters::take::<iter::adapters::take::Take<I> as iter::adapters::take::SpecTake>::spec_fold",
    "iter::adapters::take::<iter::adapters::take::Take<I> as iter::adapters::take::SpecTake>::spec_for_each",
    "iter::adapters::zip::<iter::adapters::zip::Zip<A, B> as iter::adapters::zip::ZipImpl<A, B>>::fold",
    "iter::adapters::zip::<iter::adapters::zip::Zip<A, B> as iter::adapters::zip::ZipImpl<A, B>>::next",
    "iter::adapters::zip::<iter::adapters::zip::Zip<A, B> as iter::adapters::zip::ZipImpl<A, B>>::nth",
    "iter::adapters::zip::<iter::adapters::zip::Zip<A, B> as iter::adapters::zip::ZipImpl<A, B>>::next_back",
    "iter::adapters::zip::<iter::adapters::zip::Zip<A, B> as iter::adapters::zip::SpecFold>::spec_fold",
    "iter::adapters::copied::<std::slice::Iter<'a, T> as iter::adapters::copied::SpecNextChunk<'a, N, T>>::spec_next_chunk",
    "iter::adapters::filter::Filter::<I, P>::next_chunk_dropless",
    "iter::adapters::filter_map::<iter::adapters::filter_map::FilterMap<I, F> as iter::Iterator>::next_chunk",
    "iter::adapters::array_chunks::ArrayChunks::<I, N>::next_back_remainder",
    "iter::adapters::array_chunks::<iter::adapters::array_chunks::ArrayChunks<I, N> as iter::adapters::array_chunks::SpecFold>::fold",
    "iter::adapters::map_windows::Buffer::<T, N>::as_array_ref",
    "iter::adapters::map_windows::Buffer::<T, N>::as_uninit_array_mut",
    "iter::adapters::map_windows::Buffer::<T, N>::push",
    "iter::adapters::map_windows::<iter::adapters::map_windows::Buffer<T, N> as std::ops::Drop>::drop",
    # Inner closures, drop guards, and helpers exercised by the above targets
    "iter::adapters::filter::next_chunk_dropless__closure_0",
    "iter::adapters::filter_map::next_chunk__closure_0",
    "iter::adapters::filter_map::<<iter::adapters::filter_map::FilterMap<I, F> as iter::Iterator>::next_chunk::Guard<'_, T> as std::ops::Drop>::drop",
    "iter::adapters::array_chunks::fold__closure_0",
    "iter::adapters::map_windows::Buffer::<T, N>::buffer_ptr",
    "iter::adapters::map_windows::Buffer::<T, N>::buffer_mut_ptr",
]
missing = [t for t in targets if f"Verifying function '{t}'" not in vf_out]
if missing:
    print(f"ERROR: Missing {len(missing)}/{len(targets)} Challenge 16 targets:", missing, file=sys.stderr)
    sys.exit(1)
print(f"OK: All 25/25 live Challenge 16 targets + 6 closures/guards/helpers ({len(targets)}/31) verified!")
PY
  fi

  echo "=== 6. Running refinement-checker (-C debug-assertions=$DBG) ==="
  "$REFINEMENT_CHECKER_BIN" --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs
done

echo "=== CHALLENGE 16 VERIFICATION PASSED 100% (debug-assertions=on AND off) ==="
