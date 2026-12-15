#!/usr/bin/env bash
# Verification script for Challenge 18 (core::slice::iter).
# Scope and limits of what this script establishes: see README.md and TRUSTED-BASE.md (Section 6).
# Checks:
#   1. Byte-identity of original/slice/iter.rs and original/slice/iter/macros.rs vs library/core/src/slice/
#   2. No forbidden directive and no VeriFast assume(...) anywhere in verified/; no bodyless lemma in verified/**/*.rs
#      (the bodyless, trusted lemmas are in verified/std_extra.rsspec, which this check does not cover)
#   3. VeriFast (WITHOUT -allow_assume, WITHOUT -allow_dead_code, WITHOUT -allow_ignore_ref_creation) under BOTH -C debug-assertions=on AND -C debug-assertions=off
#   4. Target check: 96 function names appear as verified in the VeriFast -verbose 1 output. Of these, 82 are
#      functions the challenge lists and are verified as listed, 1 is IterMut::make_slice (listed as a safe fn,
#      verified here as an unsafe fn), and 13 are not listed by the challenge (8 unsafe helpers of iterator!,
#      GenericSplitN::{next, size_hint}, ArrayWindows::__iterator_get_unchecked, Iter::as_slice, IterMut::as_slice).
#      The challenge lists 85 functions; ArrayChunks and ArrayChunksMut (2 rows) do not exist in this snapshot.
#   5. refinement-checker under BOTH -C debug-assertions=on AND -C debug-assertions=off
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../../.." && pwd)"
cd "$SCRIPT_DIR"

echo "=== 1. Checking byte-identity against library/core/src/slice/ ==="
if ! diff -u "$REPO_ROOT/library/core/src/slice/iter.rs" original/slice/iter.rs; then
  echo "ERROR: original/slice/iter.rs differs from library/core/src/slice/iter.rs!" >&2
  exit 1
fi
if ! diff -u "$REPO_ROOT/library/core/src/slice/iter/macros.rs" original/slice/iter/macros.rs; then
  echo "ERROR: original/slice/iter/macros.rs differs from library/core/src/slice/iter/macros.rs!" >&2
  exit 1
fi
echo "OK: original/slice/iter.rs and original/slice/iter/macros.rs are byte-identical to library/core/src/slice/."

echo "=== 2. Checking for forbidden directives and assume(...) in verified/, and for bodyless lemmas in verified/**/*.rs ==="
if grep -rnE 'assume_correct|__VeriFast_wrapper|#\[verifast::trusted\]|ignore_ref_creation|allow_ignore_ref_creation|allow_assume|allow_dead_code|trusted_safe_trait_contract' verified/; then
  echo "ERROR: Forbidden directive found in verified/!" >&2
  exit 1
fi
if grep -rn '\bassume(' verified/ | grep -v 'kani::assume('; then
  echo "ERROR: VeriFast assume(...) found in verified/!" >&2
  exit 1
fi
python3 - <<'PY'
import glob, re, sys
bad = []
for path in sorted(glob.glob("verified/**/*.rs", recursive=True)):
    text = open(path).read()
    for m in re.finditer(r'(?m)^\s*(?://@\s*)?lem(?:_auto(?:\([^)]*\))?)?\s+[A-Za-z0-9_:<>]+[^;{]*;\s*(?:\n\s*(?://@\s*)?(?:nonghost_callers_only|req|ens|decreases)[^;{]*;)*\s*(?=\n\s*(?://@\s*)?(?:lem|pred|fix|inductive|@\*\/|$))', text):
        bad.append((path, text[:m.start()].count("\n") + 1, m.group(0).splitlines()[0].strip()))
if bad:
    print("ERROR: Bodyless lemma(s) found in verified/**/*.rs:", bad, file=sys.stderr)
    sys.exit(1)
PY
echo "OK: No forbidden directive and no assume(...) in verified/; no bodyless lemma in verified/**/*.rs (std_extra.rsspec is trusted and not covered)."

echo "=== 3. Ensuring patched VeriFast 26.10 toolchain and sysroot ==="
VF_CH18_HOME="${VF_OUT_DIR:-$HOME/.verifast/toolchains/verifast-26.10-ch18}"
bash "$SCRIPT_DIR/verifast-patches/build.sh" "$VF_CH18_HOME"
VERIFAST_BIN="$VF_CH18_HOME/bin/verifast"
REFINEMENT_CHECKER_BIN="$VF_CH18_HOME/bin/refinement-checker"
export PATH="$VF_CH18_HOME/bin:$PATH"
export LD_LIBRARY_PATH="$VF_CH18_HOME/bin${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"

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
SYSROOT_DIR="${VF_SYSROOT_DIR:-$REPO_ROOT/library/target/vf_sysroot_iter}"
SYSROOT_LIB="$SYSROOT_DIR/lib/rustlib/$HOST_TRIPLE/lib"
bash "$SCRIPT_DIR/build-sysroot.sh"

BASE_RUSTC_ARGS="--crate-type lib --edition=2024 --extern core=$SYSROOT_LIB/libcore_noiter.rlib --extern safety=$SYSROOT_LIB/libsafety.so -L dependency=$SYSROOT_LIB -Z force-unstable-if-unmarked -A warnings"

TMPLOG="$(mktemp)"
trap 'rm -f "$TMPLOG"' EXIT

for DBG in on off; do
  RUSTC_ARGS="$BASE_RUSTC_ARGS -C debug-assertions=$DBG"
  echo "=== 4. Running VeriFast (WITHOUT -allow_assume / -allow_ignore_ref_creation, -C debug-assertions=$DBG) ==="
  "$VERIFAST_BIN" -verbose 1 -rustc_args "$RUSTC_ARGS" -extern_spec "std=verified/std_extra.rsspec" -skip_specless_fns -ignore_unwind_paths "${TRUSTED_TRAIT_CONTRACT_ARGS[@]}" verified/lib.rs > "$TMPLOG" 2>&1 || {
    if grep -q "error:" "$TMPLOG"; then
      grep -n -C 4 "error:" "$TMPLOG" | head -n 40 >&2
    else
      tail -n 40 "$TMPLOG" >&2
    fi
    exit 1
  }
  tail -n 2 "$TMPLOG"

  if [ "$DBG" = "on" ]; then
    echo "=== 5. Checking that 96 functions (83 listed by Challenge 18, 13 not listed) appear as verified in the VeriFast -verbose 1 log ==="
    python3 - "$TMPLOG" <<'PY'
import sys
vf_out = open(sys.argv[1]).read()
targets = [
    # Part 1: iterator! for Iter (16 listed safe fns + 4 unlisted unsafe helpers = 20)
    "slice::iter::Iter::<'a, T>::make_slice",
    "slice::iter::<slice::iter::Iter<'_, T> as iter::ExactSizeIterator>::len",
    "slice::iter::<slice::iter::Iter<'_, T> as iter::ExactSizeIterator>::is_empty",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::Iterator>::next",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::Iterator>::size_hint",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::Iterator>::count",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::Iterator>::nth",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::Iterator>::advance_by",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::Iterator>::last",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::Iterator>::fold",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::Iterator>::for_each",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::Iterator>::position",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::Iterator>::rposition",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::DoubleEndedIterator>::next_back",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::DoubleEndedIterator>::nth_back",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::DoubleEndedIterator>::advance_back_by",
    "slice::iter::Iter::<'a, T>::next_back_unchecked",
    "slice::iter::Iter::<'a, T>::post_inc_start",
    "slice::iter::Iter::<'a, T>::pre_dec_end",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::Iterator>::__iterator_get_unchecked",
    # Part 1: iterator! for IterMut (15 listed safe fns + make_slice, listed as safe but verified as unsafe fn,
    # + 4 unlisted unsafe helpers = 20)
    "slice::iter::IterMut::<'a, T>::make_slice",
    "slice::iter::<slice::iter::IterMut<'_, T> as iter::ExactSizeIterator>::len",
    "slice::iter::<slice::iter::IterMut<'_, T> as iter::ExactSizeIterator>::is_empty",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::Iterator>::next",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::Iterator>::size_hint",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::Iterator>::count",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::Iterator>::nth",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::Iterator>::advance_by",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::Iterator>::last",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::Iterator>::fold",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::Iterator>::for_each",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::Iterator>::position",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::Iterator>::rposition",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::DoubleEndedIterator>::next_back",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::DoubleEndedIterator>::nth_back",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::DoubleEndedIterator>::advance_back_by",
    "slice::iter::IterMut::<'a, T>::next_back_unchecked",
    "slice::iter::IterMut::<'a, T>::post_inc_start",
    "slice::iter::IterMut::<'a, T>::pre_dec_end",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::Iterator>::__iterator_get_unchecked",
    # Part 1: forward_iterator! (4 types x 2 methods = 8, listed) + GenericSplitN (2, not listed)
    "slice::iter::<slice::iter::SplitN<'a, T, P> as iter::Iterator>::next",
    "slice::iter::<slice::iter::SplitN<'a, T, P> as iter::Iterator>::size_hint",
    "slice::iter::<slice::iter::RSplitN<'a, T, P> as iter::Iterator>::next",
    "slice::iter::<slice::iter::RSplitN<'a, T, P> as iter::Iterator>::size_hint",
    "slice::iter::<slice::iter::SplitNMut<'a, T, P> as iter::Iterator>::next",
    "slice::iter::<slice::iter::SplitNMut<'a, T, P> as iter::Iterator>::size_hint",
    "slice::iter::<slice::iter::RSplitNMut<'a, T, P> as iter::Iterator>::next",
    "slice::iter::<slice::iter::RSplitNMut<'a, T, P> as iter::Iterator>::size_hint",
    "slice::iter::<slice::iter::GenericSplitN<I> as iter::Iterator>::next",
    "slice::iter::<slice::iter::GenericSplitN<I> as iter::Iterator>::size_hint",
    # Part 2A: 10 unsafe __iterator_get_unchecked contracts (9 listed rows + ArrayWindows, not listed)
    "slice::iter::<slice::iter::Windows<'a, T> as iter::Iterator>::__iterator_get_unchecked",
    "slice::iter::<slice::iter::Chunks<'a, T> as iter::Iterator>::__iterator_get_unchecked",
    "slice::iter::<slice::iter::ChunksMut<'a, T> as iter::Iterator>::__iterator_get_unchecked",
    "slice::iter::<slice::iter::ChunksExact<'a, T> as iter::Iterator>::__iterator_get_unchecked",
    "slice::iter::<slice::iter::ChunksExactMut<'a, T> as iter::Iterator>::__iterator_get_unchecked",
    "slice::iter::<slice::iter::ArrayWindows<'a, T, N> as iter::Iterator>::__iterator_get_unchecked",
    "slice::iter::<slice::iter::RChunks<'a, T> as iter::Iterator>::__iterator_get_unchecked",
    "slice::iter::<slice::iter::RChunksMut<'a, T> as iter::Iterator>::__iterator_get_unchecked",
    "slice::iter::<slice::iter::RChunksExact<'a, T> as iter::Iterator>::__iterator_get_unchecked",
    "slice::iter::<slice::iter::RChunksExactMut<'a, T> as iter::Iterator>::__iterator_get_unchecked",
    # Part 2B: 34 listed safe abstractions + Iter::as_slice and IterMut::as_slice (not listed) = 36 names
    "slice::iter::Iter::<'a, T>::new",
    "slice::iter::Iter::<'a, T>::as_slice",
    "slice::iter::IterMut::<'a, T>::new",
    "slice::iter::IterMut::<'a, T>::into_slice",
    "slice::iter::IterMut::<'a, T>::as_slice",
    "slice::iter::IterMut::<'a, T>::as_mut_slice",
    "slice::iter::<slice::iter::Split<'a, T, P> as iter::Iterator>::next",
    "slice::iter::<slice::iter::Split<'a, T, P> as iter::DoubleEndedIterator>::next_back",
    "slice::iter::<slice::iter::Chunks<'a, T> as iter::DoubleEndedIterator>::next_back",
    "slice::iter::<slice::iter::ChunksMut<'a, T> as iter::Iterator>::next",
    "slice::iter::<slice::iter::ChunksMut<'a, T> as iter::Iterator>::nth",
    "slice::iter::<slice::iter::ChunksMut<'a, T> as iter::DoubleEndedIterator>::next_back",
    "slice::iter::<slice::iter::ChunksMut<'a, T> as iter::DoubleEndedIterator>::nth_back",
    "slice::iter::ChunksExact::<'a, T>::new",
    "slice::iter::ChunksExactMut::<'a, T>::new",
    "slice::iter::<slice::iter::ChunksExactMut<'a, T> as iter::Iterator>::next",
    "slice::iter::<slice::iter::ChunksExactMut<'a, T> as iter::Iterator>::nth",
    "slice::iter::<slice::iter::ChunksExactMut<'a, T> as iter::DoubleEndedIterator>::next_back",
    "slice::iter::<slice::iter::ChunksExactMut<'a, T> as iter::DoubleEndedIterator>::nth_back",
    "slice::iter::<slice::iter::ArrayWindows<'a, T, N> as iter::Iterator>::next",
    "slice::iter::<slice::iter::ArrayWindows<'a, T, N> as iter::Iterator>::nth",
    "slice::iter::<slice::iter::ArrayWindows<'a, T, N> as iter::DoubleEndedIterator>::next_back",
    "slice::iter::<slice::iter::ArrayWindows<'a, T, N> as iter::DoubleEndedIterator>::nth_back",
    "slice::iter::<slice::iter::RChunks<'a, T> as iter::Iterator>::next",
    "slice::iter::<slice::iter::RChunks<'a, T> as iter::DoubleEndedIterator>::next_back",
    "slice::iter::<slice::iter::RChunksMut<'a, T> as iter::Iterator>::next",
    "slice::iter::<slice::iter::RChunksMut<'a, T> as iter::Iterator>::nth",
    "slice::iter::<slice::iter::RChunksMut<'a, T> as iter::Iterator>::last",
    "slice::iter::<slice::iter::RChunksMut<'a, T> as iter::DoubleEndedIterator>::next_back",
    "slice::iter::<slice::iter::RChunksMut<'a, T> as iter::DoubleEndedIterator>::nth_back",
    "slice::iter::RChunksExact::<'a, T>::new",
    "slice::iter::RChunksExactMut::<'a, T>::new",
    "slice::iter::<slice::iter::RChunksExactMut<'a, T> as iter::Iterator>::next",
    "slice::iter::<slice::iter::RChunksExactMut<'a, T> as iter::Iterator>::nth",
    "slice::iter::<slice::iter::RChunksExactMut<'a, T> as iter::DoubleEndedIterator>::next_back",
    "slice::iter::<slice::iter::RChunksExactMut<'a, T> as iter::DoubleEndedIterator>::nth_back",
]
missing = [t for t in targets if f"Verifying function '{t}'" not in vf_out]
if missing:
    print(f"ERROR: Missing {len(missing)}/{len(targets)} expected functions:", missing, file=sys.stderr)
    sys.exit(1)
print(f"OK: {len(targets)}/{len(targets)} expected functions appear as verified in the log (83 listed by Challenge 18, 13 not listed).")
PY
  fi

  echo "=== 6. Running refinement-checker (-C debug-assertions=$DBG) ==="
  "$REFINEMENT_CHECKER_BIN" --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs
done

echo "=== Challenge 18: VeriFast and refinement-checker passed (debug-assertions=on and off). Scope and caveats: TRUSTED-BASE.md ==="
