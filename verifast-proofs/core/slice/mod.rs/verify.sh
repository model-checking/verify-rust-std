#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../../.." && pwd)"
cd "$SCRIPT_DIR"

# 1. Verify original/slice/{mod,raw,rotate}.rs are byte-identical to library/core/src/slice/
for f in mod.rs raw.rs rotate.rs; do
  if ! diff -u "original/slice/$f" "$REPO_ROOT/library/core/src/slice/$f"; then
    echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
    exit 1
  fi
done

# 2. Static text audit of the .rs files under verified/: no assume(...), #[verifast::trusted], assume_correct,
#    __VeriFast_wrapper, allow_assume, allow_ignore_ref_creation, and no bodyless lem / lem_auto.
#    Limits of this audit (see TRUSTED-BASE.md, section 1):
#    - It does not scan verified/std_extra.rsspec, where the trusted lemmas, predicates and contracts are.
#    - The bodyless-lemma pattern matches only a declaration whose header, up to the ';', is on one line.
#    - It does not look for type_proj_def (verified/lib.rs has two; VeriFast does not check them against rustc).
#    - It cannot see what the patched verifier assumes by itself (std::ptr::ref_valid at function entry, patch 03).
#    The same step checks that every const generic parameter declared in these files has type usize: the trusted
#    lemma array_type_layout<T, N> is justified only for a usize N (TRUSTED-BASE.md, section 3.6).
python3 - "$SCRIPT_DIR/verified" <<'PY'
import os, re, sys
root = sys.argv[1]
patterns = [
    ("assume(", re.compile(r"\bassume\s*\(")),
    ("#[verifast::trusted]", re.compile(r"#\[verifast::trusted\]")),
    ("assume_correct", re.compile(r"\bassume_correct\b")),
    ("__VeriFast_wrapper", re.compile(r"__VeriFast_wrapper")),
    ("allow_assume", re.compile(r"allow_assume")),
    ("allow_ignore_ref_creation", re.compile(r"allow_ignore_ref_creation")),
    ("bodyless lem", re.compile(r"^\s*(?://@)?\s*(?:lem|lem_auto)\b[^;{]*;\s*$")),
]
const_param = re.compile(r"\bconst\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([^,>=;(){}]+?)\s*[,>]")
hits = 0
const_params = 0
for dp, _, fns in os.walk(root):
    for fn in sorted(fns):
        if not fn.endswith(".rs"):
            continue
        p = os.path.join(dp, fn)
        for i, line in enumerate(open(p), 1):
            for name, rx in patterns:
                if rx.search(line):
                    print(f"FORBIDDEN [{name}] {p}:{i}: {line.rstrip()}", file=sys.stderr)
                    hits += 1
        for m in const_param.finditer(open(p).read()):
            const_params += 1
            if m.group(2) != "usize":
                print(f"FORBIDDEN [const generic parameter that is not usize] {p}: {m.group(0)}", file=sys.stderr)
                hits += 1
if hits != 0:
    sys.exit(1)
if const_params == 0:
    print("Static text audit: found no const generic parameter; the pattern no longer matches the sources", file=sys.stderr)
    sys.exit(1)
print("Static text audit of verified/**/*.rs (.rs files only; std_extra.rsspec is not scanned): 0 forbidden patterns")
print(f"Const generic parameters in verified/**/*.rs: {const_params}, all of type usize")
PY

# 3. Build (or reuse a cached build of) the locally patched VeriFast 26.10 and the standalone core sysroot.
#    The proof does not verify with the stock VeriFast 26.10 release.
VF_OUT_DIR="${VF_OUT_DIR:-$HOME/.verifast/toolchains/verifast-26.10-ch17}"
bash "$SCRIPT_DIR/verifast-patches/build.sh" "$VF_OUT_DIR"
bash "$SCRIPT_DIR/build-sysroot.sh"

TOOLCHAIN="${VF_RUST_TOOLCHAIN:-nightly-2026-09-25}"
RUSTC="$(rustup which --toolchain "$TOOLCHAIN" rustc)"
HOST_TRIPLE="$("$RUSTC" -vV | sed -n 's/^host: //p')"
RUST_TOOLCHAIN_LIB="$("$RUSTC" --print sysroot)/lib"
SYSROOT_DIR="${VF_SYSROOT_DIR:-$REPO_ROOT/library/target/vf_sysroot_slice_mod}"
LIB_DIR="$SYSROOT_DIR/lib/rustlib/$HOST_TRIPLE/lib"
VF_BIN="$VF_OUT_DIR/bin"

export LD_LIBRARY_PATH="$VF_BIN:$RUST_TOOLCHAIN_LIB${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"

TMP_OUT="$(mktemp -d)"
trap 'rm -rf "$TMP_OUT"' EXIT

# The methods of all five GetDisjointMutIndex impls (usize, Range<usize>, RangeInclusive<usize>, and
# core::range::{Range, RangeInclusive}<usize>); each must be checked against the trait's specification ("Function prototype implementation check"), not only against its own contract.
REQUIRED_TRAIT_IMPLS=(
  "slice::<usize as slice::GetDisjointMutIndex>::is_in_bounds"
  "slice::<usize as slice::GetDisjointMutIndex>::is_overlapping"
  "slice::<core::ops::Range<usize> as slice::GetDisjointMutIndex>::is_in_bounds"
  "slice::<core::ops::Range<usize> as slice::GetDisjointMutIndex>::is_overlapping"
  "slice::<core::ops::RangeInclusive<usize> as slice::GetDisjointMutIndex>::is_in_bounds"
  "slice::<core::ops::RangeInclusive<usize> as slice::GetDisjointMutIndex>::is_overlapping"
  "slice::<core::range::Range<usize> as slice::GetDisjointMutIndex>::is_in_bounds"
  "slice::<core::range::Range<usize> as slice::GetDisjointMutIndex>::is_overlapping"
  "slice::<core::range::RangeInclusive<usize> as slice::GetDisjointMutIndex>::is_in_bounds"
  "slice::<core::range::RangeInclusive<usize> as slice::GetDisjointMutIndex>::is_overlapping"
)

# All 37 Challenge 17 targets + verified helpers (slice/raw.rs + slice/rotate.rs)
REQUIRED_FNS=(
  # Part 1: 10 unsafe functions
  "slice::<impl [T]>::get_unchecked"
  "slice::<impl [T]>::get_unchecked_mut"
  "slice::<impl [T]>::swap_unchecked"
  "slice::<impl [T]>::as_chunks_unchecked"
  "slice::<impl [T]>::as_chunks_unchecked_mut"
  "slice::<impl [T]>::split_at_unchecked"
  "slice::<impl [T]>::split_at_mut_unchecked"
  "slice::<impl [T]>::align_to"
  "slice::<impl [T]>::align_to_mut"
  "slice::<impl [T]>::get_disjoint_unchecked_mut"
  # Part 2: 27 safe abstractions (26 pub + private get_disjoint_check_valid)
  "slice::<impl [T]>::first_chunk"
  "slice::<impl [T]>::first_chunk_mut"
  "slice::<impl [T]>::split_first_chunk"
  "slice::<impl [T]>::split_first_chunk_mut"
  "slice::<impl [T]>::split_last_chunk"
  "slice::<impl [T]>::split_last_chunk_mut"
  "slice::<impl [T]>::last_chunk"
  "slice::<impl [T]>::last_chunk_mut"
  "slice::<impl [T]>::reverse"
  "slice::<impl [T]>::as_chunks"
  "slice::<impl [T]>::as_rchunks"
  "slice::<impl [T]>::as_chunks_mut"
  "slice::<impl [T]>::split_at_checked"
  "slice::<impl [T]>::split_at_mut_checked"
  "slice::<impl [T]>::binary_search_by"
  "slice::<impl [T]>::partition_dedup_by"
  "slice::<impl [T]>::rotate_left"
  "slice::<impl [T]>::rotate_right"
  "slice::<impl [T]>::copy_from_slice"
  "slice::<impl [T]>::copy_within"
  "slice::<impl [T]>::swap_with_slice"
  "slice::<impl [T]>::as_simd"
  "slice::<impl [T]>::as_simd_mut"
  "slice::<impl [T]>::get_disjoint_mut"
  "slice::<impl [[T; N]]>::as_flattened"
  "slice::<impl [[T; N]]>::as_flattened_mut"
  "slice::get_disjoint_check_valid"
  # Internal helpers and submodules (raw.rs, rotate.rs)
  "slice::<impl [T]>::reverse::revswap"
  "slice::<impl [T]>::align_to_offsets"
  "slice::<impl [T]>::align_to_offsets::gcd"
  "slice::copy_from_slice_impl"
  "slice::copy_from_slice_impl::len_mismatch_fail"
  "slice::raw::from_raw_parts"
  "slice::raw::from_raw_parts_mut"
  "slice::rotate::ptr_rotate"
  "slice::rotate::ptr_rotate_dispatch"
  "slice::rotate::ptr_rotate_memmove"
  "slice::rotate::ptr_rotate_gcd"
  "slice::rotate::ptr_rotate_swap"
  "slice::rotate::const_min"
  # GetDisjointMutIndex (used by get_disjoint_mut / get_disjoint_check_valid): the trait's specifications are checked
  # against the safe-function contract, and each impl is checked against the trait's specification
  'slice::GetDisjointMutIndex::is_in_bounds$safe_check'
  'slice::GetDisjointMutIndex::is_overlapping$safe_check'
  "${REQUIRED_TRAIT_IMPLS[@]}"
)

# All 26 pub safe abstractions must also pass RustBelt safety_proof prototype check
REQUIRED_SAFETY_PROOFS=(
  "slice::<impl [T]>::first_chunk"
  "slice::<impl [T]>::first_chunk_mut"
  "slice::<impl [T]>::split_first_chunk"
  "slice::<impl [T]>::split_first_chunk_mut"
  "slice::<impl [T]>::split_last_chunk"
  "slice::<impl [T]>::split_last_chunk_mut"
  "slice::<impl [T]>::last_chunk"
  "slice::<impl [T]>::last_chunk_mut"
  "slice::<impl [T]>::reverse"
  "slice::<impl [T]>::as_chunks"
  "slice::<impl [T]>::as_rchunks"
  "slice::<impl [T]>::as_chunks_mut"
  "slice::<impl [T]>::split_at_checked"
  "slice::<impl [T]>::split_at_mut_checked"
  "slice::<impl [T]>::binary_search_by"
  "slice::<impl [T]>::partition_dedup_by"
  "slice::<impl [T]>::rotate_left"
  "slice::<impl [T]>::rotate_right"
  "slice::<impl [T]>::copy_from_slice"
  "slice::<impl [T]>::copy_within"
  "slice::<impl [T]>::swap_with_slice"
  "slice::<impl [T]>::as_simd"
  "slice::<impl [T]>::as_simd_mut"
  "slice::<impl [T]>::get_disjoint_mut"
  "slice::<impl [[T; N]]>::as_flattened"
  "slice::<impl [[T; N]]>::as_flattened_mut"
)

# 4 & 5. Dual-mode VeriFast verification + completeness check + refinement-checker
for MODE in on off; do
  echo "=== Verifying core::slice (debug-assertions=$MODE) ==="
  RUSTC_ARGS="--edition=2024 --crate-type=lib --crate-name=vrs_slice_mod --out-dir $TMP_OUT -C debug-assertions=$MODE --extern core=$LIB_DIR/libcore_noslice.rlib --extern safety=$LIB_DIR/libsafety.so -L dependency=$LIB_DIR -Z force-unstable-if-unmarked -A warnings"
  VF_LOG="$TMP_OUT/vf-$MODE.log"

  "$VF_BIN/verifast" -verbose 1 -ignore_unwind_paths -skip_specless_fns \
    -extern_spec "std=$SCRIPT_DIR/verified/std_extra.rsspec" \
    -rustc_args "$RUSTC_ARGS" verified/lib.rs > "$VF_LOG" 2>&1 || {
      tail -n 60 "$VF_LOG" >&2
      exit 1
    }
  grep "0 errors found" "$VF_LOG"

  # Check every target function was verified (not silently skipped)
  for fn in "${REQUIRED_FNS[@]}"; do
    if ! grep -Fq "Verifying function '$fn'" "$VF_LOG"; then
      echo "ERROR: Expected verified function missing from log (debug-assertions=$MODE): $fn" >&2
      exit 1
    fi
  done

  # Check every GetDisjointMutIndex impl was checked against the trait's specification
  python3 - "$VF_LOG" "${REQUIRED_TRAIT_IMPLS[@]}" <<'PY'
import sys
log_path = sys.argv[1]
required = set(sys.argv[2:])
found = set()
for line in open(log_path):
    if "Function prototype implementation check" in line and "Function '" in line:
        found.add(line.split("Function '", 1)[1].split("'", 1)[0])
missing = sorted(required - found)
if missing:
    print("ERROR: Missing trait specification check for:", missing, file=sys.stderr)
    sys.exit(1)
print(f"Trait impl check PASSED: all {len(required)}/{len(required)} GetDisjointMutIndex impl methods checked against the trait's specification")
PY

  # Check every pub safe abstraction passed safety_proof prototype check
  python3 - "$VF_LOG" "${REQUIRED_SAFETY_PROOFS[@]}" <<'PY'
import sys
log_path = sys.argv[1]
required = set(sys.argv[2:])
found = set()
prev = ""
for line in open(log_path):
    if "Verifying function '" in line:
        fn = line.split("Verifying function '", 1)[1].split("'", 1)[0]
        if "Function prototype implementation check" in prev:
            found.add(fn)
    if "Verifying function '" in line or "Function prototype implementation check" in line:
        prev = line
missing = sorted(required - found)
if missing:
    print("ERROR: Missing safety_proof prototype check for:", missing, file=sys.stderr)
    sys.exit(1)
print(f"Completeness check PASSED: all {len(required)}/26 pub safe safety_proof checks verified")
PY

  "$VF_BIN/refinement-checker" --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs
done

echo "Challenge 17 (core::slice): ALL 37/37 targets + 6 rotate.rs functions + 10 GetDisjointMutIndex impl methods verified and refinement-checked (debug-assertions=on and off)."
