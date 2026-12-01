set -e -x

export VFVERSION=26.10

# Ensure VeriFast toolchain and matching nightly rustc (nightly-2026-09-25) are available
. "$(dirname "$0")/../../../setup-verifast-home"

if [[ "$(uname)" == "Darwin" ]]; then
  DYLIB_EXT="dylib"
else
  DYLIB_EXT="so"
fi

STUB_DIR="$(mktemp -d)"
trap 'rm -rf "$STUB_DIR"' EXIT

check_diff_matches_patch() {
  local label_a="$1"
  local label_b="$2"
  local file_a="$3"
  local file_b="$4"
  local patch_file="$5"
  local patched="$STUB_DIR/$(basename "$patch_file").patched"
  if cmp -s "$file_a" "$file_b"; then
    echo "ERROR: expected $file_a and $file_b to differ via $patch_file, but they are identical" >&2
    exit 1
  fi
  cp "$file_a" "$patched"
  patch -f -N -F 0 "$patched" "$patch_file" > /dev/null
  diff -u --label "$label_a+$patch_file" --label "$label_b" "$patched" "$file_b"
}

expect_reject() {
  local label="$1"
  local expected_diag="$2"
  shift 2
  local log_file="$STUB_DIR/${label}.log"
  set +e
  "$@" > "$log_file" 2>&1
  local rc=$?
  set -e
  if [[ "$rc" -eq 0 ]]; then
    echo "ERROR: $label unexpectedly succeeded (exit 0)!" >&2
    tail -n 30 "$log_file" >&2
    exit 1
  fi
  if ! grep -qF "$expected_diag" "$log_file"; then
    echo "ERROR: $label failed (exit $rc) without expected diagnostic: $expected_diag" >&2
    tail -n 40 "$log_file" >&2
    exit 1
  fi
  echo "OK: $label rejected (exit $rc) with expected diagnostic: $expected_diag"
}

rustc +nightly-2026-09-25 --edition 2024 --crate-type proc-macro --crate-name safety \
  -o "$STUB_DIR/libsafety.$DYLIB_EXT" safety_stub.rs

RUSTC_ARGS="--edition 2024 --crate-name alloc --extern safety=$STUB_DIR/libsafety.$DYLIB_EXT -L dependency=$STUB_DIR"

# 1. Known-good positive control: verify both tools are healthy and accept the unmutated proof
verifast -rustc_args "$RUSTC_ARGS" -extern_spec tuple_ext=tuple_ext.rsspec \
  -skip_specless_fns -ignore_unwind_paths -allow_assume ../into_iter.rs/verified/lib.rs
refinement-checker --rustc-args "$RUSTC_ARGS" with-directives/lib.rs ../into_iter.rs/verified/lib.rs > /dev/null

# 2. Enforce exact 1-line mutant diffs against the positive proof
check_diff_matches_patch verified/into_iter.rs mutant1_zst_next_back_read_end/into_iter.rs \
  ../into_iter.rs/verified/into_iter.rs mutant1_zst_next_back_read_end/into_iter.rs mutant1.patch
check_diff_matches_patch verified/into_iter.rs mutant2_fold_skip_ptr_advance/into_iter.rs \
  ../into_iter.rs/verified/into_iter.rs mutant2_fold_skip_ptr_advance/into_iter.rs mutant2.patch

# 3. Mutant 1: aligned-ZST misaligned ptr::read(self.end) in next_back must be rejected by BOTH tools
expect_reject mutant1_verifast "error: No matching heap chunks: [_]points_to<T>" \
  verifast -rustc_args "$RUSTC_ARGS" -extern_spec tuple_ext=tuple_ext.rsspec \
    -skip_specless_fns -ignore_unwind_paths -allow_assume mutant1_zst_next_back_read_end/lib.rs
expect_reject mutant1_refinement "FnDef std::ptr::NonNull::<T>::as_ptr" \
  refinement-checker --rustc-args "$RUSTC_ARGS" with-directives/lib.rs mutant1_zst_next_back_read_end/lib.rs

# 4. Mutant 2: omitted self.ptr advancement in non-ZST fold loop must be rejected by BOTH tools
expect_reject mutant2_verifast "error: Cannot prove condition." \
  verifast -rustc_args "$RUSTC_ARGS" -extern_spec tuple_ext=tuple_ext.rsspec \
    -skip_specless_fns -ignore_unwind_paths -allow_assume mutant2_fold_skip_ptr_advance/lib.rs
expect_reject mutant2_refinement "Command kinds do not match" \
  refinement-checker --rustc-args "$RUSTC_ARGS" with-directives/lib.rs mutant2_fold_skip_ptr_advance/lib.rs

# 5. Enforce upstream correspondence
if ! diff ../../../../library/alloc/src/vec/into_iter.rs original/into_iter.rs; then
  echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
  false
fi
