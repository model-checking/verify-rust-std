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

stage_variant() {
  local name="$1"
  local patch_file="${2:-}"
  local dir="$STUB_DIR/$name"
  mkdir -p "$dir"
  cp ../into_iter.rs/verified/lib.rs "$STUB_DIR/raw_vec.rs" "$dir/"
  cp ../into_iter.rs/verified/into_iter.rs "$dir/into_iter.rs"
  if [[ -n "$patch_file" ]]; then
    patch -f -N -F 0 "$dir/into_iter.rs" "$patch_file" > /dev/null
    if cmp -s ../into_iter.rs/verified/into_iter.rs "$dir/into_iter.rs"; then
      echo "ERROR: $patch_file produced no diff for $name" >&2
      exit 1
    fi
  fi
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

# Stage bridged Ch. 19 raw_vec.rs once from canonical source + zero-fuzz patch
cp ../../raw_vec/mod.rs/verified/raw_vec.rs "$STUB_DIR/raw_vec.rs"
patch -f -N -F 0 "$STUB_DIR/raw_vec.rs" ../into_iter.rs/raw_vec_verified.patch > /dev/null

run_verifast_checked() {
  local min_stmts="$1"
  shift
  local vf_log="$STUB_DIR/verifast_pos.log"
  local rc=0
  verifast "$@" > "$vf_log" 2>&1 || rc=$?
  cat "$vf_log"
  if [[ "$rc" -ne 0 ]]; then
    exit "$rc"
  fi
  local stmts
  stmts="$(sed -n 's/.*0 errors found (\([0-9][0-9]*\) statements verified).*/\1/p' "$vf_log" | tail -n 1)"
  if [[ -z "$stmts" || "$stmts" -lt "$min_stmts" ]]; then
    echo "ERROR: VeriFast positive control verified '${stmts:-0}' statements (expected >= $min_stmts)" >&2
    exit 1
  fi
}

run_refcheck_checked() {
  local rc_log="$STUB_DIR/refcheck_pos.log"
  local rc=0
  refinement-checker "$@" > "$rc_log" 2>&1 || rc=$?
  if [[ "$rc" -ne 0 ]]; then
    cat "$rc_log" >&2
    exit "$rc"
  fi
  if ! grep -qF "No refinement errors found" "$rc_log"; then
    cat "$rc_log" >&2
    echo "ERROR: refinement-checker positive control exited 0 without 'No refinement errors found'" >&2
    exit 1
  fi
}

# 1. Known-good positive control: verify both tools are healthy and accept the unmutated proof
stage_variant positive
run_verifast_checked 3500 -rustc_args "$RUSTC_ARGS" -extern_spec tuple_ext=tuple_ext.rsspec \
  -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/positive/lib.rs"
run_refcheck_checked --rustc-args "$RUSTC_ARGS" with-directives/lib.rs "$STUB_DIR/positive/lib.rs"

# 2. Stage all 5 exact 1-line UB mutants with zero fuzz (-F 0)
stage_variant mutant1 mutant1.patch
stage_variant mutant2 mutant2.patch
stage_variant mutant3 mutant3.patch
stage_variant mutant4 mutant4.patch
stage_variant mutant5 mutant5.patch

# 3. Mutant 1: aligned-ZST misaligned ptr::read(self.end) in next_back must be rejected by BOTH tools
expect_reject mutant1_verifast "error: No matching heap chunks: [_]points_to<T>" \
  verifast -rustc_args "$RUSTC_ARGS" -extern_spec tuple_ext=tuple_ext.rsspec \
    -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant1/lib.rs"
expect_reject mutant1_refinement "FnDef std::ptr::NonNull::<T>::as_ptr" \
  refinement-checker --rustc-args "$RUSTC_ARGS" with-directives/lib.rs "$STUB_DIR/mutant1/lib.rs"

# 4. Mutant 2: omitted self.ptr advancement in non-ZST fold loop must be rejected by BOTH tools
expect_reject mutant2_verifast "error: Cannot prove condition." \
  verifast -rustc_args "$RUSTC_ARGS" -extern_spec tuple_ext=tuple_ext.rsspec \
    -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant2/lib.rs"
expect_reject mutant2_refinement "Command kinds do not match" \
  refinement-checker --rustc-args "$RUSTC_ARGS" with-directives/lib.rs "$STUB_DIR/mutant2/lib.rs"

# 5. Mutant 3: passing `0..end_i` in into_vecdeque exposes consumed/uninit prefix `[0..adv)`
expect_reject mutant3_verifast "error: No matching heap chunks: array_at_lft<T>" \
  verifast -rustc_args "$RUSTC_ARGS" -extern_spec tuple_ext=tuple_ext.rsspec \
    -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant3/lib.rs"
expect_reject mutant3_refinement "are not equal" \
  refinement-checker --rustc-args "$RUSTC_ARGS" with-directives/lib.rs "$STUB_DIR/mutant3/lib.rs"

# 6. Mutant 4: off-by-one `self.ptr.add(i + 1)` in __iterator_get_unchecked causes OOB read
expect_reject mutant4_verifast "error: No matching heap chunks: into_iter::LiveAddRange<T>" \
  verifast -rustc_args "$RUSTC_ARGS" -extern_spec tuple_ext=tuple_ext.rsspec \
    -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant4/lib.rs"
expect_reject mutant4_refinement "__iterator_get_unchecked" \
  refinement-checker --rustc-args "$RUSTC_ARGS" with-directives/lib.rs "$STUB_DIR/mutant4/lib.rs"

# 7. Mutant 5: slicing from `self.buf` instead of `self.ptr` in as_slice exposes consumed prefix
expect_reject mutant5_verifast "error: Cannot prove condition." \
  verifast -rustc_args "$RUSTC_ARGS" -extern_spec tuple_ext=tuple_ext.rsspec \
    -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant5/lib.rs"
expect_reject mutant5_refinement "are not equal" \
  refinement-checker --rustc-args "$RUSTC_ARGS" with-directives/lib.rs "$STUB_DIR/mutant5/lib.rs"

# 8. Non-vacuity mutants: redefining each key precondition predicate as `false` MUST fail VeriFast
stage_variant mutant6 mutant6_vacuous_own.patch
stage_variant mutant7 mutant7_vacuous_own_len.patch
stage_variant mutant8 mutant8_vacuous_raw_buf.patch
stage_variant mutant9 mutant9_vacuous_share.patch

expect_reject mutant6_vacuous_own "error: Cannot prove condition. (Cannot prove false.)" \
  verifast -rustc_args "$RUSTC_ARGS" -extern_spec tuple_ext=tuple_ext.rsspec \
    -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant6/lib.rs"
expect_reject mutant7_vacuous_own_len "error: Cannot prove condition. (Cannot prove false.)" \
  verifast -rustc_args "$RUSTC_ARGS" -extern_spec tuple_ext=tuple_ext.rsspec \
    -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant7/lib.rs"
expect_reject mutant8_vacuous_raw_buf "error: Cannot prove condition. (Cannot prove false.)" \
  verifast -rustc_args "$RUSTC_ARGS" -extern_spec tuple_ext=tuple_ext.rsspec \
    -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant8/lib.rs"
expect_reject mutant9_vacuous_share "error: Cannot prove condition. (Cannot prove false.)" \
  verifast -rustc_args "$RUSTC_ARGS" -extern_spec tuple_ext=tuple_ext.rsspec \
    -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant9/lib.rs"

# 8b. IntoIter::drop UB mutants: double-drop, wrong-base-pointer dealloc, double-free,
#     use-after-free (dealloc before drop_elements), and omitted dealloc (leak) MUST fail
stage_variant mutant10 mutant10_drop_double_drop.patch
stage_variant mutant11 mutant11_dealloc_wrong_ptr.patch
stage_variant mutant12 mutant12_drop_double_free.patch
stage_variant mutant13 mutant13_drop_use_after_free.patch
stage_variant mutant14 mutant14_drop_skip_dealloc.patch

expect_reject mutant10_drop_double_drop_verifast "error: Cannot prove that 'dummy' is not an instance of constructor 'none'" \
  verifast -rustc_args "$RUSTC_ARGS" -extern_spec tuple_ext=tuple_ext.rsspec \
    -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant10/lib.rs"
expect_reject mutant10_drop_double_drop_refinement "Terminator kinds do not match" \
  refinement-checker --rustc-args "$RUSTC_ARGS" with-directives/lib.rs "$STUB_DIR/mutant10/lib.rs"

expect_reject mutant11_dealloc_wrong_ptr_verifast "error: Cannot prove condition." \
  verifast -rustc_args "$RUSTC_ARGS" -extern_spec tuple_ext=tuple_ext.rsspec \
    -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant11/lib.rs"
expect_reject mutant11_dealloc_wrong_ptr_refinement "are not equal" \
  refinement-checker --rustc-args "$RUSTC_ARGS" with-directives/lib.rs "$STUB_DIR/mutant11/lib.rs"

expect_reject mutant12_drop_double_free_verifast "error: Cannot prove that 'dummy' is not an instance of constructor 'none'" \
  verifast -rustc_args "$RUSTC_ARGS" -extern_spec tuple_ext=tuple_ext.rsspec \
    -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant12/lib.rs"

expect_reject mutant13_drop_use_after_free_verifast "error: No matching heap chunks: into_iter::IntoIter_raw_buf<T, A>" \
  verifast -rustc_args "$RUSTC_ARGS" -extern_spec tuple_ext=tuple_ext.rsspec \
    -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant13/lib.rs"

expect_reject mutant14_drop_skip_dealloc_verifast "error: No matching heap chunks: points_to_<std::ptr::NonNull<T>>" \
  verifast -rustc_args "$RUSTC_ARGS" -extern_spec tuple_ext=tuple_ext.rsspec \
    -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant14/lib.rs"

# 9. Enforce upstream correspondence
if ! diff ../../../../library/alloc/src/vec/into_iter.rs original/into_iter.rs; then
  echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
  false
fi
