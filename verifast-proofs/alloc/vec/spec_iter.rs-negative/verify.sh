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
  local target_file="${2:-}"
  local patch_file="${3:-}"
  local dir="$STUB_DIR/$name"
  mkdir -p "$dir"
  cp ../spec_iter.rs/verified/lib.rs \
     ../spec_iter.rs/verified/spec_extend.rs \
     ../spec_iter.rs/verified/spec_from_iter.rs \
     ../spec_iter.rs/verified/spec_from_iter_nested.rs \
     ../into_iter.rs/verified/into_iter.rs \
     "$STUB_DIR/raw_vec.rs" "$dir/"
  if [[ -n "$patch_file" ]]; then
    local orig_src="../spec_iter.rs/verified/$target_file"
    if [[ "$target_file" == "into_iter.rs" ]]; then
      orig_src="../into_iter.rs/verified/into_iter.rs"
    fi
    patch -f -N -F 0 "$dir/$target_file" "$patch_file" > /dev/null
    if cmp -s "$orig_src" "$dir/$target_file"; then
      echo "ERROR: $patch_file produced no diff for $name/$target_file" >&2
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

# Stage with-directives/ and verified raw_vec.rs once from canonical sources + zero-fuzz patches
mkdir -p "$STUB_DIR/with-directives"
cp ../spec_iter.rs/with-directives/lib.rs \
   ../spec_iter.rs/with-directives/spec_extend.rs \
   ../spec_iter.rs/with-directives/spec_from_iter.rs \
   ../spec_iter.rs/with-directives/spec_from_iter_nested.rs \
   ../into_iter.rs/with-directives/into_iter.rs \
   "$STUB_DIR/with-directives/"
cp ../../raw_vec/mod.rs/with-directives/raw_vec.rs "$STUB_DIR/with-directives/raw_vec.rs"
patch -f -N -F 0 "$STUB_DIR/with-directives/raw_vec.rs" ../spec_iter.rs/raw_vec_with_directives.patch > /dev/null

cp ../../raw_vec/mod.rs/verified/raw_vec.rs "$STUB_DIR/raw_vec.rs"
patch -f -N -F 0 "$STUB_DIR/raw_vec.rs" ../into_iter.rs/raw_vec_verified.patch > /dev/null
patch -f -N -F 0 "$STUB_DIR/raw_vec.rs" ../spec_iter.rs/raw_vec_reserve.patch > /dev/null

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
run_verifast_checked 4500 -rustc_args "$RUSTC_ARGS" \
  -extern_spec tuple_ext=tuple_ext.rsspec \
  -extern_spec std=std_ext.rsspec \
  -extern_spec trivial_clone_ext=trivial_clone_ext.rsspec \
  -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/positive/lib.rs"
run_refcheck_checked --rustc-args "$RUSTC_ARGS" "$STUB_DIR/with-directives/lib.rs" "$STUB_DIR/positive/lib.rs"

# 2. Stage all 4 exact 1-line UB mutants with zero fuzz (-F 0)
stage_variant mutant1 spec_from_iter_nested.rs mutant1.patch
stage_variant mutant2 spec_from_iter.rs mutant2.patch
stage_variant mutant3 spec_extend.rs mutant3.patch
stage_variant mutant4 lib.rs mutant4.patch

# 3. Mutant 1: `vec.set_len(2)` in SpecFromIterNested::from_iter exposes uninitialized slot 1
expect_reject mutant1_verifast "error: No matching heap chunks: @(@(@Vec_own" \
  verifast -rustc_args "$RUSTC_ARGS" \
    -extern_spec tuple_ext=tuple_ext.rsspec \
    -extern_spec std=std_ext.rsspec \
    -extern_spec trivial_clone_ext=trivial_clone_ext.rsspec \
    -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant1/lib.rs"
expect_reject mutant1_refinement "are not equal" \
  refinement-checker --rustc-args "$RUSTC_ARGS" "$STUB_DIR/with-directives/lib.rs" "$STUB_DIR/mutant1/lib.rs"

# 4. Mutant 2: `ptr::copy(..., 0)` in SpecFromIter<T, IntoIter<T>> leaves uninit prefix in returned Vec
expect_reject mutant2_verifast "error: No matching heap chunks: array_<u8>" \
  verifast -rustc_args "$RUSTC_ARGS" \
    -extern_spec tuple_ext=tuple_ext.rsspec \
    -extern_spec std=std_ext.rsspec \
    -extern_spec trivial_clone_ext=trivial_clone_ext.rsspec \
    -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant2/lib.rs"
expect_reject mutant2_refinement "Operand kinds do not match" \
  refinement-checker --rustc-args "$RUSTC_ARGS" "$STUB_DIR/with-directives/lib.rs" "$STUB_DIR/mutant2/lib.rs"

# 5. Mutant 3: omitting `iterator.forget_remaining_elements_and_dealloc()` in SpecExtend<T, IntoIter> causes double-drop UB
expect_reject mutant3_verifast "error: No matching heap chunks: own(into_iter::IntoIter_type_info" \
  verifast -rustc_args "$RUSTC_ARGS" \
    -extern_spec tuple_ext=tuple_ext.rsspec \
    -extern_spec std=std_ext.rsspec \
    -extern_spec trivial_clone_ext=trivial_clone_ext.rsspec \
    -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant3/lib.rs"
expect_reject mutant3_refinement "cannot prove" \
  refinement-checker --rustc-args "$RUSTC_ARGS" "$STUB_DIR/with-directives/lib.rs" "$STUB_DIR/mutant3/lib.rs"

# 6. Mutant 4: `self.set_len(len + 2)` in Vec::extend_desugared advances len past initialized slot / overflows
expect_reject mutant4_verifast "error: Potential arithmetic overflow." \
  verifast -rustc_args "$RUSTC_ARGS" \
    -extern_spec tuple_ext=tuple_ext.rsspec \
    -extern_spec std=std_ext.rsspec \
    -extern_spec trivial_clone_ext=trivial_clone_ext.rsspec \
    -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant4/lib.rs"
expect_reject mutant4_refinement "are not equal" \
  refinement-checker --rustc-args "$RUSTC_ARGS" "$STUB_DIR/with-directives/lib.rs" "$STUB_DIR/mutant4/lib.rs"

# 7. Non-vacuity mutants: redefining each key precondition predicate as `false` MUST fail VeriFast
stage_variant mutant5 lib.rs mutant5_vacuous_vec_own.patch
stage_variant mutant6 lib.rs mutant6_vacuous_vec_parts.patch
stage_variant mutant7 into_iter.rs mutant7_vacuous_into_iter_own.patch
stage_variant mutant8 lib.rs mutant8_vacuous_trivial_clone_slice_pre.patch

expect_reject mutant5_vacuous_vec_own "error: Cannot prove condition. (Cannot prove false.)" \
  verifast -rustc_args "$RUSTC_ARGS" \
    -extern_spec tuple_ext=tuple_ext.rsspec \
    -extern_spec std=std_ext.rsspec \
    -extern_spec trivial_clone_ext=trivial_clone_ext.rsspec \
    -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant5/lib.rs"
expect_reject mutant6_vacuous_vec_parts "error: Cannot prove condition. (Cannot prove false.)" \
  verifast -rustc_args "$RUSTC_ARGS" \
    -extern_spec tuple_ext=tuple_ext.rsspec \
    -extern_spec std=std_ext.rsspec \
    -extern_spec trivial_clone_ext=trivial_clone_ext.rsspec \
    -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant6/lib.rs"
expect_reject mutant7_vacuous_into_iter_own "error: Cannot prove condition. (Cannot prove false.)" \
  verifast -rustc_args "$RUSTC_ARGS" \
    -extern_spec tuple_ext=tuple_ext.rsspec \
    -extern_spec std=std_ext.rsspec \
    -extern_spec trivial_clone_ext=trivial_clone_ext.rsspec \
    -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant7/lib.rs"
expect_reject mutant8_vacuous_trivial_clone_slice_pre "error: Cannot prove condition. (Cannot prove false.)" \
  verifast -rustc_args "$RUSTC_ARGS" \
    -extern_spec tuple_ext=tuple_ext.rsspec \
    -extern_spec std=std_ext.rsspec \
    -extern_spec trivial_clone_ext=trivial_clone_ext.rsspec \
    -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant8/lib.rs"

# 8. Enforce upstream correspondence
for f in spec_extend.rs spec_from_iter.rs spec_from_iter_nested.rs; do
  if ! diff "../../../../library/alloc/src/vec/$f" "../spec_iter.rs/original/$f"; then
    echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
    false
  fi
done
