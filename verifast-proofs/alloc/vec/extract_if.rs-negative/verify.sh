set -e -x

export VFVERSION=26.10

# Ensure VeriFast toolchain and matching nightly rustc (nightly-2026-09-25) are available
. "$(dirname "$0")/../../../setup-verifast-home"

STUB_DIR="$(mktemp -d)"
trap 'rm -rf "$STUB_DIR"' EXIT

stage_variant() {
  local name="$1"
  local target_file="${2:-}"
  local patch_file="${3:-}"
  local dir="$STUB_DIR/$name"
  mkdir -p "$dir"
  cp ../extract_if.rs/verified/lib.rs \
     ../extract_if.rs/verified/extract_if.rs \
     ../extract_if.rs/verified/raw_vec.rs "$dir/"
  if [[ -n "$patch_file" ]]; then
    patch -f -N -F 0 "$dir/$target_file" "$patch_file" > /dev/null
    if cmp -s "../extract_if.rs/verified/$target_file" "$dir/$target_file"; then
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
run_verifast_checked 2000 -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/positive/lib.rs"
run_refcheck_checked --rustc-args "--edition 2024" ../extract_if.rs/with-directives/lib.rs "$STUB_DIR/positive/lib.rs"

# 2. Stage all 3 non-vacuity mutants + 1 UB mutant with zero fuzz (-F 0)
stage_variant mutant1 extract_if.rs mutant1_vacuous_extract_if_own.patch
stage_variant mutant2 lib.rs mutant2_vacuous_vec_own.patch
stage_variant mutant3 extract_if.rs mutant3_vacuous_extract_if_fbc.patch
stage_variant mutant4 extract_if.rs mutant4_uninit_set_len.patch

# 3. Mutant 1 (non-vacuity): redefining <ExtractIf>.own := false must fail VeriFast
expect_reject mutant1_vacuous_extract_if_own "error: Cannot prove condition. (Cannot prove false.)" \
  verifast -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant1/lib.rs"

# 4. Mutant 2 (non-vacuity): redefining <Vec>.own := false must fail VeriFast
expect_reject mutant2_vacuous_vec_own "error: Cannot prove condition. (Cannot prove false.)" \
  verifast -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant2/lib.rs"

# 5. Mutant 3 (non-vacuity): redefining ExtractIf_fbc := false must fail VeriFast
expect_reject mutant3_vacuous_extract_if_fbc "error: Cannot prove condition. (Cannot prove false.)" \
  verifast -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant3/lib.rs"

# 6. Mutant 4 (1-line UB): set_len(this.old_len) in drop_body exposes deleted holes; must fail BOTH tools
expect_reject mutant4_verifast "error: No matching heap chunks: array_at_lft<T>" \
  verifast -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/mutant4/lib.rs"
expect_reject mutant4_refinement "cannot prove that statement" \
  refinement-checker --rustc-args "--edition 2024" ../extract_if.rs/with-directives/lib.rs "$STUB_DIR/mutant4/lib.rs"

# 7. Enforce upstream correspondence
if ! diff ../../../../library/alloc/src/vec/extract_if.rs ../extract_if.rs/original/extract_if.rs; then
  echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
  false
fi
