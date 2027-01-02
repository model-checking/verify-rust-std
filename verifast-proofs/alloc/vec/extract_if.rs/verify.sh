set -e -x

export VFVERSION=26.10

STUB_DIR="$(mktemp -d)"
trap 'rm -rf "$STUB_DIR"' EXIT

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
    echo "ERROR: VeriFast verified '${stmts:-0}' statements (expected >= $min_stmts)" >&2
    exit 1
  fi
}

run_refcheck_checked() {
  local rc_log="$STUB_DIR/refcheck.log"
  local rc=0
  refinement-checker "$@" > "$rc_log" 2>&1 || rc=$?
  if [[ "$rc" -ne 0 ]]; then
    cat "$rc_log" >&2
    exit "$rc"
  fi
  if ! grep -qF "No refinement errors found" "$rc_log"; then
    cat "$rc_log" >&2
    echo "ERROR: refinement-checker exited 0 without 'No refinement errors found'" >&2
    exit 1
  fi
}

run_verifast_checked 2000 -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume verified/lib.rs
run_refcheck_checked --rustc-args "--edition 2024" with-directives/lib.rs verified/lib.rs
run_refcheck_checked --ignore-directives --rustc-args "--edition 2024" original/lib.rs with-directives/lib.rs
if ! diff original/extract_if.rs ../../../../library/alloc/src/vec/extract_if.rs; then
  echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
  false
fi
if ! diff original/raw_vec.rs ../../../../library/alloc/src/raw_vec/mod.rs; then
  echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
  false
fi
