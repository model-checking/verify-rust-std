#!/usr/bin/env bash
set -e -x

cd "$(dirname "$0")"

export PATH="$(cd ../../../.. && pwd):$PATH"
export VFVERSION=26.10

# Resolve VERIFAST_HOME via repo setup-verifast-home
. ../../../../setup-verifast-home

if ! rustup toolchain list | grep -q '^nightly-2026-09-25'; then
  rustup toolchain install nightly-2026-09-25
fi

# 1. Verify deterministic sync of verified/raw_vec_mod.rs against Ch. 19 #422
python3 sync_raw_vec.py --check

# 2. Verify zero drift against library/
if ! diff original/vec_deque_mod.rs ../../../../../library/alloc/src/collections/vec_deque/mod.rs; then
  echo "::error title=Out of date::original/vec_deque_mod.rs differs from library/alloc/src/collections/vec_deque/mod.rs"
  false
fi
if ! diff original/drain.rs ../../../../../library/alloc/src/collections/vec_deque/drain.rs; then
  echo "::error title=Out of date::original/drain.rs differs from library/alloc/src/collections/vec_deque/drain.rs"
  false
fi
if ! diff original/iter.rs ../../../../../library/alloc/src/collections/vec_deque/iter.rs; then
  echo "::error title=Out of date::original/iter.rs differs from library/alloc/src/collections/vec_deque/iter.rs"
  false
fi
if ! diff original/iter_mut.rs ../../../../../library/alloc/src/collections/vec_deque/iter_mut.rs; then
  echo "::error title=Out of date::original/iter_mut.rs differs from library/alloc/src/collections/vec_deque/iter_mut.rs"
  false
fi
if ! diff original/raw_vec_mod.rs ../../../../../library/alloc/src/raw_vec/mod.rs; then
  echo "::error title=Out of date::original/raw_vec_mod.rs differs from library/alloc/src/raw_vec/mod.rs"
  false
fi

# 3. Compile pass-through safety proc-macro stub for #[safety::requires] in iter.rs/iter_mut.rs
STAGE="$(mktemp -d)"
trap 'rm -rf "$STAGE"' EXIT

[[ "$(uname)" == "Darwin" ]] && SO_EXT="dylib" || SO_EXT="so"
SAFETY_LIB="$STAGE/libsafety.$SO_EXT"
rustc +nightly-2026-09-25 --edition 2021 --crate-type proc-macro --crate-name safety safety_stub.rs -o "$SAFETY_LIB"

# 4. Stage original/, with-directives/, verified/ trees
python3 stage_alloc.py "$VERIFAST_HOME" "$STAGE"

# 4b. Lexical trust-boundary audit (0 assume(false), 0 bodyless verified lemmas,
# exact external-spec scoping, 0 assume/assume_correct in client_nonvacuity.rs)
python3 - << 'PY'
import pathlib, re

root = pathlib.Path(".")
verified = root / "verified"
client = root / "client_nonvacuity.rs"
rsspec = root / "slice_iter_spec.rsspec"

# 1. Zero assume(false) anywhere in tracked .rs or .rsspec files
for p in list(root.rglob("*.rs")) + list(root.rglob("*.rsspec")):
    txt = p.read_text()
    assert not re.search(r"\bassume\s*\(\s*false\s*\)", txt), f"Forbidden assume(false) in {p}"

# 2. Zero assume or assume_correct in client_nonvacuity.rs (ignoring plain // doc comments)
for i, line in enumerate(client.read_text().splitlines(), 1):
    code_part = line if line.lstrip().startswith("//@") else line.split("//", 1)[0]
    assert not re.search(r"\bassume\s*\(", code_part), f"client_nonvacuity.rs:{i} must contain 0 assume(...)"
    assert "assume_correct" not in code_part, f"client_nonvacuity.rs:{i} must contain 0 assume_correct"

# 3. Zero bodyless lemmas in verified/*.rs
for p in sorted(verified.glob("*.rs")):
    for i, line in enumerate(p.read_text().splitlines(), 1):
        assert not re.match(r"^\s*lem\b.*;\s*$", line), f"Bodyless lemma in {p}:{i}: {line}"

# 4. Exactly 2 external axioms in slice_iter_spec.rsspec, called ONLY in iter.rs and iter_mut.rs
spec_lems = re.findall(r"^\s*lem\s+([A-Za-z0-9_]+)", rsspec.read_text(), re.M)
assert spec_lems == ["slice_iter_send", "slice_iter_own_mono"], f"Unexpected slice_iter_spec lemmas: {spec_lems}"
for p in sorted(verified.glob("*.rs")):
    for i, line in enumerate(p.read_text().splitlines(), 1):
        if "slice_iter_spec::" in line:
            assert p.name in ("iter.rs", "iter_mut.rs"), f"slice_iter_spec used outside iter/iter_mut at {p}:{i}"

# 5. Guard exact audited assume(...) and assume_correct budgets in verified/
n_assume = 0
n_ac = 0
for p in sorted(verified.glob("*.rs")):
    for line in p.read_text().splitlines():
        code_part = line.split("//", 1)[0] if not line.lstrip().startswith("//@") else line
        if re.search(r"\bassume\s*\(", code_part):
            n_assume += 1
        if "assume_correct" in line:
            n_ac += 1
assert n_assume <= 34, f"assume(...) budget exceeded: {n_assume} > 34"
assert n_ac <= 35, f"assume_correct budget exceeded in verified/: {n_ac} > 35"
print(f"[verify.sh] Trust-boundary audit OK: 0 assume(false), 0 bodyless verified lemmas, {len(spec_lems)} extern spec lemmas, {n_assume} assume(...), {n_ac} verified assume_correct.")
PY

run_vf_checked() {
  local label="$1"
  local min_stmts="$2"
  shift 2
  local log="$STAGE/vf_${label}.log"
  local rc=0
  verifast "$@" > "$log" 2>&1 || rc=$?
  if [[ "$rc" -ne 0 ]]; then
    cat "$log"
    echo "[verify.sh] ERROR: verifast failed for '$label' (exit $rc)" >&2
    return "$rc"
  fi
  python3 - "$log" "$label" "$min_stmts" << 'PY'
import re, sys
txt = open(sys.argv[1]).read()
label, min_stmts = sys.argv[2], int(sys.argv[3])
m = re.search(r"0 errors found \((\d+) statements verified\)", txt)
assert m, f"[{label}] Missing '0 errors found (<N> statements verified)' in VeriFast output"
n = int(m.group(1))
assert n >= min_stmts and n > 0, f"[{label}] Verified statement count {n} < required minimum {min_stmts}"
print(f"[verify.sh] {label}: 0 errors found ({n} statements verified >= {min_stmts})")
PY
}

run_rc_checked() {
  local label="$1"
  shift
  local log="$STAGE/rc_${label}.log"
  local rc=0
  refinement-checker "$@" > "$log" 2>&1 || rc=$?
  if [[ "$rc" -ne 0 ]]; then
    cat "$log"
    echo "[verify.sh] ERROR: refinement-checker failed for '$label' (exit $rc)" >&2
    return "$rc"
  fi
  echo "[verify.sh] refinement-checker ($label): OK"
}

# 5. Verify with stock VeriFast 26.10 + full two-step refinement check
run_vf_checked "full_crate" 9500 -extern_spec "slice_iter_spec=$PWD/slice_iter_spec.rsspec" -rustc_args "--edition 2024 --extern safety=$SAFETY_LIB" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/verified/lib.rs"
run_rc_checked "rc1_with_directives_to_verified" --rustc-args "--edition 2024 --extern safety=$SAFETY_LIB" "$STAGE/with-directives/lib.rs" "$STAGE/verified/lib.rs"
run_rc_checked "rc2_original_to_with_directives" --ignore-directives --rustc-args "--edition 2024 --extern safety=$SAFETY_LIB" "$STAGE/original/lib.rs" "$STAGE/with-directives/lib.rs"

# 6. Verify non-vacuity clients (0 assume, 0 assume_correct) against the verified specs
cp client_nonvacuity.rs "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs"
printf '\nmod client_nonvacuity;\n' >> "$STAGE/verified/collections/vec_deque/mod.rs"
for fn_name in client_call_range client_call_range_mut client_call_drain client_contiguous_and_bulk client_wrapped_generic client_zst_generic client_zst_unit client_unsafe_contracts client_from_contiguous_raw_parts_nonzero client_exercise_drain_drop_wrappers client_exercise_drop_guard_wrappers client_drop_wrappers; do
  L=$(grep -n "fn $fn_name" "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" | head -n1 | cut -d: -f1)
  run_vf_checked "client_${fn_name}" 5 -allow_dead_code -extern_spec "slice_iter_spec=$PWD/slice_iter_spec.rsspec" -rustc_args "--edition 2024 --extern safety=$SAFETY_LIB" -skip_specless_fns -ignore_unwind_paths -allow_assume -focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs:$L" "$STAGE/verified/lib.rs"
done
