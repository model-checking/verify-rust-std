#!/usr/bin/env bash
set -e -u

cd "$(dirname "$0")"

PROOF_DIR="$(cd ../mod.rs && pwd)"
export PATH="$(cd ../../../.. && pwd):$PATH"
export VFVERSION=26.10

. ../../../../setup-verifast-home

if ! rustup toolchain list | grep -q '^nightly-2026-09-25'; then
  rustup toolchain install nightly-2026-09-25
fi

STAGE="$(mktemp -d)"
trap 'rm -rf "$STAGE"' EXIT

[[ "$(uname)" == "Darwin" ]] && SO_EXT="dylib" || SO_EXT="so"
SAFETY_LIB="$STAGE/libsafety.$SO_EXT"
rustc +nightly-2026-09-25 --edition 2021 --crate-type proc-macro --crate-name safety "$PROOF_DIR/safety_stub.rs" -o "$SAFETY_LIB"

python3 "$PROOF_DIR/stage_alloc.py" "$VERIFAST_HOME" "$STAGE"

# Save pristine copies of verified/ files for per-mutant restoration
BASE="$STAGE/base_verified"
mkdir -p "$BASE"
cp "$STAGE/verified/collections/vec_deque/mod.rs" "$BASE/mod.rs"
cp "$STAGE/verified/collections/vec_deque/drain.rs" "$BASE/drain.rs"

VF_OUT="$STAGE/vf.out"
RC_OUT="$STAGE/rc.out"

restore_base() {
  cp "$BASE/mod.rs" "$STAGE/verified/collections/vec_deque/mod.rs"
  cp "$BASE/drain.rs" "$STAGE/verified/collections/vec_deque/drain.rs"
  rm -f "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs"
}

attach_client() {
  cp "$PROOF_DIR/client_nonvacuity.rs" "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs"
  printf '\nmod client_nonvacuity;\n' >> "$STAGE/verified/collections/vec_deque/mod.rs"
}

run_vf_focus() {
  local target_file="$1"
  local target_line="$2"
  verifast -allow_dead_code \
    -extern_spec "slice_iter_spec=$PROOF_DIR/slice_iter_spec.rsspec" \
    -rustc_args "--edition 2024 --extern safety=$SAFETY_LIB" \
    -skip_specless_fns -ignore_unwind_paths -allow_assume \
    -focus "$target_file:$target_line" \
    "$STAGE/verified/lib.rs" > "$VF_OUT" 2>&1
}

run_rc1() {
  refinement-checker \
    --rustc-args "--edition 2024 --extern safety=$SAFETY_LIB" \
    "$STAGE/with-directives/lib.rs" "$STAGE/verified/lib.rs" > "$RC_OUT" 2>&1
}

expect_pass() {
  local label="$1"
  shift
  if "$@"; then
    if ! grep -Eq "0 errors found \([1-9][0-9]* statements verified\)" "$VF_OUT"; then
      echo "FAIL (expected non-zero statements verified): $label"
      tail -n 30 "$VF_OUT" 2>/dev/null || true
      exit 1
    fi
    local stmts
    stmts=$(grep -Eo "0 errors found \([0-9]+ statements verified\)" "$VF_OUT" | tail -n 1)
    echo "PASS (expected pass): $label -> $stmts"
  else
    echo "FAIL (expected pass, got failure): $label"
    tail -n 30 "$VF_OUT" 2>/dev/null || true
    exit 1
  fi
}

# Substantive VeriFast proof-failure check: requires non-zero exit AND a genuine
# verification diagnostic, while explicitly rejecting parse/symbol/0-stmt failures.
expect_vf_fail() {
  local label="$1"
  shift
  if "$@"; then
    echo "FAIL (expected VeriFast proof failure, got pass!): $label"
    exit 1
  fi
  if grep -Eq "No such function|syntax error|Parse error|0 statements verified|error\[E" "$VF_OUT"; then
    echo "FAIL (rejected non-proof error in VeriFast output!): $label"
    grep -E "error:|No such function|syntax error|Parse error|0 statements verified|error\[E" "$VF_OUT" | head -n 10
    exit 1
  fi
  if ! grep -Eq "Cannot prove|Assertion might not hold|No matching heap chunk|Potential|arithmetic overflow|arithmetic underflow|cannot be proven|Leak check" "$VF_OUT"; then
    echo "FAIL (missing substantive proof-failure diagnostic!): $label"
    tail -n 20 "$VF_OUT"
    exit 1
  fi
  local diag
  diag=$(grep -Em1 "error: .*" "$VF_OUT" || true)
  echo "PASS (substantive proof failure): $label -> $diag"
}

expect_rc_fail() {
  local label="$1"
  shift
  if "$@"; then
    echo "FAIL (expected refinement-checker failure, got pass!): $label"
    exit 1
  fi
  if grep -Eq "error\[E|aborting due to" "$RC_OUT"; then
    echo "FAIL (rejected rustc compile error in refinement-checker!): $label"
    tail -n 20 "$RC_OUT"
    exit 1
  fi
  if ! grep -Eq "ERROR:|cannot prove|not equal|Fatal error" "$RC_OUT"; then
    echo "FAIL (missing refinement-failure diagnostic!): $label"
    tail -n 20 "$RC_OUT"
    exit 1
  fi
  echo "PASS (refinement failure caught): $label"
}

# 0. Positive control: unmodified clients pass
restore_base
attach_client
L_WRAP=$(grep -n "fn client_wrapped_generic" "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" | head -n1 | cut -d: -f1)
L_ZST=$(grep -n "fn client_zst_generic" "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" | head -n1 | cut -d: -f1)
L_UNIT=$(grep -n "fn client_zst_unit" "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" | head -n1 | cut -d: -f1)
L_UNSAFE=$(grep -n "fn client_unsafe_contracts" "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" | head -n1 | cut -d: -f1)
L_FCRP=$(grep -n "fn client_from_contiguous_raw_parts_nonzero" "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" | head -n1 | cut -d: -f1)
L_DR_REM=$(grep -n "fn client_exercise_drain_drop_wrappers" "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" | head -n1 | cut -d: -f1)
L_DR_GD=$(grep -n "fn client_exercise_drop_guard_wrappers" "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" | head -n1 | cut -d: -f1)
L_DROP=$(grep -n "fn client_drop_wrappers" "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" | head -n1 | cut -d: -f1)
expect_pass "positive-control: client_wrapped_generic" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_WRAP"
expect_pass "positive-control: client_zst_generic" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_ZST"
expect_pass "positive-control: client_zst_unit" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_UNIT"
expect_pass "positive-control: client_from_contiguous_raw_parts_nonzero" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_FCRP"
expect_pass "positive-control: client_exercise_drain_drop_wrappers" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_DR_REM"
expect_pass "positive-control: client_exercise_drop_guard_wrappers" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_DR_GD"
expect_pass "positive-control: client_drop_wrappers" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_DROP"

# 1. UB Mutant 1: off-by-one wrap in wrap_add (modeled usize_wrapping_add -> substantive proof + RC1 failure)
restore_base
python3 - "$STAGE/verified/collections/vec_deque/mod.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
old = "let res = wrap_index(usize_wrapping_add__VeriFast_wrapper(idx.as_index(), addend), unsafe { &*(self as *const Self) }.capacity());"
new = "let res = wrap_index(usize_wrapping_add__VeriFast_wrapper(idx.as_index(), usize_wrapping_add__VeriFast_wrapper(addend, 1)), unsafe { &*(self as *const Self) }.capacity());"
assert s.count(old) == 1
p.write_text(s.replace(old, new, 1))
PY
L=$(grep -n "fn wrap_add(" "$STAGE/verified/collections/vec_deque/mod.rs" | head -n1 | cut -d: -f1)
expect_vf_fail "ub1-verifast: off-by-one wrap_add" run_vf_focus "$STAGE/verified/collections/vec_deque/mod.rs" "$L"
expect_rc_fail "ub1-rc1: off-by-one wrap_add" run_rc1

# 2. UB Mutant 2: wrong copy length in copy_slice (src.len() + 1 -> substantive proof + RC1 failure)
restore_base
python3 - "$STAGE/verified/collections/vec_deque/mod.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
old = "ptr::copy_nonoverlapping(src.as_ptr(), self.ptr().add(dst.as_index()), src.len());"
new = "ptr::copy_nonoverlapping(src.as_ptr(), self.ptr().add(dst.as_index()), src.len() + 1);"
assert s.count(old) == 1
p.write_text(s.replace(old, new, 1))
PY
L=$(grep -n "unsafe fn copy_slice(" "$STAGE/verified/collections/vec_deque/mod.rs" | head -n1 | cut -d: -f1)
expect_vf_fail "ub2-verifast: wrong copy_slice len" run_vf_focus "$STAGE/verified/collections/vec_deque/mod.rs" "$L"
expect_rc_fail "ub2-rc1: wrong copy_slice len" run_rc1

# 3. UB Mutant 3: missing capacity check in push_back_mut (must fail both VeriFast and RC1)
restore_base
python3 - "$STAGE/verified/collections/vec_deque/mod.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
idx = s.index("pub fn push_back_mut<")
pos = s.index("self.grow();", idx)
p.write_text(s[:pos] + "/* mutated: missing grow */" + s[pos + len("self.grow();"):])
PY
L=$(grep -n "pub fn push_back_mut<" "$STAGE/verified/collections/vec_deque/mod.rs" | head -n1 | cut -d: -f1)
expect_vf_fail "ub3-verifast: missing grow in push_back_mut" run_vf_focus "$STAGE/verified/collections/vec_deque/mod.rs" "$L"
expect_rc_fail "ub3-rc1: missing grow in push_back_mut" run_rc1

# 4. UB Mutant 4: wrong len update in drain_drop_finish_tail__VeriFast_wrapper (new_len + 1 -> substantive proof + RC1 failure)
restore_base
python3 - "$STAGE/verified/collections/vec_deque/drain.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
idx = s.index("unsafe fn drain_drop_finish_tail__VeriFast_wrapper")
pos = s.index("source_deque.len = new_len;", idx)
p.write_text(s[:pos] + "source_deque.len = new_len + 1;" + s[pos + len("source_deque.len = new_len;"):])
PY
L=$(grep -n "unsafe fn drain_drop_finish_tail__VeriFast_wrapper" "$STAGE/verified/collections/vec_deque/drain.rs" | head -n1 | cut -d: -f1)
expect_vf_fail "ub4-verifast: wrong len in drain_drop_finish_tail" run_vf_focus "$STAGE/verified/collections/vec_deque/drain.rs" "$L"
expect_rc_fail "ub4-rc1: wrong len in drain_drop_finish_tail" run_rc1

# 4b. UB Mutant 5: double-drop in VecDeque::truncate (dropping drop_back twice)
restore_base
python3 - "$STAGE/verified/collections/vec_deque/mod.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
idx = s.index("pub fn truncate(&mut self, len: usize)")
old = "ptr::drop_in_place(drop_back);"
pos = s.index(old, idx)
p.write_text(s[:pos] + old + "\n                    " + old + s[pos + len(old):])
PY
L=$(grep -n "pub fn truncate(&mut self, len: usize)" "$STAGE/verified/collections/vec_deque/mod.rs" | head -n1 | cut -d: -f1)
expect_vf_fail "ub5-verifast: double-drop in truncate" run_vf_focus "$STAGE/verified/collections/vec_deque/mod.rs" "$L"
expect_rc_fail "ub5-rc1: double-drop in truncate" run_rc1

# 4c. UB Mutant 6: use-after-drop in VecDeque::truncate (stale self.len = cur_len leaves dropped tail live)
restore_base
python3 - "$STAGE/verified/collections/vec_deque/mod.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
idx = s.index("pub fn truncate(&mut self, len: usize)")
old = "self.len = len;"
pos = s.index(old, idx)
p.write_text(s[:pos] + "self.len = cur_len;" + s[pos + len(old):])
PY
L=$(grep -n "pub fn truncate(&mut self, len: usize)" "$STAGE/verified/collections/vec_deque/mod.rs" | head -n1 | cut -d: -f1)
expect_vf_fail "ub6-verifast: use-after-drop stale self.len in truncate" run_vf_focus "$STAGE/verified/collections/vec_deque/mod.rs" "$L"
expect_rc_fail "ub6-rc1: use-after-drop stale self.len in truncate" run_rc1

# 4d. UB Mutant 7: double-drop in Dropper::drop body (dropper_drop_body__VeriFast_wrapper)
restore_base
python3 - "$STAGE/verified/collections/vec_deque/mod.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
idx = s.index("unsafe fn dropper_drop_body__VeriFast_wrapper")
old = "ptr::drop_in_place(s);"
pos = s.index(old, idx)
p.write_text(s[:pos] + old + "\n        " + old + s[pos + len(old):])
PY
L=$(grep -n "unsafe fn dropper_drop_body__VeriFast_wrapper" "$STAGE/verified/collections/vec_deque/mod.rs" | head -n1 | cut -d: -f1)
expect_vf_fail "ub7-verifast: double-drop in dropper_drop_body" run_vf_focus "$STAGE/verified/collections/vec_deque/mod.rs" "$L"
expect_rc_fail "ub7-rc1: double-drop in dropper_drop_body" run_rc1

# 4e. UB Mutant 8: double-drop in drop_with_dropper__VeriFast_wrapper (VecDeque::drop & truncate front slice)
restore_base
python3 - "$STAGE/verified/collections/vec_deque/mod.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
idx = s.index("unsafe fn drop_with_dropper__VeriFast_wrapper")
old = "ptr::drop_in_place(front);"
pos = s.index(old, idx)
p.write_text(s[:pos] + old + "\n        " + old + s[pos + len(old):])
PY
L=$(grep -n "unsafe fn drop_with_dropper__VeriFast_wrapper" "$STAGE/verified/collections/vec_deque/mod.rs" | head -n1 | cut -d: -f1)
expect_vf_fail "ub8-verifast: double-drop in drop_with_dropper" run_vf_focus "$STAGE/verified/collections/vec_deque/mod.rs" "$L"
expect_rc_fail "ub8-rc1: double-drop in drop_with_dropper" run_rc1

# 4f. UB Mutant 9: double-drop directly in VecDeque::drop (duplicate drop_with_dropper__VeriFast_wrapper call)
restore_base
python3 - "$STAGE/verified/collections/vec_deque/mod.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
idx = s.index("unsafe impl<#[may_dangle] T, A: Allocator> Drop for VecDeque<T, A>")
old = """                //@ close exists::<lifetime_t>(aid.lft);
                //@ close exists::<real>(q_all/2);
                drop_with_dropper__VeriFast_wrapper/*@::<T, 's>@*/(front, back);"""
pos = s.index(old, idx)
p.write_text(s[:pos] + old + "\n" + old + s[pos + len(old):])
PY
L=$(grep -n -A 2 "unsafe impl<.*Drop for VecDeque" "$STAGE/verified/collections/vec_deque/mod.rs" | grep "fn drop(" | head -n1 | cut -d- -f1)
expect_vf_fail "ub9-verifast: double-drop in VecDeque::drop" run_vf_focus "$STAGE/verified/collections/vec_deque/mod.rs" "$L"
expect_rc_fail "ub9-rc1: double-drop in VecDeque::drop" run_rc1

# 4g. UB Mutant 10: double-drop in Drain::drop body (drain_drop_rem__VeriFast_wrapper)
restore_base
python3 - "$STAGE/verified/collections/vec_deque/drain.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
idx = s.index("pub(super) unsafe fn drain_drop_rem__VeriFast_wrapper")
old = "unsafe { ptr::drop_in_place(front) };"
pos = s.index(old, idx)
p.write_text(s[:pos] + old + "\n        " + old + s[pos + len(old):])
PY
L=$(grep -n "pub(super) unsafe fn drain_drop_rem__VeriFast_wrapper" "$STAGE/verified/collections/vec_deque/drain.rs" | head -n1 | cut -d: -f1)
expect_vf_fail "ub10-verifast: double-drop in drain_drop_rem" run_vf_focus "$STAGE/verified/collections/vec_deque/drain.rs" "$L"
expect_rc_fail "ub10-rc1: double-drop in drain_drop_rem" run_rc1

# 4h. UB Mutant 11: double-drop in Drain DropGuard::drop body (drain_drop_guard_rem__VeriFast_wrapper)
restore_base
python3 - "$STAGE/verified/collections/vec_deque/drain.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
idx = s.index("pub(super) unsafe fn drain_drop_guard_rem__VeriFast_wrapper")
old = "ptr::drop_in_place(back);"
pos = s.index(old, idx)
p.write_text(s[:pos] + old + "\n        " + old + s[pos + len(old):])
PY
L=$(grep -n "pub(super) unsafe fn drain_drop_guard_rem__VeriFast_wrapper" "$STAGE/verified/collections/vec_deque/drain.rs" | head -n1 | cut -d: -f1)
expect_vf_fail "ub11-verifast: double-drop in drain_drop_guard_rem" run_vf_focus "$STAGE/verified/collections/vec_deque/drain.rs" "$L"
expect_rc_fail "ub11-rc1: double-drop in drain_drop_guard_rem" run_rc1

# 4i. UB Mutant 12: invalid self.len inflation in VecDeque::retain_mut (exposes uninitialized slot; control with self.len = len passes)
restore_base
python3 - "$STAGE/verified/collections/vec_deque/mod.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
idx = s.index("pub fn retain_mut<F>(&mut self, mut f: F)")
old = "let len = self.len;"
pos = s.index(old, idx)
p.write_text(s[:pos] + "let len = self.len;\n        if len < usize::MAX { self.len = len + 1; }" + s[pos + len(old):])
PY
L=$(grep -n "pub fn retain_mut<F>(&mut self, mut f: F)" "$STAGE/verified/collections/vec_deque/mod.rs" | head -n1 | cut -d: -f1)
expect_vf_fail "ub12-verifast: uninitialized-slot len inflation in retain_mut" run_vf_focus "$STAGE/verified/collections/vec_deque/mod.rs" "$L"
expect_rc_fail "ub12-rc1: uninitialized-slot len inflation in retain_mut" run_rc1

# 5. Vacuity Mutant 1: req false on VecDeque::push_back must fail in client_wrapped_generic
restore_base
attach_client
python3 - "$STAGE/verified/collections/vec_deque/mod.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
idx = s.index("pub fn push_back(&mut self, value: T)")
pos = s.index("req thread_token(?t)", idx)
p.write_text(s[:pos] + "req false &*& thread_token(?t)" + s[pos + len("req thread_token(?t)"):])
PY
expect_vf_fail "vacuity1: req false on push_back fails client_wrapped_generic" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_WRAP"

# 6. Vacuity Mutant 2: VecDeque_own := false must fail in client_wrapped_generic
restore_base
attach_client
python3 - "$STAGE/verified/collections/vec_deque/mod.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
old = """pred<T, A> <collections::vec_deque::VecDeque<T, A>>.own(t, v) =
    VecDeque_(t, v, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*&
    ring_buf(alloc_id.lft, t, ptr, cap, head, len, ?elems);"""
new = """pred<T, A> <collections::vec_deque::VecDeque<T, A>>.own(t, v) =
    false;"""
assert s.count(old) == 1
p.write_text(s.replace(old, new, 1))
PY
expect_vf_fail "vacuity2: VecDeque_own := false fails client_wrapped_generic" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_WRAP"

# 7. Vacuity Mutant 3: req false on unsafe push_unchecked must fail in client_unsafe_contracts
restore_base
attach_client
python3 - "$STAGE/verified/collections/vec_deque/mod.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
idx = s.index("unsafe fn push_unchecked(&mut self, element: T)")
pos = s.index("req *self |-> ?self_", idx)
p.write_text(s[:pos] + "req false &*& *self |-> ?self_" + s[pos + len("req *self |-> ?self_"):])
PY
expect_vf_fail "vacuity3: req false on push_unchecked fails client_unsafe_contracts" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_UNSAFE"

# 8. Vacuity Mutant 4: req false on from_contiguous_raw_parts_in fails cap > 0 client
restore_base
attach_client
python3 - "$STAGE/verified/collections/vec_deque/mod.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
idx = s.index("pub(crate) unsafe fn from_contiguous_raw_parts_in(")
pos = s.index("req std::alloc::Allocator(", idx)
p.write_text(s[:pos] + "req false &*& std::alloc::Allocator(" + s[pos + len("req std::alloc::Allocator("):])
PY
expect_vf_fail "vacuity4: req false on from_contiguous_raw_parts_in fails cap > 0 client" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_FCRP"

# 8b. Vacuity Mutants 5-10: req false &*& on all 6 RC1-inlined Drop body wrappers must fail in client_nonvacuity.rs!
for vspec in \
  "drain.rs|pub(super) unsafe fn drain_drop_rem__VeriFast_wrapper|req thread_token(?t)|$L_DR_REM" \
  "drain.rs|pub(super) unsafe fn drain_drop_guard_rem__VeriFast_wrapper|req thread_token(?t)|$L_DR_GD" \
  "drain.rs|pub(super) unsafe fn drain_drop_guard_zst__VeriFast_wrapper|req std::mem::size_of::<T>() == 0|$L_DR_GD" \
  "drain.rs|pub(super) unsafe fn join_head_and_tail_wrapping__VeriFast_wrapper|req exists::<std::alloc::alloc_id_t>(?alloc_id)|$L_DR_GD" \
  "drain.rs|pub(super) unsafe fn drain_drop_finish_tail__VeriFast_wrapper|req thread_token(?t)|$L_DR_GD" \
  "mod.rs|unsafe fn dropper_drop_body__VeriFast_wrapper|req thread_token(?t)|$L_DROP"; do
  IFS='|' read -r rel_file fn_sig req_anchor client_line <<< "$vspec"
  restore_base
  attach_client
  python3 - "$STAGE/verified/collections/vec_deque/$rel_file" "$fn_sig" "$req_anchor" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
fn_sig, req_anchor = sys.argv[2], sys.argv[3]
s = p.read_text()
idx = s.index(fn_sig)
pos = s.index(req_anchor, idx)
p.write_text(s[:pos] + "req false &*& " + req_anchor[4:] + s[pos + len(req_anchor):])
PY
  expect_vf_fail "vacuity-drop-wrapper: req false on $fn_sig fails client" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$client_line"
done

# 9. Consistency check 1: assert false inside generic target push_back must fail
restore_base
python3 - "$STAGE/verified/collections/vec_deque/mod.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
idx = s.index("pub fn push_back(&mut self, value: T)")
pos = s.index("//@ let k0 = begin_lifetime();", idx)
p.write_text(s[:pos] + "//@ assert false;\n        //@ let k0 = begin_lifetime();" + s[pos + len("//@ let k0 = begin_lifetime();"):])
PY
L=$(grep -n "pub fn push_back(&mut self, value: T)" "$STAGE/verified/collections/vec_deque/mod.rs" | head -n1 | cut -d: -f1)
expect_vf_fail "consistency1: assert false in generic target push_back" run_vf_focus "$STAGE/verified/collections/vec_deque/mod.rs" "$L"

# 10. Consistency check 2: assert false inside client_wrapped_generic must fail
restore_base
attach_client
python3 - "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
idx = s.index("pub(crate) fn client_wrapped_generic")
pos = s.index("dq.truncate(1);", idx)
p.write_text(s[:pos] + "//@ assert false;\n    dq.truncate(1);" + s[pos + len("dq.truncate(1);"):])
PY
expect_vf_fail "consistency2: assert false in client_wrapped_generic" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_WRAP"

# 11. Planted assert-false checks on all 6 RC1-inlined Drop body wrappers (confirm nonzero checked bodies!)
for spec in \
  "drain.rs|pub(super) unsafe fn drain_drop_rem__VeriFast_wrapper|//@ open_points_to(d);" \
  "drain.rs|pub(super) unsafe fn drain_drop_guard_rem__VeriFast_wrapper|let (front, back) = d.as_slices" \
  "drain.rs|pub(super) unsafe fn drain_drop_guard_zst__VeriFast_wrapper|//@ open Drain_slot::<T, A>" \
  "drain.rs|pub(super) unsafe fn join_head_and_tail_wrapping__VeriFast_wrapper|//@ let head0 = vd0.head.0;" \
  "drain.rs|pub(super) unsafe fn drain_drop_finish_tail__VeriFast_wrapper|if new_len == 0 {" \
  "mod.rs|unsafe fn dropper_drop_body__VeriFast_wrapper|//@ open_full_borrow("; do
  IFS='|' read -r rel_file fn_sig anchor <<< "$spec"
  restore_base
  python3 - "$STAGE/verified/collections/vec_deque/$rel_file" "$fn_sig" "$anchor" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
fn_sig, anchor = sys.argv[2], sys.argv[3]
s = p.read_text()
idx = s.index(fn_sig)
pos = s.index(anchor, idx)
p.write_text(s[:pos] + "//@ assert false;\n    " + s[pos:])
PY
  L=$(grep -n "$fn_sig" "$STAGE/verified/collections/vec_deque/$rel_file" | head -n1 | cut -d: -f1)
  expect_vf_fail "planted-assert-false: $fn_sig" run_vf_focus "$STAGE/verified/collections/vec_deque/$rel_file" "$L"
done

# 12. ZST consistency check 1: assert size_of::<T>() > 0 in generic target push_back must fail
restore_base
python3 - "$STAGE/verified/collections/vec_deque/mod.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
idx = s.index("pub fn push_back(&mut self, value: T)")
pos = s.index("//@ let k0 = begin_lifetime();", idx)
p.write_text(s[:pos] + "//@ assert std::mem::size_of::<T>() > 0;\n        //@ let k0 = begin_lifetime();" + s[pos + len("//@ let k0 = begin_lifetime();"):])
PY
L=$(grep -n "pub fn push_back(&mut self, value: T)" "$STAGE/verified/collections/vec_deque/mod.rs" | head -n1 | cut -d: -f1)
expect_vf_fail "zst-consistency1: size_of::<T>() > 0 in generic target push_back" run_vf_focus "$STAGE/verified/collections/vec_deque/mod.rs" "$L"

# 13. ZST consistency check 2: assert size_of::<T>() > 0 in generic client_wrapped_generic must fail
restore_base
attach_client
python3 - "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
idx = s.index("pub(crate) fn client_wrapped_generic")
pos = s.index("dq.truncate(1);", idx)
p.write_text(s[:pos] + "//@ assert std::mem::size_of::<T>() > 0;\n    dq.truncate(1);" + s[pos + len("dq.truncate(1);"):])
PY
expect_vf_fail "zst-consistency2: size_of::<T>() > 0 in generic client_wrapped_generic" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_WRAP"

# 14. ZST consistency check 3: opening ring_buf + raw_vec::buf_mem right after VecDeque::new_in
# for generic ZST (size_of::<T>() == 0) MUST NOT derive false!
restore_base
attach_client
python3 - "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
idx = s.index("pub(crate) fn client_zst_generic")
anchor = "let mut dq: VecDeque<T, A> = VecDeque::new_in(alloc1);"
pos = s.index(anchor, idx) + len(anchor)
inject = """
        //@ open ring_buf(_, _, _, _, _, _, _);
        //@ open raw_vec::buf_mem::<T>(_, _, _, _);
        //@ assert false;"""
p.write_text(s[:pos] + inject + s[pos:])
PY
expect_vf_fail "zst-consistency3: opening ring_buf + buf_mem after new_in for generic ZST cannot prove false" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_ZST"

# 15. ZST consistency check 4: assert false inside the size_of::<T>() == 0 branch of client_zst_generic
# AFTER pushing 4 ZST elements and exercising append/split_off/retain_mut/make_contiguous must fail!
restore_base
attach_client
python3 - "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
idx = s.index("pub(crate) fn client_zst_generic")
pos = s.index("dq.truncate(0);", idx)
p.write_text(s[:pos] + "//@ assert false;\n        dq.truncate(0);" + s[pos + len("dq.truncate(0);"):])
PY
expect_vf_fail "zst-consistency4: assert false after ZST ops in size_of::<T>() == 0 branch" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_ZST"

# 16. ZST consistency check 5: assert size_of::<T>() > 0 inside the size_of::<T>() == 0 branch must fail
restore_base
attach_client
python3 - "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
idx = s.index("pub(crate) fn client_zst_generic")
pos = s.index("dq.truncate(0);", idx)
p.write_text(s[:pos] + "//@ assert std::mem::size_of::<T>() > 0;\n        dq.truncate(0);" + s[pos + len("dq.truncate(0);"):])
PY
expect_vf_fail "zst-consistency5: size_of::<T>() > 0 in size_of::<T>() == 0 branch" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_ZST"

echo "ALL NEGATIVE, NON-VACUITY, CONSISTENCY, DROP-BODY, AND ZST-SOUNDNESS CHECKS PASSED!"
