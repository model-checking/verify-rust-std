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
    "$STAGE/verified/lib.rs" > /dev/null 2>&1
}

run_rc1() {
  refinement-checker \
    --rustc-args "--edition 2024 --extern safety=$SAFETY_LIB" \
    "$STAGE/with-directives/lib.rs" "$STAGE/verified/lib.rs" > /dev/null 2>&1
}

expect_pass() {
  local label="$1"
  shift
  if "$@"; then
    echo "PASS (expected pass): $label"
  else
    echo "FAIL (expected pass, got failure): $label"
    exit 1
  fi
}

expect_fail() {
  local label="$1"
  shift
  if "$@"; then
    echo "FAIL (expected failure, got pass!): $label"
    exit 1
  else
    echo "PASS (expected failure caught): $label"
  fi
}

# 0. Positive control: unmodified clients pass
restore_base
attach_client
L_WRAP=$(grep -n "fn client_wrapped_generic" "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" | head -n1 | cut -d: -f1)
L_ZST=$(grep -n "fn client_zst_generic" "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" | head -n1 | cut -d: -f1)
L_UNIT=$(grep -n "fn client_zst_unit" "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" | head -n1 | cut -d: -f1)
L_UNSAFE=$(grep -n "fn client_unsafe_contracts" "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" | head -n1 | cut -d: -f1)
expect_pass "positive-control: client_wrapped_generic" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_WRAP"
expect_pass "positive-control: client_zst_generic" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_ZST"
expect_pass "positive-control: client_zst_unit" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_UNIT"

# 1. UB Mutant 1: off-by-one wrap in wrap_add (must fail both VeriFast and refinement-checker)
restore_base
python3 - "$STAGE/verified/collections/vec_deque/mod.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
old = "let res = wrap_index(usize_wrapping_add__VeriFast_wrapper(idx.as_index(), addend), unsafe { &*(self as *const Self) }.capacity());"
new = "let res = wrap_index(usize_wrapping_add__VeriFast_wrapper(idx.as_index(), addend.wrapping_add(1)), unsafe { &*(self as *const Self) }.capacity());"
assert s.count(old) == 1
p.write_text(s.replace(old, new, 1))
PY
L=$(grep -n "fn wrap_add(" "$STAGE/verified/collections/vec_deque/mod.rs" | head -n1 | cut -d: -f1)
expect_fail "ub1-verifast: off-by-one wrap_add" run_vf_focus "$STAGE/verified/collections/vec_deque/mod.rs" "$L"
expect_fail "ub1-rc1: off-by-one wrap_add" run_rc1

# 2. UB Mutant 2: wrong copy length in copy_slice (must fail both VeriFast and refinement-checker)
restore_base
python3 - "$STAGE/verified/collections/vec_deque/mod.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
old = "ptr::copy_nonoverlapping(src.as_ptr(), self.ptr().add(dst.as_index()), src.len());"
new = "ptr::copy_nonoverlapping(src.as_ptr(), self.ptr().add(dst.as_index()), src.len().wrapping_add(1));"
assert s.count(old) == 1
p.write_text(s.replace(old, new, 1))
PY
L=$(grep -n "unsafe fn copy_slice(" "$STAGE/verified/collections/vec_deque/mod.rs" | head -n1 | cut -d: -f1)
expect_fail "ub2-verifast: wrong copy_slice len" run_vf_focus "$STAGE/verified/collections/vec_deque/mod.rs" "$L"
expect_fail "ub2-rc1: wrong copy_slice len" run_rc1

# 3. UB Mutant 3: missing capacity check in push_back_mut (must fail both VeriFast and refinement-checker)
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
expect_fail "ub3-verifast: missing grow in push_back_mut" run_vf_focus "$STAGE/verified/collections/vec_deque/mod.rs" "$L"
expect_fail "ub3-rc1: missing grow in push_back_mut" run_rc1

# 4. UB Mutant 4: wrong len update in drain_drop_finish_tail__VeriFast_wrapper
restore_base
python3 - "$STAGE/verified/collections/vec_deque/drain.rs" << 'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text()
idx = s.index("unsafe fn drain_drop_finish_tail__VeriFast_wrapper")
pos = s.index("source_deque.len = new_len;", idx)
p.write_text(s[:pos] + "source_deque.len = new_len.wrapping_add(1);" + s[pos + len("source_deque.len = new_len;"):])
PY
L=$(grep -n "unsafe fn drain_drop_finish_tail__VeriFast_wrapper" "$STAGE/verified/collections/vec_deque/drain.rs" | head -n1 | cut -d: -f1)
expect_fail "ub4-verifast: wrong len in drain_drop_finish_tail" run_vf_focus "$STAGE/verified/collections/vec_deque/drain.rs" "$L"
expect_fail "ub4-rc1: wrong len in drain_drop_finish_tail" run_rc1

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
expect_fail "vacuity1: req false on push_back fails client_wrapped_generic" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_WRAP"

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
expect_fail "vacuity2: VecDeque_own := false fails client_wrapped_generic" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_WRAP"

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
expect_fail "vacuity3: req false on push_unchecked fails client_unsafe_contracts" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_UNSAFE"

# 8. Consistency check 1: assert false inside generic target push_back must fail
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
expect_fail "consistency1: assert false in generic target push_back" run_vf_focus "$STAGE/verified/collections/vec_deque/mod.rs" "$L"

# 9. Consistency check 2: assert false inside client_wrapped_generic must fail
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
expect_fail "consistency2: assert false in client_wrapped_generic" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_WRAP"

# 10. ZST consistency check 1: assert size_of::<T>() > 0 in generic target push_back must fail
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
expect_fail "zst-consistency1: size_of::<T>() > 0 in generic target push_back" run_vf_focus "$STAGE/verified/collections/vec_deque/mod.rs" "$L"

# 11. ZST consistency check 2: assert size_of::<T>() > 0 in generic client_wrapped_generic must fail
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
expect_fail "zst-consistency2: size_of::<T>() > 0 in generic client_wrapped_generic" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_WRAP"

# 12. ZST consistency check 3: assert false inside the size_of::<T>() == 0 branch of client_zst_generic
# AFTER pushing 4 ZST elements and exercising append/split_off/retain_mut/make_contiguous must fail!
# (Catches any ZST unsoundness where pushing multiple ZSTs could derive false from duplicate permissions.)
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
expect_fail "zst-consistency3: assert false after ZST ops in size_of::<T>() == 0 branch" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_ZST"

# 13. ZST consistency check 4: assert size_of::<T>() > 0 inside the size_of::<T>() == 0 branch must fail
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
expect_fail "zst-consistency4: size_of::<T>() > 0 in size_of::<T>() == 0 branch" run_vf_focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" "$L_ZST"

echo "ALL NEGATIVE, NON-VACUITY, CONSISTENCY, AND ZST-SOUNDNESS CHECKS PASSED!"
