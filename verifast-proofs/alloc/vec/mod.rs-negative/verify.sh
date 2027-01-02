set -e -x

export VFVERSION=26.10

. ../../../setup-verifast-home
if ! rustup toolchain list | grep -q '^nightly-2026-09-25'; then
  rustup toolchain install nightly-2026-09-25
fi

STAGE="$(mktemp -d)"
trap 'rm -rf "$STAGE"' EXIT

if [[ "$(uname)" == "Darwin" ]]; then
  SO_EXT="dylib"
else
  SO_EXT="so"
fi

rustc +nightly-2026-09-25 --edition 2021 --crate-type proc-macro --crate-name safety \
  -o "$STAGE/libsafety.$SO_EXT" ../mod.rs/safety_stub.rs

ALLOC_SRC="../../../../library/alloc/src"
VF_ORIG="$VERIFAST_HOME/tests/rust/safe_abstraction/vec/original"

stage_tree() {
  local dst="$1"
  mkdir -p "$dst/boxed" "$dst/collections/vec_deque" "$dst/raw_vec" "$dst/vec"
  cp ../mod.rs/lib.rs "$dst/lib.rs"
  for f in alloc.rs borrow.rs boxed.rs fmt.rs intrinsics.rs macros.rs panicking.rs slice.rs str.rs string.rs; do
    sed 's/CURRENT_RUSTC_VERSION/1.100.0/g' "$VF_ORIG/$f" > "$dst/$f"
  done
  for f in "$VF_ORIG/boxed/"*.rs; do
    sed 's/CURRENT_RUSTC_VERSION/1.100.0/g' "$f" > "$dst/boxed/$(basename "$f")"
  done
  sed 's/CURRENT_RUSTC_VERSION/1.100.0/g' "$VF_ORIG/collections/mod.rs" > "$dst/collections/mod.rs"
  for f in "$VF_ORIG/collections/vec_deque/"*.rs; do
    sed 's/CURRENT_RUSTC_VERSION/1.100.0/g' "$f" > "$dst/collections/vec_deque/$(basename "$f")"
  done
  cp "$ALLOC_SRC/raw_vec/mod.rs" "$dst/raw_vec/mod.rs"
  for f in "$ALLOC_SRC/vec/"*.rs; do
    base="$(basename "$f")"
    case "$base" in
      verify*.rs) ;;
      *) cp "$f" "$dst/vec/$base" ;;
    esac
  done
}

stage_tree "$STAGE/original"
cp ../mod.rs/original/vec_mod.rs "$STAGE/original/vec/mod.rs"
cp ../mod.rs/original/spec_extend_with.rs "$STAGE/original/vec/spec_extend_with.rs"
cp ../mod.rs/original/set_len_on_drop.rs "$STAGE/original/vec/set_len_on_drop.rs"

cp -a "$STAGE/original" "$STAGE/with-directives"
cp ../../raw_vec/mod.rs/with-directives/raw_vec.rs "$STAGE/with-directives/raw_vec/mod.rs"
cp ../mod.rs/with-directives/spec_extend_with.rs "$STAGE/with-directives/vec/spec_extend_with.rs"

cp -a "$STAGE/with-directives" "$STAGE/verified_base"
cp ../mod.rs/verified/raw_vec_mod.rs "$STAGE/verified_base/raw_vec/mod.rs"
cp ../mod.rs/verified/vec_mod.rs "$STAGE/verified_base/vec/mod.rs"
cp ../mod.rs/verified/spec_extend_with.rs "$STAGE/verified_base/vec/spec_extend_with.rs"
cp ../mod.rs/verified/set_len_on_drop.rs "$STAGE/verified_base/vec/set_len_on_drop.rs"

RUSTC_ARGS="--crate-name alloc --edition 2024 --extern safety=$STAGE/libsafety.$SO_EXT"

assert_vf_nonzero() {
  local log="$1"
  local label="$2"
  local min_stmts="$3"
  python3 - "$log" "$label" "$min_stmts" << 'PY'
import re, sys
txt = open(sys.argv[1]).read()
label, min_stmts = sys.argv[2], int(sys.argv[3])
m = re.search(r"0 errors found \((\d+) statements verified\)", txt)
assert m, f"[{label}] Missing '0 errors found (<N> statements verified)' in {sys.argv[1]}"
n = int(m.group(1))
assert n >= min_stmts and n > 0, f"[{label}] Verified statement count {n} < required minimum {min_stmts}"
print(n)
PY
}

run_ctrl_vf() {
  local log="$1"
  local label="$2"
  local min_stmts="$3"
  shift 3
  local rc=0
  verifast "$@" > "$log" 2>&1 || rc=$?
  if [[ "$rc" -ne 0 ]]; then
    cat "$log" >&2
    echo "[mod.rs-negative/verify.sh] ERROR: positive control verifast '$label' failed (exit $rc)" >&2
    return "$rc"
  fi
  if ! assert_vf_nonzero "$log" "$label" "$min_stmts"; then
    cat "$log" >&2
    return 1
  fi
}

run_ctrl_rc() {
  local log="$1"
  local label="$2"
  shift 2
  local rc=0
  refinement-checker "$@" > "$log" 2>&1 || rc=$?
  if [[ "$rc" -ne 0 ]]; then
    cat "$log" >&2
    echo "[mod.rs-negative/verify.sh] ERROR: positive control refinement-checker '$label' failed (exit $rc)" >&2
    return "$rc"
  fi
}

# ---- Positive Control: Unmutated staged crate, non-vacuity client & companion MUST PASS ----
CTRL_BASE_STMTS="$(run_ctrl_vf "$STAGE/vf_ctrl.log" "verified_base" 2000 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/verified_base/lib.rs")"
run_ctrl_rc "$STAGE/rc_ctrl.log" "verified_base" --rustc-args "$RUSTC_ARGS" "$STAGE/with-directives/lib.rs" "$STAGE/verified_base/lib.rs"

cp -a "$STAGE/verified_base" "$STAGE/client_base"
cp ../mod.rs/non_vacuity_client.rs "$STAGE/client_base/vec/non_vacuity_client.rs"
python3 - "$STAGE/client_base/vec/mod.rs" "$STAGE/client_base/vec/spec_extend_with.rs" ../mod.rs/non_vacuity_client_spec_extend_with.rs << 'PY'
import sys
vec_mod, spec_ew, client_sew = sys.argv[1:4]
with open(vec_mod, "a") as f:
    f.write("\nmod non_vacuity_client;\n")
txt = open(spec_ew).read()
marker = "\nimpl<T: TrivialClone, A: Allocator> SpecExtendWith<T> for Vec<T, A> {"
assert marker in txt
open(spec_ew, "w").write(txt[: txt.index(marker)] + "\n" + open(client_sew).read())
PY
CTRL_CLIENT_STMTS="$(run_ctrl_vf "$STAGE/vf_ctrl_client.log" "client_base" "$((CTRL_BASE_STMTS + 1))" -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/client_base/lib.rs")"

cp -a "$STAGE/verified_base" "$STAGE/verified_trivial_base"
cp ../mod.rs/verified/spec_extend_with_trivial.rs "$STAGE/verified_trivial_base/vec/spec_extend_with.rs"
CTRL_TRIV_STMTS="$(run_ctrl_vf "$STAGE/vf_ctrl_triv.log" "verified_trivial_base" 2000 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/verified_trivial_base/lib.rs")"
run_ctrl_rc "$STAGE/rc_ctrl_triv.log" "verified_trivial_base" --rustc-args "$RUSTC_ARGS" "$STAGE/with-directives/lib.rs" "$STAGE/verified_trivial_base/lib.rs"

cp -a "$STAGE/verified_trivial_base" "$STAGE/client_trivial_base"
python3 - "$STAGE/client_trivial_base/vec/spec_extend_with.rs" ../mod.rs/non_vacuity_client_trivial_spec_extend_with.rs << 'PY'
import sys
spec_ew, client_triv = sys.argv[1:3]
with open(spec_ew, "a") as f:
    f.write("\n" + open(client_triv).read())
PY
CTRL_CLIENT_TRIV_STMTS="$(run_ctrl_vf "$STAGE/vf_ctrl_client_triv.log" "client_trivial_base" "$((CTRL_TRIV_STMTS + 1))" -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/client_trivial_base/lib.rs")"

CTRL_SLOD_STMTS="$(run_ctrl_vf "$STAGE/vf_ctrl_slod.log" "set_len_on_drop_proof" 100 -rustc_args "--edition 2024" -ignore_unwind_paths ../mod.rs/set_len_on_drop_proof.rs)"
echo "POSITIVE CONTROL (verified_base=$CTRL_BASE_STMTS, client_base=$CTRL_CLIENT_STMTS, verified_trivial_base=$CTRL_TRIV_STMTS, client_trivial_base=$CTRL_CLIENT_TRIV_STMTS, set_len_on_drop_proof=$CTRL_SLOD_STMTS): OK"

# ---- Negative Test 1: 1-line OOB UB mutant in Vec::extend_desugared ----
cp -a "$STAGE/verified_base" "$STAGE/mut_extend_desugared"
python3 - "$STAGE/mut_extend_desugared/vec/mod.rs" << 'PY'
import sys
p = sys.argv[1]
txt = open(p).read()
anchor = "fn extend_desugared"
old = "let dst = base_ptr.add(len);"
new = "let dst = base_ptr.add(len + 1);"
pos = txt.index(anchor)
idx = txt.index(old, pos)
txt = txt[:idx] + new + txt[idx + len(old):]
open(p, "w").write(txt)
PY

if verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/mut_extend_desugared/lib.rs" > "$STAGE/vf1.log" 2>&1; then
  cat "$STAGE/vf1.log"
  echo "ERROR: extend_desugared UB mutant unexpectedly PASSED VeriFast!"
  exit 1
fi
cat "$STAGE/vf1.log"
if ! grep -qE "No matching heap chunks:.*ptr_add_\(base_ptr, \(len0 \+ 1\)" "$STAGE/vf1.log"; then
  echo "ERROR: extend_desugared UB mutant failed VeriFast for an unexpected reason!"
  exit 1
fi
if refinement-checker --rustc-args "$RUSTC_ARGS" "$STAGE/with-directives/lib.rs" "$STAGE/mut_extend_desugared/lib.rs" > "$STAGE/rc1.log" 2>&1; then
  cat "$STAGE/rc1.log"
  echo "ERROR: extend_desugared UB mutant unexpectedly PASSED refinement-checker!"
  exit 1
fi
cat "$STAGE/rc1.log"
if grep -q "Fatal error" "$STAGE/rc1.log" || ! grep -qE "^ERROR: In function vec::Vec::<T, A>::extend_desugared" "$STAGE/rc1.log"; then
  echo "ERROR: extend_desugared refinement-checker failed for an unexpected reason!"
  exit 1
fi

# ---- Negative Test 2: 1-line OOB UB mutant in default SpecExtendWith::spec_extend_with ----
cp -a "$STAGE/verified_base" "$STAGE/mut_spec_extend_with"
python3 - "$STAGE/mut_spec_extend_with/vec/spec_extend_with.rs" << 'PY'
import sys
p = sys.argv[1]
txt = open(p).read()
old = "ptr = unsafe { ptr.add(1) };"
new = "ptr = unsafe { ptr.add(1).add(1) };"
assert txt.count(old) == 1
open(p, "w").write(txt.replace(old, new, 1))
PY

if verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/mut_spec_extend_with/lib.rs" > "$STAGE/vf2.log" 2>&1; then
  cat "$STAGE/vf2.log"
  echo "ERROR: spec_extend_with UB mutant unexpectedly PASSED VeriFast!"
  exit 1
fi
cat "$STAGE/vf2.log"
if ! grep -qE "Pointer may be out of bounds.*ptr_add_\(ptr_add_\(ptr0, 1" "$STAGE/vf2.log"; then
  echo "ERROR: spec_extend_with UB mutant failed VeriFast for an unexpected reason!"
  exit 1
fi
if refinement-checker --rustc-args "$RUSTC_ARGS" "$STAGE/with-directives/lib.rs" "$STAGE/mut_spec_extend_with/lib.rs" > "$STAGE/rc2.log" 2>&1; then
  cat "$STAGE/rc2.log"
  echo "ERROR: spec_extend_with UB mutant unexpectedly PASSED refinement-checker!"
  exit 1
fi
cat "$STAGE/rc2.log"
if grep -q "Fatal error" "$STAGE/rc2.log" || ! grep -qE "^ERROR: In function <vec::Vec<T, A> as vec::spec_extend_with::SpecExtendWith<T>>::spec_extend_with" "$STAGE/rc2.log"; then
  echo "ERROR: spec_extend_with refinement-checker failed for an unexpected reason!"
  exit 1
fi

# ---- Negative Test 2b: 1-line write-omission UB mutant in TrivialClone SpecExtendWith::spec_extend_with ----
cp -a "$STAGE/verified_trivial_base" "$STAGE/mut_trivial_spec_extend_with"
python3 - "$STAGE/mut_trivial_spec_extend_with/vec/spec_extend_with.rs" << 'PY'
import sys
p = sys.argv[1]
txt = open(p).read()
old = "unsafe { copy_from_nonoverlapping_trivial__VeriFast_wrapper(ptr.add(i), &value) };"
new = "// MUTANT: copy_from_nonoverlapping deleted"
assert txt.count(old) == 1
open(p, "w").write(txt.replace(old, new, 1))
PY

if verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/mut_trivial_spec_extend_with/lib.rs" > "$STAGE/vf2b.log" 2>&1; then
  cat "$STAGE/vf2b.log"
  echo "ERROR: TrivialClone spec_extend_with copy-deletion UB mutant unexpectedly PASSED VeriFast!"
  exit 1
fi
cat "$STAGE/vf2b.log"
if ! grep -qE "Cannot prove that 'v' is not an instance of constructor 'none'" "$STAGE/vf2b.log"; then
  echo "ERROR: TrivialClone spec_extend_with copy-deletion mutant failed VeriFast for an unexpected reason!"
  exit 1
fi
if refinement-checker --rustc-args "$RUSTC_ARGS" "$STAGE/with-directives/lib.rs" "$STAGE/mut_trivial_spec_extend_with/lib.rs" > "$STAGE/rc2b.log" 2>&1; then
  cat "$STAGE/rc2b.log"
  echo "ERROR: TrivialClone spec_extend_with copy-deletion mutant unexpectedly PASSED refinement-checker!"
  exit 1
fi
cat "$STAGE/rc2b.log"
if grep -q "Fatal error" "$STAGE/rc2b.log" || ! grep -qE "^ERROR: In function <vec::Vec<T, A> as vec::spec_extend_with::SpecExtendWith<T>>::spec_extend_with" "$STAGE/rc2b.log"; then
  echo "ERROR: TrivialClone spec_extend_with refinement-checker failed for an unexpected reason!"
  exit 1
fi

# ---- Negative Test 3: 1-line OOB UB mutant in Vec::retain_mut ----
cp -a "$STAGE/verified_base" "$STAGE/mut_retain_mut"
python3 - "$STAGE/mut_retain_mut/vec/mod.rs" << 'PY'
import sys
p = sys.argv[1]
txt = open(p).read()
anchor = "pub fn retain_mut<F>"
old = "let cur = unsafe { &mut *g.v.as_mut_ptr().add(g.read) };"
new = "let cur = unsafe { &mut *g.v.as_mut_ptr().add(g.read + 1) };"
pos = txt.index(anchor)
idx = txt.index(old, pos)
txt = txt[:idx] + new + txt[idx + len(old):]
open(p, "w").write(txt)
PY

if verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/mut_retain_mut/lib.rs" > "$STAGE/vf3.log" 2>&1; then
  cat "$STAGE/vf3.log"
  echo "ERROR: retain_mut UB mutant unexpectedly PASSED VeriFast!"
  exit 1
fi
cat "$STAGE/vf3.log"
if ! grep -qE "No matching heap chunks:.*PanicGuard_read\(g_cur\) \+ 1" "$STAGE/vf3.log"; then
  echo "ERROR: retain_mut UB mutant failed VeriFast for an unexpected reason!"
  exit 1
fi
if refinement-checker --rustc-args "$RUSTC_ARGS" "$STAGE/with-directives/lib.rs" "$STAGE/mut_retain_mut/lib.rs" > "$STAGE/rc3.log" 2>&1; then
  cat "$STAGE/rc3.log"
  echo "ERROR: retain_mut UB mutant unexpectedly PASSED refinement-checker!"
  exit 1
fi
cat "$STAGE/rc3.log"
if grep -q "Fatal error" "$STAGE/rc3.log" || ! grep -qE "^ERROR: In function vec::Vec::<T, A>::retain_mut" "$STAGE/rc3.log"; then
  echo "ERROR: retain_mut refinement-checker failed for an unexpected reason!"
  exit 1
fi

# ---- Negative Test 4: 1-line OOB UB mutant in Vec::dedup_tail ----
cp -a "$STAGE/verified_base" "$STAGE/mut_dedup_tail"
python3 - "$STAGE/mut_dedup_tail/vec/mod.rs" << 'PY'
import sys
p = sys.argv[1]
txt = open(p).read()
anchor = "unsafe fn dedup_tail<F>"
old = "let read_ptr = start.add(gap.read);"
new = "let read_ptr = start.add(gap.read + 1);"
pos = txt.index(anchor)
idx = txt.index(old, pos)
txt = txt[:idx] + new + txt[idx + len(old):]
open(p, "w").write(txt)
PY

if verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/mut_dedup_tail/lib.rs" > "$STAGE/vf4.log" 2>&1; then
  cat "$STAGE/vf4.log"
  echo "ERROR: dedup_tail UB mutant unexpectedly PASSED VeriFast!"
  exit 1
fi
cat "$STAGE/vf4.log"
if ! grep -qE "No matching heap chunks:.*FillGapOnDrop_read\(gap_cur\) \+ 1" "$STAGE/vf4.log"; then
  echo "ERROR: dedup_tail UB mutant failed VeriFast for an unexpected reason!"
  exit 1
fi
if refinement-checker --rustc-args "$RUSTC_ARGS" "$STAGE/with-directives/lib.rs" "$STAGE/mut_dedup_tail/lib.rs" > "$STAGE/rc4.log" 2>&1; then
  cat "$STAGE/rc4.log"
  echo "ERROR: dedup_tail UB mutant unexpectedly PASSED refinement-checker!"
  exit 1
fi
cat "$STAGE/rc4.log"
if grep -q "Fatal error" "$STAGE/rc4.log" || ! grep -qE "^ERROR: In function vec::Vec::<T, A>::dedup_tail" "$STAGE/rc4.log"; then
  echo "ERROR: dedup_tail refinement-checker failed for an unexpected reason!"
  exit 1
fi

# ---- Negative Test 4b: 1-line OOB UB mutant in Vec::dedup_by ----
cp -a "$STAGE/verified_base" "$STAGE/mut_dedup_by"
python3 - "$STAGE/mut_dedup_by/vec/mod.rs" << 'PY'
import sys
p = sys.argv[1]
txt = open(p).read()
anchor = "pub fn dedup_by<F>"
old = "let current = unsafe { start.add(first_duplicate_idx) };"
new = "let current = unsafe { start.add(first_duplicate_idx + 1) };"
pos = txt.index(anchor)
idx = txt.index(old, pos)
txt = txt[:idx] + new + txt[idx + len(old):]
open(p, "w").write(txt)
PY

if verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/mut_dedup_by/lib.rs" > "$STAGE/vf4b.log" 2>&1; then
  cat "$STAGE/vf4b.log"
  echo "ERROR: dedup_by UB mutant unexpectedly PASSED VeriFast!"
  exit 1
fi
cat "$STAGE/vf4b.log"
if ! grep -qE "No matching heap chunks:.*ptr_add_\(start, \(first_duplicate_idx \+ 1\)" "$STAGE/vf4b.log"; then
  echo "ERROR: dedup_by UB mutant failed VeriFast for an unexpected reason!"
  exit 1
fi
if refinement-checker --rustc-args "$RUSTC_ARGS" "$STAGE/with-directives/lib.rs" "$STAGE/mut_dedup_by/lib.rs" > "$STAGE/rc4b.log" 2>&1; then
  cat "$STAGE/rc4b.log"
  echo "ERROR: dedup_by UB mutant unexpectedly PASSED refinement-checker!"
  exit 1
fi
cat "$STAGE/rc4b.log"
if grep -q "Fatal error" "$STAGE/rc4b.log" || ! grep -qE "^ERROR: In function vec::Vec::<T, A>::dedup_by" "$STAGE/rc4b.log"; then
  echo "ERROR: dedup_by refinement-checker failed for an unexpected reason!"
  exit 1
fi

# ---- Negative Test 6: 1-line OOB slice-drop UB mutant in Vec::truncate ----
cp -a "$STAGE/verified_base" "$STAGE/mut_truncate"
python3 - "$STAGE/mut_truncate/vec/mod.rs" << 'PY'
import sys
p = sys.argv[1]
txt = open(p).read()
anchor = "pub fn truncate(&mut self, len: usize)"
old = "let s = self.as_mut_ptr().add(len).cast_slice(remaining_len);"
new = "let s = self.as_mut_ptr().add(len + 1).cast_slice(remaining_len);"
pos = txt.index(anchor)
idx = txt.index(old, pos)
txt = txt[:idx] + new + txt[idx + len(old):]
open(p, "w").write(txt)
PY

if verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/mut_truncate/lib.rs" > "$STAGE/vf6.log" 2>&1; then
  cat "$STAGE/vf6.log"
  echo "ERROR: truncate UB mutant unexpectedly PASSED VeriFast!"
  exit 1
fi
cat "$STAGE/vf6.log"
if ! grep -qE "Pointer may be out of bounds.*\(len \+ 1\)" "$STAGE/vf6.log"; then
  echo "ERROR: truncate UB mutant failed VeriFast for an unexpected reason!"
  exit 1
fi
if refinement-checker --rustc-args "$RUSTC_ARGS" "$STAGE/with-directives/lib.rs" "$STAGE/mut_truncate/lib.rs" > "$STAGE/rc6.log" 2>&1; then
  cat "$STAGE/rc6.log"
  echo "ERROR: truncate UB mutant unexpectedly PASSED refinement-checker!"
  exit 1
fi
cat "$STAGE/rc6.log"
if grep -q "Fatal error" "$STAGE/rc6.log" || ! grep -qE "^ERROR: In function vec::Vec::<T, A>::truncate" "$STAGE/rc6.log"; then
  echo "ERROR: truncate refinement-checker failed for an unexpected reason!"
  exit 1
fi

# ---- Negative Test 7: 1-line double-drop UB mutant in Vec::clear ----
cp -a "$STAGE/verified_base" "$STAGE/mut_clear"
python3 - "$STAGE/mut_clear/vec/mod.rs" << 'PY'
import sys
p = sys.argv[1]
txt = open(p).read()
anchor = "pub fn clear(&mut self)"
old = "self.len = 0;"
new = "// MUTANT: self.len = 0 omitted"
pos = txt.index(anchor)
idx = txt.index(old, pos)
txt = txt[:idx] + new + txt[idx + len(old):]
open(p, "w").write(txt)
PY

if verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/mut_clear/lib.rs" > "$STAGE/vf7.log" 2>&1; then
  cat "$STAGE/vf7.log"
  echo "ERROR: clear UB mutant unexpectedly PASSED VeriFast!"
  exit 1
fi
cat "$STAGE/vf7.log"
if ! grep -qE "Cannot prove condition\..*0 = get_vec::Vec_len" "$STAGE/vf7.log"; then
  echo "ERROR: clear UB mutant failed VeriFast for an unexpected reason!"
  exit 1
fi
if refinement-checker --rustc-args "$RUSTC_ARGS" "$STAGE/with-directives/lib.rs" "$STAGE/mut_clear/lib.rs" > "$STAGE/rc7.log" 2>&1; then
  cat "$STAGE/rc7.log"
  echo "ERROR: clear UB mutant unexpectedly PASSED refinement-checker!"
  exit 1
fi
cat "$STAGE/rc7.log"
if grep -q "Fatal error" "$STAGE/rc7.log" || ! grep -qE "^ERROR: In function vec::Vec::<T, A>::clear" "$STAGE/rc7.log"; then
  echo "ERROR: clear refinement-checker failed for an unexpected reason!"
  exit 1
fi

# ---- Negative Test 8: 1-line non-overflowing OOB slice-drop UB mutant in Vec::drop ----
cp -a "$STAGE/verified_base" "$STAGE/mut_drop"
python3 - "$STAGE/mut_drop/vec/mod.rs" << 'PY'
import sys
p = sys.argv[1]
txt = open(p).read()
anchor = "const unsafe impl<#[may_dangle] T: [const] Destruct, A: [const] Allocator + [const] Destruct> Drop"
old = "let l = self.len;"
new = "let l = self.len | 1;"
pos = txt.index(anchor)
idx = txt.index(old, pos)
txt = txt[:idx] + new + txt[idx + len(old):]
open(p, "w").write(txt)
PY

if verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/mut_drop/lib.rs" > "$STAGE/vf8.log" 2>&1; then
  cat "$STAGE/vf8.log"
  echo "ERROR: drop UB mutant unexpectedly PASSED VeriFast!"
  exit 1
fi
cat "$STAGE/vf8.log"
if ! grep -qE "No matching heap chunks:.*array_at_lft<T>\(_, strip_pointer_metadata\(s\), ptr_len\(s\)" "$STAGE/vf8.log"; then
  echo "ERROR: drop UB mutant failed VeriFast for an unexpected reason!"
  exit 1
fi
if refinement-checker --rustc-args "$RUSTC_ARGS" "$STAGE/with-directives/lib.rs" "$STAGE/mut_drop/lib.rs" > "$STAGE/rc8.log" 2>&1; then
  cat "$STAGE/rc8.log"
  echo "ERROR: drop UB mutant unexpectedly PASSED refinement-checker!"
  exit 1
fi
cat "$STAGE/rc8.log"
if grep -q "Fatal error" "$STAGE/rc8.log" || ! grep -qE "^ERROR: In function <vec::Vec<T, A> as core::ops::Drop>::drop" "$STAGE/rc8.log"; then
  echo "ERROR: drop refinement-checker failed for an unexpected reason!"
  exit 1
fi

# ---- Negative Test 5a: Companion NON-OVERFLOWING OOB-writeback mutant in SetLenOnDropTrait::drop ----
cp ../mod.rs/set_len_on_drop_proof.rs "$STAGE/mut_slod_oob_drop.rs"
python3 - "$STAGE/mut_slod_oob_drop.rs" << 'PY'
import sys
p = sys.argv[1]
txt = open(p).read()
anchor = "impl<'a> Drop for SetLenOnDropTrait<'a>"
old = "*self.len = self.local_len;"
new = "*self.len = usize::MAX;"
pos = txt.index(anchor)
idx = txt.index(old, pos)
txt = txt[:idx] + new + txt[idx + len(old):]
open(p, "w").write(txt)
PY

if verifast -rustc_args "--edition 2024" -ignore_unwind_paths "$STAGE/mut_slod_oob_drop.rs" > "$STAGE/vf5a.log" 2>&1; then
  cat "$STAGE/vf5a.log"
  echo "ERROR: SetLenOnDropTrait::drop OOB-writeback mutant unexpectedly PASSED VeriFast!"
  exit 1
fi
cat "$STAGE/vf5a.log"
if ! grep -qE "Cannot prove 18446744073709551615 <= bound" "$STAGE/vf5a.log"; then
  echo "ERROR: SetLenOnDropTrait::drop OOB-writeback mutant failed VeriFast for an unexpected reason!"
  exit 1
fi

# ---- Negative Test 5b: Companion NON-OVERFLOWING wrong-value writeback mutant in drop_writeback_exact ----
cp ../mod.rs/set_len_on_drop_proof.rs "$STAGE/mut_slod_wrong_val.rs"
python3 - "$STAGE/mut_slod_wrong_val.rs" << 'PY'
import sys
p = sys.argv[1]
txt = open(p).read()
anchor = "pub unsafe fn drop_writeback_exact"
old = "*self.len = self.local_len;"
new = "*self.len = self.local_len.wrapping_sub(1);"
pos = txt.index(anchor)
idx = txt.index(old, pos)
txt = txt[:idx] + new + txt[idx + len(old):]
open(p, "w").write(txt)
PY

if verifast -rustc_args "--edition 2024" -ignore_unwind_paths "$STAGE/mut_slod_wrong_val.rs" > "$STAGE/vf5b.log" 2>&1; then
  cat "$STAGE/vf5b.log"
  echo "ERROR: drop_writeback_exact wrong-value mutant unexpectedly PASSED VeriFast!"
  exit 1
fi
cat "$STAGE/vf5b.log"
if ! grep -qE "Cannot prove .* == get_SetLenOnDrop_local_len\(s0\)" "$STAGE/vf5b.log"; then
  echo "ERROR: drop_writeback_exact wrong-value mutant failed VeriFast for an unexpected reason!"
  exit 1
fi

# ---- Non-Vacuity Negative Tests (V1..V5c): redefining key predicates or target preconditions as false MUST fail ----
# Every vacuity mutant runs against the positive client proof (`client_base` or `set_len_on_drop_proof.rs`)
# and MUST fail VeriFast with a genuine semantic verification error (never a syntax/parse error).

run_client_vacuity_mutant() {
  local name="$1"
  local relfile="$2"
  local py_script="$3"
  local expect_re="$4"
  local dir="$STAGE/mut_vac_${name}"
  cp -a "$STAGE/client_base" "$dir"
  python3 - "$dir/$relfile" << PY
$py_script
PY
  if verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$dir/lib.rs" > "$STAGE/vf_vac_${name}.log" 2>&1; then
    cat "$STAGE/vf_vac_${name}.log"
    echo "ERROR: vacuity mutant $name unexpectedly PASSED VeriFast!"
    exit 1
  fi
  cat "$STAGE/vf_vac_${name}.log"
  if ! grep -qE "$expect_re" "$STAGE/vf_vac_${name}.log"; then
    echo "ERROR: vacuity mutant $name failed VeriFast for an unexpected reason (expected /$expect_re/)!"
    exit 1
  fi
  echo "VACUITY MUTANT $name: REJECTED (OK)"
}

# V1: redefine `pred Vec<T, A>` := false
run_client_vacuity_mutant "V1_pred_Vec_false" "vec/mod.rs" '
import sys
p = sys.argv[1]
txt = open(p).read()
old = """pred Vec<T, A>(t: thread_id_t, self: Vec<T, A>, alloc_id: alloc_id_t, ptr: *T, capacity: usize, length: usize) =
    RawVec(t, self.buf, alloc_id, ptr, capacity) &*& length == self.len &*& 0 <= length &*& length <= capacity;"""
new = """pred Vec<T, A>(t: thread_id_t, self: Vec<T, A>, alloc_id: alloc_id_t, ptr: *T, capacity: usize, length: usize) =
    false;"""
assert txt.count(old) == 1
open(p, "w").write(txt.replace(old, new, 1))
' "Cannot prove false|Assertion does not hold"

# V2: redefine `pred<T, A> <Vec<T, A>>.own` := false
run_client_vacuity_mutant "V2_pred_Vec_own_false" "vec/mod.rs" '
import sys
p = sys.argv[1]
txt = open(p).read()
old = """pred<T, A> <Vec<T, A>>.own(t, v) =
    Vec(t, v, ?alloc_id, ?ptr, ?capacity, ?len) &*&
    array_at_lft(alloc_id.lft, ptr, len, ?elems) &*& foreach(elems, own(t)) &*&
    array_at_lft_(alloc_id.lft, ptr + len, capacity - len, _);"""
new = """pred<T, A> <Vec<T, A>>.own(t, v) =
    false;"""
assert txt.count(old) == 1
open(p, "w").write(txt.replace(old, new, 1))
' "Cannot prove false|Assertion does not hold"

# V3: redefine `pred RawVec<T, A>` := false
run_client_vacuity_mutant "V3_pred_RawVec_false" "raw_vec/mod.rs" '
import sys
p = sys.argv[1]
txt = open(p).read()
old = """pred RawVec<T, A>(t: thread_id_t, self: RawVec<T, A>, alloc_id: alloc_id_t, ptr: *T, capacity: usize) =
    RawVecInner(t, self.inner, Layout::new::<T>, alloc_id, ?ptr_, capacity) &*& ptr == ptr_ as *T;"""
new = """pred RawVec<T, A>(t: thread_id_t, self: RawVec<T, A>, alloc_id: alloc_id_t, ptr: *T, capacity: usize) =
    false;"""
assert txt.count(old) == 1
open(p, "w").write(txt.replace(old, new, 1))
' "Cannot prove false|Assertion does not hold"

# V4a: require `false` in `default SpecExtendWith::spec_extend_with`
run_client_vacuity_mutant "V4a_req_spec_extend_with_false" "vec/spec_extend_with.rs" '
import sys
p = sys.argv[1]
txt = open(p).read()
anchor = "default fn spec_extend_with"
old = "//@ req thread_token(?t)"
new = "//@ req false &*& thread_token(?t)"
pos = txt.index(anchor)
idx = txt.index(old, pos)
open(p, "w").write(txt[:idx] + new + txt[idx + len(old):])
' "spec_extend_with\.rs\(.*Cannot prove false"

# V4b: require `false` in `Vec::extend_desugared`
run_client_vacuity_mutant "V4b_req_extend_desugared_false" "vec/mod.rs" '
import sys
p = sys.argv[1]
txt = open(p).read()
anchor = "fn extend_desugared<I: Iterator<Item = T>>"
old = "//@ req thread_token(?t)"
new = "//@ req false &*& thread_token(?t)"
pos = txt.index(anchor)
idx = txt.index(old, pos)
open(p, "w").write(txt[:idx] + new + txt[idx + len(old):])
' "vec/mod\.rs\(.*Cannot prove false"

# V4c: require `false` in `Vec::retain_mut`
run_client_vacuity_mutant "V4c_req_retain_mut_false" "vec/mod.rs" '
import sys
p = sys.argv[1]
txt = open(p).read()
anchor = "pub fn retain_mut<F>"
old = "req thread_token(?t)"
new = "req false &*& thread_token(?t)"
pos = txt.index(anchor)
idx = txt.index(old, pos)
open(p, "w").write(txt[:idx] + new + txt[idx + len(old):])
' "vec/mod\.rs\(.*Cannot prove false"

# V4d: require `false` in `Vec::dedup_by`
run_client_vacuity_mutant "V4d_req_dedup_by_false" "vec/mod.rs" '
import sys
p = sys.argv[1]
txt = open(p).read()
anchor = "pub fn dedup_by<F>"
old = "req thread_token(?t)"
new = "req false &*& thread_token(?t)"
pos = txt.index(anchor)
idx = txt.index(old, pos)
open(p, "w").write(txt[:idx] + new + txt[idx + len(old):])
' "vec/mod\.rs\(.*Cannot prove false"

# V4e: require `false` in `Vec::dedup_tail`
run_client_vacuity_mutant "V4e_req_dedup_tail_false" "vec/mod.rs" '
import sys
p = sys.argv[1]
txt = open(p).read()
anchor = "unsafe fn dedup_tail<F>"
old = "req thread_token(?t)"
new = "req false &*& thread_token(?t)"
pos = txt.index(anchor)
idx = txt.index(old, pos)
open(p, "w").write(txt[:idx] + new + txt[idx + len(old):])
' "vec/mod\.rs\(.*Cannot prove false"

# V4f: require `false` in `TrivialClone SpecExtendWith::spec_extend_with`
cp -a "$STAGE/client_trivial_base" "$STAGE/mut_vac_V4f_req_trivial_spec_extend_with_false"
python3 - "$STAGE/mut_vac_V4f_req_trivial_spec_extend_with_false/vec/spec_extend_with.rs" << 'PY'
import sys
p = sys.argv[1]
txt = open(p).read()
anchor = "impl<T: TrivialClone, A: Allocator> SpecExtendWith<T> for Vec<T, A>"
old = "//@ req thread_token(?t)"
new = "//@ req false &*& thread_token(?t)"
pos = txt.index(anchor)
idx = txt.index(old, pos)
open(p, "w").write(txt[:idx] + new + txt[idx + len(old):])
PY
if verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/mut_vac_V4f_req_trivial_spec_extend_with_false/lib.rs" > "$STAGE/vf_vac_V4f.log" 2>&1; then
  cat "$STAGE/vf_vac_V4f.log"
  echo "ERROR: vacuity mutant V4f_req_trivial_spec_extend_with_false unexpectedly PASSED VeriFast!"
  exit 1
fi
cat "$STAGE/vf_vac_V4f.log"
if ! grep -qE "spec_extend_with\.rs\(.*Cannot prove false" "$STAGE/vf_vac_V4f.log"; then
  echo "ERROR: vacuity mutant V4f failed VeriFast for an unexpected reason!"
  exit 1
fi
echo "VACUITY MUTANT V4f_req_trivial_spec_extend_with_false: REJECTED (OK)"

# V4g: require `false` in `Vec::truncate`
run_client_vacuity_mutant "V4g_req_truncate_false" "vec/mod.rs" '
import sys
p = sys.argv[1]
txt = open(p).read()
anchor = "pub fn truncate(&mut self, len: usize)"
old = "req thread_token(?t)"
new = "req false &*& thread_token(?t)"
pos = txt.index(anchor)
idx = txt.index(old, pos)
open(p, "w").write(txt[:idx] + new + txt[idx + len(old):])
' "vec/mod\.rs\(.*Cannot prove false"

# V4h: require `false` in `Vec::clear`
run_client_vacuity_mutant "V4h_req_clear_false" "vec/mod.rs" '
import sys
p = sys.argv[1]
txt = open(p).read()
anchor = "pub fn clear(&mut self)"
old = "req thread_token(?t)"
new = "req false &*& thread_token(?t)"
pos = txt.index(anchor)
idx = txt.index(old, pos)
open(p, "w").write(txt[:idx] + new + txt[idx + len(old):])
' "vec/mod\.rs\(.*Cannot prove false"

# V4i: require `false` in `<Vec<T, A> as Drop>::drop`
run_client_vacuity_mutant "V4i_req_drop_false" "vec/mod.rs" '
import sys
p = sys.argv[1]
txt = open(p).read()
anchor = "const unsafe impl<#[may_dangle] T: [const] Destruct, A: [const] Allocator + [const] Destruct> Drop"
old = "//@ req thread_token(?t)"
new = "//@ req false &*& thread_token(?t)"
pos = txt.index(anchor)
idx = txt.index(old, pos)
open(p, "w").write(txt[:idx] + new + txt[idx + len(old):])
' "vec/mod\.rs\(.*Cannot prove false"

run_slod_vacuity_mutant() {
  local name="$1"
  local py_script="$2"
  local out="$STAGE/mut_vac_${name}.rs"
  cp ../mod.rs/set_len_on_drop_proof.rs "$out"
  python3 - "$out" << PY
$py_script
PY
  if verifast -rustc_args "--edition 2024" -ignore_unwind_paths "$out" > "$STAGE/vf_vac_${name}.log" 2>&1; then
    cat "$STAGE/vf_vac_${name}.log"
    echo "ERROR: companion vacuity mutant $name unexpectedly PASSED VeriFast!"
    exit 1
  fi
  cat "$STAGE/vf_vac_${name}.log"
  if ! grep -qE "Cannot prove false|Assertion does not hold" "$STAGE/vf_vac_${name}.log"; then
    echo "ERROR: companion vacuity mutant $name failed VeriFast for an unexpected reason!"
    exit 1
  fi
  echo "COMPANION VACUITY MUTANT $name: REJECTED (OK)"
}

# V5a: redefine `SetLenOnDrop_fbc` := false
run_slod_vacuity_mutant "V5a_slod_fbc_false" '
import sys
p = sys.argv[1]
txt = open(p).read()
old = """pred_ctor SetLenOnDrop_fbc(p: *usize, bound: usize)() =
    *p |-> ?actual &*& actual <= bound;"""
new = """pred_ctor SetLenOnDrop_fbc(p: *usize, bound: usize)() =
    false;"""
assert txt.count(old) == 1
open(p, "w").write(txt.replace(old, new, 1))
'

# V5b: redefine `SetLenOnDrop_guarded` := false
run_slod_vacuity_mutant "V5b_slod_guarded_false" '
import sys
p = sys.argv[1]
txt = open(p).read()
old = """pred SetLenOnDrop_guarded<\x27a>(s: SetLenOnDrop<\x27a>, k: lifetime_t, bound: usize) =
    0 <= bound &*& bound <= usize::MAX &*&
    s.local_len <= bound &*&
    full_borrow(k, SetLenOnDrop_fbc(s.len, bound));"""
new = """pred SetLenOnDrop_guarded<\x27a>(s: SetLenOnDrop<\x27a>, k: lifetime_t, bound: usize) =
    false;"""
assert txt.count(old) == 1
open(p, "w").write(txt.replace(old, new, 1))
'

# V5c: redefine `<SetLenOnDropTrait>.own` := false
run_slod_vacuity_mutant "V5c_slod_trait_own_false" '
import sys
p = sys.argv[1]
txt = open(p).read()
old = """pred<\x27a> <SetLenOnDropTrait<\x27a>>.own(t, s) =
    exists::<usize>(?bound) &*&
    0 <= bound &*& bound <= usize::MAX &*&
    s.local_len <= bound &*&
    full_borrow(\x27a, SetLenOnDrop_fbc(s.len, bound));"""
new = """pred<\x27a> <SetLenOnDropTrait<\x27a>>.own(t, s) =
    false;"""
assert txt.count(old) == 1
open(p, "w").write(txt.replace(old, new, 1))
'

for pair in "vec_mod.rs:vec/mod.rs" "spec_extend_with.rs:vec/spec_extend_with.rs" "set_len_on_drop.rs:vec/set_len_on_drop.rs"; do
  orig="${pair%%:*}"
  src="${pair##*:}"
  if ! diff "../mod.rs/original/$orig" "$ALLOC_SRC/$src"; then
    echo "::error title=VeriFast negative proof out of date::original/$orig differs from library/alloc/src/$src"
    false
  fi
done
echo "CH23 VERIFAST NEGATIVE SUITE (9 staged-crate UB + 2 companion UB + 15 non-vacuity = 26/26 rejected): OK"
