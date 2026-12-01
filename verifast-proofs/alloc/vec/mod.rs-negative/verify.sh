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

# ---- Positive Control: Unmutated staged crate & companion MUST PASS ----
verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/verified_base/lib.rs" > "$STAGE/vf_ctrl.log" 2>&1
grep -q "0 errors found" "$STAGE/vf_ctrl.log"
refinement-checker --rustc-args "$RUSTC_ARGS" "$STAGE/with-directives/lib.rs" "$STAGE/verified_base/lib.rs" > "$STAGE/rc_ctrl.log" 2>&1
verifast -rustc_args "--edition 2024" -ignore_unwind_paths ../mod.rs/set_len_on_drop_proof.rs > "$STAGE/vf_ctrl_slod.log" 2>&1
grep -q "0 errors found" "$STAGE/vf_ctrl_slod.log"
echo "POSITIVE CONTROL (unmutated staged crate + companion): OK"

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

for pair in "vec_mod.rs:vec/mod.rs" "spec_extend_with.rs:vec/spec_extend_with.rs" "set_len_on_drop.rs:vec/set_len_on_drop.rs"; do
  orig="${pair%%:*}"
  src="${pair##*:}"
  if ! diff "../mod.rs/original/$orig" "$ALLOC_SRC/$src"; then
    echo "::error title=VeriFast negative proof out of date::original/$orig differs from library/alloc/src/$src"
    false
  fi
done
echo "CH23 VERIFAST NEGATIVE SUITE (4 staged-crate + 2 companion mutants = 6/6 rejected): OK"
