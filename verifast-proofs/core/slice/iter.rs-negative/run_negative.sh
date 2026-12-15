#!/usr/bin/env bash
# Negative test suite for Challenge 18 (core::slice::iter): 29 mutants (M01-M22, R01-R06, T01).
# First VeriFast and refinement-checker run on the unmutated proof and must accept it.
# Then every mutant must make its tool exit with a non-zero status, with the expected message
# (5th argument of run_mutant) in the output and without a rustc error: a mutant that does not
# compile tests nothing. The source location of the message is not checked.
set -uo pipefail
export PATH="$HOME/.cargo/bin:$PATH"

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
PROOF_DIR="$(cd "$SCRIPT_DIR/../iter.rs" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../../.." && pwd)"

VF_CH18_HOME="${VF_OUT_DIR:-$HOME/.verifast/toolchains/verifast-26.10-ch18}"
bash "$PROOF_DIR/verifast-patches/build.sh" "$VF_CH18_HOME"
VERIFAST_BIN="$VF_CH18_HOME/bin/verifast"
REFINEMENT_CHECKER_BIN="$VF_CH18_HOME/bin/refinement-checker"
export PATH="$VF_CH18_HOME/bin:$PATH"
export LD_LIBRARY_PATH="$VF_CH18_HOME/bin${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"

TOOLCHAIN="${VF_RUST_TOOLCHAIN:-nightly-2026-09-25}"
export RUSTUP_TOOLCHAIN="$TOOLCHAIN"
if [ -z "${RUSTC:-}" ]; then
  RUSTC="$(rustup which --toolchain "$TOOLCHAIN" rustc 2>/dev/null || which rustc)"
fi
HOST_TRIPLE="$("$RUSTC" -vV | sed -n 's/^host: //p')"
SYSROOT_DIR="${VF_SYSROOT_DIR:-$REPO_ROOT/library/target/vf_sysroot_iter}"
SYSROOT_LIB="${SYSROOT_LIB:-$SYSROOT_DIR/lib/rustlib/$HOST_TRIPLE/lib}"
if [ ! -f "$SYSROOT_LIB/libcore_noiter.rlib" ] || [ ! -f "$SYSROOT_LIB/libsafety.so" ]; then
  bash "$PROOF_DIR/build-sysroot.sh"
fi
RUSTC_ARGS="--crate-type lib --edition=2024 --extern core=$SYSROOT_LIB/libcore_noiter.rlib --extern safety=$SYSROOT_LIB/libsafety.so -L dependency=$SYSROOT_LIB -Z force-unstable-if-unmarked -A warnings"

TMPDIR="$(mktemp -d)"
trap 'rm -rf "$TMPDIR"' EXIT

PASS=0
FAIL=0

# The unmutated proof must pass both tools. Otherwise every mutant would "fail" for that reason alone.
run_baseline() {
  local tool="$1"
  local work="$TMPDIR/baseline_$tool"
  mkdir -p "$work"
  cp -r "$PROOF_DIR/original" "$PROOF_DIR/verified" "$work/"
  cp "$PROOF_DIR/trusted-safe-trait-contracts.txt" "$work/"
  local out="$work/out.log"
  local rc=0
  if [ "$tool" = "verifast" ]; then
    local trusted_args=()
    local m
    while read -r m; do
      case "$m" in ''|'#'*) continue ;; esac
      trusted_args+=(-trusted_safe_trait_contract "$m")
    done < "$work/trusted-safe-trait-contracts.txt"
    (cd "$work" && "$VERIFAST_BIN" -rustc_args "$RUSTC_ARGS" -extern_spec "std=verified/std_extra.rsspec" -skip_specless_fns -ignore_unwind_paths ${trusted_args[@]+"${trusted_args[@]}"} verified/lib.rs > "$out" 2>&1) || rc=$?
  else
    (cd "$work" && "$REFINEMENT_CHECKER_BIN" --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs > "$out" 2>&1) || rc=$?
  fi
  if [ "$rc" -ne 0 ]; then
    echo "[BASELINE FAILED (rc=$rc)] $tool does not accept the unmutated proof; no mutant was run."
    tail -n 20 "$out" | cut -c1-300
    exit 1
  fi
  echo "[BASELINE OK] $tool accepts the unmutated proof"
}

run_mutant() {
  local name="$1"
  local tool="$2"     # verifast | refinement-checker
  local rel_file="$3" # verified/slice/iter.rs | verified/slice/iter/macros.rs
  local py_mut="$4"
  local expect="${5:-}"  # the tool's output must contain this text

  local work="$TMPDIR/$name"
  mkdir -p "$work"
  cp -r "$PROOF_DIR/original" "$PROOF_DIR/verified" "$work/"
  cp "$PROOF_DIR/trusted-safe-trait-contracts.txt" "$work/"

  python3 - "$work/$rel_file" "$py_mut" <<'PY'
import sys
path, code = sys.argv[1], sys.argv[2]
with open(path) as f:
    src = f.read()
ns = {"src": src, "path": path}
exec(code, ns)
assert ns["src"] != src, f"Mutant did not modify {path}!"
with open(path, "w") as f:
    f.write(ns["src"])
PY
  if [ $? -ne 0 ]; then
    echo "[ERROR] $name: failed to apply mutation!"
    FAIL=$((FAIL + 1))
    return
  fi

  local out="$work/out.log"
  local rc=0
  if [ "$tool" = "verifast" ]; then
    local trusted_args=()
    local m
    while read -r m; do
      case "$m" in ''|'#'*) continue ;; esac
      trusted_args+=(-trusted_safe_trait_contract "$m")
    done < "$work/trusted-safe-trait-contracts.txt"
    (cd "$work" && "$VERIFAST_BIN" -rustc_args "$RUSTC_ARGS" -extern_spec "std=verified/std_extra.rsspec" -skip_specless_fns -ignore_unwind_paths ${trusted_args[@]+"${trusted_args[@]}"} verified/lib.rs > "$out" 2>&1) || rc=$?
  else
    (cd "$work" && "$REFINEMENT_CHECKER_BIN" --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs > "$out" 2>&1) || rc=$?
  fi

  if grep -qE 'error\[E|aborting due to' "$out"; then
    echo "[FAIL - RUSTC ERROR, THE MUTANT DOES NOT COMPILE (rc=$rc)] $name ($tool)"
    grep -E "^error" "$out" | head -n 3 | cut -c1-200
    FAIL=$((FAIL + 1))
  elif [ "$rc" -eq 0 ]; then
    echo "[FAIL - UNEXPECTEDLY ACCEPTED!] $name ($tool)"
    FAIL=$((FAIL + 1))
  elif [ -z "$expect" ]; then
    echo "[FAIL - NO EXPECTED MESSAGE GIVEN (rc=$rc)] $name ($tool)"
    grep -E "error:|ERROR:|Fatal error:|Failure|mismatch|not match|cannot|dead code" "$out" | head -n 3 | cut -c1-400
    FAIL=$((FAIL + 1))
  elif ! grep -qF -- "$expect" "$out"; then
    echo "[FAIL - REJECTED FOR ANOTHER REASON (rc=$rc)] $name ($tool): expected \"$expect\""
    grep -E "error:|ERROR:|Fatal error:|Failure|mismatch|not match|cannot|dead code" "$out" | head -n 3 | cut -c1-400
    FAIL=$((FAIL + 1))
  else
    local reason
    reason="$(grep -F -- "$expect" "$out" | head -n 1 | cut -c1-160)"
    echo "[PASS - REJECTED (rc=$rc)] $name ($tool): $reason"
    PASS=$((PASS + 1))
  fi
}

echo "=== BASELINE: the unmutated proof ==="
run_baseline "verifast"
run_baseline "refinement-checker"
echo ""

echo "=== LAYER 1: VeriFast UB & Soundness Mutants (22 mutants) ==="

run_mutant "M01_iter_next_off_by_one" "verifast" "verified/slice/iter/macros.rs" '
old = "                        self.ptr = ptr.add(1);\n                    }\n                    //@ close_points_to(self);"
new = "                        self.ptr = ptr.add(2);\n                    }\n                    //@ close_points_to(self);"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove (2 * sizeof(T_typeid)) <= "

run_mutant "M02_iter_get_unchecked_oob" "verifast" "verified/slice/iter/macros.rs" '
old = "unsafe { & * self.ptr.as_ptr().add(idx) }"
new = "unsafe { & * self.ptr.as_ptr().add(idx + 1) }"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Pointer may be out of bounds (Cannot prove pointer_within_limits(ptr_add_("

run_mutant "M03_iter_mut_aliasing_next" "verifast" "verified/slice/iter/macros.rs" '
old = "                        self.ptr = ptr.add(1);\n                    }\n                    //@ let q = lifetime_token_trade"
new = "                        self.ptr = ptr.add(0);\n                    }\n                    //@ let q = lifetime_token_trade"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "No matching heap chunks: full_borrow(lft_of("

run_mutant "M04_iter_mut_make_slice_unsound_safe" "verifast" "verified/slice/iter/macros.rs" '
old = "            unsafe fn make_slice(&self) -> &\x27a [T]"
new = "            fn make_slice(&self) -> &\x27a [T]"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "No matching heap chunks: [_]points_to<std::ptr::NonNull<T>>(field_ptr("

run_mutant "M05_iter_mut_fold_oob" "verifast" "verified/slice/iter/macros.rs" '
old = "acc = f(acc, unsafe { &mut *self.ptr.add(i).as_ptr() });"
new = "acc = f(acc, unsafe { &mut *self.ptr.add(i + 1).as_ptr() });"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove ((i + 1) * sizeof(T_typeid)) <= "

run_mutant "M06_iter_mut_nth_wrong_bounds" "verifast" "verified/slice/iter/macros.rs" '
old = "                if n >= len!(self) {\n                    // This iterator is now empty.\n                    //@ let q = lifetime_token_trade(flft, 1, \x27a);\n                    //@ if std::mem::size_of::<T>() == 0 { std::ptr::NonNull_Sized_as_ptr(self0.ptr); array_fbc_split"
new = "                if n > len!(self) {\n                    // This iterator is now empty.\n                    //@ let q = lifetime_token_trade(flft, 1, \x27a);\n                    //@ if std::mem::size_of::<T>() == 0 { std::ptr::NonNull_Sized_as_ptr(self0.ptr); array_fbc_split"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove 1 <= (len - n)."

run_mutant "M07_windows_get_unchecked_oob" "verifast" "verified/slice/iter.rs" '
old = "unsafe { from_raw_parts(self.v.as_ptr().add(idx), self.size.get()) }"
new = "unsafe { from_raw_parts(self.v.as_ptr().add(idx + 1), self.size.get()) }"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Pointer may be out of bounds (Cannot prove pointer_within_limits(ptr_add_("

run_mutant "M08_chunks_next_back_oob" "verifast" "verified/slice/iter.rs" '
old = "let (fst, snd) = unsafe { self.v.split_at_unchecked(self.v.len() - chunksz) };"
new = "let (fst, snd) = unsafe { self.v.split_at_unchecked(self.v.len() + 1) };"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Potential arithmetic overflow. (Cannot prove (ptr_len("

run_mutant "M09_chunks_mut_next_no_min" "verifast" "verified/slice/iter.rs" '
old = "            let sz = cmp::min(self.v.len(), self.chunk_size);\n            //@ ptr_subrange_valid::<T>(base, v.len(), 0, sz);"
new = "            let sz = self.chunk_size;\n            //@ ptr_subrange_valid::<T>(base, v.len(), 0, sz);"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove (0 + get_slice::iter::ChunksMut_chunk_si"

run_mutant "M10_chunks_exact_new_oob" "verifast" "verified/slice/iter.rs" '
old = "let (fst, snd) = unsafe { slice.split_at_unchecked(fst_len) };"
new = "let (fst, snd) = unsafe { slice.split_at_unchecked(fst_len + 1) };"
assert src.count(old) >= 1
src = src.replace(old, new, 1)
' "Potential arithmetic overflow. (Cannot prove ((ptr_len("

run_mutant "M11_array_windows_next_oob" "verifast" "verified/slice/iter.rs" '
old = "            //@ open slice_ptr_valid::<T>(base, v.len());\n            self.v = &self.v[1..];"
new = "            //@ open slice_ptr_valid::<T>(base, v.len());\n            self.v = &self.v[2..];"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove start <= end."

run_mutant "M12_rchunks_mut_last_oob" "verifast" "verified/slice/iter.rs" '
old = "            let end = if rem == 0 { self.chunk_size } else { rem };\n            //@ rem_chunksz_le_len(v.len(), cs);"
new = "            let end = self.chunk_size;\n            //@ rem_chunksz_le_len(v.len(), cs);"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove end <= ptr_len(get_slice::iter::RCh"

run_mutant "M13_split_next_oob" "verifast" "verified/slice/iter.rs" '
old = "                //@ std::ops::slice_index_range_RangeTo(idx, v0.len());\n                //@ std::ops::slice_index_range_RangeFrom(idx + 1, v0.len());\n                let (left, right) =\n                    // SAFETY: if v.iter().position returns Some(idx), that\n                    // idx is definitely a valid index for v\n                    unsafe { (self.v.get_unchecked(..idx), self.v.get_unchecked(idx + 1..)) };"
new = old.replace("get_unchecked(idx + 1..)", "get_unchecked(idx + 2..)")
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Potential arithmetic overflow. (Cannot prove (0_ + 2) <= 18446744073709551615"

run_mutant "M14_split_next_closure_ub" "verifast" "verified/slice/iter.rs" '
old = "            let r = (self.pred)(unsafe { &*(x as *const T) });"
new = "            let r0 = (self.pred)(unsafe { &*(x as *const T) });\n            let r = unsafe { let np = core::ptr::without_provenance::<bool>(0); *np };"
assert src.count(old) == 2
src = src.replace(old, new, 1)
' "No matching heap chunks: [_]points_to<bool>(np, _)"

run_mutant "M15_iter_mut_as_slice_lifetime_escape" "verifast" "verified/slice/iter.rs" '
old = "    pub fn as_slice(&self) -> &[T]\n    //@ req thread_token(?t) &*& [_](<slice::iter::IterMut<\x27a, T>>.share(?k, t, self)) &*& [?q]lifetime_token(k);\n    //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& [_](<[T]>.share(k, t, result));"
new = "    pub fn as_slice(&self) -> &\x27a [T]\n    //@ req thread_token(?t) &*& [_](<slice::iter::IterMut<\x27a, T>>.share(?k, t, self)) &*& [?q]lifetime_token(k);\n    //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& [_](<[T]>.share(\x27a, t, result));"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "No matching heap chunks: [_]share(slice_typeid(T_typeid))(lft_of("

run_mutant "M16_chunks_mut_size_hint_wrong_len" "verifast" "verified/slice/iter.rs" '
old = "        close slice::iter::ChunksMut_size_hint_post::<\x27a, T>()(k, t, self, result);\n        leak slice::iter::ChunksMut_size_hint_post::<\x27a, T>()(k, t, self, result);\n    }\n    @*/\n    {\n        if self.v.is_empty() {\n            (0, Some(0))\n        } else {\n            let n = self.v.len().div_ceil(self.chunk_size);\n            (n, Some(n))\n        }\n    }"
new = old.replace("(0, Some(0))", "(1, Some(1))")
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove get_std_tuple_2__0(mk_std_tuple_2_(1, s"

run_mutant "M17_generic_splitn_closure_null_deref_ub" "verifast" "verified/slice/iter.rs" '
old = "                self_ref.count\n            }, {\n                //@ close [f_cl]GenericSplitN_shared::<I>(cl_env.0, c_cl)();"
new = "                let c0 = self_ref.count;\n                unsafe { let np = core::ptr::without_provenance::<usize>(0); *np }\n            }, {\n                //@ close [f_cl]GenericSplitN_shared::<I>(cl_env.0, c_cl)();"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "No matching heap chunks: [_]points_to<usize>(np, _)"

echo ""
run_mutant "M18_forged_empty_slice_validity" "verifast" "verified/slice/iter.rs" '
old = "lem shared_slice_valid_dup<\x27a, T>("
new = "lem forged_empty_slice_validity<\x27a, T>(t: thread_id_t, l: *[T])\n    req l.len() == 0 &*& (strip_pointer_metadata(l as pointer) as *T) == 0;\n    ens false;\n{\n    close array_share::<T>(\x27a, t, strip_pointer_metadata(l as pointer) as *T, 0);\n    close slice_share::<T>()(\x27a, t, l);\n    leak slice_share::<T>()(\x27a, t, l);\n    std::slice::slice_ref_valid_inv::<T>(l);\n}\n\n" + old
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove std::ptr::ref_valid(slice_typeid(T_ty"

run_mutant "M19_chunks_exact_new_validity_of_input_slice" "verifast" "verified/slice/iter.rs" '
old = "        let (fst, snd) = unsafe { slice.split_at_unchecked(fst_len) };\n        //@ std::slice::slice_ref_valid_inv::<T>(fst);\n"
new = "        //@ std::slice::slice_ref_valid_inv::<T>(slice);\n        let (fst, snd) = unsafe { slice.split_at_unchecked(fst_len) };\n        //@ std::slice::slice_ref_valid_inv::<T>(fst);\n"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove std::ptr::ref_valid(slice_typeid(T_ty"

run_mutant "M20_iter_new_validity_before_from_ref" "verifast" "verified/slice/iter.rs" '
old = "        let ptr: NonNull<T> = NonNull::from_ref(slice).cast();\n        //@ std::slice::slice_ref_valid_inv::<T>(slice);\n"
new = "        //@ std::slice::slice_ref_valid_inv::<T>(slice);\n        let ptr: NonNull<T> = NonNull::from_ref(slice).cast();\n"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove std::ptr::ref_valid(slice_typeid(T_ty"

run_mutant "M21_ghost_slice_len_bound" "verifast" "verified/slice/iter.rs" '
old = "lem shared_slice_valid_dup<\x27a, T>("
new = "lem ghost_slice_len_bound<T>(l: *[T])\n    req true;\n    ens l.len() <= usize::MAX;\n{\n}\n\n" + old
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove ptr_len(l) <= 18446744073709551615."

# M08, M10 and M13 pass an index built with `+`, and VeriFast stops at the overflow check of that addition. This
# mutant passes an existing value that can exceed the length, so the precondition `mid <= self.len()` of
# `split_at_unchecked` is what rejects it.
run_mutant "M22_rchunks_next_split_past_len" "verifast" "verified/slice/iter.rs" '
old = "            let (fst, snd) = unsafe { self.v.split_at_unchecked(chunksz) };"
new = "            let (fst, snd) = unsafe { self.v.split_at_unchecked(self.chunk_size) };"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove get_slice::iter::RChunks_chunk_size(self0) <= ptr_len("

echo "=== LAYER 2: refinement-checker Anti-Tampering Mutants (6 mutants) ==="

run_mutant "R01_macro_iter_body_tamper" "refinement-checker" "verified/slice/iter/macros.rs" '
old = "                    let r = self.next_back_unchecked/*@::<\x27a, T, \x27a>@*/();\n                    //@ close_points_to(self);\n                    //@ assert *self |-> ?self1;\n                    //@ close Iter_own_len::<\x27a, T>(t, self1, len0 - 1);\n                    Some(r)"
# Simpler: tamper inside Iter::count
old = "            fn count(self) -> usize\n            //@ req thread_token(?t) &*& <slice::iter::Iter<\x27a, T>>.own(t, self);\n            //@ ens thread_token(t);\n            //@ on_unwind_ens false;\n            {\n                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());\n                //@ open <slice::iter::Iter<\x27a, T>>.own(t, self);\n                //@ assert [_]array_share::<T>(\x27a, t, self.ptr.as_ptr(), ?it_len);\n                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(self.ptr, self.end_or_len, it_len); }\n                len!(self)\n            }"
new = old.replace("len!(self)", "0")
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "While checking that the terminator of basic block 0 in the original program refines the terminator of basic block"

run_mutant "R02_macro_fwd_body_tamper" "refinement-checker" "verified/slice/iter/macros.rs" '
old = "let r = self.inner.next/*@::<&\x27a mut [T], slice::iter::SplitMut<\x27a, T, P>, \x27a>@*/();"
new = "let r = None;"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "as iter::Iterator>::next, cannot prove that statement"

run_mutant "R03_macro_trait_impl_tamper" "refinement-checker" "verified/slice/iter/macros.rs" '
old = "unsafe impl<T> TrustedLen for $name<\x27_, T> {}"
new = "unsafe impl<T: Copy> TrustedLen for $name<\x27_, T> {}"
assert src.count(old) == 2
src = src.replace(old, new, 1)
' "Clause counts do not match"

# refinement-checker does not compare the text of a private `macro_rules!` definition (patch 02), but it must
# compare an exported one. The definitions of `forward_iterator!` in original/ and verified/ differ (the verified
# one carries the proof), so with `#[macro_export]` on both the checker must report the difference. Without the
# `#[macro_export]` test in patch 02 it would skip both definitions and accept.
run_mutant "R04_macro_export_rejected" "refinement-checker" "verified/slice/iter/macros.rs" '
old = "macro_rules! forward_iterator {"
new = "#[stable(feature = \"rust1\", since = \"1.0.0\")]\n#[macro_export]\nmacro_rules! forward_iterator {"
assert src.count(old) == 1
src = src.replace(old, new, 1)
opath = path.replace("/verified/", "/original/")
assert opath != path
osrc = open(opath).read()
assert osrc.count(old) == 1
open(opath, "w").write(osrc.replace(old, new, 1))
' "Comparing original/slice/iter/macros.rs to verified/slice/iter/macros.rs: Mismatch at of"

run_mutant "R05_closure_body_tamper" "refinement-checker" "verified/slice/iter.rs" '
old = "            let r = (self.pred)(unsafe { &*(x as *const T) });"
new = "            let r = !(self.pred)(unsafe { &*(x as *const T) });"
assert src.count(old) == 2
src = src.replace(old, new, 1)
' "cannot prove that the terminator of basic block 1 in the original version refines statement 5 of basic block 1 in the verified version"

run_mutant "R06_map_or_body_tamper" "refinement-checker" "verified/slice/iter.rs" '
old = "Some(upper_opt.map_or/*@::<usize, usize, std_tuple_1_<&'\''k slice::iter::GenericSplitN<I>>>@*/(self.count, |upper|"
new = "Some(upper_opt.map_or/*@::<usize, usize, std_tuple_1_<&'\''k slice::iter::GenericSplitN<I>>>@*/(0, |upper|"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "In function <slice::iter::GenericSplitN<I> as iter::Iterator>::size_hint, cannot prove that statement"

echo "=== LAYER 3: Explicit specs on safe methods of public traits (trusted-safe-trait-contracts.txt, 1 mutant) ==="

run_mutant "T01_trusted_list_drop_size_hint" "verifast" "trusted-safe-trait-contracts.txt" '
old = "iter::Iterator::size_hint\n"
assert src.count(old) == 1
src = src.replace(old, "", 1)
' "-trusted_safe_trait_contract iter::Iterator::size_hint to accept it"

echo ""
echo "============================================"
echo "NEGATIVE SUITE SUMMARY: $PASS passed (rejected), $FAIL failed"
echo "============================================"
# Every mutant must have run and been rejected: a mutant that is skipped or removed must not go unnoticed.
[ "$FAIL" -eq 0 ] && [ "$PASS" -eq 29 ]
