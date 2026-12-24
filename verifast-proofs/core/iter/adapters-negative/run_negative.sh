#!/usr/bin/env bash
# Negative test suite for Challenge 16 (core::iter::adapters): 36 mutants (M01-M25, R01-R06, T01, T02, S01-S03).
# First VeriFast and refinement-checker run on the unmutated proof and must accept it.
# Then every mutant must make its tool exit with a non-zero status, with the expected message
# (5th argument of run_mutant) in the output and without a rustc error: a mutant that does not
# compile tests nothing. The source location of the message is not checked.
set -uo pipefail
export PATH="$HOME/.cargo/bin:$PATH"

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
PROOF_DIR="$(cd "$SCRIPT_DIR/../adapters" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../../.." && pwd)"

VF_CH16_HOME="${VF_OUT_DIR:-$HOME/.verifast/toolchains/verifast-26.10-ch16}"
bash "$PROOF_DIR/verifast-patches/build.sh" "$VF_CH16_HOME"
VERIFAST_BIN="$VF_CH16_HOME/bin/verifast"
REFINEMENT_CHECKER_BIN="$VF_CH16_HOME/bin/refinement-checker"
export PATH="$VF_CH16_HOME/bin:$PATH"
export LD_LIBRARY_PATH="$VF_CH16_HOME/bin${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"

TOOLCHAIN="${VF_RUST_TOOLCHAIN:-nightly-2026-09-25}"
export RUSTUP_TOOLCHAIN="$TOOLCHAIN"
if [ -z "${RUSTC:-}" ]; then
  RUSTC="$(rustup which --toolchain "$TOOLCHAIN" rustc 2>/dev/null || which rustc)"
fi
HOST_TRIPLE="$("$RUSTC" -vV | sed -n 's/^host: //p')"
SYSROOT_DIR="${VF_SYSROOT_DIR:-$REPO_ROOT/library/target/vf_sysroot_iter_adapters}"
SYSROOT_LIB="${SYSROOT_LIB:-$SYSROOT_DIR/lib/rustlib/$HOST_TRIPLE/lib}"
if [ ! -f "$SYSROOT_LIB/libcore_noenum.rlib" ] || [ ! -f "$SYSROOT_LIB/libsafety.so" ]; then
  bash "$PROOF_DIR/build-sysroot.sh"
fi
RUSTC_ARGS="--edition=2024 --crate-type=lib --extern core=$SYSROOT_LIB/libcore_noenum.rlib --extern safety=$SYSROOT_LIB/libsafety.so -L dependency=$SYSROOT_LIB -Z force-unstable-if-unmarked -A warnings -C debug-assertions=on"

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
  local rel_file="$3"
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
ns = {"src": src}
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

echo "=== LAYER 1: VeriFast UB & Soundness Mutants (25 mutants across all 13 adapters) ==="

run_mutant "M01_cloned_get_unchecked_oob" "verifast" "verified/iter/adapters/cloned.rs" '
old = "let r = unsafe { try_get_unchecked(&mut self.it, idx) };"
new = "let r = unsafe { try_get_unchecked(&mut self.it, idx + 1) };"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove (idx + 1) < sz."

run_mutant "M02_copied_get_unchecked_oob" "verifast" "verified/iter/adapters/copied.rs" '
old = "let r = unsafe { try_get_unchecked(&mut self.it, idx) };"
new = "let r = unsafe { try_get_unchecked(&mut self.it, idx + 1) };"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove (idx + 1) < sz."

run_mutant "M03_enumerate_get_unchecked_oob" "verifast" "verified/iter/adapters/enumerate.rs" '
old = "let value = unsafe { try_get_unchecked(&mut self.iter, idx) };"
new = "let value = unsafe { try_get_unchecked(&mut self.iter, idx + 1) };"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove get_std_tuple_2__0(mk_std_tuple_2_(truncate_unsigned((idx + 1), 64)"

run_mutant "M04_fuse_get_unchecked_oob" "verifast" "verified/iter/adapters/fuse.rs" '
old = "let res = unsafe { try_get_unchecked(iter, idx) };"
new = "let res = unsafe { try_get_unchecked(iter, idx + 1) };"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove (idx + 1) < sz."

run_mutant "M05_map_get_unchecked_oob" "verifast" "verified/iter/adapters/map.rs" '
old = "let item = unsafe { try_get_unchecked(&mut self.iter, idx) };"
new = "let item = unsafe { try_get_unchecked(&mut self.iter, idx + 1) };"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove (idx + 1) < sz."

run_mutant "M06_skip_get_unchecked_oob" "verifast" "verified/iter/adapters/skip.rs" '
old = "try_get_unchecked(&mut self.iter, idx + self.n)"
new = "try_get_unchecked(&mut self.iter, idx + self.n + 1)"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove ((idx + get_iter::adapters::skip::Skip_n(s0)) + 1) < sz."

run_mutant "M07_step_by_original_step_zero" "verifast" "verified/iter/adapters/step_by.rs" '
old = "let res = unsafe { NonZero::new_unchecked(intrinsics::unchecked_add(self.step_minus_one, 1)) };"
new = "let res = unsafe { NonZero::new_unchecked(0) };"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove std::num::NonZero_valid(uintptr_t_typeid, 0)"

run_mutant "M08_take_spec_fold_oob" "verifast" "verified/iter/adapters/take.rs" '
old = "let val = unsafe { self.iter.__iterator_get_unchecked(i) };"
new = "let val = unsafe { self.iter.__iterator_get_unchecked(i + 1) };"
assert src.count(old) == 2
src = src.replace(old, new, 1)
' "Cannot prove (0_ + 1) < iter::tra_size(I_typeid, get_iter::adapters::take::Take_iter(self))."

run_mutant "M09_zip_get_unchecked_oob" "verifast" "verified/iter/adapters/zip.rs" '
old = "let res = unsafe { (self.a.__iterator_get_unchecked(idx), self.b.__iterator_get_unchecked(idx)) };"
new = "let res = unsafe { (self.a.__iterator_get_unchecked(idx + 1), self.b.__iterator_get_unchecked(idx)) };"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove ((get_iter::adapters::zip::Zip_index(s0) + idx) + 1) < sz_a."

run_mutant "M10_zip_next_double_slot" "verifast" "verified/iter/adapters/zip.rs" '
old = "            let i = self.index;\n            // since get_unchecked executes code which can panic we increment the counters beforehand\n            // so that the same index won\x27t be accessed twice, as required by TrustedRandomAccess\n            self.index += 1;"
new = "            let i = self.index;\n            // intentionally omit self.index += 1 to cause double slot access"
assert src.count(old) >= 1
src = src.replace(old, new, 1)
' "No matching heap chunks: iter::tra_slots<A>(t, id_a, get_iter::adapters::zip::Zip_index(mk_iter::adapters::zip::Zip("

run_mutant "M11_zip_next_back_double_tail" "verifast" "verified/iter/adapters/zip.rs" '
old = "            // Additionally this will ensure that the side-effects code won\x27t run a second time.\n            self.len -= 1;"
new = "            // intentionally omit self.len -= 1 to reuse tail slot"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove get_iter::adapters::zip::Zip_len(s0) < (sz_a0 - get_std::ops::Range_start(ra_iter_))."

run_mutant "M12_zip_spec_fold_unwrap_none" "verifast" "verified/lib.rs" '
old = "            next_counted(n) =>\n                <I>.trusted_len_owned(t, s1, n - 1) &*&\n                match r {\n                    Option::None => false,"
new = old.replace("Option::None => false,", "Option::None => true,")
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "is not an instance of constructor 'Option::None'"

run_mutant "M13_copied_spec_next_chunk_oob" "verifast" "verified/iter/adapters/copied.rs" '
old = "ptr::copy_nonoverlapping(self.as_ref().as_ptr(), raw_array.as_mut_ptr() as *mut T, N);"
new = "ptr::copy_nonoverlapping(self.as_ref().as_ptr(), raw_array.as_mut_ptr() as *mut T, N + 1);"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Potential arithmetic overflow. (Cannot prove (int_of_const(N_typeid) + 1) <= "

run_mutant "M14_filter_next_chunk_n_zero_bug153803" "verifast" "verified/iter/adapters/filter.rs" '
old = "//@ req thread_token(?t) &*& 0 < int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= usize::MAX &*& *self |-> ?s0 &*& <Filter<I, P>>.own(t, s0);"
new = "//@ req thread_token(?t) &*& 0 <= int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= usize::MAX &*& *self |-> ?s0 &*& <Filter<I, P>>.own(t, s0);"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove 0 < int_of_const(N_typeid)."

run_mutant "M15_filter_map_guard_drop_uninit" "verifast" "verified/iter/adapters/filter_map.rs" '
old = "self.array.get_unchecked_mut(..self.initialized).assume_init_drop();"
new = "self.array.get_unchecked_mut(..self.initialized + 1).assume_init_drop();"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Potential arithmetic overflow. (Cannot prove (get_iter::adapters::filter_map::next_chunk__Guard_initialized(v) + 1) <= "

run_mutant "M16_array_chunks_next_back_rem_oob" "verifast" "verified/iter/adapters/array_chunks.rs" '
old = "let rem = iter_len % N;"
new = "let rem = iter_len % N + 1;"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove std::result::is_err(array_typeid(iter::Iterator::Item_typeid(I_typeid), int_of_const(N_typeid)), array::IntoIter_type_info(iter::Iterator::Item_typeid(I_typeid), N_typeid), "

run_mutant "M17_array_chunks_fold_closure_oob" "verifast" "verified/iter/adapters/array_chunks.rs" '
old = "let idx = i + local;"
new = "let idx = i + local + 1;"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove ((bi + local) + 1) < sz_cl."

run_mutant "M18_map_windows_as_array_ref_oob" "verifast" "verified/iter/adapters/map_windows.rs" '
old = "let res = unsafe { &*self.buffer_ptr().add(self.start).cast() };"
new = "let res = unsafe { &*self.buffer_ptr().add(self.start + 1).cast() };"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' ", (start + 1), std::mem::MaybeUninit_type_info(T_typeid))).)"

run_mutant "M19_map_windows_push_copy_oob" "verifast" "verified/iter/adapters/map_windows.rs" '
old = "ptr::copy_nonoverlapping(buffer_mut_ptr.add(self.start + 1), buffer_mut_ptr, N - 1);"
new = "ptr::copy_nonoverlapping(buffer_mut_ptr.add(self.start + 2), buffer_mut_ptr, N - 1);"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove pointer_within_limits(ptr_add_(buffer_mut_ptr, (get_iter::adapters::map_windows::Buffer_start(s0) + 2), std::mem::MaybeUninit_type_info(T_typeid)))"

run_mutant "M20_map_windows_drop_uninit_slice" "verifast" "verified/iter/adapters/map_windows.rs" '
old = "self.buffer_mut_ptr().add(self.start).cast::<T>().cast_slice(N);"
new = "self.buffer_mut_ptr().add(self.start).cast::<T>().cast_slice(N + 1);"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "No matching heap chunks: [_]array_at_lft<T>(_, strip_pointer_metadata(initialized_part), ptr_len(initialized_part), _)"

run_mutant "M21_shared_borrow_keeps_iter_value" "verifast" "verified/iter/adapters/array_chunks.rs" '
old = "        //@ let it_ref = precreate_ref(&(*self).iter);\n"
new = old + "        //@ assert (*self).iter |-> ?it_before;\n"
assert src.count(old) == 1
src = src.replace(old, new, 1)
old = "        //@ open_full_borrow_content::<I>(t, &(*self).iter);\n        //@ div_rem_nonneg("
new = "        //@ open_full_borrow_content::<I>(t, &(*self).iter);\n        //@ assert (*self).iter |-> it_before;\n        //@ div_rem_nonneg("
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove v == get_iter::adapters::array_chunks::ArrayChunks_iter(s0)"

run_mutant "M22_len_is_function_of_iter_value" "verifast" "verified/iter/adapters/array_chunks.rs" '
old = "        //@ let it_ref = precreate_ref(&(*self).iter);\n"
new = old + "        //@ assert (*self).iter |-> ?it_before;\n"
assert src.count(old) == 1
src = src.replace(old, new, 1)
old = "        //@ open_full_borrow_content::<I>(t, &(*self).iter);\n        //@ div_rem_nonneg("
new = "        //@ open_full_borrow_content::<I>(t, &(*self).iter);\n        //@ assert iter_len == iter::iter_size_hint(it_before).0;\n        //@ div_rem_nonneg("
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove iter_len = get_std_tuple_2__0(iter::iter_size_hint(I_typeid, get_iter::adapters::array_chunks::ArrayChunks_iter(s0)))."

run_mutant "M23_spec_fold_needs_trusted_len_bound" "verifast" "verified/iter/adapters/zip.rs" '
old = "&*& [_]std::iter::trusted_len::<A>() &*& [_]std::iter::trusted_len::<B>() &*& <Acc>.own(t, init)"
new = "&*& [_]std::iter::trusted_len::<B>() &*& <Acc>.own(t, init)"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "No matching heap chunks: [_]std::iter::trusted_len<A>()"

run_mutant "M24_spec_fold_count_off_by_one" "verifast" "verified/iter/adapters/zip.rs" '
old = "upper - r_iter_.start <= na"
new = "upper - r_iter_.start - 1 <= na"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "Cannot prove 1 <= n."

echo ""
run_mutant "M25_take_spec_fold_needs_tra_bound" "verifast" "verified/iter/adapters/take.rs" '
old = "<iter::adapters::take::Take<I>>.own(t, self) &*& [_]std::iter::trusted_random_access::<I>() &*& <B>.own(t, init)"
new = "<iter::adapters::take::Take<I>>.own(t, self) &*& <B>.own(t, init)"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "No matching heap chunks: [_]std::iter::trusted_random_access<I>()"

echo "=== LAYER 2: refinement-checker Anti-Tampering Mutants (6 mutants) ==="

run_mutant "R01_step_by_body_tamper" "refinement-checker" "verified/iter/adapters/step_by.rs" '
old = "let res = unsafe { NonZero::new_unchecked(intrinsics::unchecked_add(self.step_minus_one, 1)) };"
new = "let res = unsafe { NonZero::new_unchecked(intrinsics::unchecked_add(self.step_minus_one, 2)) };"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "In function iter::adapters::step_by::StepBy::<I>::original_step, at command 10 of basic block 0 in the original crate"

run_mutant "R02_closure_body_tamper" "refinement-checker" "verified/iter/adapters/array_chunks.rs" '
old = "let idx = i + local;"
new = "let idx = i;"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "While checking that the command at 0:18 in the original program refines the command at 0:13 in the verified program: Command kinds do not match"

run_mutant "R03_drop_impl_tamper" "refinement-checker" "verified/iter/adapters/map_windows.rs" '
old = "self.buffer_mut_ptr().add(self.start).cast::<T>().cast_slice(N);"
new = "self.buffer_mut_ptr().add(self.start).cast::<T>().cast_slice(0);"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "The constants TyConstTerm ParamConstExpr N at original/iter/adapters/map_windows.rs"

run_mutant "R04_type_outlives_clause_tamper" "refinement-checker" "verified/iter/adapters/map_windows.rs" '
old = "    pub(in crate::iter) const fn new(iter: I, f: F) -> Self {"
new = "    pub(in crate::iter) const fn new(iter: I, f: F) -> Self where I: \x27static {"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "The two functions have a different number of clauses"

run_mutant "R05_const_generic_branch_tamper" "refinement-checker" "verified/iter/adapters/map_windows.rs" '
old = "let to_drop = if self.start == N {"
new = "let to_drop = if self.start == 0 {"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "In function iter::adapters::map_windows::Buffer::<T, N>::push, at command 13 of basic block 6 in the original crate"

run_mutant "R06_debug_assert_msg_tamper" "refinement-checker" "verified/iter/adapters/map_windows.rs" '
old = "std::panicking::panic(\"assertion failed: self.start + N <= 2 * N\");"
new = "std::panicking::panic(\"tampered\");"
assert src.count(old) >= 1
src = src.replace(old, new, 1)
' "Str Not tampered at verified/iter/adapters/map_windows.rs"

echo "=== LAYER 3: Explicit specs on safe methods of public traits (trusted-safe-trait-contracts.txt, 2 mutants) ==="

run_mutant "T01_trusted_list_drop_next_back" "verifast" "trusted-safe-trait-contracts.txt" '
old = "iter::DoubleEndedIterator::next_back\n"
assert src.count(old) == 1
src = src.replace(old, "", 1)
' "-trusted_safe_trait_contract iter::DoubleEndedIterator::next_back to accept it"

run_mutant "T02_unlisted_provided_method_spec" "verifast" "verified/lib.rs" '
old = "    pub trait DoubleEndedIterator: Iterator {\n"
new = old + "        fn vf_always_true(&self) -> bool\n        //@ req true;\n        //@ ens result == true;\n        {\n            true\n        }\n"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "-trusted_safe_trait_contract iter::DoubleEndedIterator::vf_always_true to accept it"

echo "=== LAYER 4: Misuse of trusted lemmas of std_extra.rsspec (3 mutants) ==="
# These are not bugs injected into the library code. Each one uses a trusted lemma of std_extra.rsspec the
# way an unsound proof would, and VeriFast must refuse. They keep the side conditions of those lemmas
# (TRUSTED-BASE.md) from being weakened unnoticed.

# S01: the `Copy` lemmas need the witness `is_copy::<T>()`. A function that reads a `T` out of a shared
# reference for an arbitrary `T` (it would duplicate a `Box`) does not have it.
run_mutant "S01_copy_lemma_without_is_copy" "verifast" "verified/lib.rs" '
src += """
mod vf_negative_s01 {
    unsafe fn copy_out<T>(r: &T) -> T
    //@ req thread_token(?t) &*& [_](<T>.share(?k, t, r)) &*& [?q]lifetime_token(k);
    //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& <T>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ std::marker::copy_share_open::<T>(k, t, r, q);
        let v = crate::ptr::read(r as *const T);
        //@ std::marker::copy_share_close::<T>(k, t, r);
        v
    }
}
"""
' "No matching heap chunks: [_]std::marker::is_copy<T>()"

# S02: `Copied::__iterator_get_unchecked` copies an element out of a shared reference, so its contract
# requires `is_copy::<T>()`. Without the witness in the contract the body must not verify.
run_mutant "S02_copied_get_unchecked_without_is_copy" "verifast" "verified/iter/adapters/copied.rs" '
old = "    //@ req thread_token(?t) &*& [_]std::marker::is_copy::<T>() &*& [?qa]lifetime_token(\x27a) &*& *self |-> ?s0 &*& std::iter::tra_active::<I>(t, s0.it, ?id, ?sz)"
new = "    //@ req thread_token(?t) &*& [?qa]lifetime_token(\x27a) &*& *self |-> ?s0 &*& std::iter::tra_active::<I>(t, s0.it, ?id, ?sz)"
assert src.count(old) == 1
src = src.replace(old, new, 1)
' "No matching heap chunks: [_]std::marker::is_copy<T>()"

# S03: the payload of an `Option<T>` may be viewed as a `MaybeUninit<T>` and must be given back unchanged.
# Writing another value through the view and closing it would change the `Option` behind a `*l |-> v` chunk.
run_mutant "S03_option_payload_overwrite" "verifast" "verified/lib.rs" '
src += """
mod vf_negative_s03 {
    use crate::mem::MaybeUninit;
    unsafe fn overwrite<T>(l: *mut Option<T>, x: MaybeUninit<T>)
    //@ req *l |-> ?v;
    //@ ens *l |-> v;
    //@ on_unwind_ens false;
    {
        //@ std::option::Option_Some_0_offset_within_limits::<T>(l);
        let p: *const MaybeUninit<T> =
            (l as *const Option<T>).byte_add(core::mem::offset_of!(Option<T>, Some.0)).cast();
        //@ std::option::open_Option_payload_as_MaybeUninit::<T>(l);
        crate::ptr::write(p as *mut MaybeUninit<T>, x);
        //@ std::option::close_Option_payload_as_MaybeUninit::<T>(l);
    }
}
"""
' "Cannot prove x == mu"

echo ""
echo "============================================"
echo "NEGATIVE SUITE SUMMARY: $PASS passed (rejected), $FAIL failed"
echo "============================================"
# Every mutant must have run and been rejected: a mutant that is skipped or removed must not go unnoticed.
[ "$FAIL" -eq 0 ] && [ "$PASS" -eq 36 ]
