#!/usr/bin/env bash
# Negative regression suite for Challenge 17 (core::slice).
# Applies 39 mutations that VeriFast must reject and 5 that refinement-checker must reject.
# Before the mutants, VeriFast and refinement-checker run on the unmutated proof (baseline_vf, baseline_rc)
# and must succeed; otherwise the suite fails and no mutant is counted.
# What "reject" means here (see run_mutant below and README.md):
# - every mutant: the tool exits non-zero and its output has neither "error[E" nor "aborting due to"
#   (the two markers used to detect a rustc compile error);
# - vf_01 to vf_39: the first line containing "error:" must also contain the mutant's expected substring;
# - rc_01 to rc_05: the output must contain each of the mutant's expected substrings.
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
POS_DIR="$(cd "$SCRIPT_DIR/../mod.rs" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../../.." && pwd)"

# 1. Ensure original/slice/{mod,raw,rotate}.rs match library/core/src/slice/
for f in mod.rs raw.rs rotate.rs; do
  if ! diff -u "$POS_DIR/original/slice/$f" "$REPO_ROOT/library/core/src/slice/$f"; then
    echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
    exit 1
  fi
done

# 2. Build/cache patched VeriFast 26.10 and standalone core sysroot (self-contained for negative CI job)
VF_OUT_DIR="${VF_OUT_DIR:-$HOME/.verifast/toolchains/verifast-26.10-ch17}"
bash "$POS_DIR/verifast-patches/build.sh" "$VF_OUT_DIR"
bash "$POS_DIR/build-sysroot.sh"

TOOLCHAIN="${VF_RUST_TOOLCHAIN:-nightly-2026-09-25}"
RUSTC="$(rustup which --toolchain "$TOOLCHAIN" rustc)"
HOST_TRIPLE="$("$RUSTC" -vV | sed -n 's/^host: //p')"
RUST_TOOLCHAIN_LIB="$("$RUSTC" --print sysroot)/lib"
SYSROOT_DIR="${VF_SYSROOT_DIR:-$REPO_ROOT/library/target/vf_sysroot_slice_mod}"
LIB_DIR="$SYSROOT_DIR/lib/rustlib/$HOST_TRIPLE/lib"
VF_BIN="$VF_OUT_DIR/bin"

export LD_LIBRARY_PATH="$VF_BIN:$RUST_TOOLCHAIN_LIB${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"

python3 - "$POS_DIR" "$VF_BIN" "$LIB_DIR" <<'PY'
import concurrent.futures
import os
import shutil
import subprocess
import sys
import tempfile

pos_dir, vf_bin, lib_dir = sys.argv[1], sys.argv[2], sys.argv[3]

# Each mutant: (id, mode, rel_file, old_snippet, new_snippet, occurrence_index_or_None, expected_substring)
# mode == "vf": must fail VeriFast verification (valid Rust, rejected by VeriFast proof check)
# mode == "rc": must fail refinement-checker (valid Rust, rejected by MIR refinement check)
MUTANTS = [
    # --- 39 VeriFast mutants ---
    (
        "vf_01_split_at_unchecked_oob",
        "vf",
        "verified/slice/mod.rs",
        "unsafe { (from_raw_parts(ptr, mid), from_raw_parts(ptr.add(mid), unchecked_sub(len, mid))) }",
        "unsafe { (from_raw_parts(ptr, mid), from_raw_parts(ptr.add(mid), len)) }",
        None,
        "Cannot prove pointer_within_limits(ptr_add_(ptr_add_(ptr, mid, T_typeid), len, T_typeid))",
    ),
    (
        "vf_02_split_at_mut_unchecked_alias",
        "vf",
        "verified/slice/mod.rs",
        "                from_raw_parts_mut(ptr, mid),\n                from_raw_parts_mut(ptr.add(mid), unchecked_sub(len, mid)),",
        "                from_raw_parts_mut(ptr, mid),\n                from_raw_parts_mut(ptr, unchecked_sub(len, mid)),",
        None,
        "No matching heap chunks: array<T>(",
    ),
    (
        "vf_03_swap_unchecked_oob",
        "vf",
        "verified/slice/mod.rs",
        "ptr::swap(ptr.add(a), ptr.add(b));",
        "ptr::swap(ptr.add(a + 1), ptr.add(b));",
        None,
        "No matching heap chunks: points_to<T>(ptr_add_(ptr, (a + 1), T_typeid), _)",
    ),
    (
        "vf_04_as_chunks_unchecked_bad_len",
        "vf",
        "verified/slice/mod.rs",
        "        // SAFETY: We cast a slice of `new_len * N` elements into\n        // a slice of `new_len` many `N` elements chunks.\n        unsafe { from_raw_parts(self.as_ptr().cast(), new_len) }",
        "        // SAFETY: We cast a slice of `new_len * N` elements into\n        // a slice of `new_len` many `N` elements chunks.\n        unsafe { from_raw_parts(self.as_ptr().cast(), self.len()) }",
        None,
        "sizeof(array_typeid(T_typeid, int_of_const(N_typeid)))) <= 9223372036854775807",
    ),
    (
        "vf_05_first_chunk_mut_off_by_one",
        "vf",
        "verified/slice/mod.rs",
        "        if self.len() < N {\n            None\n        } else {\n            //@ slice_full_borrow_to_prefix_array::<T, N>(k, q, t, self, (strip_pointer_metadata(self as pointer) as *T) as *[T; N]);",
        "        if false && self.len() < N {\n            None\n        } else {\n            //@ slice_full_borrow_to_prefix_array::<T, N>(k, q, t, self, (strip_pointer_metadata(self as pointer) as *T) as *[T; N]);",
        None,
        "Cannot prove int_of_const(N_typeid) <= ptr_len(self).",
    ),
    (
        "vf_06_as_chunks_zero_chunk_size",
        "vf",
        "verified/slice/mod.rs",
        'assert!(N != 0, "chunk size must be non-zero");',
        '// MUTANT: removed N != 0 check',
        0,
        "Cannot prove 0 < int_of_const(N_typeid).",
    ),
    (
        "vf_07_as_flattened_zst_overflow",
        "vf",
        "verified/slice/mod.rs",
        '            self.len().checked_mul(N).expect("slice len overflow")',
        '            unsafe { self.len().unchecked_mul(N) }',
        0,
        "* int_of_const(N_typeid)) <= 18446744073709551615",
    ),
    (
        "vf_08_as_simd_skip_size_assert",
        "vf",
        "verified/slice/mod.rs",
        "        assert_eq!(size_of::<Simd<T, LANES>>(), size_of::<[T; LANES]>());\n\n        //@ std::simd_align_to_share_sound::<T, LANES>();",
        "        // MUTANT: removed SIMD size assert\n\n        //@ std::simd_align_to_share_sound::<T, LANES>();",
        None,
        "Cannot prove sizeof(std::simd::Simd_type_info(T_typeid, LANES_typeid)) = (sizeof(T_typeid) * int_of_const(LANES_typeid))",
    ),
    (
        "vf_09_get_disjoint_mut_skip_validation",
        "vf",
        "verified/slice/mod.rs",
        "        get_disjoint_check_valid(&indices, self.len())?;",
        "        // MUTANT: skipped disjointness & bounds validation",
        None,
        "Cannot prove std::list_all_in_bounds(I_typeid, Array_elems(I_typeid, N_typeid, indices), ptr_len(self))",
    ),
    (
        "vf_10_copy_from_slice_skip_len_check",
        "vf",
        "verified/slice/mod.rs",
        "    if dest.len() != src.len() {\n        len_mismatch_fail(dest.len(), src.len());\n    }",
        "    if false && dest.len() != src.len() {\n        len_mismatch_fail(dest.len(), src.len());\n    }",
        None,
        "No matching heap chunks: [_]array<T>(",
    ),
    (
        "vf_11_copy_within_oob_dest",
        "vf",
        "verified/slice/mod.rs",
        "            let dest_ptr = ptr.add(dest);",
        "            let dest_ptr = ptr.add(dest).add(1);",
        None,
        "Cannot prove pointer_within_limits(ptr_add_(ptr_add_(ptr, dest, T_typeid), 1, T_typeid))",
    ),
    (
        "vf_12_swap_with_slice_skip_len_assert",
        "vf",
        "verified/slice/mod.rs",
        '        assert!(self.len() == other.len(), "destination and source slices have different lengths");',
        '        // MUTANT: removed slice length equality assertion',
        None,
        "No matching heap chunks: array<T>(",
    ),
    (
        "vf_13_binary_search_by_oob_mid",
        "vf",
        "verified/slice/mod.rs",
        "            let mid = base + half;",
        "            let mid = base + size;",
        None,
        "Cannot prove (base + size0) < ptr_len(self).",
    ),
    (
        "vf_14_partition_dedup_by_alias",
        "vf",
        "verified/slice/mod.rs",
        "let prev_ptr_write = ptr.add(next_write - 1);",
        "let prev_ptr_write = ptr.add(next_write);",
        None,
        "Cannot prove pointer_within_limits(ptr_add_(ptr, next_write, T_typeid))",
    ),
    (
        "vf_15_rotate_gcd_oob",
        "vf",
        "verified/slice/rotate.rs",
        "    let x = unsafe { mid.sub(left) };",
        "    let x = unsafe { mid.sub(left + 1) };",
        None,
        "Cannot prove pointer_within_limits(ptr_add_(mid, (0 - (left + 1)), T_typeid))",
    ),
    (
        "vf_16_rotate_swap_oob",
        "vf",
        "verified/slice/rotate.rs",
        "                    ptr::swap_nonoverlapping(mid.sub(right), mid, right);",
        "                    ptr::swap_nonoverlapping(mid.sub(right), mid.add(1), right);",
        None,
        "Cannot prove pointer_within_limits(ptr_add_(mid2, 1, T_typeid))",
    ),
    # Soundness: the slice validity lemmas must not turn a ghost-closed empty `array_share` at address 0 into `false`;
    # they require `std::ptr::ref_valid`, which ghost code cannot produce.
    (
        'vf_17_forged_empty_share_validity',
        "vf",
        "verified/lib.rs",
        "lem close_slice_ref_own<'a, T>(t: thread_id_t, s: &'a [T])\n",
        "lem forged_empty_share_validity<T>(k: lifetime_t, t: thread_id_t, s: *[T])\n    req s.len() == 0 &*& (strip_pointer_metadata(s as pointer) as *T) == 0;\n    ens false;\n{\n    close array_share::<T>(k, t, strip_pointer_metadata(s as pointer) as *T, 0);\n    leak array_share::<T>(k, t, strip_pointer_metadata(s as pointer) as *T, 0);\n    std::slice_share_valid::<T>(k, t, s);\n}\n\nlem close_slice_ref_own<'a, T>(t: thread_id_t, s: &'a [T])\n",
        None,
        "Cannot prove std::ptr::ref_valid(slice_typeid(T_typeid), s)",
    ),
    # Soundness: the slice validity lemmas must not turn a ghost-closed empty `array` at address 0 into `false`;
    # they require `std::ptr::ref_valid`, which ghost code cannot produce.
    (
        'vf_18_forged_empty_array_validity',
        "vf",
        "verified/lib.rs",
        "lem close_slice_ref_own<'a, T>(t: thread_id_t, s: &'a [T])\n",
        "lem forged_empty_array_validity<T>(k: lifetime_t, t: thread_id_t, s: *[T])\n    req s.len() == 0 &*& (strip_pointer_metadata(s as pointer) as *T) == 0;\n    ens false;\n{\n    close array::<T>(strip_pointer_metadata(s as pointer) as *T, 0, nil);\n    std::slice_array_valid::<T>(s);\n}\n\nlem close_slice_ref_own<'a, T>(t: thread_id_t, s: &'a [T])\n",
        None,
        "Cannot prove std::ptr::ref_valid(slice_typeid(T_typeid), s)",
    ),
    # Soundness: the slice validity lemmas must not turn a full borrow of an empty slice at address 0 (obtainable with `borrow`) into `false`;
    # they require `std::ptr::ref_valid`, which ghost code cannot produce.
    (
        'vf_19_forged_empty_borrow_validity',
        "vf",
        "verified/lib.rs",
        "lem close_slice_ref_own<'a, T>(t: thread_id_t, s: &'a [T])\n",
        "lem forged_empty_borrow_validity<T>(k: lifetime_t, t: thread_id_t, s: *[T])\n    req s.len() == 0 &*& (strip_pointer_metadata(s as pointer) as *T) == 0 &*& full_borrow(k, <[T]>.full_borrow_content(t, s));\n    ens false;\n{\n    std::slice_mut_valid::<T>(k, t, s);\n}\n\nlem close_slice_ref_own<'a, T>(t: thread_id_t, s: &'a [T])\n",
        None,
        "Cannot prove std::ptr::ref_valid(slice_typeid(T_typeid), s)",
    ),
    # Soundness: a local array's ownership must not come back while a share of it for a live
    # lifetime (here 'static) is still around; `end_local_array_share` requires `[_]lifetime_dead_token(k)`.
    (
        'vf_20_local_share_end_while_alive',
        "vf",
        "verified/lib.rs",
        "lem close_slice_ref_own<'a, T>(t: thread_id_t, s: &'a [T])\n",
        "lem local_share_end_while_alive<N>(t: thread_id_t, l: *[u8; N])\n    req ref_readonly_end_token(l, ?x, ?f0) &*& std::ptr::ref_valid::<[u8; N]>(l) == true &*& *l |-> ?arr &*& <[u8; N]>.own(t, arr);\n    ens ref_readonly_end_token(l, x, f0) &*& *l |-> arr &*& <[u8; N]>.own(t, arr) &*& [_]array_share::<u8>('static, t, l as *u8, int_of_const(typeid(N)));\n{\n    produce_lifetime_token_static();\n    std::begin_local_array_share::<u8, N>('static, t, l);\n    std::end_local_array_share::<u8, N>('static, t, l);\n}\n\nlem close_slice_ref_own<'a, T>(t: thread_id_t, s: &'a [T])\n",
        None,
        "No matching heap chunks: [_]lifetime_dead_token(lft_of('static_typeid))",
    ),
    # Soundness: the byte -> `MaybeUninit<T>` conversion must not mint `*p |-> _` chunks for a ZST
    # out of an empty byte range (twice at the same address); it requires `0 < size_of::<T>()`.
    (
        'vf_21_zst_maybe_uninit_twice',
        "vf",
        "verified/lib.rs",
        "lem close_slice_ref_own<'a, T>(t: thread_id_t, s: &'a [T])\n",
        "lem zst_maybe_uninit_twice<T>(p: *std::mem::MaybeUninit<T>)\n    req std::mem::size_of::<T>() == 0 &*& (p as usize) % std::mem::align_of::<T>() == 0 &*& pointer_within_limits(p as *u8) == true;\n    ens *p |-> _ &*& *p |-> _;\n{\n    close array_::<u8>(p as *u8, 0, nil);\n    std::u8s_to_MaybeUninit::<T>(p);\n    close array_::<u8>(p as *u8, 0, nil);\n    std::u8s_to_MaybeUninit::<T>(p);\n}\n\nlem close_slice_ref_own<'a, T>(t: thread_id_t, s: &'a [T])\n",
        None,
        "Cannot prove 0 < sizeof(T_typeid)",
    ),
    # Soundness: the value pinned by `array_local_shared_nth` is the referent's value only while the lifetime is
    # alive, so `Clone::clone` (like `is_in_bounds` / `is_overlapping`) requires a fraction of its token.
    (
        'vf_22_disjoint_clone_without_live_lifetime',
        "vf",
        "verified/slice/mod.rs",
        "                        let idx = indices.get_unchecked(i).clone();\n                        //@ end_lifetime(k_i);\n",
        "                        let idx_ref = indices.get_unchecked(i);\n                        //@ end_lifetime(k_i);\n                        let idx = idx_ref.clone();\n",
        None,
        "No matching heap chunks: [_]lifetime_token(k_i)",
    ),
    # Soundness: an empty (or ZST) array share can be closed at any address, so the reference-initialization lemma
    # must not accept a slice pointer that ghost code made up (here: length 0 at address 0); it requires
    # `std::ptr::ref_valid` for the slice reference.
    (
        'vf_23_forged_null_array_ref',
        "vf",
        "verified/lib.rs",
        "lem close_slice_ref_own<'a, T>(t: thread_id_t, s: &'a [T])\n",
        "lem forged_null_array_ref<T, N>(k: lifetime_t, t: thread_id_t, s: *[T], a: *[T; N])\n    req int_of_const(typeid(N)) == 0 &*& s.len() == 0 &*& (strip_pointer_metadata(s as pointer) as *T) == 0 &*& (a as *T) == 0;\n    ens [_]ref_initialized(a) &*& (a as *T) == 0;\n{\n    close array_share::<T>(k, t, a as *T, 0);\n    leak array_share::<T>(k, t, a as *T, 0);\n    std::array_share_ref_init::<T, N>(k, t, s, 0, a);\n    leak ref_precreated_token(a, a);\n}\n\nlem close_slice_ref_own<'a, T>(t: thread_id_t, s: &'a [T])\n",
        None,
        'Cannot prove std::ptr::ref_valid(slice_typeid(T_typeid), s)',
    ),
    # Soundness: stock `array_to_Array` builds `*l |-> arr` for an empty `[I; 0]` at any address within limits, also a
    # misaligned one, so the local-array share lemma (which ensures an aligned address) requires
    # `std::ptr::ref_valid` for the reference `l` or for the place it was created from.
    (
        'vf_24_forged_misaligned_local_share',
        "vf",
        "verified/lib.rs",
        "lem close_slice_ref_own<'a, T>(t: thread_id_t, s: &'a [T])\n",
        "lem forged_misaligned_local_share<I, N>(t: thread_id_t, l: *[I; N])\n    req ref_readonly_end_token(l, ?x, ?f0) &*& int_of_const(typeid(N)) == 0 &*& pointer_within_limits(l as *I) == true &*& (l as *I) != 0 &*&\n        (l as *I) as usize % std::mem::align_of::<I>() != 0;\n    ens false;\n{\n    close array::<I>(l as *I, 0, nil);\n    array_to_Array::<I, N>(l);\n    std::Array_elems_Array_of_elems::<I, N>(nil);\n    close foreach(nil, own::<I>(t));\n    close std::Array_own::<I, N>()(t, Array_of_elems::<I, N>(nil));\n    produce_lifetime_token_static();\n    std::begin_local_array_share::<I, N>('static, t, l);\n}\n\nlem close_slice_ref_own<'a, T>(t: thread_id_t, s: &'a [T])\n",
        None,
        "Cannot prove std::ptr::ref_valid(array_typeid(I_typeid, int_of_const(N_typeid)), l) || std::ptr::ref_valid(",
    ),
    # --- GetDisjointMutIndex impls, checked against the trait's specification (VeriFast patch 05) ---
    (
        "vf_25_gdmi_usize_overlapping_negated",
        "vf",
        "verified/slice/mod.rs",
        "let r = *self == *other;",
        "let r = *self != *other;",
        None,
        ") <==> std::slice_index_overlapping(uintptr_t_typeid, std::shared_ref_value(uintptr_t_typeid, k1, t, self)",
    ),
    (
        "vf_26_gdmi_range_overlapping_off_by_one",
        "vf",
        "verified/slice/mod.rs",
        "let r = (self.start < other.end) & (other.start < self.end);",
        "let r = (self.start <= other.end) & (other.start < self.end);",
        None,
        "Cannot prove get_std::ops::Range_start(std::shared_ref_value(std::ops::Range_type_info(uintptr_t_typeid), k2, t, other)) < get_std::ops::Range_end(",
    ),
    (
        "vf_27_gdmi_range_inclusive_in_bounds_off_by_one",
        "vf",
        "verified/slice/mod.rs",
        "let r = (self.start <= self.end) & (self.end < len);",
        "let r = (self.start <= self.end) & (self.end <= len);",
        None,
        "Cannot prove get_std::ops::RangeInclusive_end(std::shared_ref_value(std::ops::RangeInclusive_type_info(uintptr_t_typeid), k, t, self)) <= len <==> std::slice_index_in_bounds(",
    ),
    (
        # The impl's own contract no longer says anything about the result; the body still satisfies it, so only
        # the check of the impl against the trait's specification can reject this.
        "vf_28_gdmi_impl_contract_weaker_than_trait",
        "vf",
        "verified/slice/mod.rs",
        "    //@ ens [q]lifetime_token(k) &*& result == std::slice_index_in_bounds::<usize>(std::shared_ref_value::<usize>(k, t, self), len);",
        "    //@ ens [q]lifetime_token(k);",
        None,
        "Cannot prove result <==> std::slice_index_in_bounds(Self_typeid, std::shared_ref_value(Self_typeid, k, t, self), len)",
    ),
    (
        # The core::range::Range impl passes the same converted range twice.
        "vf_29_gdmi_core_range_overlapping_self",
        "vf",
        "verified/slice/mod.rs",
        # The lemma call that precedes it is moved to `a` as well, so that the reborrow of `&a` verifies and
        # VeriFast reaches the check of the result.
        '        //@ std::immut_local_ref_initialized_Range_usize(&b);\n        //@ let kr = begin_lifetime();\n        //@ std::begin_local_share_Range_usize(kr, t, &a);\n        //@ std::begin_local_share_Range_usize(kr, t, &b);\n        //@ close std::lft_token_unless_eq(kr, kr);\n        let r = a.is_overlapping(&b);\n',
        '        //@ std::immut_local_ref_initialized_Range_usize(&a);\n        //@ let kr = begin_lifetime();\n        //@ std::begin_local_share_Range_usize(kr, t, &a);\n        //@ std::begin_local_share_Range_usize(kr, t, &b);\n        //@ close std::lft_token_unless_eq(kr, kr);\n        let r = a.is_overlapping(&a);\n',
        None,
        "Cannot prove r <==> std::slice_index_overlapping(std::range::Range_type_info(uintptr_t_typeid), std::shared_ref_value(std::range::Range_type_info(uintptr_t_typeid), k1, t, self)",
    ),
    (
        "vf_30_gdmi_core_range_inclusive_contract_weaker_than_trait",
        "vf",
        "verified/slice/mod.rs",
        "    //@ ens [q]lifetime_token(k) &*& result == std::slice_index_in_bounds::<std::range::RangeInclusive<usize>>(std::shared_ref_value::<std::range::RangeInclusive<usize>>(k, t, self), len);",
        "    //@ ens [q]lifetime_token(k);",
        None,
        "Cannot prove result <==> std::slice_index_in_bounds(Self_typeid, std::shared_ref_value(Self_typeid, k, t, self), len)",
    ),
    (
        # Soundness: the local's points-to fraction comes back only after the share's lifetime has ended.
        "vf_31_gdmi_local_share_end_while_alive",
        "vf",
        "verified/slice/mod.rs",
        "        //@ end_lifetime(kr);\n        //@ std::end_local_share_Range_usize(kr, t, &r);",
        "        //@ std::end_local_share_Range_usize(kr, t, &r);",
        None,
        "No matching heap chunks: [_]lifetime_dead_token(kr)",
    ),
    # Soundness: the share lemmas for a local `Range<usize>` give no `ref_initialized` for the local's own place.
    # With one, `reborrow_ref_` would make `&r` the place pointer itself, and that reference would stay readable
    # after the share has ended and the local has been written through a raw pointer.
    (
        "vf_32_local_share_reference_outlives_share",
        "vf",
        "verified/slice/mod.rs",
        "/// This checks every index against each other, and against `len`.\n",
        "unsafe fn stale_local_ref(mut r: crate::ops::Range<usize>) -> usize\n//@ req thread_token(?t);\n//@ ens thread_token(t);\n{\n    let p = &raw mut r;\n    //@ let k = begin_lifetime();\n    //@ std::begin_local_share_Range_usize(k, t, &r);\n    //@ reborrow_ref_(&r);\n    let s = &r;\n    //@ end_lifetime(k);\n    //@ std::end_local_share_Range_usize(k, t, &r);\n    //@ open_points_to(&r);\n    (*p).start = 7;\n    let v = s.start;\n    //@ close_points_to(&r);\n    v\n}\n\n/// This checks every index against each other, and against `len`.\n",
        None,
        "No matching heap chunks: [_]ref_initialized<std::ops::Range<usize>>(r_addr)",
    ),
    # Soundness: the share lemma for a local array works on a shared reference created with `precreate_ref` and
    # `init_ref_readonly`, not on the array's own place: it requires that reference's `ref_readonly_end_token`.
    (
        "vf_33_local_array_share_of_a_place",
        "vf",
        "verified/slice/mod.rs",
        "                        //@ let p_i = precreate_ref(&indices);\n                        //@ init_ref_readonly(p_i, 1/2);\n                        //@ std::begin_local_array_share::<I, N>(k_i, t, p_i);\n",
        "                        //@ let p_i = &indices;\n                        //@ std::begin_local_array_share::<I, N>(k_i, t, p_i);\n",
        None,
        "No matching heap chunks: ref_readonly_end_token",
    ),
    # Memory safety: `ptr::swap_nonoverlapping` requires aligned pointers. `swap_with_slice` gets the alignment of
    # each slice from `slice_array_valid`; without the fact for `other` the call must not verify.
    (
        "vf_34_swap_with_slice_alignment_not_shown",
        "vf",
        "verified/slice/mod.rs",
        "        //@ std::slice_array_valid::<T>(self);\n        //@ std::slice_array_valid::<T>(other);\n        unsafe {\n            ptr::swap_nonoverlapping(",
        "        //@ std::slice_array_valid::<T>(self);\n        unsafe {\n            ptr::swap_nonoverlapping(",
        None,
        "%(get_pointer_address($_16), alignof(T_typeid)) = 0",
    ),
    # Soundness: ghost code can pass an integer literal as the array length. The trusted layout lemma must not
    # state a bound that is false for a literal above `usize::MAX`.
    (
        "vf_35_array_layout_literal_above_usize_max",
        "vf",
        "verified/lib.rs",
        "lem close_slice_ref_own<'a, T>(t: thread_id_t, s: &'a [T])\n",
        "lem array_layout_false()\n    req true;\n    ens false;\n{\n    std::array_type_layout::<u8, 18446744073709551616>();\n}\n\nlem close_slice_ref_own<'a, T>(t: thread_id_t, s: &'a [T])\n",
        None,
        "Cannot prove false.",
    ),
    # Soundness: `array_share_ref_init` makes the array reference the place pointer itself. It must not accept a
    # place that the function owns and a slice pointer that the function made up: the reference would stay
    # readable after the share has ended and the place has been written. It requires `std::ptr::ref_valid`.
    (
        "vf_36_array_ref_of_an_owned_place",
        "vf",
        "verified/slice/mod.rs",
        "/// This checks every index against each other, and against `len`.\n",
        "unsafe fn stale_ref_via_array_share_ref_init(p: *mut crate::ops::Range<usize>, s: *const [crate::ops::Range<usize>]) -> usize\n//@ req thread_token(?t) &*& *p |-> ?v0 &*& p as usize != 0 &*& (p as usize) % std::mem::align_of::<std::ops::Range<usize>>() == 0 &*& s.len() == 1 &*& (strip_pointer_metadata(s as pointer) as *std::ops::Range<usize>) == p;\n//@ ens thread_token(t) &*& *p |-> ?v1;\n{\n    //@ let k = begin_lifetime();\n    //@ std::begin_local_share_Range_usize(k, t, p);\n    //@ close array_share::<std::ops::Range<usize>>(k, t, p + 1, 0);\n    //@ leak array_share::<std::ops::Range<usize>>(k, t, p + 1, 0);\n    //@ close array_share::<std::ops::Range<usize>>(k, t, p, 1);\n    //@ leak array_share::<std::ops::Range<usize>>(k, t, p, 1);\n    //@ std::array_share_ref_init::<std::ops::Range<usize>, 1>(k, t, s, 0, p as *[std::ops::Range<usize>; 1]);\n    let r: &[crate::ops::Range<usize>; 1] = &*(p as *const [crate::ops::Range<usize>; 1]);\n    //@ end_lifetime(k);\n    //@ std::end_local_share_Range_usize(k, t, p);\n    //@ open_points_to(p);\n    (*p).start = 7;\n    let q = r as *const [crate::ops::Range<usize>; 1] as *const crate::ops::Range<usize>;\n    let v = (*q).start;\n    //@ close_points_to(p);\n    v\n}\n\n/// This checks every index against each other, and against `len`.\n",
        None,
        "Cannot prove std::ptr::ref_valid(slice_typeid(",
    ),
    # Memory safety: `first_chunk` gets the non-null, aligned address that `array_share_ref_init` requires from
    # `slice_share_valid`; without that fact the reference must not be created.
    (
        "vf_37_first_chunk_ref_without_slice_validity",
        "vf",
        "verified/slice/mod.rs",
        "            //@ std::slice_share_valid::<T>(k, t, self);\n            //@ let p = strip_pointer_metadata(self as pointer) as *T;\n            //@ array_share_split::<T>(k, t, p, self.len(), int_of_const(typeid(N)));\n",
        "            //@ let p = strip_pointer_metadata(self as pointer) as *T;\n            //@ array_share_split::<T>(k, t, p, self.len(), int_of_const(typeid(N)));\n",
        None,
        "Cannot prove !(strip_pointer_metadata(self) = null_pointer)",
    ),
    # Soundness: as vf_31, for the `RangeInclusive<usize>` lemmas.
    (
        "vf_38_gdmi_local_share_inclusive_end_while_alive",
        "vf",
        "verified/slice/mod.rs",
        "        //@ end_lifetime(kr);\n        //@ std::end_local_share_RangeInclusive_usize(kr, t, &r);",
        "        //@ std::end_local_share_RangeInclusive_usize(kr, t, &r);",
        None,
        "No matching heap chunks: [_]lifetime_dead_token(kr)",
    ),
    # Memory safety: as vf_34, for the first pointer of `ptr::swap_nonoverlapping`.
    (
        "vf_39_swap_with_slice_alignment_of_self_not_shown",
        "vf",
        "verified/slice/mod.rs",
        "        //@ std::slice_array_valid::<T>(self);\n        //@ std::slice_array_valid::<T>(other);\n        unsafe {\n            ptr::swap_nonoverlapping(",
        "        //@ std::slice_array_valid::<T>(other);\n        unsafe {\n            ptr::swap_nonoverlapping(",
        None,
        "%(get_pointer_address($_14), alignof(T_typeid)) = 0",
    ),
    # --- 5 refinement-checker anti-tampering mutants ---
    # rc_01: the checker reports the mismatch at the bounds check that precedes the indexed place (the
    # operands `i` and `0` of the `<` differ), so this mutant does not by itself exercise the comparison of
    # `PlaceElement::Index` operands.
    (
        "rc_01_revswap_index_tamper",
        "rc",
        "verified/slice/mod.rs",
        "mem::swap(&mut a[i], &mut b[n - 1 - i]);",
        "mem::swap(&mut a[0], &mut b[n - 1 - i]);",
        None,
        ("In function slice::<impl [T]>::reverse::revswap, at command", "are not equal"),
    ),
    (
        "rc_02_rotate_left_mid_tamper",
        "rc",
        "verified/slice/mod.rs",
        "rotate::ptr_rotate(mid, p.add(mid), k);",
        "rotate::ptr_rotate(mid, p, k);",
        0,
        ("The constants FnDef std::ptr::mut_ptr::<impl *mut T>::add", "are not equal"),
    ),
    (
        "rc_03_copy_from_slice_drop_copy",
        "rc",
        "verified/slice/mod.rs",
        "        ptr::copy_nonoverlapping(src.as_ptr(), dest.as_mut_ptr(), dest.len());",
        "        let _ = (src.as_ptr(), dest.as_mut_ptr(), dest.len());",
        None,
        ("Terminator kinds do not match", "fn slice::copy_from_slice_impl("),
    ),
    (
        "rc_04_swap_with_slice_drop_swap",
        "rc",
        "verified/slice/mod.rs",
        "            ptr::swap_nonoverlapping(self.as_mut_ptr(), other.as_mut_ptr(), self.len());",
        "            let _ = (self.as_mut_ptr(), other.as_mut_ptr(), self.len());",
        None,
        ("Terminator kinds do not match", "fn slice::<impl [T]>::swap_with_slice("),
    ),
    (
        "rc_05_get_disjoint_mut_bypass_check",
        "rc",
        "verified/slice/mod.rs",
        "        get_disjoint_check_valid(&indices, self.len())?;",
        "        if false { get_disjoint_check_valid(&indices, self.len())?; }",
        None,
        ("In function slice::<impl [T]>::get_disjoint_mut, cannot prove that",),
    ),
]

def apply_mutation(path, old, new, occ):
    text = open(path).read()
    cnt = text.count(old)
    if occ is None:
        assert cnt == 1, f"Expected 1 occurrence of {old!r} in {path}, found {cnt}"
        text = text.replace(old, new, 1)
    else:
        assert cnt > occ, f"Expected >{occ} occurrences of {old!r} in {path}, found {cnt}"
        parts = text.split(old)
        text = old.join(parts[: occ + 1]) + new + old.join(parts[occ + 1 :])
    open(path, "w").write(text)

def run_mutant(spec):
    mid, mode, rel_file, old, new, occ, expect = spec
    work = tempfile.mkdtemp(prefix=f"ch17_neg_{mid}_")
    try:
        shutil.copytree(os.path.join(pos_dir, "original"), os.path.join(work, "original"))
        shutil.copytree(os.path.join(pos_dir, "verified"), os.path.join(work, "verified"))
        out_dir = os.path.join(work, "out")
        os.makedirs(out_dir)

        if old is not None:
            apply_mutation(os.path.join(work, rel_file), old, new, occ)

        rustc_args = (
            f"--edition=2024 --crate-type=lib --crate-name=vrs_slice_mod --out-dir {out_dir} "
            f"-C debug-assertions=on "
            f"--extern core={lib_dir}/libcore_noslice.rlib "
            f"--extern safety={lib_dir}/libsafety.so "
            f"-L dependency={lib_dir} -Z force-unstable-if-unmarked -A warnings"
        )

        if mode == "vf":
            cmd = [
                os.path.join(vf_bin, "verifast"),
                "-ignore_unwind_paths",
                "-skip_specless_fns",
                "-extern_spec",
                f"std={os.path.join(work, 'verified', 'std_extra.rsspec')}",
                "-rustc_args",
                rustc_args,
                "verified/lib.rs",
            ]
        else:
            cmd = [
                os.path.join(vf_bin, "refinement-checker"),
                "--rustc-args",
                rustc_args,
                "original/lib.rs",
                "verified/lib.rs",
            ]

        proc = subprocess.run(cmd, cwd=work, capture_output=True, text=True)
        combined = proc.stdout + "\n" + proc.stderr

        # Baseline (no mutation): the tool must succeed.
        if old is None:
            if proc.returncode != 0:
                return (mid, False, f"BASELINE FAILED (exit {proc.returncode}):\n{combined[-800:]}")
            return (mid, True, "exit 0")
        # Must fail (non-zero exit), and the output must not have the two rustc error markers.
        if proc.returncode == 0:
            return (mid, False, f"UNEXPECTED PASS (exit 0)! Output tail:\n{combined[-500:]}")
        if "error[E" in combined or "aborting due to" in combined:
            return (mid, False, f"RUSTC COMPILE ERROR (not a verification rejection):\n{combined[-600:]}")
        if mode == "vf":
            if "error:" not in combined:
                return (mid, False, f"NO VERIFAST ERROR MESSAGE:\n{combined[-500:]}")
            err_line = next((l.strip() for l in combined.splitlines() if "error:" in l), "")
            if expect not in err_line:
                return (mid, False, f"REJECTED FOR THE WRONG REASON (expected {expect!r}): {err_line}")
            return (mid, True, err_line)
        else:
            missing = [e for e in expect if e not in combined]
            if missing:
                return (mid, False, f"REJECTED FOR THE WRONG REASON (expected {missing!r}):\n{combined[:600]}")
            first_line = next((l.strip() for l in combined.splitlines() if l.strip()), f"exit {proc.returncode}")
            return (mid, True, first_line[:300])
    finally:
        shutil.rmtree(work, ignore_errors=True)

# Baseline: the unmutated proof must pass both tools, so that a broken baseline is not counted as 44 rejections.
for spec in [
    ("baseline_vf", "vf", "verified/lib.rs", None, None, None, None),
    ("baseline_rc", "rc", "verified/lib.rs", None, None, None, None),
]:
    mid, ok, detail = run_mutant(spec)
    print(f"  [{'OK' if ok else 'FAILED'}] {mid}: {detail}")
    if not ok:
        print("\nERROR: the unmutated proof does not pass; no mutant was run.", file=sys.stderr)
        sys.exit(1)

workers = min(4, max(1, os.cpu_count() or 2))
print(f"Running {len(MUTANTS)} negative mutants with {workers} parallel workers...")
failures = []
with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
    for mid, ok, detail in ex.map(run_mutant, MUTANTS):
        status = "REJECTED (expected)" if ok else "FAILED"
        print(f"  [{status}] {mid}: {detail}")
        if not ok:
            failures.append((mid, detail))

if failures:
    print(f"\nERROR: {len(failures)}/{len(MUTANTS)} negative tests did not behave as expected!", file=sys.stderr)
    sys.exit(1)

print(f"\nNegative suite PASSED: baseline ok; all {len(MUTANTS)}/{len(MUTANTS)} mutants rejected with the expected message (39 VeriFast + 5 refinement-checker).")
PY
