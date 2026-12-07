use core::kani;
use core::mem::{self, SizedTypeProperties};
use core::num::NonZero;

use super::{ExtractIf, Vec};
use crate::vec::verify_iter_spec::{
    AlignedZst, DropNiche, DropTracker, LargeElem, MAX_ALLOCATION_BYTES, OverAligned, PaddedNiche,
    Shape, any_up_to, deep_threshold, down_from, drops, finish, mark, markers_for, reset_drops,
    tag_matches, witness_ok,
};

/// Inductive-step verification of `ExtractIf::next` from an arbitrary reachable
/// state `del <= idx <= end <= old_len <= cap` (symbolic up to
/// `MAX_ALLOCATION_BYTES`), with zero `#[kani::unwind]`.
///
/// ## Issue #734 Coverage Argument
///
/// `ExtractIf::next` branches on `size_of::<T>() == 0` (pointer stride /
/// `ptr::read` / `ptr::copy_nonoverlapping` of 1 element), `align_of::<T>()`
/// (reference creation `&mut *ptr`), validity niches (`NonZero<u8>`,
/// `PaddedNiche`, `(char, u8)`, `DropNiche`), and `mem::needs_drop::<T>()`
/// (dropping yielded elements without spurious drops on retained elements).
/// Instantiated over all five Issue #734 Option A axes (`()`/`AlignedZst`, `u8`,
/// `LargeElem` `> 1 KiB`, `DropTracker`/`DropNiche`, `OverAligned`) plus
/// niche/padded shapes, and complemented by a polymorphic `<T, F, A>` VeriFast
/// proof under `verifast-proofs/alloc/vec/extract_if.rs/`.
///
/// Only the witness/accessed slots (`idx`, `idx + 1`, and symbolic frame
/// indices `j`/`k`) are initialized field-wise via `mark` (zero `write_bytes`),
/// leaving the moved-out hole `[idx - del..idx]`, spare capacity `[old_len..cap]`,
/// and all struct padding bytes genuinely uninitialized; full-buffer separation
/// logic ownership over `[0..idx - del]` and `[idx..old_len]` is proved
/// polymorphically in VeriFast (a mechanized Kani `#[loop_invariant]` on
/// `ExtractIf::next` is blocked by `kani#5071`).
fn check_extract_if_next<T: Shape>(use_up_to: bool, check_frame: bool, check_contents: bool) {
    let pick = |m: usize| if use_up_to { any_up_to(m) } else { down_from(m) };
    let (fill, m1, m2) = markers_for::<T>();
    let m1_mut = T::any_distinct_three(fill, m1, m2);
    let m2_mut = T::any_distinct_three(fill, m1_mut, m2);
    let (mut v, actual_cap) = if T::IS_ZST {
        (Vec::<T>::new(), usize::MAX)
    } else {
        let cap = pick(MAX_ALLOCATION_BYTES / mem::size_of::<T>());
        if cap == 0 {
            (Vec::<T>::new(), 0)
        } else {
            let layout = crate::alloc::Layout::array::<T>(cap).unwrap();
            // SAFETY: `cap > 0` and `size_of::<T>() > 0`.
            let p = unsafe { crate::alloc::alloc(layout) };
            kani::assume(!p.is_null());
            // SAFETY: `p` was allocated with `layout`; length 0 matches `ExtractIf::new`.
            (unsafe { Vec::from_raw_parts(p.cast::<T>(), 0, cap) }, cap)
        }
    };
    let small = witness_ok::<T>(actual_cap);
    let old_len = pick(actual_cap);
    let end = pick(old_len);
    let idx = pick(end);
    let del = pick(idx);
    let retained_len = idx - del;
    // Universal quantification over every untouched slot in BOTH `[0..retained_len)`
    // and `[idx2..old_len)` via a single symbolic branch `check_prefix`, halving
    // CBMC's symbolic-index array write/read depth without losing any coverage.
    let check_prefix: bool = if check_frame { kani::any() } else { false };
    let j =
        if check_frame && check_prefix && retained_len > 0 { pick(retained_len - 1) } else { 0 };
    let k = if check_frame && !check_prefix && idx < old_len {
        idx + pick(old_len - idx - 1)
    } else {
        0
    };
    if !T::IS_ZST && actual_cap > 0 {
        let base = v.as_mut_ptr();
        // SAFETY: Every marked index is strictly `< old_len <= actual_cap` and
        // lies in `[0..retained_len]` or `[idx..old_len]`. Typed `mark` writes
        // leave padding bytes, the hole `[retained_len..idx]`, and spare
        // capacity `[old_len..actual_cap]` genuinely uninitialized (`v.len() == 0`
        // throughout `ExtractIf::next` and `ExtractIf::new`, avoiding CBMC's
        // symbolic-length `memset` witness OOM `kani#4905`).
        unsafe {
            if idx < end {
                mark(base.add(idx), m1);
            }
            if end - idx > 1 {
                mark(base.add(idx + 1), m2);
            }
            if check_frame {
                if check_prefix {
                    if retained_len > 0 {
                        mark(base.add(j), fill);
                    }
                } else if idx < old_len
                    && !(k == idx && idx < end)
                    && !(k == idx + 1 && end - idx > 1)
                {
                    mark(base.add(k), fill);
                }
            }
        }
    }
    // `v.len()` is already 0, matching `ExtractIf::new`.
    let first: bool = kani::any();
    let mut first_call = true;
    let mut pred_ok = true;
    let pred = |x: &mut T| -> bool {
        let is_first = mem::replace(&mut first_call, false);
        let (expect, mutate_to) = if is_first { (m1, m1_mut) } else { (m2, m2_mut) };
        if check_contents && !T::IS_ZST {
            pred_ok &= x.matches_tag(expect);
            // Exercise typed in-place mutation through `&mut T` (preserving
            // uninitialized padding on padded types).
            // SAFETY: `x` is a valid `&mut T`.
            unsafe { mark(x as *mut T, mutate_to) };
        }
        if is_first { first } else { true }
    };
    reset_drops();
    let mut ei = ExtractIf { vec: &mut v, idx, end, del, old_len, pred };
    let r = ei.next();
    let (idx2, end2, del2, old_len2) = (ei.idx, ei.end, ei.del, ei.old_len);
    mem::forget(ei);
    // Hoist all conditional assertions to a single top-level `assert!(ok)` so
    // Kani's `--assertion-reach-checks` never picks a `cap ~ 2^50` trace inside
    // `cap > 0` branches (`kani#4905`).
    let mut ok = pred_ok
        && drops() == 0
        && end2 == end
        && old_len2 == old_len
        && v.len() == 0
        && v.capacity() == actual_cap
        && del2 <= idx2
        && idx2 <= end;
    let shifted = idx < end && !first;
    match &r {
        None => {
            ok &= idx2 == end && del2 == del && (idx == end || (shifted && end - idx == 1));
        }
        Some(x) => {
            let (want_idx, want_tag) = if shifted { (idx + 2, m2_mut) } else { (idx + 1, m1_mut) };
            ok &= del2 == del + 1 && idx2 == want_idx;
            if check_contents && !T::IS_ZST {
                ok &= x.matches_tag(want_tag);
            }
        }
    }
    if check_contents && !T::IS_ZST {
        if shifted {
            if del > 0 {
                // Retained (mutated) element moved into the hole `idx - del`.
                // SAFETY: `idx - del < old_len <= actual_cap` and initialized by `next`.
                ok &= unsafe { tag_matches(v.as_ptr().add(idx - del), m1_mut) };
            } else {
                // Retained (mutated) element stayed in place at `idx`.
                // SAFETY: `idx < old_len <= actual_cap` and initialized by `pred`.
                ok &= unsafe { tag_matches(v.as_ptr().add(idx), m1_mut) };
            }
        }
        // Inductive frame preservation across BOTH untouched regions:
        // `check_prefix == true` checks arbitrary `j in 0..idx - del`;
        // `check_prefix == false` checks arbitrary `k in idx2..old_len`.
        if check_frame {
            if check_prefix {
                if retained_len > 0 {
                    // SAFETY: `j < idx - del <= actual_cap` was marked `fill` and untouched.
                    ok &= unsafe { tag_matches(v.as_ptr().add(j), fill) };
                }
            } else if idx < old_len && k >= idx2 {
                let want_k = if end - idx > 1 && k == idx + 1 { m2 } else { fill };
                // SAFETY: `idx2 <= k < old_len <= actual_cap` is live and untouched.
                ok &= unsafe { tag_matches(v.as_ptr().add(k), want_k) };
            }
        }
    }
    // Dropping the yielded `Option<T>` exercises real drop glue (`0` or `1` drop).
    let yielded = r.is_some();
    drop(r);
    ok &= drops() == if mem::needs_drop::<T>() { usize::from(yielded) } else { 0 };
    assert!(ok);
    let deep = deep_threshold::<T>();
    kani::cover(small && idx == end, "range exhausted");
    T::when_non_zst(|| kani::cover(actual_cap == 0, "zero capacity"));
    kani::cover(small && idx < end && first && idx > deep, "deep drain");
    kani::cover(small && shifted && del > 0 && yielded, "move into hole, then drain");
    kani::cover(small && shifted && del == 0 && yielded, "retain without hole, then drain");
    kani::cover(small && shifted && del > 0 && !yielded, "move into hole, then exhausted");
    kani::cover(small && shifted && del > deep, "deep hole");
    finish::<T, _>(v);
}

/// Base-case harness connecting `Vec::extract_if` (`ExtractIf::new`) to the
/// inductive invariant `del <= idx <= end <= old_len <= cap` and verifying
/// the first `next()` step from that base state.
///
/// Unbounded `check_extract_if_base_u8` (`check_contents = false`, up to
/// `MAX_ALLOCATION_BYTES`) proves full memory safety and state transitions with
/// 100% validly initialized `[0..old_len]` (avoiding CBMC's `--json-ui`
/// symbolic-array trace OOM `kani#4905`); paired `check_extract_if_base_contents_u8`
/// (`check_contents = true`, up to `4352` elements, `> 4096` deep) verifies
/// typed predicate reads/mutations and yielded value integrity.
fn check_extract_if_base_mode<T: Shape>(max_bytes: usize, check_contents: bool) {
    let use_up_to = !T::IS_ZST;
    let pick = |m: usize| if use_up_to { any_up_to(m) } else { down_from(m) };
    let (fill, m1, m1_mut) = markers_for::<T>();
    let m2 = T::any_distinct_three(fill, m1, m1_mut);
    let (mut v, cap) = if T::IS_ZST {
        let mut v = Vec::<T>::new();
        let old_len = pick(usize::MAX);
        // SAFETY: `T` is a ZST, so capacity is `usize::MAX`.
        unsafe { v.set_len(old_len) };
        (v, usize::MAX)
    } else {
        let cap = pick(max_bytes / mem::size_of::<T>());
        let old_len = pick(cap);
        if cap == 0 {
            (Vec::<T>::new(), 0)
        } else {
            let layout = crate::alloc::Layout::array::<T>(cap).unwrap();
            // SAFETY: `cap > 0` and `size_of::<T>() > 0`.
            let p = unsafe { crate::alloc::alloc(layout) };
            kani::assume(!p.is_null());
            if old_len > 0 {
                let bg_fill = if T::ALLOW_ZERO { 0u8 } else { 1u8 };
                // SAFETY: `old_len <= cap`; spare capacity `[old_len..cap]` stays uninit.
                unsafe { core::intrinsics::write_bytes(p, bg_fill, old_len * mem::size_of::<T>()) };
            }
            // SAFETY: `p` was allocated with `layout` and `[0..old_len]` is validly initialized.
            (unsafe { Vec::from_raw_parts(p.cast::<T>(), old_len, cap) }, cap)
        }
    };
    let old_len = v.len();
    let small = witness_ok::<T>(cap);
    let end = pick(old_len);
    let start = pick(end);
    if check_contents && !T::IS_ZST && cap > 0 {
        // SAFETY: `start < end <= old_len <= cap`.
        unsafe {
            if start < end {
                mark(v.as_mut_ptr().add(start), m1);
            }
            if end - start > 1 {
                mark(v.as_mut_ptr().add(start + 1), m2);
            }
        }
    }
    let drain_first: bool = kani::any();
    let mut first_call = true;
    let mut pred_ok = true;
    let pred = |x: &mut T| -> bool {
        if mem::replace(&mut first_call, false) {
            if check_contents && !T::IS_ZST {
                pred_ok &= x.matches_tag(m1);
                // SAFETY: `x` is a valid `&mut T`.
                unsafe { mark(x as *mut T, m1_mut) };
            }
            drain_first
        } else {
            if check_contents && !T::IS_ZST {
                pred_ok &= x.matches_tag(m2);
            }
            true
        }
    };
    reset_drops();
    let mut ei = ExtractIf::new(&mut v, pred, start..end);
    let mut ok = ei.idx == start
        && ei.del == 0
        && ei.end == end
        && ei.old_len == old_len
        && ei.vec.len() == 0;
    let r = ei.next();
    ok &= ei.del <= ei.idx && ei.idx <= ei.end && ei.end == end && ei.old_len == old_len;
    if start < end && drain_first {
        ok &= ei.del == 1 && ei.idx == start + 1;
        match &r {
            Some(x) => {
                if check_contents && !T::IS_ZST {
                    ok &= x.matches_tag(m1_mut);
                }
            }
            None => ok = false,
        }
    }
    mem::forget(ei);
    ok &= pred_ok;
    assert!(ok);
    finish::<T, _>(r);
    finish::<T, _>(v);
    kani::cover(small && start == end, "empty base range");
    kani::cover(small && start > 4096 && start < end, "deep base start");
}

/// Unbounded Kani verification of `ExtractIf::drop` (the exact cleanup path run
/// on early drop): from an arbitrary reachable state
/// `del <= idx <= end <= old_len <= cap` with live regions `[0..idx - del]` and
/// `[idx..old_len]` validly initialized (and hole `[idx - del..idx]` plus spare
/// capacity `[old_len..cap]` genuinely uninitialized), verifies that `ptr::copy`
/// safely closes the hole within bounds and restores `v.len() == old_len - del`
/// without spurious drops (`check_extract_if_drop_witness_*` verifies concrete
/// element preservation, and VeriFast proves full-buffer polymorphic ownership).
fn check_extract_if_drop<T: Shape>() {
    let (mut v, actual_cap) = if T::IS_ZST {
        (Vec::<T>::new(), usize::MAX)
    } else {
        let cap = down_from(MAX_ALLOCATION_BYTES / mem::size_of::<T>());
        if cap == 0 {
            (Vec::<T>::new(), 0)
        } else {
            let layout = crate::alloc::Layout::array::<T>(cap).unwrap();
            // SAFETY: `cap > 0` and `size_of::<T>() > 0`.
            let p = unsafe { crate::alloc::alloc(layout) };
            kani::assume(!p.is_null());
            // SAFETY: `p` was allocated with `layout`; length 0 matches `ExtractIf::new`.
            (unsafe { Vec::from_raw_parts(p.cast::<T>(), 0, cap) }, cap)
        }
    };
    let small = witness_ok::<T>(actual_cap);
    let old_len = down_from(actual_cap);
    let end = down_from(old_len);
    let idx = down_from(end);
    let del = down_from(idx);
    let tail_len = old_len - idx;
    if !T::IS_ZST && actual_cap > 0 {
        let bg_fill = if T::ALLOW_ZERO { 0u8 } else { 1u8 };
        let retained_len = idx - del;
        let base = v.as_mut_ptr().cast::<u8>();
        // SAFETY: Initialize the two live regions `[0..idx - del]` and `[idx..old_len]`
        // while leaving the moved-out hole `[idx - del..idx]` and spare capacity
        // `[old_len..actual_cap]` genuinely uninitialized.
        unsafe {
            if retained_len > 0 {
                core::intrinsics::write_bytes(base, bg_fill, retained_len * mem::size_of::<T>());
            }
            if tail_len > 0 {
                core::intrinsics::write_bytes(
                    base.add(idx * mem::size_of::<T>()),
                    bg_fill,
                    tail_len * mem::size_of::<T>(),
                );
            }
        }
    }
    // Unbounded harness checks memory safety of `ptr::copy` (bounds, alignment,
    // liveness), length/capacity, and zero spurious drops without reading back
    // bytes after overlapping symbolic-offset `memmove` (which diverges in CBMC);
    // `check_extract_if_drop_witness_*` below checks exact element preservation.
    reset_drops();
    {
        let ei = ExtractIf { vec: &mut v, idx, end, del, old_len, pred: |_: &mut T| false };
        drop(ei);
    }
    assert!(drops() == 0 && v.len() == old_len - del && v.capacity() == actual_cap);
    let deep = deep_threshold::<T>();
    kani::cover(small && del == 0, "drop without hole");
    kani::cover(small && del > 0 && tail_len > 0, "drop closes hole via ptr::copy");
    kani::cover(small && del > deep && tail_len > 0, "drop closes deep hole");
    finish::<T, _>(v);
}

/// Concrete-size content witness for `ExtractIf::drop` verifying exact
/// element preservation across BOTH the adjacent (`[3..5) -> [1..3)`,
/// `cap = 5, old_len = 5, idx = 3, del = 2`) and genuinely overlapping
/// (`[2..5) -> [1..4)`, `cap = 5, old_len = 5, idx = 2, del = 1`, `count = 3 > del = 1`)
/// `ptr::copy` hole-close paths (zero `write_bytes` so padding stays genuinely
/// uninitialized; unbounded overlapping `ptr::copy` is also proved in VeriFast).
fn check_extract_if_drop_witness<T: Shape>() {
    let (b0, b1, b2) = markers_for::<T>();
    let b3 = T::any_distinct_three(b0, b1, b2);
    let layout = crate::alloc::Layout::array::<T>(5).unwrap();
    // Case 1: adjacent copy (`[3..5) -> [1..3)`, `del = 2 == count`).
    // SAFETY: `5 * size_of::<T>() > 0` (only instantiated on non-ZST types).
    let p = unsafe { crate::alloc::alloc(layout) };
    kani::assume(!p.is_null());
    let typed: *mut T = p.cast::<T>();
    // SAFETY: Slots 0 (retained) and 3..5 (tail) initialized via typed write;
    // hole slots 1..3 remain genuinely uninitialized.
    unsafe {
        mark(typed, b0);
        mark(typed.add(3), b1);
        mark(typed.add(4), b2);
    }
    // SAFETY: `typed` came from `alloc` with `layout`; `len == 0` matches `ExtractIf::new`.
    let mut v = unsafe { Vec::from_raw_parts(typed, 0, 5) };
    reset_drops();
    {
        let ei =
            ExtractIf { vec: &mut v, idx: 3, end: 4, del: 2, old_len: 5, pred: |_: &mut T| false };
        drop(ei);
    }
    assert!(drops() == 0);
    assert!(v.len() == 3 && v.capacity() == 5);
    // SAFETY: `0..3` are live after `ExtractIf::drop` closed the hole.
    unsafe {
        assert!(tag_matches(v.as_ptr(), b0));
        assert!(tag_matches(v.as_ptr().add(1), b1));
        assert!(tag_matches(v.as_ptr().add(2), b2));
    }
    finish::<T, _>(v);

    // Case 2: genuinely overlapping copy (`[2..5) -> [1..4)`, `count = 3 > del = 1`).
    // SAFETY: `5 * size_of::<T>() > 0`.
    let p2 = unsafe { crate::alloc::alloc(layout) };
    kani::assume(!p2.is_null());
    let typed2: *mut T = p2.cast::<T>();
    // SAFETY: Slot 0 (retained) and 2..5 (tail) initialized via typed write;
    // hole slot 1 remains genuinely uninitialized.
    unsafe {
        mark(typed2, b0);
        mark(typed2.add(2), b1);
        mark(typed2.add(3), b2);
        mark(typed2.add(4), b3);
    }
    // SAFETY: `typed2` came from `alloc` with `layout`; `len == 0` matches `ExtractIf::new`.
    let mut v2 = unsafe { Vec::from_raw_parts(typed2, 0, 5) };
    reset_drops();
    {
        let ei2 =
            ExtractIf { vec: &mut v2, idx: 2, end: 3, del: 1, old_len: 5, pred: |_: &mut T| false };
        drop(ei2);
    }
    assert!(drops() == 0);
    assert!(v2.len() == 4 && v2.capacity() == 5);
    // SAFETY: `0..4` are live after `ExtractIf::drop` shifted `[2..5)` onto `[1..4)`.
    unsafe {
        assert!(tag_matches(v2.as_ptr(), b0));
        assert!(tag_matches(v2.as_ptr().add(1), b1));
        assert!(tag_matches(v2.as_ptr().add(2), b2));
        assert!(tag_matches(v2.as_ptr().add(3), b3));
    }
    finish::<T, _>(v2);
    kani::cover(true, "extract_if drop witness both adjacent and overlapping reached");
}

#[kani::proof]
fn check_extract_if_next_u8() {
    check_extract_if_next::<u8>(false, true, true);
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_extract_if_next_overaligned() {
    // 16-byte `OverAligned`: still checks `m1`, `m2`, in-place mutation `m1_mut`/`m2_mut`,
    // moved-into-hole `v[idx - del]`, and yielded value while keeping CBMC RSS bounded;
    // full untouched-frame preservation is verified on 8-byte padded `PaddedNiche` & `(char, u8)`.
    check_extract_if_next::<OverAligned>(true, false, true);
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_extract_if_next_padded_niche() {
    check_extract_if_next::<PaddedNiche>(true, true, true);
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_extract_if_next_char_u8() {
    check_extract_if_next::<(char, u8)>(true, true, true);
}

#[kani::proof]
fn check_extract_if_next_zst() {
    check_extract_if_next::<()>(false, true, true);
}

#[kani::proof]
fn check_extract_if_next_aligned_zst() {
    check_extract_if_next::<AlignedZst>(false, true, true);
}

#[kani::proof]
fn check_extract_if_next_drop_tracker() {
    check_extract_if_next::<DropTracker>(false, true, true);
}

#[kani::proof]
fn check_extract_if_next_drop_niche() {
    check_extract_if_next::<DropNiche>(false, true, true);
}

#[kani::proof]
fn check_extract_if_next_nonzero() {
    check_extract_if_next::<NonZero<u8>>(false, true, true);
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_extract_if_next_large() {
    // 2048-byte `LargeElem`: safety-only mode (verifies all bounds, alignment,
    // non-overlap, state transitions, and deallocation without bit-blasting a
    // 2048-byte symbolic-offset value readback through CBMC's SAT solver).
    check_extract_if_next::<LargeElem>(true, false, false);
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_extract_if_base_u8() {
    check_extract_if_base_mode::<u8>(MAX_ALLOCATION_BYTES, false);
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_extract_if_base_contents_u8() {
    check_extract_if_base_mode::<u8>(4352 * mem::size_of::<u8>(), true);
}

#[kani::proof]
fn check_extract_if_base_aligned_zst() {
    check_extract_if_base_mode::<AlignedZst>(MAX_ALLOCATION_BYTES, true);
}

#[kani::proof]
fn check_extract_if_drop_u8() {
    check_extract_if_drop::<u8>();
}

#[kani::proof]
fn check_extract_if_drop_overaligned() {
    check_extract_if_drop::<OverAligned>();
}

#[kani::proof]
fn check_extract_if_drop_padded_niche() {
    check_extract_if_drop::<PaddedNiche>();
}

#[kani::proof]
fn check_extract_if_drop_char_u8() {
    check_extract_if_drop::<(char, u8)>();
}

#[kani::proof]
fn check_extract_if_drop_aligned_zst() {
    check_extract_if_drop::<AlignedZst>();
}

#[kani::proof]
fn check_extract_if_drop_drop_tracker() {
    check_extract_if_drop::<DropTracker>();
}

#[kani::proof]
fn check_extract_if_drop_drop_niche() {
    check_extract_if_drop::<DropNiche>();
}

#[kani::proof]
fn check_extract_if_drop_large() {
    check_extract_if_drop::<LargeElem>();
}

#[kani::proof]
fn check_extract_if_drop_witness_u8() {
    check_extract_if_drop_witness::<u8>();
}

#[kani::proof]
fn check_extract_if_drop_witness_padded_niche() {
    check_extract_if_drop_witness::<PaddedNiche>();
}

#[kani::proof]
fn check_extract_if_drop_witness_char_u8() {
    check_extract_if_drop_witness::<(char, u8)>();
}

#[kani::proof]
fn check_extract_if_drop_witness_drop_niche() {
    check_extract_if_drop_witness::<DropNiche>();
}
