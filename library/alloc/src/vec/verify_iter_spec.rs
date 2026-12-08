//! Kani harnesses for `Vec`'s iterator and specialization implementations:
//! `IntoIter`, `SpecExtend`, `SpecFromElem`, `SpecFromIter`, and
//! `SpecFromIterNested` (`ExtractIf::next` harnesses live in `extract_if::verify`).
//!
//! ## Proof Strategy & Issue #734 Coverage Argument
//!
//! All safety harnesses use symbolic allocation sizes up to CBMC's object-model
//! bound (`MAX_ALLOCATION_BYTES = (1 << 51) - 1` under `--object-bits 12`;
//! `usize::MAX` for ZST `Vec`/`SpecFromElem`, `MAX_ALLOCATION_BYTES` for ZST
//! `IntoIter` because Kani encodes pointer offsets in 52 bits, plus a dedicated
//! `check_into_iter_size_hint_zst_null_end` covering `0..=usize::MAX`). No
//! `#[kani::unwind]` is placed on any data loop.
//!
//! Across the 19 generic Challenge 24 targets and their `RawVec` callees, the
//! implementations branch on the following properties of the element type `T`:
//! - `size_of::<T>() == 0` (`IS_ZST`) vs `size_of::<T>() == 1` vs non-power-of-two
//!   sizes (`3`, exercising `offset_from_unsigned` division) vs `<= 1024` vs
//!   `> 1024` (`RawVec::MIN_NON_ZERO_CAP == 1` threshold and multi-kilobyte stride);
//! - `align_of::<T>() == 1` vs `align_of::<T>() > 1` (over-aligned non-ZST
//!   `OverAligned`/`OverAlignedTc` align 16, `LargeElem` align 2048, and
//!   over-aligned ZST `AlignedZst`/`DropZst` align 16 exercising the ZST alignment
//!   guards in `IntoIter::{next_back, advance_back_by}`);
//! - validity invariants / niches & interior padding (`NonZero<u8>`,
//!   `PaddedNiche`, `(char, u8)`, `DropNiche`);
//! - `mem::needs_drop::<T>()` with side effects (`DropTracker`, `DropTracker8`,
//!   `DropZst`, `DropNiche`, `ConsumingDrop`, and `DropTc` which implements both
//!   `TrivialClone` and `Drop`), omitted only where the target's trait bound
//!   forbids `Drop` (`__iterator_get_unchecked` requires `T: Copy`);
//! - `Copy` (`TrustedRandomAccessNoCoerce`) and `TrivialClone` (including
//!   destructor-bearing `DropTc`).
//!
//! Following Issue #734 Option A, every generic target instantiates all five
//! required axes (ZST `()`/`AlignedZst`, small `Copy` `u8`, `> 1 KiB`
//! `LargeElem`, `Drop` with side effects where bounds allow, and over-aligned
//! `OverAligned`/`OverAlignedTc`) plus niche/padded/non-pow2 shapes. In
//! addition, 16/19 generic targets are directly verified polymorphically for
//! arbitrary `<T, I, A>` (Option B) and `refinement-checker`-verified in
//! VeriFast under
//! `verifast-proofs/alloc/vec/{into_iter.rs,extract_if.rs,spec_iter.rs}/`. The
//! 3 remaining generic targets have documented VeriFast 26.10 limitations:
//! `IntoIter::next_chunk<const N>` (`Todo: ConstKind::Param`, verified in Kani
//! over `N in {0, 1, 2, 3, 4, 5, 8, 16}`), `IntoIter::try_fold` (skipped in
//! VeriFast due to `TODO: Alias` on `R::Residual`; verified unbounded on the
//! real body in Kani), and `IntoIter::drop` (`Drop::drop` and nested
//! `DropGuard::drop` skipped by `-skip_specless_fns`; VeriFast verifies only
//! the normal-path helper halves `drop_elements__VeriFast_wrapper`,
//! `dealloc_only`, and their sequential composition).
//!
//! ## Padding & Stub Hygiene
//!
//! Unbounded `IntoIter` and `Vec` harnesses initialize the live element range
//! (`[adv..len]` for `IntoIter`, `[0..len]` for `Vec`) with valid background
//! bytes via `write_bytes` (so `IntoIter::as_slice` / `IntoIter::drop` uphold
//! `IntoIter`'s initialized-live-slice type invariant under `-Z uninit-checks`,
//! while consumed `[0..adv]` and spare `[len..cap]` remain genuinely
//! uninitialized) and overwrite every accessed/witness slot via `mark`
//! (`Shape::init_uninit_slot`, writing each non-padding field via
//! `p.byte_add(mem::offset_of!(Self, field)).cast().write(...)` on padded
//! shapes so CBMC avoids multi-byte padding-array blowup and `-Z uninit-checks`
//! sees zero raw-pointer field derefs). Note that bulk `write_bytes` initializes
//! padding bytes on unmarked background slots; zero-`write_bytes` padding
//! coverage (leaving every padding byte genuinely uninitialized) is provided by
//! `ExtractIf::next`, concrete `_witness` harnesses, `mod bounded_evidence`,
//! `mod stub_checks`, and the polymorphic VeriFast proofs (16/19 generic
//! targets directly verified and refinement-checked).
//!
//! **Stub scope:** In Kani, real compiler-synthesized drop of `Drop`-type
//! elements is checked only for `LEN <= 4` (`refine_drop_slice_const` and `mod
//! bounded_evidence`), while unbounded `Drop`-type drop relies on VeriFast
//! (`advance_by`, `advance_back_by`, `forget_allocation_drop_remaining`, and
//! `IntoIter::drop`'s helper halves). Likewise,
//! `Vec::extend_desugared_symbolic_stub` is a precondition-checking no-op
//! harness stub (not an output-matching refinement of `Vec::extend_desugared`);
//! unbounded verification of `SpecFromIterNested::from_iter`'s real
//! `extend_desugared` loop is met solely through VeriFast (`spec_iter.rs`).

use core::marker::PhantomData;
use core::mem::{self, ManuallyDrop, SizedTypeProperties};
use core::num::NonZero;
use core::ptr::NonNull;
use core::{cmp, kani, ptr};

use super::IntoIter;
use super::spec_extend::SpecExtend;
use super::spec_from_elem::SpecFromElem;
use super::spec_from_iter::SpecFromIter;
use super::spec_from_iter_nested::SpecFromIterNested;
use crate::alloc::Global;
use crate::raw_vec::RawVec;
use crate::vec::Vec;

/// Largest object CBMC can represent under `--object-bits 12`.
pub(super) const MAX_ALLOCATION_BYTES: usize = (1 << 51) - 1;

// Loop-invariant predicates for `IntoIter::fold` and `IntoIter::try_fold`.
// Marked `#[inline(always)]` and written with pure intrinsics and `const { ... }`
// blocks rather than method calls (e.g. `NonNull::as_ptr` / `pointer::addr` /
// non-const `mem::size_of`) so Kani's loop-contract lowering evaluates them
// inline as side-effect-free CBMC expressions without emitting nondeterministic
// helper calls (https://github.com/model-checking/kani/issues/4796).
// `self.alloc` is untouched by either loop and is preserved across loop
// contracts (verified with both `TrackAlloc` and non-ZST `StatefulAlloc`).
#[inline(always)]
pub(super) fn kani_into_iter_zst_inv<T>(
    ptr: NonNull<T>,
    buf: NonNull<T>,
    cap: usize,
    end: *const T,
    entry_ptr: NonNull<T>,
    entry_buf: NonNull<T>,
    entry_cap: usize,
    entry_end: *const T,
) -> bool {
    // SAFETY: `NonNull<T>`, `*const T`, and `usize` have identical layout (thin pointer width);
    // these casts are side-effect-free re-interpretations for CBMC's loop-invariant evaluator.
    let (ptr_p, eptr_p, buf_p, ebuf_p, ptr_a, eptr_a, end_a, eend_a): (
        *const T,
        *const T,
        *const T,
        *const T,
        usize,
        usize,
        usize,
        usize,
    ) = unsafe {
        (
            core::intrinsics::transmute_unchecked(ptr),
            core::intrinsics::transmute_unchecked(entry_ptr),
            core::intrinsics::transmute_unchecked(buf),
            core::intrinsics::transmute_unchecked(entry_buf),
            core::intrinsics::transmute_unchecked(ptr),
            core::intrinsics::transmute_unchecked(entry_ptr),
            core::intrinsics::transmute_unchecked(end),
            core::intrinsics::transmute_unchecked(entry_end),
        )
    };
    ptr_p == eptr_p
        && buf_p == ebuf_p
        && cap == entry_cap
        && core::intrinsics::wrapping_sub(end_a, ptr_a)
            <= core::intrinsics::wrapping_sub(eend_a, eptr_a)
}

#[inline(always)]
pub(super) fn kani_into_iter_non_zst_inv<T>(
    ptr: NonNull<T>,
    buf: NonNull<T>,
    cap: usize,
    end: *const T,
    entry_ptr: NonNull<T>,
    entry_buf: NonNull<T>,
    entry_cap: usize,
    entry_end: *const T,
) -> bool {
    // SAFETY: `NonNull<T>`, `*const T`, `*const u8`, and `usize` have identical thin-pointer
    // layout; used to avoid method calls in CBMC loop-contract predicates (kani#4796).
    let (buf_p, ebuf_p, ptr_p, eptr_u8, ptr_a, eptr_a, end_a): (
        *const T,
        *const T,
        *const T,
        *const u8,
        usize,
        usize,
        usize,
    ) = unsafe {
        (
            core::intrinsics::transmute_unchecked(buf),
            core::intrinsics::transmute_unchecked(entry_buf),
            core::intrinsics::transmute_unchecked(ptr),
            core::intrinsics::transmute_unchecked(entry_ptr),
            core::intrinsics::transmute_unchecked(ptr),
            core::intrinsics::transmute_unchecked(entry_ptr),
            core::intrinsics::transmute_unchecked(end),
        )
    };
    let diff = core::intrinsics::wrapping_sub(ptr_a, eptr_a);
    let span = core::intrinsics::wrapping_sub(end_a, eptr_a);
    let sz = const { core::mem::size_of::<T>() };
    let aligned = if const { core::mem::size_of::<T>().is_power_of_two() } {
        (diff & core::intrinsics::wrapping_sub(sz, 1)) == 0
    } else {
        // Exact divisibility `diff % sz == 0` for any non-power-of-two `sz > 0` without a
        // 64-bit integer division circuit: write `sz = odd * 2^tz` and compute the modular
        // multiplicative inverse `odd_inv` (`odd * odd_inv == 1 mod 2^BITS`) at const time.
        // Then `sz | diff` iff `2^tz | diff` and `(diff >> tz) * odd_inv <= usize::MAX / sz`.
        let (tz, odd_inv, max_q) = const {
            let s = core::mem::size_of::<T>();
            if s == 0 {
                (0u32, 1usize, 0usize)
            } else {
                let tz = s.trailing_zeros();
                let odd = s >> tz;
                let mut inv: usize = 1;
                let mut i = 0;
                while i < 6 {
                    inv = inv.wrapping_mul(2usize.wrapping_sub(odd.wrapping_mul(inv)));
                    i += 1;
                }
                assert!(odd.wrapping_mul(inv) == 1);
                (tz, inv, usize::MAX / s)
            }
        };
        let low_mask = core::intrinsics::wrapping_sub(1usize << tz, 1);
        (diff & low_mask) == 0 && core::intrinsics::wrapping_mul(diff >> tz, odd_inv) <= max_q
    };
    // SAFETY: `arith_offset` is wrapping (non-UB) pointer arithmetic; short-circuiting after
    // `diff <= span && aligned` additionally guarantees `diff` stays within `[entry_ptr, end]`.
    buf_p == ebuf_p
        && cap == entry_cap
        && end == entry_end
        && diff <= span
        && aligned
        && ptr_p == unsafe { core::intrinsics::arith_offset(eptr_u8, diff as isize) as *const T }
}

/// Storage budget per buffer. Amortised growth of a destination buffer at most
/// doubles, so every allocation stays within the CBMC object bound.
pub(super) const BUDGET: usize = MAX_ALLOCATION_BYTES / 4;

/// Covers are additionally restricted to buffers of at most this many elements:
/// a satisfied cover makes CBMC print a witness trace, and a witness with a
/// buffer near the object bound exhausts memory while being printed (kani#4905).
/// This only bounds cover witnesses, never the safety proof itself.
const WITNESS_CAP: usize = (1 << 13) + 256;

/// Element-count bound for `SpecExtend` `_contents_*` witness harnesses
/// (strictly `> 4096` deep so every cover reaches deep indices while keeping
/// `OverAligned` / `PaddedNiche` bulk live-element initialization fast).
const EXTEND_CONTENTS_CAP: usize = (1 << 12) + 256;

/// Checks the postcondition shared by all `from_elem` specializations at a
/// symbolic index, so the proof covers every position of an unbounded vector.
fn check_filled<T: PartialEq + Copy, A: crate::alloc::Allocator>(v: &Vec<T, A>, elem: T, n: usize) {
    assert!(v.len() == n);
    assert!(v.capacity() >= n);
    if n > 0 {
        let i: usize = kani::any_where(|&i: &usize| i < n);
        // SAFETY: `i < n == v.len()`.
        assert!(unsafe { *v.as_ptr().add(i) } == elem);
        kani::cover(n > 4096 && i > 4096, "deep position reached");
    }
}

#[kani::proof]
fn check_from_elem_u8() {
    let elem: u8 = kani::any();
    let n: usize = kani::any_where(|&n: &usize| n <= MAX_ALLOCATION_BYTES);
    let v = <u8 as SpecFromElem>::from_elem(elem, n, Global);
    check_filled(&v, elem, n);
    kani::cover(elem == 0 && n > 0, "zeroed-allocation branch");
    kani::cover(elem != 0 && n > 0, "write_bytes branch");
    kani::cover(n == 0, "empty vector");
}

#[kani::proof]
fn check_from_elem_i8() {
    let elem: i8 = kani::any();
    let n: usize = kani::any_where(|&n: &usize| n <= MAX_ALLOCATION_BYTES);
    let v = <i8 as SpecFromElem>::from_elem(elem, n, Global);
    check_filled(&v, elem, n);
    kani::cover(elem == 0 && n > 0, "zeroed-allocation branch");
    kani::cover(elem < 0 && n > 0, "write_bytes branch, negative elem");
    kani::cover(elem > 0 && n > 0, "write_bytes branch, positive elem");
    kani::cover(n == 0, "empty vector");
}

#[kani::proof]
fn check_from_elem_unit() {
    // `()` is a ZST: no allocation is made, so `n` ranges over all of `usize`.
    let n: usize = kani::any();
    let v = <() as SpecFromElem>::from_elem((), n, Global);
    check_filled(&v, (), n);
    kani::cover(n == usize::MAX, "maximal length");
}

#[kani::proof]
fn check_from_elem_u8_stateful_alloc() {
    let elem: u8 = kani::any();
    let tag: u8 = kani::any_where(|&t: &u8| t != 0);
    let n: usize = kani::any_where(|&n: &usize| n <= MAX_ALLOCATION_BYTES);
    reset_deallocs();
    let v = <u8 as SpecFromElem>::from_elem(elem, n, StatefulAlloc(tag));
    check_filled(&v, elem, n);
    let expected_cap = v.capacity();
    drop(v);
    if expected_cap > 0 {
        assert!(
            deallocs() == 1 && last_dealloc_size() == expected_cap && last_dealloc_tag() == tag
        );
    } else {
        assert!(deallocs() == 0);
    }
    kani::cover(elem == 0 && n > 0, "zeroed-allocation branch with custom allocator");
    kani::cover(elem != 0 && n > 0, "write_bytes branch with custom allocator");
    kani::cover(n == 0, "empty vector with custom allocator");
}

#[kani::proof]
fn check_from_elem_i8_stateful_alloc() {
    let elem: i8 = kani::any();
    let tag: u8 = kani::any_where(|&t: &u8| t != 0);
    let n: usize = kani::any_where(|&n: &usize| n <= MAX_ALLOCATION_BYTES);
    reset_deallocs();
    let v = <i8 as SpecFromElem>::from_elem(elem, n, StatefulAlloc(tag));
    check_filled(&v, elem, n);
    let expected_cap = v.capacity();
    drop(v);
    if expected_cap > 0 {
        assert!(
            deallocs() == 1 && last_dealloc_size() == expected_cap && last_dealloc_tag() == tag
        );
    } else {
        assert!(deallocs() == 0);
    }
    kani::cover(elem == 0 && n > 0, "zeroed-allocation branch with custom allocator");
    kani::cover(elem != 0 && n > 0, "write_bytes branch with custom allocator");
    kani::cover(n == 0, "empty vector with custom allocator");
}

#[kani::proof]
fn check_from_elem_unit_stateful_alloc() {
    let tag: u8 = kani::any_where(|&t: &u8| t != 0);
    let n: usize = kani::any();
    reset_deallocs();
    let v = <() as SpecFromElem>::from_elem((), n, StatefulAlloc(tag));
    check_filled(&v, (), n);
    drop(v);
    assert!(deallocs() == 0);
    kani::cover(n == usize::MAX, "maximal length with custom allocator");
}

// ---------------------------------------------------------------------------
// Representative element shapes & shared verification helpers
// ---------------------------------------------------------------------------

/// Over-aligned element: size and stride 16, alignment 16 (with 15 padding bytes).
#[repr(align(16))]
#[derive(Clone, Copy, Debug)]
pub(super) struct OverAligned(u8);

/// Over-aligned element implementing `TrivialClone`. Kept separate from
/// `OverAligned` so `OverAligned`'s trait set stays minimal in unrelated
/// harnesses (avoiding CBMC codegen/trace-expansion churn, kani#4905).
#[repr(align(16))]
#[derive(Clone, Copy, Debug)]
struct OverAlignedTc(u8);

// SAFETY: `OverAlignedTc` is a `Copy` wrapper around `u8`, so `Clone::clone` is a
// trivial bitwise copy.
unsafe impl core::clone::TrivialClone for OverAlignedTc {}

/// Padded + niche multi-field element: size 8, align 4, 3 interior padding bytes
/// between `NonZero<u8>` (offset 0) and `u32` (offset 4), plus a `NonZero<u8>`
/// validity niche (`ALLOW_ZERO = false`). Field-wise `mark`
/// (`Shape::init_uninit_slot`) writes both fields at their byte offsets without
/// touching the 3 interior padding bytes.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(super) struct PaddedNiche(NonZero<u8>, u32);

// SAFETY: `PaddedNiche` is `Copy`, so `Clone::clone` is a trivial copy.
unsafe impl core::clone::TrivialClone for PaddedNiche {}

/// Over-aligned ZST: size 0, alignment 16. Exercises ZST alignment guards that
/// `()` (alignment 1) cannot trigger.
#[repr(align(16))]
#[derive(Clone, Copy, Debug)]
pub(super) struct AlignedZst;

// SAFETY: `AlignedZst` is a `Copy` ZST.
unsafe impl core::clone::TrivialClone for AlignedZst {}

/// Non-power-of-two sized element: size 3, alignment 1. Exercises non-pow2
/// `offset_from_unsigned` division across `size_hint`, `as_slice`,
/// `as_mut_slice`, `next`, `next_back`, and `into_vecdeque`.
#[derive(Clone, Copy, Debug)]
struct NonPow2([u8; 3]);

/// Large over-aligned element (`size_of == 2048 > 1024`, `align_of == 2048`):
/// hits the `RawVec::MIN_NON_ZERO_CAP == 1` arm while keeping `init_uninit_slot`
/// a single scalar write with 2047 genuinely uninitialized padding bytes
/// (non-power-of-two division is tested separately by `NonPow2`).
#[repr(align(2048))]
#[derive(Clone, Copy, Debug)]
pub(super) struct LargeElem(u8);

// SAFETY: `LargeElem` is a `Copy` wrapper around `u8`.
unsafe impl core::clone::TrivialClone for LargeElem {}

/// Number of `DropTracker*` / `DropZst` values dropped so far.
/// Non-zero sentinel initializers are kept defensively against static/constant
/// zero-byte aliasing (historical `kani#5088`, fixed in `#5089`); every harness
/// calls `reset_drops()` / `reset_drop_trace()` before reading.
static mut DROPS: usize = 0x5A5A_5A5A_5A5A_5A5A;

// Defensive non-zero sentinel initializers for custom-allocator deallocation tracking
// (historical `kani#5088`, fixed in `#5089`).
static mut DEALLOCS: usize = 0x5A5A_5A5A_5A5A_5A5D;
static mut LAST_DEALLOC_PTR: usize = 0x5A5A_5A5A_5A5A_5A5E;
static mut LAST_DEALLOC_SIZE: usize = 0x5A5A_5A5A_5A5A_5A5F;
static mut LAST_DEALLOC_TAG: u8 = 0x5A;

/// Custom `Allocator` delegating to `Global` while recording every deallocation
/// `(ptr, size)`. `StatefulAlloc(u8)` below additionally carries non-ZST runtime
/// state (`tag`) verified across `into_vecdeque`, `drop`, `fold`, and `try_fold`.
#[derive(Clone, Copy, Debug)]
struct TrackAlloc;

// SAFETY: Delegates directly to `Global`, upholding all `Allocator` invariants.
unsafe impl crate::alloc::Allocator for TrackAlloc {
    fn allocate(
        &self,
        layout: crate::alloc::Layout,
    ) -> Result<NonNull<[u8]>, crate::alloc::AllocError> {
        Global.allocate(layout)
    }

    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: crate::alloc::Layout) {
        // SAFETY: Kani verification harnesses are single-threaded.
        unsafe {
            DEALLOCS += 1;
            LAST_DEALLOC_PTR = ptr.as_ptr().addr();
            LAST_DEALLOC_SIZE = layout.size();
        }
        // SAFETY: Caller upholds `Allocator::deallocate` preconditions.
        unsafe { Global.deallocate(ptr, layout) }
    }
}

/// Non-ZST stateful custom `Allocator` carrying a symbolic `u8` tag to verify
/// `ManuallyDrop::take(&mut self.alloc)` preserves allocator state in
/// `into_vecdeque` and `dealloc_only`.
#[derive(Clone, Copy, Debug)]
struct StatefulAlloc(u8);

// SAFETY: Delegates directly to `Global`, upholding all `Allocator` invariants.
unsafe impl crate::alloc::Allocator for StatefulAlloc {
    fn allocate(
        &self,
        layout: crate::alloc::Layout,
    ) -> Result<NonNull<[u8]>, crate::alloc::AllocError> {
        Global.allocate(layout)
    }

    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: crate::alloc::Layout) {
        // SAFETY: Kani verification harnesses are single-threaded.
        unsafe {
            DEALLOCS += 1;
            LAST_DEALLOC_PTR = ptr.as_ptr().addr();
            LAST_DEALLOC_SIZE = layout.size();
            LAST_DEALLOC_TAG = self.0;
        }
        // SAFETY: Caller upholds `Allocator::deallocate` preconditions.
        unsafe { Global.deallocate(ptr, layout) }
    }
}

fn reset_deallocs() {
    // SAFETY: Kani verification harnesses are single-threaded.
    unsafe {
        DEALLOCS = 0;
        LAST_DEALLOC_PTR = 0;
        LAST_DEALLOC_SIZE = 0;
        LAST_DEALLOC_TAG = 0;
    }
}

fn deallocs() -> usize {
    // SAFETY: Kani verification harnesses are single-threaded.
    unsafe { DEALLOCS }
}

fn last_dealloc_ptr() -> usize {
    // SAFETY: Kani verification harnesses are single-threaded.
    unsafe { LAST_DEALLOC_PTR }
}

fn last_dealloc_size() -> usize {
    // SAFETY: Kani verification harnesses are single-threaded.
    unsafe { LAST_DEALLOC_SIZE }
}

fn last_dealloc_tag() -> u8 {
    // SAFETY: Kani verification harnesses are single-threaded.
    unsafe { LAST_DEALLOC_TAG }
}

/// 1-byte element with drop glue that counts drops.
#[derive(Debug)]
pub(super) struct DropTracker(u8);

impl Drop for DropTracker {
    fn drop(&mut self) {
        // SAFETY: Kani verification harnesses are single-threaded.
        unsafe { DROPS += 1 };
    }
}

/// 8-byte aligned element with drop glue: gives non-trivial alignment (8) and
/// stride (`sz % 8 == 0`) checks inside the drop-slice summary.
#[repr(align(8))]
#[derive(Debug)]
struct DropTracker8(u64);

impl Drop for DropTracker8 {
    fn drop(&mut self) {
        // SAFETY: Kani verification harnesses are single-threaded.
        unsafe { DROPS += 1 };
    }
}

/// Over-aligned ZST with drop glue: exercises `T::IS_ZST && needs_drop::<T>()`
/// and ZST pointer-alignment invariants during drop.
#[repr(align(16))]
#[derive(Debug)]
struct DropZst;

impl Drop for DropZst {
    fn drop(&mut self) {
        // SAFETY: Kani verification harnesses are single-threaded.
        unsafe { DROPS += 1 };
    }
}

/// 1-byte element combining a validity niche (`NonZero<u8>`) with drop glue.
#[derive(Debug)]
pub(super) struct DropNiche(NonZero<u8>);

impl Drop for DropNiche {
    fn drop(&mut self) {
        // SAFETY: Kani verification harnesses are single-threaded.
        unsafe { DROPS += 1 };
    }
}

/// 1-byte element implementing both `core::clone::TrivialClone` and `Drop` with
/// observable side effects (`DROPS += 1`). Exercises the legal `Drop +
/// TrivialClone` combination on `SpecExtend<&T, slice::Iter<T>>`.
#[derive(Clone, Debug)]
struct DropTc(u8);

// SAFETY: `DropTc::clone` copies the single `u8` field with no side effects and
// produces an independent owned `DropTc` value.
unsafe impl core::clone::TrivialClone for DropTc {}

impl Drop for DropTc {
    fn drop(&mut self) {
        // SAFETY: Kani verification harnesses are single-threaded.
        unsafe { DROPS += 1 };
    }
}

pub(super) fn reset_drops() {
    // SAFETY: Kani verification harnesses are single-threaded.
    unsafe { DROPS = 0 };
}

pub(super) fn drops() -> usize {
    // SAFETY: Kani verification harnesses are single-threaded.
    unsafe { DROPS }
}

/// Drops `container` when its element type `E` has `!mem::needs_drop::<E>()`
/// (O(1) deallocation layout check, zero drop loop) and forgets it only when
/// dropping `container` would invoke an unbounded compiler slice-drop loop.
pub(super) fn finish<E, C>(container: C) {
    if !mem::needs_drop::<E>() {
        drop(container);
    } else {
        mem::forget(container);
    }
}

/// Byte-validity rules, typed construction (leaving padding bytes genuinely
/// uninitialized), pure tag readout, and ZST-aware cover helpers so dead
/// type-specific branches never emit unreachable `kani::cover` goals.
pub(super) trait Shape: Sized {
    const ALLOW_ZERO: bool = true;
    /// Optional fixed bulk-fill byte for shapes whose arbitrary repeated byte
    /// is not valid (e.g. `(char, u8)` uses `0` → `('\0', 0u8)` for bulk fills
    /// while all marked elements use arbitrary symbolic non-zero `u8` values
    /// written via `mark` / `Shape::init_uninit_slot`).
    const FIXED_FILL: Option<u8> = None;

    fn from_byte(b: u8) -> Self;

    fn tag_byte(&self) -> u8;

    /// Pure boolean tag check (no inner `assert!`) so callers can hoist
    /// conditional element assertions to a single top-level `assert!(ok)`
    /// without triggering `--assertion-reach-checks` under `cap > 0` branches
    /// (`kani#4905`).
    fn matches_tag(&self, expect: u8) -> bool {
        self.tag_byte() == expect
    }

    fn any_byte() -> u8 {
        if Self::ALLOW_ZERO { kani::any() } else { kani::any_where(|&b: &u8| b != 0) }
    }

    fn any_fill() -> u8 {
        if let Some(f) = Self::FIXED_FILL { f } else { Self::any_byte() }
    }

    fn any_distinct_from(a: u8) -> u8 {
        kani::any_where(|&b: &u8| (Self::ALLOW_ZERO || b != 0) && b != a)
    }

    fn any_distinct_three(a: u8, b: u8, c: u8) -> u8 {
        kani::any_where(|&x: &u8| (Self::ALLOW_ZERO || x != 0) && x != a && x != b && x != c)
    }

    /// Runs `f` only on non-ZST instantiations so ZST harnesses never emit
    /// dead-branch unreachable `kani::cover` goals.
    fn when_non_zst(f: impl FnOnce()) {
        f();
    }

    /// Runs `f` only on ZST instantiations so non-ZST harnesses never emit
    /// dead-branch unreachable `kani::cover` goals.
    fn when_zst(_f: impl FnOnce()) {}

    /// Runs `f` only on over-aligned ZST instantiations (`align_of::<Self>() > 1`)
    /// so non-ZST and 1-aligned ZST harnesses never emit unreachable covers.
    fn when_aligned_zst(_f: impl FnOnce()) {}

    /// Writes a typed `Self` value tagged with `b` to `p`. Padded shapes
    /// override this to write only non-padding fields via `p.byte_add(offset_of!)`
    /// so padding bytes stay genuinely uninitialized on uninitialized buffers,
    /// `-Z uninit-checks` sees zero `(*p).field` derefs, and CBMC avoids
    /// multi-byte symbolic-offset padding array updates.
    unsafe fn init_uninit_slot(p: *mut Self, b: u8) {
        // SAFETY: Caller guarantees `p` is valid for writes of `Self` and `b`
        // satisfies `Self::ALLOW_ZERO`.
        unsafe { ptr::write(p, Self::from_byte(b)) };
    }
}

impl Shape for u8 {
    fn from_byte(b: u8) -> Self {
        b
    }
    fn tag_byte(&self) -> u8 {
        *self
    }
}
impl Shape for OverAligned {
    fn from_byte(b: u8) -> Self {
        Self(b)
    }
    fn tag_byte(&self) -> u8 {
        self.0
    }
    unsafe fn init_uninit_slot(p: *mut Self, b: u8) {
        // SAFETY: `p` is valid for writes of `OverAligned`; writing `.0` at
        // its byte offset initializes the sole field without touching the 15
        // padding bytes or dereferencing `*p`.
        unsafe { p.byte_add(mem::offset_of!(OverAligned, 0)).cast::<u8>().write(b) };
    }
}
impl Shape for OverAlignedTc {
    fn from_byte(b: u8) -> Self {
        Self(b)
    }
    fn tag_byte(&self) -> u8 {
        self.0
    }
    unsafe fn init_uninit_slot(p: *mut Self, b: u8) {
        // SAFETY: `p` is valid for writes of `OverAlignedTc`; writing `.0` at
        // its byte offset avoids touching the 15 padding bytes or `*p`.
        unsafe { p.byte_add(mem::offset_of!(OverAlignedTc, 0)).cast::<u8>().write(b) };
    }
}
/// Constructs `NonZero<u8>` directly via `#[repr(transparent)]` layout without
/// calling `NonZero::new_unchecked` (whose internal `NonZero::new` transmutes
/// `u8 -> Option<NonZero<u8>>` and triggers a false layout warning under
/// `-Z uninit-checks` in `library/core/src/num/nonzero.rs`).
#[inline]
fn nonzero_u8(b: u8) -> NonZero<u8> {
    assert!(b != 0);
    // SAFETY: Checked `b != 0` immediately above, and `NonZero<u8>` is
    // `#[repr(transparent)]` over a non-zero `u8`.
    unsafe { mem::transmute::<u8, NonZero<u8>>(b) }
}

impl Shape for PaddedNiche {
    const ALLOW_ZERO: bool = false;
    fn from_byte(b: u8) -> Self {
        let nz = nonzero_u8(b);
        Self(nz, u32::from_ne_bytes([b; 4]))
    }
    fn tag_byte(&self) -> u8 {
        self.0.get()
    }
    fn matches_tag(&self, expect: u8) -> bool {
        self.0.get() == expect && self.1 == u32::from_ne_bytes([expect; 4])
    }
    unsafe fn init_uninit_slot(p: *mut Self, b: u8) {
        // SAFETY: Writing each field at its byte offset initializes `PaddedNiche`
        // while leaving the 3 interior padding bytes untouched and avoiding `*p`.
        unsafe {
            p.byte_add(mem::offset_of!(PaddedNiche, 0)).cast::<NonZero<u8>>().write(nonzero_u8(b));
            p.byte_add(mem::offset_of!(PaddedNiche, 1))
                .cast::<u32>()
                .write(u32::from_ne_bytes([b; 4]));
        }
    }
}
impl Shape for (char, u8) {
    const FIXED_FILL: Option<u8> = Some(0);
    fn from_byte(b: u8) -> Self {
        (char::from(b), b)
    }
    fn tag_byte(&self) -> u8 {
        self.1
    }
    fn matches_tag(&self, expect: u8) -> bool {
        self.1 == expect && self.0 == char::from(expect)
    }
    unsafe fn init_uninit_slot(p: *mut Self, b: u8) {
        // SAFETY: Writing each field at its byte offset initializes `(char, u8)`
        // while leaving the 3 padding bytes untouched and avoiding `*p`.
        unsafe {
            p.byte_add(mem::offset_of!((char, u8), 0)).cast::<char>().write(char::from(b));
            p.byte_add(mem::offset_of!((char, u8), 1)).cast::<u8>().write(b);
        }
    }
}
impl Shape for () {
    fn from_byte(_: u8) -> Self {}
    fn tag_byte(&self) -> u8 {
        0
    }
    fn when_non_zst(_f: impl FnOnce()) {}
    fn when_zst(f: impl FnOnce()) {
        f();
    }
}
impl Shape for AlignedZst {
    fn from_byte(_: u8) -> Self {
        AlignedZst
    }
    fn tag_byte(&self) -> u8 {
        0
    }
    fn when_non_zst(_f: impl FnOnce()) {}
    fn when_zst(f: impl FnOnce()) {
        f();
    }
    fn when_aligned_zst(f: impl FnOnce()) {
        f();
    }
}
impl Shape for NonPow2 {
    fn from_byte(b: u8) -> Self {
        Self([b; 3])
    }
    fn tag_byte(&self) -> u8 {
        self.0[0]
    }
}
impl Shape for LargeElem {
    fn from_byte(b: u8) -> Self {
        Self(b)
    }
    fn tag_byte(&self) -> u8 {
        self.0
    }
    unsafe fn init_uninit_slot(p: *mut Self, b: u8) {
        // SAFETY: `p` is valid for writes of `LargeElem`; writing `.0` at its
        // byte offset avoids both `(*p).0` raw-pointer derefs under
        // `-Z uninit-checks` and 2048-byte symbolic-offset CBMC array updates
        // while leaving all 2047 padding bytes untouched.
        unsafe { p.byte_add(mem::offset_of!(LargeElem, 0)).cast::<u8>().write(b) };
    }
}
impl Shape for DropTracker {
    fn from_byte(b: u8) -> Self {
        Self(b)
    }
    fn tag_byte(&self) -> u8 {
        self.0
    }
}
impl Shape for DropTc {
    fn from_byte(b: u8) -> Self {
        Self(b)
    }
    fn tag_byte(&self) -> u8 {
        self.0
    }
}
impl Shape for DropTracker8 {
    fn from_byte(b: u8) -> Self {
        Self(u64::from_ne_bytes([b; 8]))
    }
    fn tag_byte(&self) -> u8 {
        self.0 as u8
    }
}
impl Shape for DropZst {
    fn from_byte(_: u8) -> Self {
        DropZst
    }
    fn tag_byte(&self) -> u8 {
        0
    }
    fn when_non_zst(_f: impl FnOnce()) {}
    fn when_zst(f: impl FnOnce()) {
        f();
    }
    fn when_aligned_zst(f: impl FnOnce()) {
        f();
    }
}
impl Shape for DropNiche {
    const ALLOW_ZERO: bool = false;
    fn from_byte(b: u8) -> Self {
        Self(nonzero_u8(b))
    }
    fn tag_byte(&self) -> u8 {
        self.0.get()
    }
}
impl Shape for NonZero<u8> {
    const ALLOW_ZERO: bool = false;
    fn from_byte(b: u8) -> Self {
        nonzero_u8(b)
    }
    fn tag_byte(&self) -> u8 {
        self.get()
    }
}

/// Three distinct valid marker bytes for `T`: `(fill, first, last)`.
pub(super) fn markers_for<T: Shape>() -> (u8, u8, u8) {
    let fill = T::any_fill();
    let first = T::any_distinct_from(fill);
    let last = kani::any_where(|&b: &u8| (T::ALLOW_ZERO || b != 0) && b != fill && b != first);
    (fill, first, last)
}

/// Pure boolean typed tag check (no inner `assert!`) for hoisted postconditions;
/// validates niches without touching padding bytes or calling `expose_provenance`.
pub(super) unsafe fn tag_matches<T: Shape>(p: *const T, expect: u8) -> bool {
    // SAFETY: Caller guarantees `p` points to an initialized `T`.
    unsafe { (*p).matches_tag(expect) }
}

/// Writes a typed `T` value tagged with `b` to `p` via `Shape::init_uninit_slot`
/// (field-wise `p.byte_add(mem::offset_of!(...)).cast().write(...)` on padded
/// shapes so padding bytes stay untouched and CBMC stays fast).
pub(super) unsafe fn mark<T: Shape>(p: *mut T, b: u8) {
    // SAFETY: Caller guarantees `p` is valid for writes of `T` and `b`
    // satisfies `T::ALLOW_ZERO`.
    unsafe { T::init_uninit_slot(p, b) };
}

/// A symbolic value in `0..=max` biased toward small witnesses under CaDiCaL
/// (default phase `true` → `x = max` → `max - x = 0`, avoiding `kani#4905`).
pub(super) fn down_from(max: usize) -> usize {
    let x: usize = kani::any_where(|&x: &usize| x <= max);
    max - x
}

/// A symbolic value in `0..=max` biased toward small witnesses under MiniSat
/// (default phase `false` → `x = 0`, avoiding `kani#4905` on implicit
/// `--assertion-reach-checks` traces). Ranges over the exact same `0..=max`.
pub(super) fn any_up_to(max: usize) -> usize {
    kani::any_where(|&x: &usize| x <= max)
}

/// Whether a buffer of capacity `cap` is small enough for a cover witness
/// (`<= WITNESS_CAP` elements and `<= WITNESS_CAP * 16` bytes, ~135 KiB, so
/// `LargeElem` witnesses stay well within CBMC memory limits while leaving all
/// `size_of <= 16` shapes at `cap <= WITNESS_CAP`). ZST buffers own no storage
/// (`cap == usize::MAX`), so always qualify.
pub(super) fn witness_ok<T>(cap: usize) -> bool {
    T::IS_ZST || (cap <= WITNESS_CAP && cap.saturating_mul(mem::size_of::<T>()) <= WITNESS_CAP * 16)
}

/// Deep element-count threshold for cover properties: `4096` for ZSTs and
/// `size_of <= 16` shapes, and `(4096 / size_of::<T>()).max(4)` (`>= 10 KiB`
/// for `LargeElem`) so every cover witness stays within `witness_ok::<T>`.
pub(super) fn deep_threshold<T>() -> usize {
    if T::IS_ZST || mem::size_of::<T>() <= 16 { 4096 } else { (4096 / mem::size_of::<T>()).max(4) }
}

/// Mode selector for `SpecExtend` harnesses so safety-only instantiations
/// (`LargeElem`) emit zero dead-branch unreachable `kani::cover` goals.
trait ExtendMode {
    const CHECK_CONTENTS: bool;
    fn when_contents(f: impl FnOnce());
}

struct FullContents;
impl ExtendMode for FullContents {
    const CHECK_CONTENTS: bool = true;
    fn when_contents(f: impl FnOnce()) {
        f();
    }
}

struct SafetyOnly;
impl ExtendMode for SafetyOnly {
    const CHECK_CONTENTS: bool = false;
    fn when_contents(_f: impl FnOnce()) {}
}

/// A `Vec<T>` with symbolic capacity (at most `max_bytes` bytes of storage)
/// and symbolic length. Initializes the live range `[0..len]` with valid
/// background bytes (`0` if `T::ALLOW_ZERO`, else `1`, leaving spare capacity
/// `[len..cap]` genuinely uninitialized); callers then overwrite marked witness
/// slots field-wise via `mark(...)` (`Shape::init_uninit_slot`). Note that bulk
/// `write_bytes` initializes padding bytes on unmarked background elements;
/// zero-`write_bytes` padding coverage is provided by concrete `_witness`
/// harnesses and VeriFast proofs.
fn any_vec_opt<T: Shape>(max_bytes: usize, use_up_to: bool) -> Vec<T> {
    let pick = |m: usize| if use_up_to { any_up_to(m) } else { down_from(m) };
    if T::IS_ZST {
        let mut v = Vec::<T>::new();
        let len = pick(usize::MAX);
        // SAFETY: `T` is a ZST, so capacity is `usize::MAX` and elements need no storage.
        unsafe { v.set_len(len) };
        return v;
    }
    let bg_fill = if T::ALLOW_ZERO { 0u8 } else { 1u8 };
    let cap = pick(max_bytes / mem::size_of::<T>());
    let len = pick(cap);
    if cap == 0 {
        return Vec::new();
    }
    let layout = crate::alloc::Layout::array::<T>(cap).unwrap();
    // SAFETY: `cap > 0` and `size_of::<T>() > 0`, so `layout.size() > 0`.
    let p = unsafe { crate::alloc::alloc(layout) };
    kani::assume(!p.is_null());
    if len > 0 {
        // SAFETY: `len <= cap`; spare capacity `[len..cap]` remains uninitialized.
        unsafe {
            core::intrinsics::write_bytes(p, bg_fill, len * mem::size_of::<T>());
        }
    }
    // SAFETY: `p` came from `Global::alloc` with `Layout::array::<T>(cap)` and `[0..len]` is valid.
    unsafe { Vec::from_raw_parts(p.cast::<T>(), len, cap) }
}

/// An `IntoIter<T, A>` with symbolic capacity, length, and optional front
/// advance. When `init_live` is `false` (used by single-step/accessor harnesses
/// and `next_chunk`), backing storage starts completely uninitialized (zero
/// `write_bytes`), and callers initialize only accessed/witness slots field-wise
/// via `mark` / `Shape::init_uninit_slot` so all struct padding and untouched
/// slots remain genuinely uninitialized. When `init_live` is `true` (used by
/// unbounded bulk-copy and loop-havoc harnesses), the live remaining slice
/// `[adv..len]` is initialized with valid bytes `T::any_fill()` (leaving
/// consumed `[0..adv]` and spare `[len..cap]` uninitialized), and callers
/// overwrite witness slots field-wise via `mark(...)`.
fn any_into_iter_opt<T: Shape, A: crate::alloc::Allocator>(
    max_bytes: usize,
    may_advance: bool,
    alloc: A,
    use_up_to: bool,
    init_live: bool,
) -> (IntoIter<T, A>, usize) {
    let pick = |m: usize| if use_up_to { any_up_to(m) } else { down_from(m) };
    let (buf, cap, len, adv) = if T::IS_ZST {
        let n = pick(MAX_ALLOCATION_BYTES);
        (NonNull::<T>::dangling(), usize::MAX, n, 0)
    } else {
        let fill = T::any_fill();
        let cap = pick(max_bytes / mem::size_of::<T>());
        let len = pick(cap);
        let adv = if may_advance { pick(len) } else { 0 };
        let n = len - adv;
        let buf = if cap == 0 {
            NonNull::<T>::dangling()
        } else {
            let layout = crate::alloc::Layout::array::<T>(cap).unwrap();
            // SAFETY: `cap > 0` and `size_of::<T>() > 0`, so `layout.size() > 0`.
            let p = unsafe { crate::alloc::alloc(layout) };
            kani::assume(!p.is_null());
            if init_live && n > 0 {
                // SAFETY: `adv + n == len <= cap`; `[0..adv]` and `[len..cap]` stay uninit.
                unsafe {
                    core::intrinsics::write_bytes(
                        p.add(adv * mem::size_of::<T>()),
                        fill,
                        n * mem::size_of::<T>(),
                    );
                }
            }
            // SAFETY: `p` is non-null and properly aligned for `T`.
            unsafe { NonNull::new_unchecked(p.cast::<T>()) }
        };
        (buf, cap, len, adv)
    };
    let n = len - adv;
    let (ptr, end) = if T::IS_ZST {
        (buf, buf.as_ptr().cast_const().wrapping_byte_add(n))
    } else {
        // SAFETY: `adv <= len <= cap`, both within the allocation (or dangling for `cap == 0`).
        unsafe { (buf.add(adv), buf.as_ptr().add(len) as *const T) }
    };
    let it = IntoIter { buf, phantom: PhantomData, cap, alloc: ManuallyDrop::new(alloc), ptr, end };
    (it, n)
}

fn any_into_iter_live_in<T: Shape, A: crate::alloc::Allocator>(
    max_bytes: usize,
    may_advance: bool,
    alloc: A,
) -> (IntoIter<T, A>, usize) {
    any_into_iter_opt(max_bytes, may_advance, alloc, false, true)
}

/// `SpecExtend<T, IntoIter<T, A2>>::spec_extend`: appends all remaining elements
/// in order across distinct allocators (`Vec<T, Global>` extended from
/// `IntoIter<T, TrackAlloc>`), keeps `len <= capacity`, verifies exact source
/// deallocation via `TrackAlloc`, and drops nothing.
///
/// Unbounded `check_spec_extend_into_iter_*` harnesses (`SafetyOnly`, up to
/// `BUDGET`) prove full memory safety, bounds, alignment, non-overlap, length,
/// capacity, and `TrackAlloc` deallocation across all symbolic sizes up to
/// `2^49` bytes without hitting CBMC's `--json-ui` `<builtin-library-memcpy>`
/// VLA trace-serialization OOM (`kani#4905`). Paired `_contents_*` harnesses
/// (`FullContents`, up to `EXTEND_CONTENTS_CAP = 4352` elements, `> 4096` deep) prove
/// universally quantified typed element integrity across every prefix slot
/// `0..old_len` and every appended slot `old_len..old_len + count` (writing
/// witness slots field-wise via `mark` over a `write_bytes` background fill).
fn spec_extend_into_iter<T: Shape, M: ExtendMode>(budget: usize) {
    let use_up_to = !T::IS_ZST;
    let pick = |m: usize| if use_up_to { any_up_to(m) } else { down_from(m) };
    let tag = T::any_byte();
    let mut dst = any_vec_opt::<T>(budget, use_up_to);
    let (it, count) = any_into_iter_opt::<T, TrackAlloc>(budget, true, TrackAlloc, use_up_to, true);
    let (old_len, old_cap) = (dst.len(), dst.capacity());
    let (old_it_buf, old_it_cap) = (it.buf, it.cap);
    let check_dst: bool = kani::any();
    let i = if check_dst && old_len > 0 { pick(old_len.saturating_sub(1)) } else { 0 };
    let k = if !check_dst && count > 0 { pick(count.saturating_sub(1)) } else { 0 };
    if M::CHECK_CONTENTS && !T::IS_ZST {
        if check_dst {
            if old_len > 0 {
                // SAFETY: `i < old_len <= old_cap`; `mark` writes non-padding fields of slot `i`.
                unsafe { mark(dst.as_mut_ptr().add(i), tag) };
            }
        } else if count > 0 {
            // SAFETY: `k < count` is inside `it`'s live remaining slice.
            unsafe { mark(it.ptr.as_ptr().add(k), tag) };
        }
    }
    let tiny = |cap: usize| T::IS_ZST || cap <= 64;
    let small_bytes = |cap: usize| {
        T::IS_ZST
            || (cap <= WITNESS_CAP && cap.saturating_mul(mem::size_of::<T>()) <= WITNESS_CAP * 16)
    };
    let (src_cap, dst_ok, src_ok) = (it.cap, small_bytes(old_cap), small_bytes(it.cap));
    let deep = if T::IS_ZST { 4096 } else { (4096 / mem::size_of::<T>()).max(4) };
    if T::IS_ZST {
        // `reserve` panics with "capacity overflow" past `usize::MAX`.
        kani::assume(old_len.checked_add(count).is_some());
    }
    reset_drops();
    reset_deallocs();
    <Vec<T> as SpecExtend<T, IntoIter<T, TrackAlloc>>>::spec_extend(&mut dst, it);
    let new_len = old_len.wrapping_add(count);
    let mut ok = drops() == 0 && dst.len() == new_len && dst.len() <= dst.capacity();
    if !T::IS_ZST && old_it_cap > 0 {
        ok &= deallocs() == 1
            && last_dealloc_ptr() == old_it_buf.as_ptr().addr()
            && last_dealloc_size() == old_it_cap.wrapping_mul(mem::size_of::<T>());
    } else {
        ok &= deallocs() == 0;
    }
    if M::CHECK_CONTENTS && !T::IS_ZST {
        if check_dst {
            if old_len > 0 {
                // SAFETY: `i < old_len <= dst.len()`.
                ok &= unsafe { tag_matches(dst.as_ptr().add(i), tag) };
            }
        } else if count > 0 {
            // SAFETY: `old_len + k < dst.len()`.
            ok &= unsafe { tag_matches(dst.as_ptr().add(old_len.wrapping_add(k)), tag) };
        }
    }
    assert!(ok);
    if M::CHECK_CONTENTS {
        M::when_contents(|| {
            T::when_non_zst(|| {
                kani::cover(
                    src_ok && tiny(old_cap) && !check_dst && count > 0 && k > 4096,
                    "deep moved element checked",
                );
            });
        });
    }
    kani::cover(src_ok && tiny(old_cap) && count > deep, "deep source");
    kani::cover(dst_ok && tiny(src_cap) && old_len > deep && count > 0, "deep destination");
    kani::cover(tiny(old_cap) && tiny(src_cap) && count == 0, "empty source");
    // A ZST destination has capacity `usize::MAX` and never grows.
    T::when_non_zst(|| {
        kani::cover(tiny(old_cap) && tiny(src_cap) && new_len > old_cap, "destination had to grow");
        kani::cover(
            tiny(old_cap) && tiny(src_cap) && count > 0 && new_len <= old_cap,
            "nonempty append without growth",
        );
    });
    finish::<T, _>(dst);
}

fn check_spec_extend_into_iter<T: Shape>() {
    spec_extend_into_iter::<T, SafetyOnly>(BUDGET)
}

fn check_spec_extend_into_iter_contents<T: Shape>() {
    spec_extend_into_iter::<T, FullContents>(EXTEND_CONTENTS_CAP * mem::size_of::<T>())
}

/// `SpecFromIter<T, IntoIter<T>>::from_iter` on an unadvanced iterator:
/// reuses the buffer directly with original elements intact and zero drops.
///
/// Unbounded `check_from_iter_into_iter_*` harnesses (`SafetyOnly`, up to
/// `MAX_ALLOCATION_BYTES`, `init_live = true`) prove O(1) buffer reuse, length,
/// capacity, and zero drops across all symbolic sizes with 100% validly
/// initialized live elements (avoiding CBMC's `--json-ui` symbolic-array trace
/// OOM `kani#4905`); paired `_contents_*` harnesses (`FullContents`, up to
/// `EXTEND_CONTENTS_CAP = 4352` elements, `> 4096` deep) prove universally
/// quantified typed element preservation at symbolic `j` and `k` (writing
/// witness slots field-wise via `mark` over a `write_bytes` background fill).
fn check_from_iter_into_iter_mode<T: Shape, M: ExtendMode>(budget: usize) {
    let use_up_to = !T::IS_ZST;
    let pick = |m: usize| if use_up_to { any_up_to(m) } else { down_from(m) };
    let src_fill = T::any_fill();
    let marker = T::any_distinct_from(src_fill);
    let (it, count) = any_into_iter_opt::<T, Global>(budget, false, Global, use_up_to, true);
    let k = if M::CHECK_CONTENTS && count > 0 { pick(count - 1) } else { 0 };
    let j = if M::CHECK_CONTENTS && count > 0 { pick(count - 1) } else { 0 };
    if M::CHECK_CONTENTS && !T::IS_ZST && count > 0 {
        // SAFETY: `k < count` and `j < count` are inside `it`'s live buffer.
        unsafe {
            if j != k {
                mark(it.ptr.as_ptr().add(j), src_fill);
            }
            mark(it.ptr.as_ptr().add(k), marker);
        }
    }
    let buf = it.buf.as_ptr();
    let small = witness_ok::<T>(it.cap);
    let deep = deep_threshold::<T>();
    reset_drops();
    let v = <Vec<T> as SpecFromIter<T, IntoIter<T>>>::from_iter(it);
    let mut ok = drops() == 0
        && v.len() == count
        && v.len() <= v.capacity()
        && v.as_ptr() == buf as *const T;
    if M::CHECK_CONTENTS && !T::IS_ZST && count > 0 {
        // SAFETY: `k < count == v.len()` and `j < count == v.len()`.
        ok &= unsafe { tag_matches(v.as_ptr().add(k), marker) };
        if j != k {
            ok &= unsafe { tag_matches(v.as_ptr().add(j), src_fill) };
            M::when_contents(|| {
                T::when_non_zst(|| kani::cover(small && j > deep, "deep moved element checked"))
            });
        }
    }
    assert!(ok);
    kani::cover(small && count > deep, "unadvanced: buffer reused as is");
    finish::<T, _>(v);
}

fn check_from_iter_into_iter<T: Shape>() {
    check_from_iter_into_iter_mode::<T, SafetyOnly>(MAX_ALLOCATION_BYTES)
}

fn check_from_iter_into_iter_contents<T: Shape>() {
    check_from_iter_into_iter_mode::<T, FullContents>(EXTEND_CONTENTS_CAP * mem::size_of::<T>())
}

/// `SpecFromIter<T, IntoIter<T>>::from_iter` on an iterator advanced by a
/// symbolic, nonzero number of elements: either shifts remaining elements to
/// the front via `ptr::copy` and reuses the buffer, or allocates a fresh vector
/// via `SpecExtend<IntoIter>`.
///
/// Unbounded harnesses verify memory safety of `ptr::copy` (bounds, alignment,
/// liveness), length/capacity, and buffer-reuse condition across `BUDGET`;
/// concrete-size `_witness` harnesses below verify every shifted element value
/// (killing `ptr::copy` deletion/swap mutants without triggering CBMC
/// symbolic-offset overlapping-memmove divergence).
fn check_from_iter_into_iter_advanced<T: Shape>() {
    let (it, count) = any_into_iter_opt::<T, Global>(BUDGET, true, Global, true, true);
    let advanced = it.buf != it.ptr;
    kani::assume(advanced);
    let reuse = count >= it.cap / 2;
    let buf = it.buf.as_ptr();
    let small = witness_ok::<T>(it.cap);
    let deep = deep_threshold::<T>();
    reset_drops();
    let v = <Vec<T> as SpecFromIter<T, IntoIter<T>>>::from_iter(it);
    assert!(drops() == 0);
    assert!(v.len() == count);
    assert!(v.len() <= v.capacity());
    assert!((v.as_ptr() == buf as *const T) == reuse);
    kani::cover(small && reuse && count > deep, "advanced: shifted to front");
    kani::cover(small && !reuse && count > deep, "advanced and sparse: fresh vector");
    finish::<T, _>(v);
}

/// Concrete-size content witness for `SpecFromIter<T, IntoIter<T>>::from_iter`
/// exercising BOTH the overlapping in-place `ptr::copy` shift (`cap=4, adv=1,
/// count=3`) and the sparse fresh-vector path (`cap=4, adv=3, count=1`) with
/// symbolic distinct typed element values (zero `write_bytes`; padding stays
/// genuinely uninitialized).
fn check_from_iter_into_iter_advanced_witness<T: Shape>() {
    let (b0, b1, b2) = markers_for::<T>();
    // Case 1: overlapping in-place shift (`cap = 4, adv = 1, count = 3 >= cap / 2`).
    {
        let layout = crate::alloc::Layout::array::<T>(4).unwrap();
        // SAFETY: `4 * size_of::<T>() > 0` (only instantiated on non-ZST types).
        let p = unsafe { crate::alloc::alloc(layout) };
        kani::assume(!p.is_null());
        // SAFETY: `p` is non-null and aligned for `T`.
        let buf: NonNull<T> = unsafe { NonNull::new_unchecked(p.cast::<T>()) };
        // SAFETY: Slots 1..4 are inside the 4-element allocation; slot 0 stays uninit.
        unsafe {
            mark(buf.as_ptr().add(1), b0);
            mark(buf.as_ptr().add(2), b1);
            mark(buf.as_ptr().add(3), b2);
        }
        // SAFETY: `1 <= 4` within the 4-element allocation.
        let (ptr, end) = unsafe { (buf.add(1), buf.as_ptr().add(4) as *const T) };
        let it = IntoIter {
            buf,
            phantom: PhantomData,
            cap: 4,
            alloc: ManuallyDrop::new(Global),
            ptr,
            end,
        };
        reset_drops();
        let v = <Vec<T> as SpecFromIter<T, IntoIter<T>>>::from_iter(it);
        assert!(drops() == 0);
        assert!(v.len() == 3 && v.capacity() == 4 && v.as_ptr() == buf.as_ptr() as *const T);
        // SAFETY: `0..3` are initialized by `ptr::copy`.
        unsafe {
            assert!(tag_matches(v.as_ptr(), b0));
            assert!(tag_matches(v.as_ptr().add(1), b1));
            assert!(tag_matches(v.as_ptr().add(2), b2));
        }
        finish::<T, _>(v);
    }
    // Case 2: sparse fresh-vector fallback (`cap = 4, adv = 3, count = 1 < cap / 2`).
    {
        let layout = crate::alloc::Layout::array::<T>(4).unwrap();
        // SAFETY: `4 * size_of::<T>() > 0`.
        let p = unsafe { crate::alloc::alloc(layout) };
        kani::assume(!p.is_null());
        // SAFETY: `p` is non-null and aligned for `T`.
        let buf: NonNull<T> = unsafe { NonNull::new_unchecked(p.cast::<T>()) };
        // SAFETY: Slot 3 is inside the 4-element allocation; slots 0..3 stay uninit.
        unsafe { mark(buf.as_ptr().add(3), b2) };
        // SAFETY: `3 <= 4` within the 4-element allocation.
        let (ptr, end) = unsafe { (buf.add(3), buf.as_ptr().add(4) as *const T) };
        let it = IntoIter {
            buf,
            phantom: PhantomData,
            cap: 4,
            alloc: ManuallyDrop::new(Global),
            ptr,
            end,
        };
        reset_drops();
        let v = <Vec<T> as SpecFromIter<T, IntoIter<T>>>::from_iter(it);
        assert!(drops() == 0);
        assert!(v.len() == 1 && v.as_ptr() != buf.as_ptr() as *const T);
        // SAFETY: `0 < 1 == v.len()`.
        assert!(unsafe { tag_matches(v.as_ptr(), b2) });
        finish::<T, _>(v);
    }
    kani::cover(true, "advanced witness both shift and sparse fallback reached");
}

macro_rules! gen_harnesses {
    ($check:ident: $($(#[$attr:meta])* $name:ident => $t:ty),* $(,)?) => {
        $(
            #[kani::proof]
            $(#[$attr])*
            fn $name() {
                $check::<$t>();
            }
        )*
    };
}

// Symbolic-length safety harnesses across all 10 shapes (`BUDGET` = 2^49 bytes
// for non-ZSTs; destination `Vec` up to `usize::MAX` and source `IntoIter` up
// to `MAX_ALLOCATION_BYTES = 2^51 - 1` for ZSTs due to CBMC's 52-bit offset
// width), paired with `check_spec_extend_into_iter_contents_*`
// (up to `EXTEND_CONTENTS_CAP = 4352` elements, `> 4096` deep) for universally
// quantified typed element integrity without hitting `kani#4905`.
gen_harnesses! { check_spec_extend_into_iter:
    #[kani::solver(minisat)]
    check_spec_extend_into_iter_u8 => u8,
    #[kani::solver(minisat)]
    check_spec_extend_into_iter_overaligned => OverAligned,
    #[kani::solver(minisat)]
    check_spec_extend_into_iter_padded_niche => PaddedNiche,
    #[kani::solver(minisat)]
    check_spec_extend_into_iter_char_u8 => (char, u8),
    #[kani::solver(minisat)]
    check_spec_extend_into_iter_large => LargeElem,
    check_spec_extend_into_iter_zst => (),
    check_spec_extend_into_iter_aligned_zst => AlignedZst,
    #[kani::solver(minisat)]
    check_spec_extend_into_iter_drop_tracker => DropTracker,
    #[kani::solver(minisat)]
    check_spec_extend_into_iter_drop_niche => DropNiche,
    #[kani::solver(minisat)]
    check_spec_extend_into_iter_nonzero => NonZero<u8>,
}

gen_harnesses! { check_spec_extend_into_iter_contents:
    #[kani::solver(minisat)]
    check_spec_extend_into_iter_contents_u8 => u8,
    #[kani::solver(minisat)]
    check_spec_extend_into_iter_contents_overaligned => OverAligned,
    #[kani::solver(minisat)]
    check_spec_extend_into_iter_contents_padded_niche => PaddedNiche,
    #[kani::solver(minisat)]
    check_spec_extend_into_iter_contents_char_u8 => (char, u8),
    #[kani::solver(minisat)]
    check_spec_extend_into_iter_contents_drop_tracker => DropTracker,
    #[kani::solver(minisat)]
    check_spec_extend_into_iter_contents_drop_niche => DropNiche,
    #[kani::solver(minisat)]
    check_spec_extend_into_iter_contents_nonzero => NonZero<u8>,
}

gen_harnesses! { check_from_iter_into_iter:
    #[kani::solver(minisat)]
    check_from_iter_into_iter_u8 => u8,
    #[kani::solver(minisat)]
    check_from_iter_into_iter_overaligned => OverAligned,
    #[kani::solver(minisat)]
    check_from_iter_into_iter_padded_niche => PaddedNiche,
    #[kani::solver(minisat)]
    check_from_iter_into_iter_char_u8 => (char, u8),
    #[kani::solver(minisat)]
    check_from_iter_into_iter_large => LargeElem,
    check_from_iter_into_iter_zst => (),
    check_from_iter_into_iter_aligned_zst => AlignedZst,
    #[kani::solver(minisat)]
    check_from_iter_into_iter_drop_tracker => DropTracker,
    #[kani::solver(minisat)]
    check_from_iter_into_iter_drop_niche => DropNiche,
    #[kani::solver(minisat)]
    check_from_iter_into_iter_nonzero => NonZero<u8>,
}

gen_harnesses! { check_from_iter_into_iter_contents:
    #[kani::solver(minisat)]
    check_from_iter_into_iter_contents_u8 => u8,
    #[kani::solver(minisat)]
    check_from_iter_into_iter_contents_overaligned => OverAligned,
    #[kani::solver(minisat)]
    check_from_iter_into_iter_contents_padded_niche => PaddedNiche,
    #[kani::solver(minisat)]
    check_from_iter_into_iter_contents_char_u8 => (char, u8),
    #[kani::solver(minisat)]
    check_from_iter_into_iter_contents_drop_tracker => DropTracker,
    #[kani::solver(minisat)]
    check_from_iter_into_iter_contents_drop_niche => DropNiche,
    #[kani::solver(minisat)]
    check_from_iter_into_iter_contents_nonzero => NonZero<u8>,
}

gen_harnesses! { check_from_iter_into_iter_advanced:
    #[kani::solver(minisat)]
    check_from_iter_into_iter_advanced_u8 => u8,
    #[kani::solver(minisat)]
    check_from_iter_into_iter_advanced_overaligned => OverAligned,
    #[kani::solver(minisat)]
    check_from_iter_into_iter_advanced_padded_niche => PaddedNiche,
    #[kani::solver(minisat)]
    check_from_iter_into_iter_advanced_char_u8 => (char, u8),
    #[kani::solver(minisat)]
    check_from_iter_into_iter_advanced_large => LargeElem,
    #[kani::solver(minisat)]
    check_from_iter_into_iter_advanced_drop_tracker => DropTracker,
    #[kani::solver(minisat)]
    check_from_iter_into_iter_advanced_drop_niche => DropNiche,
    #[kani::solver(minisat)]
    check_from_iter_into_iter_advanced_nonzero => NonZero<u8>,
}

gen_harnesses! { check_from_iter_into_iter_advanced_witness:
    check_from_iter_into_iter_advanced_witness_u8 => u8,
    check_from_iter_into_iter_advanced_witness_overaligned => OverAligned,
    check_from_iter_into_iter_advanced_witness_padded_niche => PaddedNiche,
    check_from_iter_into_iter_advanced_witness_char_u8 => (char, u8),
    check_from_iter_into_iter_advanced_witness_drop_tracker => DropTracker,
    check_from_iter_into_iter_advanced_witness_drop_niche => DropNiche,
    check_from_iter_into_iter_advanced_witness_nonzero => NonZero<u8>,
}

// ---------------------------------------------------------------------------
// `SpecFromIterNested::from_iter` (default, non-`TrustedLen` impl)
// ---------------------------------------------------------------------------

// Defensive non-zero sentinel initializers for modular `extend_desugared` handoff checks
// (historical `kani#5088`, fixed in `#5089`).
static mut EXTEND_CALLED: bool = true;
static mut EXTEND_PRE_LEN: usize = 0x5A5A_5A5A_5A5A_5A60;
static mut EXTEND_PRE_CAP: usize = 0x5A5A_5A5A_5A5A_5A61;
static mut EXTEND_HINT_LOWER: usize = 0x5A5A_5A5A_5A5A_5A62;

fn reset_extend_trace() {
    // SAFETY: Kani verification harnesses are single-threaded.
    unsafe {
        EXTEND_CALLED = false;
        EXTEND_PRE_LEN = 0;
        EXTEND_PRE_CAP = 0;
        EXTEND_HINT_LOWER = 0;
    }
}

/// Precondition-checking no-op harness stub for `Vec::extend_desugared` (NOT an
/// output-matching refinement). Checks the handoff preconditions established by
/// `SpecFromIterNested::from_iter` (`self.len() == 1`, `self.capacity() >= 1`)
/// for symbolic remaining iterator counts (`0..=usize::MAX`) and `size_hint`
/// lower bounds (`0..=usize::MAX`). Unbounded verification of the real
/// `Vec::extend_desugared` loop relies on VeriFast (`verifast-proofs/alloc/vec/spec_iter.rs/`).
impl<T, A: crate::alloc::Allocator> Vec<T, A> {
    fn extend_desugared_symbolic_stub<I: Iterator<Item = T>>(&mut self, iterator: I) {
        assert!(self.len() == 1);
        assert!(self.capacity() >= 1);
        let (lower, _) = iterator.size_hint();
        // SAFETY: Kani verification harnesses are single-threaded.
        unsafe {
            EXTEND_CALLED = true;
            EXTEND_PRE_LEN = self.len();
            EXTEND_PRE_CAP = self.capacity();
            EXTEND_HINT_LOWER = lower;
        }
    }
}

/// Unbounded non-`TrustedLen` iterator whose remaining count `rem` ranges over
/// all of `0..=usize::MAX` and whose `size_hint` lower bound is completely
/// unconstrained (`0..=usize::MAX`).
struct SymbolicIter<T> {
    rem: usize,
    first_tag: u8,
    lower: usize,
    phantom: PhantomData<T>,
}

impl<T: Shape> Iterator for SymbolicIter<T> {
    type Item = T;
    fn next(&mut self) -> Option<T> {
        if self.rem == 0 {
            None
        } else {
            self.rem -= 1;
            Some(T::from_byte(self.first_tag))
        }
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.lower, None)
    }
}

/// Symbolic-length Kani verification of `SpecFromIterNested::from_iter` (default
/// impl) modulo the no-op `Vec::extend_desugared_symbolic_stub`: verifies the
/// unrolled first iteration (`with_capacity`, `ptr::write`, `set_len(1)`) and
/// `SpecExtend::spec_extend` handoff for symbolic `rem: 0..=usize::MAX` and
/// `size_hint` lower bound up to CBMC's object bound (`MAX_ALLOCATION_BYTES` for
/// non-ZST, `usize::MAX` for ZST). Unbounded verification of the real
/// `Vec::extend_desugared` loop itself is provided by VeriFast (`spec_iter.rs`).
fn check_from_iter_nested_unbounded_mode<T: Shape, M: ExtendMode>() {
    let tag1 = T::any_byte();
    let rem: usize = kani::any();
    let lower: usize = kani::any();
    let initial = cmp::max(RawVec::<T>::MIN_NON_ZERO_CAP, lower.saturating_add(1));
    if !T::IS_ZST {
        kani::assume(
            initial.checked_mul(mem::size_of::<T>()).is_some_and(|b| b <= MAX_ALLOCATION_BYTES),
        );
    }
    let iter = SymbolicIter::<T> { rem, first_tag: tag1, lower, phantom: PhantomData };
    reset_drops();
    reset_extend_trace();
    let v = <Vec<T> as SpecFromIterNested<T, SymbolicIter<T>>>::from_iter(iter);
    // Hoist conditional postconditions into a single top-level `assert!(ok)` so
    // `--assertion-reach-checks` never generates an unbounded witness trace
    // inside `rem != 0` (`kani#4905`).
    let mut ok = drops() == 0;
    if rem == 0 {
        // SAFETY: Single-threaded harness.
        ok &= unsafe { !EXTEND_CALLED }
            && v.len() == 0
            && v.capacity() == if T::IS_ZST { usize::MAX } else { 0 };
    } else {
        // SAFETY: Single-threaded harness.
        ok &= unsafe {
            EXTEND_CALLED
                && EXTEND_PRE_LEN == 1
                && EXTEND_PRE_CAP == v.capacity()
                && EXTEND_HINT_LOWER == lower
        };
        ok &= v.len() == 1 && (T::IS_ZST || v.capacity() >= initial);
        if M::CHECK_CONTENTS && !T::IS_ZST {
            // SAFETY: `0 < 1 == v.len()`, initialized by `SpecFromIterNested::from_iter`'s `ptr::write`.
            ok &= unsafe { tag_matches(v.as_ptr(), tag1) };
        }
    }
    assert!(ok);
    // Cap cover-witness storage in bytes (`<= WITNESS_CAP * 16`, ~135 KB) so
    // `LargeElem` (`size_of == 2048`) cover traces stay well within CBMC memory
    // limits (`kani#4905`); the safety proof itself remains unbounded up to `MAX_ALLOCATION_BYTES`.
    let small = T::IS_ZST
        || (initial <= WITNESS_CAP
            && initial.saturating_mul(mem::size_of::<T>()) <= WITNESS_CAP * 16);
    let deep_lower = if T::IS_ZST { 4096 } else { (4096 / mem::size_of::<T>()).max(4) };
    kani::cover(rem == 0, "empty iterator");
    kani::cover(rem == 1 && lower == 0, "single element, min non-zero capacity");
    kani::cover(small && rem > 4096 && lower > deep_lower, "deep unbounded iterator and size_hint");
    T::when_zst(|| kani::cover(rem == usize::MAX && lower == usize::MAX, "saturating size_hint"));
    finish::<T, _>(v);
}

fn check_from_iter_nested_unbounded<T: Shape>() {
    check_from_iter_nested_unbounded_mode::<T, FullContents>()
}

fn check_from_iter_nested_unbounded_safety<T: Shape>() {
    check_from_iter_nested_unbounded_mode::<T, SafetyOnly>()
}

gen_harnesses! { check_from_iter_nested_unbounded:
    #[kani::solver(minisat)]
    #[kani::stub(Vec::extend_desugared, Vec::extend_desugared_symbolic_stub)]
    check_from_iter_nested_unbounded_u8 => u8,
    #[kani::solver(minisat)]
    #[kani::stub(Vec::extend_desugared, Vec::extend_desugared_symbolic_stub)]
    check_from_iter_nested_unbounded_overaligned => OverAligned,
    #[kani::solver(minisat)]
    #[kani::stub(Vec::extend_desugared, Vec::extend_desugared_symbolic_stub)]
    check_from_iter_nested_unbounded_padded_niche => PaddedNiche,
    #[kani::solver(minisat)]
    #[kani::stub(Vec::extend_desugared, Vec::extend_desugared_symbolic_stub)]
    check_from_iter_nested_unbounded_char_u8 => (char, u8),
    #[kani::stub(Vec::extend_desugared, Vec::extend_desugared_symbolic_stub)]
    check_from_iter_nested_unbounded_zst => (),
    #[kani::stub(Vec::extend_desugared, Vec::extend_desugared_symbolic_stub)]
    check_from_iter_nested_unbounded_aligned_zst => AlignedZst,
    #[kani::solver(minisat)]
    #[kani::stub(Vec::extend_desugared, Vec::extend_desugared_symbolic_stub)]
    check_from_iter_nested_unbounded_drop_tracker => DropTracker,
    #[kani::solver(minisat)]
    #[kani::stub(Vec::extend_desugared, Vec::extend_desugared_symbolic_stub)]
    check_from_iter_nested_unbounded_drop_niche => DropNiche,
    #[kani::solver(minisat)]
    #[kani::stub(Vec::extend_desugared, Vec::extend_desugared_symbolic_stub)]
    check_from_iter_nested_unbounded_nonzero => NonZero<u8>,
}

gen_harnesses! { check_from_iter_nested_unbounded_safety:
    #[kani::solver(minisat)]
    #[kani::stub(Vec::extend_desugared, Vec::extend_desugared_symbolic_stub)]
    check_from_iter_nested_unbounded_large => LargeElem,
}

/// Symbolic-length Kani verification of the default
/// `<Vec<T> as SpecFromIter<T, I>>::from_iter` impl (`spec_from_iter.rs:28-35`,
/// delegating to `SpecFromIterNested::from_iter`) modulo the no-op
/// `Vec::extend_desugared_symbolic_stub` across all five Issue #734 Option A
/// axes. Unbounded verification of the unstubbed real `extend_desugared` loop
/// relies on VeriFast (`verifast-proofs/alloc/vec/spec_iter.rs/`).
fn check_from_iter_default_unbounded_mode<T: Shape, M: ExtendMode>() {
    let tag1 = T::any_byte();
    let rem: usize = kani::any();
    let lower: usize = kani::any();
    let initial = cmp::max(RawVec::<T>::MIN_NON_ZERO_CAP, lower.saturating_add(1));
    if !T::IS_ZST {
        kani::assume(
            initial.checked_mul(mem::size_of::<T>()).is_some_and(|b| b <= MAX_ALLOCATION_BYTES),
        );
    }
    let iter = SymbolicIter::<T> { rem, first_tag: tag1, lower, phantom: PhantomData };
    reset_drops();
    reset_extend_trace();
    let v = <Vec<T> as SpecFromIter<T, SymbolicIter<T>>>::from_iter(iter);
    let mut ok = drops() == 0;
    if rem == 0 {
        // SAFETY: Single-threaded harness.
        ok &= unsafe { !EXTEND_CALLED }
            && v.len() == 0
            && v.capacity() == if T::IS_ZST { usize::MAX } else { 0 };
    } else {
        // SAFETY: Single-threaded harness.
        ok &= unsafe {
            EXTEND_CALLED
                && EXTEND_PRE_LEN == 1
                && EXTEND_PRE_CAP == v.capacity()
                && EXTEND_HINT_LOWER == lower
        };
        ok &= v.len() == 1 && (T::IS_ZST || v.capacity() >= initial);
        if M::CHECK_CONTENTS && !T::IS_ZST {
            // SAFETY: `0 < 1 == v.len()`, initialized by `SpecFromIterNested::from_iter`'s `ptr::write`.
            ok &= unsafe { tag_matches(v.as_ptr(), tag1) };
        }
    }
    assert!(ok);
    let small = witness_ok::<T>(initial);
    let deep_lower = deep_threshold::<T>();
    kani::cover(rem == 0, "empty iterator via SpecFromIter default");
    kani::cover(rem == 1 && lower == 0, "single element via SpecFromIter default");
    kani::cover(
        small && rem > 4096 && lower > deep_lower,
        "deep unbounded iterator via SpecFromIter default",
    );
    T::when_zst(|| kani::cover(rem == usize::MAX && lower == usize::MAX, "saturating size_hint"));
    finish::<T, _>(v);
}

fn check_from_iter_default_unbounded<T: Shape>() {
    check_from_iter_default_unbounded_mode::<T, FullContents>()
}

fn check_from_iter_default_unbounded_safety<T: Shape>() {
    check_from_iter_default_unbounded_mode::<T, SafetyOnly>()
}

gen_harnesses! { check_from_iter_default_unbounded:
    #[kani::solver(minisat)]
    #[kani::stub(Vec::extend_desugared, Vec::extend_desugared_symbolic_stub)]
    check_from_iter_default_unbounded_u8 => u8,
    #[kani::solver(minisat)]
    #[kani::stub(Vec::extend_desugared, Vec::extend_desugared_symbolic_stub)]
    check_from_iter_default_unbounded_overaligned => OverAligned,
    #[kani::solver(minisat)]
    #[kani::stub(Vec::extend_desugared, Vec::extend_desugared_symbolic_stub)]
    check_from_iter_default_unbounded_padded_niche => PaddedNiche,
    #[kani::stub(Vec::extend_desugared, Vec::extend_desugared_symbolic_stub)]
    check_from_iter_default_unbounded_zst => (),
    #[kani::stub(Vec::extend_desugared, Vec::extend_desugared_symbolic_stub)]
    check_from_iter_default_unbounded_aligned_zst => AlignedZst,
    #[kani::solver(minisat)]
    #[kani::stub(Vec::extend_desugared, Vec::extend_desugared_symbolic_stub)]
    check_from_iter_default_unbounded_drop_tracker => DropTracker,
    #[kani::solver(minisat)]
    #[kani::stub(Vec::extend_desugared, Vec::extend_desugared_symbolic_stub)]
    check_from_iter_default_unbounded_drop_niche => DropNiche,
}

gen_harnesses! { check_from_iter_default_unbounded_safety:
    #[kani::solver(minisat)]
    #[kani::stub(Vec::extend_desugared, Vec::extend_desugared_symbolic_stub)]
    check_from_iter_default_unbounded_large => LargeElem,
}

/// Non-`TrustedLen` iterator yielding 0, 1, or 2 elements using two explicit
/// booleans for unstubbed end-to-end integration evidence through real
/// `Vec::extend_desugared` without any `#[kani::unwind]` attribute.
struct TailTwo<T> {
    first_pending: bool,
    second_pending: bool,
    first_tag: u8,
    second_tag: u8,
    lower: usize,
    phantom: PhantomData<T>,
}

impl<T: Shape> Iterator for TailTwo<T> {
    type Item = T;
    fn next(&mut self) -> Option<T> {
        if mem::replace(&mut self.first_pending, false) {
            Some(T::from_byte(self.first_tag))
        } else if mem::replace(&mut self.second_pending, false) {
            Some(T::from_byte(self.second_tag))
        } else {
            None
        }
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.lower, None)
    }
}

/// Unstubbed end-to-end integration evidence for `SpecFromIterNested::from_iter`
/// exercising 0, 1, and 2 elements directly through real `Vec::extend_desugared`
/// with an arbitrary (possibly lying) `size_hint` lower bound.
fn check_from_iter_nested_mode<T: Shape, M: ExtendMode>() {
    let tag1 = T::any_byte();
    let tag2 = T::any_distinct_from(tag1);
    let first_pending: bool = kani::any();
    let second_pending: bool = if first_pending { kani::any() } else { false };
    let count: usize = usize::from(first_pending) + usize::from(second_pending);
    let lower: usize = kani::any();
    let iter = TailTwo::<T> {
        first_pending,
        second_pending,
        first_tag: tag1,
        second_tag: tag2,
        lower,
        phantom: PhantomData,
    };
    let initial = cmp::max(RawVec::<T>::MIN_NON_ZERO_CAP, lower.saturating_add(1));
    if !T::IS_ZST {
        // Keep both initial allocation and potential 2nd-element growth (`<= 2 * initial`)
        // inside CBMC's object bound (`BUDGET`).
        kani::assume(initial.checked_mul(mem::size_of::<T>()).is_some_and(|b| b <= BUDGET));
    }
    reset_drops();
    let v = <Vec<T> as SpecFromIterNested<T, TailTwo<T>>>::from_iter(iter);
    let mut ok = drops() == 0 && v.len() == count && v.len() <= v.capacity();
    if count == 0 {
        ok &= v.capacity() == if T::IS_ZST { usize::MAX } else { 0 };
    } else {
        ok &= T::IS_ZST || v.capacity() >= initial;
        if M::CHECK_CONTENTS && !T::IS_ZST {
            // SAFETY: `0 < count == v.len()`.
            ok &= unsafe { tag_matches(v.as_ptr(), tag1) };
            if count == 2 {
                // SAFETY: `1 < count == v.len()`.
                ok &= unsafe { tag_matches(v.as_ptr().add(1), tag2) };
            }
        }
    }
    assert!(ok);
    let small = witness_ok::<T>(initial);
    let deep_lower = deep_threshold::<T>();
    kani::cover(count == 0, "empty iterator");
    kani::cover(count == 1 && lower == 0, "single element, min non-zero capacity");
    kani::cover(count == 2 && lower == 0, "two elements, spec_extend tail reached");
    kani::cover(small && count >= 1 && lower > deep_lower, "large size_hint");
    T::when_zst(|| kani::cover(count == 2 && lower == usize::MAX, "saturating size_hint"));
    finish::<T, _>(v);
}

fn check_from_iter_nested<T: Shape>() {
    check_from_iter_nested_mode::<T, FullContents>()
}

fn check_from_iter_nested_safety<T: Shape>() {
    check_from_iter_nested_mode::<T, SafetyOnly>()
}

gen_harnesses! { check_from_iter_nested:
    #[kani::solver(minisat)]
    check_from_iter_nested_u8 => u8,
    #[kani::solver(minisat)]
    check_from_iter_nested_overaligned => OverAligned,
    #[kani::solver(minisat)]
    check_from_iter_nested_padded_niche => PaddedNiche,
    #[kani::solver(minisat)]
    check_from_iter_nested_char_u8 => (char, u8),
    check_from_iter_nested_zst => (),
    check_from_iter_nested_aligned_zst => AlignedZst,
    #[kani::solver(minisat)]
    check_from_iter_nested_drop_tracker => DropTracker,
    #[kani::solver(minisat)]
    check_from_iter_nested_drop_niche => DropNiche,
    #[kani::solver(minisat)]
    check_from_iter_nested_nonzero => NonZero<u8>,
}

gen_harnesses! { check_from_iter_nested_safety:
    #[kani::solver(minisat)]
    check_from_iter_nested_large => LargeElem,
}

/// Unstubbed end-to-end integration evidence for the default
/// `<Vec<T> as SpecFromIter<T, I>>::from_iter` impl (`spec_from_iter.rs:28-35`)
/// exercising 0, 1, and 2 elements directly through `SpecFromIterNested::from_iter`
/// and real `Vec::extend_desugared`.
fn check_from_iter_default_tail_two_mode<T: Shape, M: ExtendMode>() {
    let tag1 = T::any_byte();
    let tag2 = T::any_distinct_from(tag1);
    let first_pending: bool = kani::any();
    let second_pending: bool = if first_pending { kani::any() } else { false };
    let count: usize = usize::from(first_pending) + usize::from(second_pending);
    let lower: usize = kani::any();
    let iter = TailTwo::<T> {
        first_pending,
        second_pending,
        first_tag: tag1,
        second_tag: tag2,
        lower,
        phantom: PhantomData,
    };
    let initial = cmp::max(RawVec::<T>::MIN_NON_ZERO_CAP, lower.saturating_add(1));
    if !T::IS_ZST {
        kani::assume(initial.checked_mul(mem::size_of::<T>()).is_some_and(|b| b <= BUDGET));
    }
    reset_drops();
    let v = <Vec<T> as SpecFromIter<T, TailTwo<T>>>::from_iter(iter);
    let mut ok = drops() == 0 && v.len() == count && v.len() <= v.capacity();
    if count == 0 {
        ok &= v.capacity() == if T::IS_ZST { usize::MAX } else { 0 };
    } else {
        ok &= T::IS_ZST || v.capacity() >= initial;
        if M::CHECK_CONTENTS && !T::IS_ZST {
            // SAFETY: `0 < count == v.len()`.
            ok &= unsafe { tag_matches(v.as_ptr(), tag1) };
            if count == 2 {
                // SAFETY: `1 < count == v.len()`.
                ok &= unsafe { tag_matches(v.as_ptr().add(1), tag2) };
            }
        }
    }
    assert!(ok);
    let small = witness_ok::<T>(initial);
    let deep_lower = deep_threshold::<T>();
    kani::cover(count == 0, "empty iterator via SpecFromIter default");
    kani::cover(count == 2 && lower == 0, "two elements via SpecFromIter default");
    kani::cover(
        small && count >= 1 && lower > deep_lower,
        "large size_hint via SpecFromIter default",
    );
    finish::<T, _>(v);
}

fn check_from_iter_default_tail_two<T: Shape>() {
    check_from_iter_default_tail_two_mode::<T, FullContents>()
}

fn check_from_iter_default_tail_two_safety<T: Shape>() {
    check_from_iter_default_tail_two_mode::<T, SafetyOnly>()
}

gen_harnesses! { check_from_iter_default_tail_two:
    #[kani::solver(minisat)]
    check_from_iter_default_tail_two_u8 => u8,
    #[kani::solver(minisat)]
    check_from_iter_default_tail_two_overaligned => OverAligned,
    check_from_iter_default_tail_two_zst => (),
    #[kani::solver(minisat)]
    check_from_iter_default_tail_two_drop_tracker => DropTracker,
}

gen_harnesses! { check_from_iter_default_tail_two_safety:
    #[kani::solver(minisat)]
    check_from_iter_default_tail_two_large => LargeElem,
}

/// Inductive-step verification of the default collection tail (`extend_desugared`)
/// from an arbitrary prefix length `len <= cap` with an arbitrary `size_hint`
/// lower bound. Unbounded `check_from_iter_nested_tail_step_*` harnesses
/// (`SafetyOnly`, up to `BUDGET`) prove full memory safety, bounds, alignment,
/// spare-capacity vs. reallocation-growth transitions, length, capacity, and
/// zero spurious drops across all symbolic sizes with 100% validly initialized
/// live prefixes `[0..len]` (avoiding CBMC's `--json-ui` symbolic-array trace
/// OOM `kani#4905`); paired `_contents_*` harnesses (`FullContents`, up to
/// `EXTEND_CONTENTS_CAP = 4352` elements, `> 4096` deep) prove universally
/// quantified prefix preservation at symbolic index `j` and appended element
/// integrity at `len` (writing witness slot `j` field-wise via `mark` over a
/// `write_bytes` background fill).
/// (Unbounded real `extend_desugared` is additionally proved polymorphically
/// without stubs in `verifast-proofs/alloc/vec/spec_iter.rs/`; a mechanized
/// Kani loop invariant over `extend_desugared` is blocked by CBMC forbidding
/// dynamic allocation/reallocation inside contracted loops, kani#3587.)
fn check_from_iter_nested_tail_step_mode<T: Shape, M: ExtendMode>(budget: usize, use_up_to: bool) {
    let pick = |m: usize| if use_up_to { any_up_to(m) } else { down_from(m) };
    let prefix_fill = T::any_fill();
    let item = T::any_distinct_from(prefix_fill);
    let mut v = any_vec_opt::<T>(budget, use_up_to);
    let (len, cap) = (v.len(), v.capacity());
    let j = if len > 0 { pick(len - 1) } else { 0 };
    if M::CHECK_CONTENTS && !T::IS_ZST && len > 0 {
        // SAFETY: `j < len <= cap`; `mark` writes non-padding fields of slot `j`.
        unsafe { mark(v.as_mut_ptr().add(j), prefix_fill) };
    }
    let lower: usize = pick(usize::MAX);
    kani::assume(len < usize::MAX);
    if !T::IS_ZST && len == cap {
        kani::assume(
            len.checked_add(lower)
                .and_then(|n| n.checked_add(1))
                .and_then(|n| n.checked_mul(mem::size_of::<T>()))
                .is_some_and(|b| b <= MAX_ALLOCATION_BYTES),
        );
    }
    let iter = TailTwo::<T> {
        first_pending: true,
        second_pending: false,
        first_tag: item,
        second_tag: item,
        lower,
        phantom: PhantomData,
    };
    reset_drops();
    v.spec_extend(iter);
    let mut ok = drops() == 0 && v.len() == len + 1 && v.len() <= v.capacity();
    if M::CHECK_CONTENTS && !T::IS_ZST {
        // SAFETY: `len < v.len()`.
        ok &= unsafe { tag_matches(v.as_ptr().add(len), item) };
        if len > 0 {
            // SAFETY: `j < len < v.len()`.
            ok &= unsafe { tag_matches(v.as_ptr().add(j), prefix_fill) };
        }
    }
    assert!(ok);
    let small_tail = T::IS_ZST
        || (cap <= WITNESS_CAP && cap.saturating_mul(mem::size_of::<T>()) <= WITNESS_CAP * 16);
    let deep_len = if T::IS_ZST {
        4096
    } else if M::CHECK_CONTENTS {
        4096
    } else {
        (4096 / mem::size_of::<T>()).max(4)
    };
    T::when_non_zst(|| {
        kani::cover(
            small_tail && len > deep_len && len == cap && lower <= 64,
            "deep tail step with growth",
        );
        kani::cover(
            small_tail && len == cap && lower > 0 && lower <= 64,
            "growth sized by size_hint",
        );
    });
    kani::cover(small_tail && len > deep_len && len < cap, "deep tail step with spare capacity");
    finish::<T, _>(v);
}

fn check_from_iter_nested_tail_step<T: Shape>() {
    check_from_iter_nested_tail_step_mode::<T, SafetyOnly>(BUDGET, !T::IS_ZST)
}

fn check_from_iter_nested_tail_step_contents<T: Shape>() {
    check_from_iter_nested_tail_step_mode::<T, FullContents>(
        EXTEND_CONTENTS_CAP * mem::size_of::<T>(),
        true,
    )
}

gen_harnesses! { check_from_iter_nested_tail_step:
    #[kani::solver(minisat)]
    check_from_iter_nested_tail_step_u8 => u8,
    #[kani::solver(minisat)]
    check_from_iter_nested_tail_step_overaligned => OverAligned,
    #[kani::solver(minisat)]
    check_from_iter_nested_tail_step_padded_niche => PaddedNiche,
    #[kani::solver(minisat)]
    check_from_iter_nested_tail_step_char_u8 => (char, u8),
    check_from_iter_nested_tail_step_zst => (),
    check_from_iter_nested_tail_step_aligned_zst => AlignedZst,
    #[kani::solver(minisat)]
    check_from_iter_nested_tail_step_drop_tracker => DropTracker,
    #[kani::solver(minisat)]
    check_from_iter_nested_tail_step_drop_niche => DropNiche,
    #[kani::solver(minisat)]
    check_from_iter_nested_tail_step_nonzero => NonZero<u8>,
    #[kani::solver(minisat)]
    check_from_iter_nested_tail_step_large => LargeElem,
}

gen_harnesses! { check_from_iter_nested_tail_step_contents:
    #[kani::solver(minisat)]
    check_from_iter_nested_tail_step_contents_u8 => u8,
    #[kani::solver(minisat)]
    check_from_iter_nested_tail_step_contents_overaligned => OverAligned,
    #[kani::solver(minisat)]
    check_from_iter_nested_tail_step_contents_padded_niche => PaddedNiche,
    #[kani::solver(minisat)]
    check_from_iter_nested_tail_step_contents_char_u8 => (char, u8),
    #[kani::solver(minisat)]
    check_from_iter_nested_tail_step_contents_drop_tracker => DropTracker,
    #[kani::solver(minisat)]
    check_from_iter_nested_tail_step_contents_drop_niche => DropNiche,
    #[kani::solver(minisat)]
    check_from_iter_nested_tail_step_contents_nonzero => NonZero<u8>,
}

// ---------------------------------------------------------------------------
// `IntoIter` accessors and single-step iteration
// ---------------------------------------------------------------------------

/// An `IntoIter<T, A>` with symbolic capacity, length, optional front advance,
/// and caller-supplied allocator `alloc`, together with its remaining element
/// count `n = len - adv`.
///
/// **Only the live remaining slice `[adv..len]` is initialized** with `fill`;
/// the consumed front `[0..adv]` and spare/consumed back `[len..cap]` remain
/// genuinely uninitialized so `-Z uninit-checks` catches out-of-range reads.
fn any_into_iter_in_mode<T, A: crate::alloc::Allocator>(
    max_bytes: usize,
    fill: u8,
    may_advance: bool,
    alloc: A,
    use_up_to: bool,
) -> (IntoIter<T, A>, usize) {
    let pick = |m: usize| if use_up_to { any_up_to(m) } else { down_from(m) };
    let (buf, cap, len, adv) = if T::IS_ZST {
        let n = pick(MAX_ALLOCATION_BYTES);
        (NonNull::<T>::dangling(), usize::MAX, n, 0)
    } else {
        let cap = pick(max_bytes / mem::size_of::<T>());
        let len = pick(cap);
        let adv = if may_advance { pick(len) } else { 0 };
        let n = len - adv;
        let buf = if cap == 0 {
            NonNull::<T>::dangling()
        } else {
            let layout = crate::alloc::Layout::array::<T>(cap).unwrap();
            // SAFETY: `cap > 0` and `size_of::<T>() > 0`, so `layout.size() > 0`.
            let p = unsafe { crate::alloc::alloc(layout) };
            kani::assume(!p.is_null());
            if n > 0 {
                // SAFETY: `adv + n == len <= cap`, so `[adv..len]` lies inside the
                // allocated buffer; `[0..adv]` and `[len..cap]` stay uninitialized.
                unsafe {
                    core::intrinsics::write_bytes(
                        p.add(adv * mem::size_of::<T>()),
                        fill,
                        n * mem::size_of::<T>(),
                    );
                }
            }
            // SAFETY: `p` is non-null and properly aligned for `T`.
            unsafe { NonNull::new_unchecked(p.cast::<T>()) }
        };
        (buf, cap, len, adv)
    };
    let n = len - adv;
    let (ptr, end) = if T::IS_ZST {
        (buf, buf.as_ptr().cast_const().wrapping_byte_add(n))
    } else {
        // SAFETY: `adv <= len <= cap`, both within the allocation (or dangling for `cap == 0`).
        unsafe { (buf.add(adv), buf.as_ptr().add(len) as *const T) }
    };
    let it = IntoIter { buf, phantom: PhantomData, cap, alloc: ManuallyDrop::new(alloc), ptr, end };
    (it, n)
}

fn any_into_iter_in<T, A: crate::alloc::Allocator>(
    max_bytes: usize,
    fill: u8,
    may_advance: bool,
    alloc: A,
) -> (IntoIter<T, A>, usize) {
    any_into_iter_in_mode(max_bytes, fill, may_advance, alloc, false)
}

fn any_into_iter<T>(max_bytes: usize, fill: u8, may_advance: bool) -> (IntoIter<T>, usize) {
    any_into_iter_in(max_bytes, fill, may_advance, Global)
}

/// Marks the first, last, and one universally quantified interior element `mid`
/// (`0 < mid < n - 1`, when `n > 2`) via `mark` (`Shape::init_uninit_slot`)
/// while keeping `[adv..len]` validly initialized for `IntoIter`'s type invariant.
fn any_into_iter_marked_in<T: Shape, A: crate::alloc::Allocator>(
    fill: u8,
    first: u8,
    last: u8,
    alloc: A,
) -> (IntoIter<T, A>, usize, usize) {
    let (it, n) = any_into_iter_live_in::<T, A>(MAX_ALLOCATION_BYTES, true, alloc);
    let mid = if n > 2 { 1 + down_from(n - 3) } else { 0 };
    if !T::IS_ZST && n > 0 {
        // SAFETY: `0`, `n - 1`, and `mid` (when `n > 2`) are distinct live slots.
        unsafe {
            mark(it.ptr.as_ptr(), first);
            if n > 1 {
                mark(it.ptr.as_ptr().add(n - 1), last);
            }
            if n > 2 {
                mark(it.ptr.as_ptr().add(mid), fill);
            }
        }
    }
    (it, n, mid)
}

/// Checks that the universally quantified interior element `mid` (`0 < mid < n - 1`)
/// of an `n`-element view starting at `p` still holds `fill`.
fn check_middle_at<T: Shape>(p: *const T, n: usize, mid: usize, fill: u8, deep_ok: bool) {
    if T::IS_ZST {
        return;
    }
    if n > 2 {
        let deep = deep_threshold::<T>();
        // SAFETY: `0 < mid < n - 1 < n` is a live marked element.
        assert!(unsafe { tag_matches(p.add(mid), fill) });
        T::when_non_zst(|| kani::cover(deep_ok && mid > deep, "deep element checked"));
    }
}

/// `IntoIter::size_hint` (and hence `len`) is exact.
fn check_into_iter_size_hint<T: Shape>() {
    let (it, n) = any_into_iter_live_in::<T, Global>(MAX_ALLOCATION_BYTES, true, Global);
    let small = witness_ok::<T>(it.cap);
    let deep = deep_threshold::<T>();
    assert!(it.size_hint() == (n, Some(n)));
    kani::cover(n == 0, "empty");
    kani::cover(small && n > deep, "deep");
    finish::<T, _>(it);
}

/// `IntoIter::as_slice`: the remaining elements, in place. In `FullContents` mode
/// marks a universally quantified symbolic element `k in 0..n` via `mark`
/// (`Shape::init_uninit_slot`); in `SafetyOnly` mode (`NonPow2`, where
/// `offset_from_unsigned` emits a 64-bit `/ 3` circuit) marks slot `0` to avoid
/// an extra symbolic `* 3` byte-array index while still verifying full unbounded
/// `s.len() == n`, pointer identity, and typed read.
fn check_into_iter_as_slice_mode<T: Shape, M: ExtendMode>() {
    let tag = T::any_byte();
    let (it, n) = any_into_iter_live_in::<T, Global>(MAX_ALLOCATION_BYTES, true, Global);
    let k = if M::CHECK_CONTENTS && n > 0 { down_from(n - 1) } else { 0 };
    if !T::IS_ZST && n > 0 {
        // SAFETY: `k < n == it.len()`; `mark` writes non-padding fields of slot `k`.
        unsafe { mark(it.ptr.as_ptr().add(k), tag) };
    }
    let small = witness_ok::<T>(it.cap);
    let deep = deep_threshold::<T>();
    let s = it.as_slice();
    assert!(s.len() == n);
    assert!(s.as_ptr() == it.ptr.as_ptr() as *const T);
    if !T::IS_ZST && n > 0 {
        // SAFETY: `k < n == s.len()`.
        assert!(unsafe { tag_matches(s.as_ptr().add(k), tag) });
        M::when_contents(|| {
            T::when_non_zst(|| kani::cover(small && k > deep, "deep element checked"));
        });
    }
    kani::cover(n == 0, "empty");
    kani::cover(small && n > deep, "deep");
    finish::<T, _>(it);
}

fn check_into_iter_as_slice<T: Shape>() {
    check_into_iter_as_slice_mode::<T, FullContents>()
}

/// `IntoIter::as_mut_slice`: the remaining elements, in place and writable;
/// a write through it is observed by `next` without aliasing violations.
fn check_into_iter_as_mut_slice_mode<T: Shape, M: ExtendMode>() {
    let (tag, new_tag) = (T::any_byte(), T::any_byte());
    let (mut it, n) = any_into_iter_live_in::<T, Global>(MAX_ALLOCATION_BYTES, true, Global);
    let k = if M::CHECK_CONTENTS && n > 0 { down_from(n - 1) } else { 0 };
    if !T::IS_ZST && n > 0 {
        // SAFETY: `k < n == it.len()`; `mark` writes non-padding fields of slot `k`.
        unsafe { mark(it.ptr.as_ptr().add(k), tag) };
    }
    let small = witness_ok::<T>(it.cap);
    let deep = deep_threshold::<T>();
    let ptr = it.ptr.as_ptr();
    let s = it.as_mut_slice();
    assert!(s.len() == n);
    assert!(s.as_mut_ptr() == ptr);
    let p = s.as_mut_ptr();
    if !T::IS_ZST && n > 0 {
        // Check untouched slot `k` BEFORE mutating slot `0` and calling
        // `it.next()`, so `s`'s mutable borrow ends cleanly first.
        // SAFETY: `k < n == s.len()`.
        assert!(unsafe { tag_matches(p.add(k) as *const T, tag) });
        M::when_contents(|| {
            T::when_non_zst(|| kani::cover(small && k > deep, "deep element checked"));
        });
        // SAFETY: `p` is valid for writes and `new_tag` is valid for `T`.
        unsafe { mark(p, new_tag) };
        let x = it.next().unwrap();
        assert!(x.matches_tag(new_tag));
        finish::<T, _>(x);
    }
    kani::cover(n == 0, "empty");
    kani::cover(small && n > deep, "deep");
    finish::<T, _>(it);
}

fn check_into_iter_as_mut_slice<T: Shape>() {
    check_into_iter_as_mut_slice_mode::<T, FullContents>()
}

/// `IntoIter::next`: yields the first remaining element and shrinks by one.
fn check_into_iter_next<T: Shape>() {
    let first = T::any_byte();
    let (mut it, n) = any_into_iter_live_in::<T, Global>(MAX_ALLOCATION_BYTES, true, Global);
    if !T::IS_ZST && n > 0 {
        // SAFETY: `0 < n == it.len()`; `mark` writes non-padding fields of slot `0`.
        unsafe { mark(it.ptr.as_ptr(), first) };
    }
    let small = witness_ok::<T>(it.cap);
    let deep = deep_threshold::<T>();
    let old_ptr = it.ptr;
    reset_drops();
    match it.next() {
        None => assert!(n == 0),
        Some(x) => {
            assert!(n > 0);
            if !T::IS_ZST {
                assert!(x.matches_tag(first));
                // SAFETY: `old_ptr + 1 <= end` within the allocation.
                assert!(it.ptr == unsafe { old_ptr.add(1) });
            } else {
                assert!(it.ptr == old_ptr);
            }
            finish::<T, _>(x);
        }
    }
    assert!(drops() == 0);
    assert!(it.len() == n.saturating_sub(1));
    kani::cover(n == 0, "exhausted");
    kani::cover(n == 1, "last element");
    kani::cover(small && n > deep, "deep");
    finish::<T, _>(it);
}

/// `IntoIter::next_back`: yields the last remaining element and shrinks by one.
fn check_into_iter_next_back<T: Shape>() {
    let last = T::any_byte();
    let (mut it, n) = any_into_iter_live_in::<T, Global>(MAX_ALLOCATION_BYTES, true, Global);
    if !T::IS_ZST && n > 0 {
        // SAFETY: `n - 1 < n == it.len()`; `mark` writes non-padding fields of slot `n - 1`.
        unsafe { mark(it.ptr.as_ptr().add(n - 1), last) };
    }
    let small = witness_ok::<T>(it.cap);
    let deep = deep_threshold::<T>();
    let old_ptr = it.ptr;
    assert!(old_ptr.as_ptr().is_aligned());
    reset_drops();
    match it.next_back() {
        None => assert!(n == 0),
        Some(x) => {
            assert!(n > 0);
            if !T::IS_ZST {
                assert!(x.matches_tag(last));
            }
            finish::<T, _>(x);
        }
    }
    assert!(drops() == 0);
    assert!(it.ptr == old_ptr);
    assert!(it.ptr.as_ptr().is_aligned());
    assert!(it.len() == n.saturating_sub(1));
    kani::cover(n == 0, "exhausted");
    kani::cover(n == 1, "last element");
    kani::cover(small && n > deep, "deep");
    T::when_aligned_zst(|| {
        kani::cover(
            n > 0 && !(it.end as usize).is_multiple_of(mem::align_of::<T>()),
            "aligned zst with misaligned end",
        );
    });
    finish::<T, _>(it);
}

/// `IntoIter::__iterator_get_unchecked` (requires `T: Copy`): verifies the
/// `#[requires(i < self.len())]` contract via `#[kani::proof_for_contract]`,
/// checks that the element at relative index `i` is returned without advancing,
/// and drops `it` (verifying `TrustedRandomAccess`'s drop-safety requirement).
fn check_into_iter_get_unchecked<T: Shape + Copy>() {
    let (fill, first, last) = markers_for::<T>();
    let (mut it, n) = any_into_iter_live_in::<T, Global>(MAX_ALLOCATION_BYTES, true, Global);
    let small = witness_ok::<T>(it.cap);
    let deep = deep_threshold::<T>();
    let i: usize = kani::any();
    if !T::IS_ZST && i < n {
        let tag = if i == 0 {
            first
        } else if i == n - 1 {
            last
        } else {
            fill
        };
        // SAFETY: `i < n == it.len()`; `mark` initializes slot `i`.
        unsafe { mark(it.ptr.as_ptr().add(i), tag) };
    }
    let old_ptr = it.ptr;
    // SAFETY: Checked by `#[kani::proof_for_contract]` against `#[requires(i < self.len())]`.
    let x = unsafe { Iterator::__iterator_get_unchecked(&mut it, i) };
    assert!(i < n);
    assert!(it.ptr == old_ptr);
    assert!(it.len() == n);
    if !T::IS_ZST {
        let want = if i == 0 {
            first
        } else if i == n - 1 {
            last
        } else {
            fill
        };
        assert!(x.matches_tag(want));
    }
    kani::cover(i == 0, "first");
    kani::cover(n > 1 && i == n - 1, "last");
    kani::cover(small && i > deep, "deep");
    // `T: Copy` implies `!needs_drop::<T>()`, so dropping `it` checks deallocation in O(1).
    drop(it);
}

gen_harnesses! { check_into_iter_size_hint:
    check_into_iter_size_hint_u8 => u8,
    check_into_iter_size_hint_overaligned => OverAligned,
    check_into_iter_size_hint_padded_niche => PaddedNiche,
    check_into_iter_size_hint_char_u8 => (char, u8),
    check_into_iter_size_hint_nonpow2 => NonPow2,
    check_into_iter_size_hint_large => LargeElem,
    check_into_iter_size_hint_zst => (),
    check_into_iter_size_hint_aligned_zst => AlignedZst,
    check_into_iter_size_hint_drop_tracker => DropTracker,
    check_into_iter_size_hint_drop_niche => DropNiche,
    check_into_iter_size_hint_nonzero => NonZero<u8>,
}

/// Standalone Kani proof for ZST `IntoIter<()>` observers (`size_hint`, `len`,
/// `is_empty`) across the ENTIRE `0..=usize::MAX` length domain — including
/// `len == usize::MAX` where `ptr = NonNull::dangling()` (`addr = 1`) and
/// `end = ptr::null()` (`addr = 0`), exercising `size_hint`'s `wrapping_sub`
/// and `is_empty()` without hitting CBMC's 52-bit `wrapping_byte_add` offset
/// wraparound (other Kani ZST `IntoIter` harnesses cap length at `2^51 - 1`).
/// Full symbolic ZST `0..=usize::MAX` across `next`, `next_back`, `size_hint`,
/// `is_empty`, `fold`, `advance_by`, and `advance_back_by` (plus the
/// hand-desugared `try_fold` copy) is proved polymorphically in
/// `verifast-proofs/alloc/vec/into_iter.rs/`.
#[kani::proof]
fn check_into_iter_size_hint_zst_null_end() {
    let end_addr: usize = kani::any();
    let ptr = NonNull::<()>::dangling();
    let end: *const () = ptr::without_provenance(end_addr);
    let expected = end_addr.wrapping_sub(ptr.as_ptr().addr());
    let it = IntoIter::<(), Global> {
        buf: ptr,
        phantom: PhantomData,
        cap: usize::MAX,
        alloc: ManuallyDrop::new(Global),
        ptr,
        end,
    };
    assert!(it.size_hint() == (expected, Some(expected)));
    assert!(it.len() == expected);
    assert!(it.is_empty() == (expected == 0));
    kani::cover(it.end.is_null() && expected == usize::MAX, "null end at usize::MAX");
    kani::cover(expected == 0, "empty zst");
    kani::cover(expected > isize::MAX as usize && expected < usize::MAX, "above isize::MAX");
    drop(it);
}

gen_harnesses! { check_into_iter_as_slice:
    check_into_iter_as_slice_u8 => u8,
    check_into_iter_as_slice_overaligned => OverAligned,
    check_into_iter_as_slice_padded_niche => PaddedNiche,
    check_into_iter_as_slice_char_u8 => (char, u8),
    check_into_iter_as_slice_large => LargeElem,
    check_into_iter_as_slice_zst => (),
    check_into_iter_as_slice_aligned_zst => AlignedZst,
    check_into_iter_as_slice_drop_tracker => DropTracker,
    check_into_iter_as_slice_drop_niche => DropNiche,
    check_into_iter_as_slice_nonzero => NonZero<u8>,
}

#[kani::proof]
fn check_into_iter_as_slice_nonpow2() {
    check_into_iter_as_slice_mode::<NonPow2, SafetyOnly>();
}

gen_harnesses! { check_into_iter_as_mut_slice:
    check_into_iter_as_mut_slice_u8 => u8,
    check_into_iter_as_mut_slice_overaligned => OverAligned,
    check_into_iter_as_mut_slice_padded_niche => PaddedNiche,
    check_into_iter_as_mut_slice_char_u8 => (char, u8),
    check_into_iter_as_mut_slice_large => LargeElem,
    check_into_iter_as_mut_slice_zst => (),
    check_into_iter_as_mut_slice_aligned_zst => AlignedZst,
    check_into_iter_as_mut_slice_drop_tracker => DropTracker,
    check_into_iter_as_mut_slice_drop_niche => DropNiche,
    check_into_iter_as_mut_slice_nonzero => NonZero<u8>,
}

#[kani::proof]
fn check_into_iter_as_mut_slice_nonpow2() {
    check_into_iter_as_mut_slice_mode::<NonPow2, SafetyOnly>();
}

gen_harnesses! { check_into_iter_next:
    check_into_iter_next_u8 => u8,
    check_into_iter_next_overaligned => OverAligned,
    check_into_iter_next_padded_niche => PaddedNiche,
    check_into_iter_next_char_u8 => (char, u8),
    check_into_iter_next_nonpow2 => NonPow2,
    check_into_iter_next_large => LargeElem,
    check_into_iter_next_zst => (),
    check_into_iter_next_aligned_zst => AlignedZst,
    check_into_iter_next_drop_tracker => DropTracker,
    check_into_iter_next_drop_niche => DropNiche,
    check_into_iter_next_nonzero => NonZero<u8>,
}

gen_harnesses! { check_into_iter_next_back:
    check_into_iter_next_back_u8 => u8,
    check_into_iter_next_back_overaligned => OverAligned,
    check_into_iter_next_back_padded_niche => PaddedNiche,
    check_into_iter_next_back_char_u8 => (char, u8),
    check_into_iter_next_back_nonpow2 => NonPow2,
    check_into_iter_next_back_large => LargeElem,
    check_into_iter_next_back_zst => (),
    check_into_iter_next_back_aligned_zst => AlignedZst,
    check_into_iter_next_back_drop_tracker => DropTracker,
    check_into_iter_next_back_drop_niche => DropNiche,
    check_into_iter_next_back_nonzero => NonZero<u8>,
}

// `__iterator_get_unchecked` requires `T: Copy` (`NonDrop`), so `DropTracker` is
// not a valid instantiation. Each harness verifies the `#[requires(i < self.len())]`
// contract directly via `#[kani::proof_for_contract]`.
#[kani::proof_for_contract(<IntoIter<u8> as core::iter::Iterator>::__iterator_get_unchecked)]
fn check_into_iter_get_unchecked_u8() {
    check_into_iter_get_unchecked::<u8>();
}

#[kani::proof_for_contract(<IntoIter<OverAligned> as core::iter::Iterator>::__iterator_get_unchecked)]
fn check_into_iter_get_unchecked_overaligned() {
    check_into_iter_get_unchecked::<OverAligned>();
}

#[kani::proof_for_contract(<IntoIter<PaddedNiche> as core::iter::Iterator>::__iterator_get_unchecked)]
fn check_into_iter_get_unchecked_padded_niche() {
    check_into_iter_get_unchecked::<PaddedNiche>();
}

#[kani::proof_for_contract(<IntoIter<(char, u8)> as core::iter::Iterator>::__iterator_get_unchecked)]
fn check_into_iter_get_unchecked_char_u8() {
    check_into_iter_get_unchecked::<(char, u8)>();
}

#[kani::proof_for_contract(<IntoIter<LargeElem> as core::iter::Iterator>::__iterator_get_unchecked)]
fn check_into_iter_get_unchecked_large() {
    check_into_iter_get_unchecked::<LargeElem>();
}

#[kani::proof_for_contract(<IntoIter<()> as core::iter::Iterator>::__iterator_get_unchecked)]
fn check_into_iter_get_unchecked_zst() {
    check_into_iter_get_unchecked::<()>();
}

#[kani::proof_for_contract(<IntoIter<AlignedZst> as core::iter::Iterator>::__iterator_get_unchecked)]
fn check_into_iter_get_unchecked_aligned_zst() {
    check_into_iter_get_unchecked::<AlignedZst>();
}

#[kani::proof_for_contract(<IntoIter<NonZero<u8>> as core::iter::Iterator>::__iterator_get_unchecked)]
fn check_into_iter_get_unchecked_nonzero() {
    check_into_iter_get_unchecked::<NonZero<u8>>();
}

// ---------------------------------------------------------------------------
// `SpecExtend<&'a T, slice::Iter<'a, T>>::spec_extend`
// ---------------------------------------------------------------------------

/// `SpecExtend<&'a T, slice::Iter<'a, T>>::spec_extend`: copies all remaining
/// elements from a symbolic slice iterator into `dst`, keeping `len <= cap`,
/// verifying memory safety unbounded up to `BUDGET` (`SafetyOnly`) and
/// universally quantified element integrity + source immutability up to
/// `EXTEND_CONTENTS_CAP = 4352` elements (`FullContents`, `> 4096` deep, avoiding
/// `kani#4905` `<builtin-library-memcpy>` VLA JSON trace serialization OOM).
fn spec_extend_slice_iter<T: Shape + core::clone::TrivialClone, M: ExtendMode>(budget: usize) {
    let use_up_to = !T::IS_ZST;
    let pick = |m: usize| if use_up_to { any_up_to(m) } else { down_from(m) };
    let tag = T::any_byte();
    let mut dst = any_vec_opt::<T>(budget, use_up_to);
    let mut src = any_vec_opt::<T>(budget, use_up_to);
    let adv = pick(src.len());
    let count = src.len().wrapping_sub(adv);
    let (old_len, old_cap, src_cap) = (dst.len(), dst.capacity(), src.capacity());
    let check_dst: bool = kani::any();
    let i = if check_dst && old_len > 0 { pick(old_len.saturating_sub(1)) } else { 0 };
    let k = if !check_dst && count > 0 { pick(count.saturating_sub(1)) } else { 0 };
    if M::CHECK_CONTENTS && !T::IS_ZST {
        if check_dst {
            if old_len > 0 {
                // SAFETY: `i < old_len <= old_cap`; `mark` writes non-padding fields of slot `i`.
                unsafe { mark(dst.as_mut_ptr().add(i), tag) };
            }
        } else if count > 0 {
            // SAFETY: `adv + k < src.len()`.
            unsafe { mark(src.as_mut_ptr().add(adv.wrapping_add(k)), tag) };
        }
    }
    let tiny = |cap: usize| T::IS_ZST || cap <= 64;
    let small_bytes = |cap: usize| {
        T::IS_ZST
            || (cap <= WITNESS_CAP && cap.saturating_mul(mem::size_of::<T>()) <= WITNESS_CAP * 16)
    };
    let (dst_ok, src_ok) = (small_bytes(old_cap), small_bytes(src_cap));
    let deep = if T::IS_ZST { 4096 } else { (4096 / mem::size_of::<T>()).max(4) };
    if T::IS_ZST {
        kani::assume(old_len.checked_add(count).is_some());
    }
    let it: core::slice::Iter<'_, T> = src[adv..].iter();
    <Vec<T> as SpecExtend<&T, core::slice::Iter<'_, T>>>::spec_extend(&mut dst, it);
    let new_len = old_len.wrapping_add(count);
    let mut ok = dst.len() == new_len && dst.len() <= dst.capacity();
    if M::CHECK_CONTENTS && !T::IS_ZST {
        if check_dst {
            if old_len > 0 {
                // SAFETY: `i < old_len <= dst.len()`.
                ok &= unsafe { tag_matches(dst.as_ptr().add(i), tag) };
            }
        } else if count > 0 {
            // SAFETY: `old_len + k < dst.len()`.
            ok &= unsafe { tag_matches(dst.as_ptr().add(old_len.wrapping_add(k)), tag) };
            // Confirm source slice slot still holds its original tag after `spec_extend`.
            // SAFETY: `adv + k < src.len()`.
            ok &= unsafe { tag_matches(src.as_ptr().add(adv.wrapping_add(k)), tag) };
        }
    }
    assert!(ok);
    if M::CHECK_CONTENTS {
        M::when_contents(|| {
            T::when_non_zst(|| {
                kani::cover(
                    src_ok && tiny(old_cap) && !check_dst && count > 0 && k > 4096,
                    "deep moved element checked",
                );
            });
        });
    }
    kani::cover(tiny(old_cap) && tiny(src_cap) && adv > 0 && count > 0, "advanced slice iterator");
    kani::cover(src_ok && tiny(old_cap) && count > deep, "deep source");
    kani::cover(dst_ok && tiny(src_cap) && old_len > deep && count > 0, "deep destination");
    kani::cover(tiny(old_cap) && tiny(src_cap) && count == 0, "empty source");
    T::when_non_zst(|| {
        kani::cover(tiny(old_cap) && tiny(src_cap) && new_len > old_cap, "destination had to grow");
        kani::cover(
            tiny(old_cap) && tiny(src_cap) && count > 0 && new_len <= old_cap,
            "nonempty append without growth",
        );
    });
    // Use `finish` so any `!needs_drop::<T>()` instantiation checks O(1) deallocation
    // without assuming `TrivialClone` implies `!needs_drop::<T>()`.
    finish::<T, _>(dst);
    finish::<T, _>(src);
}

fn check_spec_extend_slice_iter<T: Shape + core::clone::TrivialClone>() {
    spec_extend_slice_iter::<T, SafetyOnly>(BUDGET)
}

fn check_spec_extend_slice_iter_contents<T: Shape + core::clone::TrivialClone>() {
    spec_extend_slice_iter::<T, FullContents>(EXTEND_CONTENTS_CAP * mem::size_of::<T>())
}

// `SpecExtend<&T, slice::Iter<T>>` requires `T: TrivialClone`; `DropTc`
// exercises a legal destructor-bearing `TrivialClone` type with drop side effects.
gen_harnesses! { check_spec_extend_slice_iter:
    #[kani::solver(minisat)]
    check_spec_extend_slice_iter_u8 => u8,
    #[kani::solver(minisat)]
    check_spec_extend_slice_iter_overaligned => OverAlignedTc,
    #[kani::solver(minisat)]
    check_spec_extend_slice_iter_padded_niche => PaddedNiche,
    #[kani::solver(minisat)]
    check_spec_extend_slice_iter_large => LargeElem,
    check_spec_extend_slice_iter_zst => (),
    check_spec_extend_slice_iter_aligned_zst => AlignedZst,
    #[kani::solver(minisat)]
    check_spec_extend_slice_iter_nonzero => NonZero<u8>,
    #[kani::solver(minisat)]
    check_spec_extend_slice_iter_drop_tc => DropTc,
}

gen_harnesses! { check_spec_extend_slice_iter_contents:
    #[kani::solver(minisat)]
    check_spec_extend_slice_iter_contents_u8 => u8,
    #[kani::solver(minisat)]
    check_spec_extend_slice_iter_contents_overaligned => OverAlignedTc,
    #[kani::solver(minisat)]
    check_spec_extend_slice_iter_contents_padded_niche => PaddedNiche,
    #[kani::solver(minisat)]
    check_spec_extend_slice_iter_contents_nonzero => NonZero<u8>,
    #[kani::solver(minisat)]
    check_spec_extend_slice_iter_contents_drop_tc => DropTc,
}

// ---------------------------------------------------------------------------
// `IntoIter::advance_by`, `advance_back_by`, `forget_allocation_drop_remaining`, `drop`
// ---------------------------------------------------------------------------

// Defensive non-zero sentinel initializers against static/constant zero aliasing
// (historical `kani#5088`, fixed in `#5089`).
static mut LAST_DROP_PTR: usize = 0x5A5A_5A5A_5A5A_5A5B;
static mut LAST_DROP_LEN: usize = 0x5A5A_5A5A_5A5A_5A5C;

fn reset_drop_trace() {
    reset_drops();
    // SAFETY: Kani verification harnesses are single-threaded.
    unsafe {
        LAST_DROP_PTR = 0;
        LAST_DROP_LEN = 0;
    }
}

/// Modular Kani stub for `core::ptr::drop_in_place::<[E]>`.
///
/// The compiler synthesizes an unannotatable loop inside the drop glue for `[E]`
/// (`kani#5174`). This stub checks slice metadata (`ptr::metadata`), slice
/// read/write validity, element alignment, exact byte length, and a symbolic
/// element validity check, then records `DROPS += count`. Note that for
/// `ConsumingDrop` (whose real `Drop::drop` mutates `self.0` locally without
/// incrementing `DROPS`), `DROPS += count` tracks the dropped slice count rather
/// than replicating `self.0.wrapping_add(1)`.
///
/// If a non-slice thin pointer (e.g., `ManuallyDrop::drop(&mut self.alloc)` on
/// a non-`Drop` allocator) hits this stub, it asserts `can_write(to_drop)` and
/// `!mem::needs_drop::<T>()` and returns without invoking drop glue; any
/// unexpected `Drop` thin pointer fails verification immediately.
///
/// Kani compares this stub against real compiler-synthesized `drop_in_place`
/// only for `LEN <= 4` (`mod stub_checks` and `mod bounded_evidence`);
/// unbounded `Drop`-type element drops rely on VeriFast
/// (`verifast-proofs/alloc/vec/into_iter.rs/`).
unsafe fn drop_slice_summary<E: Shape, T: ?Sized>(to_drop: *mut T) {
    if mem::size_of::<<T as ptr::Pointee>::Metadata>() == 0 {
        // Thin pointer (e.g. `ManuallyDrop::drop(&mut self.alloc)` on a non-`Drop`
        // allocator like `Global` or `StatefulAlloc`): verify writable and assert
        // no drop glue is skipped. Any unexpected `Drop` thin pointer fails here.
        assert!(kani::mem::can_write(to_drop));
        assert!(!mem::needs_drop::<T>());
        return;
    }
    assert!(mem::size_of::<<T as ptr::Pointee>::Metadata>() == mem::size_of::<usize>());
    assert!(mem::needs_drop::<T>());
    assert!(kani::mem::can_write(to_drop));
    assert!(kani::mem::can_dereference(to_drop as *const T));
    let meta = ptr::metadata(to_drop);
    // SAFETY: Non-thin `IntoIter` drop targets are slices `*mut [E]` whose
    // `Pointee::Metadata` is `usize` (element count); no fat-pointer layout
    // assumption or `transmute_unchecked` is used.
    let count: usize = unsafe { *(&meta as *const <T as ptr::Pointee>::Metadata as *const usize) };
    let base_ptr = (to_drop as *const ()).cast::<E>();
    let base_addr = base_ptr.addr();
    assert!(base_addr % mem::align_of::<E>() == 0);
    let sz = kani::mem::checked_size_of_raw(to_drop as *const T).unwrap();
    assert!(sz == count.checked_mul(mem::size_of::<E>()).unwrap());
    if !E::IS_ZST && count > 0 {
        let k: usize = kani::any_where(|&k: &usize| k < count);
        let elem_ptr: *const E = base_ptr.wrapping_add(k);
        // SAFETY: `k < count` lies within the verified readable slice `to_drop`;
        // reading via `&E` validates `E`'s validity invariant (e.g. `DropNiche`)
        // without touching padding bytes, and asserts the niche invariant explicitly.
        let tag = unsafe { (*elem_ptr).tag_byte() };
        assert!(E::ALLOW_ZERO || tag != 0);
        assert!(unsafe { (*elem_ptr).matches_tag(tag) });
    }
    // SAFETY: Kani verification harnesses are single-threaded.
    unsafe {
        LAST_DROP_PTR = base_addr;
        LAST_DROP_LEN = count;
        DROPS += count;
    }
}

unsafe fn drop_tracker_slice_stub<T: ?Sized>(to_drop: *mut T) {
    // SAFETY: Delegates to `drop_slice_summary` for `DropTracker`.
    unsafe { drop_slice_summary::<DropTracker, T>(to_drop) };
}

unsafe fn drop_tracker8_slice_stub<T: ?Sized>(to_drop: *mut T) {
    // SAFETY: Delegates to `drop_slice_summary` for `DropTracker8`.
    unsafe { drop_slice_summary::<DropTracker8, T>(to_drop) };
}

unsafe fn drop_zst_slice_stub<T: ?Sized>(to_drop: *mut T) {
    // SAFETY: Delegates to `drop_slice_summary` for `DropZst`.
    unsafe { drop_slice_summary::<DropZst, T>(to_drop) };
}

unsafe fn drop_niche_slice_stub<T: ?Sized>(to_drop: *mut T) {
    // SAFETY: Delegates to `drop_slice_summary` for `DropNiche`.
    unsafe { drop_slice_summary::<DropNiche, T>(to_drop) };
}

fn check_into_iter_advance_by_impl<T: Shape>(expect_drops: bool) {
    let (fill, first, last) = markers_for::<T>();
    let (mut it, len) = if expect_drops {
        any_into_iter::<T>(MAX_ALLOCATION_BYTES, fill, true)
    } else {
        any_into_iter_live_in::<T, Global>(MAX_ALLOCATION_BYTES, true, Global)
    };
    let small = witness_ok::<T>(it.cap);
    let deep = deep_threshold::<T>();
    let n: usize = kani::any();
    let step = len.min(n);
    let rem = len - step;
    let mid = if rem > 2 { 1 + down_from(rem - 3) } else { 0 };
    if !T::IS_ZST && rem > 0 {
        // SAFETY: `step <= len - 1 < len`, so both remaining endpoints and `mid` are live.
        unsafe {
            mark(it.ptr.as_ptr().add(step), first);
            if rem > 1 {
                mark(it.ptr.as_ptr().add(len - 1), last);
            }
            if rem > 2 && !expect_drops {
                mark(it.ptr.as_ptr().add(step + mid), fill);
            }
        }
    }
    let old_ptr = it.ptr;
    let old_end = it.end;
    reset_drop_trace();
    let res = it.advance_by(n);
    match res {
        Ok(()) => assert!(n <= len),
        Err(missing) => assert!(n > len && missing.get() == n - len),
    }
    assert!(it.len() == rem);
    if !T::IS_ZST {
        // SAFETY: `step <= len` stays within the allocation.
        assert!(it.ptr == unsafe { old_ptr.add(step) });
        assert!(it.end == old_end);
        if rem > 0 {
            // SAFETY: `rem > 0`, so first and last remaining elements are live.
            assert!(unsafe { tag_matches(it.ptr.as_ptr() as *const T, first) });
            if rem > 1 {
                // SAFETY: `rem - 1 < rem`.
                assert!(unsafe { tag_matches(it.ptr.as_ptr().add(rem - 1) as *const T, last) });
            }
            check_middle_at(it.ptr.as_ptr() as *const T, rem, mid, fill, small);
        }
    } else {
        assert!(it.ptr == old_ptr);
    }
    if expect_drops {
        assert!(drops() == step);
        // SAFETY: Single-threaded harness.
        assert!(unsafe { LAST_DROP_LEN } == step);
        // SAFETY: Single-threaded harness.
        assert!(unsafe { LAST_DROP_PTR } == old_ptr.as_ptr().addr());
    } else {
        assert!(drops() == 0);
    }
    kani::cover(n == 0, "advance_by 0");
    kani::cover(n > 0 && n < len, "partial advance_by");
    kani::cover(len > 0 && n == len, "exact exhaustion");
    kani::cover(n > len, "advance_by past end");
    kani::cover(small && step > deep, "deep advance_by");
    kani::cover(small && rem > deep && step > 0, "deep remaining after advance_by");
    finish::<T, _>(it);
}

fn check_into_iter_advance_by<T: Shape>() {
    check_into_iter_advance_by_impl::<T>(false)
}

fn check_into_iter_advance_back_by_impl<T: Shape>(expect_drops: bool) {
    let (fill, first, last) = markers_for::<T>();
    let (mut it, len) = if expect_drops {
        any_into_iter::<T>(MAX_ALLOCATION_BYTES, fill, true)
    } else {
        any_into_iter_live_in::<T, Global>(MAX_ALLOCATION_BYTES, true, Global)
    };
    let small = witness_ok::<T>(it.cap);
    let deep = deep_threshold::<T>();
    let n: usize = kani::any();
    let step = len.min(n);
    let rem = len - step;
    let mid = if rem > 2 { 1 + down_from(rem - 3) } else { 0 };
    if !T::IS_ZST && rem > 0 {
        // SAFETY: `rem - 1 < rem <= len`.
        unsafe {
            mark(it.ptr.as_ptr(), first);
            if rem > 1 {
                mark(it.ptr.as_ptr().add(rem - 1), last);
            }
            if rem > 2 && !expect_drops {
                mark(it.ptr.as_ptr().add(mid), fill);
            }
        }
    }
    let old_ptr = it.ptr;
    let old_end = it.end;
    reset_drop_trace();
    let res = it.advance_back_by(n);
    match res {
        Ok(()) => assert!(n <= len),
        Err(missing) => assert!(n > len && missing.get() == n - len),
    }
    assert!(it.len() == rem);
    assert!(it.ptr == old_ptr);
    if !T::IS_ZST {
        // SAFETY: `step <= len`, so `old_end.sub(step) >= old_ptr`.
        assert!(it.end == unsafe { old_end.sub(step) });
        if rem > 0 {
            // SAFETY: `rem > 0`.
            assert!(unsafe { tag_matches(it.ptr.as_ptr() as *const T, first) });
            if rem > 1 {
                // SAFETY: `rem - 1 < rem`.
                assert!(unsafe { tag_matches(it.ptr.as_ptr().add(rem - 1) as *const T, last) });
            }
            check_middle_at(it.ptr.as_ptr() as *const T, rem, mid, fill, small);
        }
    }
    if expect_drops {
        assert!(drops() == step);
        // SAFETY: Single-threaded harness.
        assert!(unsafe { LAST_DROP_LEN } == step);
        if T::IS_ZST {
            // For ZSTs, `advance_back_by` drops via `NonNull::<T>::dangling()` (aligned).
            // SAFETY: Single-threaded harness.
            assert!(unsafe { LAST_DROP_PTR } == NonNull::<T>::dangling().as_ptr().addr());
        } else {
            // SAFETY: Single-threaded harness; `old_end.sub(step)` is in-bounds.
            assert!(unsafe { LAST_DROP_PTR } == unsafe { old_end.sub(step) }.addr());
        }
    } else {
        assert!(drops() == 0);
    }
    kani::cover(n == 0, "advance_back_by 0");
    kani::cover(n > 0 && n < len, "partial advance_back_by");
    kani::cover(len > 0 && n == len, "exact exhaustion");
    kani::cover(n > len, "advance_back_by past end");
    kani::cover(small && step > deep, "deep advance_back_by");
    kani::cover(small && rem > deep && step > 0, "deep remaining after advance_back_by");
    finish::<T, _>(it);
}

fn check_into_iter_advance_back_by<T: Shape>() {
    check_into_iter_advance_back_by_impl::<T>(false)
}

gen_harnesses! { check_into_iter_advance_by:
    check_into_iter_advance_by_u8 => u8,
    check_into_iter_advance_by_overaligned => OverAligned,
    check_into_iter_advance_by_padded_niche => PaddedNiche,
    check_into_iter_advance_by_char_u8 => (char, u8),
    check_into_iter_advance_by_large => LargeElem,
    check_into_iter_advance_by_zst => (),
    check_into_iter_advance_by_aligned_zst => AlignedZst,
    check_into_iter_advance_by_nonzero => NonZero<u8>,
}

#[kani::proof]
#[kani::stub(ptr::drop_in_place, drop_tracker_slice_stub)]
fn check_into_iter_advance_by_drop_tracker() {
    check_into_iter_advance_by_impl::<DropTracker>(true);
}

#[kani::proof]
#[kani::stub(ptr::drop_in_place, drop_tracker8_slice_stub)]
fn check_into_iter_advance_by_drop_tracker8() {
    check_into_iter_advance_by_impl::<DropTracker8>(true);
}

#[kani::proof]
#[kani::stub(ptr::drop_in_place, drop_zst_slice_stub)]
fn check_into_iter_advance_by_drop_zst() {
    check_into_iter_advance_by_impl::<DropZst>(true);
}

#[kani::proof]
#[kani::stub(ptr::drop_in_place, drop_niche_slice_stub)]
fn check_into_iter_advance_by_drop_niche() {
    check_into_iter_advance_by_impl::<DropNiche>(true);
}

gen_harnesses! { check_into_iter_advance_back_by:
    check_into_iter_advance_back_by_u8 => u8,
    check_into_iter_advance_back_by_overaligned => OverAligned,
    check_into_iter_advance_back_by_padded_niche => PaddedNiche,
    check_into_iter_advance_back_by_char_u8 => (char, u8),
    check_into_iter_advance_back_by_large => LargeElem,
    check_into_iter_advance_back_by_zst => (),
    check_into_iter_advance_back_by_aligned_zst => AlignedZst,
    check_into_iter_advance_back_by_nonzero => NonZero<u8>,
}

#[kani::proof]
#[kani::stub(ptr::drop_in_place, drop_tracker_slice_stub)]
fn check_into_iter_advance_back_by_drop_tracker() {
    check_into_iter_advance_back_by_impl::<DropTracker>(true);
}

#[kani::proof]
#[kani::stub(ptr::drop_in_place, drop_tracker8_slice_stub)]
fn check_into_iter_advance_back_by_drop_tracker8() {
    check_into_iter_advance_back_by_impl::<DropTracker8>(true);
}

#[kani::proof]
#[kani::stub(ptr::drop_in_place, drop_zst_slice_stub)]
fn check_into_iter_advance_back_by_drop_zst() {
    check_into_iter_advance_back_by_impl::<DropZst>(true);
}

#[kani::proof]
#[kani::stub(ptr::drop_in_place, drop_niche_slice_stub)]
fn check_into_iter_advance_back_by_drop_niche() {
    check_into_iter_advance_back_by_impl::<DropNiche>(true);
}

// ---------------------------------------------------------------------------
// `IntoIter::forget_allocation_drop_remaining`
// ---------------------------------------------------------------------------

fn check_into_iter_forget_alloc_drop_remaining_impl<T: Shape>(expect_drops: bool) {
    let fill = T::any_fill();
    let tag_id: u8 = kani::any();
    let (mut it, len) = any_into_iter_in::<T, StatefulAlloc>(
        MAX_ALLOCATION_BYTES,
        fill,
        true,
        StatefulAlloc(tag_id),
    );
    let old_buf = it.buf;
    let old_cap = it.cap;
    let old_ptr = it.ptr;
    let small = witness_ok::<T>(old_cap);
    let deep = deep_threshold::<T>();
    reset_drop_trace();
    reset_deallocs();
    it.forget_allocation_drop_remaining();
    assert!(it.len() == 0);
    assert!(it.cap == 0);
    assert!(it.ptr == it.buf);
    assert!(it.end == it.buf.as_ptr() as *const T);
    assert!(it.as_slice().is_empty());
    assert!(deallocs() == 0);
    if expect_drops {
        assert!(drops() == len);
        // SAFETY: Single-threaded harness.
        assert!(unsafe { LAST_DROP_LEN } == len);
        // SAFETY: Single-threaded harness.
        assert!(unsafe { LAST_DROP_PTR } == old_ptr.as_ptr().addr());
    } else {
        assert!(drops() == 0);
    }
    // Dropping the now-empty `IntoIter` must neither drop elements nor free
    // the relinquished backing allocation.
    reset_drop_trace();
    drop(it);
    assert!(drops() == 0);
    assert!(deallocs() == 0);
    if !T::IS_ZST && old_cap > 0 {
        assert!(kani::mem::can_write(old_buf.as_ptr()));
        let layout = crate::alloc::Layout::array::<T>(old_cap).unwrap();
        // SAFETY: `old_buf` was allocated with `layout` and relinquished above.
        unsafe { crate::alloc::dealloc(old_buf.as_ptr().cast::<u8>(), layout) };
    }
    kani::cover(len == 0, "empty remaining");
    kani::cover(small && len > deep, "deep remaining dropped");
    T::when_non_zst(|| {
        kani::cover(old_cap == 0, "unallocated");
        kani::cover(old_cap > 0 && len == 0, "allocated but empty");
        kani::cover(len > 0 && old_ptr != old_buf, "advanced non-empty");
    });
}

fn check_into_iter_forget_alloc_drop_remaining<T: Shape>() {
    check_into_iter_forget_alloc_drop_remaining_impl::<T>(false)
}

gen_harnesses! { check_into_iter_forget_alloc_drop_remaining:
    check_into_iter_forget_alloc_drop_remaining_u8 => u8,
    check_into_iter_forget_alloc_drop_remaining_overaligned => OverAligned,
    check_into_iter_forget_alloc_drop_remaining_padded_niche => PaddedNiche,
    check_into_iter_forget_alloc_drop_remaining_char_u8 => (char, u8),
    check_into_iter_forget_alloc_drop_remaining_large => LargeElem,
    check_into_iter_forget_alloc_drop_remaining_zst => (),
    check_into_iter_forget_alloc_drop_remaining_aligned_zst => AlignedZst,
    check_into_iter_forget_alloc_drop_remaining_nonzero => NonZero<u8>,
}

#[kani::proof]
#[kani::stub(ptr::drop_in_place, drop_tracker_slice_stub)]
fn check_into_iter_forget_alloc_drop_remaining_drop_tracker() {
    check_into_iter_forget_alloc_drop_remaining_impl::<DropTracker>(true);
}

#[kani::proof]
#[kani::stub(ptr::drop_in_place, drop_tracker8_slice_stub)]
fn check_into_iter_forget_alloc_drop_remaining_drop_tracker8() {
    check_into_iter_forget_alloc_drop_remaining_impl::<DropTracker8>(true);
}

#[kani::proof]
#[kani::stub(ptr::drop_in_place, drop_zst_slice_stub)]
fn check_into_iter_forget_alloc_drop_remaining_drop_zst() {
    check_into_iter_forget_alloc_drop_remaining_impl::<DropZst>(true);
}

#[kani::proof]
#[kani::stub(ptr::drop_in_place, drop_niche_slice_stub)]
fn check_into_iter_forget_alloc_drop_remaining_drop_niche() {
    check_into_iter_forget_alloc_drop_remaining_impl::<DropNiche>(true);
}

// ---------------------------------------------------------------------------
// `IntoIter::drop`
// ---------------------------------------------------------------------------

fn check_into_iter_drop_impl<T: Shape>(expect_drops: bool) {
    let fill = T::any_fill();
    let tag_id: u8 = kani::any();
    let (it, len) = any_into_iter_in::<T, StatefulAlloc>(
        MAX_ALLOCATION_BYTES,
        fill,
        true,
        StatefulAlloc(tag_id),
    );
    let old_buf = it.buf;
    let old_cap = it.cap;
    let old_ptr = it.ptr;
    let small = witness_ok::<T>(old_cap);
    let deep = deep_threshold::<T>();
    reset_drop_trace();
    reset_deallocs();
    drop(it);
    if expect_drops {
        assert!(drops() == len);
        // SAFETY: Single-threaded harness.
        assert!(unsafe { LAST_DROP_LEN } == len);
        // SAFETY: Single-threaded harness.
        assert!(unsafe { LAST_DROP_PTR } == old_ptr.as_ptr().addr());
    } else {
        assert!(drops() == 0);
    }
    if !T::IS_ZST && old_cap > 0 {
        // `DropGuard` must have deallocated the exact backing buffer, layout, and allocator tag.
        assert!(deallocs() == 1);
        assert!(last_dealloc_ptr() == old_buf.as_ptr().addr());
        assert!(last_dealloc_size() == old_cap * mem::size_of::<T>());
        assert!(last_dealloc_tag() == tag_id);
    } else {
        assert!(deallocs() == 0);
    }
    kani::cover(len == 0, "drop empty");
    kani::cover(small && len > deep, "drop deep");
    T::when_non_zst(|| {
        kani::cover(old_cap == 0, "drop unallocated");
        kani::cover(old_cap > 0 && len == 0, "drop exhausted allocated");
        kani::cover(len > 0 && old_ptr != old_buf, "drop advanced");
    });
}

fn check_into_iter_drop<T: Shape>() {
    check_into_iter_drop_impl::<T>(false)
}

gen_harnesses! { check_into_iter_drop:
    check_into_iter_drop_u8 => u8,
    check_into_iter_drop_overaligned => OverAligned,
    check_into_iter_drop_padded_niche => PaddedNiche,
    check_into_iter_drop_char_u8 => (char, u8),
    check_into_iter_drop_large => LargeElem,
    check_into_iter_drop_zst => (),
    check_into_iter_drop_aligned_zst => AlignedZst,
    check_into_iter_drop_nonzero => NonZero<u8>,
}

#[kani::proof]
#[kani::stub(ptr::drop_in_place, drop_tracker_slice_stub)]
fn check_into_iter_drop_drop_tracker() {
    check_into_iter_drop_impl::<DropTracker>(true);
}

#[kani::proof]
#[kani::stub(ptr::drop_in_place, drop_tracker8_slice_stub)]
fn check_into_iter_drop_drop_tracker8() {
    check_into_iter_drop_impl::<DropTracker8>(true);
}

#[kani::proof]
#[kani::stub(ptr::drop_in_place, drop_zst_slice_stub)]
fn check_into_iter_drop_drop_zst() {
    check_into_iter_drop_impl::<DropZst>(true);
}

#[kani::proof]
#[kani::stub(ptr::drop_in_place, drop_niche_slice_stub)]
fn check_into_iter_drop_drop_niche() {
    check_into_iter_drop_impl::<DropNiche>(true);
}

// ---------------------------------------------------------------------------
// `IntoIter::into_vecdeque`
// ---------------------------------------------------------------------------

fn check_into_iter_into_vecdeque_mode<T: Shape, M: ExtendMode>() {
    let (fill, first, last) = markers_for::<T>();
    let tag_id: u8 = kani::any();
    let (it, len, mid) = if M::CHECK_CONTENTS {
        any_into_iter_marked_in::<T, StatefulAlloc>(fill, first, last, StatefulAlloc(tag_id))
    } else {
        let (it, len) = any_into_iter_live_in::<T, StatefulAlloc>(
            MAX_ALLOCATION_BYTES,
            true,
            StatefulAlloc(tag_id),
        );
        (it, len, 0)
    };
    let old_buf = it.buf;
    let old_cap = it.cap;
    let old_ptr = it.ptr;
    let small = witness_ok::<T>(old_cap);
    let deep = deep_threshold::<T>();
    reset_drops();
    reset_deallocs();
    let deq = it.into_vecdeque();
    assert!(drops() == 0);
    assert!(deallocs() == 0);
    assert!(deq.allocator().0 == tag_id);
    assert!(deq.len() == len);
    assert!(deq.capacity() == if T::IS_ZST { usize::MAX } else { old_cap });
    let (s1, s2) = deq.as_slices();
    assert!(s1.len() == len);
    assert!(s2.is_empty());
    if !T::IS_ZST && len > 0 {
        assert!(s1.as_ptr() == old_ptr.as_ptr() as *const T);
        M::when_contents(|| {
            let p = s1.as_ptr();
            // SAFETY: `0 < len == s1.len()`.
            assert!(unsafe { tag_matches(p, first) });
            if len > 1 {
                // SAFETY: `len - 1 < len == s1.len()`.
                assert!(unsafe { tag_matches(p.add(len - 1), last) });
            }
            check_middle_at(p, len, mid, fill, small);
        });
    }
    kani::cover(len == 0, "empty");
    kani::cover(small && len > deep, "deep");
    T::when_non_zst(|| {
        kani::cover(old_cap == 0, "zero capacity");
        kani::cover(old_cap > 0 && len == 0, "allocated empty");
        kani::cover(len > 0 && old_ptr == old_buf, "unadvanced");
        kani::cover(len > 0 && old_ptr != old_buf, "advanced");
    });
    // Dropping `deq` for non-`Drop` types verifies `VecDeque` owns the exact
    // base pointer & capacity layout (kills wrong-base-ptr heap corruption).
    finish::<T, _>(deq);
    if !mem::needs_drop::<T>() && !T::IS_ZST && old_cap > 0 {
        assert!(deallocs() == 1);
        assert!(last_dealloc_ptr() == old_buf.as_ptr().addr());
        assert!(last_dealloc_size() == old_cap * mem::size_of::<T>());
        assert!(last_dealloc_tag() == tag_id);
    }
}

fn check_into_iter_into_vecdeque<T: Shape>() {
    check_into_iter_into_vecdeque_mode::<T, FullContents>()
}

gen_harnesses! { check_into_iter_into_vecdeque:
    check_into_iter_into_vecdeque_u8 => u8,
    check_into_iter_into_vecdeque_overaligned => OverAligned,
    check_into_iter_into_vecdeque_padded_niche => PaddedNiche,
    check_into_iter_into_vecdeque_char_u8 => (char, u8),
    check_into_iter_into_vecdeque_large => LargeElem,
    check_into_iter_into_vecdeque_zst => (),
    check_into_iter_into_vecdeque_aligned_zst => AlignedZst,
    check_into_iter_into_vecdeque_drop_tracker => DropTracker,
    check_into_iter_into_vecdeque_drop_niche => DropNiche,
    check_into_iter_into_vecdeque_nonzero => NonZero<u8>,
}

#[kani::proof]
fn check_into_iter_into_vecdeque_nonpow2() {
    check_into_iter_into_vecdeque_mode::<NonPow2, SafetyOnly>();
}

// ---------------------------------------------------------------------------
// `IntoIter::fold` and `IntoIter::try_fold` (unbounded loop invariants)
// ---------------------------------------------------------------------------

/// `IntoIter::fold`: visits every remaining element via the unbounded
/// `#[safety::loop_invariant]` loops, verifies pointer bounds, alignment,
/// ownership transfer without double-dropping, and exact backing buffer
/// deallocation + stateful allocator preservation via `StatefulAlloc`.
fn check_into_iter_fold<T: Shape>() {
    let tag_id: u8 = kani::any();
    let (it, len) = any_into_iter_opt::<T, StatefulAlloc>(
        MAX_ALLOCATION_BYTES,
        true,
        StatefulAlloc(tag_id),
        true,
        true,
    );
    let old_buf = it.buf;
    let old_cap = it.cap;
    let old_ptr = it.ptr;
    let small = witness_ok::<T>(old_cap);
    let deep = deep_threshold::<T>();
    reset_drops();
    reset_deallocs();
    let init: u8 = kani::any();
    let res = it.fold(init, |acc, x| {
        // Forget `x` in the generic harness because `DropTracker::drop` writes to
        // `static mut DROPS`, which widens CBMC's inferred loop assigns into a
        // `CAR size` failure; `check_into_iter_fold_consuming_drop` below runs a
        // consuming `drop(x)` callback with a non-static `Drop` type (`ConsumingDrop`).
        // Note: CBMC's loop-contract havoc does not preserve pre-loop symbolic
        // `write_bytes` byte values across `arith_offset` reads (causing
        // `-Z valid-value-checks` false positives on niche types inside contracted
        // loops; triaged separately without loop contracts) and contracted
        // non-ZST loops currently hit Kani's `mem_init` ghost-tracker limit under
        // `-Z uninit-checks`.
        mem::forget(x);
        acc.wrapping_add(1)
    });
    assert!(drops() == 0);
    if !T::IS_ZST && old_cap > 0 {
        assert!(deallocs() == 1);
        assert!(last_dealloc_ptr() == old_buf.as_ptr().addr());
        assert!(last_dealloc_size() == old_cap * mem::size_of::<T>());
        assert!(last_dealloc_tag() == tag_id);
    } else {
        assert!(deallocs() == 0);
    }
    if len == 0 {
        assert!(res == init);
    }
    kani::cover(len == 0, "empty fold");
    kani::cover(len == 1, "single-element fold");
    kani::cover(small && len > deep, "deep fold");
    T::when_non_zst(|| {
        kani::cover(old_cap == 0, "unallocated fold");
        kani::cover(len > 0 && old_ptr != old_buf, "advanced fold");
    });
}

gen_harnesses! { check_into_iter_fold:
    #[kani::solver(minisat)]
    check_into_iter_fold_u8 => u8,
    #[kani::solver(minisat)]
    check_into_iter_fold_overaligned => OverAligned,
    #[kani::solver(minisat)]
    check_into_iter_fold_padded_niche => PaddedNiche,
    #[kani::solver(minisat)]
    check_into_iter_fold_char_u8 => (char, u8),
    #[kani::solver(minisat)]
    check_into_iter_fold_large => LargeElem,
    #[kani::solver(minisat)]
    check_into_iter_fold_zst => (),
    #[kani::solver(minisat)]
    check_into_iter_fold_aligned_zst => AlignedZst,
    #[kani::solver(minisat)]
    check_into_iter_fold_drop_tracker => DropTracker,
    #[kani::solver(minisat)]
    check_into_iter_fold_drop_niche => DropNiche,
    #[kani::solver(minisat)]
    check_into_iter_fold_nonzero => NonZero<u8>,
}

/// `IntoIter::try_fold` for non-`Drop` shapes: visits remaining elements via the
/// unbounded `#[safety::loop_invariant]` loops, short-circuiting cleanly on
/// `Break`, then drops `it` on BOTH `Continue` and `Break` to verify exact
/// backing-buffer deallocation and `StatefulAlloc` tag preservation.
fn check_into_iter_try_fold<T: Shape>() {
    use core::ops::ControlFlow;

    let tag_id: u8 = kani::any();
    let (mut it, len) = any_into_iter_opt::<T, StatefulAlloc>(
        MAX_ALLOCATION_BYTES,
        true,
        StatefulAlloc(tag_id),
        true,
        true,
    );
    let old_buf = it.buf;
    let old_cap = it.cap;
    let old_ptr = it.ptr;
    let small = witness_ok::<T>(old_cap);
    let deep = deep_threshold::<T>();
    reset_drops();
    reset_deallocs();
    let init: u8 = kani::any();
    let res = it.try_fold(init, |acc, x| {
        mem::forget(x);
        if kani::any() {
            ControlFlow::Break(acc)
        } else {
            ControlFlow::Continue(acc.wrapping_add(1))
        }
    });
    assert!(drops() == 0);
    assert!(deallocs() == 0);
    assert!(it.buf == old_buf && it.cap == old_cap);
    match res {
        ControlFlow::Continue(v) => {
            assert!(it.len() == 0);
            assert!(it.as_slice().is_empty());
            if len == 0 {
                assert!(v == init);
            }
            drop(it);
        }
        ControlFlow::Break(_) => {
            assert!(len > 0);
            assert!(it.len() < len);
            assert!(it.as_slice().len() == it.len());
            drop(it);
        }
    }
    assert!(drops() == 0);
    if !T::IS_ZST && old_cap > 0 {
        assert!(deallocs() == 1);
        assert!(last_dealloc_ptr() == old_buf.as_ptr().addr());
        assert!(last_dealloc_size() == old_cap * mem::size_of::<T>());
        assert!(last_dealloc_tag() == tag_id);
    } else {
        assert!(deallocs() == 0);
    }
    kani::cover(len == 0 && matches!(res, ControlFlow::Continue(_)), "empty try_fold");
    kani::cover(
        small && len > deep && matches!(res, ControlFlow::Continue(_)),
        "deep complete try_fold",
    );
    kani::cover(small && len > deep && matches!(res, ControlFlow::Break(_)), "deep break try_fold");
    T::when_non_zst(|| {
        kani::cover(old_cap == 0, "unallocated try_fold");
        kani::cover(
            len > 0 && old_ptr != old_buf && matches!(res, ControlFlow::Break(_)),
            "advanced break try_fold",
        );
    });
}

/// `IntoIter::try_fold` for `Drop` shapes (`DropTracker`, `DropNiche`) paired
/// with the `drop_slice_summary` stub (checked against real `drop_in_place`
/// only for `LEN <= 4` in `mod stub_checks`): calls real `drop(it)` on BOTH
/// `Continue` (0 remaining drops) and `Break` (`rem` remaining drops at exact
/// `(rem_ptr, rem)`), plus `StatefulAlloc` deallocation + tag verification.
fn check_into_iter_try_fold_drop_stubbed<T: Shape>() {
    use core::ops::ControlFlow;

    let tag_id: u8 = kani::any();
    let (mut it, len) = any_into_iter_opt::<T, StatefulAlloc>(
        MAX_ALLOCATION_BYTES,
        true,
        StatefulAlloc(tag_id),
        true,
        true,
    );
    let old_buf = it.buf;
    let old_cap = it.cap;
    let old_ptr = it.ptr;
    let small = witness_ok::<T>(old_cap);
    reset_drop_trace();
    reset_deallocs();
    let init: u8 = kani::any();
    let res = it.try_fold(init, |acc, x| {
        mem::forget(x);
        if kani::any() {
            ControlFlow::Break(acc)
        } else {
            ControlFlow::Continue(acc.wrapping_add(1))
        }
    });
    assert!(drops() == 0);
    assert!(deallocs() == 0);
    assert!(it.buf == old_buf && it.cap == old_cap);
    match res {
        ControlFlow::Continue(v) => {
            assert!(it.len() == 0);
            assert!(it.as_slice().is_empty());
            if len == 0 {
                assert!(v == init);
            }
            drop(it);
            assert!(drops() == 0);
        }
        ControlFlow::Break(_) => {
            assert!(len > 0);
            let rem = it.len();
            assert!(rem < len);
            assert!(it.as_slice().len() == rem);
            let rem_ptr = it.ptr.as_ptr().addr();
            drop(it);
            assert!(drops() == rem);
            if rem > 0 {
                // SAFETY: Kani verification harnesses are single-threaded.
                assert!(unsafe { LAST_DROP_PTR } == rem_ptr);
                assert!(unsafe { LAST_DROP_LEN } == rem);
            }
        }
    }
    if old_cap > 0 {
        assert!(deallocs() == 1);
        assert!(last_dealloc_ptr() == old_buf.as_ptr().addr());
        assert!(last_dealloc_size() == old_cap * mem::size_of::<T>());
        assert!(last_dealloc_tag() == tag_id);
    } else {
        assert!(deallocs() == 0);
    }
    kani::cover(len == 0 && matches!(res, ControlFlow::Continue(_)), "empty try_fold");
    kani::cover(
        small && len > 4096 && matches!(res, ControlFlow::Continue(_)),
        "deep complete try_fold",
    );
    kani::cover(small && len > 4096 && matches!(res, ControlFlow::Break(_)), "deep break try_fold");
    kani::cover(old_cap == 0, "unallocated try_fold");
    kani::cover(
        len > 0 && old_ptr != old_buf && matches!(res, ControlFlow::Break(_)),
        "advanced break try_fold",
    );
}

gen_harnesses! { check_into_iter_try_fold:
    #[kani::solver(minisat)]
    check_into_iter_try_fold_u8 => u8,
    #[kani::solver(minisat)]
    check_into_iter_try_fold_overaligned => OverAligned,
    #[kani::solver(minisat)]
    check_into_iter_try_fold_padded_niche => PaddedNiche,
    #[kani::solver(minisat)]
    check_into_iter_try_fold_char_u8 => (char, u8),
    #[kani::solver(minisat)]
    check_into_iter_try_fold_large => LargeElem,
    #[kani::solver(minisat)]
    check_into_iter_try_fold_zst => (),
    #[kani::solver(minisat)]
    check_into_iter_try_fold_aligned_zst => AlignedZst,
    #[kani::solver(minisat)]
    check_into_iter_try_fold_nonzero => NonZero<u8>,
}
// Note: non-power-of-two element strides (e.g., `NonPow2 = [u8; 3]`) are NOT
// instantiated on `try_fold` in Kani because proving `3 | (ptr - entry_ptr)`
// preservation across `ptr.add(1)` over arbitrary 52-bit pointers in CBMC's
// bit-blasted SAT solver without modifying `try_fold`'s production loop exceeds
// CI per-harness time limits (disclosed in the PR's "What It Does Not Prove"
// section; non-pow2 `IntoIter` pointer arithmetic is verified unbounded in
// VeriFast for the 11 refinement-checked `IntoIter` methods and in Kani for
// `size_hint`, `as_slice`, `as_mut_slice`, `next`, `next_back`, `into_vecdeque`).

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(core::ptr::drop_in_place, drop_tracker_slice_stub)]
fn check_into_iter_try_fold_drop_tracker() {
    check_into_iter_try_fold_drop_stubbed::<DropTracker>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(core::ptr::drop_in_place, drop_niche_slice_stub)]
fn check_into_iter_try_fold_drop_niche() {
    check_into_iter_try_fold_drop_stubbed::<DropNiche>();
}

/// Non-trivial `Drop` element whose `Drop::drop` mutates local state (`self.0`)
/// without writing to a `static mut` global, so CBMC's contracted-loop assigns
/// inference verifies a real consuming `drop(x)` callback inside `fold`/`try_fold`.
struct ConsumingDrop(u8);
impl Drop for ConsumingDrop {
    fn drop(&mut self) {
        self.0 = self.0.wrapping_add(1);
    }
}
impl Shape for ConsumingDrop {
    fn from_byte(b: u8) -> Self {
        Self(b)
    }
    fn tag_byte(&self) -> u8 {
        self.0
    }
}

unsafe fn drop_consuming_slice_stub<T: ?Sized>(to_drop: *mut T) {
    // SAFETY: Delegates to `drop_slice_summary::<ConsumingDrop, T>` (asserts
    // `!needs_drop` for thin pointers and checks slice validity + increments
    // `DROPS` for `*mut [ConsumingDrop]`; real `drop_in_place` is checked in
    // `mod stub_checks` only for `LEN <= 4`).
    unsafe { drop_slice_summary::<ConsumingDrop, T>(to_drop) };
}

/// `IntoIter::fold` with a real consuming `drop(x)` callback (zero `mem::forget`)
/// and non-ZST `StatefulAlloc(tag_id)` deallocation verification.
#[kani::proof]
#[kani::solver(minisat)]
fn check_into_iter_fold_consuming_drop() {
    let tag_id: u8 = kani::any();
    let (it, len) = any_into_iter_opt::<ConsumingDrop, StatefulAlloc>(
        MAX_ALLOCATION_BYTES,
        true,
        StatefulAlloc(tag_id),
        true,
        true,
    );
    let old_buf = it.buf;
    let old_cap = it.cap;
    let old_ptr = it.ptr;
    let small = witness_ok::<ConsumingDrop>(old_cap);
    reset_deallocs();
    let init: u8 = kani::any();
    let res = it.fold(init, |acc, x| {
        drop(x);
        acc.wrapping_add(1)
    });
    if old_cap > 0 {
        assert!(deallocs() == 1);
        assert!(last_dealloc_ptr() == old_buf.as_ptr().addr());
        assert!(last_dealloc_size() == old_cap);
        assert!(last_dealloc_tag() == tag_id);
    } else {
        assert!(deallocs() == 0);
    }
    if len == 0 {
        assert!(res == init);
    }
    kani::cover(len == 0, "empty consuming fold");
    kani::cover(len == 1, "single-element consuming fold");
    kani::cover(small && len > 4096, "deep consuming fold");
    kani::cover(old_cap == 0, "unallocated consuming fold");
    kani::cover(len > 0 && old_ptr != old_buf, "advanced consuming fold");
}

/// `IntoIter::try_fold` with a real consuming `drop(x)` callback (zero
/// `mem::forget`), real `drop(it)` on BOTH `Continue` and `Break` (verifying
/// remaining-slice drop pointer/count via `drop_consuming_slice_stub`), and
/// non-ZST `StatefulAlloc(tag_id)` deallocation verification.
#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(core::ptr::drop_in_place, drop_consuming_slice_stub)]
fn check_into_iter_try_fold_consuming_drop() {
    use core::ops::ControlFlow;

    let tag_id: u8 = kani::any();
    let (mut it, len) = any_into_iter_opt::<ConsumingDrop, StatefulAlloc>(
        MAX_ALLOCATION_BYTES,
        true,
        StatefulAlloc(tag_id),
        true,
        true,
    );
    let old_buf = it.buf;
    let old_cap = it.cap;
    let old_ptr = it.ptr;
    let small = witness_ok::<ConsumingDrop>(old_cap);
    reset_drop_trace();
    reset_deallocs();
    let init: u8 = kani::any();
    let res = it.try_fold(init, |acc, x| {
        drop(x);
        if kani::any() {
            ControlFlow::Break(acc)
        } else {
            ControlFlow::Continue(acc.wrapping_add(1))
        }
    });
    assert!(drops() == 0);
    assert!(deallocs() == 0);
    assert!(it.buf == old_buf && it.cap == old_cap);
    match res {
        ControlFlow::Continue(v) => {
            assert!(it.len() == 0);
            assert!(it.as_slice().is_empty());
            if len == 0 {
                assert!(v == init);
            }
            drop(it);
            assert!(drops() == 0);
        }
        ControlFlow::Break(_) => {
            assert!(len > 0);
            let rem = it.len();
            assert!(rem < len);
            assert!(it.as_slice().len() == rem);
            let rem_ptr = it.ptr.as_ptr().addr();
            drop(it);
            assert!(drops() == rem);
            if rem > 0 {
                // SAFETY: Kani verification harnesses are single-threaded.
                assert!(unsafe { LAST_DROP_PTR } == rem_ptr);
                assert!(unsafe { LAST_DROP_LEN } == rem);
            }
        }
    }
    if old_cap > 0 {
        assert!(deallocs() == 1);
        assert!(last_dealloc_ptr() == old_buf.as_ptr().addr());
        assert!(last_dealloc_size() == old_cap);
        assert!(last_dealloc_tag() == tag_id);
    } else {
        assert!(deallocs() == 0);
    }
    kani::cover(len == 0 && matches!(res, ControlFlow::Continue(_)), "empty consuming try_fold");
    kani::cover(
        small && len > 4096 && matches!(res, ControlFlow::Continue(_)),
        "deep complete consuming try_fold",
    );
    kani::cover(
        small && len > 4096 && matches!(res, ControlFlow::Break(_)),
        "deep break consuming try_fold",
    );
    kani::cover(old_cap == 0, "unallocated consuming try_fold");
    kani::cover(
        len > 0 && old_ptr != old_buf && matches!(res, ControlFlow::Break(_)),
        "advanced break consuming try_fold",
    );
}

// ---------------------------------------------------------------------------
// `IntoIter::next_chunk`
// ---------------------------------------------------------------------------

/// Cover helper for `next_chunk::<N>` so `N = 0` emits zero unreachable
/// partial/exact-chunk cover goals and `N = 1` omits the impossible
/// `0 < len < 1` partial-chunk cover goal.
trait ChunkSpec {
    fn when_nonzero(f: impl FnOnce());
    fn when_partial(f: impl FnOnce());
}

struct ChunkNonZero;
impl ChunkSpec for ChunkNonZero {
    fn when_nonzero(f: impl FnOnce()) {
        f();
    }
    fn when_partial(f: impl FnOnce()) {
        f();
    }
}

struct ChunkOne;
impl ChunkSpec for ChunkOne {
    fn when_nonzero(f: impl FnOnce()) {
        f();
    }
    fn when_partial(_f: impl FnOnce()) {}
}

struct ChunkZero;
impl ChunkSpec for ChunkZero {
    fn when_nonzero(_f: impl FnOnce()) {}
    fn when_partial(_f: impl FnOnce()) {}
}

/// `IntoIter::next_chunk`: pulls a fixed-size chunk `[T; N]` from an
/// unbounded `IntoIter` or returns the remaining `< N` elements as an
/// `array::IntoIter<T, N>`, preserving element values and exact drop counts.
///
/// Instantiated across `N in {0, 1, 2, 3, 4, 5, 8, 16}` (zero-size, singleton,
/// smallest multi-element power-of-two, odd non-power-of-two, and multi-word
/// power-of-two chunks) and all five Issue #734 Option A axes (`LargeElem`
/// instantiated at `N = 0` only due to CBMC `[MaybeUninit<T>; N]` stack-array
/// byte-width scaling). Every slot touched by `next_chunk` is validly
/// initialized before calling `next_chunk::<N>()` (in `FullContents`, field-wise
/// `Shape::init_uninit_slot` over `0..min(len, N + 1)` with zero `write_bytes`;
/// in `SafetyOnly`, `write_bytes` over the exact touched prefix
/// `0..min(len, N)` — at most `N * size_of::<T>()` bytes — avoiding both
/// symbolic-length `memset` blowup and chained symbolic-offset array updates),
/// so `copy_nonoverlapping`, `raw_ary.transpose().assume_init()`, and
/// `Drop::drop` never read uninitialized memory.
///
/// For `size_of::<T>() > 1`, `Err(rem)` checks memory safety, length, and drop
/// count but skips reading back copied bytes from `rem`: CBMC's `memcpy` model
/// into a `[MaybeUninit<T>; N]` union array with symbolic `len < N` drops byte
/// propagation at index `>= 1`.
fn check_into_iter_next_chunk_n<T: Shape, C: ChunkSpec, M: ExtendMode, const N: usize>(
    expect_drops: bool,
    use_up_to: bool,
) {
    let (fill, first, last) = markers_for::<T>();
    // Initialize the entire live slice `[adv..adv + len]` in `any_into_iter_opt`
    // (leaving consumed `[0..adv]` and spare `[adv + len..cap]` uninitialized) so
    // `IntoIter`'s initialized-range invariant holds across ALL `len` elements,
    // including any remaining suffix `N..len` dropped by `finish::<T, _>(it)`.
    // In `FullContents`, overwrite slots `0..min(len, N + 1)` field-wise via
    // `Shape::init_uninit_slot` with distinct symbolic markers (`first`/`fill`/`last`).
    let (mut it, len) =
        any_into_iter_opt::<T, Global>(MAX_ALLOCATION_BYTES, true, Global, use_up_to, true);
    let k_ok: usize =
        if M::CHECK_CONTENTS && N > 0 { kani::any_where(|&k: &usize| k < N) } else { 0 };
    let use_simple_tags = mem::size_of::<T>() > 8 || N > 4;
    if M::CHECK_CONTENTS && !T::IS_ZST && len > 0 {
        let mut init_i = 0;
        while init_i <= N && init_i < len {
            let tag = if use_simple_tags {
                fill
            } else if mem::size_of::<T>() == 1 || (N > 0 && init_i == k_ok) || init_i == N {
                if init_i == 0 {
                    first
                } else if init_i == len - 1 {
                    last
                } else {
                    fill
                }
            } else {
                1u8
            };
            // SAFETY: `init_i < len == it.len()`, so `it.ptr.add(init_i)` points
            // to a live slot within `it`'s allocation.
            unsafe { T::init_uninit_slot(it.ptr.as_ptr().add(init_i), tag) };
            init_i += 1;
        }
    }
    let old_ptr = it.ptr;
    let small = witness_ok::<T>(it.cap);
    let deep = deep_threshold::<T>().max(N);
    reset_drops();
    let mut ok = true;
    match it.next_chunk::<N>() {
        Ok(arr) => {
            ok &= drops() == 0 && len >= N && it.len() == len - N;
            if !T::IS_ZST {
                // SAFETY: `N <= len`, so `old_ptr.add(N) <= end`.
                ok &= it.ptr == unsafe { old_ptr.add(N) };
                if M::CHECK_CONTENTS {
                    if N > 0 {
                        let want = if use_simple_tags {
                            fill
                        } else if k_ok == 0 {
                            first
                        } else if k_ok == len - 1 {
                            last
                        } else {
                            fill
                        };
                        ok &= arr[k_ok].matches_tag(want);
                    }
                    if len > N {
                        let want_next = if use_simple_tags {
                            fill
                        } else if N == 0 {
                            first
                        } else if N == len - 1 {
                            last
                        } else {
                            fill
                        };
                        // SAFETY: `it.ptr` points to the next live remaining element.
                        ok &= unsafe { tag_matches(it.ptr.as_ptr() as *const T, want_next) };
                    }
                }
            }
            drop(arr);
            ok &= drops() == if expect_drops { N } else { 0 };
            finish::<T, _>(it);
        }
        Err(mut rem) => {
            ok &= drops() == 0 && len < N && it.len() == 0 && rem.len() == len;
            if M::CHECK_CONTENTS && !T::IS_ZST && len > 0 {
                let s = rem.as_slice();
                ok &= s.len() == len;
                if mem::size_of::<T>() == 1 {
                    let k: usize = kani::any_where(|&k: &usize| k < len);
                    let want = if use_simple_tags {
                        fill
                    } else if k == 0 {
                        first
                    } else if k == len - 1 {
                        last
                    } else {
                        fill
                    };
                    ok &= s[k].matches_tag(want);
                }
            }
            if mem::needs_drop::<T>() {
                // Drain the at-most-`N` remaining elements via `rem.next()` so real
                // `Drop::drop` runs `len` times without invoking slice drop glue on
                // a symbolic-length slice inside `array::IntoIter::drop`.
                let mut idx = 0;
                while idx < N {
                    if let Some(x) = rem.next() {
                        drop(x);
                    }
                    idx += 1;
                }
                ok &= rem.len() == 0;
                mem::forget(rem);
            } else {
                // `!needs_drop::<T>()`: `drop(rem)` is O(1) with no drop loop.
                drop(rem);
            }
            ok &= drops() == if expect_drops { len } else { 0 };
            // Drop `it` for non-`Drop` types (checks deallocation); forget for
            // `Drop` types so CBMC does not attempt to unwind `drop_in_place::<[T]>`.
            finish::<T, _>(it);
            ok &= drops() == if expect_drops { len } else { 0 };
        }
    }
    assert!(ok);
    kani::cover(len == 0, "empty");
    C::when_partial(|| {
        kani::cover(len > 0 && len < N, "partial chunk");
    });
    C::when_nonzero(|| {
        kani::cover(len == N, "exact chunk");
    });
    kani::cover(small && len > deep, "deep full chunk");
}

fn check_into_iter_next_chunk<T: Shape>() {
    check_into_iter_next_chunk_n::<T, ChunkNonZero, FullContents, 4>(false, false)
}

fn check_into_iter_next_chunk_ms<T: Shape>() {
    check_into_iter_next_chunk_n::<T, ChunkNonZero, FullContents, 4>(false, true)
}

fn check_into_iter_next_chunk_odd3<T: Shape>() {
    check_into_iter_next_chunk_n::<T, ChunkNonZero, FullContents, 3>(false, false)
}

fn check_into_iter_next_chunk_odd3_ms<T: Shape>() {
    check_into_iter_next_chunk_n::<T, ChunkNonZero, FullContents, 3>(false, true)
}

gen_harnesses! { check_into_iter_next_chunk:
    check_into_iter_next_chunk_u8 => u8,
    check_into_iter_next_chunk_zst => (),
    check_into_iter_next_chunk_aligned_zst => AlignedZst,
    check_into_iter_next_chunk_nonzero => NonZero<u8>,
}

gen_harnesses! { check_into_iter_next_chunk_ms:
    #[kani::solver(minisat)]
    check_into_iter_next_chunk_overaligned => OverAligned,
    #[kani::solver(minisat)]
    check_into_iter_next_chunk_padded_niche => PaddedNiche,
    #[kani::solver(minisat)]
    check_into_iter_next_chunk_char_u8 => (char, u8),
}

gen_harnesses! { check_into_iter_next_chunk_odd3:
    check_into_iter_next_chunk_odd3_u8 => u8,
    check_into_iter_next_chunk_odd3_aligned_zst => AlignedZst,
}

gen_harnesses! { check_into_iter_next_chunk_odd3_ms:
    #[kani::solver(minisat)]
    check_into_iter_next_chunk_odd3_overaligned => OverAligned,
    #[kani::solver(minisat)]
    check_into_iter_next_chunk_odd3_padded_niche => PaddedNiche,
    #[kani::solver(minisat)]
    check_into_iter_next_chunk_odd3_char_u8 => (char, u8),
}

// No `drop_in_place` stub needed: `N` is a fixed constant, so `drop(arr)` and
// the `N`-step `rem.next()` drain execute real `Drop::drop`.
#[kani::proof]
fn check_into_iter_next_chunk_drop_tracker() {
    check_into_iter_next_chunk_n::<DropTracker, ChunkNonZero, FullContents, 4>(true, false);
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_into_iter_next_chunk_drop_tracker8() {
    check_into_iter_next_chunk_n::<DropTracker8, ChunkNonZero, FullContents, 4>(true, true);
}

#[kani::proof]
fn check_into_iter_next_chunk_drop_zst() {
    check_into_iter_next_chunk_n::<DropZst, ChunkNonZero, FullContents, 4>(true, false);
}

#[kani::proof]
fn check_into_iter_next_chunk_drop_niche() {
    check_into_iter_next_chunk_n::<DropNiche, ChunkNonZero, FullContents, 4>(true, false);
}

#[kani::proof]
fn check_into_iter_next_chunk_odd3_drop_tracker() {
    check_into_iter_next_chunk_n::<DropTracker, ChunkNonZero, FullContents, 3>(true, false);
}

#[kani::proof]
fn check_into_iter_next_chunk_odd3_drop_niche() {
    check_into_iter_next_chunk_n::<DropNiche, ChunkNonZero, FullContents, 3>(true, false);
}

#[kani::proof]
fn check_into_iter_next_chunk_zero_u8() {
    check_into_iter_next_chunk_n::<u8, ChunkZero, FullContents, 0>(false, false);
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_into_iter_next_chunk_zero_overaligned() {
    check_into_iter_next_chunk_n::<OverAligned, ChunkZero, FullContents, 0>(false, true);
}

#[kani::proof]
fn check_into_iter_next_chunk_zero_zst() {
    check_into_iter_next_chunk_n::<(), ChunkZero, FullContents, 0>(false, false);
}

#[kani::proof]
fn check_into_iter_next_chunk_zero_aligned_zst() {
    check_into_iter_next_chunk_n::<AlignedZst, ChunkZero, FullContents, 0>(false, false);
}

#[kani::proof]
fn check_into_iter_next_chunk_zero_drop_tracker() {
    check_into_iter_next_chunk_n::<DropTracker, ChunkZero, FullContents, 0>(true, false);
}

#[kani::proof]
fn check_into_iter_next_chunk_zero_nonzero() {
    check_into_iter_next_chunk_n::<NonZero<u8>, ChunkZero, FullContents, 0>(false, false);
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_into_iter_next_chunk_zero_large() {
    // `LargeElem` (`size_of == 2048 > 1 KiB`, `align == 2048`) exercises
    // `next_chunk`'s unbounded 2048-byte `IntoIter` layout, `len()`, pointer
    // arithmetic, `transpose().assume_init()`, and deallocation at `N = 0`.
    // For `N >= 1`, `next_chunk` allocates a concrete `>= 2048`-byte stack
    // array `[MaybeUninit<T>; N]` copied from a symbolic heap offset, which
    // exceeds CBMC's 5 GiB RSS budget (`128 B` -> `11.8M` clauses; `256 B` ->
    // `41.5M` clauses / `7.1 GiB`; `2048 B` -> OOM `> 9 GiB`). Non-zero chunks
    // are verified across `N in {1, 2, 3, 4, 5, 8, 16}` on `u8`, `OverAligned`
    // (`N <= 8`), `PaddedNiche`, `(char, u8)`, `AlignedZst`, and `Drop` shapes.
    check_into_iter_next_chunk_n::<LargeElem, ChunkZero, SafetyOnly, 0>(false, true);
}

// Widened const-generic chunk-size set `N in {1, 2, 5, 8, 16}` (in addition to
// `{0, 3, 4}` above), covering singleton, power-of-two, odd > 4, byte-width,
// and 16-element chunks across ZST, small Copy, Drop, and OverAligned.
#[kani::proof]
fn check_into_iter_next_chunk_n1_u8() {
    check_into_iter_next_chunk_n::<u8, ChunkOne, FullContents, 1>(false, false);
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_into_iter_next_chunk_n1_overaligned() {
    check_into_iter_next_chunk_n::<OverAligned, ChunkOne, FullContents, 1>(false, true);
}

#[kani::proof]
fn check_into_iter_next_chunk_n1_aligned_zst() {
    check_into_iter_next_chunk_n::<AlignedZst, ChunkOne, FullContents, 1>(false, false);
}

#[kani::proof]
fn check_into_iter_next_chunk_n1_drop_tracker() {
    check_into_iter_next_chunk_n::<DropTracker, ChunkOne, FullContents, 1>(true, false);
}

#[kani::proof]
fn check_into_iter_next_chunk_n1_drop_niche() {
    check_into_iter_next_chunk_n::<DropNiche, ChunkOne, FullContents, 1>(true, false);
}

#[kani::proof]
fn check_into_iter_next_chunk_n2_u8() {
    check_into_iter_next_chunk_n::<u8, ChunkNonZero, FullContents, 2>(false, false);
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_into_iter_next_chunk_n2_overaligned() {
    check_into_iter_next_chunk_n::<OverAligned, ChunkNonZero, FullContents, 2>(false, true);
}

#[kani::proof]
fn check_into_iter_next_chunk_n2_aligned_zst() {
    check_into_iter_next_chunk_n::<AlignedZst, ChunkNonZero, FullContents, 2>(false, false);
}

#[kani::proof]
fn check_into_iter_next_chunk_n2_drop_tracker() {
    check_into_iter_next_chunk_n::<DropTracker, ChunkNonZero, FullContents, 2>(true, false);
}

#[kani::proof]
fn check_into_iter_next_chunk_n5_u8() {
    check_into_iter_next_chunk_n::<u8, ChunkNonZero, FullContents, 5>(false, false);
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_into_iter_next_chunk_n5_overaligned() {
    check_into_iter_next_chunk_n::<OverAligned, ChunkNonZero, SafetyOnly, 5>(false, true);
}

#[kani::proof]
fn check_into_iter_next_chunk_n5_aligned_zst() {
    check_into_iter_next_chunk_n::<AlignedZst, ChunkNonZero, FullContents, 5>(false, false);
}

#[kani::proof]
fn check_into_iter_next_chunk_n5_drop_tracker() {
    check_into_iter_next_chunk_n::<DropTracker, ChunkNonZero, FullContents, 5>(true, false);
}

#[kani::proof]
fn check_into_iter_next_chunk_n8_u8() {
    check_into_iter_next_chunk_n::<u8, ChunkNonZero, FullContents, 8>(false, false);
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_into_iter_next_chunk_n8_overaligned() {
    check_into_iter_next_chunk_n::<OverAligned, ChunkNonZero, SafetyOnly, 8>(false, true);
}

#[kani::proof]
fn check_into_iter_next_chunk_n8_aligned_zst() {
    check_into_iter_next_chunk_n::<AlignedZst, ChunkNonZero, FullContents, 8>(false, false);
}

#[kani::proof]
fn check_into_iter_next_chunk_n8_drop_tracker() {
    check_into_iter_next_chunk_n::<DropTracker, ChunkNonZero, FullContents, 8>(true, false);
}

#[kani::proof]
fn check_into_iter_next_chunk_n16_u8() {
    check_into_iter_next_chunk_n::<u8, ChunkNonZero, SafetyOnly, 16>(false, false);
}

#[kani::proof]
fn check_into_iter_next_chunk_n16_aligned_zst() {
    check_into_iter_next_chunk_n::<AlignedZst, ChunkNonZero, FullContents, 16>(false, false);
}

#[kani::proof]
fn check_into_iter_next_chunk_n16_drop_tracker() {
    check_into_iter_next_chunk_n::<DropTracker, ChunkNonZero, SafetyOnly, 16>(true, false);
}

// ---------------------------------------------------------------------------
// Supplementary bounded evidence: real compiler-synthesized slice drop glue
// ---------------------------------------------------------------------------

/// Supplementary bounded harnesses (`LEN` in `0..=4`, NO `#[kani::stub]`,
/// NO `#[kani::unwind]`) exercising the **real compiler-synthesized
/// `core::ptr::drop_in_place::<[T]>`** on `IntoIter::{advance_by,
/// advance_back_by, forget_allocation_drop_remaining, drop}`. Using concrete
/// `const LEN` lets CBMC unroll the compiler-synthesized drop loop finitely
/// without any `#[kani::unwind]` attribute; every element is initialized via
/// field-wise `mark` (`Shape::init_uninit_slot`, zero `write_bytes`).
mod bounded_evidence {
    use core::kani;
    use core::mem::{self, ManuallyDrop, SizedTypeProperties};
    use core::ptr::{self, NonNull};

    use super::{
        DropNiche, DropTracker, DropTracker8, IntoIter, Shape, TrackAlloc, deallocs, drops,
        last_dealloc_ptr, last_dealloc_size, mark, reset_deallocs, reset_drops,
    };
    use crate::alloc::Layout;

    fn make_concrete_into_iter<T: Shape, const LEN: usize, const ADV: usize>()
    -> IntoIter<T, TrackAlloc> {
        let cap = LEN + ADV;
        let buf = if cap == 0 {
            NonNull::<T>::dangling()
        } else {
            let layout = Layout::array::<T>(cap).unwrap();
            // SAFETY: `cap > 0` and `size_of::<T>() > 0`.
            let p = unsafe { crate::alloc::alloc(layout) };
            kani::assume(!p.is_null());
            // SAFETY: `p` is non-null and aligned for `T`.
            let buf: NonNull<T> = unsafe { NonNull::new_unchecked(p.cast::<T>()) };
            let mut i = 0;
            while i < LEN {
                // SAFETY: `ADV + i < cap`; field-wise `mark` leaves any padding uninit.
                unsafe { mark(buf.as_ptr().add(ADV + i), T::any_byte()) };
                i += 1;
            }
            buf
        };
        // SAFETY: `ADV <= cap` and `ADV + LEN == cap`.
        let (ptr, end) = unsafe { (buf.add(ADV), buf.as_ptr().add(cap) as *const T) };
        IntoIter {
            buf,
            phantom: core::marker::PhantomData,
            cap,
            alloc: ManuallyDrop::new(TrackAlloc),
            ptr,
            end,
        }
    }

    fn real_drop_advance_by_const<T: Shape, const LEN: usize, const N: usize>() {
        let mut it = make_concrete_into_iter::<T, LEN, 1>();
        let step = if N < LEN { N } else { LEN };
        reset_drops();
        reset_deallocs();
        let res = it.advance_by(N);
        assert!(res.is_ok() == (N <= LEN));
        assert!(drops() == step);
        assert!(it.len() == LEN - step);
        // Drop remaining elements via real `IntoIter::drop` too.
        drop(it);
        assert!(drops() == LEN);
        assert!(deallocs() == 1);
        kani::cover(true, "real slice drop glue advance_by completed");
    }

    fn real_drop_advance_back_by_const<T: Shape, const LEN: usize, const N: usize>() {
        let mut it = make_concrete_into_iter::<T, LEN, 1>();
        let step = if N < LEN { N } else { LEN };
        reset_drops();
        reset_deallocs();
        let res = it.advance_back_by(N);
        assert!(res.is_ok() == (N <= LEN));
        assert!(drops() == step);
        assert!(it.len() == LEN - step);
        drop(it);
        assert!(drops() == LEN);
        assert!(deallocs() == 1);
        kani::cover(true, "real slice drop glue advance_back_by completed");
    }

    fn real_drop_forget_alloc_const<T: Shape, const LEN: usize>() {
        let mut it = make_concrete_into_iter::<T, LEN, 1>();
        let (old_buf, old_cap) = (it.buf, it.cap);
        reset_drops();
        reset_deallocs();
        it.forget_allocation_drop_remaining();
        assert!(drops() == LEN);
        assert!(it.len() == 0);
        assert!(deallocs() == 0);
        drop(it);
        assert!(drops() == LEN);
        assert!(deallocs() == 0);
        if !T::IS_ZST && old_cap > 0 {
            assert!(kani::mem::can_write(old_buf.as_ptr()));
            let layout = Layout::array::<T>(old_cap).unwrap();
            // SAFETY: `old_buf` was allocated with `layout` and relinquished above.
            unsafe { crate::alloc::dealloc(old_buf.as_ptr().cast::<u8>(), layout) };
        }
        kani::cover(true, "real slice drop glue forget_alloc completed");
    }

    fn real_drop_into_iter_const<T: Shape, const LEN: usize>() {
        let it = make_concrete_into_iter::<T, LEN, 1>();
        let (old_buf, old_cap) = (it.buf, it.cap);
        reset_drops();
        reset_deallocs();
        drop(it);
        assert!(drops() == LEN);
        assert!(deallocs() == 1);
        assert!(last_dealloc_ptr() == old_buf.as_ptr().addr());
        assert!(last_dealloc_size() == old_cap * mem::size_of::<T>());
        kani::cover(true, "real slice drop glue into_iter::drop completed");
    }

    #[kani::proof]
    fn bounded_real_drop_advance_by_drop_tracker() {
        real_drop_advance_by_const::<DropTracker, 0, 0>();
        real_drop_advance_by_const::<DropTracker, 3, 2>();
        real_drop_advance_by_const::<DropTracker, 3, 5>();
    }

    #[kani::proof]
    fn bounded_real_drop_advance_by_drop_niche() {
        real_drop_advance_by_const::<DropNiche, 0, 0>();
        real_drop_advance_by_const::<DropNiche, 3, 2>();
        real_drop_advance_by_const::<DropNiche, 3, 5>();
    }

    #[kani::proof]
    fn bounded_real_drop_advance_back_by_drop_tracker8() {
        real_drop_advance_back_by_const::<DropTracker8, 0, 1>();
        real_drop_advance_back_by_const::<DropTracker8, 3, 2>();
        real_drop_advance_back_by_const::<DropTracker8, 3, 5>();
    }

    #[kani::proof]
    fn bounded_real_drop_forget_alloc_drop_tracker() {
        real_drop_forget_alloc_const::<DropTracker, 0>();
        real_drop_forget_alloc_const::<DropTracker, 4>();
    }

    #[kani::proof]
    fn bounded_real_drop_into_iter_drop_tracker() {
        real_drop_into_iter_const::<DropTracker, 0>();
        real_drop_into_iter_const::<DropTracker, 4>();
    }

    #[kani::proof]
    fn bounded_real_drop_into_iter_drop_tracker8() {
        real_drop_into_iter_const::<DropTracker8, 0>();
        real_drop_into_iter_const::<DropTracker8, 4>();
    }

    #[kani::proof]
    fn bounded_real_drop_into_iter_drop_niche() {
        real_drop_into_iter_const::<DropNiche, 0>();
        real_drop_into_iter_const::<DropNiche, 4>();
    }
}

// ---------------------------------------------------------------------------
// Bounded drop-glue comparison (`LEN <= 4`) and `extend_desugared` handoff checks
// ---------------------------------------------------------------------------

/// Supplementary Kani checks for the two modular harness stubs in this file:
/// 1. `drop_slice_summary::<E, [E]>` compared against real
///    `core::ptr::drop_in_place::<[E]>` for **`LEN <= 4` only** (`LEN in {0, 1,
///    2, 4}`) across all 5 `Drop` shapes (`DropTracker`, `DropTracker8`,
///    `DropZst`, `DropNiche`, `ConsumingDrop`) and thin non-`Drop` pointers
///    (`StatefulAlloc`). Unbounded drop of `Drop`-type elements relies on
///    VeriFast (`verifast-proofs/alloc/vec/into_iter.rs/`).
/// 2. `check_extend_desugared_handoff_*`: checks that real
///    `Vec::extend_desugared` safely accepts any handoff state (`len == 1`,
///    `cap >= 1`) checked by `Vec::extend_desugared_symbolic_stub` on 0–2 tail
///    elements. Because `extend_desugared_symbolic_stub` is a no-op
///    precondition-checking stub (NOT an output-matching refinement), unbounded
///    verification of `SpecFromIterNested::from_iter`'s real `extend_desugared`
///    loop relies solely on VeriFast (`verifast-proofs/alloc/vec/spec_iter.rs/`).
mod stub_checks {
    use core::marker::PhantomData;
    use core::mem::{self, MaybeUninit, SizedTypeProperties};
    use core::{kani, ptr};

    use super::{
        BUDGET, ConsumingDrop, DropNiche, DropTracker, DropTracker8, DropZst, EXTEND_CALLED,
        EXTEND_HINT_LOWER, EXTEND_PRE_CAP, EXTEND_PRE_LEN, ExtendMode, FullContents, LAST_DROP_LEN,
        LAST_DROP_PTR, LargeElem, OverAligned, PaddedNiche, SafetyOnly, Shape, StatefulAlloc,
        TailTwo, Vec, any_up_to, deep_threshold, drop_slice_summary, drops, finish, mark,
        reset_drop_trace, reset_drops, reset_extend_trace, tag_matches, witness_ok,
    };

    fn refine_drop_slice_const<E: Shape, const LEN: usize>(tracks_global_drops: bool) {
        let mut buf_real = [const { MaybeUninit::<E>::uninit() }; LEN];
        let mut buf_stub = [const { MaybeUninit::<E>::uninit() }; LEN];
        let mut i = 0;
        while i < LEN {
            let b = E::any_byte();
            // SAFETY: `i < LEN`; field-wise init leaves any padding uninitialized.
            unsafe {
                mark(buf_real[i].as_mut_ptr(), b);
                mark(buf_stub[i].as_mut_ptr(), b);
            }
            i += 1;
        }
        let slice_real: *mut [E] = ptr::slice_from_raw_parts_mut(buf_real.as_mut_ptr().cast(), LEN);
        let slice_stub: *mut [E] = ptr::slice_from_raw_parts_mut(buf_stub.as_mut_ptr().cast(), LEN);

        // Execute real compiler-synthesized `core::ptr::drop_in_place::<[E]>`.
        reset_drop_trace();
        // SAFETY: `slice_real` points to `LEN` validly initialized `E` values.
        unsafe { ptr::drop_in_place(slice_real) };
        let real_drops = drops();

        // Execute `drop_slice_summary::<E, [E]>` on identically initialized storage.
        reset_drop_trace();
        // SAFETY: `slice_stub` points to `LEN` validly initialized `E` values.
        unsafe { drop_slice_summary::<E, [E]>(slice_stub) };
        let stub_drops = drops();
        // SAFETY: Single-threaded harness.
        let stub_ptr = unsafe { LAST_DROP_PTR };
        let stub_len = unsafe { LAST_DROP_LEN };

        assert!(stub_drops == LEN);
        assert!(stub_len == LEN);
        assert!(stub_ptr == (slice_stub as *const () as usize));
        if tracks_global_drops {
            assert!(real_drops == stub_drops);
        } else {
            // `ConsumingDrop::drop` mutates `self.0` locally without touching `DROPS`.
            assert!(real_drops == 0);
        }
    }

    #[kani::proof]
    fn check_refine_drop_slice_summary_drop_tracker() {
        refine_drop_slice_const::<DropTracker, 0>(true);
        refine_drop_slice_const::<DropTracker, 1>(true);
        refine_drop_slice_const::<DropTracker, 2>(true);
        refine_drop_slice_const::<DropTracker, 4>(true);
    }

    #[kani::proof]
    fn check_refine_drop_slice_summary_drop_tracker8() {
        refine_drop_slice_const::<DropTracker8, 0>(true);
        refine_drop_slice_const::<DropTracker8, 1>(true);
        refine_drop_slice_const::<DropTracker8, 4>(true);
    }

    #[kani::proof]
    fn check_refine_drop_slice_summary_drop_zst() {
        refine_drop_slice_const::<DropZst, 0>(true);
        refine_drop_slice_const::<DropZst, 1>(true);
        refine_drop_slice_const::<DropZst, 4>(true);
    }

    #[kani::proof]
    fn check_refine_drop_slice_summary_drop_niche() {
        refine_drop_slice_const::<DropNiche, 0>(true);
        refine_drop_slice_const::<DropNiche, 1>(true);
        refine_drop_slice_const::<DropNiche, 4>(true);
    }

    #[kani::proof]
    fn check_refine_drop_slice_summary_consuming_drop() {
        refine_drop_slice_const::<ConsumingDrop, 0>(false);
        refine_drop_slice_const::<ConsumingDrop, 1>(false);
        refine_drop_slice_const::<ConsumingDrop, 4>(false);
    }

    #[kani::proof]
    fn check_refine_drop_slice_summary_thin_alloc() {
        let tag: u8 = kani::any();
        let mut a1 = StatefulAlloc(tag);
        let mut a2 = StatefulAlloc(tag);
        reset_drop_trace();
        // SAFETY: `a1` is a valid non-`Drop` thin pointer.
        unsafe { ptr::drop_in_place(&raw mut a1) };
        let real_drops = drops();
        reset_drop_trace();
        // SAFETY: `a2` is a valid non-`Drop` thin pointer.
        unsafe { drop_slice_summary::<DropTracker, StatefulAlloc>(&raw mut a2) };
        assert!(real_drops == 0 && drops() == 0);
        assert!(a1.0 == tag && a2.0 == tag);
    }

    fn check_extend_desugared_handoff<T: Shape, M: ExtendMode>() {
        let tag0 = T::any_byte();
        let tag1 = T::any_distinct_from(tag0);
        let tag2 = T::any_distinct_from(tag1);
        let first_pending: bool = kani::any();
        let second_pending: bool = if first_pending { kani::any() } else { false };
        let extra = usize::from(first_pending) + usize::from(second_pending);
        let cap = if T::IS_ZST {
            usize::MAX
        } else {
            let max_cap = BUDGET / mem::size_of::<T>();
            kani::any_where(|&c: &usize| c >= 1 && c <= max_cap)
        };
        let lower: usize = any_up_to(usize::MAX);
        if !T::IS_ZST {
            kani::assume(
                cap.checked_add(lower)
                    .and_then(|n| n.checked_add(2))
                    .and_then(|n| n.checked_mul(mem::size_of::<T>()))
                    .is_some_and(|b| b <= BUDGET),
            );
        }
        // Build two `Vec<T>` instances satisfying `extend_desugared_symbolic_stub`'s
        // exact handoff preconditions (`len == 1`, `cap >= 1`, valid element at slot 0).
        let make_vec = || {
            let mut v = Vec::<T>::with_capacity(if T::IS_ZST { 0 } else { cap });
            // SAFETY: `v.capacity() >= 1`; always initialize slot 0 before `set_len(1)`
            // so even `SafetyOnly` (`LargeElem`) never exposes uninitialized memory.
            unsafe {
                if !T::IS_ZST {
                    mark(v.as_mut_ptr(), tag0);
                }
                v.set_len(1);
            }
            v
        };
        let mut v_stub = make_vec();
        let mut v_real = make_vec();
        let iter_stub = TailTwo::<T> {
            first_pending,
            second_pending,
            first_tag: tag1,
            second_tag: tag2,
            lower,
            phantom: PhantomData,
        };
        let iter_real = TailTwo::<T> {
            first_pending,
            second_pending,
            first_tag: tag1,
            second_tag: tag2,
            lower,
            phantom: PhantomData,
        };
        let expected_cap = v_stub.capacity();
        reset_drops();
        reset_extend_trace();
        v_stub.extend_desugared_symbolic_stub(iter_stub);
        // SAFETY: Single-threaded harness.
        let stub_ok = unsafe {
            EXTEND_CALLED
                && EXTEND_PRE_LEN == 1
                && EXTEND_PRE_CAP == expected_cap
                && EXTEND_HINT_LOWER == lower
        };
        assert!(stub_ok && drops() == 0);

        // Run real `Vec::extend_desugared` from the exact same handoff state.
        v_real.extend_desugared(iter_real);
        let mut ok = drops() == 0 && v_real.len() == 1 + extra && v_real.len() <= v_real.capacity();
        if M::CHECK_CONTENTS && !T::IS_ZST {
            // SAFETY: `0..1 + extra` are initialized by `make_vec` + `extend_desugared`.
            unsafe {
                ok &= tag_matches(v_real.as_ptr(), tag0);
                if extra >= 1 {
                    ok &= tag_matches(v_real.as_ptr().add(1), tag1);
                }
                if extra == 2 {
                    ok &= tag_matches(v_real.as_ptr().add(2), tag2);
                }
            }
        }
        assert!(ok);
        let small = witness_ok::<T>(cap);
        let deep = deep_threshold::<T>();
        kani::cover(small && extra == 0, "stub handoff with empty tail");
        T::when_non_zst(|| {
            kani::cover(small && extra == 2 && cap == 1, "stub handoff triggers real growth");
        });
        kani::cover(small && cap > deep && extra == 1, "stub handoff with deep spare capacity");
        finish::<T, _>(v_stub);
        finish::<T, _>(v_real);
    }

    #[kani::proof]
    #[kani::solver(minisat)]
    fn check_extend_desugared_handoff_u8() {
        check_extend_desugared_handoff::<u8, FullContents>();
    }

    #[kani::proof]
    #[kani::solver(minisat)]
    fn check_extend_desugared_handoff_overaligned() {
        check_extend_desugared_handoff::<OverAligned, FullContents>();
    }

    #[kani::proof]
    #[kani::solver(minisat)]
    fn check_extend_desugared_handoff_padded_niche() {
        check_extend_desugared_handoff::<PaddedNiche, FullContents>();
    }

    #[kani::proof]
    #[kani::solver(minisat)]
    fn check_extend_desugared_handoff_large() {
        check_extend_desugared_handoff::<LargeElem, SafetyOnly>();
    }

    #[kani::proof]
    fn check_extend_desugared_handoff_zst() {
        check_extend_desugared_handoff::<(), FullContents>();
    }

    #[kani::proof]
    #[kani::solver(minisat)]
    fn check_extend_desugared_handoff_drop_tracker() {
        check_extend_desugared_handoff::<DropTracker, FullContents>();
    }
}
