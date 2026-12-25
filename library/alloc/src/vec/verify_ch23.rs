//! Unbounded Kani verification harnesses for Challenge 23 (`Vec` part 1,
//! `library/alloc/src/vec/mod.rs`).
//!
//! Challenge 23 harnesses allocate symbolic capacities up to the CBMC
//! object-model bound (`MAX_ALLOCATION_BYTES = (1 << 51) - 1` under
//! `--object-bits 12`) with zero `#[kani::unwind]` annotations on data loops
//! (except `check_append_same_arena_disjoint_blocks`, which uses a fixed 8-byte
//! shared arena to exercise disjoint same-allocation sub-blocks, and the
//! bounded `mod stub_refinement` checks).
//!
//! ## Generic-`T` Option A Coverage Argument (Issue `#734`)
//! Every one of the 33 Kani-verified Challenge 23 functions is written generically
//! over `T: Elem` and instantiated over the complete mandatory coverage set:
//! - `()` (ZST, align 1): exercises `T::IS_ZST`, `capacity() == usize::MAX`,
//!   zero-byte allocations, and ZST length/overflow arithmetic.
//! - `u8` (1-byte `Copy`, align 1): exercises `RawVecInner::min_non_zero_cap`
//!   branch `size == 1` (`MIN_NON_ZERO_CAP == 8`) and baseline bounds.
//! - `OverAligned` (`#[repr(align(16))]`, size 16, 15B padding): exercises
//!   alignment > 1, padding, and `min_non_zero_cap` branch `1 < size <= 1024`
//!   (`MIN_NON_ZERO_CAP == 4`).
//! - `LargeElem` (`#[repr(align(2048))]`, size 2048 > 1 KiB, 2047B padding):
//!   exercises `RawVecInner::min_non_zero_cap` branch `size > 1024`
//!   (`MIN_NON_ZERO_CAP == 1`, the `#734` counterexample) and large stride/align.
//! - `DropTracker` (non-`Copy` `Drop` with side effect `DROPS += 1`): exercises
//!   `mem::needs_drop::<T>()`, drop counts, and non-`TrivialClone` specialization
//!   (`extend_with` in Kani covers `T: TrivialClone` only; its default `T: Clone`
//!   path with arbitrary `Drop` is verified polymorphically in VeriFast 26.10).
//! - `NonZero<u8>` (1-byte niche): exercises non-zero validity invariants.
//! Additional edge-case instantiations (`PaddedNiche`, `(char, u8)`, `NonPow2`,
//! `AlignedZst`) exercise interior/trailing padding + niches, non-power-of-two
//! strides, and over-aligned ZSTs.
//!
//! ## Const-Generic `N` Coverage Argument (`into_flattened`, `try_from`)
//! Neither `Vec::into_flattened` nor `TryFrom<Vec<T, A>> for [T; N]` loops over
//! `N`: `into_flattened` performs a single `checked_mul`/`unchecked_mul` of
//! `len`/`cap` by `N` (branching only on `T::IS_ZST` and `N == 0`, which makes
//! `[T; 0]` a ZST), and `try_from` checks `vec.len() != N`, calls `set_len(0)`,
//! and performs one `ptr::read::<[T; N]>`. `into_flattened` is instantiated
//! across `N ∈ {0, 1, 3, 4097}` (plus `[LargeElem; 3]`, `size = 6144 > 1 KiB`),
//! and `try_from` across `N ∈ {0, 1, 3, 1025, 4097}` (plus `[LargeElem; 1]`,
//! `size = 2048 > 1 KiB`), with symbolic `Vec` lengths/capacities up to
//! `MAX_ALLOCATION_BYTES`.
//!
//! ## Polymorphic VeriFast 26.10 Proofs
//! All seven polymorphic user-callback / arbitrary-`Drop` targets
//! (`Vec::extend_desugared`, both `default` and `TrivialClone` specializations
//! of `SpecExtendWith::spec_extend_with` with `SetLenOnDrop`, `Vec::retain_mut`,
//! `Vec::dedup_by` / `dedup_tail`, `Vec::truncate`, `Vec::clear`, and
//! `<Vec<T, A> as Drop>::drop`) are verified unboundedly for arbitrary generic
//! `T`, arbitrary `Iterator` / stateful `FnMut`, arbitrary `Drop`, and arbitrary
//! `A: Allocator` in `verifast-proofs/alloc/vec/mod.rs/`.
//!
//! ## Bounded Stub-Refinement Evidence
//! `mod stub_refinement` at the end of this file validates each verification stub
//! against the real standard-library code on small lengths (zero `#[kani::unwind]`);
//! those harnesses are explicitly excluded from the unbounded challenge count.

use core::alloc::{AllocError, Allocator, Layout};
use core::clone::TrivialClone;
use core::mem::{self, MaybeUninit, SizedTypeProperties};
use core::num::NonZero;
use core::ops::{Bound, Deref, DerefMut};
use core::ptr::NonNull;
use core::{iter, kani, ptr, slice};

use super::{ExtendFromWithinSpec, SetLenOnDrop};
use crate::alloc::Global;
use crate::boxed::Box;
use crate::vec::Vec;

/// Largest object CBMC can represent under `--object-bits 12`.
const MAX_ALLOCATION_BYTES: usize = (1 << 51) - 1;

/// Cover witnesses cap buffer capacity (and total bytes) so CBMC does not
/// exhaust memory while formatting witness traces (`kani#4905`); proofs
/// themselves remain completely unbounded.
const WITNESS_CAP: usize = (1 << 13) + 256;
const WITNESS_MAX_BYTES: usize = 1 << 18;

/// Over-aligned element: size and stride 16, alignment 16 (15 padding bytes).
#[repr(align(16))]
#[derive(Clone, Copy)]
pub struct OverAligned(pub u8);

// SAFETY: `OverAligned` is `Copy` with derived trivial `Clone`.
unsafe impl TrivialClone for OverAligned {}

/// Large element (`size_of == 2048 > 1024`, `align_of == 2048`): exercises the
/// third branch of `RawVecInner::min_non_zero_cap` (`MIN_NON_ZERO_CAP == 1`)
/// per issue #734 while keeping typed writes scalar (2047 padding bytes).
#[repr(align(2048))]
#[derive(Clone, Copy)]
pub struct LargeElem(pub u8);

// SAFETY: `LargeElem` is `Copy` with derived trivial `Clone`.
unsafe impl TrivialClone for LargeElem {}

/// Padded + niche multi-field element: size 8, align 4, 3 interior padding bytes
/// between `NonZero<u8>` (offset 0) and `u32` (offset 4).
#[repr(C)]
#[derive(Clone, Copy)]
pub struct PaddedNiche(pub NonZero<u8>, pub u32);

// SAFETY: `PaddedNiche` is `Copy` with derived trivial `Clone`.
unsafe impl TrivialClone for PaddedNiche {}

/// Non-power-of-two sized element: size 3, alignment 1.
#[derive(Clone, Copy)]
pub struct NonPow2(pub [u8; 3]);

// SAFETY: `NonPow2` is `Copy` with derived trivial `Clone`.
unsafe impl TrivialClone for NonPow2 {}

/// Four-byte zero-padding element with four distinct tag-derived payload bytes
/// (`[b, b ^ 0x55, b + 1, !b]`), used to verify universal multi-byte payload
/// preservation (`byte_off ∈ 0..4`) across shifting `insert` / `remove`.
#[derive(Clone, Copy)]
pub struct MultiByte4(pub [u8; 4]);

// SAFETY: `MultiByte4` is `Copy` with derived trivial `Clone`.
unsafe impl TrivialClone for MultiByte4 {}

/// Over-aligned ZST: size 0, alignment 16.
#[repr(align(16))]
#[derive(Clone, Copy)]
pub struct AlignedZst;

// SAFETY: `AlignedZst` is a `Copy` ZST.
unsafe impl TrivialClone for AlignedZst {}

/// Number of `DropTracker` values dropped so far.
/// Non-zero sentinel avoids Kani's zero-byte static aliasing bug (`kani#5088`).
static mut DROPS: usize = 0x5A5A_5A5A_5A5A_5A5A;

/// Element with drop glue (non-`Copy`, non-`TrivialClone`) that counts drops.
pub struct DropTracker(pub u8);

impl Clone for DropTracker {
    fn clone(&self) -> Self {
        DropTracker(self.0)
    }
}

impl Drop for DropTracker {
    fn drop(&mut self) {
        unsafe { DROPS += 1 };
    }
}

fn reset_drops() {
    unsafe { DROPS = 0 };
}

fn drops() -> usize {
    unsafe { DROPS }
}

// ============================================================================
// Hardened panic-guard verification helpers (#758 bar)
// ============================================================================
//
// In local Kani 0.68.0 verification:
// - `kani::internal::set_panics_only_if(false)` (`kani_core/src/lib.rs:869`,
//   `codegen/assert.rs:150-169`) turns EVERY `PropertyClass::Panic` into a
//   verification failure (`not permitted by the contract`) until explicitly
//   re-enabled. All 6 ZST capacity-overflow harnesses therefore run as plain
//   `#[kani::proof]` (NOT `#[kani::should_panic]`): they disable panics before
//   calling the target, stub `crate::raw_vec::capacity_overflow` with
//   `expect_capacity_overflow` (which covers entry, re-enables panics, and
//   aborts), and end with `kani::assert(false, ...)`. This enforces in CI that
//   ONLY `raw_vec::capacity_overflow` can terminate execution — rejecting any
//   extra ordinary `panic!()` before the guard, any arithmetic overflow, any
//   UB, and any normal return.
// - For the remaining 9 private/inline guard harnesses (`swap_remove`, `insert`,
//   `remove`, `split_off`, `drain`, `extract_if`, `extend_from_within`,
//   `into_flattened`, `extend_trusted` `None` upper bound), the panic sites are
//   local/private helpers (`assert_failed`, `core::slice::index::slice_index_fail`,
//   `core::option::expect_failed`, inline `panic!("capacity overflow")`) and
//   `core::panicking::{panic, panic_fmt}` is intercepted by `GotocHook::Panic`
//   (`overrides/hooks.rs:464-467`), while `#[kani::should_panic]` accepts
//   `no_args` (`kani_macros/src/lib.rs:703`). Under local Kani 0.68.0 verification
//   (`kani-driver/src/call_cbmc.rs:693-696`), `#[kani::should_panic]` succeeds
//   only when at least one check fails and EVERY failed check has
//   `property_class() == "panic"`, whereas `kani::assert(false, ...)` emits
//   `PropertyClass::Assertion` (`"assertion"`) and `intrinsics::ub_checks()`
//   lowers to `false` (`codegen/operand.rs:62`). Therefore those 9 harnesses:
//   1. Place `kani::assert(false, ...)` immediately after the target call so
//      every normal-return escape path FAILS CI verification.
//   2. Stub `core::panicking::panic_nounwind_fmt` and `panic_nounwind` to fail
//      via `kani::assert(false, ...)` against nounwind precondition panics.
//   3. Audit regular-output property logs to confirm only the exact guard fails
//      (disclosing that terse CI alone cannot reject an extra ordinary
//      `PropertyClass::Panic` injected before those 9 private/inline guards).

fn reject_ub_precondition_panic(_fmt: core::fmt::Arguments<'_>, _force_no_backtrace: bool) -> ! {
    kani::assert(false, "unexpected ub_checks/nounwind panic fired instead of expected guard");
    core::intrinsics::abort_immediate()
}

fn reject_nounwind_str_panic(_expr: &'static str) -> ! {
    kani::assert(false, "unexpected panic_nounwind fired instead of expected guard");
    core::intrinsics::abort_immediate()
}

fn expect_capacity_overflow() -> ! {
    kani::cover(true, "reached exact raw_vec::capacity_overflow guard");
    let _ = kani::internal::set_panics_only_if(true);
    core::intrinsics::abort_immediate()
}

/// Number of `DropAlloc` instances dropped so far.
static mut ALLOC_DROPS: usize = 0x5A5A_5A5A_5A5A_5A5B;

/// Constructs `NonZero<u8>` directly via `#[repr(transparent)]` layout without
/// calling `NonZero::new` (which transmutes `u8 -> Option<NonZero<u8>>` and
/// triggers a false enum-niche layout warning under `-Z uninit-checks`).
fn nonzero_u8(b: u8) -> NonZero<u8> {
    // SAFETY: Callers pass `b != 0` and `NonZero<u8>` is `#[repr(transparent)]`.
    unsafe { mem::transmute::<u8, NonZero<u8>>(b) }
}

/// Non-ZST allocator with a niche (`NonZero<u8>`) and drop glue, delegating to `Global`.
pub struct DropAlloc(pub NonZero<u8>);

impl Drop for DropAlloc {
    fn drop(&mut self) {
        unsafe { ALLOC_DROPS += 1 };
    }
}

unsafe impl Allocator for DropAlloc {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        Global.allocate(layout)
    }

    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        unsafe { Global.deallocate(ptr, layout) }
    }
}

/// Custom allocator that legally returns a block with `extra` trailing bytes
/// beyond the requested layout (`Allocator::allocate` explicitly permits excess
/// capacity). Records the exact underlying `(ptr, requested_size, actual_layout)`
/// so `deallocate` upholds Rust's fitting-layout contract for *every* legal
/// caller-supplied size (`requested_size <= layout.size() <= actual_layout.size()`),
/// asserting fitting bounds before forwarding `actual_layout` to `Global`.
pub struct OverAlloc {
    pub extra: usize,
    allocated: core::cell::Cell<Option<(NonNull<u8>, usize, Layout)>>,
}

impl OverAlloc {
    fn new(extra: usize) -> Self {
        Self { extra, allocated: core::cell::Cell::new(None) }
    }
}

unsafe impl Allocator for OverAlloc {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout.size() == 0 {
            return Global.allocate(layout);
        }
        if self.allocated.get().is_some() {
            return Err(AllocError);
        }
        let total = layout.size().checked_add(self.extra).ok_or(AllocError)?;
        let actual = Layout::from_size_align(total, layout.align()).map_err(|_| AllocError)?;
        let slice = Global.allocate(actual)?;
        self.allocated.set(Some((slice.cast::<u8>(), layout.size(), actual)));
        Ok(slice)
    }

    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        if layout.size() == 0 {
            return;
        }
        let Some((orig_ptr, req_size, actual)) = self.allocated.take() else {
            panic!("OverAlloc::deallocate called without live allocation");
        };
        assert!(ptr == orig_ptr, "deallocate ptr must match allocated base");
        assert!(layout.align() == actual.align(), "deallocate align must match allocation");
        assert!(
            req_size <= layout.size() && layout.size() <= actual.size(),
            "deallocate layout must fit the allocated block"
        );
        // SAFETY: `orig_ptr` and `actual` are the exact allocation handed out by `Global`.
        unsafe { Global.deallocate(orig_ptr, actual) };
    }
}

/// Custom arena allocator that returns an aligned sub-block at a caller-chosen
/// non-zero byte offset inside a larger backing allocation. Never unwinds from
/// `allocate` (returns `Err(AllocError)` on an unsupported second live block or
/// unaligned offset), verifying that `Vec::from_parts_in` accepts legal arena
/// blocks whose preceding byte belongs to the same backing object.
pub struct ArenaAlloc {
    pub offset: usize,
    pub tail_slack: usize,
    allocated: core::cell::Cell<Option<(NonNull<u8>, NonNull<u8>, usize, Layout)>>,
}

impl ArenaAlloc {
    fn new(offset: usize, tail_slack: usize) -> Self {
        Self { offset, tail_slack, allocated: core::cell::Cell::new(None) }
    }
}

unsafe impl Allocator for ArenaAlloc {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout.size() == 0 {
            return Global.allocate(layout);
        }
        if self.allocated.get().is_some() || !self.offset.is_multiple_of(layout.align()) {
            return Err(AllocError);
        }
        let total = self
            .offset
            .checked_add(layout.size())
            .and_then(|s| s.checked_add(self.tail_slack))
            .ok_or(AllocError)?;
        let backing_layout =
            Layout::from_size_align(total, layout.align()).map_err(|_| AllocError)?;
        let backing = Global.allocate(backing_layout)?.cast::<u8>();
        // SAFETY: `self.offset <= total` and `self.offset` is a multiple of `layout.align()`.
        let sub_ptr = unsafe { NonNull::new_unchecked(backing.as_ptr().add(self.offset)) };
        self.allocated.set(Some((backing, sub_ptr, layout.size(), backing_layout)));
        Ok(NonNull::slice_from_raw_parts(sub_ptr, layout.size() + self.tail_slack))
    }

    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        if layout.size() == 0 {
            return;
        }
        let Some((backing, sub_ptr, req_size, backing_layout)) = self.allocated.take() else {
            panic!("ArenaAlloc::deallocate called without live allocation");
        };
        assert!(ptr == sub_ptr, "deallocate ptr must match arena sub-block base");
        assert!(layout.align() == backing_layout.align(), "deallocate align must match arena");
        assert!(
            req_size <= layout.size() && layout.size() <= req_size + self.tail_slack,
            "deallocate layout must fit the arena sub-block"
        );
        // SAFETY: `backing` and `backing_layout` are the exact allocation handed out by `Global`.
        unsafe { Global.deallocate(backing, backing_layout) };
    }
}

fn reset_alloc_drops() {
    unsafe { ALLOC_DROPS = 0 };
}

fn alloc_drops() -> usize {
    unsafe { ALLOC_DROPS }
}

/// Uniform typed element construction and observation across all representative
/// types. Every non-ZST type defines a valid `bulk_init_byte(fill)` so 100% of
/// `0..cap` (hence every slot in `0..len` for arbitrary symbolic `len`) holds a
/// valid Rust `T` value before `Vec` construction; padded types then overwrite
/// witness slots via typed `ptr::write` so fresh uninitialized padding bytes
/// remain exercised at witness positions.
trait Elem: Sized {
    /// True for element types containing padding bytes (`OverAligned`,
    /// `LargeElem`, `PaddedNiche`, `(char, u8)`).
    const HAS_PADDING: bool = false;
    /// Byte value whose repetition across `size_of::<T>()` bytes forms a
    /// mathematically valid Rust `T` value:
    /// - `fill` (`1..=255`) for `u8`, `NonZero<u8>`, `DropTracker`, `NonPow2`,
    ///   `OverAligned`, `LargeElem`, and `PaddedNiche` (yielding
    ///   `T::from_tag(fill)`).
    /// - `0u8` for `(char, u8)` (yielding `('\0', 0u8)`, a valid `char` + `u8`).
    fn bulk_init_byte(fill: u8) -> u8 {
        fill
    }
    fn from_tag(b: u8) -> Self;
    fn tag(&self) -> u8;
    /// Writes `Self::from_tag(tag)` into an already-bulk-initialized slot.
    /// For `LargeElem` (`size == 2048`), writes the scalar payload byte directly
    /// so harness setup does not trigger CBMC's `O(N^2)` 2048-byte array-update
    /// explosion while shipped `Vec` code still executes full 2048-byte ops.
    unsafe fn write_witness(dst: *mut Self, tag: u8) {
        unsafe { ptr::write(dst, Self::from_tag(tag)) };
    }
    /// Updates an initialized witness element through `&mut Self`.
    fn set_tag(&mut self, tag: u8) {
        *self = Self::from_tag(tag);
    }
    /// Poisons a spare slot with uninitialized bytes before publication.
    unsafe fn poison_spare(dst: *mut Self) {
        unsafe { *dst.cast::<MaybeUninit<Self>>() = MaybeUninit::uninit() };
    }
    fn when_non_zst(f: impl FnOnce()) {
        f();
    }
    fn when_zst(_f: impl FnOnce()) {}
    fn when_needs_drop(_f: impl FnOnce()) {}
    /// Invokes `f` for types `<= 1024` bytes (skipped for `LargeElem` `2048` B
    /// where post-write byte-array read-back triggers CBMC's `O(2048^2)`
    /// `byte_update` conversion blowup, preventing unreachable dead covers).
    fn when_readable(f: impl FnOnce()) {
        f();
    }
    /// Runs `f` only on zero-padding multi-byte types (`MultiByte4`) so 1-byte and
    /// padded types do not emit unreachable multi-byte `kani::cover` properties.
    fn when_multibyte(_f: impl FnOnce()) {}
}

trait PayloadCheckMode {
    const FORCE_LARGE: bool;
    fn check<T: Elem>(f: impl FnOnce());
}

struct DefaultPayloadCheck;
impl PayloadCheckMode for DefaultPayloadCheck {
    const FORCE_LARGE: bool = false;
    fn check<T: Elem>(f: impl FnOnce()) {
        T::when_readable(f);
    }
}

struct ForcePayloadCheck;
impl PayloadCheckMode for ForcePayloadCheck {
    const FORCE_LARGE: bool = true;
    fn check<T: Elem>(f: impl FnOnce()) {
        f();
    }
}

impl Elem for u8 {
    fn from_tag(b: u8) -> Self {
        b
    }
    fn tag(&self) -> u8 {
        *self
    }
}

impl Elem for OverAligned {
    const HAS_PADDING: bool = true;
    fn from_tag(b: u8) -> Self {
        OverAligned(b)
    }
    fn tag(&self) -> u8 {
        self.0
    }
    unsafe fn write_witness(dst: *mut Self, tag: u8) {
        // SAFETY: callers bulk-initialize `0..cap` with `__CPROVER_array_set`
        // before calling `write_witness`; writing field 0 preserves a valid
        // `OverAligned(tag)` without 15 symbolic padding byte-updates in setup.
        unsafe { ptr::write(&raw mut (*dst).0, tag) };
    }
    fn set_tag(&mut self, tag: u8) {
        self.0 = tag;
    }
    unsafe fn poison_spare(dst: *mut Self) {
        unsafe { *(&raw mut (*dst).0).cast::<MaybeUninit<u8>>() = MaybeUninit::uninit() };
    }
}

impl Elem for LargeElem {
    const HAS_PADDING: bool = true;
    fn from_tag(b: u8) -> Self {
        LargeElem(b)
    }
    fn tag(&self) -> u8 {
        self.0
    }
    unsafe fn write_witness(dst: *mut Self, tag: u8) {
        // SAFETY: callers bulk-initialize `0..cap` with `__CPROVER_array_set`
        // before calling `write_witness`; writing field 0 preserves a valid
        // `LargeElem(tag)` without a 2048-byte setup `byte_update`.
        unsafe { ptr::write(&raw mut (*dst).0, tag) };
    }
    fn set_tag(&mut self, tag: u8) {
        self.0 = tag;
    }
    unsafe fn poison_spare(dst: *mut Self) {
        unsafe { *(&raw mut (*dst).0).cast::<MaybeUninit<u8>>() = MaybeUninit::uninit() };
    }
    fn when_readable(_f: impl FnOnce()) {}
}

impl Elem for PaddedNiche {
    const HAS_PADDING: bool = true;
    fn from_tag(b: u8) -> Self {
        PaddedNiche(nonzero_u8(b), u32::from_ne_bytes([b; 4]))
    }
    fn tag(&self) -> u8 {
        self.0.get()
    }
}

impl Elem for (char, u8) {
    const HAS_PADDING: bool = true;
    fn bulk_init_byte(_fill: u8) -> u8 {
        0
    }
    fn from_tag(b: u8) -> Self {
        (char::from(b), b)
    }
    fn tag(&self) -> u8 {
        self.1
    }
}

impl Elem for NonPow2 {
    fn from_tag(b: u8) -> Self {
        NonPow2([b; 3])
    }
    fn tag(&self) -> u8 {
        self.0[0]
    }
}

impl Elem for MultiByte4 {
    fn from_tag(b: u8) -> Self {
        MultiByte4([b, b ^ 0x55, b.wrapping_add(1), !b])
    }
    fn tag(&self) -> u8 {
        self.0[0]
    }
    fn when_multibyte(f: impl FnOnce()) {
        f();
    }
}

impl Elem for () {
    fn from_tag(_b: u8) -> Self {}
    fn tag(&self) -> u8 {
        0
    }
    fn when_non_zst(_f: impl FnOnce()) {}
    fn when_zst(f: impl FnOnce()) {
        f();
    }
}

impl Elem for AlignedZst {
    fn from_tag(_b: u8) -> Self {
        AlignedZst
    }
    fn tag(&self) -> u8 {
        0
    }
    fn when_non_zst(_f: impl FnOnce()) {}
    fn when_zst(f: impl FnOnce()) {
        f();
    }
}

impl Elem for DropTracker {
    fn from_tag(b: u8) -> Self {
        DropTracker(b)
    }
    fn tag(&self) -> u8 {
        self.0
    }
    fn when_needs_drop(f: impl FnOnce()) {
        f();
    }
}

impl Elem for NonZero<u8> {
    fn from_tag(b: u8) -> Self {
        nonzero_u8(b)
    }
    fn tag(&self) -> u8 {
        self.get()
    }
}

/// A nonzero byte tag valid for all representative types (including `NonZero<u8>`).
fn any_tag() -> u8 {
    kani::any_where(|&b: &u8| b != 0)
}

/// A symbolic value in `0..=max`, biased toward small witnesses under CaDiCaL.
fn down_from(max: usize) -> usize {
    let x: usize = kani::any_where(|&x: &usize| x <= max);
    max - x
}

/// A symbolic value in `0..=max`, biased toward small witnesses under MiniSat
/// (avoids `kani#4905` 2^51-byte witness blowups when MiniSat defaults bits to 0).
fn any_up_to(max: usize) -> usize {
    kani::any_where(|&x: &usize| x <= max)
}

fn pick_bound<const UP: bool>(max: usize) -> usize {
    if UP { any_up_to(max) } else { down_from(max) }
}

/// Returns `true` iff a `Vec<T>` amortized growth by `additional` elements
/// stays within CBMC's `MAX_ALLOCATION_BYTES` object-size limit (and does not
/// overflow `usize` for ZSTs, which is covered separately by the exact-site ZST
/// capacity-overflow proofs). In-place operations (`additional <= old_cap - old_len`)
/// are permitted across the full `0..=MAX_ALLOCATION_BYTES / size_of::<T>()` range.
fn fits_cbmc_growth<T>(old_len: usize, old_cap: usize, additional: usize) -> bool {
    if T::IS_ZST {
        old_len.checked_add(additional).is_some()
    } else if additional <= old_cap - old_len {
        true
    } else {
        let max_cap = MAX_ALLOCATION_BYTES / mem::size_of::<T>();
        old_cap <= max_cap / 2 && old_len.checked_add(additional).is_some_and(|sum| sum <= max_cap)
    }
}

/// Byte-capped cover witness guard (`<= WITNESS_CAP` elements and
/// `<= 16` elements for `LargeElem` > 1 KiB) so witness traces stay tiny.
fn witness_ok<T>(cap: usize) -> bool {
    if T::IS_ZST {
        true
    } else if mem::size_of::<T>() > 1024 {
        cap <= 16
    } else {
        cap <= WITNESS_CAP && cap.saturating_mul(mem::size_of::<T>()) <= WITNESS_MAX_BYTES
    }
}

/// Expected `RawVecInner::MIN_NON_ZERO_CAP` threshold (`#734` counterexample):
/// `8` for 1-byte types, `4` for `1 < size <= 1024`, and `1` for `size > 1024`.
const fn expected_min_non_zero_cap<T>() -> usize {
    if mem::size_of::<T>() == 1 {
        8
    } else if mem::size_of::<T>() <= 1024 {
        4
    } else {
        1
    }
}

/// Deep-position cover threshold: `4096` for regular types, `4` for `LargeElem`
/// (> 1 KiB) so witness traces fit comfortably within 32 KiB.
fn deep_min<T>() -> usize {
    if mem::size_of::<T>() > 1024 { 4 } else { 4096 }
}

/// Live 16-byte-aligned static anchor providing a provenance-bearing,
/// non-canonical aligned pointer for ZST and zero-capacity `Vec` harnesses.
#[repr(align(16))]
struct ZstAnchor([u8; 16]);

static ZST_ANCHOR: ZstAnchor = ZstAnchor([0xAA; 16]);

/// Returns an arbitrary aligned non-null pointer permitted for ZSTs and
/// zero-capacity `Vec`s: exercises provenance-bearing live pointers
/// (`&raw const ZST_ANCHOR`), canonical `NonNull::dangling()`, and arbitrary
/// non-canonical aligned addresses (`without_provenance_mut`).
fn any_aligned_non_null_ptr<T>() -> NonNull<T> {
    if mem::align_of::<T>() <= 16 && kani::any() {
        // SAFETY: `&raw const ZST_ANCHOR` is non-null, 16-byte aligned, and `'static`.
        unsafe { NonNull::new_unchecked((&raw const ZST_ANCHOR) as *mut T) }
    } else {
        let addr: usize =
            kani::any_where(|&a: &usize| a != 0 && a.is_multiple_of(mem::align_of::<T>()));
        // SAFETY: `addr != 0` and aligned to `align_of::<T>()`; ZST and zero-capacity
        // pointers are never dereferenced.
        unsafe { NonNull::new_unchecked(ptr::without_provenance_mut(addr)) }
    }
}

fn any_zst_ptr<T>() -> NonNull<T> {
    assert!(T::IS_ZST);
    any_aligned_non_null_ptr::<T>()
}

fn allocate_vec_buffer_mode<T: Elem, A: Allocator, const NON_CANONICAL_ZERO: bool>(
    cap: usize,
    fill_byte: u8,
    alloc: &A,
) -> NonNull<T> {
    if T::IS_ZST {
        any_zst_ptr::<T>()
    } else if cap == 0 {
        if NON_CANONICAL_ZERO { any_aligned_non_null_ptr::<T>() } else { NonNull::dangling() }
    } else {
        unsafe extern "C" {
            fn __CPROVER_array_set(dst: *mut u8, value: u8);
        }
        let layout = Layout::array::<T>(cap).unwrap();
        let raw = alloc.allocate(layout).expect("allocation failed").cast::<u8>();
        // SAFETY: `raw` is the base of a live allocation of `cap * size_of::<T>()`
        // bytes and repeating `fill_byte` (`T::bulk_init_byte(fill)`) forms a valid
        // Rust `T` value at every slot in `0..cap` (padding bytes are legally
        // initialized). Initializing on `*mut u8` before casting to `NonNull<T>`
        // also avoids an extra `*mut T -> *mut u8` mutable cast under
        // `-Z valid-value-checks`.
        unsafe { __CPROVER_array_set(raw.as_ptr(), fill_byte) };
        raw.cast::<T>()
    }
}

fn allocate_vec_buffer<T: Elem, A: Allocator>(cap: usize, fill_byte: u8, alloc: &A) -> NonNull<T> {
    allocate_vec_buffer_mode::<T, A, false>(cap, fill_byte, alloc)
}

/// Allocates raw parts `(ptr, len, cap, k, j)` via `alloc` without calling
/// `Vec::from_*`. Initializes 100% of `0..cap` (hence every slot in `0..len`
/// for arbitrary symbolic `len`) with `T::bulk_init_byte(fill)` via
/// `__CPROVER_array_set` so every element satisfies Rust's type-validity
/// invariant before `Vec` construction; then writes typed witness values at
/// arbitrary symbolic indices `k < len` (`marker`) and `j < len, j != k`
/// (`fill`), refreshing uninitialized padding bytes on padded types at witness
/// positions.
fn alloc_raw_parts_in_mode<
    T: Elem,
    A: Allocator,
    const UP: bool,
    const NON_CANONICAL_ZERO: bool,
>(
    max_bytes: usize,
    fill: u8,
    marker: u8,
    alloc: &A,
) -> (NonNull<T>, usize, usize, usize, usize) {
    let cap: usize =
        if T::IS_ZST { kani::any() } else { pick_bound::<UP>(max_bytes / mem::size_of::<T>()) };
    let len: usize = pick_bound::<UP>(cap);
    let ptr =
        allocate_vec_buffer_mode::<T, A, NON_CANONICAL_ZERO>(cap, T::bulk_init_byte(fill), alloc);
    let k: usize = kani::any_where(|&k: &usize| k < len || (len == 0 && k == 0));
    let j: usize = kani::any();
    if !T::IS_ZST && len > 0 {
        if j < len && j != k {
            unsafe { T::write_witness(ptr.as_ptr().add(j), fill) };
        }
        unsafe { T::write_witness(ptr.as_ptr().add(k), marker) };
    }
    (ptr, len, cap, k, j)
}

fn alloc_raw_parts_in<T: Elem, A: Allocator>(
    max_bytes: usize,
    fill: u8,
    marker: u8,
    alloc: &A,
) -> (NonNull<T>, usize, usize, usize, usize) {
    alloc_raw_parts_in_mode::<T, A, false, true>(max_bytes, fill, marker, alloc)
}

fn alloc_raw_parts_in_up<T: Elem, A: Allocator>(
    max_bytes: usize,
    fill: u8,
    marker: u8,
    alloc: &A,
) -> (NonNull<T>, usize, usize, usize, usize) {
    alloc_raw_parts_in_mode::<T, A, true, false>(max_bytes, fill, marker, alloc)
}

/// Builds a `Vec<T, A>` with symbolic capacity (at most `max_bytes` bytes) and
/// symbolic length `len <= cap`, writing typed values at arbitrary symbolic
/// indices `k < len` (`marker`) and `j < len, j != k` (`fill`). Constructed via
/// `alloc_raw_parts_in` + `Vec::from_parts_in` to avoid `RawVec::try_allocate_in`
/// overhead and `Vec::set_len` calls during harness setup.
fn any_vec_in_mode<T: Elem, A: Allocator, const UP: bool>(
    max_bytes: usize,
    fill: u8,
    marker: u8,
    alloc: A,
) -> (Vec<T, A>, usize, usize) {
    let (ptr, len, cap, k, j) =
        alloc_raw_parts_in_mode::<T, A, UP, false>(max_bytes, fill, marker, &alloc);
    let v = unsafe { Vec::from_parts_in(ptr, len, cap, alloc) };
    (v, k, j)
}

fn any_vec_in<T: Elem, A: Allocator>(
    max_bytes: usize,
    fill: u8,
    marker: u8,
    alloc: A,
) -> (Vec<T, A>, usize, usize) {
    any_vec_in_mode::<T, A, false>(max_bytes, fill, marker, alloc)
}

fn any_vec_in_up<T: Elem, A: Allocator>(
    max_bytes: usize,
    fill: u8,
    marker: u8,
    alloc: A,
) -> (Vec<T, A>, usize, usize) {
    any_vec_in_mode::<T, A, true>(max_bytes, fill, marker, alloc)
}

/// Checks typed element contents at arbitrary symbolic indices `k` (`marker`)
/// and `j` (`fill`), plus deep-position cover. Guards are hoisted into
/// unconditional assertions so CBMC reachability traces can pick `len == 0`
/// without constructing huge witness arrays (`kani#4905`).
fn check_elements<T: Elem>(
    ptr: *const T,
    len: usize,
    k: usize,
    j: usize,
    fill: u8,
    marker: u8,
    small: bool,
) {
    let k_ok = T::IS_ZST || len == 0 || unsafe { (&*ptr.add(k)).tag() } == marker;
    assert!(k_ok);
    let j_ok =
        T::IS_ZST || len == 0 || !(j < len && j != k) || unsafe { (&*ptr.add(j)).tag() } == fill;
    assert!(j_ok);
    kani::cover(
        small && len > 0 && j < len && j != k && j > deep_min::<T>(),
        "deep element checked",
    );
}

/// Covers standard `Vec` capacity/length regimes for raw parts (`cap == 0`
/// is reachable for both sized types and ZSTs).
fn cover_parts_regimes<T>(len: usize, cap: usize, small: bool) {
    kani::cover(small && cap == 0, "zero capacity");
    kani::cover(small && len == 0 && cap > 0, "empty with nonzero capacity");
    kani::cover(small && len > 0 && len < cap, "partially filled");
    kani::cover(small && len == cap && cap > 0, "full buffer");
    kani::cover(small && len > deep_min::<T>(), "deep length > 4096");
}

/// Covers `Vec` regimes for an already-constructed `Vec<T, A>` (where ZSTs
/// always have `capacity() == usize::MAX`).
fn cover_vec_regimes<T>(len: usize, cap: usize, small: bool) {
    kani::cover(
        small && if T::IS_ZST { len == usize::MAX } else { cap == 0 },
        "zero capacity (or ZST max length)",
    );
    kani::cover(small && len == 0 && cap > 0, "empty with nonzero capacity");
    kani::cover(small && len > 0 && len < cap, "partially filled");
    kani::cover(small && len == cap && cap > 0, "full buffer");
    kani::cover(small && len > deep_min::<T>(), "deep length > 4096");
}

/// Deallocates `v`'s backing buffer without running an unbounded element-drop
/// loop for `DropTracker` and without calling `Vec::set_len`.
fn release_vec_buffer<T, A: Allocator>(v: Vec<T, A>) {
    if mem::needs_drop::<T>() {
        let (ptr, _len, cap, alloc) = v.into_raw_parts_with_allocator();
        if !T::IS_ZST && cap > 0 {
            let layout = Layout::array::<T>(cap).unwrap();
            unsafe { alloc.deallocate(NonNull::new_unchecked(ptr).cast::<u8>(), layout) };
        }
    } else {
        drop(v);
    }
}

// ============================================================================
// 1. Vec::from_raw_parts
// ============================================================================

fn verify_from_raw_parts<T: Elem, const UP: bool>() {
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let (ptr, len, cap, k, j) =
        alloc_raw_parts_in_mode::<T, Global, UP, true>(MAX_ALLOCATION_BYTES, fill, marker, &Global);
    let small = witness_ok::<T>(cap);

    reset_drops();
    let v = unsafe { Vec::from_raw_parts(ptr.as_ptr(), len, cap) };

    assert!(drops() == 0);
    assert!(v.len() == len);
    assert!(v.capacity() == if T::IS_ZST { usize::MAX } else { cap });
    assert!(v.as_ptr() == ptr.as_ptr() as *const T);
    check_elements(v.as_ptr(), len, k, j, fill, marker, small);
    cover_parts_regimes::<T>(len, cap, small);
    T::when_zst(|| {
        kani::cover(
            ptr != NonNull::<T>::dangling(),
            "raw-parts constructor accepts non-canonical aligned ZST pointer",
        );
        kani::cover(
            ptr.as_ptr() == (&raw const ZST_ANCHOR) as *mut T,
            "raw-parts constructor accepts provenance-bearing aligned ZST pointer",
        );
    });
    T::when_non_zst(|| {
        kani::cover(
            small && cap == 0 && ptr != NonNull::<T>::dangling(),
            "raw-parts constructor accepts non-canonical zero-capacity pointer",
        );
    });

    release_vec_buffer(v);
}

#[kani::proof_for_contract(Vec::<u8>::from_raw_parts)]
fn check_from_raw_parts_u8() {
    verify_from_raw_parts::<u8, false>();
}

#[kani::proof_for_contract(Vec::<OverAligned>::from_raw_parts)]
fn check_from_raw_parts_overaligned() {
    verify_from_raw_parts::<OverAligned, false>();
}

#[kani::proof_for_contract(Vec::<()>::from_raw_parts)]
fn check_from_raw_parts_zst() {
    verify_from_raw_parts::<(), false>();
}

#[kani::proof_for_contract(Vec::<DropTracker>::from_raw_parts)]
fn check_from_raw_parts_drop_tracker() {
    verify_from_raw_parts::<DropTracker, false>();
}

#[kani::proof_for_contract(Vec::<NonZero<u8>>::from_raw_parts)]
fn check_from_raw_parts_nonzero() {
    verify_from_raw_parts::<NonZero<u8>, false>();
}

#[kani::proof_for_contract(Vec::<PaddedNiche>::from_raw_parts)]
#[kani::solver(minisat)]
fn check_from_raw_parts_padded_niche() {
    verify_from_raw_parts::<PaddedNiche, true>();
}

#[kani::proof_for_contract(Vec::<(char, u8)>::from_raw_parts)]
#[kani::solver(minisat)]
fn check_from_raw_parts_char_u8() {
    verify_from_raw_parts::<(char, u8), true>();
}

#[kani::proof_for_contract(Vec::<NonPow2>::from_raw_parts)]
#[kani::solver(minisat)]
fn check_from_raw_parts_nonpow2() {
    verify_from_raw_parts::<NonPow2, true>();
}

#[kani::proof_for_contract(Vec::<AlignedZst>::from_raw_parts)]
#[kani::solver(minisat)]
fn check_from_raw_parts_aligned_zst() {
    verify_from_raw_parts::<AlignedZst, true>();
}

#[kani::proof_for_contract(Vec::<LargeElem>::from_raw_parts)]
#[kani::solver(minisat)]
fn check_from_raw_parts_large() {
    verify_from_raw_parts::<LargeElem, true>();
}

// ============================================================================
// 2. Vec::from_parts (Challenge 23: Vec::from_nonnull)
// ============================================================================

fn verify_from_parts<T: Elem>() {
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let (ptr, len, cap, k, j) =
        alloc_raw_parts_in::<T, Global>(MAX_ALLOCATION_BYTES, fill, marker, &Global);
    let small = witness_ok::<T>(cap);

    reset_drops();
    let v = unsafe { Vec::from_parts(ptr, len, cap) };

    assert!(drops() == 0);
    assert!(v.len() == len);
    assert!(v.capacity() == if T::IS_ZST { usize::MAX } else { cap });
    assert!(v.as_ptr() == ptr.as_ptr() as *const T);
    check_elements(v.as_ptr(), len, k, j, fill, marker, small);
    cover_parts_regimes::<T>(len, cap, small);
    T::when_zst(|| {
        kani::cover(
            ptr != NonNull::<T>::dangling(),
            "raw-parts constructor accepts non-canonical aligned ZST pointer",
        );
        kani::cover(
            ptr.as_ptr() == (&raw const ZST_ANCHOR) as *mut T,
            "raw-parts constructor accepts provenance-bearing aligned ZST pointer",
        );
    });
    T::when_non_zst(|| {
        kani::cover(
            small && cap == 0 && ptr != NonNull::<T>::dangling(),
            "raw-parts constructor accepts non-canonical zero-capacity pointer",
        );
    });

    release_vec_buffer(v);
}

#[kani::proof_for_contract(Vec::<u8>::from_parts)]
fn check_from_parts_u8() {
    verify_from_parts::<u8>();
}

#[kani::proof_for_contract(Vec::<OverAligned>::from_parts)]
fn check_from_parts_overaligned() {
    verify_from_parts::<OverAligned>();
}

#[kani::proof_for_contract(Vec::<()>::from_parts)]
fn check_from_parts_zst() {
    verify_from_parts::<()>();
}

#[kani::proof_for_contract(Vec::<DropTracker>::from_parts)]
fn check_from_parts_drop_tracker() {
    verify_from_parts::<DropTracker>();
}

#[kani::proof_for_contract(Vec::<NonZero<u8>>::from_parts)]
fn check_from_parts_nonzero() {
    verify_from_parts::<NonZero<u8>>();
}

#[kani::proof_for_contract(Vec::<LargeElem>::from_parts)]
fn check_from_parts_large() {
    verify_from_parts::<LargeElem>();
}

// ============================================================================
// 3. Vec::from_parts_in (Challenge 23: Vec::from_nonnull_in)
// ============================================================================

fn verify_from_parts_in_global<T: Elem>() {
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let (ptr, len, cap, k, j) =
        alloc_raw_parts_in::<T, Global>(MAX_ALLOCATION_BYTES, fill, marker, &Global);
    let small = witness_ok::<T>(cap);

    reset_drops();
    let v = unsafe { Vec::from_parts_in(ptr, len, cap, Global) };

    assert!(drops() == 0);
    assert!(v.len() == len);
    assert!(v.capacity() == if T::IS_ZST { usize::MAX } else { cap });
    assert!(v.as_ptr() == ptr.as_ptr() as *const T);
    check_elements(v.as_ptr(), len, k, j, fill, marker, small);
    cover_parts_regimes::<T>(len, cap, small);
    T::when_zst(|| {
        kani::cover(
            ptr != NonNull::<T>::dangling(),
            "raw-parts constructor accepts non-canonical aligned ZST pointer",
        );
        kani::cover(
            ptr.as_ptr() == (&raw const ZST_ANCHOR) as *mut T,
            "raw-parts constructor accepts provenance-bearing aligned ZST pointer",
        );
    });
    T::when_non_zst(|| {
        kani::cover(
            small && cap == 0 && ptr != NonNull::<T>::dangling(),
            "raw-parts constructor accepts non-canonical zero-capacity pointer",
        );
    });

    release_vec_buffer(v);
}

#[kani::proof_for_contract(Vec::<u8, Global>::from_parts_in)]
fn check_from_parts_in_u8() {
    verify_from_parts_in_global::<u8>();
}

#[kani::proof_for_contract(Vec::<OverAligned, Global>::from_parts_in)]
fn check_from_parts_in_overaligned() {
    verify_from_parts_in_global::<OverAligned>();
}

#[kani::proof_for_contract(Vec::<(), Global>::from_parts_in)]
fn check_from_parts_in_zst() {
    verify_from_parts_in_global::<()>();
}

#[kani::proof_for_contract(Vec::<DropTracker, Global>::from_parts_in)]
fn check_from_parts_in_drop_tracker() {
    verify_from_parts_in_global::<DropTracker>();
}

#[kani::proof_for_contract(Vec::<NonZero<u8>, Global>::from_parts_in)]
fn check_from_parts_in_nonzero() {
    verify_from_parts_in_global::<NonZero<u8>>();
}

#[kani::proof_for_contract(Vec::<LargeElem, Global>::from_parts_in)]
fn check_from_parts_in_large() {
    verify_from_parts_in_global::<LargeElem>();
}

#[kani::proof_for_contract(Vec::<u8, DropAlloc>::from_parts_in)]
fn check_from_parts_in_drop_alloc() {
    let tag_val: NonZero<u8> = kani::any();
    let alloc = DropAlloc(tag_val);
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let (ptr, len, cap, k, j) =
        alloc_raw_parts_in::<u8, DropAlloc>(MAX_ALLOCATION_BYTES, fill, marker, &alloc);
    let small = witness_ok::<u8>(cap);

    reset_alloc_drops();
    let v = unsafe { Vec::from_parts_in(ptr, len, cap, alloc) };

    assert!(alloc_drops() == 0);
    assert!(v.allocator().0 == tag_val);
    assert!(v.len() == len);
    assert!(v.capacity() == cap);
    assert!(v.as_ptr() == ptr.as_ptr() as *const u8);
    check_elements(v.as_ptr(), len, k, j, fill, marker, small);
    kani::cover(small && len > 4096, "deep length > 4096 with stateful allocator");

    release_vec_buffer(v);
    assert!(alloc_drops() == 1);
}

fn verify_from_parts_in_overallocated<T: Elem>() {
    let elem_size = mem::size_of::<T>();
    let extra_elems: usize = any_up_to(8);
    let extra_rem: usize = any_up_to(elem_size - 1);
    let extra = extra_elems * elem_size + extra_rem;
    let max_extra = 9 * elem_size;
    let alloc = OverAlloc::new(extra);
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let req_cap = any_up_to((MAX_ALLOCATION_BYTES - max_extra) / elem_size);
    let ptr = allocate_vec_buffer::<T, OverAlloc>(req_cap, T::bulk_init_byte(fill), &alloc);
    let max_fitting_cap = if req_cap == 0 { 0 } else { req_cap + extra_elems };
    let used_cap: usize = kani::any_where(|&c: &usize| req_cap <= c && c <= max_fitting_cap);
    let len = any_up_to(used_cap);
    let k: usize = kani::any_where(|&k: &usize| k < len || (len == 0 && k == 0));
    let j: usize = kani::any();
    if len > 0 {
        if j < len && j != k {
            unsafe { T::write_witness(ptr.as_ptr().add(j), fill) };
        }
        unsafe { T::write_witness(ptr.as_ptr().add(k), marker) };
    }
    let small = witness_ok::<T>(used_cap);

    let v = unsafe { Vec::from_parts_in(ptr, len, used_cap, alloc) };

    assert!(v.len() == len);
    assert!(v.capacity() == used_cap);
    assert!(v.as_ptr() == ptr.as_ptr() as *const T);
    check_elements(v.as_ptr(), len, k, j, fill, marker, small);
    kani::cover(
        small && req_cap > 0 && used_cap == req_cap && extra > 0,
        "from_parts_in accepts legal over-allocated custom-allocator block",
    );
    kani::cover(
        small && req_cap > 0 && used_cap > req_cap,
        "from_parts_in accepts and deallocates larger fitting capacity",
    );
    kani::cover(
        small && req_cap > 0 && used_cap * elem_size < req_cap * elem_size + extra && len > 4096,
        "from_parts_in accepts deep over-allocated block with trailing slack",
    );

    release_vec_buffer(v);
}

#[kani::proof_for_contract(Vec::<u8, OverAlloc>::from_parts_in)]
#[kani::solver(minisat)]
fn check_from_parts_in_overallocated_u8() {
    verify_from_parts_in_overallocated::<u8>();
}

#[kani::proof_for_contract(Vec::<OverAligned, OverAlloc>::from_parts_in)]
#[kani::solver(minisat)]
fn check_from_parts_in_overallocated_overaligned() {
    verify_from_parts_in_overallocated::<OverAligned>();
}

fn verify_from_parts_in_arena_offset<T: Elem>() {
    let elem_size = mem::size_of::<T>();
    let elem_align = mem::align_of::<T>();
    let offset_units: usize = any_up_to(32);
    let offset = offset_units * elem_align;
    let tail_elems: usize = any_up_to(4);
    let tail_slack = tail_elems * elem_size;
    let max_overhead = 32 * elem_align + 4 * elem_size;
    let alloc = ArenaAlloc::new(offset, tail_slack);
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let req_cap = any_up_to((MAX_ALLOCATION_BYTES - max_overhead) / elem_size);
    let ptr = allocate_vec_buffer::<T, ArenaAlloc>(req_cap, T::bulk_init_byte(fill), &alloc);
    let len = any_up_to(req_cap);
    let k: usize = kani::any_where(|&k: &usize| k < len || (len == 0 && k == 0));
    let j: usize = kani::any();
    if len > 0 {
        if j < len && j != k {
            unsafe { T::write_witness(ptr.as_ptr().add(j), fill) };
        }
        unsafe { T::write_witness(ptr.as_ptr().add(k), marker) };
    }
    let small = witness_ok::<T>(req_cap);

    if req_cap > 0 {
        // Capacity extending past the backing arena must still be rejected.
        assert!(!super::vec_parts_valid(ptr.as_ptr(), 0, req_cap + tail_elems + 1));
    }

    let v = unsafe { Vec::from_parts_in(ptr, len, req_cap, alloc) };

    assert!(v.len() == len);
    assert!(v.capacity() == req_cap);
    assert!(v.as_ptr() == ptr.as_ptr() as *const T);
    check_elements(v.as_ptr(), len, k, j, fill, marker, small);
    kani::cover(
        small && offset == 16 && req_cap >= 16,
        "from_parts_in accepts aligned block at arena offset 16",
    );
    kani::cover(
        small && offset > 0 && len > 4096,
        "from_parts_in accepts deep vector at non-zero arena offset",
    );

    release_vec_buffer(v);
}

#[kani::proof_for_contract(Vec::<u8, ArenaAlloc>::from_parts_in)]
#[kani::solver(minisat)]
fn check_from_parts_in_arena_offset_u8() {
    verify_from_parts_in_arena_offset::<u8>();
}

#[kani::proof_for_contract(Vec::<OverAligned, ArenaAlloc>::from_parts_in)]
#[kani::solver(minisat)]
fn check_from_parts_in_arena_offset_overaligned() {
    verify_from_parts_in_arena_offset::<OverAligned>();
}

// ============================================================================
// 4. Vec::into_raw_parts_with_allocator (Challenge 23: Vec::into_raw_parts_with_alloc)
// ============================================================================

fn verify_into_raw_parts_with_allocator_global<T: Elem>() {
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let (v, k, j) = any_vec_in::<T, Global>(MAX_ALLOCATION_BYTES, fill, marker, Global);
    let expected_ptr = v.as_ptr();
    let expected_len = v.len();
    let expected_cap = v.capacity();
    let small = witness_ok::<T>(expected_cap);

    reset_drops();
    let (ptr, len, cap, alloc) = v.into_raw_parts_with_allocator();

    assert!(drops() == 0);
    assert!(ptr as *const T == expected_ptr);
    assert!(len == expected_len);
    assert!(cap == expected_cap);
    check_elements(ptr as *const T, len, k, j, fill, marker, small);
    cover_vec_regimes::<T>(len, cap, small);

    if !T::IS_ZST && cap > 0 {
        let layout = Layout::array::<T>(cap).unwrap();
        unsafe { alloc.deallocate(NonNull::new_unchecked(ptr).cast::<u8>(), layout) };
    }
}

#[kani::proof]
fn check_into_raw_parts_with_allocator_u8() {
    verify_into_raw_parts_with_allocator_global::<u8>();
}

#[kani::proof]
fn check_into_raw_parts_with_allocator_overaligned() {
    verify_into_raw_parts_with_allocator_global::<OverAligned>();
}

#[kani::proof]
fn check_into_raw_parts_with_allocator_zst() {
    verify_into_raw_parts_with_allocator_global::<()>();
}

#[kani::proof]
fn check_into_raw_parts_with_allocator_drop_tracker() {
    verify_into_raw_parts_with_allocator_global::<DropTracker>();
}

#[kani::proof]
fn check_into_raw_parts_with_allocator_nonzero() {
    verify_into_raw_parts_with_allocator_global::<NonZero<u8>>();
}

#[kani::proof]
fn check_into_raw_parts_with_allocator_large() {
    verify_into_raw_parts_with_allocator_global::<LargeElem>();
}

#[kani::proof]
fn check_into_raw_parts_with_allocator_drop_alloc() {
    let tag_val: NonZero<u8> = kani::any();
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let (v, k, j) =
        any_vec_in::<u8, DropAlloc>(MAX_ALLOCATION_BYTES, fill, marker, DropAlloc(tag_val));
    let expected_ptr = v.as_ptr();
    let expected_len = v.len();
    let expected_cap = v.capacity();
    let small = witness_ok::<u8>(expected_cap);

    reset_alloc_drops();
    let (ptr, len, cap, alloc) = v.into_raw_parts_with_allocator();

    assert!(alloc_drops() == 0);
    assert!(alloc.0 == tag_val);
    assert!(ptr as *const u8 == expected_ptr);
    assert!(len == expected_len);
    assert!(cap == expected_cap);
    check_elements(ptr as *const u8, len, k, j, fill, marker, small);
    kani::cover(small && len > 4096, "deep length > 4096 with stateful allocator");

    if cap > 0 {
        let layout = Layout::array::<u8>(cap).unwrap();
        unsafe { alloc.deallocate(NonNull::new_unchecked(ptr).cast::<u8>(), layout) };
    }
    drop(alloc);
    assert!(alloc_drops() == 1);
}

// ============================================================================
// 5. Vec::set_len
// ============================================================================

fn verify_set_len<T: Elem>() {
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let cap: usize =
        if T::IS_ZST { kani::any() } else { down_from(MAX_ALLOCATION_BYTES / mem::size_of::<T>()) };
    let old_len: usize = down_from(cap);
    // Allocate and initialize 100% of `0..cap` BEFORE constructing `Vec` via `from_parts`.
    let ptr: NonNull<T> = allocate_vec_buffer::<T, Global>(cap, T::bulk_init_byte(fill), &Global);
    let actual_cap = if T::IS_ZST { usize::MAX } else { cap };
    let new_len: usize = down_from(actual_cap);
    let k: usize = kani::any_where(|&k: &usize| k < new_len || (new_len == 0 && k == 0));
    let j: usize = kani::any();
    if !T::IS_ZST && new_len > 0 {
        if j < new_len && j != k {
            unsafe { T::write_witness(ptr.as_ptr().add(j), fill) };
        }
        unsafe { T::write_witness(ptr.as_ptr().add(k), marker) };
    }
    // Construct Vec without calling `set_len`.
    let mut v = unsafe { Vec::from_parts(ptr, old_len, cap) };
    assert!(v.capacity() == actual_cap);
    let small = witness_ok::<T>(actual_cap);
    let old_ptr = v.as_ptr();

    reset_drops();
    unsafe { v.set_len(new_len) };

    assert!(drops() == 0);
    assert!(v.len() == new_len);
    assert!(v.capacity() == actual_cap);
    assert!(v.as_ptr() == old_ptr);
    check_elements(v.as_ptr(), new_len, k, j, fill, marker, small);

    kani::cover(small && new_len == 0, "set_len to zero");
    kani::cover(small && new_len < old_len, "set_len shrinks length");
    kani::cover(small && new_len == old_len && old_len > 0, "set_len unchanged nonzero");
    kani::cover(small && new_len > old_len, "set_len grows into initialized spare capacity");
    kani::cover(small && new_len == actual_cap && actual_cap > 0, "set_len fills full capacity");
    kani::cover(small && new_len > deep_min::<T>(), "set_len deep length");

    release_vec_buffer(v);
}

#[kani::proof_for_contract(Vec::<u8, Global>::set_len)]
fn check_set_len_u8() {
    verify_set_len::<u8>();
}

#[kani::proof_for_contract(Vec::<OverAligned, Global>::set_len)]
fn check_set_len_overaligned() {
    verify_set_len::<OverAligned>();
}

#[kani::proof_for_contract(Vec::<(), Global>::set_len)]
fn check_set_len_zst() {
    verify_set_len::<()>();
}

#[kani::proof_for_contract(Vec::<DropTracker, Global>::set_len)]
fn check_set_len_drop_tracker() {
    verify_set_len::<DropTracker>();
}

#[kani::proof_for_contract(Vec::<NonZero<u8>, Global>::set_len)]
fn check_set_len_nonzero() {
    verify_set_len::<NonZero<u8>>();
}

#[kani::proof_for_contract(Vec::<LargeElem, Global>::set_len)]
fn check_set_len_large() {
    verify_set_len::<LargeElem>();
}

// ============================================================================
// 6. Vec::deref
// ============================================================================

fn verify_deref<T: Elem>() {
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let (v, k, j) = any_vec_in::<T, Global>(MAX_ALLOCATION_BYTES, fill, marker, Global);
    let expected_ptr = v.as_ptr();
    let expected_len = v.len();
    let expected_cap = v.capacity();
    let small = witness_ok::<T>(expected_cap);

    reset_drops();
    let slice: &[T] = Deref::deref(&v);

    assert!(drops() == 0);
    assert!(slice.len() == expected_len);
    assert!(slice.as_ptr() == expected_ptr);
    if expected_len > 0 {
        if !T::IS_ZST {
            assert!(slice[k].tag() == marker);
        }
        if j < expected_len && j != k {
            if !T::IS_ZST {
                assert!(slice[j].tag() == fill);
            }
            kani::cover(small && j > deep_min::<T>(), "deep slice index deref");
        }
    }
    cover_vec_regimes::<T>(expected_len, expected_cap, small);

    release_vec_buffer(v);
}

#[kani::proof]
fn check_deref_u8() {
    verify_deref::<u8>();
}

#[kani::proof]
fn check_deref_overaligned() {
    verify_deref::<OverAligned>();
}

#[kani::proof]
fn check_deref_zst() {
    verify_deref::<()>();
}

#[kani::proof]
fn check_deref_drop_tracker() {
    verify_deref::<DropTracker>();
}

#[kani::proof]
fn check_deref_nonzero() {
    verify_deref::<NonZero<u8>>();
}

#[kani::proof]
fn check_deref_large() {
    verify_deref::<LargeElem>();
}

// ============================================================================
// 7. Vec::deref_mut
// ============================================================================

fn verify_deref_mut<T: Elem>() {
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let new_val: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill && b != marker);
    let (mut v, k, j) = any_vec_in::<T, Global>(MAX_ALLOCATION_BYTES, fill, marker, Global);
    let expected_ptr = v.as_ptr();
    let expected_len = v.len();
    let expected_cap = v.capacity();
    let small = witness_ok::<T>(expected_cap);

    reset_drops();
    {
        let slice: &mut [T] = DerefMut::deref_mut(&mut v);
        assert!(drops() == 0);
        assert!(slice.len() == expected_len);
        assert!(slice.as_ptr() == expected_ptr);
        if expected_len > 0 {
            if !T::IS_ZST {
                assert!(slice[k].tag() == marker);
            }
            slice[k].set_tag(new_val);
            assert!(drops() == usize::from(mem::needs_drop::<T>()));
            if !T::IS_ZST {
                assert!(slice[k].tag() == new_val);
            }
            if j < expected_len && j != k {
                if !T::IS_ZST {
                    assert!(slice[j].tag() == fill);
                }
                kani::cover(small && j > deep_min::<T>(), "deep slice index deref_mut");
            }
        }
    }
    assert!(v.len() == expected_len);
    assert!(v.capacity() == expected_cap);
    if expected_len > 0 && !T::IS_ZST {
        assert!(unsafe { (&*v.as_ptr().add(k)).tag() } == new_val);
    }
    cover_vec_regimes::<T>(expected_len, expected_cap, small);

    release_vec_buffer(v);
}

#[kani::proof]
fn check_deref_mut_u8() {
    verify_deref_mut::<u8>();
}

#[kani::proof]
fn check_deref_mut_overaligned() {
    verify_deref_mut::<OverAligned>();
}

#[kani::proof]
fn check_deref_mut_zst() {
    verify_deref_mut::<()>();
}

#[kani::proof]
fn check_deref_mut_drop_tracker() {
    verify_deref_mut::<DropTracker>();
}

#[kani::proof]
fn check_deref_mut_nonzero() {
    verify_deref_mut::<NonZero<u8>>();
}

#[kani::proof]
fn check_deref_mut_large() {
    verify_deref_mut::<LargeElem>();
}

// ============================================================================
// 8. Vec::spare_capacity_mut
// ============================================================================

fn verify_spare_capacity_mut<T: Elem>() {
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let spare_val: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill && b != marker);
    let (mut v, k, j) = any_vec_in::<T, Global>(MAX_ALLOCATION_BYTES, fill, marker, Global);
    let expected_ptr = v.as_ptr();
    let expected_len = v.len();
    let expected_cap = v.capacity();
    let small = witness_ok::<T>(expected_cap);

    reset_drops();
    {
        let spare = v.spare_capacity_mut();
        assert!(drops() == 0);
        assert!(spare.len() == expected_cap - expected_len);
        assert!(spare.as_ptr() as *const T == unsafe { expected_ptr.add(expected_len) });
        if !spare.is_empty() {
            let s_idx = down_from(spare.len() - 1);
            unsafe { T::write_witness(spare[s_idx].as_mut_ptr(), spare_val) };
            assert!(drops() == 0);
            if !T::IS_ZST {
                assert!(unsafe { spare[s_idx].assume_init_ref().tag() } == spare_val);
            }
            kani::cover(small && s_idx > deep_min::<T>(), "deep spare index written");
        }
    }
    assert!(drops() == 0);
    assert!(v.len() == expected_len);
    assert!(v.capacity() == expected_cap);
    check_elements(v.as_ptr(), expected_len, k, j, fill, marker, small);
    cover_vec_regimes::<T>(expected_len, expected_cap, small);

    release_vec_buffer(v);
}

#[kani::proof]
fn check_spare_capacity_mut_u8() {
    verify_spare_capacity_mut::<u8>();
}

#[kani::proof]
fn check_spare_capacity_mut_overaligned() {
    verify_spare_capacity_mut::<OverAligned>();
}

#[kani::proof]
fn check_spare_capacity_mut_zst() {
    verify_spare_capacity_mut::<()>();
}

#[kani::proof]
fn check_spare_capacity_mut_drop_tracker() {
    verify_spare_capacity_mut::<DropTracker>();
}

#[kani::proof]
fn check_spare_capacity_mut_nonzero() {
    verify_spare_capacity_mut::<NonZero<u8>>();
}

#[kani::proof]
fn check_spare_capacity_mut_large() {
    verify_spare_capacity_mut::<LargeElem>();
}

// ============================================================================
// 9. Vec::split_at_spare_mut
// ============================================================================

fn verify_split_at_spare_mut<T: Elem>() {
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let spare_val: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill && b != marker);
    let (mut v, k, j) = any_vec_in::<T, Global>(MAX_ALLOCATION_BYTES, fill, marker, Global);
    let expected_ptr = v.as_ptr();
    let expected_len = v.len();
    let expected_cap = v.capacity();
    let small = witness_ok::<T>(expected_cap);

    reset_drops();
    {
        let (init, spare) = v.split_at_spare_mut();
        assert!(drops() == 0);
        assert!(init.len() == expected_len);
        assert!(spare.len() == expected_cap - expected_len);
        assert!(init.as_ptr() == expected_ptr);
        assert!(spare.as_ptr() as *const T == unsafe { expected_ptr.add(expected_len) });
        if !spare.is_empty() {
            let s_idx = down_from(spare.len() - 1);
            unsafe { T::write_witness(spare[s_idx].as_mut_ptr(), spare_val) };
            assert!(drops() == 0);
            if !T::IS_ZST {
                assert!(unsafe { spare[s_idx].assume_init_ref().tag() } == spare_val);
            }
            kani::cover(small && s_idx > deep_min::<T>(), "deep spare index written");
        }
        if expected_len > 0 {
            if !T::IS_ZST {
                assert!(init[k].tag() == marker);
            }
            if j < expected_len && j != k {
                if !T::IS_ZST {
                    assert!(init[j].tag() == fill);
                }
                kani::cover(
                    small && j > deep_min::<T>(),
                    "deep init index verified after spare write",
                );
            }
        }
    }
    assert!(drops() == 0);
    assert!(v.len() == expected_len);
    assert!(v.capacity() == expected_cap);
    cover_vec_regimes::<T>(expected_len, expected_cap, small);

    release_vec_buffer(v);
}

#[kani::proof]
fn check_split_at_spare_mut_u8() {
    verify_split_at_spare_mut::<u8>();
}

#[kani::proof]
fn check_split_at_spare_mut_overaligned() {
    verify_split_at_spare_mut::<OverAligned>();
}

#[kani::proof]
fn check_split_at_spare_mut_zst() {
    verify_split_at_spare_mut::<()>();
}

#[kani::proof]
fn check_split_at_spare_mut_drop_tracker() {
    verify_split_at_spare_mut::<DropTracker>();
}

#[kani::proof]
fn check_split_at_spare_mut_nonzero() {
    verify_split_at_spare_mut::<NonZero<u8>>();
}

#[kani::proof]
fn check_split_at_spare_mut_large() {
    verify_split_at_spare_mut::<LargeElem>();
}

// ============================================================================
// 10. Vec::split_at_spare_mut_with_len
// ============================================================================

fn verify_split_at_spare_mut_with_len<T: Elem, const UP: bool>() {
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let spare_val: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill && b != marker);
    let (mut v, k, j) =
        any_vec_in_mode::<T, Global, UP>(MAX_ALLOCATION_BYTES, fill, marker, Global);
    let expected_ptr = v.as_ptr();
    let expected_len = v.len();
    let expected_cap = v.capacity();
    let small = witness_ok::<T>(expected_cap);
    let mut grew = false;

    reset_drops();
    {
        let (init, spare, len_ref) = unsafe { v.split_at_spare_mut_with_len() };
        assert!(drops() == 0);
        assert!(init.len() == expected_len);
        assert!(*len_ref == expected_len);
        assert!(spare.len() == expected_cap - expected_len);
        assert!(init.as_ptr() == expected_ptr);
        assert!(spare.as_ptr() as *const T == unsafe { expected_ptr.add(expected_len) });
        if !spare.is_empty() {
            let s_idx = pick_bound::<UP>(spare.len() - 1);
            unsafe { T::write_witness(spare[0].as_mut_ptr(), spare_val) };
            if s_idx > 0 {
                unsafe { T::write_witness(spare[s_idx].as_mut_ptr(), spare_val) };
                if !T::IS_ZST {
                    assert!(unsafe { spare[s_idx].assume_init_ref().tag() } == spare_val);
                }
            }
            *len_ref += 1;
            grew = true;
            kani::cover(small && s_idx > deep_min::<T>(), "deep spare index written");
        }
        if expected_len > 0 {
            if !T::IS_ZST {
                assert!(init[k].tag() == marker);
            }
            if j < expected_len && j != k {
                if !T::IS_ZST {
                    assert!(init[j].tag() == fill);
                }
                kani::cover(small && j > deep_min::<T>(), "deep init index verified");
            }
        }
    }
    assert!(drops() == 0);
    assert!(v.len() == expected_len + usize::from(grew));
    assert!(v.capacity() == expected_cap);
    if grew && !T::IS_ZST {
        assert!(unsafe { (&*v.as_ptr().add(expected_len)).tag() } == spare_val);
    }
    cover_vec_regimes::<T>(expected_len, expected_cap, small);

    release_vec_buffer(v);
}

#[kani::proof_for_contract(Vec::<u8, Global>::split_at_spare_mut_with_len)]
fn check_split_at_spare_mut_with_len_u8() {
    verify_split_at_spare_mut_with_len::<u8, false>();
}

#[kani::proof_for_contract(Vec::<OverAligned, Global>::split_at_spare_mut_with_len)]
#[kani::solver(minisat)]
fn check_split_at_spare_mut_with_len_overaligned() {
    verify_split_at_spare_mut_with_len::<OverAligned, true>();
}

#[kani::proof_for_contract(Vec::<(), Global>::split_at_spare_mut_with_len)]
fn check_split_at_spare_mut_with_len_zst() {
    verify_split_at_spare_mut_with_len::<(), false>();
}

#[kani::proof_for_contract(Vec::<DropTracker, Global>::split_at_spare_mut_with_len)]
fn check_split_at_spare_mut_with_len_drop_tracker() {
    verify_split_at_spare_mut_with_len::<DropTracker, false>();
}

#[kani::proof_for_contract(Vec::<NonZero<u8>, Global>::split_at_spare_mut_with_len)]
fn check_split_at_spare_mut_with_len_nonzero() {
    verify_split_at_spare_mut_with_len::<NonZero<u8>, false>();
}

#[kani::proof_for_contract(Vec::<LargeElem, Global>::split_at_spare_mut_with_len)]
#[kani::solver(minisat)]
fn check_split_at_spare_mut_with_len_large() {
    verify_split_at_spare_mut_with_len::<LargeElem, true>();
}

// ============================================================================
// 11. Vec::push_within_capacity and Vec::push
// ============================================================================

/// Non-zero sentinel for `model_write_witness` (universal symbolic byte
/// offset written by `ptr::write` when verifying written-slot publication on
/// `LargeElem` `> 1 KiB` without CBMC's `O(2048^2)` byte-array blowup).
static mut WRITE_BYTE_OFF: usize = 0x5A5A_5A5A_5A5A_5A69;

/// Refinement-checked model of `core::ptr::write`: asserts every documented
/// safety precondition (non-null, alignment, full `size_of::<T>()` writeability)
/// and writes payload byte `WRITE_BYTE_OFF` before forgetting `src`.
unsafe fn model_write_witness<T>(dst: *mut T, src: T) {
    assert!(!dst.is_null() && dst.is_aligned());
    if mem::size_of::<T>() > 0 {
        assert!(kani::mem::can_write(dst));
        let byte_off = unsafe { WRITE_BYTE_OFF };
        if byte_off < mem::size_of::<T>() {
            unsafe {
                let b = *((&raw const src as *const u8).add(byte_off));
                *((dst as *mut u8).add(byte_off)) = b;
            }
        }
    }
    mem::forget(src);
}

/// Refinement-checked model of `core::ptr::copy` (overlapping `memmove`):
/// asserts every documented safety precondition (non-null, alignment,
/// `isize::MAX` byte count, `can_dereference(src, count)`, `can_write(dst, count)`)
/// and copies the universal symbolic byte `(COPY_TARGET, COPY_BYTE_OFF)` from
/// `src` into `dst`. Reading `src + target` before writing `dst + target` matches
/// `memmove` pointwise for both overlap directions (`src < dst` and `src > dst`).
unsafe fn model_copy_witness<T>(src: *const T, dst: *mut T, count: usize) {
    assert!(!src.is_null() && src.is_aligned());
    assert!(!dst.is_null() && dst.is_aligned());
    let byte_len = count.checked_mul(mem::size_of::<T>()).expect("copy byte count overflow");
    assert!(byte_len <= isize::MAX as usize);
    if byte_len > 0 {
        assert!(kani::mem::can_dereference(ptr::slice_from_raw_parts(src, count)));
        assert!(kani::mem::can_write(ptr::slice_from_raw_parts_mut(dst, count)));
        let target = unsafe { COPY_TARGET };
        let byte_off = unsafe { COPY_BYTE_OFF };
        if target < count && byte_off < mem::size_of::<T>() {
            unsafe {
                let b = *((src.add(target) as *const u8).add(byte_off));
                *((dst.add(target) as *mut u8).add(byte_off)) = b;
            }
        }
    }
}

fn verify_push_within_capacity<T: Elem, M: PayloadCheckMode>() {
    unsafe { WRITE_BYTE_OFF = 0 };
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let new_val: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill && b != marker);
    let (mut v, k, j) = any_vec_in::<T, Global>(MAX_ALLOCATION_BYTES, fill, marker, Global);
    let old_ptr = v.as_ptr();
    let old_len = v.len();
    let old_cap = v.capacity();
    let small = witness_ok::<T>(old_cap);
    let full = old_len == old_cap;
    if !T::IS_ZST && !full {
        // Poison the spare slot with uninitialized bytes before publication.
        unsafe { T::poison_spare(v.as_mut_ptr().add(old_len)) };
    }

    reset_drops();
    match v.push_within_capacity(T::from_tag(new_val)) {
        Ok(r) => {
            assert!(!full);
            assert!(r as *mut T as *const T == old_ptr.wrapping_add(old_len));
            if !T::IS_ZST && (M::FORCE_LARGE || mem::size_of::<T>() <= 1024) {
                assert!(r.tag() == new_val);
            }
            kani::cover(
                small && old_len > deep_min::<T>(),
                "push_within_capacity Ok at deep position",
            );
        }
        Err(e) => {
            assert!(full);
            if !T::IS_ZST {
                assert!(e.tag() == new_val);
            }
            drop(e);
            assert!(drops() == usize::from(mem::needs_drop::<T>()));
            kani::cover(small && old_len > 0, "push_within_capacity Err on full nonempty buffer");
        }
    }
    if !full {
        assert!(drops() == 0);
    }
    assert!(v.len() == old_len + usize::from(!full));
    assert!(v.capacity() == old_cap);
    assert!(v.as_ptr() == old_ptr);
    M::check::<T>(|| {
        check_elements(v.as_ptr(), old_len, k, j, fill, marker, small);
        if !full && !T::IS_ZST {
            assert!(unsafe { (&*v.as_ptr().add(old_len)).tag() } == new_val);
        }
    });
    kani::cover(small && old_len == 0 && !full, "push_within_capacity into empty vec");
    cover_vec_regimes::<T>(old_len, old_cap, small);

    release_vec_buffer(v);
}

#[kani::proof]
fn check_push_within_capacity_u8() {
    verify_push_within_capacity::<u8, DefaultPayloadCheck>();
}

#[kani::proof]
fn check_push_within_capacity_overaligned() {
    verify_push_within_capacity::<OverAligned, DefaultPayloadCheck>();
}

#[kani::proof]
fn check_push_within_capacity_zst() {
    verify_push_within_capacity::<(), DefaultPayloadCheck>();
}

#[kani::proof]
fn check_push_within_capacity_drop_tracker() {
    verify_push_within_capacity::<DropTracker, DefaultPayloadCheck>();
}

#[kani::proof]
fn check_push_within_capacity_nonzero() {
    verify_push_within_capacity::<NonZero<u8>, DefaultPayloadCheck>();
}

#[kani::proof]
fn check_push_within_capacity_large() {
    verify_push_within_capacity::<LargeElem, DefaultPayloadCheck>();
}

#[kani::proof]
#[kani::stub(ptr::write, model_write_witness)]
fn check_push_within_capacity_writes_slot_large() {
    verify_push_within_capacity::<LargeElem, ForcePayloadCheck>();
}

fn verify_sized_push<T: Elem, const UP: bool, M: PayloadCheckMode>() {
    unsafe { WRITE_BYTE_OFF = 0 };
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let new_val: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill && b != marker);
    let (mut v, k, j) =
        any_vec_in_mode::<T, Global, UP>(MAX_ALLOCATION_BYTES, fill, marker, Global);
    let old_len = v.len();
    let old_cap = v.capacity();
    let old_ptr = v.as_ptr();
    kani::assume(fits_cbmc_growth::<T>(old_len, old_cap, 1));
    let small = witness_ok::<T>(old_cap);
    let deep = deep_min::<T>();
    if old_len < old_cap {
        // Poison the spare slot with uninitialized bytes before publication.
        unsafe { T::poison_spare(v.as_mut_ptr().add(old_len)) };
    }
    reset_drops();
    v.push(T::from_tag(new_val));

    assert!(drops() == 0);
    assert!(v.len() == old_len + 1);
    let grew = old_len == old_cap;
    assert!(!grew || v.capacity() > old_cap);
    assert!(!grew || old_cap != 0 || v.capacity() == expected_min_non_zero_cap::<T>());
    assert!(grew || (v.capacity() == old_cap && v.as_ptr() == old_ptr));
    kani::cover(small && grew && old_cap == 0, "push allocates for an empty buffer");
    kani::cover(small && grew && old_len > deep, "push grows a full buffer at a deep index");
    kani::cover(small && !grew && old_len == 0, "push into empty buffer with spare capacity");
    kani::cover(small && !grew && old_len > deep, "push at a deep index with spare capacity");
    kani::cover(
        !grew && old_cap > MAX_ALLOCATION_BYTES / (2 * mem::size_of::<T>()),
        "push in-place with capacity in upper half of MAX_ALLOCATION_BYTES",
    );
    M::check::<T>(|| {
        assert!(unsafe { (&*v.as_ptr().add(old_len)).tag() } == new_val);
        check_elements(v.as_ptr(), old_len, k, j, fill, marker, small);
    });
    release_vec_buffer(v);
}

// Both allocator models allocate a new block, copy the old bytes and free the
// old block on success. CBMC's C realloc uses a whole-array copy, avoiding the
// symbolic stack array in Kani's memcpy-based model that breaks trace output.
unsafe fn model_growing_realloc(
    old: NonNull<u8>,
    old_size: usize,
    align: core::mem::Alignment,
    new_size: usize,
) -> *mut u8 {
    unsafe extern "C" {
        fn realloc(ptr: *mut u8, new_size: usize) -> *mut u8;
    }
    assert!(0 < old_size && old_size < new_size);
    assert!(Layout::from_size_align(old_size, align.as_usize()).is_ok());
    assert!(Layout::from_size_align(new_size, align.as_usize()).is_ok());
    assert!(old.as_ptr().addr().is_multiple_of(align.as_usize()));
    assert!(kani::mem::is_inbounds(ptr::slice_from_raw_parts(old.as_ptr(), old_size)));
    assert!(!kani::mem::is_inbounds(ptr::slice_from_raw_parts(old.as_ptr(), old_size + 1)));
    let new_ptr = unsafe { realloc(old.as_ptr(), new_size) };
    assert!(new_ptr.is_null() || new_ptr.addr().is_multiple_of(align.as_usize()));
    new_ptr
}

#[kani::proof]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_push_u8() {
    verify_sized_push::<u8, false, DefaultPayloadCheck>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_push_overaligned() {
    verify_sized_push::<OverAligned, true, DefaultPayloadCheck>();
}

#[kani::proof]
fn check_push_zst() {
    let old_len = down_from(usize::MAX - 1);
    // A Vec of units needs no storage or per-element initialization.
    let mut v = Vec::new();
    v.len = old_len;
    let old_ptr = v.as_ptr();

    v.push(());

    assert!(v.len() == old_len + 1);
    assert!(v.capacity() == usize::MAX);
    assert!(v.as_ptr() == old_ptr);
    kani::cover(old_len == 0, "first push into a ZST vector");
    kani::cover(old_len > 4096, "push at a deep ZST index");
    kani::cover(old_len == usize::MAX - 1, "push reaches the maximum ZST length");
}

#[kani::proof]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_push_drop_tracker() {
    verify_sized_push::<DropTracker, false, DefaultPayloadCheck>();
}

#[kani::proof]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_push_nonzero() {
    verify_sized_push::<NonZero<u8>, false, DefaultPayloadCheck>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_push_padded_niche() {
    verify_sized_push::<PaddedNiche, true, DefaultPayloadCheck>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_push_nonpow2() {
    verify_sized_push::<NonPow2, true, DefaultPayloadCheck>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_push_large() {
    verify_sized_push::<LargeElem, true, DefaultPayloadCheck>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
#[kani::stub(ptr::write, model_write_witness)]
fn check_push_writes_slot_large() {
    verify_sized_push::<LargeElem, true, ForcePayloadCheck>();
}

#[kani::proof]
#[kani::stub(crate::raw_vec::capacity_overflow, expect_capacity_overflow)]
#[kani::stub(core::panicking::panic_nounwind_fmt, reject_ub_precondition_panic)]
#[kani::stub(core::panicking::panic_nounwind, reject_nounwind_str_panic)]
fn check_push_zst_capacity_overflow() {
    // All `()` elements exist without any backing storage.
    let mut v = Vec::new();
    v.len = usize::MAX;
    kani::cover(v.len() == usize::MAX, "push would overflow ZST length");
    let _ = kani::internal::set_panics_only_if(false);
    v.push(());
    kani::assert(false, "push must panic on ZST capacity overflow");
}

// ============================================================================
// 12. Vec::pop
// ============================================================================

fn verify_pop<T: Elem>() {
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let (ptr, old_len, cap, k, j) =
        alloc_raw_parts_in::<T, Global>(MAX_ALLOCATION_BYTES, fill, marker, &Global);
    // Ensure the tail slot `old_len - 1` read by `pop` is always initialized even
    // for padded types, without restricting `k` or `j` via `kani::assume`.
    if !T::IS_ZST && old_len > 0 && k != old_len - 1 {
        unsafe { T::write_witness(ptr.as_ptr().add(old_len - 1), fill) };
    }
    let mut v = unsafe { Vec::from_parts(ptr, old_len, cap) };
    let old_ptr = v.as_ptr();
    let old_cap = v.capacity();
    let small = witness_ok::<T>(old_cap);

    reset_drops();
    match v.pop() {
        Some(x) => {
            assert!(old_len > 0);
            if !T::IS_ZST {
                let expected = if k == old_len - 1 { marker } else { fill };
                assert!(x.tag() == expected);
            }
            drop(x);
            assert!(drops() == usize::from(mem::needs_drop::<T>()));
            kani::cover(small && old_len > deep_min::<T>(), "pop from deep position");
        }
        None => {
            assert!(old_len == 0);
            assert!(drops() == 0);
            kani::cover(small && old_cap > 0, "pop on empty vec with capacity");
        }
    }
    let new_len = old_len.saturating_sub(1);
    assert!(v.len() == new_len);
    assert!(v.capacity() == old_cap);
    assert!(v.as_ptr() == old_ptr);
    if !T::IS_ZST && k < new_len {
        assert!(unsafe { (&*v.as_ptr().add(k)).tag() } == marker);
    }
    if !T::IS_ZST && j < new_len && j != k {
        assert!(unsafe { (&*v.as_ptr().add(j)).tag() } == fill);
    }
    cover_vec_regimes::<T>(old_len, old_cap, small);

    release_vec_buffer(v);
}

#[kani::proof]
fn check_pop_u8() {
    verify_pop::<u8>();
}

#[kani::proof]
fn check_pop_overaligned() {
    verify_pop::<OverAligned>();
}

#[kani::proof]
fn check_pop_zst() {
    verify_pop::<()>();
}

#[kani::proof]
fn check_pop_drop_tracker() {
    verify_pop::<DropTracker>();
}

#[kani::proof]
fn check_pop_nonzero() {
    verify_pop::<NonZero<u8>>();
}

#[kani::proof]
fn check_pop_large() {
    verify_pop::<LargeElem>();
}

// ============================================================================
// 13. Vec::swap_remove
// ============================================================================

fn verify_swap_remove<T: Elem, const UP: bool>() {
    let retained_tag = any_tag();
    let last_tag: u8 = kani::any_where(|&b: &u8| b != 0 && b != retained_tag);
    let removed_tag: u8 = kani::any_where(|&b: &u8| b != 0 && b != last_tag && b != retained_tag);
    let (mut v, k, _) =
        any_vec_in_mode::<T, Global, UP>(MAX_ALLOCATION_BYTES, retained_tag, retained_tag, Global);
    let old_ptr = v.as_ptr();
    let old_len = v.len();
    let old_cap = v.capacity();
    let small = witness_ok::<T>(old_cap);
    kani::assume(old_len > 0);
    let index: usize = kani::any_where(|&i: &usize| i < old_len);
    let last = old_len - 1;
    // Materialize both slots the implementation reads independently of the
    // arbitrary index `k`, which samples an element that may be retained.
    if !T::IS_ZST {
        let base = v.as_mut_ptr();
        unsafe {
            T::write_witness(base.add(last), last_tag);
            if index != last {
                T::write_witness(base.add(index), removed_tag);
            }
        }
    }

    reset_drops();
    let x = v.swap_remove(index);

    assert!(drops() == 0);
    assert!(v.len() == last);
    assert!(v.capacity() == old_cap);
    assert!(v.as_ptr() == old_ptr);
    if !T::IS_ZST {
        assert!(x.tag() == if index == last { last_tag } else { removed_tag });
        // The old last element moved into the hole. For `LargeElem` (`2048` B),
        // avoid post-`ptr::copy` byte-array read-back (see `verify_sized_push`).
        if mem::size_of::<T>() <= 1024 {
            if index < last {
                assert!(unsafe { (&*v.as_ptr().add(index)).tag() } == last_tag);
            }
            if k != index && k < last {
                assert!(unsafe { (&*v.as_ptr().add(k)).tag() } == retained_tag);
            }
        }
    }
    drop(x);
    assert!(drops() == usize::from(mem::needs_drop::<T>()));
    kani::cover(small && index == last, "swap_remove last element");
    kani::cover(small && index < last, "swap_remove moves last into hole");
    kani::cover(small && index < last && k < last && k != index, "retained element checked");
    kani::cover(small && index > deep_min::<T>(), "swap_remove deep index");
    kani::cover(small && old_len == 1, "swap_remove only element");
    kani::cover(small && old_len < old_cap, "swap_remove partially filled");
    kani::cover(small && old_len == old_cap, "swap_remove full buffer");

    release_vec_buffer(v);
}

#[kani::proof]
fn check_swap_remove_u8() {
    verify_swap_remove::<u8, false>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_swap_remove_overaligned() {
    verify_swap_remove::<OverAligned, true>();
}

#[kani::proof]
fn check_swap_remove_zst() {
    verify_swap_remove::<(), false>();
}

#[kani::proof]
fn check_swap_remove_drop_tracker() {
    verify_swap_remove::<DropTracker, false>();
}

#[kani::proof]
fn check_swap_remove_nonzero() {
    verify_swap_remove::<NonZero<u8>, false>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_swap_remove_large() {
    verify_swap_remove::<LargeElem, true>();
}

#[kani::proof]
#[kani::should_panic]
#[kani::stub(core::panicking::panic_nounwind_fmt, reject_ub_precondition_panic)]
#[kani::stub(core::panicking::panic_nounwind, reject_nounwind_str_panic)]
fn check_swap_remove_out_of_bounds() {
    let (mut v, _, _) = any_vec_in::<u8, Global>(MAX_ALLOCATION_BYTES, 1, 2, Global);
    let index = kani::any_where(|&i: &usize| i >= v.len());
    kani::cover(v.len() == 0, "out-of-bounds swap_remove on an empty vector");
    kani::cover(
        witness_ok::<u8>(v.capacity()) && v.len() > 4096 && index == v.len(),
        "out-of-bounds swap_remove after a deep initialized prefix",
    );
    let _ = v.swap_remove(index);
    kani::assert(false, "swap_remove must panic for every index >= len");
}

// ============================================================================
// 14. Vec::leak
// ============================================================================

fn verify_leak<T: Elem>() {
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let (v, k, j) = any_vec_in::<T, Global>(MAX_ALLOCATION_BYTES, fill, marker, Global);
    let old_ptr = v.as_ptr();
    let old_len = v.len();
    let old_cap = v.capacity();
    let small = witness_ok::<T>(old_cap);

    reset_drops();
    let s: &mut [T] = v.leak();

    assert!(drops() == 0);
    assert!(s.len() == old_len);
    assert!(s.as_ptr() == old_ptr);
    check_elements(s.as_ptr(), old_len, k, j, fill, marker, small);
    if old_len > 0 {
        // The leaked slice is writable for the rest of the program.
        s[k].set_tag(fill);
        if !T::IS_ZST {
            assert!(s[k].tag() == fill);
        }
    }
    cover_vec_regimes::<T>(old_len, old_cap, small);
    // Release the leaked buffer so the harness itself does not leak.
    if !T::IS_ZST && old_cap > 0 {
        let layout = Layout::array::<T>(old_cap).unwrap();
        unsafe { Global.deallocate(NonNull::new_unchecked(s.as_mut_ptr()).cast::<u8>(), layout) };
    }
}

#[kani::proof]
fn check_leak_u8() {
    verify_leak::<u8>();
}

#[kani::proof]
fn check_leak_overaligned() {
    verify_leak::<OverAligned>();
}

#[kani::proof]
fn check_leak_zst() {
    verify_leak::<()>();
}

#[kani::proof]
fn check_leak_drop_tracker() {
    verify_leak::<DropTracker>();
}

#[kani::proof]
fn check_leak_nonzero() {
    verify_leak::<NonZero<u8>>();
}

#[kani::proof]
fn check_leak_large() {
    verify_leak::<LargeElem>();
}

// ============================================================================
// 15. Vec::insert
// ============================================================================

/// Verifies `Vec::insert` for sized element types up to full `MAX_ALLOCATION_BYTES`
/// on in-place paths and the exact CBMC object-size frontier on growing paths.
/// Primary harnesses execute unstubbed `ptr::copy` and `ptr::write` for full memory
/// safety; sibling `check_insert_writes_slots_*` harnesses verify shifted-tail and
/// inserted-slot payload publication via refinement-checked `model_copy_witness`.
fn verify_sized_insert<T: Elem>() {
    let fill = any_tag();
    let new_val: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let (mut v, _, _) = any_vec_in_up::<T, Global>(MAX_ALLOCATION_BYTES, fill, fill, Global);
    let old_len = v.len();
    let old_cap = v.capacity();
    let old_ptr = v.as_ptr();
    kani::assume(fits_cbmc_growth::<T>(old_len, old_cap, 1));
    let small = witness_ok::<T>(old_cap);
    let deep = deep_min::<T>();
    let index = any_up_to(old_len);
    if old_len < old_cap {
        unsafe { T::poison_spare(v.as_mut_ptr().add(old_len)) };
    }

    reset_drops();
    v.insert(index, T::from_tag(new_val));

    assert!(drops() == 0);
    assert!(v.len() == old_len + 1);
    if old_len == old_cap {
        assert!(v.capacity() > old_cap);
        kani::cover(small && old_cap == 0, "insert allocates for an empty buffer");
        kani::cover(
            small && old_cap > 0 && index < old_len,
            "insert grows a full buffer and shifts tail",
        );
    } else {
        assert!(v.capacity() == old_cap);
        assert!(v.as_ptr() == old_ptr);
        kani::cover(small && old_len == 0, "insert into empty buffer with spare capacity");
        kani::cover(small && index < old_len, "insert shifts tail in place");
    }
    kani::cover(small && index == 0 && old_len > 0, "insert at front shifts all elements");
    kani::cover(small && index == old_len && old_len > 0, "insert at end without shift");
    kani::cover(
        small && index > deep && old_len - index > deep,
        "insert at deep index with deep shifted tail",
    );

    release_vec_buffer(v);
}

/// Unbounded written-slot and shifted-tail payload verifier for `Vec::insert`
/// via refinement-checked `model_copy_witness` (and `model_write_witness` on
/// `LargeElem`). Poisons the published spare slot `old_len` and asserts exact
/// payload bytes at the inserted slot `index`, preserved prefix `k < index`,
/// and right-shifted tail `k + 1` for every `k >= index`.
fn verify_insert_writes_slots<T: Elem>() {
    unsafe { WRITE_BYTE_OFF = 0 };
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let new_val: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill && b != marker);
    let (mut v, k, _) = any_vec_in_up::<T, Global>(MAX_ALLOCATION_BYTES, fill, marker, Global);
    let old_len = v.len();
    let old_cap = v.capacity();
    let old_ptr = v.as_ptr();
    kani::assume(fits_cbmc_growth::<T>(old_len, old_cap, 1));
    let small = witness_ok::<T>(old_cap);
    let deep = deep_min::<T>();
    let index = any_up_to(old_len);
    let byte_off: usize = if T::HAS_PADDING { 0 } else { any_up_to(mem::size_of::<T>() - 1) };
    if old_len < old_cap {
        unsafe { T::poison_spare(v.as_mut_ptr().add(old_len)) };
    }
    let expected_marker_byte =
        if old_len > 0 { unsafe { *((v.as_ptr().add(k) as *const u8).add(byte_off)) } } else { 0 };
    let elem = T::from_tag(new_val);
    let expected_new_byte = unsafe { *((&raw const elem as *const u8).add(byte_off)) };

    unsafe {
        COPY_TARGET = if old_len > 0 && k >= index { k - index } else { usize::MAX };
        COPY_BYTE_OFF = byte_off;
        WRITE_BYTE_OFF = byte_off;
    }
    reset_drops();
    v.insert(index, elem);

    assert!(drops() == 0);
    assert!(v.len() == old_len + 1);
    if old_len == old_cap {
        assert!(v.capacity() > old_cap);
    } else {
        assert!(v.capacity() == old_cap);
        assert!(v.as_ptr() == old_ptr);
    }
    assert!(unsafe { *((v.as_ptr().add(index) as *const u8).add(byte_off)) } == expected_new_byte);
    if byte_off == 0 {
        assert!(unsafe { (&*v.as_ptr().add(index)).tag() } == new_val);
    }
    if old_len > 0 {
        if k < index {
            assert!(
                unsafe { *((v.as_ptr().add(k) as *const u8).add(byte_off)) }
                    == expected_marker_byte
            );
        } else {
            assert!(
                unsafe { *((v.as_ptr().add(k + 1) as *const u8).add(byte_off)) }
                    == expected_marker_byte
            );
        }
    }
    kani::cover(
        small && old_len > deep && index < old_len && k >= index && k > deep,
        "insert writes_slots verifies deep shifted tail slot",
    );
    kani::cover(
        small && old_len > 0 && index == old_len && old_len < old_cap,
        "insert writes_slots publishes poisoned spare slot at end",
    );
    T::when_multibyte(|| {
        kani::cover(
            small
                && byte_off == mem::size_of::<T>() - 1
                && old_len > 0
                && index < old_len
                && k >= index,
            "insert writes_slots verifies last byte of multi-byte shifted payload",
        );
    });

    release_vec_buffer(v);
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_insert_u8() {
    verify_sized_insert::<u8>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_insert_overaligned() {
    verify_sized_insert::<OverAligned>();
}

#[kani::proof]
fn check_insert_zst() {
    let old_len = down_from(usize::MAX - 1);
    let index = down_from(old_len);
    let mut v = Vec::new();
    v.len = old_len;
    let old_ptr = v.as_ptr();

    v.insert(index, ());

    assert!(v.len() == old_len + 1);
    assert!(v.capacity() == usize::MAX);
    assert!(v.as_ptr() == old_ptr);
    kani::cover(old_len == 0 && index == 0, "insert into empty ZST vector");
    kani::cover(index == 0 && old_len > 4096, "insert at front of deep ZST vector");
    kani::cover(index > 4096 && index < old_len, "insert in middle of deep ZST vector");
    kani::cover(old_len == usize::MAX - 1 && index == old_len, "insert reaches ZST max len");
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_insert_drop_tracker() {
    verify_sized_insert::<DropTracker>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_insert_nonzero() {
    verify_sized_insert::<NonZero<u8>>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_insert_large() {
    verify_sized_insert::<LargeElem>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_insert_char_u8() {
    verify_sized_insert::<(char, u8)>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
#[kani::stub(ptr::copy, model_copy_witness)]
fn check_insert_writes_slots_u8() {
    verify_insert_writes_slots::<u8>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
#[kani::stub(ptr::copy, model_copy_witness)]
fn check_insert_writes_slots_overaligned() {
    verify_insert_writes_slots::<OverAligned>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
#[kani::stub(ptr::copy, model_copy_witness)]
fn check_insert_writes_slots_drop_tracker() {
    verify_insert_writes_slots::<DropTracker>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
#[kani::stub(ptr::copy, model_copy_witness)]
fn check_insert_writes_slots_nonzero() {
    verify_insert_writes_slots::<NonZero<u8>>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
#[kani::stub(ptr::copy, model_copy_witness)]
fn check_insert_writes_slots_multibyte4() {
    verify_insert_writes_slots::<MultiByte4>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
#[kani::stub(ptr::copy, model_copy_witness)]
#[kani::stub(ptr::write, model_write_witness)]
fn check_insert_writes_slots_large() {
    verify_insert_writes_slots::<LargeElem>();
}

#[kani::proof]
#[kani::should_panic]
#[kani::stub(core::panicking::panic_nounwind_fmt, reject_ub_precondition_panic)]
#[kani::stub(core::panicking::panic_nounwind, reject_nounwind_str_panic)]
fn check_insert_out_of_bounds() {
    let (mut v, _, _) = any_vec_in::<u8, Global>(MAX_ALLOCATION_BYTES, 1, 2, Global);
    let index = kani::any_where(|&i: &usize| i > v.len());
    kani::cover(v.len() == 0 && index == 1, "out-of-bounds insert on an empty vector");
    kani::cover(
        witness_ok::<u8>(v.capacity()) && v.len() > 4096 && index == v.len() + 1,
        "out-of-bounds insert right past deep initialized prefix",
    );
    v.insert(index, 7);
    kani::assert(false, "insert must panic for every index > len");
}

#[kani::proof]
#[kani::stub(crate::raw_vec::capacity_overflow, expect_capacity_overflow)]
#[kani::stub(core::panicking::panic_nounwind_fmt, reject_ub_precondition_panic)]
#[kani::stub(core::panicking::panic_nounwind, reject_nounwind_str_panic)]
fn check_insert_zst_capacity_overflow() {
    let mut v = Vec::new();
    v.len = usize::MAX;
    let index: usize = kani::any();
    kani::cover(index == usize::MAX, "insert at end would overflow ZST length");
    kani::cover(index == 0, "insert at front would overflow ZST length");
    let _ = kani::internal::set_panics_only_if(false);
    v.insert(index, ());
    kani::assert(false, "insert must panic on ZST capacity overflow");
}

// ============================================================================
// 16. Vec::remove
// ============================================================================

/// Verifies `Vec::remove` across arbitrary unbounded buffers and in-bounds
/// indices. `ptr::read` of the removed element precedes `ptr::copy`, so the
/// returned element value and drop behavior are verified directly while Kani's
/// instrumentation of `ptr::copy` checks full memory safety of the left shift.
fn verify_remove<T: Elem>() {
    let fill = any_tag();
    let removed_tag: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let (mut v, _, _) = any_vec_in_up::<T, Global>(MAX_ALLOCATION_BYTES, fill, fill, Global);
    let old_ptr = v.as_ptr();
    let old_len = v.len();
    let old_cap = v.capacity();
    let small = witness_ok::<T>(old_cap);
    kani::assume(old_len > 0);
    let index = any_up_to(old_len - 1);
    if !T::IS_ZST {
        unsafe { T::write_witness(v.as_mut_ptr().add(index), removed_tag) };
    }

    reset_drops();
    let x = v.remove(index);

    assert!(drops() == 0);
    assert!(v.len() == old_len - 1);
    assert!(v.capacity() == old_cap);
    assert!(v.as_ptr() == old_ptr);
    if !T::IS_ZST {
        assert!(x.tag() == removed_tag);
    }
    drop(x);
    assert!(drops() == usize::from(mem::needs_drop::<T>()));

    kani::cover(small && old_len == 1 && index == 0, "remove only element");
    kani::cover(small && index == 0 && old_len > 1, "remove first element shifts all left");
    kani::cover(small && index > 0 && index < old_len - 1, "remove middle element");
    kani::cover(small && index == old_len - 1 && old_len > 1, "remove last element without shift");
    kani::cover(small && old_len < old_cap, "remove from partially filled buffer");
    kani::cover(small && old_len == old_cap, "remove from full buffer");
    kani::cover(
        small && index > deep_min::<T>() && old_len - 1 - index > deep_min::<T>(),
        "remove at deep index with deep shifted tail",
    );

    release_vec_buffer(v);
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_remove_u8() {
    verify_remove::<u8>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_remove_overaligned() {
    verify_remove::<OverAligned>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_remove_zst() {
    verify_remove::<()>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_remove_drop_tracker() {
    verify_remove::<DropTracker>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_remove_nonzero() {
    verify_remove::<NonZero<u8>>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_remove_large() {
    verify_remove::<LargeElem>();
}

/// Unbounded shifted-tail payload verifier for `Vec::remove` via
/// refinement-checked `model_copy_witness`. Asserts exact payload bytes for
/// the returned element at `index`, preserved prefix `k < index`, and
/// left-shifted tail `k - 1` for every `k > index`.
fn verify_remove_writes_slots<T: Elem>() {
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let removed_tag: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill && b != marker);
    let (mut v, k, _) = any_vec_in_up::<T, Global>(MAX_ALLOCATION_BYTES, fill, marker, Global);
    let old_ptr = v.as_ptr();
    let old_len = v.len();
    let old_cap = v.capacity();
    let small = witness_ok::<T>(old_cap);
    let deep = deep_min::<T>();
    kani::assume(old_len > 0);
    let index = any_up_to(old_len - 1);
    unsafe { T::write_witness(v.as_mut_ptr().add(index), removed_tag) };
    let byte_off: usize = if T::HAS_PADDING { 0 } else { any_up_to(mem::size_of::<T>() - 1) };
    let expected_removed_byte = unsafe { *((v.as_ptr().add(index) as *const u8).add(byte_off)) };
    let expected_marker_byte = unsafe { *((v.as_ptr().add(k) as *const u8).add(byte_off)) };

    unsafe {
        COPY_TARGET = if k > index { k - index - 1 } else { usize::MAX };
        COPY_BYTE_OFF = byte_off;
    }
    reset_drops();
    let x = v.remove(index);

    assert!(drops() == 0);
    assert!(v.len() == old_len - 1);
    assert!(v.capacity() == old_cap);
    assert!(v.as_ptr() == old_ptr);
    assert!(x.tag() == removed_tag);
    assert!(unsafe { *((&raw const x as *const u8).add(byte_off)) } == expected_removed_byte);
    drop(x);
    assert!(drops() == usize::from(mem::needs_drop::<T>()));
    if k < index {
        assert!(
            unsafe { *((v.as_ptr().add(k) as *const u8).add(byte_off)) } == expected_marker_byte
        );
    } else if k > index {
        assert!(
            unsafe { *((v.as_ptr().add(k - 1) as *const u8).add(byte_off)) }
                == expected_marker_byte
        );
    }
    kani::cover(
        small && index > deep && k > index && k - index > deep,
        "remove writes_slots verifies deep left-shifted tail slot",
    );
    kani::cover(
        small && old_len > 1 && index == 0 && k == old_len - 1,
        "remove writes_slots shifts final element left from front removal",
    );
    T::when_multibyte(|| {
        kani::cover(
            small && byte_off == mem::size_of::<T>() - 1 && k > index,
            "remove writes_slots verifies last byte of multi-byte shifted payload",
        );
    });

    release_vec_buffer(v);
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(ptr::copy, model_copy_witness)]
fn check_remove_writes_slots_u8() {
    verify_remove_writes_slots::<u8>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(ptr::copy, model_copy_witness)]
fn check_remove_writes_slots_overaligned() {
    verify_remove_writes_slots::<OverAligned>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(ptr::copy, model_copy_witness)]
fn check_remove_writes_slots_drop_tracker() {
    verify_remove_writes_slots::<DropTracker>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(ptr::copy, model_copy_witness)]
fn check_remove_writes_slots_nonzero() {
    verify_remove_writes_slots::<NonZero<u8>>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(ptr::copy, model_copy_witness)]
fn check_remove_writes_slots_multibyte4() {
    verify_remove_writes_slots::<MultiByte4>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(ptr::copy, model_copy_witness)]
fn check_remove_writes_slots_large() {
    verify_remove_writes_slots::<LargeElem>();
}

#[kani::proof]
#[kani::should_panic]
#[kani::stub(core::panicking::panic_nounwind_fmt, reject_ub_precondition_panic)]
#[kani::stub(core::panicking::panic_nounwind, reject_nounwind_str_panic)]
fn check_remove_out_of_bounds() {
    let (mut v, _, _) = any_vec_in::<u8, Global>(MAX_ALLOCATION_BYTES, 1, 2, Global);
    let index = kani::any_where(|&i: &usize| i >= v.len());
    kani::cover(v.len() == 0, "out-of-bounds remove on an empty vector");
    kani::cover(
        witness_ok::<u8>(v.capacity()) && v.len() > 4096 && index == v.len(),
        "out-of-bounds remove right past deep initialized prefix",
    );
    let _ = v.remove(index);
    kani::assert(false, "remove must panic for every index >= len");
}

// ============================================================================
// 17. Vec::truncate and 18. Vec::clear
// ============================================================================

static mut LAST_DROP_PTR: usize = 0x5A5A_5A5A_5A5A_5A5C;
static mut LAST_DROP_LEN: usize = 0x5A5A_5A5A_5A5A_5A5D;

fn reset_drop_trace() {
    reset_drops();
    unsafe {
        LAST_DROP_PTR = 0;
        LAST_DROP_LEN = 0;
    }
}

/// Modular verification summary for `core::ptr::drop_in_place::<[DropTracker]>`.
///
/// The compiler synthesizes an unannotatable loop inside `[DropTracker]`'s drop
/// glue. In Kani, `mod stub_refinement` checks equivalence against real
/// `core::ptr::drop_in_place::<[DropTracker]>` at lengths 0, 1, 2, and 4; generic
/// unbounded `Vec::truncate`, `Vec::clear`, and `<Vec<T, A> as Drop>::drop` over
/// arbitrary `T` (including arbitrary `Drop`) are proved in VeriFast 26.10.
unsafe fn drop_tracker_slice_stub<T: ?Sized>(to_drop: *mut T) {
    assert!(kani::mem::can_write(to_drop));
    assert!(kani::mem::can_dereference(to_drop as *const T));
    let sz = kani::mem::checked_size_of_raw(to_drop as *const T).unwrap();
    assert!(sz % mem::size_of::<DropTracker>() == 0);
    let count = sz / mem::size_of::<DropTracker>();
    let base_u8 = (to_drop as *mut ()).cast::<u8>();
    let base_addr = base_u8.addr();
    assert!(base_addr.is_multiple_of(mem::align_of::<DropTracker>()));
    if count > 0 {
        let k: usize = kani::any_where(|&k: &usize| k < count);
        let _ = unsafe { *base_u8.add(k * mem::size_of::<DropTracker>()) };
    }
    unsafe {
        LAST_DROP_PTR = base_addr;
        LAST_DROP_LEN = count;
        DROPS += count;
    }
}

fn verify_truncate<T: Elem>(expect_drops: bool) {
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let (mut v, k, j) = any_vec_in::<T, Global>(MAX_ALLOCATION_BYTES, fill, marker, Global);
    let old_ptr = v.as_ptr();
    let old_len = v.len();
    let old_cap = v.capacity();
    let small = witness_ok::<T>(old_cap);
    let new_len: usize = kani::any();
    let expected_len = old_len.min(new_len);
    let dropped = old_len.saturating_sub(new_len);

    reset_drop_trace();
    v.truncate(new_len);

    assert!(v.len() == expected_len);
    assert!(v.capacity() == old_cap);
    assert!(v.as_ptr() == old_ptr);
    if expect_drops {
        assert!(drops() == dropped);
        assert!(unsafe { LAST_DROP_LEN } == dropped);
        if dropped > 0 {
            assert!(unsafe { LAST_DROP_PTR } == unsafe { old_ptr.add(new_len) }.addr());
        } else {
            assert!(unsafe { LAST_DROP_PTR } == 0);
        }
    } else {
        assert!(drops() == 0);
    }
    if !T::IS_ZST && expected_len > 0 {
        if k < expected_len {
            assert!(unsafe { (&*v.as_ptr().add(k)).tag() } == marker);
        }
        if j < expected_len && j != k {
            assert!(unsafe { (&*v.as_ptr().add(j)).tag() } == fill);
        }
    }
    kani::cover(small && old_len == 0, "truncate empty vec");
    kani::cover(small && old_len > 0 && new_len == 0, "truncate all elements");
    kani::cover(small && new_len > 0 && new_len < old_len, "partial truncate");
    kani::cover(small && old_len > 0 && new_len == old_len, "truncate equal len no-op");
    kani::cover(small && new_len > old_len, "truncate greater len no-op");
    kani::cover(
        small && new_len > deep_min::<T>() && dropped > deep_min::<T>(),
        "truncate deep surviving prefix and deep dropped tail",
    );
    kani::cover(
        small && k < expected_len && k > deep_min::<T>(),
        "deep surviving element verified",
    );

    release_vec_buffer(v);
}

#[kani::proof]
fn check_truncate_u8() {
    verify_truncate::<u8>(false);
}

#[kani::proof]
fn check_truncate_overaligned() {
    verify_truncate::<OverAligned>(false);
}

#[kani::proof]
fn check_truncate_zst() {
    verify_truncate::<()>(false);
}

#[kani::proof]
#[kani::stub(ptr::drop_in_place, drop_tracker_slice_stub)]
fn check_truncate_drop_tracker() {
    verify_truncate::<DropTracker>(true);
}

#[kani::proof]
fn check_truncate_nonzero() {
    verify_truncate::<NonZero<u8>>(false);
}

#[kani::proof]
fn check_truncate_large() {
    verify_truncate::<LargeElem>(false);
}

fn verify_clear<T: Elem>(expect_drops: bool) {
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let (mut v, _, _) = any_vec_in::<T, Global>(MAX_ALLOCATION_BYTES, fill, marker, Global);
    let old_ptr = v.as_ptr();
    let old_len = v.len();
    let old_cap = v.capacity();
    let small = witness_ok::<T>(old_cap);

    reset_drop_trace();
    v.clear();

    assert!(v.len() == 0);
    assert!(v.is_empty());
    assert!(v.capacity() == old_cap);
    assert!(v.as_ptr() == old_ptr);
    if expect_drops {
        assert!(drops() == old_len);
        assert!(unsafe { LAST_DROP_LEN } == old_len);
        assert!(unsafe { LAST_DROP_PTR } == old_ptr.addr());
    } else {
        assert!(drops() == 0);
    }
    cover_vec_regimes::<T>(old_len, old_cap, small);

    release_vec_buffer(v);
}

#[kani::proof]
fn check_clear_u8() {
    verify_clear::<u8>(false);
}

#[kani::proof]
fn check_clear_overaligned() {
    verify_clear::<OverAligned>(false);
}

#[kani::proof]
fn check_clear_zst() {
    verify_clear::<()>(false);
}

#[kani::proof]
#[kani::stub(ptr::drop_in_place, drop_tracker_slice_stub)]
fn check_clear_drop_tracker() {
    verify_clear::<DropTracker>(true);
}

#[kani::proof]
fn check_clear_nonzero() {
    verify_clear::<NonZero<u8>>(false);
}

#[kani::proof]
fn check_clear_large() {
    verify_clear::<LargeElem>(false);
}

// ============================================================================
// 19. Vec::split_off
// ============================================================================

fn verify_split_off<T: Elem>() {
    let prefix_tag = any_tag();
    let suffix_tag: u8 = kani::any_where(|&b: &u8| b != 0 && b != prefix_tag);
    let (mut v, _, _) =
        any_vec_in_up::<T, Global>(MAX_ALLOCATION_BYTES, prefix_tag, prefix_tag, Global);
    let old_ptr = v.as_ptr();
    let old_len = v.len();
    let old_cap = v.capacity();
    let small = witness_ok::<T>(old_cap);
    let at = any_up_to(old_len);
    let other_len = old_len - at;

    let prefix_idx: usize = kani::any();
    let has_prefix = prefix_idx < at;
    let suffix_idx: usize = kani::any();
    let has_suffix = suffix_idx < other_len;
    if !T::IS_ZST {
        if has_prefix {
            unsafe { T::write_witness(v.as_mut_ptr().add(prefix_idx), prefix_tag) };
        }
        if has_suffix {
            unsafe { T::write_witness(v.as_mut_ptr().add(at + suffix_idx), suffix_tag) };
        }
    }

    reset_drops();
    let other = v.split_off(at);

    assert!(drops() == 0);
    assert!(v.len() == at);
    assert!(v.capacity() == old_cap);
    assert!(v.as_ptr() == old_ptr);
    assert!(other.len() == other_len);
    assert!(other.capacity() == if T::IS_ZST { usize::MAX } else { other_len });
    if !T::IS_ZST {
        if other_len > 0 {
            assert!(other.as_ptr() != v.as_ptr());
        }
        if has_prefix {
            assert!(unsafe { (&*v.as_ptr().add(prefix_idx)).tag() } == prefix_tag);
        }
        if has_suffix {
            assert!(unsafe { (&*other.as_ptr().add(suffix_idx)).tag() } == suffix_tag);
        }
    }
    kani::cover(small && old_len == 0 && at == 0, "split_off empty vec");
    kani::cover(small && old_len > 0 && at == 0, "split_off all elements");
    kani::cover(small && at > 0 && at < old_len, "split_off in middle");
    kani::cover(small && old_len > 0 && at == old_len, "split_off empty tail");
    kani::cover(small && old_len == old_cap && old_cap > 0, "split_off full buffer");
    kani::cover(
        small && at > deep_min::<T>() && other_len > deep_min::<T>(),
        "split_off deep prefix and deep tail",
    );

    release_vec_buffer(other);
    release_vec_buffer(v);
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_split_off_u8() {
    verify_split_off::<u8>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_split_off_overaligned() {
    verify_split_off::<OverAligned>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_split_off_zst() {
    verify_split_off::<()>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_split_off_drop_tracker() {
    verify_split_off::<DropTracker>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_split_off_nonzero() {
    verify_split_off::<NonZero<u8>>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_split_off_large() {
    verify_split_off::<LargeElem>();
}

#[kani::proof]
#[kani::should_panic]
#[kani::stub(core::panicking::panic_nounwind_fmt, reject_ub_precondition_panic)]
#[kani::stub(core::panicking::panic_nounwind, reject_nounwind_str_panic)]
fn check_split_off_out_of_bounds() {
    let (mut v, _, _) = any_vec_in::<u8, Global>(MAX_ALLOCATION_BYTES, 1, 2, Global);
    let at = kani::any_where(|&i: &usize| i > v.len());
    kani::cover(v.len() == 0 && at == 1, "out-of-bounds split_off on an empty vector");
    kani::cover(
        witness_ok::<u8>(v.capacity()) && v.len() > 4096 && at == v.len() + 1,
        "out-of-bounds split_off right past deep initialized prefix",
    );
    let _ = v.split_off(at);
    kani::assert(false, "split_off must panic for every at > len");
}

// ============================================================================
// 20. Vec::append and 21. Vec::append_elements
// ============================================================================

/// Builds a second, independent symbolic vector whose elements are all
/// considered to carry `tag` at the symbolic index `s` (if `s < len`).
fn any_source_vec<T: Elem>(tag: u8) -> (Vec<T, Global>, usize) {
    let (v, s, _) = any_vec_in_up::<T, Global>(MAX_ALLOCATION_BYTES, tag, tag, Global);
    (v, s)
}

/// Shared postconditions for `append`/`append_elements`: `self` keeps its
/// prefix, gains `count` elements copied from `src_ptr`, and only reallocates
/// when spare capacity was insufficient.
fn check_appended<T: Elem>(
    v: &Vec<T, Global>,
    old_ptr: *const T,
    old_len: usize,
    old_cap: usize,
    count: usize,
    k: usize,
    j: usize,
    fill: u8,
    marker: u8,
    s: usize,
    src_tag: u8,
    small: bool,
) {
    let deep = deep_min::<T>();
    assert!(v.len() == old_len + count);
    assert!(v.capacity() >= old_len + count);
    let in_place = count <= old_cap - old_len;
    assert!(!in_place || (v.capacity() == old_cap && v.as_ptr() == old_ptr));
    assert!(in_place || v.capacity() > old_cap);
    kani::cover(
        small && in_place && count > 0 && old_len > deep,
        "append into deep spare capacity",
    );
    T::when_non_zst(|| {
        kani::cover(small && !in_place && old_cap == 0, "append allocates for an empty buffer");
        kani::cover(
            small && !in_place && old_len > deep && count > deep,
            "append grows deep buffer",
        );
    });
    let s_ok =
        T::IS_ZST || s >= count || unsafe { (&*v.as_ptr().add(old_len + s)).tag() } == src_tag;
    assert!(s_ok);
    T::when_non_zst(|| {
        kani::cover(small && s < count && s > deep, "deep appended element checked");
    });
    check_elements(v.as_ptr(), old_len, k, j, fill, marker, small);
    kani::cover(small && count == 0, "append empty source");
    kani::cover(small && old_len == 0 && count > 0, "append into empty vector");
}

fn verify_append<T: Elem>() {
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let src_tag: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill && b != marker);
    let (mut v, k, j) = any_vec_in_up::<T, Global>(MAX_ALLOCATION_BYTES, fill, marker, Global);
    let (mut other, s) = any_source_vec::<T>(src_tag);
    let old_ptr = v.as_ptr();
    let old_len = v.len();
    let old_cap = v.capacity();
    let other_ptr = other.as_ptr();
    let other_cap = other.capacity();
    let count = other.len();
    kani::assume(fits_cbmc_growth::<T>(old_len, old_cap, count));
    let small = witness_ok::<T>(old_cap) && witness_ok::<T>(other_cap);
    if !T::IS_ZST && count > 0 && old_len + s < old_cap {
        unsafe { T::poison_spare(v.as_mut_ptr().add(old_len + s)) };
    }

    reset_drops();
    v.append(&mut other);

    assert!(drops() == 0);
    assert!(other.len() == 0);
    assert!(other.capacity() == other_cap);
    assert!(other.as_ptr() == other_ptr);
    check_appended(&v, old_ptr, old_len, old_cap, count, k, j, fill, marker, s, src_tag, small);

    release_vec_buffer(other);
    release_vec_buffer(v);
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_append_u8() {
    verify_append::<u8>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_append_overaligned() {
    verify_append::<OverAligned>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_append_zst() {
    verify_append::<()>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_append_drop_tracker() {
    verify_append::<DropTracker>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_append_nonzero() {
    verify_append::<NonZero<u8>>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_append_padded_niche() {
    verify_append::<PaddedNiche>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_append_large() {
    verify_append::<LargeElem>();
}

#[kani::proof]
#[kani::stub(crate::raw_vec::capacity_overflow, expect_capacity_overflow)]
#[kani::stub(core::panicking::panic_nounwind_fmt, reject_ub_precondition_panic)]
#[kani::stub(core::panicking::panic_nounwind, reject_nounwind_str_panic)]
fn check_append_zst_capacity_overflow() {
    let mut v: Vec<()> = Vec::new();
    let mut other: Vec<()> = Vec::new();
    v.len = kani::any();
    other.len = kani::any();
    kani::assume(v.len().checked_add(other.len()).is_none());
    kani::cover(v.len() == usize::MAX && other.len() == 1, "append one past ZST length limit");
    let _ = kani::internal::set_panics_only_if(false);
    v.append(&mut other);
    kani::assert(false, "append must panic on ZST capacity overflow");
}

fn verify_append_elements<T: Elem>() {
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let src_tag: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill && b != marker);
    let (mut v, k, j) = any_vec_in_up::<T, Global>(MAX_ALLOCATION_BYTES, fill, marker, Global);
    let (other, s) = any_source_vec::<T>(src_tag);
    let old_ptr = v.as_ptr();
    let old_len = v.len();
    let old_cap = v.capacity();
    let count = other.len();
    kani::assume(fits_cbmc_growth::<T>(old_len, old_cap, count));
    let small = witness_ok::<T>(old_cap) && witness_ok::<T>(other.capacity());
    if !T::IS_ZST && count > 0 && old_len + s < old_cap {
        unsafe { T::poison_spare(v.as_mut_ptr().add(old_len + s)) };
    }

    reset_drops();
    // `other`'s elements are bitwise-moved; its buffer is released below
    // without dropping them.
    unsafe { v.append_elements(other.as_slice() as *const [T]) };

    assert!(drops() == 0);
    assert!(other.len() == count);
    check_appended(&v, old_ptr, old_len, old_cap, count, k, j, fill, marker, s, src_tag, small);

    let (optr, _, ocap, alloc) = other.into_raw_parts_with_allocator();
    if !T::IS_ZST && ocap > 0 {
        let layout = Layout::array::<T>(ocap).unwrap();
        unsafe { alloc.deallocate(NonNull::new_unchecked(optr).cast::<u8>(), layout) };
    }
    release_vec_buffer(v);
}

/// Contract-verification sibling for `Vec::append_elements` on non-ZST `Global`
/// vectors. Covers allocation from an empty buffer (`old_cap == 0`) and
/// arbitrary unbounded in-place appends (`count <= old_cap - old_len` up to
/// full `MAX_ALLOCATION_BYTES`). Because local Kani 0.68.0 verification
/// (`cprover_bindings/src/goto_program/symbol.rs:96-102`) emits only CBMC DFCC
/// `assigns` and zero `frees` clauses (`contract_frees_size == 0`, causing raw
/// `Global::deallocate` inside any `proof_for_contract` callee to fail
/// `[free.frees.1] Check that ptr is freeable`), `old_cap > 0` growth under
/// `proof_for_contract` is verified via `NonFreeingGrowAlloc` (which allocates
/// a fresh `Global` block, copies `0..old_layout.size()`, and reclaims the
/// superseded old block via `Global::deallocate` immediately after
/// `append_elements` returns) in `check_append_elements_contract_grow_{u8, overaligned}`
/// below, while full in-call `Global` `realloc`/freeing growth (catching any
/// stale post-`grow` use of `old_ptr`) is verified in
/// `check_append_elements_{u8,overaligned,drop_tracker,nonzero,large}`.
fn verify_append_elements_contract<T: Elem>() {
    assert!(!T::IS_ZST);
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let src_tag: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill && b != marker);
    let (mut v, k, j) = any_vec_in_up::<T, Global>(MAX_ALLOCATION_BYTES, fill, marker, Global);
    let (other, s) = any_source_vec::<T>(src_tag);
    let old_ptr = v.as_ptr();
    let old_len = v.len();
    let old_cap = v.capacity();
    let count = other.len();
    kani::assume(old_cap == 0 || count <= old_cap - old_len);
    let small = witness_ok::<T>(old_cap) && witness_ok::<T>(other.capacity());
    let deep = deep_min::<T>();
    if count > 0 && old_len + s < old_cap {
        unsafe { T::poison_spare(v.as_mut_ptr().add(old_len + s)) };
    }

    reset_drops();
    unsafe { v.append_elements(other.as_slice() as *const [T]) };

    assert!(drops() == 0);
    assert!(other.len() == count);
    assert!(v.len() == old_len + count);
    assert!(v.capacity() >= old_len + count);
    let ptr_ok = if count <= old_cap - old_len {
        v.capacity() == old_cap && v.as_ptr() == old_ptr
    } else {
        v.capacity() > old_cap
    };
    assert!(ptr_ok);
    check_elements(v.as_ptr(), old_len, k, j, fill, marker, small);
    if count > 0 {
        let s_ok = unsafe { (&*v.as_ptr().add(old_len + s)).tag() } == src_tag;
        assert!(s_ok);
    }
    kani::cover(
        small && old_cap == 0 && count > 0,
        "append_elements contract allocates from empty",
    );
    kani::cover(
        small && old_cap > 0 && count == 0 && old_len > 0,
        "append_elements contract empty source",
    );
    kani::cover(
        small && old_cap > 0 && count > deep && count <= old_cap - old_len && old_len > deep,
        "append_elements contract deep in-place",
    );

    let (optr, _, ocap, alloc) = other.into_raw_parts_with_allocator();
    if ocap > 0 {
        let layout = Layout::array::<T>(ocap).unwrap();
        unsafe { alloc.deallocate(NonNull::new_unchecked(optr).cast::<u8>(), layout) };
    }
    release_vec_buffer(v);
}

/// Legal bump/arena-style `Allocator` for `#[kani::proof_for_contract]` growth
/// verification of `Vec::append_elements`: during `grow`, it allocates a fresh
/// `Global` block and copies `0..old_layout.size()` without calling `free`
/// inside `append_elements` (the harness immediately reclaims the superseded
/// old block via `Global::deallocate` upon return). This avoids the missing
/// CBMC DFCC `frees` clause in local Kani 0.68.0 verification
/// (`contract_frees_size == 0` at `cprover_bindings/src/goto_program/symbol.rs:96-102`,
/// which rejects in-call `deallocate` with `[free.frees.1] Check that ptr is freeable`); full in-call
/// freeing `Global` reallocation (`realloc`) is verified across all 5 non-ZST
/// element types in `check_append_elements_{u8,overaligned,drop_tracker,nonzero,large}`.
#[derive(Copy, Clone)]
struct NonFreeingGrowAlloc;

unsafe impl Allocator for NonFreeingGrowAlloc {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        Global.allocate(layout)
    }

    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        unsafe { Global.deallocate(ptr, layout) }
    }

    unsafe fn grow(
        &self,
        ptr: NonNull<u8>,
        old_layout: Layout,
        new_layout: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        debug_assert!(new_layout.size() >= old_layout.size());
        let new_ptr = Global.allocate(new_layout)?;
        if old_layout.size() > 0 {
            unsafe {
                ptr::copy_nonoverlapping(
                    ptr.as_ptr(),
                    new_ptr.as_ptr() as *mut u8,
                    old_layout.size(),
                );
            }
        }
        Ok(new_ptr)
    }
}

fn verify_append_elements_contract_grow<T: Elem>() {
    assert!(!T::IS_ZST);
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let src_tag: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill && b != marker);
    let (mut v, k, j) = any_vec_in_up::<T, NonFreeingGrowAlloc>(
        MAX_ALLOCATION_BYTES,
        fill,
        marker,
        NonFreeingGrowAlloc,
    );
    let (other, s) = any_source_vec::<T>(src_tag);
    let old_ptr = v.as_ptr();
    let old_len = v.len();
    let old_cap = v.capacity();
    let count = other.len();
    kani::assume(fits_cbmc_growth::<T>(old_len, old_cap, count));
    let small = witness_ok::<T>(old_cap) && witness_ok::<T>(other.capacity());
    let deep = deep_min::<T>();

    unsafe { v.append_elements(other.as_slice() as *const [T]) };

    assert!(v.len() == old_len + count);
    assert!(v.capacity() >= old_len + count);
    let grew = count > old_cap - old_len;
    assert!(!grew || v.capacity() > old_cap);
    assert!(grew || (v.capacity() == old_cap && v.as_ptr() == old_ptr));
    if grew && old_cap > 0 {
        assert!(v.as_ptr() != old_ptr);
    }
    check_elements(v.as_ptr(), old_len, k, j, fill, marker, small);
    if count > 0 {
        let s_ok = unsafe { (&*v.as_ptr().add(old_len + s)).tag() } == src_tag;
        assert!(s_ok);
    }
    kani::cover(
        small && old_cap > 0 && grew && old_len > deep && count > 0,
        "append_elements contract grows existing non-empty buffer",
    );
    kani::cover(
        small && old_cap > 0 && !grew && count > 0,
        "append_elements contract in-place with NonFreeingGrowAlloc",
    );

    // Reclaim the superseded old buffer immediately after `append_elements` returns.
    if old_cap > 0 && v.as_ptr() != old_ptr {
        let old_layout = Layout::array::<T>(old_cap).unwrap();
        unsafe { Global.deallocate(NonNull::new_unchecked(old_ptr as *mut u8), old_layout) };
    }
    let (optr, _, ocap, oalloc) = other.into_raw_parts_with_allocator();
    if ocap > 0 {
        let layout = Layout::array::<T>(ocap).unwrap();
        unsafe { oalloc.deallocate(NonNull::new_unchecked(optr).cast::<u8>(), layout) };
    }
    release_vec_buffer(v);
}

#[kani::proof_for_contract(Vec::<u8, NonFreeingGrowAlloc>::append_elements)]
fn check_append_elements_contract_grow_u8() {
    verify_append_elements_contract_grow::<u8>();
}

#[kani::proof_for_contract(Vec::<OverAligned, NonFreeingGrowAlloc>::append_elements)]
#[kani::solver(minisat)]
fn check_append_elements_contract_grow_overaligned() {
    verify_append_elements_contract_grow::<OverAligned>();
}

/// Custom arena allocator handing out disjoint fixed-size sub-blocks from a
/// single backing allocation, proving `Vec::append` / `Vec::append_elements`
/// accept disjoint blocks inside the same arena.
#[derive(Copy, Clone)]
struct SharedArenaAlloc {
    base: NonNull<u8>,
    block_offset: usize,
    block_len: usize,
}

unsafe impl Allocator for SharedArenaAlloc {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout.size() == 0 {
            return Ok(NonNull::slice_from_raw_parts(layout.dangling_ptr(), 0));
        }
        if layout.align() != 1 || layout.size() > self.block_len {
            return Err(AllocError);
        }
        // SAFETY: caller guarantees `base` backs `block_offset..block_offset + block_len`.
        let ptr = unsafe { NonNull::new_unchecked(self.base.as_ptr().add(self.block_offset)) };
        Ok(NonNull::slice_from_raw_parts(ptr, self.block_len))
    }

    unsafe fn deallocate(&self, _ptr: NonNull<u8>, _layout: Layout) {}
}

#[kani::proof_for_contract(Vec::<u8, SharedArenaAlloc>::append_elements)]
fn check_append_same_arena_disjoint_blocks() {
    let arena_layout = Layout::from_size_align(8, 1).unwrap();
    let backing = Global.allocate(arena_layout).unwrap().cast::<u8>();
    let swap_order: bool = kani::any();
    let (off1, off2) = if swap_order { (4, 0) } else { (0, 4) };
    let alloc1 = SharedArenaAlloc { base: backing, block_offset: off1, block_len: 4 };
    let alloc2 = SharedArenaAlloc { base: backing, block_offset: off2, block_len: 4 };

    let mut v1 = Vec::<u8, SharedArenaAlloc>::with_capacity_in(4, alloc1);
    let mut v2 = Vec::<u8, SharedArenaAlloc>::with_capacity_in(4, alloc2);
    v1.push(11);
    v2.push(22);

    assert!(kani::mem::same_allocation(v1.as_ptr(), v2.as_ptr()));
    v1.append(&mut v2);

    assert!(v1.len() == 2 && v1[0] == 11 && v1[1] == 22);
    assert!(v2.is_empty());
    kani::cover(!swap_order, "append same arena: dst block precedes src block");
    kani::cover(swap_order, "append same arena: src block precedes dst block");

    drop(v1);
    drop(v2);
    unsafe { Global.deallocate(backing, arena_layout) };
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_append_elements_u8() {
    verify_append_elements::<u8>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_append_elements_overaligned() {
    verify_append_elements::<OverAligned>();
}

#[kani::proof_for_contract(Vec::<(), Global>::append_elements)]
#[kani::solver(minisat)]
fn check_append_elements_zst() {
    verify_append_elements::<()>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_append_elements_drop_tracker() {
    verify_append_elements::<DropTracker>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_append_elements_nonzero() {
    verify_append_elements::<NonZero<u8>>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_append_elements_large() {
    verify_append_elements::<LargeElem>();
}

#[kani::proof_for_contract(Vec::<u8, Global>::append_elements)]
fn check_append_elements_contract_u8() {
    verify_append_elements_contract::<u8>();
}

#[kani::proof_for_contract(Vec::<OverAligned, Global>::append_elements)]
fn check_append_elements_contract_overaligned() {
    verify_append_elements_contract::<OverAligned>();
}

#[kani::proof_for_contract(Vec::<DropTracker, Global>::append_elements)]
fn check_append_elements_contract_drop_tracker() {
    verify_append_elements_contract::<DropTracker>();
}

#[kani::proof_for_contract(Vec::<NonZero<u8>, Global>::append_elements)]
fn check_append_elements_contract_nonzero() {
    verify_append_elements_contract::<NonZero<u8>>();
}

#[kani::proof_for_contract(Vec::<LargeElem, Global>::append_elements)]
fn check_append_elements_contract_large() {
    verify_append_elements_contract::<LargeElem>();
}

// ============================================================================
// 22. Vec::into_boxed_slice
// ============================================================================

/// Shrinking counterpart of `model_growing_realloc`: checks the old block is
/// exactly `old_size` bytes and aligned, then uses CBMC's C `realloc`.
unsafe fn model_shrinking_realloc(
    old: NonNull<u8>,
    old_size: usize,
    align: core::mem::Alignment,
    new_size: usize,
) -> *mut u8 {
    unsafe extern "C" {
        fn realloc(ptr: *mut u8, new_size: usize) -> *mut u8;
    }
    assert!(0 < new_size && new_size < old_size);
    assert!(Layout::from_size_align(old_size, align.as_usize()).is_ok());
    assert!(Layout::from_size_align(new_size, align.as_usize()).is_ok());
    assert!(old.as_ptr().addr().is_multiple_of(align.as_usize()));
    assert!(kani::mem::is_inbounds(ptr::slice_from_raw_parts(old.as_ptr(), old_size)));
    assert!(!kani::mem::is_inbounds(ptr::slice_from_raw_parts(old.as_ptr(), old_size + 1)));
    let new_ptr = unsafe { realloc(old.as_ptr(), new_size) };
    assert!(new_ptr.is_null() || new_ptr.addr().is_multiple_of(align.as_usize()));
    new_ptr
}

fn verify_into_boxed_slice<T: Elem>() {
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let (v, k, j) = any_vec_in_up::<T, Global>(MAX_ALLOCATION_BYTES, fill, marker, Global);
    let old_ptr = v.as_ptr();
    let len = v.len();
    let old_cap = v.capacity();
    let small = witness_ok::<T>(old_cap);
    let deep = deep_min::<T>();

    reset_drops();
    let b = v.into_boxed_slice();

    assert!(drops() == 0);
    assert!(b.len() == len);
    let (raw, alloc) = Box::into_raw_with_allocator(b);
    let data = raw as *mut T;
    assert!(data.is_aligned());
    assert!(!(T::IS_ZST || len == old_cap) || data as *const T == old_ptr);
    let box_bounds_ok = T::IS_ZST || len == 0 || {
        let bytes = len * mem::size_of::<T>();
        kani::mem::is_inbounds(ptr::slice_from_raw_parts(data as *const u8, bytes))
            && !kani::mem::is_inbounds(ptr::slice_from_raw_parts(data as *const u8, bytes + 1))
    };
    assert!(box_bounds_ok);
    check_elements(data as *const T, len, k, j, fill, marker, small);
    T::when_non_zst(|| {
        kani::cover(
            small && len == 0 && old_cap > 0,
            "into_boxed_slice frees an empty heap buffer",
        );
    });
    T::when_zst(|| {
        kani::cover(small && len == 0, "into_boxed_slice empty ZST (no heap free)");
    });
    kani::cover(small && len > 0 && len < old_cap, "into_boxed_slice shrinks in place");
    kani::cover(small && len == old_cap && len > 0, "into_boxed_slice keeps a full buffer");
    kani::cover(small && len > deep && len < old_cap, "into_boxed_slice shrinks a deep buffer");

    if !T::IS_ZST && len > 0 {
        let layout = Layout::array::<T>(len).unwrap();
        unsafe { alloc.deallocate(NonNull::new_unchecked(data).cast::<u8>(), layout) };
    }
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_shrinking_realloc)]
fn check_into_boxed_slice_u8() {
    verify_into_boxed_slice::<u8>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_shrinking_realloc)]
fn check_into_boxed_slice_overaligned() {
    verify_into_boxed_slice::<OverAligned>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_into_boxed_slice_zst() {
    verify_into_boxed_slice::<()>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_shrinking_realloc)]
fn check_into_boxed_slice_drop_tracker() {
    verify_into_boxed_slice::<DropTracker>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_shrinking_realloc)]
fn check_into_boxed_slice_nonzero() {
    verify_into_boxed_slice::<NonZero<u8>>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_shrinking_realloc)]
fn check_into_boxed_slice_padded_niche() {
    verify_into_boxed_slice::<PaddedNiche>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_shrinking_realloc)]
fn check_into_boxed_slice_large() {
    verify_into_boxed_slice::<LargeElem>();
}

// ============================================================================
// 23. Vec::into_flattened
// ============================================================================

/// Generic over both `T: Elem` and `const N: usize` (`N > 0`, zero loops over `N`):
/// bulk-initializes the `[T; N]` backing buffer and writes typed witness elements
/// directly at sub-element offsets `k * N + sub` and `j * N + sub`.
fn verify_into_flattened<T: Elem, const N: usize>() {
    assert!(N > 0);
    let fill = any_tag();
    let marker: u8 = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let elem_size = mem::size_of::<[T; N]>();
    let cap: usize =
        if <[T; N]>::IS_ZST { usize::MAX } else { any_up_to(MAX_ALLOCATION_BYTES / elem_size) };
    let len: usize = any_up_to(cap);
    // Only ZST `len * N` can overflow (covered by a should_panic harness).
    kani::assume(len.checked_mul(N).is_some());
    let ptr: NonNull<[T; N]> = if <[T; N]>::IS_ZST {
        any_zst_ptr::<[T; N]>()
    } else if cap == 0 {
        NonNull::dangling()
    } else {
        unsafe extern "C" {
            fn __CPROVER_array_set(dst: *mut u8, value: u8);
        }
        let layout = Layout::array::<[T; N]>(cap).unwrap();
        let raw = Global.allocate(layout).expect("allocation failed").cast::<u8>();
        unsafe { __CPROVER_array_set(raw.as_ptr(), T::bulk_init_byte(fill)) };
        raw.cast::<[T; N]>()
    };
    let k: usize = kani::any_where(|&k: &usize| k < len || (len == 0 && k == 0));
    let j: usize = kani::any();
    let sub: usize = any_up_to(N - 1);
    if !T::IS_ZST && len > 0 {
        let base = ptr.as_ptr() as *mut T;
        if j < len && j != k {
            unsafe { T::write_witness(base.add(j * N + sub), fill) };
        }
        unsafe { T::write_witness(base.add(k * N + sub), marker) };
    }
    let v: Vec<[T; N], Global> = unsafe { Vec::from_parts_in(ptr, len, cap, Global) };
    let old_ptr = v.as_ptr();
    let actual_cap = v.capacity();
    let small = witness_ok::<[T; N]>(actual_cap);
    let deep = deep_min::<[T; N]>();

    reset_drops();
    let flat = v.into_flattened();

    assert!(drops() == 0);
    assert!(flat.len() == len * N);
    assert!(flat.as_ptr() == old_ptr as *const T);
    if T::IS_ZST {
        assert!(flat.capacity() == usize::MAX);
    } else {
        assert!(flat.capacity() == actual_cap * N);
        if len > 0 {
            assert!(unsafe { (&*flat.as_ptr().add(k * N + sub)).tag() } == marker);
            if j < len && j != k {
                assert!(unsafe { (&*flat.as_ptr().add(j * N + sub)).tag() } == fill);
                T::when_non_zst(|| {
                    kani::cover(small && j > deep, "deep flattened element checked");
                });
            }
        }
    }
    kani::cover(
        small && if T::IS_ZST { len == usize::MAX / N } else { actual_cap == 0 },
        "zero capacity (or ZST max non-overflowing length)",
    );
    kani::cover(small && len == 0 && actual_cap > 0, "empty with nonzero capacity");
    kani::cover(small && len > 0 && len < actual_cap, "partially filled");
    T::when_non_zst(|| {
        kani::cover(small && len == actual_cap && actual_cap > 0, "full buffer");
    });
    kani::cover(small && len > deep, "deep length");
    kani::cover(small && k > deep && sub == N - 1, "last sub-element of a deep array");

    release_vec_buffer(flat);
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_into_flattened_u8() {
    verify_into_flattened::<u8, 3>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_into_flattened_overaligned() {
    verify_into_flattened::<OverAligned, 3>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_into_flattened_zst() {
    verify_into_flattened::<(), 3>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_into_flattened_drop_tracker() {
    verify_into_flattened::<DropTracker, 3>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_into_flattened_nonzero() {
    verify_into_flattened::<NonZero<u8>, 3>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_into_flattened_large() {
    verify_into_flattened::<LargeElem, 3>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_into_flattened_n1_u8() {
    verify_into_flattened::<u8, 1>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_into_flattened_large_n_u8() {
    verify_into_flattened::<u8, 4097>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_into_flattened_large_n_zst() {
    verify_into_flattened::<(), 4097>();
}

#[kani::proof]
#[kani::should_panic]
#[kani::stub(core::panicking::panic_nounwind_fmt, reject_ub_precondition_panic)]
#[kani::stub(core::panicking::panic_nounwind, reject_nounwind_str_panic)]
fn check_into_flattened_zst_overflow() {
    let mut v: Vec<[(); 3]> = Vec::new();
    v.len = kani::any();
    kani::assume(v.len().checked_mul(3).is_none());
    kani::cover(v.len() == usize::MAX / 3 + 1, "smallest overflowing ZST length");
    let _ = v.into_flattened();
    kani::assert(false, "into_flattened must panic on ZST length overflow");
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_into_flattened_n0_u8() {
    let len: usize = kani::any();
    let mut v: Vec<[u8; 0]> = Vec::new();
    v.len = len;
    assert!(v.capacity() == usize::MAX);

    let flat: Vec<u8> = v.into_flattened();
    assert!(flat.len() == 0);
    assert!(flat.capacity() == 0);
    assert!(flat.as_ptr().is_aligned());
    kani::cover(len == 0, "into_flattened N == 0 empty");
    kani::cover(len > 4096, "into_flattened N == 0 deep length");
    kani::cover(len == usize::MAX, "into_flattened N == 0 max ZST length");
}

// ============================================================================
// Vec iterator construction and destruction
// ============================================================================

/// Builds a `Vec<T, A>` with symbolic capacity up to `max_bytes` bytes using
/// `any_up_to` (optimal for MiniSat harnesses). Initializes 100% of `0..cap`
/// (hence every slot in `0..len` for arbitrary symbolic `len`) via
/// `__CPROVER_array_set` with `T::bulk_init_byte(fill)` so every element holds
/// a valid Rust `T` value before `Vec::from_parts_in`; then writes a typed
/// witness value at `index` so padded types still carry fresh uninitialized
/// padding bytes at the observed witness slot.
fn any_initialized_vec<T: Elem, A: Allocator>(alloc: A) -> (Vec<T, A>, usize, u8) {
    any_initialized_vec_up_to(MAX_ALLOCATION_BYTES, alloc)
}

fn any_initialized_vec_with_fill_up_to<T: Elem, A: Allocator>(
    max_bytes: usize,
    alloc: A,
) -> (Vec<T, A>, usize, u8, u8) {
    let cap = if T::IS_ZST { usize::MAX } else { any_up_to(max_bytes / mem::size_of::<T>()) };
    let len = any_up_to(cap);
    let fill = any_tag();
    let marker = kani::any_where(|&b: &u8| b != 0 && b != fill);
    let ptr = allocate_vec_buffer::<T, A>(cap, T::bulk_init_byte(fill), &alloc);
    let index = any_up_to(len.saturating_sub(1));
    if !T::IS_ZST && len != 0 {
        // SAFETY: `index < len <= cap`. Refreshes witness element at `index`.
        unsafe { T::write_witness(ptr.as_ptr().add(index), marker) };
    }
    // SAFETY: The allocation came from `alloc` and its layout matches `cap`.
    (unsafe { Vec::from_parts_in(ptr, len, cap, alloc) }, index, fill, marker)
}

fn any_initialized_vec_up_to<T: Elem, A: Allocator>(
    max_bytes: usize,
    alloc: A,
) -> (Vec<T, A>, usize, u8) {
    let (v, index, _fill, marker) = any_initialized_vec_with_fill_up_to::<T, A>(max_bytes, alloc);
    (v, index, marker)
}

fn verify_into_iter<T: Elem, A: Allocator>(alloc: A, check_alloc: impl FnOnce(&A)) {
    let (v, index, marker) = any_initialized_vec::<T, A>(alloc);
    let base = v.as_ptr();
    let len = v.len();
    let cap = v.capacity();
    let small = witness_ok::<T>(cap);

    reset_drops();
    reset_alloc_drops();
    let iter = v.into_iter();

    assert!(drops() == 0);
    assert!(alloc_drops() == 0);
    assert!(iter.buf.as_ptr().cast_const() == base);
    assert!(iter.ptr == iter.buf);
    assert!(iter.cap == cap);
    assert!(iter.len() == len);
    assert!(
        iter.end
            == if T::IS_ZST {
                ptr::without_provenance(base.addr().wrapping_add(len))
            } else {
                // SAFETY: len <= cap.
                unsafe { base.add(len) }
            }
    );
    check_alloc(iter.allocator());
    let remaining = iter.as_slice();
    assert!(remaining.len() == len);
    assert!(remaining.as_ptr() == base);
    if len != 0 {
        assert!(remaining[index].tag() == if T::IS_ZST { 0 } else { marker });
    }
    cover_vec_regimes::<T>(len, cap, small);
    kani::cover(small && index > deep_min::<T>(), "deep element available in consuming iterator");
    T::when_zst(|| {
        kani::cover(
            base != NonNull::<T>::dangling().as_ptr(),
            "into_iter accepts non-canonical aligned ZST pointer",
        );
    });

    if mem::needs_drop::<T>() {
        // Exercise the constructor independently of IntoIter's slice drop glue.
        let iter = mem::ManuallyDrop::new(iter);
        if !T::IS_ZST && cap != 0 {
            let layout = Layout::array::<T>(cap).unwrap();
            // SAFETY: This iterator owns the original allocation with this layout.
            unsafe { iter.allocator().deallocate(iter.buf.cast::<u8>(), layout) };
        }
    }
}

/// CBMC restricts pointer offsets to the bits outside the object ID. A ZST
/// Vec may carry any aligned non-null pointer (canonical dangling or
/// non-canonical from `from_raw_parts`); integer wrapping and reconstructing an
/// allocation-free pointer preserve Rust's ZST `wrapping_byte_add` semantics.
fn wrapping_byte_add_zst<T>(base: *mut T, offset: usize) -> *mut T {
    assert!(T::IS_ZST);
    assert!(!base.is_null() && base.is_aligned());
    ptr::without_provenance_mut(base.addr().wrapping_add(offset))
}

/// Pick any valid normalized start and end, then independently choose the
/// bound variants that can encode those endpoints.
fn any_valid_bounds(len: usize) -> (usize, usize, (Bound<usize>, Bound<usize>)) {
    let start = any_up_to(len);
    let end = kani::any_where(|&end: &usize| start <= end && end <= len);
    let start_bound = if start == 0 && kani::any() {
        Bound::Unbounded
    } else if start != 0 && kani::any() {
        Bound::Excluded(start - 1)
    } else {
        Bound::Included(start)
    };
    let end_bound = if end == len && kani::any() {
        Bound::Unbounded
    } else if end != 0 && kani::any() {
        Bound::Included(end - 1)
    } else {
        Bound::Excluded(end)
    };
    (start, end, (start_bound, end_bound))
}

fn cover_range(
    len: usize,
    start: usize,
    end: usize,
    bounds: (Bound<usize>, Bound<usize>),
    small: bool,
    deep: usize,
) {
    kani::cover(small && len == 0, "empty input");
    kani::cover(small && start == end && len != 0, "empty range in nonempty input");
    kani::cover(small && start == len && len != 0, "empty range at the end");
    kani::cover(small && start == 0 && 0 < end && end < len, "nonempty prefix");
    kani::cover(small && 0 < start && start < end && end == len, "nonempty suffix");
    kani::cover(small && deep < start && start < end && end < len, "deep interior range");
    kani::cover(small && start == 0 && 0 < end && end == len, "entire nonempty input");
    kani::cover(small && matches!(bounds, (Bound::Unbounded, _)), "unbounded start");
    kani::cover(small && matches!(bounds, (_, Bound::Unbounded)), "unbounded end");
    kani::cover(small && matches!(bounds, (Bound::Included(_), _)), "included start");
    kani::cover(small && matches!(bounds, (_, Bound::Included(_))), "included end");
    kani::cover(small && matches!(bounds, (Bound::Excluded(_), _)), "excluded start");
    kani::cover(small && matches!(bounds, (_, Bound::Excluded(_))), "excluded end");
}

fn any_bound() -> Bound<usize> {
    let tag: u8 = kani::any_where(|&t: &u8| t < 3);
    match tag {
        0 => Bound::Unbounded,
        1 => Bound::Included(kani::any()),
        _ => Bound::Excluded(kani::any()),
    }
}

fn bounds_are_valid(bounds: (Bound<usize>, Bound<usize>), len: usize) -> bool {
    let start = match bounds.0 {
        Bound::Unbounded => 0,
        Bound::Included(s) => s,
        Bound::Excluded(s) => match s.checked_add(1) {
            Some(v) => v,
            None => return false,
        },
    };
    let end = match bounds.1 {
        Bound::Unbounded => len,
        Bound::Included(e) => match e.checked_add(1) {
            Some(v) => v,
            None => return false,
        },
        Bound::Excluded(e) => e,
    };
    start <= end && end <= len
}

/// Generates every mathematically invalid `(Bound<usize>, Bound<usize>)` pair
/// relative to `len` (covering all 9 `(Unbounded | Included | Excluded)^2`
/// combinations, arbitrary `end > len` such as `..len+2`, `..=end` with
/// `end >= len`, arbitrary `start > len`, `start > end`, and `usize::MAX`
/// endpoint overflows).
fn any_invalid_bounds(len: usize, small: bool) -> (Bound<usize>, Bound<usize>) {
    let bounds = (any_bound(), any_bound());
    kani::assume(!bounds_are_valid(bounds, len));
    kani::cover(
        small && matches!(bounds, (Bound::Unbounded, Bound::Excluded(e)) if e == len + 1),
        "invalid range: ..len+1",
    );
    kani::cover(
        small && matches!(bounds, (Bound::Unbounded, Bound::Excluded(e)) if e > len + 1),
        "invalid range: ..end with end > len+1",
    );
    kani::cover(
        small
            && matches!(bounds, (Bound::Unbounded, Bound::Included(e)) if e >= len && e < usize::MAX),
        "invalid range: ..=end with end >= len",
    );
    kani::cover(
        small && matches!(bounds, (Bound::Included(s), Bound::Unbounded) if s > len),
        "invalid range: start.. with start > len",
    );
    kani::cover(
        small && matches!(bounds, (Bound::Unbounded, Bound::Included(usize::MAX))),
        "invalid range: included end overflow",
    );
    kani::cover(
        small && matches!(bounds, (Bound::Excluded(usize::MAX), Bound::Unbounded)),
        "invalid range: excluded start overflow",
    );
    kani::cover(
        small
            && len >= 2
            && matches!(bounds, (Bound::Included(s), Bound::Excluded(e)) if e < s && s <= len),
        "invalid range: interior start > end",
    );
    kani::cover(small && len > 4096, "invalid range on a deep vector");
    bounds
}

fn verify_drain<T: Elem>() {
    let (mut v, index, marker) = any_initialized_vec::<T, _>(Global);
    let base = v.as_ptr();
    let len = v.len();
    let cap = v.capacity();
    let small = witness_ok::<T>(cap);
    let deep = deep_min::<T>();
    let (start, end, bounds) = any_valid_bounds(len);
    let owner = &raw mut v;

    reset_drops();
    let drain = v.drain(bounds);

    assert!(drain.vec.as_ptr() == owner);
    assert!(drain.tail_start == end);
    assert!(drain.tail_len == len - end);
    let drained = drain.as_slice();
    assert!(drained.len() == end - start);
    // SAFETY: start <= len <= cap.
    assert!(drained.as_ptr() == unsafe { base.add(start) });
    if start <= index && index < end {
        assert!(drained[index - start].tag() == if T::IS_ZST { 0 } else { marker });
    }
    cover_range(len, start, end, bounds, small, deep);
    kani::cover(small && start <= index && index < end && index > deep, "deep drained element");

    // Leaking a Drain must leave only the untouched prefix accessible.
    mem::forget(drain);
    assert!(v.len() == start);
    assert!(v.capacity() == cap);
    assert!(v.as_ptr() == base);
    assert!(drops() == 0);
    if index < start {
        assert!(v[index].tag() == if T::IS_ZST { 0 } else { marker });
    }
    release_vec_buffer(v);
}

fn verify_extract_if<T: Elem>() {
    let (mut v, index, marker) = any_initialized_vec::<T, _>(Global);
    let base = v.as_ptr();
    let len = v.len();
    let cap = v.capacity();
    let small = witness_ok::<T>(cap);
    let deep = deep_min::<T>();
    let (start, end, bounds) = any_valid_bounds(len);
    if !T::IS_ZST && T::HAS_PADDING && start < end && start != index {
        let start_tag = any_tag();
        // SAFETY: `start < end <= len <= cap`.
        unsafe { T::write_witness(v.as_mut_ptr().add(start), start_tag) };
    }
    // SAFETY: start <= len <= cap, so this is in bounds or one past.
    let first_ptr = unsafe { base.add(start) };

    reset_drops();
    let mut calls = 0;
    let mut extract = v.extract_if(bounds, |value| {
        calls += 1;
        assert!(ptr::eq(value, first_ptr));
        true
    });
    assert!(extract.size_hint() == (0, Some(end - start)));
    cover_range(len, start, end, bounds, small, deep);

    if kani::any() {
        // Drop an untouched iterator. The predicate must stay lazy, and the
        // original allocation and prefix must be restored.
        drop(extract);
        assert!(calls == 0);
        assert!(drops() == 0);
        assert!(v.len() == len);
        if index < len {
            assert!(v[index].tag() == if T::IS_ZST { 0 } else { marker });
        }
        kani::cover(small && start > deep, "drop an untouched deep extraction");
    } else {
        // With an accepting predicate, a single next() takes at most one
        // step. This observes the starting cursor without consuming the range.
        let first = extract.next();
        assert!(first.is_some() == (start < end));
        if let Some(ref item) = first {
            if !T::IS_ZST && start == index {
                assert!(item.tag() == marker);
            }
        }
        mem::forget(extract);
        assert!(calls == usize::from(start < end));
        assert!(drops() == 0);
        assert!(v.is_empty());
        drop(first);
        assert!(drops() == usize::from(start < end && mem::needs_drop::<T>()));
        kani::cover(
            small && start > deep && start < end,
            "first element extracted at a deep index",
        );
        kani::cover(small && start == end, "next on an empty extraction");
    }
    assert!(v.capacity() == cap);
    assert!(v.as_ptr() == base);
    release_vec_buffer(v);
}

fn verify_drop<T: Elem>() {
    let alloc = DropAlloc(nonzero_u8(any_tag()));
    let (v, _, _) = any_initialized_vec::<T, _>(alloc);
    let base = v.as_ptr();
    let len = v.len();
    let cap = v.capacity();
    cover_vec_regimes::<T>(len, cap, witness_ok::<T>(cap));

    reset_drop_trace();
    reset_alloc_drops();
    drop(v);

    if mem::needs_drop::<T>() {
        assert!(drops() == len);
        assert!(unsafe { LAST_DROP_LEN } == len);
        assert!(unsafe { LAST_DROP_PTR } == base.addr());
    } else {
        assert!(drops() == 0);
    }
    assert!(alloc_drops() == 1);
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_into_iter_u8() {
    verify_into_iter::<u8, _>(Global, |_| {});
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_into_iter_overaligned() {
    verify_into_iter::<OverAligned, _>(Global, |_| {});
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(<*mut ()>::wrapping_byte_add, wrapping_byte_add_zst)]
fn check_into_iter_zst() {
    verify_into_iter::<(), _>(Global, |_| {});
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(<*mut AlignedZst>::wrapping_byte_add, wrapping_byte_add_zst)]
fn check_into_iter_aligned_zst() {
    verify_into_iter::<AlignedZst, _>(Global, |_| {});
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_into_iter_drop_tracker() {
    verify_into_iter::<DropTracker, _>(Global, |_| {});
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_into_iter_nonzero() {
    verify_into_iter::<NonZero<u8>, _>(Global, |_| {});
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_into_iter_large() {
    verify_into_iter::<LargeElem, _>(Global, |_| {});
}

fn verify_ref_into_iter<T: Elem>() {
    let (v, index, marker) = any_initialized_vec::<T, _>(Global);
    let base = v.as_ptr();
    let len = v.len();
    let cap = v.capacity();
    let small = witness_ok::<T>(cap);

    let iter = (&v).into_iter();
    let slice = iter.as_slice();
    assert!(slice.len() == len);
    assert!(slice.as_ptr() == base);
    if len != 0 {
        assert!(slice[index].tag() == if T::IS_ZST { 0 } else { marker });
    }
    cover_vec_regimes::<T>(len, cap, small);
    kani::cover(small && index > 4096, "deep element available in shared ref iterator");
    release_vec_buffer(v);
}

fn verify_mut_into_iter<T: Elem>() {
    let (mut v, index, marker) = any_initialized_vec::<T, _>(Global);
    let base = v.as_ptr();
    let len = v.len();
    let cap = v.capacity();
    let small = witness_ok::<T>(cap);
    let new_tag = any_tag();

    {
        let mut iter = (&mut v).into_iter();
        let slice = iter.as_mut_slice();
        assert!(slice.len() == len);
        assert!(slice.as_ptr() == base);
        if len != 0 {
            assert!(slice[index].tag() == if T::IS_ZST { 0 } else { marker });
            slice[index].set_tag(new_tag);
        }
    }
    if len != 0 {
        assert!(v[index].tag() == if T::IS_ZST { 0 } else { new_tag });
    }
    cover_vec_regimes::<T>(len, cap, small);
    kani::cover(small && index > deep_min::<T>(), "deep element mutated via mut ref iterator");
    release_vec_buffer(v);
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_ref_into_iter_u8() {
    verify_ref_into_iter::<u8>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_ref_into_iter_overaligned() {
    verify_ref_into_iter::<OverAligned>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_ref_into_iter_zst() {
    verify_ref_into_iter::<()>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_mut_into_iter_u8() {
    verify_mut_into_iter::<u8>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_mut_into_iter_overaligned() {
    verify_mut_into_iter::<OverAligned>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_mut_into_iter_zst() {
    verify_mut_into_iter::<()>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_drain_u8() {
    verify_drain::<u8>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_drain_overaligned() {
    verify_drain::<OverAligned>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_drain_zst() {
    verify_drain::<()>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_drain_drop_tracker() {
    verify_drain::<DropTracker>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_drain_nonzero() {
    verify_drain::<NonZero<u8>>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_drain_large() {
    verify_drain::<LargeElem>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_extract_if_u8() {
    verify_extract_if::<u8>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_extract_if_overaligned() {
    verify_extract_if::<OverAligned>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_extract_if_zst() {
    verify_extract_if::<()>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_extract_if_drop_tracker() {
    verify_extract_if::<DropTracker>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_extract_if_nonzero() {
    verify_extract_if::<NonZero<u8>>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_extract_if_large() {
    verify_extract_if::<LargeElem>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_drop_u8() {
    verify_drop::<u8>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_drop_overaligned() {
    verify_drop::<OverAligned>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_drop_zst() {
    verify_drop::<()>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(ptr::drop_in_place, drop_tracker_slice_stub)]
fn check_drop_drop_tracker() {
    verify_drop::<DropTracker>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_drop_nonzero() {
    verify_drop::<NonZero<u8>>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_drop_large() {
    verify_drop::<LargeElem>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_drop_aligned_zst() {
    verify_drop::<AlignedZst>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_drop_padded_niche() {
    verify_drop::<PaddedNiche>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_into_iter_drop_alloc() {
    let id = nonzero_u8(any_tag());
    verify_into_iter::<u8, _>(DropAlloc(id), |alloc| assert!(alloc.0 == id));
    assert!(alloc_drops() == 1);
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::should_panic]
#[kani::stub(core::panicking::panic_nounwind_fmt, reject_ub_precondition_panic)]
#[kani::stub(core::panicking::panic_nounwind, reject_nounwind_str_panic)]
fn check_drain_invalid_range() {
    let (mut v, _, _) = any_initialized_vec::<u8, _>(Global);
    let bounds = any_invalid_bounds(v.len(), witness_ok::<u8>(v.capacity()));
    mem::forget(v.drain(bounds));
    kani::assert(false, "drain must panic on every invalid range");
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::should_panic]
#[kani::stub(core::panicking::panic_nounwind_fmt, reject_ub_precondition_panic)]
#[kani::stub(core::panicking::panic_nounwind, reject_nounwind_str_panic)]
fn check_extract_if_invalid_range() {
    let (mut v, _, _) = any_initialized_vec::<u8, _>(Global);
    let bounds = any_invalid_bounds(v.len(), witness_ok::<u8>(v.capacity()));
    mem::forget(v.extract_if(bounds, |_| true));
    kani::assert(false, "extract_if must panic on every invalid range");
}

// ============================================================================
// 28. TryFrom<Vec<T, A>> for [T; N] (Vec::try_from)
// ============================================================================

fn verify_try_from<T: Elem, const N: usize>() {
    let alloc_id = nonzero_u8(any_tag());
    let (mut v, index, marker) = any_initialized_vec::<T, _>(DropAlloc(alloc_id));
    let base = v.as_ptr();
    let len = v.len();
    let cap = v.capacity();
    let small = witness_ok::<T>(cap);
    let deep = deep_min::<T>();
    if !T::IS_ZST && T::HAS_PADDING && len == N {
        let fill = any_tag();
        let mut i = 0;
        while i < N {
            if i != index {
                // SAFETY: `i < N == len <= cap`.
                unsafe { T::write_witness(v.as_mut_ptr().add(i), fill) };
            }
            i += 1;
        }
    }

    reset_drops();
    reset_alloc_drops();
    let res: Result<[T; N], Vec<T, DropAlloc>> = <[T; N]>::try_from(v);

    match res {
        Ok(array) => {
            assert!(len == N);
            assert!(drops() == 0);
            assert!(alloc_drops() == 1);
            if N > 0 {
                assert!(array[index].tag() == if T::IS_ZST { 0 } else { marker });
            }
            kani::cover(
                small && if T::IS_ZST { len == N } else { len == N && cap == N },
                "try_from Ok with exact capacity (or ZST)",
            );
            kani::cover(small && len == N && cap > N, "try_from Ok with spare capacity");
            kani::cover(small && len == N && cap > deep, "try_from Ok with deep spare capacity");
            drop(array);
            assert!(drops() == if mem::needs_drop::<T>() { N } else { 0 });
        }
        Err(returned) => {
            assert!(len != N);
            assert!(drops() == 0);
            assert!(alloc_drops() == 0);
            assert!(returned.len() == len);
            assert!(returned.capacity() == cap);
            assert!(returned.as_ptr() == base);
            assert!(returned.allocator().0 == alloc_id);
            if len > 0 {
                assert!(returned[index].tag() == if T::IS_ZST { 0 } else { marker });
            }
            kani::cover(
                small && if N > 0 { len < N } else { len == cap && cap > 0 },
                "try_from Err shorter than N (or full buffer for N == 0)",
            );
            kani::cover(small && len > N, "try_from Err longer than N");
            kani::cover(small && len > deep && index > deep, "try_from Err deep length");
            release_vec_buffer(returned);
            assert!(alloc_drops() == 1);
        }
    }
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_try_from_u8() {
    verify_try_from::<u8, 3>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_try_from_overaligned() {
    verify_try_from::<OverAligned, 3>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_try_from_zst() {
    verify_try_from::<(), 3>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_try_from_drop_tracker() {
    verify_try_from::<DropTracker, 3>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_try_from_nonzero() {
    verify_try_from::<NonZero<u8>, 3>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_try_from_large() {
    verify_try_from::<LargeElem, 1>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_try_from_empty_drop_tracker() {
    verify_try_from::<DropTracker, 0>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_try_from_n1_u8() {
    verify_try_from::<u8, 1>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_try_from_large_n_u8() {
    verify_try_from::<u8, 1025>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_try_from_large_n_zst() {
    verify_try_from::<(), 4097>();
}

// ============================================================================
// 29. Vec::spec_extend_from_within & 30. Vec::extend_from_within
// ============================================================================

/// Harness-local ghost state read ONLY by the pure loop-invariant / write-set
/// hooks of the real unstubbed `core::iter::adapters::zip::ZipImpl::fold` loop.
/// Every library call (`split_at_spare_mut_with_len`, `get_unchecked`,
/// `iter::zip`, `ZipImpl::fold`, `ZipImpl::get_unchecked`, `Map::fold`,
/// `Iterator::for_each`, `MaybeUninit::write`, `Clone::clone`, `*len += 1`)
/// executes verbatim with zero stubbing of executable library code.
/// Initialized to distinct non-zero sentinels to avoid `kani#5088`.
static mut EFW_LEN_PTR: *mut usize = ptr::without_provenance_mut(0x10);
static mut EFW_OLD_LEN: usize = 0x5A5A_5A5A_5A5A_5A60;
static mut EFW_COUNT: usize = 0x5A5A_5A5A_5A5A_5A61;
static mut EFW_TARGET: usize = 0x5A5A_5A5A_5A5A_5A62;
static mut EFW_EXPECTED_BYTE: u8 = 0x5A;
static mut EFW_CHECK_DST_BYTE: bool = true;
static mut EFW_DST_BYTE_PTR: *const u8 = ptr::without_provenance(0x20);
static mut EFW_SRC_BYTE_PTR: *const u8 = ptr::without_provenance(0x30);
static mut EFW_BUF_PTR: *const MaybeUninit<u8> = ptr::without_provenance(0x40);
static mut EFW_BUF_BYTES: usize = 0x5A5A_5A5A_5A5A_5A63;
static mut EFW_EXT_CELL_PTR: *const core::cell::Cell<u8> = ptr::without_provenance(0x50);
static mut EFW_DT_VEC_PTR: *const Vec<DropTracker, Global> = ptr::without_provenance(0x60);

unsafe fn verify_target_slot_written<T: Elem, const CHECK_LARGE_PAYLOAD: bool>(
    i: usize,
    target: usize,
    dst_target: *const T,
    expected_tag: u8,
    verified: &mut bool,
) {
    if i == target {
        let ok = T::IS_ZST
            || (!CHECK_LARGE_PAYLOAD && mem::size_of::<T>() > 1024)
            || unsafe { (&*dst_target).tag() } == expected_tag;
        assert!(ok);
        *verified = true;
    }
}

/// Pure loop invariant for `Vec::<DropTracker>::extend_from_within` executing
/// the real unstubbed `reserve()` + `spec_extend_from_within` + `ZipImpl::fold`:
/// proves exact length progression across both in-place and growing
/// reallocation paths without stubbing `spec_extend_from_within` or `ZipImpl::fold`
/// (pointwise copied-slot publication is proved in
/// `check_spec_extend_from_within_drop_tracker`).
fn efw_zip_fold_inv_dt_extend(i: usize, len: usize) -> bool {
    unsafe {
        let v = &*EFW_DT_VEC_PTR;
        len == EFW_COUNT && v.len == core::intrinsics::wrapping_add(EFW_OLD_LEN, i)
    }
}

/// Pure write-set hook for `Vec::<DropTracker>::extend_from_within`: declares
/// the post-`reserve()` spare slice `v.as_ptr()[old_len .. old_len + count]`.
fn efw_zip_fold_mod_buf_dt_extend() -> *const [MaybeUninit<u8>] {
    unsafe {
        let count = EFW_COUNT;
        if count > 0 {
            let v = &*EFW_DT_VEC_PTR;
            let spare = core::intrinsics::offset(
                v.as_ptr() as *const MaybeUninit<u8>,
                EFW_OLD_LEN as isize,
            );
            ptr::slice_from_raw_parts(spare, count)
        } else {
            ptr::slice_from_raw_parts(ptr::dangling(), 0)
        }
    }
}

/// Pure loop invariant for the real `ZipImpl::fold` inside
/// `default unsafe fn spec_extend_from_within` across all non-mutating `Clone`
/// types (`DropTracker`, `ZstClone`, `OverAlignedClone`, `PaddedNicheClone`,
/// `NonZeroClone`, `LargeElemClone`). Uses only raw pointer reads and
/// `core::intrinsics::wrapping_add` (avoiding `kani#4796`).
fn efw_zip_fold_inv(i: usize, len: usize) -> bool {
    unsafe {
        let cur_len = *EFW_LEN_PTR;
        let old_len = EFW_OLD_LEN;
        let target = EFW_TARGET;
        let expected = EFW_EXPECTED_BYTE;
        len == EFW_COUNT
            && cur_len == core::intrinsics::wrapping_add(old_len, i)
            && (!EFW_CHECK_DST_BYTE || len == 0 || i <= target || *EFW_DST_BYTE_PTR == expected)
    }
}

/// Pure write-set hook for `ZipImpl::fold`: declares `&self.len` (`8` bytes).
fn efw_zip_fold_mod_len() -> *const [MaybeUninit<u8>] {
    unsafe {
        ptr::slice_from_raw_parts(EFW_LEN_PTR as *const MaybeUninit<u8>, mem::size_of::<usize>())
    }
}

/// Pure write-set hook for `ZipImpl::fold`: declares the destination spare slice
/// (or full buffer for interior-mutating `SourceCellClone`).
fn efw_zip_fold_mod_buf() -> *const [MaybeUninit<u8>] {
    unsafe { ptr::slice_from_raw_parts(EFW_BUF_PTR, EFW_BUF_BYTES) }
}

/// Pure loop invariant for interior-mutating `SourceCellClone`: proves that at
/// arbitrary symbolic `target < count`, `this[start + target]` holds its initial
/// byte before step `target`, increments by 1 at step `target`, and writes the
/// pre-increment value into `spare[target]`.
fn efw_zip_fold_inv_source_cell(i: usize, len: usize) -> bool {
    unsafe {
        let cur_len = *EFW_LEN_PTR;
        let old_len = EFW_OLD_LEN;
        let target = EFW_TARGET;
        let init_val = EFW_EXPECTED_BYTE;
        let bumped = core::intrinsics::wrapping_add(init_val, 1u8);
        len == EFW_COUNT
            && cur_len == core::intrinsics::wrapping_add(old_len, i)
            && (len == 0
                || if i <= target {
                    *EFW_SRC_BYTE_PTR == init_val
                } else {
                    *EFW_SRC_BYTE_PTR == bumped && *EFW_DST_BYTE_PTR == init_val
                })
    }
}

/// Pure loop invariant for external-`Cell` `ExternalCellClone`: proves the
/// external `Cell<u8>` outside `Vec` is incremented on every iteration and
/// `spare[target]` receives the exact copied byte.
fn efw_zip_fold_inv_external_cell(i: usize, len: usize) -> bool {
    unsafe {
        let cur_len = *EFW_LEN_PTR;
        let old_len = EFW_OLD_LEN;
        let target = EFW_TARGET;
        let expected = EFW_EXPECTED_BYTE;
        let ext_val = *(EFW_EXT_CELL_PTR as *const u8);
        len == EFW_COUNT
            && cur_len == core::intrinsics::wrapping_add(old_len, i)
            && ext_val == (i as u8)
            && (len == 0 || i <= target || *EFW_DST_BYTE_PTR == expected)
    }
}

/// Pure write-set hook declaring the external stack `Cell<u8>` (`1` byte).
fn efw_zip_fold_mod_ext_cell() -> *const [MaybeUninit<u8>] {
    unsafe { ptr::slice_from_raw_parts(EFW_EXT_CELL_PTR as *const MaybeUninit<u8>, 1) }
}

/// Non-`TrivialClone` representative types covering all Issue `#734` layout,
/// alignment, stride, niche, padding, ZST, and interior/external `Cell` axes on
/// the `default unsafe fn spec_extend_from_within<T: Clone>` path.
struct ZstClone;

impl Clone for ZstClone {
    fn clone(&self) -> Self {
        ZstClone
    }
}

impl Elem for ZstClone {
    fn from_tag(_b: u8) -> Self {
        ZstClone
    }
    fn tag(&self) -> u8 {
        0
    }
    fn when_non_zst(_f: impl FnOnce()) {}
    fn when_zst(f: impl FnOnce()) {
        f();
    }
}

#[repr(align(16))]
struct OverAlignedClone(u8);

impl Clone for OverAlignedClone {
    fn clone(&self) -> Self {
        OverAlignedClone(self.0)
    }
}

impl Elem for OverAlignedClone {
    const HAS_PADDING: bool = true;
    fn from_tag(b: u8) -> Self {
        OverAlignedClone(b)
    }
    fn tag(&self) -> u8 {
        self.0
    }
    unsafe fn write_witness(dst: *mut Self, tag: u8) {
        unsafe { ptr::write(&raw mut (*dst).0, tag) };
    }
    fn set_tag(&mut self, tag: u8) {
        self.0 = tag;
    }
}

/// Multi-field non-`TrivialClone` type with interior padding (3 bytes) and a
/// `NonZero<u8>` niche (size 8, align 4).
#[repr(C)]
struct PaddedNicheClone(NonZero<u8>, u32);

impl Clone for PaddedNicheClone {
    fn clone(&self) -> Self {
        PaddedNicheClone(self.0, self.1)
    }
}

impl Elem for PaddedNicheClone {
    const HAS_PADDING: bool = true;
    fn from_tag(b: u8) -> Self {
        PaddedNicheClone(nonzero_u8(b), b as u32)
    }
    fn tag(&self) -> u8 {
        self.0.get()
    }
}

#[repr(transparent)]
struct NonZeroClone(NonZero<u8>);

impl Clone for NonZeroClone {
    fn clone(&self) -> Self {
        NonZeroClone(self.0)
    }
}

impl Elem for NonZeroClone {
    fn from_tag(b: u8) -> Self {
        NonZeroClone(nonzero_u8(b))
    }
    fn tag(&self) -> u8 {
        self.0.get()
    }
}

#[repr(align(2048))]
struct LargeElemClone(u8);

impl Clone for LargeElemClone {
    fn clone(&self) -> Self {
        LargeElemClone(self.0)
    }
}

impl Elem for LargeElemClone {
    const HAS_PADDING: bool = true;
    fn from_tag(b: u8) -> Self {
        LargeElemClone(b)
    }
    fn tag(&self) -> u8 {
        self.0
    }
    unsafe fn write_witness(dst: *mut Self, tag: u8) {
        unsafe { ptr::write(&raw mut (*dst).0, tag) };
    }
    fn set_tag(&mut self, tag: u8) {
        self.0 = tag;
    }
    fn when_readable(_f: impl FnOnce()) {}
}

/// Non-zero sentinels for `model_copy_nonoverlapping_witness` (universal
/// symbolic written-slot verification for `TrivialClone::spec_extend_from_within`
/// and `extend_from_within`, avoiding CBMC's same-object `memcpy` array blowup
/// while checking all `ptr::copy_nonoverlapping` safety preconditions and
/// writing only inside `dst[0..count]` so `#[kani::proof_for_contract]` passes).
static mut COPY_TARGET: usize = 0x5A5A_5A5A_5A5A_5A67;
static mut COPY_BYTE_OFF: usize = 0x5A5A_5A5A_5A5A_5A68;

/// Refinement-checked model of `core::ptr::copy_nonoverlapping` for unbounded
/// written-slot verification: asserts every documented safety precondition
/// (non-null, alignment, `isize::MAX` byte count, `can_dereference`, `can_write`,
/// non-overlapping ranges) and copies the universal symbolic byte
/// `(COPY_TARGET, COPY_BYTE_OFF)` from `src` into `dst`.
unsafe fn model_copy_nonoverlapping_witness<T>(src: *const T, dst: *mut T, count: usize) {
    assert!(!src.is_null() && src.is_aligned());
    assert!(!dst.is_null() && dst.is_aligned());
    let byte_len = count.checked_mul(mem::size_of::<T>()).expect("copy byte count overflow");
    assert!(byte_len <= isize::MAX as usize);
    if byte_len > 0 {
        assert!(kani::mem::can_dereference(ptr::slice_from_raw_parts(src, count)));
        assert!(kani::mem::can_write(ptr::slice_from_raw_parts_mut(dst, count)));
        let s_addr = src.addr();
        let d_addr = dst.addr();
        let non_overlap = !kani::mem::same_allocation(src, dst)
            || s_addr.checked_add(byte_len).is_some_and(|s_end| s_end <= d_addr)
            || d_addr.checked_add(byte_len).is_some_and(|d_end| d_end <= s_addr);
        assert!(non_overlap);
        let target = unsafe { COPY_TARGET };
        let byte_off = unsafe { COPY_BYTE_OFF };
        if target < count && byte_off < mem::size_of::<T>() {
            unsafe {
                let b = *((src.add(target) as *const u8).add(byte_off));
                *((dst.add(target) as *mut u8).add(byte_off)) = b;
            }
        }
    }
}

fn verify_spec_extend_from_within<T: Elem + Clone>() {
    let (mut v, index, _fill, _marker) =
        any_initialized_vec_with_fill_up_to::<T, _>(MAX_ALLOCATION_BYTES, Global);
    let old_ptr = v.as_ptr();
    let old_len = v.len();
    let old_cap = v.capacity();
    let small = witness_ok::<T>(old_cap);
    let deep = deep_min::<T>();

    let start = any_up_to(old_len);
    let end =
        kani::any_where(|&e: &usize| start <= e && e <= old_len && e - start <= old_cap - old_len);
    let count = end - start;
    reset_drops();

    // SAFETY: `start <= end <= old_len` and `old_cap - old_len >= end - start`.
    unsafe { v.spec_extend_from_within(start..end) };

    assert!(drops() == 0);
    assert!(v.len() == old_len + count);
    assert!(v.capacity() == old_cap);
    assert!(v.as_ptr() == old_ptr);

    kani::cover(small && old_len == 0 && count == 0, "spec_extend_from_within empty vec");
    kani::cover(small && old_len > 0 && count == 0, "spec_extend_from_within empty range");
    kani::cover(
        small && count > 0 && count == old_cap - old_len,
        "spec_extend_from_within fills exact spare capacity",
    );
    kani::cover(
        small && count > 0 && count < old_cap - old_len,
        "spec_extend_from_within leaves spare capacity",
    );
    kani::cover(
        small && start == 0 && end == old_len && count > 0,
        "spec_extend_from_within entire vec",
    );
    kani::cover(
        small && start > deep && count > 0 && end < old_len,
        "spec_extend_from_within deep interior range",
    );
    kani::cover(
        small && start <= index && index < end && index > deep,
        "spec_extend_from_within deep copied marker",
    );

    release_vec_buffer(v);
}

/// Controls whether `verify_spec_extend_from_within_clone` verifies pointwise
/// destination-byte publication inside `efw_zip_fold_inv` (enabled for 1-byte
/// `DropTracker` and `NonZeroClone`; skipped for multi-byte padded/strided
/// `OverAlignedClone`, `PaddedNicheClone`, `LargeElemClone`, and ZST `ZstClone`
/// so CBMC does not build multi-byte symbolic-offset `byte_update` chains inside
/// the loop invariant and no dead `kani::cover` properties are emitted).
trait EfwDstMode {
    const CHECK_DST: bool;
    fn when_checked(f: impl FnOnce());
}

struct CheckDst;
impl EfwDstMode for CheckDst {
    const CHECK_DST: bool = true;
    fn when_checked(f: impl FnOnce()) {
        f();
    }
}

struct SkipDst;
impl EfwDstMode for SkipDst {
    const CHECK_DST: bool = false;
    fn when_checked(_f: impl FnOnce()) {}
}

/// Unbounded verifier for the default `T: Clone` (`!TrivialClone`) path of
/// `Vec::spec_extend_from_within`, executing the real unstubbed
/// `core::iter::adapters::zip::ZipImpl::fold` loop across arbitrary lengths up
/// to `MAX_ALLOCATION_BYTES` (or `usize::MAX` for ZSTs). Under `CheckDst`
/// (`DropTracker`, `NonZeroClone`), also verifies source preservation and
/// pointwise copied-slot publication at arbitrary symbolic `target`.
fn verify_spec_extend_from_within_clone<T: Elem + Clone, M: EfwDstMode>() {
    let (mut v, index, fill, marker) =
        any_initialized_vec_with_fill_up_to::<T, _>(MAX_ALLOCATION_BYTES, Global);
    let old_ptr = v.as_ptr();
    let old_len = v.len();
    let old_cap = v.capacity();
    let small = witness_ok::<T>(old_cap);
    let deep = deep_min::<T>();

    let start = any_up_to(old_len);
    let end =
        kani::any_where(|&e: &usize| start <= e && e <= old_len && e - start <= old_cap - old_len);
    let count = end - start;
    let target = any_up_to(count.saturating_sub(1));
    // Compute expected byte purely scalarly (avoiding a 52-bit symbolic array
    // read before the loop that bloats CBMC's byte_extract/byte_update chain).
    let expected_byte = if M::CHECK_DST && !T::IS_ZST && count > 0 {
        unsafe {
            *(v.as_mut_ptr().add(old_len + target) as *mut MaybeUninit<u8>) = MaybeUninit::uninit();
        }
        if start + target == index { marker } else { T::bulk_init_byte(fill) }
    } else {
        0
    };

    unsafe {
        EFW_LEN_PTR = &raw mut v.len;
        EFW_OLD_LEN = old_len;
        EFW_COUNT = count;
        EFW_TARGET = target;
        EFW_EXPECTED_BYTE = expected_byte;
        EFW_CHECK_DST_BYTE = M::CHECK_DST && !T::IS_ZST;
        EFW_DST_BYTE_PTR = if M::CHECK_DST && !T::IS_ZST && count > 0 {
            v.as_ptr().add(old_len + target) as *const u8
        } else {
            ptr::dangling()
        };
        EFW_BUF_PTR = if !T::IS_ZST && count > 0 {
            v.as_ptr().add(old_len).cast::<MaybeUninit<u8>>()
        } else {
            ptr::dangling()
        };
        EFW_BUF_BYTES = count * mem::size_of::<T>();
    }
    reset_drops();

    // SAFETY: `start <= end <= old_len` and `old_cap - old_len >= end - start`.
    unsafe { v.spec_extend_from_within(start..end) };

    assert!(drops() == 0);
    assert!(v.len() == old_len + count);
    assert!(v.capacity() == old_cap);
    assert!(v.as_ptr() == old_ptr);
    if M::CHECK_DST && !T::IS_ZST && old_len > 0 {
        assert!(unsafe { (&*v.as_ptr().add(index)).tag() } == marker);
    }
    if M::CHECK_DST && !T::IS_ZST && count > 0 {
        let written = unsafe { *(v.as_ptr().add(old_len + target) as *const u8) };
        assert!(written == expected_byte);
    }

    M::when_checked(|| {
        T::when_non_zst(|| {
            kani::cover(
                small && count > deep && target > deep && start + target == index,
                "default spec_extend_from_within deep copied marker verified at target",
            );
        });
    });
    kani::cover(small && old_len > 0 && count == 0, "default spec_extend_from_within empty range");
    kani::cover(
        small && count > 0 && count == old_cap - old_len,
        "default spec_extend_from_within fills exact spare capacity",
    );
    T::when_zst(|| {
        kani::cover(
            old_len > 4096 && count > 4096 && old_len + count == usize::MAX,
            "default spec_extend_from_within ZST reaches usize::MAX",
        );
    });

    release_vec_buffer(v);
}

#[kani::proof_for_contract(<Vec<u8> as ExtendFromWithinSpec>::spec_extend_from_within)]
#[kani::solver(minisat)]
fn check_spec_extend_from_within_u8() {
    verify_spec_extend_from_within::<u8>();
}

#[kani::proof_for_contract(<Vec<OverAligned> as ExtendFromWithinSpec>::spec_extend_from_within)]
#[kani::solver(minisat)]
fn check_spec_extend_from_within_overaligned() {
    verify_spec_extend_from_within::<OverAligned>();
}

#[kani::proof_for_contract(<Vec<()> as ExtendFromWithinSpec>::spec_extend_from_within)]
#[kani::solver(minisat)]
fn check_spec_extend_from_within_zst() {
    verify_spec_extend_from_within::<()>();
}

#[kani::proof_for_contract(<Vec<DropTracker> as ExtendFromWithinSpec>::spec_extend_from_within)]
#[kani::solver(minisat)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_invariant, efw_zip_fold_inv)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_modifies_0, efw_zip_fold_mod_len)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_modifies_1, efw_zip_fold_mod_buf)]
fn check_spec_extend_from_within_drop_tracker() {
    verify_spec_extend_from_within_clone::<DropTracker, CheckDst>();
}

#[kani::proof_for_contract(<Vec<ZstClone> as ExtendFromWithinSpec>::spec_extend_from_within)]
#[kani::solver(minisat)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_invariant, efw_zip_fold_inv)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_modifies_0, efw_zip_fold_mod_len)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_modifies_1, efw_zip_fold_mod_buf)]
fn check_spec_extend_from_within_zst_clone() {
    verify_spec_extend_from_within_clone::<ZstClone, SkipDst>();
}

#[kani::proof_for_contract(<Vec<OverAlignedClone> as ExtendFromWithinSpec>::spec_extend_from_within)]
#[kani::solver(minisat)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_invariant, efw_zip_fold_inv)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_modifies_0, efw_zip_fold_mod_len)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_modifies_1, efw_zip_fold_mod_buf)]
fn check_spec_extend_from_within_overaligned_clone() {
    verify_spec_extend_from_within_clone::<OverAlignedClone, SkipDst>();
}

#[kani::proof_for_contract(<Vec<PaddedNicheClone> as ExtendFromWithinSpec>::spec_extend_from_within)]
#[kani::solver(minisat)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_invariant, efw_zip_fold_inv)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_modifies_0, efw_zip_fold_mod_len)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_modifies_1, efw_zip_fold_mod_buf)]
fn check_spec_extend_from_within_padded_niche_clone() {
    verify_spec_extend_from_within_clone::<PaddedNicheClone, SkipDst>();
}

#[kani::proof_for_contract(<Vec<NonZeroClone> as ExtendFromWithinSpec>::spec_extend_from_within)]
#[kani::solver(minisat)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_invariant, efw_zip_fold_inv)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_modifies_0, efw_zip_fold_mod_len)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_modifies_1, efw_zip_fold_mod_buf)]
fn check_spec_extend_from_within_nonzero_clone() {
    verify_spec_extend_from_within_clone::<NonZeroClone, CheckDst>();
}

#[kani::proof_for_contract(<Vec<LargeElemClone> as ExtendFromWithinSpec>::spec_extend_from_within)]
#[kani::solver(minisat)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_invariant, efw_zip_fold_inv)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_modifies_0, efw_zip_fold_mod_len)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_modifies_1, efw_zip_fold_mod_buf)]
fn check_spec_extend_from_within_large_clone() {
    verify_spec_extend_from_within_clone::<LargeElemClone, SkipDst>();
}

/// Legal `Clone` impl that mutates interior `Cell<u8>` state inside the source
/// element being cloned (verifies default `spec_extend_from_within` contract
/// unboundedly without over-constraining writes).
#[repr(transparent)]
struct SourceCellClone(core::cell::Cell<u8>);

impl Clone for SourceCellClone {
    fn clone(&self) -> Self {
        let prev = self.0.get();
        self.0.set(prev.wrapping_add(1));
        Self(core::cell::Cell::new(prev))
    }
}

impl Elem for SourceCellClone {
    fn from_tag(b: u8) -> Self {
        SourceCellClone(core::cell::Cell::new(b))
    }
    fn tag(&self) -> u8 {
        self.0.get()
    }
}

#[kani::proof_for_contract(<Vec<SourceCellClone> as ExtendFromWithinSpec>::spec_extend_from_within)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_invariant, efw_zip_fold_inv_source_cell)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_modifies_0, efw_zip_fold_mod_len)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_modifies_1, efw_zip_fold_mod_buf)]
fn check_spec_extend_from_within_source_cell_clone() {
    let (mut v, index, fill, marker) =
        any_initialized_vec_with_fill_up_to::<SourceCellClone, _>(MAX_ALLOCATION_BYTES, Global);
    let old_ptr = v.as_ptr();
    let old_len = v.len();
    let old_cap = v.capacity();
    let small = witness_ok::<SourceCellClone>(old_cap);
    let deep = deep_min::<SourceCellClone>();

    let start = any_up_to(old_len);
    let end =
        kani::any_where(|&e: &usize| start <= e && e <= old_len && e - start <= old_cap - old_len);
    let count = end - start;
    let target = any_up_to(count.saturating_sub(1));
    let init_val = if count > 0 {
        unsafe { SourceCellClone::poison_spare(v.as_mut_ptr().add(old_len + target)) };
        if start + target == index { marker } else { fill }
    } else {
        0
    };

    unsafe {
        EFW_LEN_PTR = &raw mut v.len;
        EFW_OLD_LEN = old_len;
        EFW_COUNT = count;
        EFW_TARGET = target;
        EFW_EXPECTED_BYTE = init_val;
        EFW_SRC_BYTE_PTR =
            if count > 0 { v.as_ptr().add(start + target) as *const u8 } else { ptr::dangling() };
        EFW_DST_BYTE_PTR =
            if count > 0 { v.as_ptr().add(old_len + target) as *const u8 } else { ptr::dangling() };
        // Full `0..old_cap` buffer because `SourceCellClone::clone` mutates
        // `Cell<u8>` slots inside `this[start..end]` as well as writing `spare`.
        EFW_BUF_PTR =
            if old_cap > 0 { v.as_ptr().cast::<MaybeUninit<u8>>() } else { ptr::dangling() };
        EFW_BUF_BYTES = old_cap * mem::size_of::<SourceCellClone>();
    }

    unsafe { v.spec_extend_from_within(start..end) };

    assert!(v.len() == old_len + count);
    assert!(v.capacity() == old_cap);
    assert!(v.as_ptr() == old_ptr);
    if count > 0 {
        assert!(unsafe { (&*v.as_ptr().add(start + target)).tag() } == init_val.wrapping_add(1));
        assert!(unsafe { (&*v.as_ptr().add(old_len + target)).tag() } == init_val);
        kani::cover(
            small && count > deep && target > deep,
            "source Cell clone mutates deep source element and copies pre-bump value",
        );
    }
    kani::cover(small && count == 0 && old_len > 0, "source Cell clone empty range");
    release_vec_buffer(v);
}

/// Legal `Clone` impl that mutates an external stack `Cell<u8>` located
/// completely outside the `Vec` allocation.
#[repr(transparent)]
struct ExternalCellClone(u8);

impl Clone for ExternalCellClone {
    fn clone(&self) -> Self {
        // SAFETY: `EFW_EXT_CELL_PTR` points to a live stack `Cell<u8>` owned by the harness.
        let c = unsafe { &*EFW_EXT_CELL_PTR };
        c.set(c.get().wrapping_add(1));
        Self(self.0)
    }
}

impl Elem for ExternalCellClone {
    fn from_tag(b: u8) -> Self {
        ExternalCellClone(b)
    }
    fn tag(&self) -> u8 {
        self.0
    }
}

/// Plain unbounded `#[kani::proof]` verifying that unchanged default
/// `spec_extend_from_within` safely handles a legal `Clone` impl mutating an
/// external `Cell<u8>` completely outside the `Vec` allocation across arbitrary
/// lengths up to `MAX_ALLOCATION_BYTES`. (In local Kani 0.68.0 verification,
/// `contract.rs:186-233` requires closed-world pointer targets in
/// `#[kani::modifies]` and cannot express writes to opaque external objects
/// reached through generic `T: Clone`, so this runs as `#[kani::proof]`.)
#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_invariant, efw_zip_fold_inv_external_cell)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_modifies_0, efw_zip_fold_mod_len)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_modifies_1, efw_zip_fold_mod_buf)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_modifies_2, efw_zip_fold_mod_ext_cell)]
fn check_spec_extend_from_within_external_cell_clone() {
    let ext = core::cell::Cell::new(0u8);
    let (mut v, index, fill, marker) =
        any_initialized_vec_with_fill_up_to::<ExternalCellClone, _>(MAX_ALLOCATION_BYTES, Global);
    let old_ptr = v.as_ptr();
    let old_len = v.len();
    let old_cap = v.capacity();
    let small = witness_ok::<ExternalCellClone>(old_cap);
    let deep = deep_min::<ExternalCellClone>();

    let start = any_up_to(old_len);
    let end =
        kani::any_where(|&e: &usize| start <= e && e <= old_len && e - start <= old_cap - old_len);
    let count = end - start;
    let target = any_up_to(count.saturating_sub(1));
    let expected = if count > 0 {
        unsafe { ExternalCellClone::poison_spare(v.as_mut_ptr().add(old_len + target)) };
        if start + target == index { marker } else { fill }
    } else {
        0
    };

    unsafe {
        EFW_EXT_CELL_PTR = &raw const ext;
        EFW_LEN_PTR = &raw mut v.len;
        EFW_OLD_LEN = old_len;
        EFW_COUNT = count;
        EFW_TARGET = target;
        EFW_EXPECTED_BYTE = expected;
        EFW_DST_BYTE_PTR =
            if count > 0 { v.as_ptr().add(old_len + target) as *const u8 } else { ptr::dangling() };
        EFW_BUF_PTR = if count > 0 {
            v.as_ptr().add(old_len).cast::<MaybeUninit<u8>>()
        } else {
            ptr::dangling()
        };
        EFW_BUF_BYTES = count * mem::size_of::<ExternalCellClone>();
    }

    unsafe { v.spec_extend_from_within(start..end) };

    assert!(v.len() == old_len + count);
    assert!(v.capacity() == old_cap);
    assert!(v.as_ptr() == old_ptr);
    assert!(ext.get() == (count as u8));
    if count > 0 {
        assert!(unsafe { (&*v.as_ptr().add(old_len + target)).tag() } == expected);
        kani::cover(
            small && count > deep && target > deep,
            "external Cell clone increments outside-Vec Cell across deep unbounded range",
        );
    }
    kani::cover(small && count == 0 && old_len > 0, "external Cell clone empty range");
    release_vec_buffer(v);
}

/// Regression guard proving that the default `Zip::<(), ()>::kani_fold_*` hooks
/// (`true` + empty write-set slices) verify an unstubbed pure `Fn` fold over
/// immutable slices that does not assert on `accum` at arbitrary unbounded
/// lengths (stateful `FnMut` closures, mutable targets, stateful `Map` adapters,
/// and assertions on the returned `accum` fail assigns/postcondition checks
/// loudly unless the hooks are stubbed).
#[kani::proof]
#[kani::solver(minisat)]
fn check_zip_fold_default_caller_unmodified() {
    let (a, _, _, _) = any_initialized_vec_with_fill_up_to::<u8, _>(MAX_ALLOCATION_BYTES, Global);
    let (b, _, _, _) = any_initialized_vec_with_fill_up_to::<u8, _>(MAX_ALLOCATION_BYTES, Global);
    let small = witness_ok::<u8>(a.capacity()) && witness_ok::<u8>(b.capacity());
    let _sum =
        a.iter().zip(b.iter()).fold(0u8, |acc, (&x, &y)| acc.wrapping_add(x).wrapping_add(y));
    kani::cover(small && a.len() > 4096 && b.len() > 4096, "unstubbed Zip::fold deep slices");
    release_vec_buffer(a);
    release_vec_buffer(b);
}

#[kani::proof_for_contract(<Vec<NonZero<u8>> as ExtendFromWithinSpec>::spec_extend_from_within)]
#[kani::solver(minisat)]
fn check_spec_extend_from_within_nonzero() {
    verify_spec_extend_from_within::<NonZero<u8>>();
}

#[kani::proof_for_contract(<Vec<PaddedNiche> as ExtendFromWithinSpec>::spec_extend_from_within)]
#[kani::solver(minisat)]
fn check_spec_extend_from_within_padded_niche() {
    verify_spec_extend_from_within::<PaddedNiche>();
}

#[kani::proof_for_contract(<Vec<LargeElem> as ExtendFromWithinSpec>::spec_extend_from_within)]
#[kani::solver(minisat)]
fn check_spec_extend_from_within_large() {
    verify_spec_extend_from_within::<LargeElem>();
}

/// Unbounded written-slot publication verifier for `TrivialClone::spec_extend_from_within`:
/// poisons an arbitrary symbolic destination spare slot `old_len + target` and
/// proves via the refinement-checked `model_copy_nonoverlapping_witness` that
/// `ptr::copy_nonoverlapping` is invoked with exact `(src, dst, count)` and
/// writes the exact source byte into `old_len + target` (killing copy-deletion
/// and wrong-offset/count mutants).
fn verify_spec_extend_from_within_writes_slots<T: Elem + TrivialClone>() {
    let (mut v, index, fill, marker) =
        any_initialized_vec_with_fill_up_to::<T, _>(MAX_ALLOCATION_BYTES, Global);
    let old_ptr = v.as_ptr();
    let old_len = v.len();
    let old_cap = v.capacity();
    let small = witness_ok::<T>(old_cap);
    let deep = deep_min::<T>();

    let start = any_up_to(old_len);
    let end =
        kani::any_where(|&e: &usize| start <= e && e <= old_len && e - start <= old_cap - old_len);
    let count = end - start;
    let target = any_up_to(count.saturating_sub(1));
    let byte_off: usize =
        if T::IS_ZST || T::HAS_PADDING { 0 } else { any_up_to(mem::size_of::<T>() - 1) };
    let expected_new_tag = if !T::IS_ZST && count > 0 {
        unsafe { T::poison_spare(v.as_mut_ptr().add(old_len + target)) };
        if start + target == index { marker } else { T::bulk_init_byte(fill) }
    } else {
        0
    };
    let expected_byte = if !T::IS_ZST && count > 0 {
        unsafe { *((v.as_ptr().add(start + target) as *const u8).add(byte_off)) }
    } else {
        0
    };

    unsafe {
        COPY_TARGET = target;
        COPY_BYTE_OFF = byte_off;
    }

    // SAFETY: `start <= end <= old_len` and `old_cap - old_len >= end - start`.
    unsafe { v.spec_extend_from_within(start..end) };

    assert!(v.len() == old_len + count);
    assert!(v.capacity() == old_cap);
    assert!(v.as_ptr() == old_ptr);
    if !T::IS_ZST && old_len > 0 {
        assert!(unsafe { (&*v.as_ptr().add(index)).tag() } == marker);
    }
    if !T::IS_ZST && count > 0 {
        let written_byte =
            unsafe { *((v.as_ptr().add(old_len + target) as *const u8).add(byte_off)) };
        assert!(written_byte == expected_byte);
        if byte_off == 0 {
            assert!(unsafe { (&*v.as_ptr().add(old_len + target)).tag() } == expected_new_tag);
        }
        kani::cover(
            small && count > deep && target > deep,
            "spec_extend_from_within TrivialClone newly published deep slot verified",
        );
        kani::cover(
            small && start + target == index,
            "spec_extend_from_within TrivialClone copied marker verified at target",
        );
    }
    release_vec_buffer(v);
}

#[kani::proof_for_contract(<Vec<u8> as ExtendFromWithinSpec>::spec_extend_from_within)]
#[kani::stub(ptr::copy_nonoverlapping, model_copy_nonoverlapping_witness)]
fn check_spec_extend_from_within_writes_slots_u8() {
    verify_spec_extend_from_within_writes_slots::<u8>();
}

#[kani::proof_for_contract(<Vec<OverAligned> as ExtendFromWithinSpec>::spec_extend_from_within)]
#[kani::stub(ptr::copy_nonoverlapping, model_copy_nonoverlapping_witness)]
fn check_spec_extend_from_within_writes_slots_overaligned() {
    verify_spec_extend_from_within_writes_slots::<OverAligned>();
}

#[kani::proof_for_contract(<Vec<LargeElem> as ExtendFromWithinSpec>::spec_extend_from_within)]
#[kani::stub(ptr::copy_nonoverlapping, model_copy_nonoverlapping_witness)]
fn check_spec_extend_from_within_writes_slots_large() {
    verify_spec_extend_from_within_writes_slots::<LargeElem>();
}

fn verify_extend_from_within<T: Elem + Clone>() {
    let (mut v, index, _fill, _marker) =
        any_initialized_vec_with_fill_up_to::<T, _>(MAX_ALLOCATION_BYTES, Global);
    let old_ptr = v.as_ptr();
    let old_len = v.len();
    let old_cap = v.capacity();
    let small = witness_ok::<T>(old_cap);
    let deep = deep_min::<T>();
    let (start, end, bounds) = any_valid_bounds(old_len);
    let count = end - start;
    kani::assume(fits_cbmc_growth::<T>(old_len, old_cap, count));

    reset_drops();
    v.extend_from_within(bounds);

    assert!(drops() == 0);
    assert!(v.len() == old_len + count);
    assert!(v.capacity() >= old_len + count);
    let grow_ok = if count <= old_cap - old_len {
        v.capacity() == old_cap && v.as_ptr() == old_ptr
    } else {
        v.capacity() > old_cap
    };
    assert!(grow_ok);

    cover_range(old_len, start, end, bounds, small, deep);
    kani::cover(
        small && count <= old_cap - old_len && count > 0 && old_len > deep,
        "extend_from_within in-place deep spare capacity",
    );
    T::when_non_zst(|| {
        kani::cover(
            small && count > old_cap - old_len && old_len > deep && count > 0,
            "extend_from_within grows deep buffer",
        );
    });
    T::when_zst(|| {
        kani::cover(small && old_len > 4096 && count > 4096, "extend_from_within ZST deep range");
    });
    kani::cover(
        small && start <= index && index < end && index > deep,
        "extend_from_within deep copied marker",
    );

    release_vec_buffer(v);
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_extend_from_within_u8() {
    verify_extend_from_within::<u8>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_extend_from_within_overaligned() {
    verify_extend_from_within::<OverAligned>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_extend_from_within_zst() {
    verify_extend_from_within::<()>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_extend_from_within_large() {
    verify_extend_from_within::<LargeElem>();
}

/// Unbounded written-slot publication verifier for `Vec::extend_from_within` on
/// `TrivialClone` (both in-place and growing reallocation paths) via the
/// refinement-checked `model_copy_nonoverlapping_witness`.
fn verify_extend_from_within_writes_slots<T: Elem + TrivialClone>() {
    let (mut v, index, fill, marker) =
        any_initialized_vec_with_fill_up_to::<T, _>(MAX_ALLOCATION_BYTES, Global);
    let old_ptr = v.as_ptr();
    let old_len = v.len();
    let old_cap = v.capacity();
    let small = witness_ok::<T>(old_cap);
    let deep = deep_min::<T>();
    let start = any_up_to(old_len);
    let end = kani::any_where(|&e: &usize| start <= e && e <= old_len);
    let count = end - start;
    kani::assume(fits_cbmc_growth::<T>(old_len, old_cap, count));
    let target = any_up_to(count.saturating_sub(1));
    let byte_off: usize =
        if T::IS_ZST || T::HAS_PADDING { 0 } else { any_up_to(mem::size_of::<T>() - 1) };
    let expected_new_tag = if !T::IS_ZST && count > 0 {
        if old_len + target < old_cap {
            unsafe { T::poison_spare(v.as_mut_ptr().add(old_len + target)) };
        }
        if start + target == index { marker } else { T::bulk_init_byte(fill) }
    } else {
        0
    };
    let expected_byte = if !T::IS_ZST && count > 0 {
        unsafe { *((v.as_ptr().add(start + target) as *const u8).add(byte_off)) }
    } else {
        0
    };

    unsafe {
        COPY_TARGET = target;
        COPY_BYTE_OFF = byte_off;
    }

    v.extend_from_within(start..end);

    assert!(v.len() == old_len + count);
    assert!(v.capacity() >= old_len + count);
    let grow_ok = if count <= old_cap - old_len {
        v.capacity() == old_cap && v.as_ptr() == old_ptr
    } else {
        v.capacity() > old_cap
    };
    assert!(grow_ok);
    if !T::IS_ZST && old_len > 0 {
        assert!(unsafe { (&*v.as_ptr().add(index)).tag() } == marker);
    }
    if !T::IS_ZST && count > 0 {
        let written_byte =
            unsafe { *((v.as_ptr().add(old_len + target) as *const u8).add(byte_off)) };
        assert!(written_byte == expected_byte);
        if byte_off == 0 {
            assert!(unsafe { (&*v.as_ptr().add(old_len + target)).tag() } == expected_new_tag);
        }
        kani::cover(
            small && count > deep && target > deep,
            "extend_from_within TrivialClone newly published deep slot verified",
        );
        kani::cover(
            small && start + target == index && count > old_cap - old_len,
            "extend_from_within TrivialClone grows and publishes copied marker",
        );
    }
    release_vec_buffer(v);
}

#[kani::proof]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
#[kani::stub(ptr::copy_nonoverlapping, model_copy_nonoverlapping_witness)]
fn check_extend_from_within_writes_slots_u8() {
    verify_extend_from_within_writes_slots::<u8>();
}

#[kani::proof]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
#[kani::stub(ptr::copy_nonoverlapping, model_copy_nonoverlapping_witness)]
fn check_extend_from_within_writes_slots_large() {
    verify_extend_from_within_writes_slots::<LargeElem>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_invariant, efw_zip_fold_inv_dt_extend)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_modifies_0, efw_zip_fold_mod_len)]
#[kani::stub(iter::Zip::<(), ()>::kani_fold_modifies_1, efw_zip_fold_mod_buf_dt_extend)]
fn check_extend_from_within_drop_tracker() {
    let (mut v, index, _fill, _marker) =
        any_initialized_vec_with_fill_up_to::<DropTracker, _>(MAX_ALLOCATION_BYTES, Global);
    let old_ptr = v.as_ptr();
    let old_len = v.len();
    let old_cap = v.capacity();
    let small = witness_ok::<DropTracker>(old_cap);
    let (start, end, bounds) = any_valid_bounds(old_len);
    let count = end - start;
    kani::assume(fits_cbmc_growth::<DropTracker>(old_len, old_cap, count));
    let in_place = count <= old_cap - old_len;
    unsafe {
        EFW_DT_VEC_PTR = &raw const v;
        EFW_LEN_PTR = &raw mut v.len;
        EFW_OLD_LEN = old_len;
        EFW_COUNT = count;
    }
    reset_drops();

    // Executes the real unstubbed `Vec::extend_from_within` -> `reserve()` ->
    // `default spec_extend_from_within` -> `ZipImpl::fold` end-to-end across
    // both in-place and growing reallocation paths.
    v.extend_from_within(bounds);

    assert!(drops() == 0);
    assert!(v.len() == old_len + count);
    assert!(v.capacity() >= old_len + count);
    let grow_ok = if in_place {
        v.capacity() == old_cap && v.as_ptr() == old_ptr
    } else {
        v.capacity() > old_cap
    };
    assert!(grow_ok);
    cover_range(old_len, start, end, bounds, small, 4096);
    kani::cover(
        small && in_place && count > 0 && old_len > 4096,
        "extend_from_within drop_tracker in-place deep spare",
    );
    kani::cover(
        small && !in_place && old_len > 4096 && count > 0,
        "extend_from_within drop_tracker grows deep buffer",
    );
    kani::cover(
        small && start <= index && index < end && index > 4096,
        "extend_from_within drop_tracker deep copied marker > 4096",
    );

    release_vec_buffer(v);
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_extend_from_within_nonzero() {
    verify_extend_from_within::<NonZero<u8>>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::should_panic]
#[kani::stub(core::panicking::panic_nounwind_fmt, reject_ub_precondition_panic)]
#[kani::stub(core::panicking::panic_nounwind, reject_nounwind_str_panic)]
fn check_extend_from_within_invalid_range() {
    let (mut v, _, _) = any_initialized_vec::<u8, _>(Global);
    let bounds = any_invalid_bounds(v.len(), witness_ok::<u8>(v.capacity()));
    v.extend_from_within(bounds);
    kani::assert(false, "extend_from_within must panic on every invalid range");
}

#[kani::proof]
#[kani::stub(crate::raw_vec::capacity_overflow, expect_capacity_overflow)]
#[kani::stub(core::panicking::panic_nounwind_fmt, reject_ub_precondition_panic)]
#[kani::stub(core::panicking::panic_nounwind, reject_nounwind_str_panic)]
fn check_extend_from_within_zst_capacity_overflow() {
    let old_len = any_up_to(usize::MAX);
    let mut v: Vec<()> = Vec::new();
    v.len = old_len;
    let (start, end, bounds) = any_valid_bounds(old_len);
    let count = end - start;
    kani::assume(old_len.checked_add(count).is_none());
    kani::cover(old_len == usize::MAX && count == 1, "extend_from_within ZST +1 overflow");
    let _ = kani::internal::set_panics_only_if(false);
    v.extend_from_within(bounds);
    kani::assert(false, "extend_from_within must panic on ZST capacity overflow");
}

// ============================================================================
// 31. Vec::extend_with (TrivialClone verified in Kani + BOTH TrivialClone and
//     default T: Clone verified polymorphically in VeriFast 26.10 against real
//     alloc::vec::Vec)
// ============================================================================

fn verify_extend_with<T: Elem + TrivialClone>() {
    let val_tag = any_tag();
    let (mut v, index, marker) = any_initialized_vec_up_to::<T, _>(MAX_ALLOCATION_BYTES, Global);
    let old_ptr = v.as_ptr();
    let old_len = v.len();
    let old_cap = v.capacity();
    let n: usize = if T::IS_ZST {
        any_up_to(usize::MAX - old_len)
    } else {
        any_up_to(MAX_ALLOCATION_BYTES / mem::size_of::<T>())
    };
    kani::assume(fits_cbmc_growth::<T>(old_len, old_cap, n));
    let small = witness_ok::<T>(old_cap) && witness_ok::<T>(n);
    let deep = deep_min::<T>();
    // Poison the final newly published spare slot `old_len + n - 1` with
    // uninitialized bytes before `extend_with` runs so spare capacity is not
    // relied upon to be pre-initialized.
    if !T::IS_ZST && n > 0 && old_len + n - 1 < old_cap {
        unsafe { T::poison_spare(v.as_mut_ptr().add(old_len + n - 1)) };
    }

    let val = T::from_tag(val_tag);
    reset_drops();
    v.extend_with(n, val);

    assert!(drops() == 0);
    assert!(v.len() == old_len + n);
    assert!(v.capacity() >= old_len + n);
    let grow_ok = if n <= old_cap - old_len {
        v.capacity() == old_cap && v.as_ptr() == old_ptr
    } else {
        v.capacity() > old_cap
    };
    assert!(grow_ok);
    if !T::IS_ZST && old_cap == 0 && n == 1 {
        assert!(v.capacity() == expected_min_non_zero_cap::<T>());
    }
    T::when_readable(|| {
        let marker_ok =
            T::IS_ZST || old_len == 0 || unsafe { (&*v.as_ptr().add(index)).tag() } == marker;
        assert!(marker_ok);
    });

    kani::cover(small && n == 0, "extend_with n == 0");
    kani::cover(small && n == 1, "extend_with n == 1");
    kani::cover(
        small && n > 1 && n <= old_cap - old_len && old_len > 0,
        "extend_with in-place spare capacity",
    );
    kani::cover(
        small && n > deep && n <= old_cap - old_len && old_len > deep,
        "extend_with deep in-place",
    );
    T::when_non_zst(|| {
        kani::cover(small && old_cap == 0 && n > 0, "extend_with from empty buffer");
        kani::cover(
            small && n > old_cap - old_len && old_len > deep && n > deep,
            "extend_with grows deep buffer",
        );
    });
    T::when_zst(|| {
        kani::cover(small && old_len == 0 && n > 4096, "extend_with empty ZST");
        kani::cover(
            small && old_len > 4096 && n == usize::MAX - old_len,
            "extend_with ZST max fill",
        );
    });

    release_vec_buffer(v);
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_extend_with_u8() {
    verify_extend_with::<u8>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_extend_with_overaligned() {
    verify_extend_with::<OverAligned>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_extend_with_zst() {
    verify_extend_with::<()>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_extend_with_nonzero() {
    verify_extend_with::<NonZero<u8>>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_extend_with_padded_niche() {
    verify_extend_with::<PaddedNiche>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_extend_with_aligned_zst() {
    verify_extend_with::<AlignedZst>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_extend_with_large() {
    verify_extend_with::<LargeElem>();
}

#[kani::proof]
#[kani::stub(crate::raw_vec::capacity_overflow, expect_capacity_overflow)]
#[kani::stub(core::panicking::panic_nounwind_fmt, reject_ub_precondition_panic)]
#[kani::stub(core::panicking::panic_nounwind, reject_nounwind_str_panic)]
fn check_extend_with_zst_capacity_overflow() {
    let old_len = any_up_to(usize::MAX);
    let n: usize = kani::any();
    kani::assume(old_len.checked_add(n).is_none());
    let mut v: Vec<()> = Vec::new();
    v.len = old_len;
    kani::cover(old_len == usize::MAX && n == 1, "extend_with ZST +1 overflow");
    let _ = kani::internal::set_panics_only_if(false);
    v.extend_with(n, ());
    kani::assert(false, "extend_with must panic on ZST capacity overflow");
}

// ============================================================================
// 32. Vec::retain_mut & 33. Vec::dedup_by (incl. Vec::dedup_tail)
// ============================================================================
//
// Verified unboundedly for arbitrary generic `T`, arbitrary stateful `FnMut`,
// and arbitrary `Drop` in `verifast-proofs/alloc/vec/mod.rs/` (checked by
// `verifast-proofs/check-verifast-proofs.sh` and
// `verifast-proofs/check-verifast-proofs-negative.sh`), eliminating all
// restrictive Kani `loop_modifies` annotations from `library/alloc/src/vec/mod.rs`.

// ============================================================================
// 34. Vec::extend_trusted
// ============================================================================

/// Harness-local tracking state for `extend_trusted`'s peeled-iteration
/// `SymbolicTrustedIter::for_each` loop contract. Non-zero sentinel prevents
/// `kani#5088` static aliasing.
static mut ET_BUF_PTR: *mut u8 = ptr::without_provenance_mut(0x40);

/// Zero-sized allocator delegating to `Global` while recording the live buffer
/// pointer across `allocate` and `grow` so `SymbolicTrustedIter::for_each`
/// knows the exact post-`reserve` destination slice with full provenance.
#[derive(Clone, Copy)]
struct TrackPtrAlloc;

unsafe impl Allocator for TrackPtrAlloc {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        let res = Global.allocate(layout)?;
        unsafe { ET_BUF_PTR = res.as_ptr() as *mut u8 };
        Ok(res)
    }

    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        unsafe { Global.deallocate(ptr, layout) }
    }

    unsafe fn grow(
        &self,
        ptr: NonNull<u8>,
        old_layout: Layout,
        new_layout: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        let res = unsafe { Global.grow(ptr, old_layout, new_layout) }?;
        unsafe { ET_BUF_PTR = res.as_ptr() as *mut u8 };
        Ok(res)
    }
}

/// Unbounded symbolic `TrustedLen` iterator whose `for_each` peels iteration 0
/// to locate the exact `SetLenOnDrop::local_len` word inside the moved closure
/// (requiring zero edits or stubs on `SetLenOnDrop`) and discharges the
/// remaining `1..n` iterations via an unbounded `#[kani::loop_invariant]` while
/// executing the exact shipped `extend_trusted` closure on every step.
struct SymbolicTrustedIter<T: Elem, const CHECK_LARGE_PAYLOAD: bool> {
    remaining: usize,
    old_len: usize,
    target: usize,
    target_tag: u8,
    _marker: core::marker::PhantomData<T>,
}

fn pick_iter_tag(i: usize, target: usize, target_tag: u8) -> u8 {
    if i == target { target_tag } else { any_tag() }
}

impl<T: Elem, const CHECK_LARGE_PAYLOAD: bool> Iterator
    for SymbolicTrustedIter<T, CHECK_LARGE_PAYLOAD>
{
    type Item = T;

    fn next(&mut self) -> Option<T> {
        if self.remaining == 0 {
            None
        } else {
            self.remaining -= 1;
            Some(T::from_tag(any_tag()))
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }

    fn for_each<F>(self, mut f: F)
    where
        F: FnMut(Self::Item),
    {
        let n = self.remaining;
        if n == 0 {
            return;
        }
        let target = self.target;
        let target_tag = self.target_tag;
        let old_len = self.old_len;
        let first_tag = if target == 0 { target_tag } else { any_tag() };
        // `extend_trusted`'s closure captures `(ptr: *mut T, local_len: SetLenOnDrop<'_>)`
        // (three `usize`-sized, `usize`-aligned words with zero padding). Peeling
        // iteration 0 uniquely identifies which word is `local_len` without any
        // Kani code or stubs in `set_len_on_drop.rs`.
        assert!(mem::size_of::<F>() == 3 * mem::size_of::<usize>());
        assert!(mem::align_of::<F>() == mem::align_of::<usize>());
        let f_words = (&raw mut f).cast::<usize>();
        let b0 = unsafe { ptr::read(f_words) };
        let b1 = unsafe { ptr::read(f_words.add(1)) };
        let b2 = unsafe { ptr::read(f_words.add(2)) };
        f(T::from_tag(first_tag));
        let a0 = unsafe { ptr::read(f_words) };
        let a1 = unsafe { ptr::read(f_words.add(1)) };
        let a2 = unsafe { ptr::read(f_words.add(2)) };
        let len_ptr: *mut usize = if a0 != b0 {
            f_words
        } else if a1 != b1 {
            unsafe { f_words.add(1) }
        } else {
            assert!(a2 != b2);
            unsafe { f_words.add(2) }
        };
        assert!(unsafe { *len_ptr == old_len + 1 });
        let dst_base = if T::IS_ZST {
            NonNull::<T>::dangling().as_ptr()
        } else {
            // SAFETY: `self.reserve(n)` guaranteed `old_len + n <= cap`.
            unsafe { (ET_BUF_PTR as *mut T).add(old_len) }
        };
        let dst_slice = ptr::slice_from_raw_parts_mut(dst_base, n);
        let dst_target: *const T = if !T::IS_ZST && target < n {
            unsafe { dst_base.add(target) }
        } else {
            ptr::dangling()
        };
        let mut target_verified = false;
        unsafe {
            verify_target_slot_written::<T, CHECK_LARGE_PAYLOAD>(
                0,
                target,
                dst_target,
                target_tag,
                &mut target_verified,
            );
        }
        let mut i: usize = 1;
        #[kani::loop_invariant(
            1 <= i
                && i <= n
                && unsafe { *len_ptr == old_len + i }
                && (target_verified == (target < i))
        )]
        #[kani::loop_modifies(&i, &target_verified, len_ptr, dst_slice)]
        while i < n {
            f(T::from_tag(pick_iter_tag(i, target, target_tag)));
            unsafe {
                verify_target_slot_written::<T, CHECK_LARGE_PAYLOAD>(
                    i,
                    target,
                    dst_target,
                    target_tag,
                    &mut target_verified,
                );
            }
            i += 1;
        }
        assert!(target_verified);
    }
}

// SAFETY: `SymbolicTrustedIter` yields exactly `self.remaining` items, matching
// its exact `size_hint() == (remaining, Some(remaining))`.
unsafe impl<T: Elem, const CHECK_LARGE_PAYLOAD: bool> iter::TrustedLen
    for SymbolicTrustedIter<T, CHECK_LARGE_PAYLOAD>
{
}

/// `TrustedLen` iterator whose `size_hint()` reports `(usize::MAX, None)` to
/// verify `extend_trusted`'s eager capacity-overflow panic branch.
struct UnboundedNoneTrustedIter;

impl Iterator for UnboundedNoneTrustedIter {
    type Item = u8;
    fn next(&mut self) -> Option<u8> {
        Some(1)
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        (usize::MAX, None)
    }
}

// SAFETY: `UnboundedNoneTrustedIter` is infinite, so `(usize::MAX, None)` is exact.
unsafe impl iter::TrustedLen for UnboundedNoneTrustedIter {}

fn verify_extend_trusted<T: Elem, const CHECK_LARGE_PAYLOAD: bool>() {
    unsafe { WRITE_BYTE_OFF = 0 };
    let (mut v, index, marker) =
        any_initialized_vec_up_to::<T, _>(MAX_ALLOCATION_BYTES, TrackPtrAlloc);
    let old_ptr = v.as_ptr();
    let old_len = v.len();
    let old_cap = v.capacity();
    let n: usize = if T::IS_ZST {
        any_up_to(usize::MAX - old_len)
    } else {
        any_up_to(MAX_ALLOCATION_BYTES / mem::size_of::<T>())
    };
    kani::assume(fits_cbmc_growth::<T>(old_len, old_cap, n));
    let small = witness_ok::<T>(old_cap) && witness_ok::<T>(n);
    let deep = deep_min::<T>();
    let target = any_up_to(n.saturating_sub(1));
    let target_tag = any_tag();
    if !T::IS_ZST && n > 0 && old_len + target < old_cap {
        unsafe { T::poison_spare(v.as_mut_ptr().add(old_len + target)) };
    }

    unsafe {
        ET_BUF_PTR = v.as_mut_ptr().cast::<u8>();
    }
    reset_drops();

    let iter = SymbolicTrustedIter::<T, CHECK_LARGE_PAYLOAD> {
        remaining: n,
        old_len,
        target,
        target_tag,
        _marker: core::marker::PhantomData,
    };
    v.extend_trusted(iter);

    assert!(drops() == 0);
    assert!(v.len() == old_len + n);
    assert!(v.capacity() >= old_len + n);
    let grow_ok = if n <= old_cap - old_len {
        v.capacity() == old_cap && v.as_ptr() == old_ptr
    } else {
        v.capacity() > old_cap
    };
    assert!(grow_ok);
    if !T::IS_ZST && old_cap == 0 && n == 1 {
        assert!(v.capacity() == expected_min_non_zero_cap::<T>());
    }
    if CHECK_LARGE_PAYLOAD || mem::size_of::<T>() <= 1024 {
        let marker_ok =
            T::IS_ZST || old_len == 0 || unsafe { (&*v.as_ptr().add(index)).tag() } == marker;
        assert!(marker_ok);
    }
    kani::cover(
        small && n > deep && target > deep,
        "extend_trusted newly published deep slot verified",
    );

    kani::cover(small && n == 0, "extend_trusted empty iterator");
    kani::cover(small && n == 1, "extend_trusted single element");
    kani::cover(
        small && n > 1 && n <= old_cap - old_len && old_len > 0,
        "extend_trusted in-place spare capacity",
    );
    kani::cover(
        small && n > deep && n <= old_cap - old_len && old_len > deep,
        "extend_trusted deep in-place",
    );
    T::when_non_zst(|| {
        kani::cover(small && old_cap == 0 && n > 0, "extend_trusted allocates from empty");
        kani::cover(
            small && n > old_cap - old_len && old_len > deep && n > deep,
            "extend_trusted grows deep buffer",
        );
    });
    T::when_zst(|| {
        kani::cover(small && old_len == 0 && n > 4096, "extend_trusted empty ZST");
        kani::cover(
            small && old_len > 4096 && n == usize::MAX - old_len,
            "extend_trusted ZST max fill",
        );
    });

    release_vec_buffer(v);
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_extend_trusted_u8() {
    verify_extend_trusted::<u8, false>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_extend_trusted_overaligned() {
    verify_extend_trusted::<OverAligned, false>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_extend_trusted_zst() {
    verify_extend_trusted::<(), false>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_extend_trusted_drop_tracker() {
    verify_extend_trusted::<DropTracker, false>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_extend_trusted_nonzero() {
    verify_extend_trusted::<NonZero<u8>, false>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_extend_trusted_padded_niche() {
    verify_extend_trusted::<PaddedNiche, false>();
}

#[kani::proof]
#[kani::solver(minisat)]
fn check_extend_trusted_aligned_zst() {
    verify_extend_trusted::<AlignedZst, false>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
fn check_extend_trusted_large() {
    verify_extend_trusted::<LargeElem, false>();
}

#[kani::proof]
#[kani::solver(minisat)]
#[kani::stub(crate::alloc::__rust_realloc, model_growing_realloc)]
#[kani::stub(ptr::write, model_write_witness)]
fn check_extend_trusted_writes_slot_large() {
    verify_extend_trusted::<LargeElem, true>();
}

#[kani::proof]
#[kani::should_panic]
#[kani::stub(core::panicking::panic_nounwind_fmt, reject_ub_precondition_panic)]
#[kani::stub(core::panicking::panic_nounwind, reject_nounwind_str_panic)]
fn check_extend_trusted_none_overflow() {
    let (mut v, _, _) = any_initialized_vec::<u8, _>(Global);
    let small = witness_ok::<u8>(v.capacity());
    kani::cover(small && v.len() > 4096, "extend_trusted None upper bound panics on deep vec");
    v.extend_trusted(UnboundedNoneTrustedIter);
    kani::assert(false, "extend_trusted must panic on None upper bound");
}

#[kani::proof]
#[kani::stub(crate::raw_vec::capacity_overflow, expect_capacity_overflow)]
#[kani::stub(core::panicking::panic_nounwind_fmt, reject_ub_precondition_panic)]
#[kani::stub(core::panicking::panic_nounwind, reject_nounwind_str_panic)]
fn check_extend_trusted_zst_capacity_overflow() {
    let old_len = any_up_to(usize::MAX);
    let n: usize = kani::any();
    kani::assume(old_len.checked_add(n).is_none());
    let mut v: Vec<()> = Vec::new();
    v.len = old_len;
    kani::cover(old_len == usize::MAX && n == 1, "extend_trusted ZST +1 overflow");
    let iter = SymbolicTrustedIter::<(), false> {
        remaining: n,
        old_len,
        target: 0,
        target_tag: 1,
        _marker: core::marker::PhantomData,
    };
    let _ = kani::internal::set_panics_only_if(false);
    v.extend_trusted(iter);
    kani::assert(false, "extend_trusted must panic on ZST capacity overflow");
}

// ============================================================================
// Bounded Stub-Refinement Evidence (NOT counted toward unbounded Ch. 23 proofs)
// ============================================================================
//
// Each harness below compares one verification stub used above directly against
// the real standard-library implementation on small lengths (zero `#[kani::unwind]`
// annotations) to provide machine-checked evidence of stub/stdlib agreement on
// modeled properties (note: the `ptr::copy` / `ptr::copy_nonoverlapping` witness
// stubs check pointer/endpoint provenance and transfer a single witness byte
// rather than copying every intermediate byte; primary unstubbed harnesses also
// verify full copies directly where applicable).
mod stub_refinement {
    use super::*;

    fn build_small_drop_vec<const LEN: usize>(cap: usize, tags: &[u8; 4]) -> Vec<DropTracker> {
        let mut v: Vec<DropTracker> = Vec::with_capacity(cap);
        let mut i = 0;
        while i < LEN {
            // SAFETY: callers ensure `LEN <= cap`.
            unsafe { v.as_mut_ptr().add(i).write(DropTracker(tags[i])) };
            i += 1;
        }
        // SAFETY: all `0..LEN` elements were just written and `LEN <= cap`.
        unsafe { v.set_len(LEN) };
        v
    }

    fn verify_drop_slice_case<const LEN: usize, const NEW_LEN: usize>(cap: usize, tags: &[u8; 4]) {
        // 1. Direct equivalence: real `ptr::drop_in_place::<[DropTracker]>` vs stub.
        let mut v_real = build_small_drop_vec::<LEN>(cap, tags);
        let mut v_stub = build_small_drop_vec::<LEN>(cap, tags);
        let real_slice = ptr::slice_from_raw_parts_mut(v_real.as_mut_ptr(), LEN);
        let stub_slice = ptr::slice_from_raw_parts_mut(v_stub.as_mut_ptr(), LEN);

        reset_drop_trace();
        unsafe { ptr::drop_in_place(real_slice) };
        let real_drops = drops();
        release_vec_buffer(v_real);

        reset_drop_trace();
        unsafe { drop_tracker_slice_stub(stub_slice) };
        let stub_drops = drops();
        let recorded_ptr = unsafe { LAST_DROP_PTR };
        let recorded_len = unsafe { LAST_DROP_LEN };
        let expected_stub_ptr = (stub_slice as *mut ()).addr();
        release_vec_buffer(v_stub);

        assert!(real_drops == LEN);
        assert!(stub_drops == real_drops);
        assert!(recorded_len == LEN);
        assert!(recorded_ptr == expected_stub_ptr);

        // 2. Real unstubbed `truncate`, `clear`, and `drop` on `Vec<DropTracker>`.
        let mut v_ops = build_small_drop_vec::<LEN>(cap, tags);
        reset_drops();
        v_ops.truncate(NEW_LEN);
        let after_trunc = if NEW_LEN < LEN { NEW_LEN } else { LEN };
        assert!(drops() == LEN - after_trunc);
        assert!(v_ops.len() == after_trunc);

        reset_drops();
        v_ops.clear();
        assert!(drops() == after_trunc);
        assert!(v_ops.is_empty());
        drop(v_ops);
        assert!(drops() == after_trunc);

        let v_full_drop = build_small_drop_vec::<LEN>(cap, tags);
        reset_drops();
        drop(v_full_drop);
        assert!(drops() == LEN);
    }

    /// Validates `drop_tracker_slice_stub` against real compiler-synthesized
    /// `ptr::drop_in_place::<[DropTracker]>` and exercises real unstubbed
    /// `Vec::truncate`, `Vec::clear`, and `Drop::drop` on `Vec<DropTracker>`.
    #[kani::proof]
    fn check_stub_refinement_drop_tracker_slice() {
        let case: u8 = kani::any_where(|&c: &u8| c < 6);
        let tags: [u8; 4] = [any_tag(), any_tag(), any_tag(), any_tag()];
        match case {
            0 => {
                let cap: usize = any_up_to(6);
                verify_drop_slice_case::<0, 0>(cap, &tags);
            }
            1 => {
                let cap: usize = kani::any_where(|&c: &usize| 1 <= c && c <= 6);
                verify_drop_slice_case::<1, 0>(cap, &tags);
            }
            2 => {
                let cap: usize = kani::any_where(|&c: &usize| 2 <= c && c <= 6);
                verify_drop_slice_case::<2, 1>(cap, &tags);
            }
            3 => {
                let cap: usize = kani::any_where(|&c: &usize| 4 <= c && c <= 6);
                verify_drop_slice_case::<4, 0>(cap, &tags);
            }
            4 => {
                let cap: usize = kani::any_where(|&c: &usize| 4 <= c && c <= 6);
                verify_drop_slice_case::<4, 2>(cap, &tags);
            }
            _ => {
                let cap: usize = kani::any_where(|&c: &usize| 4 <= c && c <= 6);
                verify_drop_slice_case::<4, 5>(cap, &tags);
            }
        }
        kani::cover(case == 0, "drop_tracker stub refinement len == 0");
        kani::cover(case == 4, "drop_tracker stub refinement len == 4 partial trunc");
        kani::cover(case == 5, "drop_tracker stub refinement len == 4 no-op trunc");
    }

    /// Validates `model_growing_realloc` and `model_shrinking_realloc` against
    /// real `crate::alloc::__rust_realloc` on identical symbolic byte buffers.
    #[kani::proof]
    #[kani::solver(minisat)]
    fn check_stub_refinement_realloc_models() {
        let align_val: usize = if kani::any() { 1 } else { 16 };
        let align = core::mem::Alignment::new(align_val).unwrap();
        let old_size: usize = kani::any_where(|&s: &usize| 1 <= s && s <= 8);
        let new_size: usize = kani::any_where(|&s: &usize| 1 <= s && s <= 16 && s != old_size);
        let old_layout = Layout::from_size_align(old_size, align_val).unwrap();
        let new_layout = Layout::from_size_align(new_size, align_val).unwrap();

        let p_real = Global.allocate(old_layout).expect("alloc real").as_ptr() as *mut u8;
        let p_model = Global.allocate(old_layout).expect("alloc model").as_ptr() as *mut u8;
        let mut i = 0;
        while i < 8 {
            if i < old_size {
                let b: u8 = kani::any();
                unsafe {
                    *p_real.add(i) = b;
                    *p_model.add(i) = b;
                }
            }
            i += 1;
        }

        let r_real = unsafe { crate::alloc::realloc(p_real, old_layout, new_size) };
        let r_model = if new_size > old_size {
            unsafe {
                model_growing_realloc(NonNull::new_unchecked(p_model), old_size, align, new_size)
            }
        } else {
            unsafe {
                model_shrinking_realloc(NonNull::new_unchecked(p_model), old_size, align, new_size)
            }
        };

        assert!(!r_real.is_null() && !r_model.is_null());
        assert!(r_real.addr().is_multiple_of(align_val));
        assert!(r_model.addr().is_multiple_of(align_val));
        let preserved = old_size.min(new_size);
        let mut j = 0;
        while j < 8 {
            if j < preserved {
                assert!(unsafe { *r_real.add(j) == *r_model.add(j) });
            }
            j += 1;
        }
        kani::cover(new_size > old_size && align_val == 16, "realloc refinement grow align 16");
        kani::cover(new_size < old_size && align_val == 16, "realloc refinement shrink align 16");

        unsafe {
            Global.deallocate(NonNull::new_unchecked(r_real), new_layout);
            Global.deallocate(NonNull::new_unchecked(r_model), new_layout);
        }
    }

    /// Validates `wrapping_byte_add_zst` against real `<*mut T>::wrapping_byte_add`
    /// for `()` and `AlignedZst` across representable CBMC pointer offsets.
    #[kani::proof]
    fn check_stub_refinement_wrapping_byte_add_zst() {
        let offset = down_from(MAX_ALLOCATION_BYTES);
        let base_unit: *mut () = if kani::any() {
            NonNull::<()>::dangling().as_ptr()
        } else {
            (&raw const ZST_ANCHOR) as *mut ()
        };
        assert!(
            wrapping_byte_add_zst(base_unit, offset).addr()
                == base_unit.wrapping_byte_add(offset).addr()
        );

        let base_aligned: *mut AlignedZst = if kani::any() {
            NonNull::<AlignedZst>::dangling().as_ptr()
        } else {
            (&raw const ZST_ANCHOR) as *mut AlignedZst
        };
        assert!(
            wrapping_byte_add_zst(base_aligned, offset).addr()
                == base_aligned.wrapping_byte_add(offset).addr()
        );

        kani::cover(offset == 0, "wrapping_byte_add_zst refinement offset == 0");
        kani::cover(offset > 4096, "wrapping_byte_add_zst refinement deep offset");
    }

    /// Validates `model_copy_witness` against real overlapping `core::ptr::copy`
    /// (`memmove`) on both shift directions (`src < dst` right shift and
    /// `src > dst` left shift) across `u8` and multi-byte `NonPow2` with universal
    /// symbolic target slot and byte offset.
    #[kani::proof]
    fn check_stub_refinement_copy() {
        let len: usize = any_up_to(5);
        let shift_right: bool = kani::any();
        let src_off: usize;
        let dst_off: usize;
        let count: usize;
        if shift_right {
            let idx = any_up_to(len);
            src_off = idx;
            dst_off = idx + 1;
            count = len - idx;
        } else {
            let idx = any_up_to(len.saturating_sub(1));
            src_off = idx + 1;
            dst_off = idx;
            count = if len > 0 { len - idx - 1 } else { 0 };
        }
        let target = any_up_to(count.saturating_sub(1));

        // 1. `u8` overlapping shift.
        let mut buf_real = [0u8; 6];
        let mut buf_model = [0u8; 6];
        let mut i = 0;
        while i < 6 {
            let b: u8 = kani::any();
            buf_real[i] = b;
            buf_model[i] = b;
            i += 1;
        }
        unsafe {
            ptr::copy(buf_real.as_ptr().add(src_off), buf_real.as_mut_ptr().add(dst_off), count);
            COPY_TARGET = target;
            COPY_BYTE_OFF = 0;
            model_copy_witness(
                buf_model.as_ptr().add(src_off),
                buf_model.as_mut_ptr().add(dst_off),
                count,
            );
        }
        if count > 0 {
            assert!(buf_real[dst_off + target] == buf_model[dst_off + target]);
        }

        // 2. Multi-byte `NonPow2` (`[u8; 3]`) overlapping shift with symbolic
        //    byte offset on heap-allocated flat byte buffers (exact backing
        //    representation of `Vec<NonPow2>`; avoids CBMC 6.11.0's
        //    `<builtin-library-memmove>` over-approximation on stack `[NonPow2; 6]`).
        let byte_off = any_up_to(2);
        let np_layout = Layout::array::<NonPow2>(6).unwrap();
        let np_real = Global.allocate(np_layout).expect("alloc np_real").as_ptr() as *mut NonPow2;
        let np_model = Global.allocate(np_layout).expect("alloc np_model").as_ptr() as *mut NonPow2;
        let mut j = 0;
        while j < 6 {
            let arr = [kani::any(), kani::any(), kani::any()];
            unsafe {
                ptr::write(np_real.add(j), NonPow2(arr));
                ptr::write(np_model.add(j), NonPow2(arr));
            }
            j += 1;
        }
        unsafe {
            ptr::copy(np_real.add(src_off), np_real.add(dst_off), count);
            COPY_TARGET = target;
            COPY_BYTE_OFF = byte_off;
            model_copy_witness(np_model.add(src_off), np_model.add(dst_off), count);
        }
        if count > 0 {
            assert!(unsafe {
                (&*np_real.add(dst_off + target)).0[byte_off]
                    == (&*np_model.add(dst_off + target)).0[byte_off]
            });
        }
        unsafe {
            Global.deallocate(NonNull::new_unchecked(np_real).cast::<u8>(), np_layout);
            Global.deallocate(NonNull::new_unchecked(np_model).cast::<u8>(), np_layout);
        }

        kani::cover(shift_right && count == 4 && target == 3, "copy refinement right shift");
        kani::cover(!shift_right && count == 4 && target == 3, "copy refinement left shift");
        kani::cover(count == 0, "copy refinement empty shift");
    }

    /// Validates `model_write_witness` against real `core::ptr::write` across
    /// `u8`, multi-byte `NonPow2` (universal symbolic byte offset), `OverAligned`,
    /// and `LargeElem` (`2048` B).
    #[kani::proof]
    fn check_stub_refinement_write() {
        // 1. `u8`
        let b: u8 = kani::any();
        let mut r_u8 = MaybeUninit::<u8>::uninit();
        let mut m_u8 = MaybeUninit::<u8>::uninit();
        unsafe {
            ptr::write(r_u8.as_mut_ptr(), b);
            WRITE_BYTE_OFF = 0;
            model_write_witness(m_u8.as_mut_ptr(), b);
            assert!(r_u8.assume_init() == m_u8.assume_init());
        }

        // 2. Multi-byte `NonPow2` with universal symbolic `byte_off` in `0..3`.
        let arr: [u8; 3] = [kani::any(), kani::any(), kani::any()];
        let byte_off = any_up_to(2);
        let mut r_np = MaybeUninit::<NonPow2>::uninit();
        let mut m_np = MaybeUninit::<NonPow2>::uninit();
        unsafe {
            ptr::write(r_np.as_mut_ptr(), NonPow2(arr));
            WRITE_BYTE_OFF = byte_off;
            model_write_witness(m_np.as_mut_ptr(), NonPow2(arr));
            assert!(
                *((r_np.as_ptr() as *const u8).add(byte_off))
                    == *((m_np.as_ptr() as *const u8).add(byte_off))
            );
        }

        // 3. `LargeElem` (`2048` B, align `2048`): payload byte 0 matches real `ptr::write`.
        let tag: u8 = kani::any();
        let mut r_lg = MaybeUninit::<LargeElem>::uninit();
        let mut m_lg = MaybeUninit::<LargeElem>::uninit();
        unsafe {
            ptr::write(r_lg.as_mut_ptr(), LargeElem(tag));
            WRITE_BYTE_OFF = 0;
            model_write_witness(m_lg.as_mut_ptr(), LargeElem(tag));
            assert!(*(r_lg.as_ptr() as *const u8) == *(m_lg.as_ptr() as *const u8));
            assert!(*(m_lg.as_ptr() as *const u8) == tag);
        }
        kani::cover(byte_off == 2, "write refinement checks non-zero payload byte");
    }

    /// Validates `model_copy_nonoverlapping_witness` against real
    /// `core::ptr::copy_nonoverlapping` on identical symbolic buffers for
    /// lengths `0..=4` and universal symbolic target slot/byte offset.
    #[kani::proof]
    fn check_stub_refinement_copy_nonoverlapping() {
        let len: usize = any_up_to(4);
        let start: usize = any_up_to(len);
        let end: usize = kani::any_where(|&e: &usize| start <= e && e <= len);
        let count = end - start;
        let target: usize = any_up_to(count.saturating_sub(1));

        let mut buf_real = [0u8; 8];
        let mut buf_model = [0u8; 8];
        let mut i = 0;
        while i < 8 {
            let b: u8 = kani::any();
            buf_real[i] = b;
            buf_model[i] = b;
            i += 1;
        }

        unsafe {
            ptr::copy_nonoverlapping(
                buf_real.as_ptr().add(start),
                buf_real.as_mut_ptr().add(len),
                count,
            );
            COPY_TARGET = target;
            COPY_BYTE_OFF = 0;
            model_copy_nonoverlapping_witness(
                buf_model.as_ptr().add(start),
                buf_model.as_mut_ptr().add(len),
                count,
            );
        }

        if count > 0 {
            assert!(buf_real[len + target] == buf_model[len + target]);
        }

        // Multi-byte `NonPow2` (`[u8; 3]`) non-overlapping copy with universal
        // symbolic byte offset on heap-allocated flat byte buffers.
        let byte_off = any_up_to(2);
        let np_layout = Layout::array::<NonPow2>(8).unwrap();
        let np_real = Global.allocate(np_layout).expect("alloc np_real").as_ptr() as *mut NonPow2;
        let np_model = Global.allocate(np_layout).expect("alloc np_model").as_ptr() as *mut NonPow2;
        let mut j = 0;
        while j < 8 {
            let arr = [kani::any(), kani::any(), kani::any()];
            unsafe {
                ptr::write(np_real.add(j), NonPow2(arr));
                ptr::write(np_model.add(j), NonPow2(arr));
            }
            j += 1;
        }
        unsafe {
            ptr::copy_nonoverlapping(np_real.add(start), np_real.add(len), count);
            COPY_TARGET = target;
            COPY_BYTE_OFF = byte_off;
            model_copy_nonoverlapping_witness(np_model.add(start), np_model.add(len), count);
        }
        if count > 0 {
            assert!(unsafe {
                (&*np_real.add(len + target)).0[byte_off]
                    == (&*np_model.add(len + target)).0[byte_off]
            });
        }
        unsafe {
            Global.deallocate(NonNull::new_unchecked(np_real).cast::<u8>(), np_layout);
            Global.deallocate(NonNull::new_unchecked(np_model).cast::<u8>(), np_layout);
        }

        kani::cover(count == 0, "copy_nonoverlapping refinement empty copy");
        kani::cover(
            count == 4 && target == 3 && byte_off == 2,
            "copy_nonoverlapping refinement 4-elem non-zero byte copy",
        );
    }
}
