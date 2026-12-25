use crate::iter::InPlaceIterable;
use crate::num::NonZero;
use crate::ops::{ChangeOutputType, ControlFlow, FromResidual, Residual, Try};

mod array_chunks;
mod by_ref_sized;
mod chain;
mod cloned;
mod copied;
mod cycle;
mod enumerate;
mod filter;
mod filter_map;
mod flatten;
mod fuse;
mod inspect;
mod intersperse;
mod map;
mod map_while;
mod map_windows;
mod peekable;
mod rev;
mod scan;
mod skip;
mod skip_while;
mod step_by;
mod take;
mod take_while;
mod zip;

#[unstable(feature = "iter_array_chunks", issue = "100450")]
pub use self::array_chunks::ArrayChunks;
#[unstable(feature = "std_internals", issue = "none")]
pub use self::by_ref_sized::ByRefSized;
#[stable(feature = "iter_chain", since = "1.91.0")]
pub use self::chain::chain;
#[stable(feature = "iter_cloned", since = "1.1.0")]
pub use self::cloned::Cloned;
#[stable(feature = "iter_copied", since = "1.36.0")]
pub use self::copied::Copied;
#[stable(feature = "iterator_flatten", since = "1.29.0")]
pub use self::flatten::Flatten;
#[unstable(feature = "iter_intersperse", issue = "79524")]
pub use self::intersperse::{Intersperse, IntersperseWith};
#[stable(feature = "iter_map_while", since = "1.57.0")]
pub use self::map_while::MapWhile;
#[unstable(feature = "iter_map_windows", issue = "87155")]
pub use self::map_windows::MapWindows;
#[stable(feature = "iterator_step_by", since = "1.28.0")]
pub use self::step_by::StepBy;
#[unstable(feature = "trusted_random_access", issue = "none")]
pub use self::zip::TrustedRandomAccess;
#[unstable(feature = "trusted_random_access", issue = "none")]
pub use self::zip::TrustedRandomAccessNoCoerce;
#[stable(feature = "iter_zip", since = "1.59.0")]
pub use self::zip::zip;
#[stable(feature = "rust1", since = "1.0.0")]
pub use self::{
    chain::Chain, cycle::Cycle, enumerate::Enumerate, filter::Filter, filter_map::FilterMap,
    flatten::FlatMap, fuse::Fuse, inspect::Inspect, map::Map, peekable::Peekable, rev::Rev,
    scan::Scan, skip::Skip, skip_while::SkipWhile, take::Take, take_while::TakeWhile, zip::Zip,
};

/// This trait provides transitive access to source-stage in an iterator-adapter pipeline
/// under the conditions that
/// * the iterator source `S` itself implements `SourceIter<Source = S>`
/// * there is a delegating implementation of this trait for each adapter in the pipeline between
///   the source and the pipeline consumer.
///
/// When the source is an owning iterator struct (commonly called `IntoIter`) then
/// this can be useful for specializing [`FromIterator`] implementations or recovering the
/// remaining elements after an iterator has been partially exhausted.
///
/// Note that implementations do not necessarily have to provide access to the innermost
/// source of a pipeline. A stateful intermediate adapter might eagerly evaluate a part
/// of the pipeline and expose its internal storage as source.
///
/// The trait is unsafe because implementers must uphold additional safety properties.
/// See [`as_inner`] for details.
///
/// The primary use of this trait is in-place iteration. Refer to the [`vec::in_place_collect`]
/// module documentation for more information.
///
/// [`vec::in_place_collect`]: ../../../../alloc/vec/in_place_collect/index.html
///
/// # Examples
///
/// Retrieving a partially consumed source:
///
/// ```
/// # #![feature(inplace_iteration)]
/// # use std::iter::SourceIter;
///
/// let mut iter = vec![9, 9, 9].into_iter().map(|i| i * i);
/// let _ = iter.next();
/// let mut remainder = std::mem::replace(unsafe { iter.as_inner() }, Vec::new().into_iter());
/// println!("n = {} elements remaining", remainder.len());
/// ```
///
/// [`FromIterator`]: crate::iter::FromIterator
/// [`as_inner`]: SourceIter::as_inner
#[unstable(issue = "none", feature = "inplace_iteration")]
#[doc(hidden)]
#[rustc_specialization_trait]
pub unsafe trait SourceIter {
    /// A source stage in an iterator pipeline.
    type Source;

    /// Retrieve the source of an iterator pipeline.
    ///
    /// # Safety
    ///
    /// Implementations must return the same mutable reference for their lifetime, unless
    /// replaced by a caller.
    ///
    /// Callers may only replace the reference when they stopped iteration and drop the
    /// iterator pipeline after extracting the source.
    ///
    /// This means iterator adapters can rely on the source not changing during
    /// iteration but they cannot rely on it in their Drop implementations.
    ///
    /// Implementing this method means adapters relinquish private-only access to their
    /// source and can only rely on guarantees made based on method receiver types.
    /// The lack of restricted access also requires that adapters must uphold the source's
    /// public API even when they have access to its internals.
    ///
    /// Callers in turn must expect the source to be in any state that is consistent with
    /// its public API since adapters sitting between it and the source have the same
    /// access. In particular an adapter may have consumed more elements than strictly necessary.
    ///
    /// The overall goal of these requirements is to let the consumer of a pipeline use
    /// * whatever remains in the source after iteration has stopped
    /// * the memory that has become unused by advancing a consuming iterator
    ///
    /// [`next()`]: Iterator::next()
    unsafe fn as_inner(&mut self) -> &mut Self::Source;
}

/// An iterator adapter that produces output as long as the underlying
/// iterator produces values where `Try::branch` says to `ControlFlow::Continue`.
///
/// If a `ControlFlow::Break` is encountered, the iterator stops and the
/// residual is stored.
pub(crate) struct GenericShunt<'a, I, R> {
    iter: I,
    residual: &'a mut Option<R>,
}

/// Process the given iterator as if it yielded the item's `Try::Output`
/// type instead. Any `Try::Residual`s encountered will stop the inner iterator
/// and be propagated back to the overall result.
pub(crate) fn try_process<I, T, R, F, U>(iter: I, mut f: F) -> ChangeOutputType<I::Item, U>
where
    I: Iterator<Item: Try<Output = T, Residual = R>>,
    for<'a> F: FnMut(GenericShunt<'a, I, R>) -> U,
    R: Residual<U>,
{
    // FIXME(#11084): we might be able to get rid of GenericShunt in favor of
    // Iterator::scan, as performance should be comparable

    let mut residual = None;
    let shunt = GenericShunt { iter, residual: &mut residual };
    let value = f(shunt);
    match residual {
        Some(r) => FromResidual::from_residual(r),
        None => Try::from_output(value),
    }
}

impl<I, R> Iterator for GenericShunt<'_, I, R>
where
    I: Iterator<Item: Try<Residual = R>>,
{
    type Item = <I::Item as Try>::Output;

    fn next(&mut self) -> Option<Self::Item> {
        self.try_for_each(ControlFlow::Break).break_value()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.residual.is_some() {
            (0, Some(0))
        } else {
            let (_, upper) = self.iter.size_hint();
            (0, upper)
        }
    }

    fn try_fold<B, F, T>(&mut self, init: B, mut f: F) -> T
    where
        F: FnMut(B, Self::Item) -> T,
        T: Try<Output = B>,
    {
        self.iter
            .try_fold(init, |acc, x| match Try::branch(x) {
                ControlFlow::Continue(x) => ControlFlow::from_try(f(acc, x)),
                ControlFlow::Break(r) => {
                    *self.residual = Some(r);
                    ControlFlow::Break(try { acc })
                }
            })
            .into_try()
    }

    impl_fold_via_try_fold! { fold -> try_fold }
}

#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<I, R> SourceIter for GenericShunt<'_, I, R>
where
    I: SourceIter,
{
    type Source = I::Source;

    #[inline]
    unsafe fn as_inner(&mut self) -> &mut Self::Source {
        // SAFETY: unsafe function forwarding to unsafe function with the same requirements
        unsafe { SourceIter::as_inner(&mut self.iter) }
    }
}

// SAFETY: GenericShunt::next calls `I::try_for_each`, which has to advance `iter`
// in order to return `Some(_)`. Since `iter` has type `I: InPlaceIterable` it's
// guaranteed that at least one item will be moved out from the underlying source.
#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<I, R> InPlaceIterable for GenericShunt<'_, I, R>
where
    I: InPlaceIterable,
{
    const EXPAND_BY: Option<NonZero<usize>> = I::EXPAND_BY;
    const MERGE_BY: Option<NonZero<usize>> = I::MERGE_BY;
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
pub(crate) mod verify_common {
    use crate::iter::{
        DoubleEndedIterator, ExactSizeIterator, FusedIterator, Iterator, TrustedLen,
        TrustedRandomAccess, TrustedRandomAccessNoCoerce,
    };
    use crate::marker::PhantomData;
    use crate::mem::{ManuallyDrop, MaybeUninit};
    use crate::num::NonZero;
    use crate::ops::{ControlFlow, Try};
    use crate::ptr::{self, NonNull};
    use crate::{kani, slice};

    // Maximum byte length of a single non-ZST symbolic allocation under CI's
    // `--object-bits 12` (`scripts/run-kani.sh`): 64 - 12 = 52 signed offset bits,
    // giving an exact non-negative object-size ceiling of `2^51 - 1` bytes.
    pub(crate) const MAX_SYMBOLIC_BYTES: usize = (1usize << 51) - 1;

    unsafe extern "C" {
        fn __rust_alloc(size: usize, align: usize) -> *mut u8;
        fn __rust_dealloc(ptr: *mut u8, size: usize, align: usize);
    }

    // Representative element layouts exercising every type-dependent property
    // observed across `core::iter::adapters` and `core::slice::Iter` (#734 Option A):
    //   - `()`: ZST, align 1, Copy, !needs_drop
    //   - `AlignedZst`: ZST, align 16, Copy, !needs_drop
    //   - `u8`: 1-byte unrestricted scalar, Copy, !needs_drop
    //   - `bool`: 1-byte niche scalar, Copy, !needs_drop
    //   - `NonZero<u8>`: 1-byte non-zero niche, Copy, !needs_drop
    //   - `[u8; 3]`: non-power-of-two stride (size 3, align 1), Copy, !needs_drop
    //   - `Padded`: repr(C) struct with padding + niche field (size 8, align 4), Copy, !needs_drop
    //   - `AlignedWord`: overaligned non-ZST (size 16, align 16), Copy, !needs_drop
    //   - `LargeBytes`: >1 KiB element (size 2048, align 16), Copy, !needs_drop
    //   - `TrackedDrop`: non-trivial Drop + niche (NonZero<u8>), Clone, needs_drop
    //   - `CountedDrop`: non-trivial Drop with observable counter side effect + niche
    //   - `TokenDrop`: linear non-Clone Drop with bitmask side effect (exact 1-to-1 drop proof)
    //   - `TrackedDropNoNiche`: non-trivial Drop without niche (u8), Clone, needs_drop
    //   - `PanickingDrop`: non-trivial Drop + niche that panics on drop (`should_panic` harnesses;
    //     note Kani compiles with `-C panic=abort` and does not model stack unwinding)

    /// >1 KiB element (`size_of::<LargeBytes>() == 2048 == 2 KiB > 1 KiB`, power-of-two
    /// stride for fast CBMC pointer division, zero uninitialized padding) with a symbolic
    /// leading `u32` (`tag`), symbolic trailing `u128` (`tail`), and concrete interior
    /// `[u128; 126]` payload (129 fields instead of 2,048). Because the verified adapters
    /// are parametrically polymorphic and only move/copy element bytes without inspecting
    /// interior payload values, concrete interior bytes with symbolic head/tail words
    /// exercise the full 2 KiB size, stride, and memcpy extent while keeping CBMC peak
    /// RSS well below 5 GiB. (Niche layouts are covered separately by `bool`, `NonZero<u8>`,
    /// `Padded`, `TrackedDrop`, and `CountedDrop`.)
    #[derive(Copy, Debug, PartialEq, Eq)]
    #[repr(C)]
    pub(crate) struct LargeBytes {
        pub(crate) tag: u32,
        pub(crate) pad_4: u32,
        pub(crate) pad_8: u64,
        pub(crate) payload: [u128; 126],
        pub(crate) tail: u128,
    }

    const _: () = assert!(size_of::<LargeBytes>() == 2048);

    impl Clone for LargeBytes {
        #[inline]
        fn clone(&self) -> Self {
            *self
        }
    }

    impl kani::Arbitrary for LargeBytes {
        fn any() -> Self {
            LargeBytes {
                tag: kani::any(),
                pad_4: 0,
                pad_8: 0,
                payload: [0; 126],
                tail: kani::any(),
            }
        }
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    #[repr(align(16))]
    pub(crate) struct AlignedZst;

    impl kani::Arbitrary for AlignedZst {
        fn any() -> Self {
            AlignedZst
        }
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    #[repr(C)]
    pub(crate) struct Padded {
        pub(crate) tag: bool,
        pub(crate) val: u32,
    }

    impl kani::Arbitrary for Padded {
        fn any() -> Self {
            Padded { tag: kani::any(), val: kani::any() }
        }
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    #[repr(align(16))]
    pub(crate) struct AlignedWord(pub(crate) u64);

    impl kani::Arbitrary for AlignedWord {
        fn any() -> Self {
            AlignedWord(kani::any())
        }
    }

    // Distinct non-zero initializers avoid Kani static/constant byte-aliasing (kani#5088).
    pub(crate) static mut TRACKED_DROPS: usize = 0x517C_C1B7_2722_0A95;
    pub(crate) static mut DROPPED_TOKEN_MASK: u16 = 0xA55A;

    pub(crate) fn reset_drop_counter() {
        unsafe {
            TRACKED_DROPS = 0;
            DROPPED_TOKEN_MASK = 0;
        }
    }

    pub(crate) fn drop_counter() -> usize {
        unsafe { TRACKED_DROPS }
    }

    pub(crate) fn dropped_token_mask() -> u16 {
        unsafe { DROPPED_TOKEN_MASK }
    }

    /// Linear, non-`Clone` ownership token (`id` in `1..=15`) proving exact 1-to-1
    /// per-element destruction (zero double-drops of any token, zero leaked tokens,
    /// and zero uninitialized-slot drops).
    #[derive(Debug, PartialEq, Eq)]
    pub(crate) struct TokenDrop(pub(crate) NonZero<u8>);

    impl TokenDrop {
        #[inline]
        pub(crate) fn new(id: u8) -> Self {
            kani::assume(id >= 1 && id <= 15);
            // SAFETY: `id` is in `1..=15` (non-zero).
            Self(unsafe { crate::mem::transmute::<u8, NonZero<u8>>(id) })
        }
    }

    impl Drop for TokenDrop {
        fn drop(&mut self) {
            let id = self.0.get();
            kani::assert(id >= 1 && id <= 15, "TokenDrop dropped with invalid or uninit id");
            let bit = 1u16 << id;
            unsafe {
                kani::assert(
                    (DROPPED_TOKEN_MASK & bit) == 0,
                    "TokenDrop double-dropped the same owned value",
                );
                DROPPED_TOKEN_MASK |= bit;
                TRACKED_DROPS = TRACKED_DROPS.wrapping_add(1);
            }
        }
    }

    /// Constructs an arbitrary `NonZero<u8>` without going through
    /// `NonZero::new_unchecked`'s `raw_eq` precondition check (which compiles to
    /// CBMC's built-in `memcmp` and triggers assignability false-positives inside
    /// loops carrying `#[kani::loop_modifies]`).
    #[inline]
    pub(crate) fn any_nonzero_u8() -> NonZero<u8> {
        let b: u8 = kani::any();
        kani::assume(b != 0);
        // SAFETY: `b != 0` was just assumed and `NonZero<u8>` is `#[repr(transparent)]`.
        unsafe { crate::mem::transmute::<u8, NonZero<u8>>(b) }
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub(crate) struct TrackedDrop(pub(crate) NonZero<u8>);

    impl kani::Arbitrary for TrackedDrop {
        fn any() -> Self {
            TrackedDrop(any_nonzero_u8())
        }
    }

    impl Drop for TrackedDrop {
        fn drop(&mut self) {
            kani::assert(self.0.get() != 0, "TrackedDrop dropped with invalid zero niche");
            crate::hint::black_box(self.0);
        }
    }

    /// Non-trivial `Drop` with exact drop-count accounting for non-loop / explicit-drop
    /// harnesses (`MapWindows::Buffer`, `FilterMap::next_chunk`).
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub(crate) struct CountedDrop(pub(crate) NonZero<u8>);

    impl kani::Arbitrary for CountedDrop {
        fn any() -> Self {
            CountedDrop(any_nonzero_u8())
        }
    }

    impl Drop for CountedDrop {
        fn drop(&mut self) {
            kani::assert(self.0.get() != 0, "CountedDrop dropped with invalid zero niche");
            unsafe {
                TRACKED_DROPS = TRACKED_DROPS.wrapping_add(1);
            }
        }
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub(crate) struct TrackedDropNoNiche(pub(crate) u8);

    impl kani::Arbitrary for TrackedDropNoNiche {
        fn any() -> Self {
            TrackedDropNoNiche(kani::any())
        }
    }

    impl Drop for TrackedDropNoNiche {
        fn drop(&mut self) {
            crate::hint::black_box(self.0);
        }
    }

    /// Type with a `Drop` implementation that panics after verifying its `NonZero<u8>`
    /// niche, used in `#[kani::should_panic]` harnesses for `Buffer::push`, `Buffer::drop`,
    /// `FilterMap::next_chunk`, and `Zip::next_back`.
    ///
    /// Note: Kani compiles with `-C panic=abort` and does not model stack unwinding, so
    /// unwind-cleanup paths (e.g., `FilterMap::next_chunk`'s `Guard::drop`) are not proven.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub(crate) struct PanickingDrop(pub(crate) NonZero<u8>);

    impl kani::Arbitrary for PanickingDrop {
        fn any() -> Self {
            PanickingDrop(any_nonzero_u8())
        }
    }

    impl Drop for PanickingDrop {
        fn drop(&mut self) {
            kani::assert(self.0.get() != 0, "PanickingDrop dropped with invalid zero niche");
            panic!("PanickingDrop::drop panicked");
        }
    }

    /// Trait providing valid-byte initialization, loop-safe arbitrary construction, and
    /// slot validity predicates for every representative element shape.
    pub(crate) trait ValidFill: Sized + kani::Arbitrary {
        fn valid_fill_byte() -> u8;

        /// Generates an arbitrary valid value of `Self` without invoking CBMC's
        /// `memcmp` builtin (used inside `#[kani::loop_modifies]` closures).
        fn any_valid() -> Self {
            kani::any()
        }

        /// Generates an arbitrary valid value of `Self` whose leading byte equals `tag`
        /// (for `size_of::<Self>() > 0`), leaving all remaining bytes/fields symbolic.
        /// Used by `Filter`/`FilterMap` chunk harnesses to prove every initialized slot
        /// was genuinely written (killing skipped-write UB mutants even for `!niche` types).
        fn any_valid_with_tag(_tag: u8) -> Self {
            Self::any_valid()
        }

        /// Checks that a `MaybeUninit<Self>` slot contains a valid bit pattern of `Self`.
        unsafe fn slot_is_valid(_slot: *const MaybeUninit<Self>) -> bool {
            true
        }
    }

    impl ValidFill for () {
        fn valid_fill_byte() -> u8 {
            0
        }
    }

    impl ValidFill for AlignedZst {
        fn valid_fill_byte() -> u8 {
            0
        }
    }

    impl ValidFill for u8 {
        fn valid_fill_byte() -> u8 {
            kani::any()
        }

        fn any_valid_with_tag(tag: u8) -> Self {
            tag
        }
    }

    impl ValidFill for bool {
        fn valid_fill_byte() -> u8 {
            kani::any::<bool>() as u8
        }

        fn any_valid_with_tag(tag: u8) -> Self {
            tag != 0
        }

        unsafe fn slot_is_valid(slot: *const MaybeUninit<Self>) -> bool {
            let b = unsafe { *(slot as *const u8) };
            b <= 1
        }
    }

    impl ValidFill for NonZero<u8> {
        fn valid_fill_byte() -> u8 {
            any_nonzero_u8().get()
        }

        fn any_valid() -> Self {
            any_nonzero_u8()
        }

        fn any_valid_with_tag(tag: u8) -> Self {
            kani::assume(tag != 0);
            unsafe { crate::mem::transmute::<u8, NonZero<u8>>(tag) }
        }

        unsafe fn slot_is_valid(slot: *const MaybeUninit<Self>) -> bool {
            let b = unsafe { *(slot as *const u8) };
            b != 0
        }
    }

    impl ValidFill for [u8; 3] {
        fn valid_fill_byte() -> u8 {
            kani::any()
        }

        fn any_valid_with_tag(tag: u8) -> Self {
            [tag, kani::any(), kani::any()]
        }
    }

    impl ValidFill for Padded {
        fn valid_fill_byte() -> u8 {
            kani::any::<bool>() as u8
        }

        fn any_valid_with_tag(tag: u8) -> Self {
            Padded { tag: tag != 0, val: kani::any() }
        }

        unsafe fn slot_is_valid(slot: *const MaybeUninit<Self>) -> bool {
            // `tag` is the first byte of `#[repr(C)] struct Padded { tag: bool, val: u32 }`.
            let b = unsafe { *(slot as *const u8) };
            b <= 1
        }
    }

    impl ValidFill for AlignedWord {
        fn valid_fill_byte() -> u8 {
            kani::any()
        }

        fn any_valid_with_tag(tag: u8) -> Self {
            let mut x: u64 = kani::any();
            unsafe {
                *(&raw mut x as *mut u8) = tag;
            }
            AlignedWord(x)
        }
    }

    impl ValidFill for LargeBytes {
        fn valid_fill_byte() -> u8 {
            // Concrete zero fill across the 2 KiB stride so CBMC does not bit-blast
            // 2,048 symbolic bytes per element copy. All small/ZST/Drop/over-aligned
            // types stay fully symbolic, and `LargeBytes::any()` keeps `tag` and `tail`
            // symbolic.
            0
        }

        fn any_valid_with_tag(tag: u8) -> Self {
            let mut lb: LargeBytes = kani::any();
            unsafe {
                *(&raw mut lb as *mut u8) = tag;
            }
            lb
        }
    }

    impl ValidFill for TrackedDrop {
        fn valid_fill_byte() -> u8 {
            any_nonzero_u8().get()
        }

        fn any_valid_with_tag(tag: u8) -> Self {
            kani::assume(tag != 0);
            TrackedDrop(unsafe { crate::mem::transmute::<u8, NonZero<u8>>(tag) })
        }

        unsafe fn slot_is_valid(slot: *const MaybeUninit<Self>) -> bool {
            let b = unsafe { *(slot as *const u8) };
            b != 0
        }
    }

    impl ValidFill for CountedDrop {
        fn valid_fill_byte() -> u8 {
            any_nonzero_u8().get()
        }

        fn any_valid_with_tag(tag: u8) -> Self {
            kani::assume(tag != 0);
            CountedDrop(unsafe { crate::mem::transmute::<u8, NonZero<u8>>(tag) })
        }

        unsafe fn slot_is_valid(slot: *const MaybeUninit<Self>) -> bool {
            let b = unsafe { *(slot as *const u8) };
            b != 0
        }
    }

    impl ValidFill for TrackedDropNoNiche {
        fn valid_fill_byte() -> u8 {
            kani::any()
        }

        fn any_valid_with_tag(tag: u8) -> Self {
            TrackedDropNoNiche(tag)
        }
    }

    impl ValidFill for PanickingDrop {
        fn valid_fill_byte() -> u8 {
            any_nonzero_u8().get()
        }

        fn any_valid() -> Self {
            PanickingDrop(any_nonzero_u8())
        }

        fn any_valid_with_tag(tag: u8) -> Self {
            kani::assume(tag != 0);
            PanickingDrop(unsafe { crate::mem::transmute::<u8, NonZero<u8>>(tag) })
        }

        unsafe fn slot_is_valid(slot: *const MaybeUninit<Self>) -> bool {
            let b = unsafe { *(slot as *const u8) };
            b != 0
        }
    }

    /// Owns an unbounded symbolic-length backing allocation of exact extent `[0..slice_len]`
    /// initialized with valid elements of `T` (or an arbitrary non-null aligned dangling
    /// pointer when `slice_len == 0` or `size_of::<T>() == 0`).
    pub(crate) struct SymbolicSlice<T: ValidFill> {
        alloc_ptr: *mut u8,
        alloc_bytes: usize,
        alloc_align: usize,
        slice_ptr: NonNull<T>,
        slice_len: usize,
        fill_byte: u8,
        _marker: PhantomData<T>,
    }

    impl<T: ValidFill> SymbolicSlice<T> {
        pub(crate) fn any() -> Self {
            let elem_size = size_of::<T>();
            let elem_align = align_of::<T>();

            if elem_size == 0 {
                let len: usize = kani::any();
                let addr: usize = kani::any();
                kani::assume(addr != 0 && addr % elem_align == 0);
                let slice_ptr = NonNull::new(ptr::without_provenance_mut::<T>(addr)).unwrap();
                return SymbolicSlice {
                    alloc_ptr: ptr::null_mut(),
                    alloc_bytes: 0,
                    alloc_align: elem_align,
                    slice_ptr,
                    slice_len: len,
                    fill_byte: 0,
                    _marker: PhantomData,
                };
            }

            let slice_len: usize = kani::any();
            kani::assume(slice_len <= MAX_SYMBOLIC_BYTES / elem_size);

            if slice_len == 0 {
                let addr: usize = kani::any();
                kani::assume(addr != 0 && addr % elem_align == 0);
                let slice_ptr = NonNull::new(ptr::without_provenance_mut::<T>(addr)).unwrap();
                return SymbolicSlice {
                    alloc_ptr: ptr::null_mut(),
                    alloc_bytes: 0,
                    alloc_align: elem_align,
                    slice_ptr,
                    slice_len: 0,
                    fill_byte: T::valid_fill_byte(),
                    _marker: PhantomData,
                };
            }

            // Allocate the exact active slice extent `[0..slice_len]` with zero trailing
            // or leading initialized padding bytes:
            //   1. Any off-by-one read before index 0 or at/past `slice_len` immediately
            //      fails CBMC's object-bounds check (even without `-Z uninit-checks`).
            //   2. Initializing the entire allocation from offset 0 hits CBMC's O(1)
            //      `array_of(fill)` fast path for both small and >1 KiB element types.
            let alloc_bytes = slice_len * elem_size;
            let alloc_ptr = unsafe { __rust_alloc(alloc_bytes, elem_align) };
            kani::assume(!alloc_ptr.is_null());
            kani::assume((alloc_ptr as usize) % elem_align == 0);

            let fill = T::valid_fill_byte();
            unsafe {
                ptr::write_bytes(alloc_ptr, fill, alloc_bytes);
            }

            let slice_ptr = unsafe { NonNull::new_unchecked(alloc_ptr as *mut T) };
            SymbolicSlice {
                alloc_ptr,
                alloc_bytes,
                alloc_align: elem_align,
                slice_ptr,
                slice_len,
                fill_byte: fill,
                _marker: PhantomData,
            }
        }

        pub(crate) fn fill_byte(&self) -> u8 {
            self.fill_byte
        }

        pub(crate) fn poke(&mut self, idx: usize, val: T) {
            if size_of::<T>() > 0 && idx < self.slice_len {
                unsafe {
                    ptr::write(self.slice_ptr.as_ptr().add(idx), val);
                }
            } else {
                let _ = ManuallyDrop::new(val);
            }
        }

        pub(crate) fn len(&self) -> usize {
            self.slice_len
        }

        pub(crate) fn as_slice(&self) -> &[T] {
            unsafe { slice::from_raw_parts(self.slice_ptr.as_ptr(), self.slice_len) }
        }

        pub(crate) fn iter(&self) -> slice::Iter<'_, T> {
            self.as_slice().iter()
        }
    }

    impl SymbolicSlice<u8> {
        /// Allocates an exact-sized unbounded symbolic-length `&[u8]` where every byte
        /// is initialized by an invariant-annotated loop to an independent symbolic `u8`
        /// (distinct per-element contents across the entire unbounded slice).
        pub(crate) fn any_distinct_u8() -> Self {
            let slice_len: usize = kani::any();
            kani::assume(slice_len <= MAX_SYMBOLIC_BYTES);
            if slice_len == 0 {
                let addr: usize = kani::any();
                kani::assume(addr != 0);
                let slice_ptr = NonNull::new(ptr::without_provenance_mut::<u8>(addr)).unwrap();
                return SymbolicSlice {
                    alloc_ptr: ptr::null_mut(),
                    alloc_bytes: 0,
                    alloc_align: 1,
                    slice_ptr,
                    slice_len: 0,
                    fill_byte: 0,
                    _marker: PhantomData,
                };
            }
            let alloc_ptr = unsafe { __rust_alloc(slice_len, 1) };
            kani::assume(!alloc_ptr.is_null());
            let mut i = 0usize;
            #[kani::loop_invariant(i <= slice_len)]
            #[kani::loop_modifies(&i, ptr::slice_from_raw_parts_mut(alloc_ptr, slice_len))]
            while i < slice_len {
                unsafe {
                    *alloc_ptr.add(i) = kani::any();
                }
                i += 1;
            }
            let slice_ptr = unsafe { NonNull::new_unchecked(alloc_ptr) };
            SymbolicSlice {
                alloc_ptr,
                alloc_bytes: slice_len,
                alloc_align: 1,
                slice_ptr,
                slice_len,
                fill_byte: 0,
                _marker: PhantomData,
            }
        }
    }

    impl SymbolicSlice<Padded> {
        /// Allocates an exact-sized unbounded symbolic-length `&[Padded]` initialized with
        /// valid `Padded` bytes plus two arbitrary symbolic elements written at two arbitrary
        /// symbolic indices, allowing distinct adjacent/distant `Padded` values while keeping
        /// every slot valid under `-Z valid-value-checks` and `-Z uninit-checks`.
        pub(crate) fn any_distinct_padded() -> Self {
            let mut s = Self::any();
            let len = s.len();
            if len > 0 {
                let i1: usize = kani::any();
                if i1 < len {
                    s.poke(i1, kani::any());
                }
                let i2: usize = kani::any();
                if i2 < len {
                    s.poke(i2, kani::any());
                }
            }
            s
        }
    }

    impl<T: ValidFill> Drop for SymbolicSlice<T> {
        fn drop(&mut self) {
            if !self.alloc_ptr.is_null() {
                unsafe {
                    __rust_dealloc(self.alloc_ptr, self.alloc_bytes, self.alloc_align);
                }
            }
        }
    }

    /// `TrustedRandomAccess` slice iterator with `MAY_HAVE_SIDE_EFFECT = true`
    /// and a real observable mutable state update (`self.effects`) on every
    /// `next`, `next_back`, and `__iterator_get_unchecked` call.
    #[derive(Clone)]
    pub(crate) struct SideEffectSliceIter<'a, T> {
        pub(crate) slice: &'a [T],
        pub(crate) start: usize,
        pub(crate) end: usize,
        pub(crate) effects: usize,
    }

    impl<'a, T> SideEffectSliceIter<'a, T> {
        pub(crate) fn new(slice: &'a [T]) -> Self {
            Self { slice, start: 0, end: slice.len(), effects: 0 }
        }
    }

    impl<'a, T> Iterator for SideEffectSliceIter<'a, T> {
        type Item = &'a T;

        fn next(&mut self) -> Option<&'a T> {
            if self.start < self.end {
                let idx = self.start;
                self.start += 1;
                self.effects = self.effects.wrapping_add(1);
                Some(crate::hint::black_box(&self.slice[idx]))
            } else {
                None
            }
        }

        fn size_hint(&self) -> (usize, Option<usize>) {
            let rem = self.end - self.start;
            (rem, Some(rem))
        }

        unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> &'a T
        where
            Self: TrustedRandomAccessNoCoerce,
        {
            self.effects = self.effects.wrapping_add(1);
            let elem = unsafe { self.slice.get_unchecked(self.start + idx) };
            crate::hint::black_box(elem)
        }
    }

    impl<'a, T> DoubleEndedIterator for SideEffectSliceIter<'a, T> {
        fn next_back(&mut self) -> Option<&'a T> {
            if self.start < self.end {
                self.end -= 1;
                self.effects = self.effects.wrapping_add(1);
                Some(crate::hint::black_box(&self.slice[self.end]))
            } else {
                None
            }
        }
    }

    impl<'a, T> ExactSizeIterator for SideEffectSliceIter<'a, T> {
        fn len(&self) -> usize {
            self.end - self.start
        }
    }

    impl<'a, T> FusedIterator for SideEffectSliceIter<'a, T> {}

    unsafe impl<'a, T> TrustedLen for SideEffectSliceIter<'a, T> {}

    unsafe impl<'a, T> TrustedRandomAccess for SideEffectSliceIter<'a, T> {}

    unsafe impl<'a, T> TrustedRandomAccessNoCoerce for SideEffectSliceIter<'a, T> {
        const MAY_HAVE_SIDE_EFFECT: bool = true;
    }

    /// Iterator implementing `TrustedRandomAccessNoCoerce` WITHOUT `TrustedRandomAccess`.
    #[derive(Clone)]
    pub(crate) struct OnlyTraNoCoerceIter<'a, T> {
        pub(crate) inner: slice::Iter<'a, T>,
    }

    impl<'a, T> OnlyTraNoCoerceIter<'a, T> {
        pub(crate) fn new(slice: &'a [T]) -> Self {
            Self { inner: slice.iter() }
        }
    }

    impl<'a, T> Iterator for OnlyTraNoCoerceIter<'a, T> {
        type Item = &'a T;

        fn next(&mut self) -> Option<&'a T> {
            self.inner.next()
        }

        fn size_hint(&self) -> (usize, Option<usize>) {
            self.inner.size_hint()
        }

        unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> &'a T
        where
            Self: TrustedRandomAccessNoCoerce,
        {
            unsafe { self.inner.__iterator_get_unchecked(idx) }
        }
    }

    unsafe impl<'a, T> TrustedRandomAccessNoCoerce for OnlyTraNoCoerceIter<'a, T> {
        const MAY_HAVE_SIDE_EFFECT: bool = false;
    }

    /// `TrustedLen` iterator whose remaining count `rem: u128` may exceed `usize::MAX`,
    /// returning `size_hint() == (usize::MAX, None)` while `rem > usize::MAX` so
    /// `Zip::spec_fold` exercises both `more == true` (multiple outer-loop iterations)
    /// and `more == false` (final chunk) unboundedly.
    pub(crate) struct WideTrustedLenIter<T> {
        pub(crate) rem: u128,
        _marker: PhantomData<T>,
    }

    impl<T> WideTrustedLenIter<T> {
        pub(crate) fn new(rem: u128) -> Self {
            Self { rem, _marker: PhantomData }
        }
    }

    impl<T: ValidFill> Iterator for WideTrustedLenIter<T> {
        type Item = T;

        fn next(&mut self) -> Option<T> {
            if self.rem > 0 {
                self.rem -= 1;
                Some(T::any_valid())
            } else {
                None
            }
        }

        fn size_hint(&self) -> (usize, Option<usize>) {
            if self.rem <= usize::MAX as u128 {
                let r = self.rem as usize;
                (r, Some(r))
            } else {
                (usize::MAX, None)
            }
        }
    }

    unsafe impl<T: ValidFill> TrustedLen for WideTrustedLenIter<T> {}

    /// Invariant-only helper trait for `Zip::fold`, `Zip::spec_fold`, `Zip::nth`,
    /// `Zip::super_nth`, `Zip::next_back`, `Skip::__iterator_get_unchecked`, and
    /// `ArrayChunks::fold` loop contracts.
    /// `kani_backing_token` is called strictly outside loops, while `kani_rem_u128`
    /// and `kani_iter_valid` are called strictly inside `#[safety::loop_invariant]`
    /// with zero shared callees on specialized impls (avoiding kani#4796).
    ///
    /// The blanket default impl checks the real `Iterator::size_hint` well-formedness
    /// invariant (`lo <= hi` when `hi = Some(h)`) and lower bound `lo` rather than
    /// returning `false` or a trivial `true`. This default is non-breaking for unlisted
    /// pointer-free, niche-free iterators (e.g., integer-counter iterators); unlisted
    /// iterators carrying raw pointers or enum/niche discriminants (such as `iter::Once`
    /// or `Map<slice::Iter, _>`) require a specialization and fail conservatively rather
    /// than passing unsoundly. Every specialized Challenge 16 harness asserts
    /// `kani_iter_is_specialized_outside() == true` (a separate outside-loop method
    /// to avoid DFCC arity mismatch `kani#4796`) so none can silently fall back.
    /// Helper trait decoupling `Iterator::size_hint` from `KaniIterInv`'s blanket
    /// specialization (`min_specialization` forbids extra bounds on child impls) so
    /// specialized `KaniIterInv` impls never monomorphize `size_hint()` into CBMC
    /// loop-invariant GOTO graphs.
    pub(crate) trait KaniIterSizeHint {
        fn kani_iter_sh_valid(&self) -> bool;
        fn kani_iter_sh_lo(&self) -> u128;
    }

    impl<I: Iterator> KaniIterSizeHint for I {
        #[inline(always)]
        fn kani_iter_sh_valid(&self) -> bool {
            let (lo, hi) = self.size_hint();
            match hi {
                Some(h) => lo <= h,
                None => true,
            }
        }

        #[inline(always)]
        fn kani_iter_sh_lo(&self) -> u128 {
            self.size_hint().0 as u128
        }
    }

    pub(crate) trait KaniIterInv {
        fn kani_iter_is_specialized_outside(&self) -> bool;
        fn kani_backing_token(&self) -> (*const (), *const (), u64, u64);
        fn kani_rem_u128<S: KaniIterSizeHint>(&self, sh: &S) -> u128;
        fn kani_iter_valid<S: KaniIterSizeHint>(
            &self,
            tok: (*const (), *const (), u64, u64),
            sh: &S,
        ) -> bool;
        fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>];
    }

    #[inline(always)]
    pub(crate) fn kani_iter_valid_or_default<I: Iterator>(
        it: &I,
        tok: (*const (), *const (), u64, u64),
    ) -> bool {
        it.kani_iter_valid(tok, it)
    }

    #[inline(always)]
    pub(crate) fn kani_iter_rem_or_default<I: Iterator>(it: &I) -> u128 {
        it.kani_rem_u128(it)
    }

    impl<I> KaniIterInv for I {
        #[inline(always)]
        default fn kani_iter_is_specialized_outside(&self) -> bool {
            false
        }
        default fn kani_backing_token(&self) -> (*const (), *const (), u64, u64) {
            (ptr::null(), ptr::null(), 0, 0)
        }
        default fn kani_rem_u128<S: KaniIterSizeHint>(&self, sh: &S) -> u128 {
            sh.kani_iter_sh_lo()
        }
        default fn kani_iter_valid<S: KaniIterSizeHint>(
            &self,
            _tok: (*const (), *const (), u64, u64),
            sh: &S,
        ) -> bool {
            sh.kani_iter_sh_valid()
        }
        default fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(
                (self as *const Self).cast::<MaybeUninit<u8>>(),
                size_of::<Self>(),
            )
        }
    }

    impl<T> KaniIterInv for slice::Iter<'_, T> {
        #[inline(always)]
        fn kani_iter_is_specialized_outside(&self) -> bool {
            true
        }
        fn kani_backing_token(&self) -> (*const (), *const (), u64, u64) {
            let (p, e) = self.kani_raw_parts();
            (p, e, 0, 0)
        }
        fn kani_rem_u128<S: KaniIterSizeHint>(&self, _sh: &S) -> u128 {
            self.kani_rem_elems() as u128
        }
        fn kani_iter_valid<S: KaniIterSizeHint>(
            &self,
            tok: (*const (), *const (), u64, u64),
            _sh: &S,
        ) -> bool {
            self.kani_matches_subrange(tok.0, tok.1)
        }
        fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(
                (&raw const KANI_WRITE_DUMMY_SLOT).cast::<MaybeUninit<u8>>(),
                0,
            )
        }
    }

    impl<T> KaniIterInv for slice::IterMut<'_, T> {
        #[inline(always)]
        fn kani_iter_is_specialized_outside(&self) -> bool {
            true
        }
        fn kani_backing_token(&self) -> (*const (), *const (), u64, u64) {
            let (p, e) = self.kani_raw_parts();
            (p, e, 0, 0)
        }
        fn kani_rem_u128<S: KaniIterSizeHint>(&self, _sh: &S) -> u128 {
            self.kani_rem_elems() as u128
        }
        fn kani_iter_valid<S: KaniIterSizeHint>(
            &self,
            tok: (*const (), *const (), u64, u64),
            _sh: &S,
        ) -> bool {
            self.kani_matches_subrange(tok.0, tok.1)
        }
        fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(
                (&raw const KANI_WRITE_DUMMY_SLOT).cast::<MaybeUninit<u8>>(),
                0,
            )
        }
    }

    impl<T, const N: usize> KaniIterInv for crate::array::IntoIter<T, N> {
        #[inline(always)]
        fn kani_iter_is_specialized_outside(&self) -> bool {
            true
        }
        fn kani_backing_token(&self) -> (*const (), *const (), u64, u64) {
            let (s, e) = self.kani_alive_bounds();
            (ptr::null(), ptr::null(), s as u64, e as u64)
        }
        fn kani_rem_u128<S: KaniIterSizeHint>(&self, _sh: &S) -> u128 {
            let (s, e) = self.kani_inv_alive_bounds();
            (e - s) as u128
        }
        fn kani_iter_valid<S: KaniIterSizeHint>(
            &self,
            tok: (*const (), *const (), u64, u64),
            _sh: &S,
        ) -> bool {
            let (s, e) = self.kani_inv_alive_bounds();
            let init_s = tok.2 as usize;
            let init_e = tok.3 as usize;
            s >= init_s && s <= e && e <= init_e && init_e <= N
        }
        fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(
                (&raw const KANI_WRITE_DUMMY_SLOT).cast::<MaybeUninit<u8>>(),
                0,
            )
        }
    }

    macro_rules! impl_kani_iter_inv_range_unsigned {
        ($($ty:ty),*) => {
            $(
                impl KaniIterInv for crate::ops::Range<$ty> {
                    #[inline(always)]
                    fn kani_iter_is_specialized_outside(&self) -> bool {
                        true
                    }
                    fn kani_backing_token(&self) -> (*const (), *const (), u64, u64) {
                        (ptr::null(), ptr::null(), self.start as u64, self.end as u64)
                    }
                    fn kani_rem_u128<S: KaniIterSizeHint>(&self, _sh: &S) -> u128 {
                        if self.start <= self.end {
                            (self.end - self.start) as u128
                        } else {
                            0
                        }
                    }
                    fn kani_iter_valid<S: KaniIterSizeHint>(
                        &self,
                        tok: (*const (), *const (), u64, u64),
                        _sh: &S,
                    ) -> bool {
                        let init_s = tok.2 as $ty;
                        let init_e = tok.3 as $ty;
                        self.end == init_e
                            && self.start >= init_s
                            && (init_s > init_e || self.start <= init_e)
                    }
                    fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>] {
                        ptr::slice_from_raw_parts(
                            (&raw const KANI_WRITE_DUMMY_SLOT).cast::<MaybeUninit<u8>>(),
                            0,
                        )
                    }
                }
            )*
        };
    }

    macro_rules! impl_kani_iter_inv_range_signed {
        ($(($ty:ty, $u:ty)),*) => {
            $(
                impl KaniIterInv for crate::ops::Range<$ty> {
                    #[inline(always)]
                    fn kani_iter_is_specialized_outside(&self) -> bool {
                        true
                    }
                    fn kani_backing_token(&self) -> (*const (), *const (), u64, u64) {
                        (ptr::null(), ptr::null(), self.start as u64, self.end as u64)
                    }
                    fn kani_rem_u128<S: KaniIterSizeHint>(&self, _sh: &S) -> u128 {
                        if self.start <= self.end {
                            crate::intrinsics::wrapping_sub(self.end as $u, self.start as $u)
                                as u128
                        } else {
                            0
                        }
                    }
                    fn kani_iter_valid<S: KaniIterSizeHint>(
                        &self,
                        tok: (*const (), *const (), u64, u64),
                        _sh: &S,
                    ) -> bool {
                        let init_s = tok.2 as $ty;
                        let init_e = tok.3 as $ty;
                        self.end == init_e
                            && self.start >= init_s
                            && (init_s > init_e || self.start <= init_e)
                    }
                    fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>] {
                        ptr::slice_from_raw_parts(
                            (&raw const KANI_WRITE_DUMMY_SLOT).cast::<MaybeUninit<u8>>(),
                            0,
                        )
                    }
                }
            )*
        };
    }

    impl_kani_iter_inv_range_unsigned!(usize, u8, u16, u32, u64);
    impl_kani_iter_inv_range_signed!((isize, usize), (i8, u8), (i16, u16), (i32, u32), (i64, u64));

    impl<T> KaniIterInv for crate::iter::Empty<T> {
        #[inline(always)]
        fn kani_iter_is_specialized_outside(&self) -> bool {
            true
        }
        fn kani_backing_token(&self) -> (*const (), *const (), u64, u64) {
            (ptr::null(), ptr::null(), 0, 0)
        }
        fn kani_rem_u128<S: KaniIterSizeHint>(&self, _sh: &S) -> u128 {
            0
        }
        fn kani_iter_valid<S: KaniIterSizeHint>(
            &self,
            tok: (*const (), *const (), u64, u64),
            _sh: &S,
        ) -> bool {
            // `Empty<T>` is a stateless ZST (`size_of::<Self>() == 0`) with 0 remaining items.
            tok.2 == 0 && tok.3 == 0
        }
        fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(
                (&raw const KANI_WRITE_DUMMY_SLOT).cast::<MaybeUninit<u8>>(),
                0,
            )
        }
    }

    impl<I> KaniIterInv for super::Take<I> {
        #[inline(always)]
        fn kani_iter_is_specialized_outside(&self) -> bool {
            self.kani_parts().0.kani_iter_is_specialized_outside()
        }
        fn kani_backing_token(&self) -> (*const (), *const (), u64, u64) {
            self.kani_parts().0.kani_backing_token()
        }
        fn kani_rem_u128<S: KaniIterSizeHint>(&self, sh: &S) -> u128 {
            let (inner, n) = self.kani_inv_parts();
            let inner_rem = inner.kani_rem_u128(sh);
            let n_u128 = n as u128;
            if inner_rem < n_u128 { inner_rem } else { n_u128 }
        }
        fn kani_iter_valid<S: KaniIterSizeHint>(
            &self,
            tok: (*const (), *const (), u64, u64),
            sh: &S,
        ) -> bool {
            self.kani_inv_parts().0.kani_iter_valid(tok, sh)
        }
        fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(
                (self as *const Self).cast::<MaybeUninit<u8>>(),
                size_of::<Self>(),
            )
        }
    }

    impl<T> KaniIterInv for WideTrustedLenIter<T> {
        #[inline(always)]
        fn kani_iter_is_specialized_outside(&self) -> bool {
            true
        }
        fn kani_backing_token(&self) -> (*const (), *const (), u64, u64) {
            (ptr::null(), ptr::null(), self.rem as u64, (self.rem >> 64) as u64)
        }
        fn kani_rem_u128<S: KaniIterSizeHint>(&self, _sh: &S) -> u128 {
            self.rem
        }
        fn kani_iter_valid<S: KaniIterSizeHint>(
            &self,
            tok: (*const (), *const (), u64, u64),
            _sh: &S,
        ) -> bool {
            let init_rem = ((tok.3 as u128) << 64) | (tok.2 as u128);
            self.rem <= init_rem
        }
        fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(
                (&raw const self.rem).cast::<MaybeUninit<u8>>(),
                size_of::<u128>(),
            )
        }
    }

    impl<T> KaniIterInv for OnlyTraNoCoerceIter<'_, T> {
        #[inline(always)]
        fn kani_iter_is_specialized_outside(&self) -> bool {
            true
        }
        fn kani_backing_token(&self) -> (*const (), *const (), u64, u64) {
            let (p, e) = self.inner.kani_raw_parts();
            (p, e, 0, 0)
        }
        fn kani_rem_u128<S: KaniIterSizeHint>(&self, _sh: &S) -> u128 {
            self.inner.kani_rem_elems() as u128
        }
        fn kani_iter_valid<S: KaniIterSizeHint>(
            &self,
            tok: (*const (), *const (), u64, u64),
            _sh: &S,
        ) -> bool {
            self.inner.kani_matches_raw_parts(tok.0, tok.1)
        }
        fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(
                (&raw const KANI_WRITE_DUMMY_SLOT).cast::<MaybeUninit<u8>>(),
                0,
            )
        }
    }

    impl<T> KaniIterInv for super::Copied<slice::Iter<'_, T>> {
        #[inline(always)]
        fn kani_iter_is_specialized_outside(&self) -> bool {
            true
        }
        fn kani_backing_token(&self) -> (*const (), *const (), u64, u64) {
            let (p, e) = self.kani_inner().kani_raw_parts();
            (p, e, 0, 0)
        }
        fn kani_rem_u128<S: KaniIterSizeHint>(&self, _sh: &S) -> u128 {
            self.kani_inv_inner().kani_rem_elems() as u128
        }
        fn kani_iter_valid<S: KaniIterSizeHint>(
            &self,
            tok: (*const (), *const (), u64, u64),
            _sh: &S,
        ) -> bool {
            self.kani_inv_inner().kani_matches_subrange(tok.0, tok.1)
        }
        fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(
                (&raw const KANI_WRITE_DUMMY_SLOT).cast::<MaybeUninit<u8>>(),
                0,
            )
        }
    }

    impl<T> KaniIterInv for super::Cloned<slice::Iter<'_, T>> {
        #[inline(always)]
        fn kani_iter_is_specialized_outside(&self) -> bool {
            true
        }
        fn kani_backing_token(&self) -> (*const (), *const (), u64, u64) {
            let (p, e) = self.kani_inner().kani_raw_parts();
            (p, e, 0, 0)
        }
        fn kani_rem_u128<S: KaniIterSizeHint>(&self, _sh: &S) -> u128 {
            self.kani_inv_inner().kani_rem_elems() as u128
        }
        fn kani_iter_valid<S: KaniIterSizeHint>(
            &self,
            tok: (*const (), *const (), u64, u64),
            _sh: &S,
        ) -> bool {
            self.kani_inv_inner().kani_matches_subrange(tok.0, tok.1)
        }
        fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(
                (&raw const KANI_WRITE_DUMMY_SLOT).cast::<MaybeUninit<u8>>(),
                0,
            )
        }
    }

    impl<T> KaniIterInv for super::Cloned<SideEffectSliceIter<'_, T>> {
        #[inline(always)]
        fn kani_iter_is_specialized_outside(&self) -> bool {
            true
        }
        fn kani_backing_token(&self) -> (*const (), *const (), u64, u64) {
            self.kani_inner().kani_backing_token()
        }
        fn kani_rem_u128<S: KaniIterSizeHint>(&self, sh: &S) -> u128 {
            self.kani_inv_inner().kani_rem_u128(sh)
        }
        fn kani_iter_valid<S: KaniIterSizeHint>(
            &self,
            tok: (*const (), *const (), u64, u64),
            sh: &S,
        ) -> bool {
            self.kani_inv_inner().kani_iter_valid(tok, sh)
        }
        fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>] {
            self.kani_inner().kani_get_unchecked_mod_bytes()
        }
    }

    impl<T> KaniIterInv for SideEffectSliceIter<'_, T> {
        #[inline(always)]
        fn kani_iter_is_specialized_outside(&self) -> bool {
            true
        }
        fn kani_backing_token(&self) -> (*const (), *const (), u64, u64) {
            (self.slice as *const [T] as *const (), ptr::null(), self.slice.len() as u64, 0)
        }
        fn kani_rem_u128<S: KaniIterSizeHint>(&self, _sh: &S) -> u128 {
            (self.end - self.start) as u128
        }
        fn kani_iter_valid<S: KaniIterSizeHint>(
            &self,
            tok: (*const (), *const (), u64, u64),
            _sh: &S,
        ) -> bool {
            let cur_ptr = self.slice as *const [T] as *const ();
            let cur_len = crate::intrinsics::ptr_metadata(self.slice as *const [T]);
            let orig_len = tok.2 as usize;
            cur_ptr == tok.0
                && cur_len == orig_len
                && self.start <= self.end
                && self.end <= orig_len
        }
        fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(
                (&raw const self.effects).cast::<MaybeUninit<u8>>(),
                size_of::<usize>(),
            )
        }
    }

    /// Const-callable raw pointer equality for `#[cfg(kani)]` loop invariants in `const fn`.
    #[inline(always)]
    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    pub(crate) const fn kani_ptr_eq(a: *const (), b: *const ()) -> bool {
        const fn at_const(_a: *const (), _b: *const ()) -> bool {
            true
        }
        #[inline(always)]
        fn at_runtime(a: *const (), b: *const ()) -> bool {
            a == b
        }
        crate::intrinsics::const_eval_select((a, b), at_const, at_runtime)
    }

    /// Copy/const-cloneable token returned by `KaniWriteIter::kani_write_token` so
    /// `on_entry(...)` inside `const unsafe fn array::write` can call `.clone()` in const context.
    /// Pointer fields (`0..=2`) carry backing provenance; integer fields (`3..=4`) carry
    /// bounds/quotas directly without integer-to-pointer round-trips.
    #[derive(Copy, Clone)]
    pub(crate) struct KaniWriteToken(
        pub(crate) *const (),
        pub(crate) *const (),
        pub(crate) *const (),
        pub(crate) usize,
        pub(crate) usize,
    );

    impl KaniWriteToken {
        #[inline(always)]
        #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
        pub(crate) const fn clone(&self) -> Self {
            *self
        }
    }

    /// Helper trait decoupling `[const] Iterator::size_hint` from `KaniWriteIter`'s
    /// blanket specialization so specialized `KaniWriteIter` impls never monomorphize
    /// `size_hint()` into CBMC loop-invariant GOTO graphs (avoiding 64-bit `byte_span / 3`
    /// division blowup on `[u8; 3]` slices and DFCC bloat).
    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    pub(crate) const trait KaniWriteSizeHint {
        fn kani_write_sh_lo(&self) -> usize;
    }

    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    const impl<I: [const] Iterator> KaniWriteSizeHint for I {
        #[inline(always)]
        fn kani_write_sh_lo(&self) -> usize {
            self.size_hint().0
        }
    }

    /// Const-compatible invariant helper for `core::array::write`.
    /// `kani_write_token` and `kani_write_mod_ptr_{0,1,2}` are called strictly outside the loop
    /// (via `on_entry(...)` and `kani::loop_modifies(...)`) while `kani_write_inv` is called
    /// strictly inside `#[safety::loop_invariant]` (avoiding kani#4796).
    ///
    /// For concrete stdlib iterators (`Take<Rev<&mut slice::Iter>>`, `slice::Iter`,
    /// `slice::IterMut`, `array::IntoIter`, `Range<usize>`, `Empty`) and compositional
    /// wrappers (`&mut I`, `Copied<I>`, `Cloned<I>`), `kani_write_inv` statically dispatches
    /// to exact structural step checks without monomorphizing `size_hint()`, while narrowing
    /// the write set. For unlisted pointer-free, niche-free `TrustedLen` iterators (e.g.,
    /// `Range<u32>` or integer-counter iterators), the blanket `default fn kani_write_inv`
    /// enforces the generic `TrustedLen` progress invariant `from.size_hint().0 >= len - k`.
    /// Unlisted iterators carrying raw pointers or enum/niche discriminants (such as
    /// `iter::Once` or `Map<slice::Iter, _>`) require a specialization and fail conservatively
    /// rather than passing unsoundly.
    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    pub(crate) const trait KaniWriteIter {
        fn kani_write_is_specialized_outside(&self) -> bool;
        fn kani_write_token(&self) -> KaniWriteToken;
        fn kani_write_mod_ptr_0(&self) -> *const usize;
        fn kani_write_mod_ptr_1(&self) -> *const *const ();
        fn kani_write_mod_ptr_2(&self) -> *const [MaybeUninit<u8>];
        fn kani_write_inv<S: [const] KaniWriteSizeHint>(
            &self,
            tok: KaniWriteToken,
            k: usize,
            len: usize,
            sh: &S,
        ) -> bool;
    }

    static KANI_WRITE_DUMMY_SLOT: usize = 0x243F_6A88_85A3_08D3;

    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    const impl<I> KaniWriteIter for I {
        #[inline(always)]
        default fn kani_write_is_specialized_outside(&self) -> bool {
            false
        }
        default fn kani_write_token(&self) -> KaniWriteToken {
            KaniWriteToken(ptr::null(), ptr::null(), ptr::null(), 0, 0)
        }
        default fn kani_write_mod_ptr_0(&self) -> *const usize {
            &raw const KANI_WRITE_DUMMY_SLOT
        }
        default fn kani_write_mod_ptr_1(&self) -> *const *const () {
            &raw const KANI_WRITE_DUMMY_SLOT as *const *const ()
        }
        default fn kani_write_mod_ptr_2(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts((self as *const I).cast::<MaybeUninit<u8>>(), size_of::<I>())
        }
        default fn kani_write_inv<S: [const] KaniWriteSizeHint>(
            &self,
            _tok: KaniWriteToken,
            k: usize,
            len: usize,
            sh: &S,
        ) -> bool {
            sh.kani_write_sh_lo() >= len - k
        }
    }

    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    const impl<I> KaniWriteIter for &mut I {
        #[inline(always)]
        fn kani_write_is_specialized_outside(&self) -> bool {
            (**self).kani_write_is_specialized_outside()
        }
        fn kani_write_token(&self) -> KaniWriteToken {
            (**self).kani_write_token()
        }
        fn kani_write_mod_ptr_0(&self) -> *const usize {
            (**self).kani_write_mod_ptr_0()
        }
        fn kani_write_mod_ptr_1(&self) -> *const *const () {
            (**self).kani_write_mod_ptr_1()
        }
        fn kani_write_mod_ptr_2(&self) -> *const [MaybeUninit<u8>] {
            (**self).kani_write_mod_ptr_2()
        }
        fn kani_write_inv<S: [const] KaniWriteSizeHint>(
            &self,
            tok: KaniWriteToken,
            k: usize,
            len: usize,
            sh: &S,
        ) -> bool {
            (**self).kani_write_inv(tok, k, len, sh)
        }
    }

    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    const impl<I> KaniWriteIter for super::Copied<I> {
        #[inline(always)]
        fn kani_write_is_specialized_outside(&self) -> bool {
            self.kani_inner().kani_write_is_specialized_outside()
        }
        fn kani_write_token(&self) -> KaniWriteToken {
            self.kani_inner().kani_write_token()
        }
        fn kani_write_mod_ptr_0(&self) -> *const usize {
            self.kani_inner().kani_write_mod_ptr_0()
        }
        fn kani_write_mod_ptr_1(&self) -> *const *const () {
            self.kani_inner().kani_write_mod_ptr_1()
        }
        fn kani_write_mod_ptr_2(&self) -> *const [MaybeUninit<u8>] {
            self.kani_inner().kani_write_mod_ptr_2()
        }
        fn kani_write_inv<S: [const] KaniWriteSizeHint>(
            &self,
            tok: KaniWriteToken,
            k: usize,
            len: usize,
            sh: &S,
        ) -> bool {
            self.kani_inv_inner().kani_write_inv(tok, k, len, sh)
        }
    }

    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    const impl<I> KaniWriteIter for super::Cloned<I> {
        #[inline(always)]
        fn kani_write_is_specialized_outside(&self) -> bool {
            self.kani_inner().kani_write_is_specialized_outside()
        }
        fn kani_write_token(&self) -> KaniWriteToken {
            self.kani_inner().kani_write_token()
        }
        fn kani_write_mod_ptr_0(&self) -> *const usize {
            self.kani_inner().kani_write_mod_ptr_0()
        }
        fn kani_write_mod_ptr_1(&self) -> *const *const () {
            self.kani_inner().kani_write_mod_ptr_1()
        }
        fn kani_write_mod_ptr_2(&self) -> *const [MaybeUninit<u8>] {
            self.kani_inner().kani_write_mod_ptr_2()
        }
        fn kani_write_inv<S: [const] KaniWriteSizeHint>(
            &self,
            tok: KaniWriteToken,
            k: usize,
            len: usize,
            sh: &S,
        ) -> bool {
            self.kani_inv_inner().kani_write_inv(tok, k, len, sh)
        }
    }

    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    const impl KaniWriteIter for crate::ops::Range<usize> {
        #[inline(always)]
        fn kani_write_is_specialized_outside(&self) -> bool {
            true
        }
        fn kani_write_token(&self) -> KaniWriteToken {
            KaniWriteToken(ptr::null(), ptr::null(), ptr::null(), self.start, self.end)
        }

        fn kani_write_mod_ptr_0(&self) -> *const usize {
            &raw const self.start
        }

        fn kani_write_mod_ptr_1(&self) -> *const *const () {
            &raw const KANI_WRITE_DUMMY_SLOT as *const *const ()
        }

        fn kani_write_mod_ptr_2(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(
                (&raw const KANI_WRITE_DUMMY_SLOT).cast::<MaybeUninit<u8>>(),
                0,
            )
        }

        fn kani_write_inv<S: [const] KaniWriteSizeHint>(
            &self,
            tok: KaniWriteToken,
            k: usize,
            len: usize,
            _sh: &S,
        ) -> bool {
            let init_start = tok.3;
            let init_end = tok.4;
            if init_start <= init_end {
                init_end - init_start >= len && self.end == init_end && self.start == init_start + k
            } else {
                len == 0 && k == 0 && self.start == init_start && self.end == init_end
            }
        }
    }

    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    const impl<'a, T> KaniWriteIter for slice::Iter<'a, T> {
        #[inline(always)]
        fn kani_write_is_specialized_outside(&self) -> bool {
            true
        }
        fn kani_write_token(&self) -> KaniWriteToken {
            let (p, e) = self.kani_raw_parts();
            KaniWriteToken(ptr::null(), p, e, 0, 0)
        }

        fn kani_write_mod_ptr_0(&self) -> *const usize {
            &raw const KANI_WRITE_DUMMY_SLOT
        }

        fn kani_write_mod_ptr_1(&self) -> *const *const () {
            if const { size_of::<T>() == 0 } { self.kani_end_ptr() } else { self.kani_ptr_ptr() }
        }

        fn kani_write_mod_ptr_2(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(
                (&raw const KANI_WRITE_DUMMY_SLOT).cast::<MaybeUninit<u8>>(),
                0,
            )
        }

        fn kani_write_inv<S: [const] KaniWriteSizeHint>(
            &self,
            tok: KaniWriteToken,
            k: usize,
            len: usize,
            _sh: &S,
        ) -> bool {
            self.kani_matches_forward_step(tok.1, tok.2, k, len)
        }
    }

    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    const impl<'a, T> KaniWriteIter for slice::IterMut<'a, T> {
        #[inline(always)]
        fn kani_write_is_specialized_outside(&self) -> bool {
            true
        }
        fn kani_write_token(&self) -> KaniWriteToken {
            let (p, e) = self.kani_raw_parts();
            KaniWriteToken(ptr::null(), p, e, 0, 0)
        }

        fn kani_write_mod_ptr_0(&self) -> *const usize {
            &raw const KANI_WRITE_DUMMY_SLOT
        }

        fn kani_write_mod_ptr_1(&self) -> *const *const () {
            if const { size_of::<T>() == 0 } { self.kani_end_ptr() } else { self.kani_ptr_ptr() }
        }

        fn kani_write_mod_ptr_2(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(
                (&raw const KANI_WRITE_DUMMY_SLOT).cast::<MaybeUninit<u8>>(),
                0,
            )
        }

        fn kani_write_inv<S: [const] KaniWriteSizeHint>(
            &self,
            tok: KaniWriteToken,
            k: usize,
            len: usize,
            _sh: &S,
        ) -> bool {
            self.kani_matches_forward_step(tok.1, tok.2, k, len)
        }
    }

    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    const impl<T, const N: usize> KaniWriteIter for crate::array::IntoIter<T, N> {
        #[inline(always)]
        fn kani_write_is_specialized_outside(&self) -> bool {
            true
        }
        fn kani_write_token(&self) -> KaniWriteToken {
            let (s, e) = self.kani_alive_bounds();
            KaniWriteToken(ptr::null(), ptr::null(), ptr::null(), s, e)
        }

        fn kani_write_mod_ptr_0(&self) -> *const usize {
            &raw const KANI_WRITE_DUMMY_SLOT
        }

        fn kani_write_mod_ptr_1(&self) -> *const *const () {
            &raw const KANI_WRITE_DUMMY_SLOT as *const *const ()
        }

        fn kani_write_mod_ptr_2(&self) -> *const [MaybeUninit<u8>] {
            self.kani_alive_bytes()
        }

        fn kani_write_inv<S: [const] KaniWriteSizeHint>(
            &self,
            tok: KaniWriteToken,
            k: usize,
            len: usize,
            _sh: &S,
        ) -> bool {
            let init_s = tok.3;
            let init_e = tok.4;
            let (cur_s, cur_e) = self.kani_inv_alive_bounds();
            init_s <= init_e
                && init_e <= N
                && init_e - init_s >= len
                && cur_e == init_e
                && cur_s == init_s + k
        }
    }

    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    const impl<T> KaniWriteIter for crate::iter::Empty<T> {
        #[inline(always)]
        fn kani_write_is_specialized_outside(&self) -> bool {
            true
        }
        fn kani_write_token(&self) -> KaniWriteToken {
            KaniWriteToken(ptr::null(), ptr::null(), ptr::null(), 0, 0)
        }

        fn kani_write_mod_ptr_0(&self) -> *const usize {
            &raw const KANI_WRITE_DUMMY_SLOT
        }

        fn kani_write_mod_ptr_1(&self) -> *const *const () {
            &raw const KANI_WRITE_DUMMY_SLOT as *const *const ()
        }

        fn kani_write_mod_ptr_2(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(
                (&raw const KANI_WRITE_DUMMY_SLOT).cast::<MaybeUninit<u8>>(),
                0,
            )
        }

        fn kani_write_inv<S: [const] KaniWriteSizeHint>(
            &self,
            _tok: KaniWriteToken,
            k: usize,
            len: usize,
            _sh: &S,
        ) -> bool {
            k == 0 && len == 0
        }
    }

    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    const impl<'a, T> KaniWriteIter for super::Take<super::Rev<&mut slice::Iter<'a, T>>> {
        #[inline(always)]
        fn kani_write_is_specialized_outside(&self) -> bool {
            true
        }
        fn kani_write_token(&self) -> KaniWriteToken {
            let (rev, init_n) = self.kani_parts();
            let inner: &slice::Iter<'a, T> = *rev.kani_inner();
            let (p, e) = inner.kani_raw_parts();
            KaniWriteToken(&raw const *inner as *const (), p, e, init_n, 0)
        }

        fn kani_write_mod_ptr_0(&self) -> *const usize {
            self.kani_n_ptr()
        }

        fn kani_write_mod_ptr_1(&self) -> *const *const () {
            let inner: &slice::Iter<'a, T> = *self.kani_parts().0.kani_inner();
            inner.kani_end_ptr()
        }

        fn kani_write_mod_ptr_2(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(
                (&raw const KANI_WRITE_DUMMY_SLOT).cast::<MaybeUninit<u8>>(),
                0,
            )
        }

        fn kani_write_inv<S: [const] KaniWriteSizeHint>(
            &self,
            tok: KaniWriteToken,
            k: usize,
            len: usize,
            _sh: &S,
        ) -> bool {
            let (rev, n) = self.kani_inv_parts();
            let inner: &slice::Iter<'a, T> = *rev.kani_inv_inner();
            kani_ptr_eq(&raw const *inner as *const (), tok.0)
                && tok.3 >= len
                && n == tok.3 - k
                && inner.kani_matches_back_step(tok.1, tok.2, k, len)
        }
    }

    /// Re-entrant, provenance-preserving ghost bridge allowing
    /// `UnboundedChunkSliceIter::try_for_each` to attach an inductive loop contract
    /// over the closure-captured `initialized` counter and `[MaybeUninit<Out>; N]`
    /// output buffer inside `Filter::next_chunk_dropless` and `FilterMap::next_chunk`
    /// without altering any non-Kani code (kani#4893).
    ///
    /// Passes raw pointers (`*mut usize`, `*mut [MaybeUninit<u8>]`) directly to
    /// `#[kani::loop_modifies(...)]` (avoiding any `&mut` reference creation that
    /// could alias the closure's live `&mut` captures under Stacked/Tree Borrows).
    static mut CHUNK_GHOST_INIT_SENTINEL: usize = 0x9E37_79B9_7F4A_7C15;
    static mut CHUNK_GHOST_ARR_SENTINEL: [MaybeUninit<u8>; 1] = [MaybeUninit::new(0x94)];
    pub(crate) static mut CHUNK_GHOST_INIT_PTR: *mut usize = &raw mut CHUNK_GHOST_INIT_SENTINEL;
    pub(crate) static mut CHUNK_GHOST_LIMIT: usize = 0xBF58_476D_1CE4_E5B9;
    pub(crate) static mut CHUNK_GHOST_ARR_PTR: *mut MaybeUninit<u8> =
        (&raw mut CHUNK_GHOST_ARR_SENTINEL).cast::<MaybeUninit<u8>>();
    pub(crate) static mut CHUNK_GHOST_ARR_BYTES: usize = 0xD6E8_FEB8_6659_FD93;

    pub(crate) struct ChunkGhostGuard {
        prev_init: *mut usize,
        prev_limit: usize,
        prev_arr: *mut MaybeUninit<u8>,
        prev_bytes: usize,
    }

    impl Drop for ChunkGhostGuard {
        #[inline]
        fn drop(&mut self) {
            unsafe {
                CHUNK_GHOST_INIT_PTR = self.prev_init;
                CHUNK_GHOST_LIMIT = self.prev_limit;
                CHUNK_GHOST_ARR_PTR = self.prev_arr;
                CHUNK_GHOST_ARR_BYTES = self.prev_bytes;
            }
        }
    }

    #[inline]
    pub(crate) fn register_chunk_ghost<Out, const N: usize>(
        init: *mut usize,
        arr: *mut MaybeUninit<Out>,
    ) -> ChunkGhostGuard {
        unsafe {
            let guard = ChunkGhostGuard {
                prev_init: CHUNK_GHOST_INIT_PTR,
                prev_limit: CHUNK_GHOST_LIMIT,
                prev_arr: CHUNK_GHOST_ARR_PTR,
                prev_bytes: CHUNK_GHOST_ARR_BYTES,
            };
            CHUNK_GHOST_INIT_PTR = init;
            CHUNK_GHOST_LIMIT = N;
            CHUNK_GHOST_ARR_PTR = arr.cast::<MaybeUninit<u8>>();
            CHUNK_GHOST_ARR_BYTES = N * size_of::<MaybeUninit<Out>>();
            guard
        }
    }

    #[inline]
    pub(crate) fn chunk_ghost_inv_at<Out: ValidFill, const N: usize>(
        init_ptr: *const usize,
        base_ptr: *const MaybeUninit<u8>,
        pos: usize,
        tag: u8,
        require_eq: bool,
    ) -> bool {
        unsafe {
            let init = *init_ptr;
            if init >= N || init > pos {
                return false;
            }
            let stride = size_of::<MaybeUninit<Out>>();
            let mut k = 0;
            while k < N {
                if k < init {
                    let slot = base_ptr.add(k * stride).cast::<MaybeUninit<Out>>();
                    if !Out::slot_is_valid(slot) {
                        return false;
                    }
                    if size_of::<Out>() > 0 {
                        let b = *(slot as *const u8);
                        if require_eq {
                            if b != tag {
                                return false;
                            }
                        } else if b == tag {
                            return false;
                        }
                    }
                }
                k += 1;
            }
            true
        }
    }

    /// Unbounded slice iterator over an arbitrary-length `&[T]` slice whose `try_for_each`
    /// carries a Kani loop contract over the registered chunk ghost state (`Out`, `N`,
    /// paired with the 2 `#[cfg(kani)]` `register_chunk_ghost` lines in `filter.rs` and
    /// `filter_map.rs`). Direct unstubbed verification over unmodified `core::slice::Iter`'s
    /// default `try_for_each` (zero `#[kani::unwind]`) is covered separately on fixed-size
    /// `[u8; 5]` / `[T; 4]` arrays by the `*_real_slice_iter_*` harnesses.
    pub(crate) struct UnboundedChunkSliceIter<'a, T, Out: ValidFill, const N: usize> {
        pub(crate) slice: &'a [T],
        pub(crate) pos: usize,
        pub(crate) expected_tag: u8,
        pub(crate) require_eq: bool,
        _out: PhantomData<Out>,
    }

    impl<'a, T, Out: ValidFill, const N: usize> UnboundedChunkSliceIter<'a, T, Out, N> {
        pub(crate) fn new_eq(slice: &'a [T], expected_tag: u8) -> Self {
            Self { slice, pos: 0, expected_tag, require_eq: true, _out: PhantomData }
        }

        pub(crate) fn new_ne(slice: &'a [T], forbidden_tag: u8) -> Self {
            Self {
                slice,
                pos: 0,
                expected_tag: forbidden_tag,
                require_eq: false,
                _out: PhantomData,
            }
        }
    }

    impl<'a, T: Copy, Out: ValidFill, const N: usize> Iterator
        for UnboundedChunkSliceIter<'a, T, Out, N>
    {
        type Item = T;

        fn next(&mut self) -> Option<T> {
            if self.pos < self.slice.len() {
                let v = self.slice[self.pos];
                self.pos += 1;
                Some(v)
            } else {
                None
            }
        }

        fn size_hint(&self) -> (usize, Option<usize>) {
            let rem = self.slice.len() - self.pos;
            (rem, Some(rem))
        }

        fn try_for_each<F, R>(&mut self, mut f: F) -> R
        where
            Self: Sized,
            F: FnMut(Self::Item) -> R,
            R: Try<Output = ()>,
        {
            let slice_len = self.slice.len();
            let kani_init_ptr = unsafe { CHUNK_GHOST_INIT_PTR };
            let kani_arr_ptr = unsafe { CHUNK_GHOST_ARR_PTR };
            let kani_arr_bytes = unsafe { CHUNK_GHOST_ARR_BYTES };
            let expected_tag = self.expected_tag;
            let require_eq = self.require_eq;
            #[kani::loop_invariant(
                self.pos <= slice_len
                && unsafe {
                    CHUNK_GHOST_INIT_PTR == kani_init_ptr
                    && CHUNK_GHOST_LIMIT == N
                    && CHUNK_GHOST_ARR_PTR == kani_arr_ptr
                    && CHUNK_GHOST_ARR_BYTES == kani_arr_bytes
                }
                && chunk_ghost_inv_at::<Out, N>(
                    kani_init_ptr,
                    kani_arr_ptr,
                    self.pos,
                    expected_tag,
                    require_eq,
                )
            )]
            #[kani::loop_modifies(
                &self.pos,
                kani_init_ptr,
                ptr::slice_from_raw_parts_mut(kani_arr_ptr, kani_arr_bytes),
                &raw mut CHUNK_GHOST_INIT_PTR,
                &raw mut CHUNK_GHOST_LIMIT,
                &raw mut CHUNK_GHOST_ARR_PTR,
                &raw mut CHUNK_GHOST_ARR_BYTES
            )]
            while self.pos < slice_len {
                let elem = self.slice[self.pos];
                self.pos += 1;
                match f(elem).branch() {
                    ControlFlow::Continue(()) => {}
                    ControlFlow::Break(r) => return R::from_residual(r),
                }
            }
            R::from_output(())
        }
    }

    /// Unbounded generator iterator whose `try_for_each` yields arbitrary valid
    /// `T: ValidFill` values for an arbitrary unbounded symbolic length `0..len`
    /// without extracting `T` from a dynamic heap allocation, carrying the same
    /// Kani loop contract over the registered chunk ghost state (`T`, `N`).
    pub(crate) struct UnboundedChunkGenIter<T: ValidFill, const N: usize> {
        pub(crate) len: usize,
        pub(crate) pos: usize,
        pub(crate) expected_tag: u8,
        _marker: PhantomData<T>,
    }

    impl<T: ValidFill, const N: usize> UnboundedChunkGenIter<T, N> {
        pub(crate) fn new_eq(len: usize, expected_tag: u8) -> Self {
            Self { len, pos: 0, expected_tag, _marker: PhantomData }
        }
    }

    impl<T: ValidFill, const N: usize> Iterator for UnboundedChunkGenIter<T, N> {
        type Item = T;

        fn next(&mut self) -> Option<T> {
            if self.pos < self.len {
                self.pos += 1;
                Some(T::any_valid_with_tag(self.expected_tag))
            } else {
                None
            }
        }

        fn size_hint(&self) -> (usize, Option<usize>) {
            let rem = self.len - self.pos;
            (rem, Some(rem))
        }

        fn try_for_each<F, R>(&mut self, mut f: F) -> R
        where
            Self: Sized,
            F: FnMut(Self::Item) -> R,
            R: Try<Output = ()>,
        {
            let kani_init_ptr = unsafe { CHUNK_GHOST_INIT_PTR };
            let kani_arr_ptr = unsafe { CHUNK_GHOST_ARR_PTR };
            let kani_arr_bytes = unsafe { CHUNK_GHOST_ARR_BYTES };
            let expected_tag = self.expected_tag;
            #[kani::loop_invariant(
                self.pos <= self.len
                && unsafe {
                    CHUNK_GHOST_INIT_PTR == kani_init_ptr
                    && CHUNK_GHOST_LIMIT == N
                    && CHUNK_GHOST_ARR_PTR == kani_arr_ptr
                    && CHUNK_GHOST_ARR_BYTES == kani_arr_bytes
                }
                && chunk_ghost_inv_at::<T, N>(
                    kani_init_ptr,
                    kani_arr_ptr,
                    self.pos,
                    expected_tag,
                    true,
                )
            )]
            #[kani::loop_modifies(
                &self.pos,
                kani_init_ptr,
                ptr::slice_from_raw_parts_mut(kani_arr_ptr, kani_arr_bytes),
                &raw mut CHUNK_GHOST_INIT_PTR,
                &raw mut CHUNK_GHOST_LIMIT,
                &raw mut CHUNK_GHOST_ARR_PTR,
                &raw mut CHUNK_GHOST_ARR_BYTES
            )]
            while self.pos < self.len {
                let elem = T::any_valid_with_tag(expected_tag);
                self.pos += 1;
                match f(elem).branch() {
                    ControlFlow::Continue(()) => {}
                    ControlFlow::Break(r) => return R::from_residual(r),
                }
            }
            R::from_output(())
        }
    }
}
