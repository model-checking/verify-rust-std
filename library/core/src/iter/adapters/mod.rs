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

    // Maximum byte length of a single non-ZST symbolic allocation under CBMC's
    // `--object-bits 12` (52-bit offsets; `1 << 48` stays strictly below `isize::MAX`
    // and CBMC's 2^51 object-size ceiling).
    pub(crate) const MAX_SYMBOLIC_BYTES: usize = 1usize << 48;

    unsafe extern "C" {
        fn __rust_alloc(size: usize, align: usize) -> *mut u8;
        fn __rust_dealloc(ptr: *mut u8, size: usize, align: usize);
    }

    // Representative element layouts exercising every type-dependent property
    // observed across `core::iter::adapters` and `core::slice::Iter`:
    //   - `()`: ZST, align 1, Copy, !needs_drop
    //   - `AlignedZst`: ZST, align 16, Copy, !needs_drop
    //   - `u8`: 1-byte unrestricted scalar, Copy, !needs_drop
    //   - `bool`: 1-byte niche scalar, Copy, !needs_drop
    //   - `NonZero<u8>`: 1-byte non-zero niche, Copy, !needs_drop
    //   - `[u8; 3]`: non-power-of-two stride (size 3, align 1), Copy, !needs_drop
    //   - `Padded`: repr(C) struct with padding + niche field (size 8, align 4), Copy, !needs_drop
    //   - `AlignedWord`: overaligned non-ZST (size 16, align 16), Copy, !needs_drop
    //   - `TrackedDrop`: non-trivial Drop + niche (NonZero<u8>), Clone, needs_drop
    //   - `TrackedDropNoNiche`: non-trivial Drop without niche (u8), Clone, needs_drop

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

    /// Trait providing valid-byte initialization, loop-safe arbitrary construction, and
    /// slot validity predicates for every representative element shape.
    pub(crate) trait ValidFill: Sized + kani::Arbitrary {
        fn valid_fill_byte() -> u8;

        /// Generates an arbitrary valid value of `Self` without invoking CBMC's
        /// `memcmp` builtin (used inside `#[kani::loop_modifies]` closures).
        fn any_valid() -> Self {
            kani::any()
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
    }

    impl ValidFill for bool {
        fn valid_fill_byte() -> u8 {
            kani::any::<bool>() as u8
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

        unsafe fn slot_is_valid(slot: *const MaybeUninit<Self>) -> bool {
            let b = unsafe { *(slot as *const u8) };
            b != 0
        }
    }

    impl ValidFill for [u8; 3] {
        fn valid_fill_byte() -> u8 {
            kani::any()
        }
    }

    impl ValidFill for Padded {
        fn valid_fill_byte() -> u8 {
            kani::any::<bool>() as u8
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
    }

    impl ValidFill for TrackedDrop {
        fn valid_fill_byte() -> u8 {
            any_nonzero_u8().get()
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

        unsafe fn slot_is_valid(slot: *const MaybeUninit<Self>) -> bool {
            let b = unsafe { *(slot as *const u8) };
            b != 0
        }
    }

    impl ValidFill for TrackedDropNoNiche {
        fn valid_fill_byte() -> u8 {
            kani::any()
        }
    }

    /// Owns an unbounded symbolic-length backing allocation initialized with valid
    /// elements of `T`, supporting interior subslices and empty dangling slices.
    pub(crate) struct SymbolicSlice<T: ValidFill> {
        alloc_ptr: *mut u8,
        alloc_bytes: usize,
        alloc_align: usize,
        slice_ptr: NonNull<T>,
        slice_len: usize,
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
                    _marker: PhantomData,
                };
            }

            let backing_len: usize = kani::any();
            kani::assume(backing_len <= MAX_SYMBOLIC_BYTES / elem_size);

            if backing_len == 0 {
                let addr: usize = kani::any();
                kani::assume(addr != 0 && addr % elem_align == 0);
                let slice_ptr = NonNull::new(ptr::without_provenance_mut::<T>(addr)).unwrap();
                return SymbolicSlice {
                    alloc_ptr: ptr::null_mut(),
                    alloc_bytes: 0,
                    alloc_align: elem_align,
                    slice_ptr,
                    slice_len: 0,
                    _marker: PhantomData,
                };
            }

            let alloc_bytes = backing_len * elem_size;
            let alloc_ptr = unsafe { __rust_alloc(alloc_bytes, elem_align) };
            kani::assume(!alloc_ptr.is_null());
            kani::assume((alloc_ptr as usize) % elem_align == 0);

            let fill = T::valid_fill_byte();
            unsafe {
                ptr::write_bytes(alloc_ptr, fill, alloc_bytes);
            }

            let start: usize = kani::any();
            let end: usize = kani::any();
            kani::assume(start <= end && end <= backing_len);
            let slice_ptr = unsafe { NonNull::new_unchecked((alloc_ptr as *mut T).add(start)) };
            SymbolicSlice {
                alloc_ptr,
                alloc_bytes,
                alloc_align: elem_align,
                slice_ptr,
                slice_len: end - start,
                _marker: PhantomData,
            }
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
    /// and a real observable mutable state update (`effects`) on every access.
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

    /// `TrustedRandomAccess` slice iterator with `MAY_HAVE_SIDE_EFFECT = true` whose
    /// `__iterator_get_unchecked` uses `black_box` (used in `Zip::nth`, where `super_nth`
    /// -> `ZipImpl::next` guards `__iterator_get_unchecked` behind `if self.index < self.len`,
    /// triggering Kani's conditional `&mut` auto-assigns `car_set_insert` bug if
    /// `__iterator_get_unchecked` mutates a field of `self`).
    #[derive(Clone)]
    pub(crate) struct NthSideEffectSliceIter<'a, T> {
        pub(crate) slice: &'a [T],
        pub(crate) start: usize,
        pub(crate) end: usize,
    }

    impl<'a, T> NthSideEffectSliceIter<'a, T> {
        pub(crate) fn new(slice: &'a [T]) -> Self {
            Self { slice, start: 0, end: slice.len() }
        }
    }

    impl<'a, T> Iterator for NthSideEffectSliceIter<'a, T> {
        type Item = &'a T;

        fn next(&mut self) -> Option<&'a T> {
            if self.start < self.end {
                let idx = self.start;
                self.start += 1;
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
            let elem = unsafe { self.slice.get_unchecked(self.start + idx) };
            crate::hint::black_box(elem)
        }
    }

    impl<'a, T> DoubleEndedIterator for NthSideEffectSliceIter<'a, T> {
        fn next_back(&mut self) -> Option<&'a T> {
            if self.start < self.end {
                self.end -= 1;
                Some(crate::hint::black_box(&self.slice[self.end]))
            } else {
                None
            }
        }
    }

    impl<'a, T> ExactSizeIterator for NthSideEffectSliceIter<'a, T> {
        fn len(&self) -> usize {
            self.end - self.start
        }
    }

    impl<'a, T> FusedIterator for NthSideEffectSliceIter<'a, T> {}

    unsafe impl<'a, T> TrustedLen for NthSideEffectSliceIter<'a, T> {}

    unsafe impl<'a, T> TrustedRandomAccess for NthSideEffectSliceIter<'a, T> {}

    unsafe impl<'a, T> TrustedRandomAccessNoCoerce for NthSideEffectSliceIter<'a, T> {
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

    /// Symbolic `TrustedLen` iterator with arbitrary remaining count in `0..=usize::MAX`
    /// (without `TrustedRandomAccess`, so `Zip::fold` dispatches to `SpecFold::spec_fold`).
    pub(crate) struct SymbolicTrustedLenIter<T> {
        pub(crate) rem: usize,
        make_item: fn() -> T,
    }

    impl<T: kani::Arbitrary> SymbolicTrustedLenIter<T> {
        pub(crate) fn new(rem: usize) -> Self {
            Self { rem, make_item: kani::any::<T> }
        }
    }

    impl<T> Iterator for SymbolicTrustedLenIter<T> {
        type Item = T;

        fn next(&mut self) -> Option<T> {
            if self.rem > 0 {
                self.rem -= 1;
                Some((self.make_item)())
            } else {
                None
            }
        }

        fn size_hint(&self) -> (usize, Option<usize>) {
            (self.rem, Some(self.rem))
        }
    }

    unsafe impl<T> TrustedLen for SymbolicTrustedLenIter<T> {}

    /// Symbolic `TrustedLen` iterator whose remaining count can exceed `usize::MAX`,
    /// returning `(usize::MAX, None)` from `size_hint()` to exercise `more == true`
    /// in `Zip::spec_fold`.
    pub(crate) struct WideTrustedLenIter<T> {
        pub(crate) rem: u128,
        make_item: fn() -> T,
    }

    impl<T: kani::Arbitrary> WideTrustedLenIter<T> {
        pub(crate) fn new(rem: u128) -> Self {
            Self { rem, make_item: kani::any::<T> }
        }
    }

    impl<T> Iterator for WideTrustedLenIter<T> {
        type Item = T;

        fn next(&mut self) -> Option<T> {
            if self.rem > 0 {
                self.rem -= 1;
                Some((self.make_item)())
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

    unsafe impl<T> TrustedLen for WideTrustedLenIter<T> {}

    /// Slice-backed `TrustedLen` iterator WITHOUT `TrustedRandomAccess`, so
    /// `Zip::fold` dispatches to `SpecFold::spec_fold` over real unbounded slices.
    pub(crate) struct TrustedLenSliceIter<'a, T> {
        pub(crate) slice: &'a [T],
        pub(crate) len: usize,
        pub(crate) pos: usize,
    }

    impl<'a, T> TrustedLenSliceIter<'a, T> {
        pub(crate) fn new(slice: &'a [T]) -> Self {
            Self { slice, len: slice.len(), pos: 0 }
        }
    }

    impl<'a, T> Iterator for TrustedLenSliceIter<'a, T> {
        type Item = &'a T;

        fn next(&mut self) -> Option<&'a T> {
            if self.pos < self.len {
                let idx = self.pos;
                self.pos += 1;
                Some(&self.slice[idx])
            } else {
                None
            }
        }

        fn size_hint(&self) -> (usize, Option<usize>) {
            let rem = self.len - self.pos;
            (rem, Some(rem))
        }
    }

    unsafe impl<'a, T> TrustedLen for TrustedLenSliceIter<'a, T> {}

    /// Invariant-only helper trait for `Zip::spec_fold`, `Zip::fold`, `Zip::nth`,
    /// `Zip::next_back`, and `ArrayChunks::fold` loop contracts.
    /// `kani_backing_token` is called strictly outside loops, while `kani_rem_u128`
    /// and `kani_iter_valid` are called strictly inside `#[safety::loop_invariant]`
    /// with zero shared callees (avoiding kani#4796).
    pub(crate) trait KaniIterInv {
        fn kani_backing_token(&self) -> (*const (), *const (), usize);
        fn kani_rem_u128(&self) -> u128;
        fn kani_iter_valid(&self, tok: (*const (), *const (), usize)) -> bool;
        fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>];
    }

    impl<I: Iterator> KaniIterInv for I {
        default fn kani_backing_token(&self) -> (*const (), *const (), usize) {
            (ptr::null(), ptr::null(), 0)
        }
        default fn kani_rem_u128(&self) -> u128 {
            self.size_hint().0 as u128
        }
        default fn kani_iter_valid(&self, _tok: (*const (), *const (), usize)) -> bool {
            true
        }
        default fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(
                (self as *const Self).cast::<MaybeUninit<u8>>(),
                size_of::<Self>(),
            )
        }
    }

    impl<T> KaniIterInv for slice::Iter<'_, T> {
        fn kani_backing_token(&self) -> (*const (), *const (), usize) {
            let (p, e) = self.kani_raw_parts();
            (p, e, 0)
        }
        fn kani_rem_u128(&self) -> u128 {
            self.kani_rem_elems() as u128
        }
        fn kani_iter_valid(&self, tok: (*const (), *const (), usize)) -> bool {
            self.kani_matches_raw_parts(tok.0, tok.1)
        }
        fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(NonNull::<MaybeUninit<u8>>::dangling().as_ptr(), 0)
        }
    }

    impl<T> KaniIterInv for OnlyTraNoCoerceIter<'_, T> {
        fn kani_backing_token(&self) -> (*const (), *const (), usize) {
            let (p, e) = self.inner.kani_raw_parts();
            (p, e, 0)
        }
        fn kani_rem_u128(&self) -> u128 {
            self.inner.kani_rem_elems() as u128
        }
        fn kani_iter_valid(&self, tok: (*const (), *const (), usize)) -> bool {
            self.inner.kani_matches_raw_parts(tok.0, tok.1)
        }
        fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(NonNull::<MaybeUninit<u8>>::dangling().as_ptr(), 0)
        }
    }

    impl KaniIterInv for super::Cloned<slice::Iter<'_, TrackedDrop>> {
        fn kani_backing_token(&self) -> (*const (), *const (), usize) {
            let (p, e) = self.kani_inner().kani_raw_parts();
            (p, e, 0)
        }
        fn kani_rem_u128(&self) -> u128 {
            self.kani_inner_inv().kani_rem_elems() as u128
        }
        fn kani_iter_valid(&self, tok: (*const (), *const (), usize)) -> bool {
            self.kani_inner_inv().kani_matches_raw_parts(tok.0, tok.1)
        }
        fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(NonNull::<MaybeUninit<u8>>::dangling().as_ptr(), 0)
        }
    }

    impl KaniIterInv for crate::iter::RepeatN<u8> {
        fn kani_backing_token(&self) -> (*const (), *const (), usize) {
            (ptr::null(), ptr::null(), 0)
        }
        fn kani_rem_u128(&self) -> u128 {
            self.kani_rem() as u128
        }
        fn kani_iter_valid(&self, _tok: (*const (), *const (), usize)) -> bool {
            true
        }
        fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(
                (self as *const Self).cast::<MaybeUninit<u8>>(),
                size_of::<Self>(),
            )
        }
    }

    impl<T> KaniIterInv for SymbolicTrustedLenIter<T> {
        fn kani_backing_token(&self) -> (*const (), *const (), usize) {
            (self.make_item as *const (), ptr::null(), 0)
        }
        fn kani_rem_u128(&self) -> u128 {
            self.rem as u128
        }
        fn kani_iter_valid(&self, tok: (*const (), *const (), usize)) -> bool {
            (self.make_item as *const ()) == tok.0
        }
        fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(
                (self as *const Self).cast::<MaybeUninit<u8>>(),
                size_of::<Self>(),
            )
        }
    }

    impl<T> KaniIterInv for WideTrustedLenIter<T> {
        fn kani_backing_token(&self) -> (*const (), *const (), usize) {
            (self.make_item as *const (), ptr::null(), 0)
        }
        fn kani_rem_u128(&self) -> u128 {
            self.rem
        }
        fn kani_iter_valid(&self, tok: (*const (), *const (), usize)) -> bool {
            (self.make_item as *const ()) == tok.0
        }
        fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(
                (self as *const Self).cast::<MaybeUninit<u8>>(),
                size_of::<Self>(),
            )
        }
    }

    impl<T> KaniIterInv for SideEffectSliceIter<'_, T> {
        fn kani_backing_token(&self) -> (*const (), *const (), usize) {
            (self.slice as *const [T] as *const (), ptr::null(), self.slice.len())
        }
        fn kani_rem_u128(&self) -> u128 {
            (self.end - self.start) as u128
        }
        fn kani_iter_valid(&self, tok: (*const (), *const (), usize)) -> bool {
            let expected = ptr::from_raw_parts::<[T]>(tok.0, tok.2);
            (self.slice as *const [T]) == expected && self.start <= self.end && self.end <= tok.2
        }
        fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(
                (&raw const self.effects).cast::<MaybeUninit<u8>>(),
                size_of::<usize>(),
            )
        }
    }

    impl<T> KaniIterInv for NthSideEffectSliceIter<'_, T> {
        fn kani_backing_token(&self) -> (*const (), *const (), usize) {
            (self.slice as *const [T] as *const (), ptr::null(), self.slice.len())
        }
        fn kani_rem_u128(&self) -> u128 {
            (self.end - self.start) as u128
        }
        fn kani_iter_valid(&self, tok: (*const (), *const (), usize)) -> bool {
            let expected = ptr::from_raw_parts::<[T]>(tok.0, tok.2);
            (self.slice as *const [T]) == expected && self.start <= self.end && self.end <= tok.2
        }
        fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(NonNull::<MaybeUninit<u8>>::dangling().as_ptr(), 0)
        }
    }

    impl<T> KaniIterInv for TrustedLenSliceIter<'_, T> {
        fn kani_backing_token(&self) -> (*const (), *const (), usize) {
            (self.slice as *const [T] as *const (), ptr::null(), self.len)
        }
        fn kani_rem_u128(&self) -> u128 {
            (self.len - self.pos) as u128
        }
        fn kani_iter_valid(&self, tok: (*const (), *const (), usize)) -> bool {
            let expected = ptr::from_raw_parts::<[T]>(tok.0, tok.2);
            (self.slice as *const [T]) == expected && self.len == tok.2 && self.pos <= self.len
        }
        fn kani_get_unchecked_mod_bytes(&self) -> *const [MaybeUninit<u8>] {
            ptr::slice_from_raw_parts(
                (self as *const Self).cast::<MaybeUninit<u8>>(),
                size_of::<Self>(),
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

    /// Const-callable fat-pointer equality for `#[cfg(kani)]` loop invariants in `const fn`.
    #[inline(always)]
    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    pub(crate) const fn kani_slice_ptr_eq<T>(a: *const [T], b: *const [T]) -> bool {
        const fn at_const<T>(_a: *const [T], _b: *const [T]) -> bool {
            true
        }
        #[inline(always)]
        fn at_runtime<T>(a: *const [T], b: *const [T]) -> bool {
            a == b
        }
        crate::intrinsics::const_eval_select((a, b), at_const::<T>, at_runtime::<T>)
    }

    /// Const-compatible invariant helper for `core::array::write`.
    /// `kani_write_token` and `kani_write_mod_ptrs` are called strictly outside the loop while
    /// `kani_write_inv` is called strictly inside `#[safety::loop_invariant]` (avoiding kani#4796).
    /// The blanket impl places the entire `*self` iterator into the write set via
    /// `&[MaybeUninit<u8>]` so arbitrary `TrustedLen` iterators remain sound; the
    /// `Take<Rev<&mut slice::Iter>>` impl narrows writes to `(n, end_or_len)` and records
    /// the initial `Take` quota `init_n >= len` so `n == init_n - k` holds for any `init_n >= len`.
    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    pub(crate) const trait KaniWriteIter {
        fn kani_write_token(&self) -> (*const (), *const (), *const (), usize);
        fn kani_write_mod_ptrs(&self)
        -> (*const usize, *const *const (), *const [MaybeUninit<u8>]);
        fn kani_write_inv(
            &self,
            tok: (*const (), *const (), *const (), usize),
            k: usize,
            len: usize,
        ) -> bool;
    }

    static KANI_WRITE_DUMMY_SLOT: usize = 0x243F_6A88_85A3_08D3;

    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    const impl<I> KaniWriteIter for I {
        default fn kani_write_token(&self) -> (*const (), *const (), *const (), usize) {
            (ptr::null(), ptr::null(), ptr::null(), 0)
        }
        default fn kani_write_mod_ptrs(
            &self,
        ) -> (*const usize, *const *const (), *const [MaybeUninit<u8>]) {
            (
                &raw const KANI_WRITE_DUMMY_SLOT,
                &raw const KANI_WRITE_DUMMY_SLOT as *const *const (),
                ptr::slice_from_raw_parts(
                    (self as *const I).cast::<MaybeUninit<u8>>(),
                    size_of::<I>(),
                ),
            )
        }
        default fn kani_write_inv(
            &self,
            _tok: (*const (), *const (), *const (), usize),
            _k: usize,
            _len: usize,
        ) -> bool {
            true
        }
    }

    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    const impl KaniWriteIter for crate::ops::Range<usize> {
        fn kani_write_token(&self) -> (*const (), *const (), *const (), usize) {
            (ptr::null(), ptr::without_provenance(self.start), ptr::without_provenance(self.end), 0)
        }

        fn kani_write_mod_ptrs(
            &self,
        ) -> (*const usize, *const *const (), *const [MaybeUninit<u8>]) {
            (
                &raw const self.start,
                &raw const KANI_WRITE_DUMMY_SLOT as *const *const (),
                ptr::slice_from_raw_parts(
                    (&raw const KANI_WRITE_DUMMY_SLOT).cast::<MaybeUninit<u8>>(),
                    0,
                ),
            )
        }

        fn kani_write_inv(
            &self,
            tok: (*const (), *const (), *const (), usize),
            k: usize,
            len: usize,
        ) -> bool {
            // SAFETY: `tok.1` and `tok.2` were constructed via `ptr::without_provenance(usize)`.
            let init_start = unsafe { *(&raw const tok.1 as *const usize) };
            let init_end = unsafe { *(&raw const tok.2 as *const usize) };
            init_start <= init_end
                && init_end - init_start >= len
                && self.end == init_end
                && self.start == init_start + k
        }
    }

    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    const impl<'a, T> KaniWriteIter for super::Take<super::Rev<&mut slice::Iter<'a, T>>> {
        fn kani_write_token(&self) -> (*const (), *const (), *const (), usize) {
            let (rev, init_n) = self.kani_parts();
            let inner: &slice::Iter<'a, T> = *rev.kani_inner();
            let (p, e) = inner.kani_raw_parts();
            (&raw const *inner as *const (), p, e, init_n)
        }

        fn kani_write_mod_ptrs(
            &self,
        ) -> (*const usize, *const *const (), *const [MaybeUninit<u8>]) {
            let inner: &slice::Iter<'a, T> = *self.kani_parts().0.kani_inner();
            (
                self.kani_n_ptr(),
                inner.kani_end_ptr(),
                ptr::slice_from_raw_parts(
                    (&raw const KANI_WRITE_DUMMY_SLOT).cast::<MaybeUninit<u8>>(),
                    0,
                ),
            )
        }

        fn kani_write_inv(
            &self,
            tok: (*const (), *const (), *const (), usize),
            k: usize,
            len: usize,
        ) -> bool {
            let (rev, n) = self.kani_parts_inv();
            let inner: &slice::Iter<'a, T> = *rev.kani_inner_inv();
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
    /// Uses `*mut MaybeUninit<u8>` (producing `&mut [MaybeUninit<u8>]` in `loop_modifies`)
    /// so creating the pre-loop frame over uninitialized output storage is sound in Rust.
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
    ) -> bool {
        unsafe {
            let init = *init_ptr;
            if init >= N {
                return false;
            }
            let stride = size_of::<MaybeUninit<Out>>();
            let mut k = 0;
            while k < N {
                if k < init
                    && !Out::slot_is_valid(base_ptr.add(k * stride).cast::<MaybeUninit<Out>>())
                {
                    return false;
                }
                k += 1;
            }
            true
        }
    }

    /// Unbounded slice iterator whose `try_for_each` executes the exact standard
    /// `Iterator::try_for_each` loop over an arbitrary-length `&[T]` slice, carrying
    /// a Kani loop contract over the registered chunk ghost state (`Out`, `N`).
    pub(crate) struct UnboundedChunkSliceIter<'a, T, Out: ValidFill, const N: usize> {
        pub(crate) slice: &'a [T],
        pub(crate) pos: usize,
        _out: PhantomData<Out>,
    }

    impl<'a, T, Out: ValidFill, const N: usize> UnboundedChunkSliceIter<'a, T, Out, N> {
        pub(crate) fn new(slice: &'a [T]) -> Self {
            Self { slice, pos: 0, _out: PhantomData }
        }
    }

    impl<'a, T: Copy, Out: ValidFill, const N: usize> Iterator
        for UnboundedChunkSliceIter<'a, T, Out, N>
    {
        type Item = T;

        fn next(&mut self) -> Option<T> {
            if self.pos < self.slice.len() {
                let elem = self.slice[self.pos];
                self.pos += 1;
                Some(elem)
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
            let kani_init_ptr = unsafe { CHUNK_GHOST_INIT_PTR };
            let kani_arr_ptr = unsafe { CHUNK_GHOST_ARR_PTR };
            let kani_arr_bytes = unsafe { CHUNK_GHOST_ARR_BYTES };
            #[kani::loop_invariant(
                self.pos <= self.slice.len()
                && unsafe {
                    CHUNK_GHOST_INIT_PTR == kani_init_ptr
                    && CHUNK_GHOST_LIMIT == N
                    && CHUNK_GHOST_ARR_PTR == kani_arr_ptr
                    && CHUNK_GHOST_ARR_BYTES == kani_arr_bytes
                }
                && chunk_ghost_inv_at::<Out, N>(kani_init_ptr, kani_arr_ptr)
            )]
            #[kani::loop_modifies(
                &self.pos,
                unsafe { &mut *kani_init_ptr },
                unsafe { slice::from_raw_parts_mut(kani_arr_ptr, kani_arr_bytes) },
                unsafe { &raw mut CHUNK_GHOST_INIT_PTR },
                unsafe { &raw mut CHUNK_GHOST_LIMIT },
                unsafe { &raw mut CHUNK_GHOST_ARR_PTR },
                unsafe { &raw mut CHUNK_GHOST_ARR_BYTES }
            )]
            while self.pos < self.slice.len() {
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
}
