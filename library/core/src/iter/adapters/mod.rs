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
#[allow(dead_code)] // Some shapes are shared with the later adapter proofs.
pub(crate) mod verify_common {
    use crate::ffi::c_void;
    use crate::iter::{Map, Rev, Take, TrustedRandomAccess, TrustedRandomAccessNoCoerce};
    use crate::mem::{align_of, size_of};
    use crate::num::NonZero;
    use crate::ops::Range;
    use crate::ptr::{self, NonNull};
    use crate::sync::atomic::AtomicUsize;
    use crate::sync::atomic::Ordering::Relaxed;
    use crate::{kani, slice};

    // With --object-bits 12, CBMC has a signed 52-bit object offset.
    pub(crate) const MAX_SYMBOLIC_BYTES: usize = (1usize << 51) - 1;

    unsafe extern "C" {
        fn posix_memalign(out: *mut *mut c_void, align: usize, size: usize) -> i32;
        fn free(ptr: *mut c_void);
    }

    pub(crate) struct SymbolicSlice<T> {
        ptr: NonNull<T>,
        len: usize,
    }

    impl<T> SymbolicSlice<T> {
        /// The repeated byte must be a valid `T`. For a ZST, `T` must be inhabited.
        /// Elements are backing data for proofs and are forgotten when replaced or freed.
        pub(crate) unsafe fn any_filled(byte: u8) -> Self {
            let len: usize = kani::any();
            if size_of::<T>() == 0 || len == 0 {
                let address: usize = kani::any();
                kani::assume(address != 0 && address % align_of::<T>() == 0);
                let ptr = NonNull::without_provenance(NonZero::new(address).unwrap());
                return Self { ptr, len };
            }

            kani::assume(len <= MAX_SYMBOLIC_BYTES / size_of::<T>());
            let mut allocation = ptr::null_mut();
            // SAFETY: POSIX requires a power of two and a multiple of pointer alignment.
            // Both alignments are powers of two, and the allocation size fits CBMC's offset.
            let status = unsafe {
                posix_memalign(
                    &raw mut allocation,
                    align_of::<T>().max(size_of::<*mut c_void>()),
                    len * size_of::<T>(),
                )
            };
            kani::assume(status == 0);
            let ptr = NonNull::new(allocation.cast::<T>()).unwrap();
            // SAFETY: The allocation holds `len` elements and the caller supplied a valid fill.
            unsafe { ptr.as_ptr().write_bytes(byte, len) };
            Self { ptr, len }
        }

        pub(crate) fn as_slice(&self) -> &[T] {
            // SAFETY: The allocation (if any) lives as long as self, and all slots are valid.
            unsafe { slice::from_raw_parts(self.ptr.as_ptr(), self.len) }
        }

        pub(crate) fn poke(&mut self, index: usize, value: T) {
            assert!(index < self.len);
            // SAFETY: The slot is in bounds and the unique borrow excludes readers.
            unsafe { self.ptr.as_ptr().add(index).write(value) };
        }
    }

    impl SymbolicSlice<u8> {
        fn fill_arbitrary(&mut self) {
            let len = self.len;
            let slots = self.ptr.as_ptr();
            let mut index = 0;
            #[safety::loop_invariant(index <= len)]
            #[kani::loop_modifies(&raw mut index, ptr::slice_from_raw_parts_mut(slots, len))]
            while index < len {
                // SAFETY: The loop guard places this slot in the allocation.
                unsafe { slots.add(index).write(kani::any()) };
                index += 1;
            }
        }

        pub(crate) fn any_distinct_u8() -> Self {
            let mut result = unsafe { Self::any_filled(0) };
            result.fill_arbitrary();
            let slice = result.as_slice();
            kani::cover(slice.len() >= 2 && slice[0] != slice[1], "independent byte slots");
            result
        }
    }

    impl SymbolicSlice<Padded> {
        pub(crate) fn any_distinct_padded() -> Self {
            // SAFETY: Zero initializes every field, including the bool tag.
            let mut result = unsafe { Self::any_filled(0) };
            if result.as_slice().len() >= 2 {
                result.poke(0, kani::any());
                result.poke(1, kani::any());
            }
            let slice = result.as_slice();
            kani::cover(slice.len() >= 2 && slice[0] != slice[1], "independent padded slots");
            result
        }
    }

    impl<T> Drop for SymbolicSlice<T> {
        fn drop(&mut self) {
            if size_of::<T>() != 0 && self.len != 0 {
                // SAFETY: Only the successful POSIX allocation takes this path.
                unsafe { free(self.ptr.as_ptr().cast()) };
            }
        }
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    #[repr(align(16))]
    pub(crate) struct AlignedZst;

    impl kani::Arbitrary for AlignedZst {
        fn any() -> Self {
            Self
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
            Self { tag: kani::any(), val: kani::any() }
        }
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    #[repr(align(16))]
    pub(crate) struct AlignedWord(pub(crate) u64);

    impl kani::Arbitrary for AlignedWord {
        fn any() -> Self {
            Self(kani::any())
        }
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    #[repr(C, align(16))]
    pub(crate) struct LargeElem {
        // These three fields fill the first word without implicit padding.
        pub(crate) head: u32,
        pad_4: u32,
        pad_8: u64,
        pub(crate) middle: [u128; 126],
        pub(crate) tail: u128,
    }

    const _: () = assert!(size_of::<LargeElem>() > 1024);
    const _: () = assert!(size_of::<LargeElem>() == 2048);
    const _: () = assert!(align_of::<LargeElem>() == 16);

    impl kani::Arbitrary for LargeElem {
        fn any() -> Self {
            Self { head: kani::any(), pad_4: 0, pad_8: 0, middle: [0; 126], tail: kani::any() }
        }
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub(crate) struct TrackedDrop(pub(crate) NonZero<u8>);

    impl kani::Arbitrary for TrackedDrop {
        fn any() -> Self {
            Self(kani::any())
        }
    }

    impl Drop for TrackedDrop {
        fn drop(&mut self) {
            kani::assert(self.0.get() != 0, "dropped value retains its niche");
        }
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub(crate) struct TrackedDropNoNiche(pub(crate) u8);

    impl kani::Arbitrary for TrackedDropNoNiche {
        fn any() -> Self {
            Self(kani::any())
        }
    }

    impl Drop for TrackedDropNoNiche {
        fn drop(&mut self) {}
    }

    static COUNTED_DROPS: AtomicUsize = AtomicUsize::new(0);

    #[derive(Debug)]
    pub(crate) struct CountedDrop(pub(crate) NonZero<u8>);

    impl CountedDrop {
        pub(crate) fn count() -> usize {
            COUNTED_DROPS.load(Relaxed)
        }
    }

    impl kani::Arbitrary for CountedDrop {
        fn any() -> Self {
            Self(kani::any())
        }
    }

    impl Drop for CountedDrop {
        fn drop(&mut self) {
            kani::assert(self.0.get() != 0, "dropped value retains its niche");
            COUNTED_DROPS.fetch_add(1, Relaxed);
        }
    }

    static ISSUED_TOKENS: AtomicUsize = AtomicUsize::new(0);
    static DROPPED_TOKENS: AtomicUsize = AtomicUsize::new(0);
    static TOKEN_DROP_COUNT: AtomicUsize = AtomicUsize::new(0);

    #[derive(Debug)]
    pub(crate) struct TokenDrop(NonZero<u8>);

    impl TokenDrop {
        fn bit(id: NonZero<u8>) -> usize {
            1usize.checked_shl(u32::from(id.get()) - 1).unwrap()
        }

        pub(crate) fn new(id: NonZero<u8>) -> Self {
            let bit = Self::bit(id);
            kani::assert(ISSUED_TOKENS.fetch_or(bit, Relaxed) & bit == 0, "token is issued once");
            Self(id)
        }

        pub(crate) fn dropped() -> usize {
            DROPPED_TOKENS.load(Relaxed)
        }

        pub(crate) fn drop_count() -> usize {
            TOKEN_DROP_COUNT.load(Relaxed)
        }

        pub(crate) fn id(&self) -> u8 {
            self.0.get()
        }

        pub(crate) fn assert_all_dropped() {
            kani::assert(
                Self::dropped() == ISSUED_TOKENS.load(Relaxed),
                "each issued token was dropped",
            );
        }
    }

    impl Drop for TokenDrop {
        fn drop(&mut self) {
            let bit = Self::bit(self.0);
            kani::assert(ISSUED_TOKENS.load(Relaxed) & bit != 0, "only issued tokens are dropped");
            kani::assert(DROPPED_TOKENS.fetch_or(bit, Relaxed) & bit == 0, "token is dropped once");
            TOKEN_DROP_COUNT.fetch_add(1, Relaxed);
        }
    }

    #[derive(Debug)]
    pub(crate) struct PanickingDrop(pub(crate) NonZero<u8>);

    impl Drop for PanickingDrop {
        fn drop(&mut self) {
            kani::assert(self.0.get() != 0, "dropped value retains its niche");
            panic!("PanickingDrop destructor");
        }
    }

    pub(crate) struct SideEffectSliceIter<'a, T, R = &'a T> {
        slice: &'a [T],
        front: usize,
        back: usize,
        effects: usize,
        project: fn(&'a T) -> R,
    }

    impl<'a, T> SideEffectSliceIter<'a, T> {
        pub(crate) fn new(slice: &'a [T]) -> Self {
            Self::with_projection(slice, |item| item)
        }
    }

    impl<'a, T, R> SideEffectSliceIter<'a, T, R> {
        pub(crate) fn with_projection(slice: &'a [T], project: fn(&'a T) -> R) -> Self {
            Self { slice, front: 0, back: slice.len(), effects: 0, project }
        }

        fn access(&mut self, index: usize) -> R {
            self.effects = self.effects.wrapping_add(1);
            (self.project)(&self.slice[index])
        }
    }

    impl<'a, T, R> Iterator for SideEffectSliceIter<'a, T, R> {
        type Item = R;

        fn next(&mut self) -> Option<R> {
            if self.front == self.back {
                return None;
            }
            let index = self.front;
            self.front += 1;
            Some(self.access(index))
        }

        fn size_hint(&self) -> (usize, Option<usize>) {
            let len = self.back - self.front;
            (len, Some(len))
        }

        unsafe fn __iterator_get_unchecked(&mut self, index: usize) -> R {
            assert!(index < self.back - self.front);
            self.access(self.front + index)
        }
    }

    impl<T, R> DoubleEndedIterator for SideEffectSliceIter<'_, T, R> {
        fn next_back(&mut self) -> Option<R> {
            if self.front == self.back {
                return None;
            }
            self.back -= 1;
            Some(self.access(self.back))
        }
    }

    impl<T, R> ExactSizeIterator for SideEffectSliceIter<'_, T, R> {}

    // SAFETY: Indexed access is bounded by the exact length and only increments the effect count.
    unsafe impl<T, R> TrustedRandomAccessNoCoerce for SideEffectSliceIter<'_, T, R> {
        const MAY_HAVE_SIDE_EFFECT: bool = true;
    }

    // SAFETY: The same indexed-access guarantee holds after coercion.
    unsafe impl<T, R> TrustedRandomAccess for SideEffectSliceIter<'_, T, R> {}

    pub(crate) struct NoCoerceSliceIter<'a, T>(slice::Iter<'a, T>);

    impl<'a, T> NoCoerceSliceIter<'a, T> {
        pub(crate) fn new(slice: &'a [T]) -> Self {
            Self(slice.iter())
        }
    }

    impl<'a, T> Iterator for NoCoerceSliceIter<'a, T> {
        type Item = &'a T;

        fn next(&mut self) -> Option<Self::Item> {
            self.0.next()
        }

        fn size_hint(&self) -> (usize, Option<usize>) {
            self.0.size_hint()
        }

        unsafe fn __iterator_get_unchecked(&mut self, index: usize) -> Self::Item {
            // SAFETY: The wrapper delegates length and the indexed-access protocol to the slice.
            unsafe { self.0.__iterator_get_unchecked(index) }
        }
    }

    impl<T> DoubleEndedIterator for NoCoerceSliceIter<'_, T> {
        fn next_back(&mut self) -> Option<Self::Item> {
            self.0.next_back()
        }
    }

    impl<T> ExactSizeIterator for NoCoerceSliceIter<'_, T> {}

    // SAFETY: All operations in the indexed-access protocol delegate to the same slice iterator.
    unsafe impl<T> TrustedRandomAccessNoCoerce for NoCoerceSliceIter<'_, T> {
        const MAY_HAVE_SIDE_EFFECT: bool = false;
    }

    #[derive(Clone, Copy)]
    pub(crate) struct KaniIterToken {
        pub(crate) remaining: usize,
        effects: usize,
        front: *const u8,
    }

    impl KaniIterToken {
        pub(super) fn for_slice<T>(iter: &slice::Iter<'_, T>) -> Self {
            let (front, _, remaining) = iter.kani_write_parts();
            Self { remaining, effects: 0, front }
        }

        pub(super) fn slice_valid<T>(self, iter: &slice::Iter<'_, T>) -> bool {
            self.effects == 0 && iter.kani_back_valid(self.front, self.remaining)
        }

        pub(crate) fn after(self, trimmed: usize, accessed: usize) -> Self {
            Self {
                remaining: self.remaining - trimmed,
                effects: (self.effects as u128 + accessed as u128) as usize,
                ..self
            }
        }
    }

    pub(crate) trait KaniIterInv {
        fn kani_tracks_effects(&self) -> bool;
        fn kani_backing_token(&self) -> KaniIterToken
        where
            Self: TrustedRandomAccessNoCoerce + Iterator;
        fn kani_token_for_len(&self, remaining: usize) -> KaniIterToken;
        fn kani_iter_valid(&self, token: KaniIterToken) -> bool
        where
            Self: TrustedRandomAccessNoCoerce;
        fn kani_effect_count(&self) -> usize;
        fn kani_effects_since(&self, initial: usize, count: usize) -> bool;
        fn kani_effect_counter(&self) -> *mut usize;
        fn kani_back_cursor(&self) -> *mut usize;
    }

    impl<I> KaniIterInv for I {
        default fn kani_tracks_effects(&self) -> bool {
            false
        }

        default fn kani_backing_token(&self) -> KaniIterToken
        where
            Self: TrustedRandomAccessNoCoerce + Iterator,
        {
            self.kani_token_for_len(self.size())
        }

        default fn kani_token_for_len(&self, remaining: usize) -> KaniIterToken {
            KaniIterToken { remaining, effects: 0, front: ptr::null() }
        }

        default fn kani_iter_valid(&self, token: KaniIterToken) -> bool
        where
            Self: TrustedRandomAccessNoCoerce,
        {
            // The write set leaves the backing iterator untouched for pure inputs.
            !I::MAY_HAVE_SIDE_EFFECT && token.effects == 0
        }

        default fn kani_effect_count(&self) -> usize {
            0
        }

        default fn kani_effects_since(&self, _initial: usize, _count: usize) -> bool {
            true
        }

        default fn kani_effect_counter(&self) -> *mut usize {
            ptr::null_mut()
        }

        default fn kani_back_cursor(&self) -> *mut usize {
            ptr::null_mut()
        }
    }

    impl<T, R> KaniIterInv for SideEffectSliceIter<'_, T, R> {
        fn kani_tracks_effects(&self) -> bool {
            true
        }

        fn kani_backing_token(&self) -> KaniIterToken {
            self.kani_token_for_len(self.back - self.front)
        }

        fn kani_token_for_len(&self, remaining: usize) -> KaniIterToken {
            KaniIterToken { remaining, effects: self.effects, front: ptr::null() }
        }

        fn kani_iter_valid(&self, token: KaniIterToken) -> bool {
            self.front <= self.back
                && self.back <= crate::intrinsics::ptr_metadata(self.slice as *const [T])
                && self.back - self.front == token.remaining
                && self.effects == token.effects
        }

        fn kani_effect_count(&self) -> usize {
            self.effects
        }

        fn kani_effects_since(&self, initial: usize, count: usize) -> bool {
            self.effects.wrapping_sub(initial) == count
        }

        fn kani_effect_counter(&self) -> *mut usize {
            &raw const self.effects as *mut usize
        }

        fn kani_back_cursor(&self) -> *mut usize {
            &raw const self.back as *mut usize
        }
    }

    pub(crate) trait KaniIndexedLoop: TrustedRandomAccessNoCoerce {
        fn kani_indexed_token(&self) -> KaniIterToken
        where
            Self: Iterator,
        {
            self.kani_indexed_token_for_len(self.size())
        }

        fn kani_indexed_token_for_len(&self, remaining: usize) -> KaniIterToken;
        fn kani_indexed_valid(&self, entry: KaniIterToken, accessed: usize) -> bool;
        fn kani_indexed_effects(&self) -> *mut usize;
    }

    impl<I: TrustedRandomAccessNoCoerce> KaniIndexedLoop for I {
        default fn kani_indexed_token_for_len(&self, remaining: usize) -> KaniIterToken {
            self.kani_token_for_len(remaining)
        }

        default fn kani_indexed_valid(&self, entry: KaniIterToken, accessed: usize) -> bool {
            self.kani_iter_valid(entry.after(0, accessed * self.kani_tracks_effects() as usize))
        }

        default fn kani_indexed_effects(&self) -> *mut usize {
            self.kani_effect_counter()
        }
    }

    // Map preserves the inner length and a function pointer carries no captured state.
    impl<I: TrustedRandomAccessNoCoerce> KaniIndexedLoop for Map<I, fn(usize) -> usize> {
        fn kani_indexed_token_for_len(&self, remaining: usize) -> KaniIterToken {
            self.kani_inner().kani_indexed_token_for_len(remaining)
        }

        fn kani_indexed_valid(&self, entry: KaniIterToken, accessed: usize) -> bool {
            self.kani_inner().kani_indexed_valid(entry, accessed)
        }

        fn kani_indexed_effects(&self) -> *mut usize {
            self.kani_inner().kani_indexed_effects()
        }
    }

    impl<I: TrustedRandomAccessNoCoerce, T, B> KaniIndexedLoop for Map<I, for<'a> fn(&'a T) -> B> {
        fn kani_indexed_token_for_len(&self, remaining: usize) -> KaniIterToken {
            self.kani_inner().kani_indexed_token_for_len(remaining)
        }

        fn kani_indexed_valid(&self, entry: KaniIterToken, accessed: usize) -> bool {
            self.kani_inner().kani_indexed_valid(entry, accessed)
        }

        fn kani_indexed_effects(&self) -> *mut usize {
            self.kani_inner().kani_indexed_effects()
        }
    }

    pub(crate) trait KaniFoldProgress {
        fn kani_fold_progress(&self, completed: usize) -> bool;
    }

    impl<T> KaniFoldProgress for T {
        default fn kani_fold_progress(&self, _: usize) -> bool {
            true
        }
    }

    pub(crate) struct FoldCount(pub(crate) usize);

    impl KaniFoldProgress for FoldCount {
        fn kani_fold_progress(&self, completed: usize) -> bool {
            self.0 == completed
        }
    }

    #[derive(Copy)]
    pub(crate) enum KaniWriteToken {
        Unsupported,
        Range { start: usize, end: usize, quota: usize },
        Slice { front: *const u8, back: *const u8, available: usize, quota: usize },
    }

    #[rustc_const_unstable(feature = "const_clone", issue = "142757")]
    const impl Clone for KaniWriteToken {
        fn clone(&self) -> Self {
            *self
        }
    }

    impl KaniWriteToken {
        const fn slice<T>(iter: &slice::Iter<'_, T>, quota: usize) -> Self {
            let (front, back, available) = iter.kani_write_parts();
            Self::Slice { front, back, available, quota }
        }
    }

    pub(crate) const trait KaniWriteIter: Iterator {
        // The entry snapshot, invariant and write set need disjoint callees for DFCC.
        fn kani_write_token(&self) -> KaniWriteToken;
        fn kani_write_inv<const N: usize>(
            &self,
            entry: KaniWriteToken,
            to: &[MaybeUninit<Self::Item>],
            written: usize,
            len: usize,
        ) -> bool;
        fn kani_write_cursor(&self) -> *mut [u8];
        fn kani_write_quota(&self) -> *mut usize;
    }

    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    const impl<I: Iterator> KaniWriteIter for I {
        default fn kani_write_token(&self) -> KaniWriteToken {
            KaniWriteToken::Unsupported
        }

        default fn kani_write_inv<const N: usize>(
            &self,
            _entry: KaniWriteToken,
            _to: &[MaybeUninit<Self::Item>],
            _written: usize,
            _len: usize,
        ) -> bool {
            false
        }

        default fn kani_write_cursor(&self) -> *mut [u8] {
            ptr::slice_from_raw_parts_mut(ptr::null_mut(), 0)
        }

        default fn kani_write_quota(&self) -> *mut usize {
            ptr::null_mut()
        }
    }

    const fn range_prefix_matches<const N: usize>(
        to: &[MaybeUninit<usize>],
        written: usize,
        start: usize,
        end: usize,
        backwards: bool,
    ) -> bool {
        let mut k = 0;
        while k < N {
            if k < written {
                let expected = if backwards { end - 1 - k } else { start + k };
                // Read the slot as raw storage while checking the initialized prefix.
                if unsafe { *(&raw const to[k] as *const usize) } != expected {
                    return false;
                }
            }
            k += 1;
        }
        true
    }

    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    const impl KaniWriteIter for Range<usize> {
        fn kani_write_token(&self) -> KaniWriteToken {
            KaniWriteToken::Range { start: self.start, end: self.end, quota: usize::MAX }
        }

        fn kani_write_inv<const N: usize>(
            &self,
            entry: KaniWriteToken,
            to: &[MaybeUninit<usize>],
            written: usize,
            len: usize,
        ) -> bool {
            let KaniWriteToken::Range { start, end, .. } = entry else { return false };
            let available = if start <= end { end - start } else { 0 };
            len <= available
                && self.start == start + written
                && self.end == end
                && range_prefix_matches::<N>(to, written, start, end, false)
        }

        fn kani_write_cursor(&self) -> *mut [u8] {
            ptr::slice_from_raw_parts_mut(&raw const self.start as *mut u8, size_of::<usize>())
        }
    }

    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    const impl KaniWriteIter for Take<Rev<&mut Range<usize>>> {
        fn kani_write_token(&self) -> KaniWriteToken {
            let (rev, quota) = self.kani_write_parts();
            let range = rev.kani_write_inner();
            KaniWriteToken::Range { start: range.start, end: range.end, quota }
        }

        fn kani_write_inv<const N: usize>(
            &self,
            entry: KaniWriteToken,
            to: &[MaybeUninit<usize>],
            written: usize,
            len: usize,
        ) -> bool {
            let KaniWriteToken::Range { start, end, quota: limit } = entry else { return false };
            let (rev, quota) = self.kani_write_inv_parts();
            let range = rev.kani_write_inv_inner();
            let available = if start <= end { end - start } else { 0 };
            len <= available
                && len <= limit
                && quota == limit - written
                && range.start == start
                && range.end == end - written
                && range_prefix_matches::<N>(to, written, start, end, true)
        }

        fn kani_write_cursor(&self) -> *mut [u8] {
            let range = self.kani_write_cursor_inner().kani_write_cursor_inner();
            ptr::slice_from_raw_parts_mut(&raw const range.end as *mut u8, size_of::<usize>())
        }

        fn kani_write_quota(&self) -> *mut usize {
            self.kani_write_quota_ptr()
        }
    }

    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    const impl<'a, T> KaniWriteIter for slice::Iter<'a, T> {
        fn kani_write_token(&self) -> KaniWriteToken {
            KaniWriteToken::slice(self, usize::MAX)
        }

        fn kani_write_inv<const N: usize>(
            &self,
            entry: KaniWriteToken,
            to: &[MaybeUninit<&'a T>],
            written: usize,
            len: usize,
        ) -> bool {
            let KaniWriteToken::Slice { front, back, available, .. } = entry else { return false };
            self.kani_write_progress(front, back, available, written, len, false)
                && slice::Iter::kani_write_prefix::<N>(front, back, to, written, false)
        }

        fn kani_write_cursor(&self) -> *mut [u8] {
            self.kani_write_cursor_address(false)
        }
    }

    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    const impl<'a, T> KaniWriteIter for Take<Rev<&mut slice::Iter<'a, T>>> {
        fn kani_write_token(&self) -> KaniWriteToken {
            let (rev, quota) = self.kani_write_parts();
            KaniWriteToken::slice(rev.kani_write_inner(), quota)
        }

        fn kani_write_inv<const N: usize>(
            &self,
            entry: KaniWriteToken,
            to: &[MaybeUninit<&'a T>],
            written: usize,
            len: usize,
        ) -> bool {
            let KaniWriteToken::Slice { front, back, available, quota: limit } = entry else {
                return false;
            };
            let (rev, quota) = self.kani_write_inv_parts();
            len <= limit
                && quota == limit - written
                && rev
                    .kani_write_inv_inner()
                    .kani_write_progress(front, back, available, written, len, true)
                && slice::Iter::kani_write_prefix::<N>(front, back, to, written, true)
        }

        fn kani_write_cursor(&self) -> *mut [u8] {
            self.kani_write_cursor_inner().kani_write_cursor_inner().kani_write_cursor_address(true)
        }

        fn kani_write_quota(&self) -> *mut usize {
            self.kani_write_quota_ptr()
        }
    }

    #[kani::proof]
    fn check_symbolic_slice_aligned_word() {
        let mut input = unsafe { SymbolicSlice::<AlignedWord>::any_filled(0) };
        let len = input.as_slice().len();
        assert!(input.as_slice().as_ptr().is_aligned());
        kani::cover(len == 0, "empty non-ZST slice");
        kani::cover(len > 100, "length exceeds 100");
        kani::cover(len == MAX_SYMBOLIC_BYTES / size_of::<AlignedWord>(), "maximum byte extent");
        if len != 0 {
            let index: usize = kani::any();
            kani::assume(index < len);
            assert_eq!(input.as_slice()[index], AlignedWord(0));
            let value = kani::any();
            input.poke(index, value);
            assert_eq!(input.as_slice()[index], value);
        }
    }

    #[kani::proof]
    fn check_symbolic_slice_aligned_zst() {
        let input = unsafe { SymbolicSlice::<AlignedZst>::any_filled(0) };
        let slice = input.as_slice();
        assert!(slice.as_ptr().is_aligned());
        kani::cover(slice.is_empty(), "empty aligned ZST slice");
        kani::cover(slice.len() == usize::MAX, "maximum ZST length");
        if !slice.is_empty() {
            assert_eq!(slice[slice.len() - 1], AlignedZst);
        }
    }

    #[kani::proof]
    fn check_symbolic_slice_distinct_u8() {
        let input = SymbolicSlice::any_distinct_u8();
        kani::cover(input.as_slice().len() > 100, "distinct slice has an unbounded length");
    }

    #[kani::proof]
    fn check_symbolic_slice_distinct_padded() {
        let input = SymbolicSlice::any_distinct_padded();
        kani::cover(input.as_slice().len() > 100, "padded slice has an unbounded length");
    }

    use crate::cell::UnsafeCell;
    use crate::mem::MaybeUninit;
    use crate::ops::Try;

    // Distinct nonzero sentinels keep the Kani backend from merging the slots.
    // The harnesses that use these slots are single-threaded.
    static mut CHUNK_INIT: *mut usize = ptr::without_provenance_mut(1);
    static mut CHUNK_ARRAY: *mut () = ptr::without_provenance_mut(2);
    static mut CHUNK_ACTIVE: bool = false;

    pub(crate) struct ChunkScopeGuard {
        init: *mut usize,
        array: *mut (),
        active: bool,
    }

    pub(crate) fn register_chunk_scope<Out, const N: usize>(
        init: *mut usize,
        arr: *mut MaybeUninit<Out>,
    ) -> ChunkScopeGuard {
        // SAFETY: Verification uses one thread. Save the previous registration for nested scopes.
        unsafe {
            let previous =
                ChunkScopeGuard { init: CHUNK_INIT, array: CHUNK_ARRAY, active: CHUNK_ACTIVE };
            CHUNK_INIT = init;
            CHUNK_ARRAY = arr.cast();
            CHUNK_ACTIVE = true;
            previous
        }
    }

    impl Drop for ChunkScopeGuard {
        fn drop(&mut self) {
            // SAFETY: The guard restores the slots in reverse registration order.
            unsafe {
                CHUNK_INIT = self.init;
                CHUNK_ARRAY = self.array;
                CHUNK_ACTIVE = self.active;
            }
        }
    }

    pub(crate) trait ValidFill: Sized {
        type Witness: Copy + PartialEq;
        const FILL_BYTE: u8 = 0;
        const OBSERVED_BYTES: usize = 1;

        fn witness(&self, byte: usize) -> Self::Witness;

        /// Check the slot's validity and payload without first reading it as `Self`.
        /// Both pointers must be in bounds. This is only called by the loop invariant.
        unsafe fn slot_matches(
            slot: *const Self,
            expected: *const Self::Witness,
            byte: usize,
        ) -> bool;
    }

    macro_rules! chunk_byte_fill {
        ($ty:ty, $fill:literal, $witness:expr, $valid:expr) => {
            impl ValidFill for $ty {
                type Witness = u8;
                const FILL_BYTE: u8 = $fill;

                fn witness(&self, _: usize) -> u8 {
                    ($witness)(self)
                }

                unsafe fn slot_matches(slot: *const Self, expected: *const u8, _: usize) -> bool {
                    let tag = unsafe { *(slot as *const u8) };
                    ($valid)(tag) && tag == unsafe { *expected }
                }
            }
        };
    }

    chunk_byte_fill!(u8, 0, |value: &u8| *value, |_: u8| true);
    chunk_byte_fill!(bool, 0, |value: &bool| *value as u8, |tag| tag <= 1);
    chunk_byte_fill!(NonZero<u8>, 1, |value: &NonZero<u8>| value.get(), |tag| tag != 0);
    chunk_byte_fill!(TrackedDrop, 1, |value: &TrackedDrop| value.0.get(), |tag| tag != 0);
    chunk_byte_fill!(TrackedDropNoNiche, 0, |value: &TrackedDropNoNiche| value.0, |_: u8| true);
    chunk_byte_fill!(CountedDrop, 1, |value: &CountedDrop| value.0.get(), |tag| tag != 0);
    chunk_byte_fill!(PanickingDrop, 1, |value: &PanickingDrop| value.0.get(), |tag| tag != 0);

    macro_rules! chunk_zst_fill {
        ($ty:ty) => {
            impl ValidFill for $ty {
                type Witness = ();

                fn witness(&self, _: usize) {}

                unsafe fn slot_matches(_: *const Self, _: *const (), _: usize) -> bool {
                    true
                }
            }
        };
    }

    chunk_zst_fill!(());
    chunk_zst_fill!(AlignedZst);

    impl ValidFill for [u8; 3] {
        type Witness = Self;

        fn witness(&self, _: usize) -> Self {
            *self
        }

        unsafe fn slot_matches(slot: *const Self, expected: *const Self, _: usize) -> bool {
            unsafe {
                (*slot)[0] == (*expected)[0]
                    && (*slot)[1] == (*expected)[1]
                    && (*slot)[2] == (*expected)[2]
            }
        }
    }

    impl ValidFill for Padded {
        type Witness = (u8, u32);

        fn witness(&self, _: usize) -> Self::Witness {
            (self.tag as u8, self.val)
        }

        unsafe fn slot_matches(
            slot: *const Self,
            expected: *const Self::Witness,
            _: usize,
        ) -> bool {
            let tag = unsafe { *(slot as *const u8) };
            unsafe { tag <= 1 && tag == (*expected).0 && (*slot).val == (*expected).1 }
        }
    }

    impl ValidFill for AlignedWord {
        type Witness = u64;

        fn witness(&self, _: usize) -> u64 {
            self.0
        }

        unsafe fn slot_matches(slot: *const Self, expected: *const u64, _: usize) -> bool {
            // Comparing the field checks its first byte without reading the alignment padding.
            unsafe { (*slot).0 == *expected }
        }
    }

    impl LargeElem {
        pub(crate) fn from_chunk_byte(byte: &u8) -> Self {
            // Give the slice iterator a large by-value item without bytewise reads from a
            // symbolic allocation of 2048-byte elements in CBMC.
            Self {
                head: u32::from(*byte),
                pad_4: 0,
                pad_8: 0,
                middle: [0; 126],
                tail: u128::from(!*byte),
            }
        }
    }

    impl ValidFill for LargeElem {
        type Witness = (u32, u32, u64, u128, u128);
        const OBSERVED_BYTES: usize = 126;

        fn witness(&self, word: usize) -> Self::Witness {
            (self.head, self.pad_4, self.pad_8, self.middle[word], self.tail)
        }

        unsafe fn slot_matches(
            slot: *const Self,
            expected: *const Self::Witness,
            word: usize,
        ) -> bool {
            // The symbolic index checks every middle word without duplicating the large array.
            unsafe {
                word < Self::OBSERVED_BYTES
                    && (*slot).head == (*expected).0
                    && (*slot).pad_4 == (*expected).1
                    && (*slot).pad_8 == (*expected).2
                    && (*slot).middle[word] == (*expected).3
                    && (*slot).tail == (*expected).4
            }
        }
    }

    static CHUNK_REF_LOW: u8 = 11;
    static CHUNK_REF_HIGH: u8 = 23;

    pub(crate) fn chunk_reference(byte: &u8) -> &'static u8 {
        if *byte < 128 { &CHUNK_REF_LOW } else { &CHUNK_REF_HIGH }
    }

    impl ValidFill for &u8 {
        type Witness = *const u8;

        fn witness(&self, _: usize) -> Self::Witness {
            *self
        }

        unsafe fn slot_matches(
            slot: *const Self,
            expected: *const Self::Witness,
            _: usize,
        ) -> bool {
            // Check the entire pointer representation by identity, retaining its provenance.
            let pointer = unsafe { *(slot as *const *const u8) };
            pointer == unsafe { *expected }
                && (pointer == &raw const CHUNK_REF_LOW || pointer == &raw const CHUNK_REF_HIGH)
        }
    }

    struct ChunkState<W, const N: usize> {
        seen: usize,
        accepted: usize,
        expected: [MaybeUninit<W>; N],
    }

    // The predicate or mapper records a specification trace independently of the adapter.
    pub(crate) struct ChunkModel<Out: ValidFill, const N: usize> {
        state: UnsafeCell<ChunkState<Out::Witness, N>>,
        byte: usize,
    }

    impl<Out: ValidFill, const N: usize> ChunkModel<Out, N> {
        pub(crate) fn new() -> Self {
            assert!(N > 0);
            let byte = if Out::OBSERVED_BYTES == 1 {
                0
            } else {
                let byte: usize = kani::any();
                kani::assume(byte < Out::OBSERVED_BYTES);
                byte
            };
            Self {
                state: UnsafeCell::new(ChunkState {
                    seen: 0,
                    accepted: 0,
                    expected: [const { MaybeUninit::uninit() }; N],
                }),
                byte,
            }
        }

        pub(crate) fn record(&self, item: Option<&Out>) {
            // SAFETY: The witness is accessed on one thread, with no borrow held across callbacks.
            let state = unsafe { &mut *self.state.get() };
            kani::assert(state.accepted < N, "iteration stops as soon as the chunk is full");
            state.seen += 1;
            if let Some(item) = item {
                state.expected[state.accepted].write(item.witness(self.byte));
                state.accepted += 1;
            }
        }

        pub(crate) fn check(
            &self,
            result: Result<[Out; N], crate::array::IntoIter<Out, N>>,
            len: usize,
            remaining: usize,
        ) {
            // SAFETY: The adapter call and all writes to the model have ended.
            let state = unsafe { &*self.state.get() };
            kani::assert(state.seen <= len && remaining == len - state.seen, "source length");
            kani::cover(len == 0, "empty source");
            kani::cover(len > 100, "source length exceeds 100");
            match result {
                Ok(chunk) => {
                    kani::cover(true, "full chunk");
                    kani::assert(state.accepted == N, "full chunk contains N accepted items");
                    for i in 0..N {
                        // SAFETY: Each accepted item initialized one consecutive witness slot.
                        let expected = unsafe { *state.expected[i].assume_init_ref() };
                        kani::assert(chunk[i].witness(self.byte) == expected, "full chunk item");
                    }
                }
                Err(mut rem) => {
                    kani::assert(remaining == 0, "partial chunk exhausts the source");
                    kani::assert(
                        state.accepted < N && rem.len() == state.accepted,
                        "partial length",
                    );
                    kani::cover(len > 0 && rem.len() == 0, "all inputs rejected");
                    kani::cover(
                        rem.len() > 0 || (N == 1 && len > 100),
                        "nonempty partial chunk or long rejection at N = 1",
                    );
                    for i in 0..N - 1 {
                        if i < state.accepted {
                            let item = rem.next().unwrap();
                            // SAFETY: The model recorded a witness for every accepted item.
                            let expected = unsafe { *state.expected[i].assume_init_ref() };
                            kani::assert(item.witness(self.byte) == expected, "partial chunk item");
                        }
                    }
                    kani::assert(rem.len() == 0, "remainder is exhausted");
                    // Every item has been consumed. Avoid symbolic slice drop glue.
                    crate::mem::forget(rem);
                }
            }
        }

        pub(crate) fn accepted(&self) -> usize {
            // SAFETY: The model is accessed only on the harness thread.
            unsafe { (*self.state.get()).accepted }
        }
    }

    // Keep this call graph separate from the adapter and the harness's result checks.
    unsafe fn chunk_scope_valid<Out: ValidFill, const N: usize>(
        init: *const usize,
        array: *const [MaybeUninit<Out>; N],
        model: *const ChunkState<Out::Witness, N>,
        pos: usize,
        byte: usize,
    ) -> bool {
        // SAFETY: Only the harness thread accesses this flag.
        if !unsafe { CHUNK_ACTIVE } {
            return false;
        }
        let init = unsafe { *init };
        if !(init < N
            && init <= pos
            && init == unsafe { (*model).accepted }
            && pos == unsafe { (*model).seen })
        {
            return false;
        }
        let mut index = 0;
        while index < init && index < N {
            // SAFETY: Only the initialized prefix is examined. Raw casts and array indexing
            // keep the invariant from calling the pointer methods used in the loop body.
            let slot = unsafe { &raw const (*array)[index] } as *const Out;
            let expected = unsafe { &raw const (*model).expected[index] } as *const Out::Witness;
            if !unsafe { Out::slot_matches(slot, expected, byte) } {
                return false;
            }
            index += 1;
        }
        true
    }

    struct ChunkDriver<'a, Out: ValidFill, const N: usize> {
        pos: usize,
        len: usize,
        model: &'a ChunkModel<Out, N>,
    }

    impl<Out: ValidFill, const N: usize> ChunkDriver<'_, Out, N> {
        fn next_index(&mut self) -> Option<usize> {
            if self.pos == self.len {
                return None;
            }
            let index = self.pos;
            self.pos += 1;
            Some(index)
        }

        fn try_for_each<R: Try<Output = ()>>(&mut self, mut f: impl FnMut(usize) -> R) -> R {
            // SAFETY: The adapter has registered the live index and buffer for this Out and N.
            let (init, array) =
                unsafe { (CHUNK_INIT, CHUNK_ARRAY.cast::<[MaybeUninit<Out>; N]>()) };
            let model = self.model.state.get();
            let byte = self.model.byte;
            let len = self.len;
            #[safety::loop_invariant(self.pos <= len && unsafe {
                chunk_scope_valid::<Out, N>(init, array, model, self.pos, byte)
            })]
            #[cfg_attr(kani, kani::loop_modifies(&raw mut self.pos, init, array, model))]
            while self.pos < len {
                let index = self.pos;
                self.pos += 1;
                f(index)?;
            }
            R::from_output(())
        }
    }

    pub(crate) struct UnboundedChunkSliceIter<'a, T, Out: ValidFill, const N: usize, Source = T> {
        slice: &'a [Source],
        project: fn(&'a Source) -> T,
        driver: ChunkDriver<'a, Out, N>,
    }

    impl<'a, T: Copy, Out: ValidFill, const N: usize> UnboundedChunkSliceIter<'a, T, Out, N> {
        pub(crate) fn new(slice: &'a [T], model: &'a ChunkModel<Out, N>) -> Self {
            Self::with_projection(slice, model, |item| *item)
        }
    }

    impl<'a, T, Out: ValidFill, const N: usize, Source> UnboundedChunkSliceIter<'a, T, Out, N, Source> {
        pub(crate) fn with_projection(
            slice: &'a [Source],
            model: &'a ChunkModel<Out, N>,
            project: fn(&'a Source) -> T,
        ) -> Self {
            Self { slice, project, driver: ChunkDriver { pos: 0, len: slice.len(), model } }
        }

        pub(crate) fn remaining(&self) -> usize {
            self.driver.len - self.driver.pos
        }
    }

    impl<'a, T, Out: ValidFill, const N: usize, Source: 'a> Iterator
        for UnboundedChunkSliceIter<'a, T, Out, N, Source>
    {
        type Item = T;

        fn next(&mut self) -> Option<T> {
            self.driver.next_index().map(|index| (self.project)(&self.slice[index]))
        }

        fn try_for_each<F, R>(&mut self, mut f: F) -> R
        where
            F: FnMut(T) -> R,
            R: Try<Output = ()>,
        {
            let (slice, project) = (self.slice, self.project);
            self.driver.try_for_each(|index| f(project(&slice[index])))
        }
    }

    pub(crate) struct UnboundedChunkGenIter<'a, Out: ValidFill, const N: usize>(
        ChunkDriver<'a, Out, N>,
    );

    impl<'a, Out: ValidFill, const N: usize> UnboundedChunkGenIter<'a, Out, N> {
        pub(crate) fn new(len: usize, model: &'a ChunkModel<Out, N>) -> Self {
            Self(ChunkDriver { pos: 0, len, model })
        }

        pub(crate) fn remaining(&self) -> usize {
            self.0.len - self.0.pos
        }
    }

    impl<Out: ValidFill, const N: usize> Iterator for UnboundedChunkGenIter<'_, Out, N> {
        type Item = usize;

        fn next(&mut self) -> Option<usize> {
            self.0.next_index()
        }

        fn try_for_each<F, R>(&mut self, f: F) -> R
        where
            F: FnMut(usize) -> R,
            R: Try<Output = ()>,
        {
            self.0.try_for_each(f)
        }
    }
}
