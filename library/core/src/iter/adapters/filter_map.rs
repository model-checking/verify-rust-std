use crate::iter::adapters::SourceIter;
use crate::iter::{FusedIterator, InPlaceIterable, TrustedFused};
#[cfg(kani)]
use crate::kani;
use crate::mem::{ManuallyDrop, MaybeUninit};
use crate::num::NonZero;
use crate::ops::{ControlFlow, Try};
use crate::{array, fmt};

/// An iterator that uses `f` to both filter and map elements from `iter`.
///
/// This `struct` is created by the [`filter_map`] method on [`Iterator`]. See its
/// documentation for more.
///
/// [`filter_map`]: Iterator::filter_map
/// [`Iterator`]: trait.Iterator.html
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[stable(feature = "rust1", since = "1.0.0")]
#[derive(Clone)]
pub struct FilterMap<I, F> {
    iter: I,
    f: F,
}
impl<I, F> FilterMap<I, F> {
    pub(in crate::iter) const fn new(iter: I, f: F) -> FilterMap<I, F> {
        FilterMap { iter, f }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<I: fmt::Debug, F> fmt::Debug for FilterMap<I, F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FilterMap").field("iter", &self.iter).finish()
    }
}

fn filter_map_fold<T, B, Acc>(
    mut f: impl FnMut(T) -> Option<B>,
    mut fold: impl FnMut(Acc, B) -> Acc,
) -> impl FnMut(Acc, T) -> Acc {
    move |acc, item| match f(item) {
        Some(x) => fold(acc, x),
        None => acc,
    }
}

fn filter_map_try_fold<'a, T, B, Acc, R: Try<Output = Acc>>(
    f: &'a mut impl FnMut(T) -> Option<B>,
    mut fold: impl FnMut(Acc, B) -> R + 'a,
) -> impl FnMut(Acc, T) -> R + 'a {
    move |acc, item| match f(item) {
        Some(x) => fold(acc, x),
        None => try { acc },
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<B, I: Iterator, F> Iterator for FilterMap<I, F>
where
    F: FnMut(I::Item) -> Option<B>,
{
    type Item = B;

    #[inline]
    fn next(&mut self) -> Option<B> {
        self.iter.find_map(&mut self.f)
    }

    #[inline]
    fn next_chunk<const N: usize>(
        &mut self,
    ) -> Result<[Self::Item; N], array::IntoIter<Self::Item, N>> {
        let mut array: [MaybeUninit<Self::Item>; N] = [const { MaybeUninit::uninit() }; N];

        struct Guard<'a, T> {
            array: &'a mut [MaybeUninit<T>],
            initialized: usize,
        }

        impl<T> Drop for Guard<'_, T> {
            #[inline]
            fn drop(&mut self) {
                if const { crate::mem::needs_drop::<T>() } {
                    // SAFETY: self.initialized is always <= N, which also is the length of the array.
                    unsafe {
                        self.array.get_unchecked_mut(..self.initialized).assume_init_drop();
                    }
                }
            }
        }

        let mut guard = Guard { array: &mut array, initialized: 0 };
        #[cfg(kani)]
        let _kani_chunk_scope = super::verify_common::register_chunk_scope::<B, N>(
            &raw mut guard.initialized,
            (&raw mut *guard.array).cast(),
        );

        let result = self.iter.try_for_each(|element| {
            let idx = guard.initialized;
            let val = (self.f)(element);
            guard.initialized = idx + val.is_some() as usize;

            // SAFETY: Loop conditions ensure the index is in bounds.

            unsafe {
                let opt_payload_at: *const MaybeUninit<B> =
                    (&raw const val).byte_add(core::mem::offset_of!(Option<B>, Some.0)).cast();
                let dst = guard.array.as_mut_ptr().add(idx);
                crate::ptr::copy_nonoverlapping(opt_payload_at, dst, 1);
                crate::mem::forget(val);
            };

            if guard.initialized < N { ControlFlow::Continue(()) } else { ControlFlow::Break(()) }
        });

        let guard = ManuallyDrop::new(guard);

        match result {
            ControlFlow::Break(()) => {
                // SAFETY: The loop above is only explicitly broken when the array has been fully initialized
                Ok(unsafe { MaybeUninit::array_assume_init(array) })
            }
            ControlFlow::Continue(()) => {
                let initialized = guard.initialized;
                // SAFETY: The range is in bounds since the loop breaks when reaching N elements.
                Err(unsafe { array::IntoIter::new_unchecked(array, 0..initialized) })
            }
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let (_, upper) = self.iter.size_hint();
        (0, upper) // can't know a lower bound, due to the predicate
    }

    #[inline]
    fn try_fold<Acc, Fold, R>(&mut self, init: Acc, fold: Fold) -> R
    where
        Self: Sized,
        Fold: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        self.iter.try_fold(init, filter_map_try_fold(&mut self.f, fold))
    }

    #[inline]
    fn fold<Acc, Fold>(self, init: Acc, fold: Fold) -> Acc
    where
        Fold: FnMut(Acc, Self::Item) -> Acc,
    {
        self.iter.fold(init, filter_map_fold(self.f, fold))
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<B, I: DoubleEndedIterator, F> DoubleEndedIterator for FilterMap<I, F>
where
    F: FnMut(I::Item) -> Option<B>,
{
    #[inline]
    fn next_back(&mut self) -> Option<B> {
        #[inline]
        fn find<T, B>(
            f: &mut impl FnMut(T) -> Option<B>,
        ) -> impl FnMut((), T) -> ControlFlow<B> + '_ {
            move |(), x| match f(x) {
                Some(x) => ControlFlow::Break(x),
                None => ControlFlow::Continue(()),
            }
        }

        self.iter.try_rfold((), find(&mut self.f)).break_value()
    }

    #[inline]
    fn try_rfold<Acc, Fold, R>(&mut self, init: Acc, fold: Fold) -> R
    where
        Self: Sized,
        Fold: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        self.iter.try_rfold(init, filter_map_try_fold(&mut self.f, fold))
    }

    #[inline]
    fn rfold<Acc, Fold>(self, init: Acc, fold: Fold) -> Acc
    where
        Fold: FnMut(Acc, Self::Item) -> Acc,
    {
        self.iter.rfold(init, filter_map_fold(self.f, fold))
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl<B, I: FusedIterator, F> FusedIterator for FilterMap<I, F> where F: FnMut(I::Item) -> Option<B> {}

#[unstable(issue = "none", feature = "trusted_fused")]
unsafe impl<I: TrustedFused, F> TrustedFused for FilterMap<I, F> {}

#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<I, F> SourceIter for FilterMap<I, F>
where
    I: SourceIter,
{
    type Source = I::Source;

    #[inline]
    unsafe fn as_inner(&mut self) -> &mut I::Source {
        // SAFETY: unsafe function forwarding to unsafe function with the same requirements
        unsafe { SourceIter::as_inner(&mut self.iter) }
    }
}

#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<I: InPlaceIterable, F> InPlaceIterable for FilterMap<I, F> {
    const EXPAND_BY: Option<NonZero<usize>> = I::EXPAND_BY;
    const MERGE_BY: Option<NonZero<usize>> = I::MERGE_BY;
}

// These proofs cover `N >= 1`. The `N == 0` case is tracked in rust-lang/rust#153803.
// Verification assumes `I::try_for_each` short-circuits on `ControlFlow::Break`.
#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    use super::*;
    use crate::iter::verify_common::{
        AlignedWord, AlignedZst, ChunkModel, LargeElem, Padded, PanickingDrop, SymbolicSlice,
        TrackedDrop, TrackedDropNoNiche, UnboundedChunkGenIter, UnboundedChunkSliceIter, ValidFill,
    };
    use crate::mem;
    use crate::sync::atomic::AtomicUsize;
    use crate::sync::atomic::Ordering::Relaxed;

    static COUNTED_DROPS: AtomicUsize = AtomicUsize::new(0);

    #[derive(Debug, kani::Arbitrary)]
    struct CountedDrop(NonZero<u8>);

    impl CountedDrop {
        fn count() -> usize {
            COUNTED_DROPS.load(Relaxed)
        }
    }

    impl Drop for CountedDrop {
        fn drop(&mut self) {
            kani::assert(self.0.get() != 0, "dropped value retains its niche");
            COUNTED_DROPS.fetch_add(1, Relaxed);
        }
    }

    // SAFETY: Byte `1` forms a valid `CountedDrop(NonZero<u8>)`.
    unsafe impl ValidFill for CountedDrop {
        type Witness = u8;
        const FILL_BYTE: u8 = 1;

        fn witness(&self, _: usize) -> u8 {
            self.0.get()
        }

        unsafe fn slot_matches(slot: *const Self, expected: *const u8, _: usize) -> bool {
            // SAFETY: Caller guarantees `slot` and `expected` point to live storage.
            let tag = unsafe { *(slot as *const u8) };
            tag != 0 && tag == unsafe { *expected }
        }
    }

    fn run_filter_map_chunk<I: Iterator, T: ValidFill, const N: usize>(
        iter: I,
        model: &ChunkModel<T, N>,
        mut make_item: impl FnMut(I::Item) -> Option<T>,
    ) -> (Result<[T; N], crate::array::IntoIter<T, N>>, I) {
        let mut filter_map = FilterMap::new(iter, |input| {
            let item = make_item(input);
            model.record(item.as_ref());
            item
        });
        let result = filter_map.next_chunk::<N>();
        (result, filter_map.iter)
    }

    fn check_generated_chunk<T: ValidFill + kani::Arbitrary, const N: usize>(
        model: &ChunkModel<T, N>,
    ) {
        let len = kani::any();
        let iter = UnboundedChunkGenIter::new(len, model);
        let (result, iter) =
            run_filter_map_chunk(iter, model, |_| kani::any::<bool>().then(kani::any));
        model.check(result, len, iter.remaining());
    }

    macro_rules! check_generated {
        ($name:ident, $ty:ty, $n:literal) => {
            #[kani::proof]
            fn $name() {
                check_generated_chunk(&ChunkModel::<$ty, $n>::new());
            }
        };
    }

    check_generated!(check_filter_map_next_chunk_u8_n1, u8, 1);
    check_generated!(check_filter_map_next_chunk_u8_n2, u8, 2);
    check_generated!(check_filter_map_next_chunk_u8_n4, u8, 4);
    check_generated!(check_filter_map_next_chunk_u8_n8, u8, 8);
    check_generated!(check_filter_map_next_chunk_unit, (), 4);
    check_generated!(check_filter_map_next_chunk_aligned_zst, AlignedZst, 4);
    check_generated!(check_filter_map_next_chunk_bool, bool, 4);
    check_generated!(check_filter_map_next_chunk_nonzero, NonZero<u8>, 4);
    check_generated!(check_filter_map_next_chunk_array3, [u8; 3], 4);
    check_generated!(check_filter_map_next_chunk_padded, Padded, 4);
    check_generated!(check_filter_map_next_chunk_aligned_word, AlignedWord, 4);
    check_generated!(check_filter_map_next_chunk_large, LargeElem, 1);
    check_generated!(check_filter_map_next_chunk_tracked_drop, TrackedDrop, 4);
    check_generated!(check_filter_map_next_chunk_tracked_drop_no_niche, TrackedDropNoNiche, 4);

    #[kani::proof]
    fn check_filter_map_next_chunk_distinct_u8() {
        let input = SymbolicSlice::any_distinct_u8();
        let slice = input.as_slice();
        let model = ChunkModel::<u8, 4>::new();
        let iter = UnboundedChunkSliceIter::new(slice, &model);
        let (result, iter) =
            run_filter_map_chunk(iter, &model, |byte| kani::any::<bool>().then_some(byte));
        model.check(result, slice.len(), iter.remaining());
    }

    #[kani::proof]
    fn check_filter_map_next_chunk_counted_drop() {
        let model = ChunkModel::<CountedDrop, 4>::new();
        let before = CountedDrop::count();
        check_generated_chunk(&model);
        // The atomic counter wraps. The result contains at most four values.
        let dropped = CountedDrop::count().wrapping_sub(before);
        kani::assert(dropped == model.accepted(), "one drop per accepted value");
    }

    #[kani::proof]
    #[kani::should_panic]
    fn check_filter_map_next_chunk_panicking_drop() {
        let model = ChunkModel::<PanickingDrop, 1>::new();
        let len = kani::any();
        let iter = UnboundedChunkGenIter::new(len, &model);
        let (result, _) = run_filter_map_chunk(iter, &model, |_| {
            kani::any::<bool>().then(|| PanickingDrop(kani::any()))
        });
        let mut rem = match result {
            Ok(chunk) => chunk.into_iter(),
            Err(rem) => rem,
        };
        let item = rem.next();
        kani::assert(rem.next().is_none(), "a size-one chunk has at most one item");
        mem::forget(rem);
        if let Some(item) = item {
            kani::cover(len > 100, "panicking destructor on a long source");
            drop(item);
            kani::assert(false, "PanickingDrop::drop must panic");
        }
    }
}
