use core::array;
use core::mem::MaybeUninit;
use core::ops::ControlFlow;

use crate::fmt;
use crate::iter::adapters::SourceIter;
use crate::iter::{FusedIterator, InPlaceIterable, TrustedFused, TrustedLen};
#[cfg(kani)]
use crate::kani;
use crate::num::NonZero;
use crate::ops::Try;

/// An iterator that filters the elements of `iter` with `predicate`.
///
/// This `struct` is created by the [`filter`] method on [`Iterator`]. See its
/// documentation for more.
///
/// [`filter`]: Iterator::filter
/// [`Iterator`]: trait.Iterator.html
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[stable(feature = "rust1", since = "1.0.0")]
#[derive(Clone)]
pub struct Filter<I, P> {
    // Used for `SplitWhitespace` and `SplitAsciiWhitespace` `as_str` methods
    pub(crate) iter: I,
    predicate: P,
}
impl<I, P> Filter<I, P> {
    pub(in crate::iter) const fn new(iter: I, predicate: P) -> Filter<I, P> {
        Filter { iter, predicate }
    }
}

impl<I, P> Filter<I, P>
where
    I: Iterator,
    P: FnMut(&I::Item) -> bool,
{
    #[inline]
    fn next_chunk_dropless<const N: usize>(
        &mut self,
    ) -> Result<[I::Item; N], array::IntoIter<I::Item, N>> {
        let mut array: [MaybeUninit<I::Item>; N] = [const { MaybeUninit::uninit() }; N];
        let mut initialized = 0;
        // Kani-only loop-contract scope for kani#4893/#5147 (zero non-Kani impact).
        #[cfg(kani)]
        let _kani_chunk_scope = super::verify_common::chunk_scope::enter::<I::Item, N>(
            &raw mut initialized,
            (&raw mut array).cast(),
        );

        let result = self.iter.try_for_each(|element| {
            let idx = initialized;
            // branchless index update combined with unconditionally copying the value even when
            // it is filtered reduces branching and dependencies in the loop.
            initialized = idx + (self.predicate)(&element) as usize;
            // SAFETY: Loop conditions ensure the index is in bounds.
            unsafe { array.get_unchecked_mut(idx) }.write(element);

            if initialized < N { ControlFlow::Continue(()) } else { ControlFlow::Break(()) }
        });

        match result {
            ControlFlow::Break(()) => {
                // SAFETY: The loop above is only explicitly broken when the array has been fully initialized
                Ok(unsafe { MaybeUninit::array_assume_init(array) })
            }
            ControlFlow::Continue(()) => {
                // SAFETY: The range is in bounds since the loop breaks when reaching N elements.
                Err(unsafe { array::IntoIter::new_unchecked(array, 0..initialized) })
            }
        }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<I: fmt::Debug, P> fmt::Debug for Filter<I, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Filter").field("iter", &self.iter).finish()
    }
}

fn filter_fold<T, Acc>(
    mut predicate: impl FnMut(&T) -> bool,
    mut fold: impl FnMut(Acc, T) -> Acc,
) -> impl FnMut(Acc, T) -> Acc {
    move |acc, item| if predicate(&item) { fold(acc, item) } else { acc }
}

fn filter_try_fold<'a, T, Acc, R: Try<Output = Acc>>(
    predicate: &'a mut impl FnMut(&T) -> bool,
    mut fold: impl FnMut(Acc, T) -> R + 'a,
) -> impl FnMut(Acc, T) -> R + 'a {
    move |acc, item| if predicate(&item) { fold(acc, item) } else { try { acc } }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<I: Iterator, P> Iterator for Filter<I, P>
where
    P: FnMut(&I::Item) -> bool,
{
    type Item = I::Item;

    #[inline]
    fn next(&mut self) -> Option<I::Item> {
        self.iter.find(&mut self.predicate)
    }

    #[inline]
    fn next_chunk<const N: usize>(
        &mut self,
    ) -> Result<[Self::Item; N], array::IntoIter<Self::Item, N>> {
        // avoid codegen for the dead branch
        let fun = const {
            if crate::mem::needs_drop::<I::Item>() {
                array::iter_next_chunk::<I::Item, N>
            } else {
                Self::next_chunk_dropless::<N>
            }
        };

        fun(self)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let (_, upper) = self.iter.size_hint();
        (0, upper) // can't know a lower bound, due to the predicate
    }

    // this special case allows the compiler to make `.filter(_).count()`
    // branchless. Barring perfect branch prediction (which is unattainable in
    // the general case), this will be much faster in >90% of cases (containing
    // virtually all real workloads) and only a tiny bit slower in the rest.
    //
    // Having this specialization thus allows us to write `.filter(p).count()`
    // where we would otherwise write `.map(|x| p(x) as usize).sum()`, which is
    // less readable and also less backwards-compatible to Rust before 1.10.
    //
    // Using the branchless version will also simplify the LLVM byte code, thus
    // leaving more budget for LLVM optimizations.
    #[inline]
    fn count(self) -> usize {
        #[inline]
        fn to_usize<T>(mut predicate: impl FnMut(&T) -> bool) -> impl FnMut(T) -> usize {
            move |x| predicate(&x) as usize
        }

        let before = self.iter.size_hint().1.unwrap_or(usize::MAX);
        let total = self.iter.map(to_usize(self.predicate)).sum();
        // SAFETY: `total` and `before` came from the same iterator of type `I`
        unsafe {
            <I as SpecAssumeCount>::assume_count_le_upper_bound(total, before);
        }
        total
    }

    #[inline]
    fn try_fold<Acc, Fold, R>(&mut self, init: Acc, fold: Fold) -> R
    where
        Self: Sized,
        Fold: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        self.iter.try_fold(init, filter_try_fold(&mut self.predicate, fold))
    }

    #[inline]
    fn fold<Acc, Fold>(self, init: Acc, fold: Fold) -> Acc
    where
        Fold: FnMut(Acc, Self::Item) -> Acc,
    {
        self.iter.fold(init, filter_fold(self.predicate, fold))
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<I: DoubleEndedIterator, P> DoubleEndedIterator for Filter<I, P>
where
    P: FnMut(&I::Item) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<I::Item> {
        self.iter.rfind(&mut self.predicate)
    }

    #[inline]
    fn try_rfold<Acc, Fold, R>(&mut self, init: Acc, fold: Fold) -> R
    where
        Self: Sized,
        Fold: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        self.iter.try_rfold(init, filter_try_fold(&mut self.predicate, fold))
    }

    #[inline]
    fn rfold<Acc, Fold>(self, init: Acc, fold: Fold) -> Acc
    where
        Fold: FnMut(Acc, Self::Item) -> Acc,
    {
        self.iter.rfold(init, filter_fold(self.predicate, fold))
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl<I: FusedIterator, P> FusedIterator for Filter<I, P> where P: FnMut(&I::Item) -> bool {}

#[unstable(issue = "none", feature = "trusted_fused")]
unsafe impl<I: TrustedFused, F> TrustedFused for Filter<I, F> {}

#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<P, I> SourceIter for Filter<I, P>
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
unsafe impl<I: InPlaceIterable, P> InPlaceIterable for Filter<I, P> {
    const EXPAND_BY: Option<NonZero<usize>> = I::EXPAND_BY;
    const MERGE_BY: Option<NonZero<usize>> = I::MERGE_BY;
}

trait SpecAssumeCount {
    /// # Safety
    ///
    /// `count` must be an number of items actually read from the iterator.
    ///
    /// `upper` must either:
    /// - have come from `size_hint().1` on the iterator, or
    /// - be `usize::MAX` which will vacuously do nothing.
    unsafe fn assume_count_le_upper_bound(count: usize, upper: usize);
}

impl<I: Iterator> SpecAssumeCount for I {
    #[inline]
    #[rustc_inherit_overflow_checks]
    default unsafe fn assume_count_le_upper_bound(count: usize, upper: usize) {
        // In the default we can't trust the `upper` for soundness
        // because it came from an untrusted `size_hint`.

        // In debug mode we might as well check that the size_hint wasn't too small
        let _ = upper - count;
    }
}

impl<I: TrustedLen> SpecAssumeCount for I {
    #[inline]
    unsafe fn assume_count_le_upper_bound(count: usize, upper: usize) {
        // SAFETY: The `upper` is trusted because it came from a `TrustedLen` iterator.
        unsafe { crate::hint::assert_unchecked(count <= upper) }
    }
}

// These proofs cover `N >= 1`. The `N == 0` case is tracked in rust-lang/rust#153803.
// Verification assumes `I::try_for_each` short-circuits on `ControlFlow::Break`.
#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    use super::*;
    use crate::iter::verify_common::{
        AlignedWord, AlignedZst, ChunkModel, LargeElem, Padded, SlotWitness, SymbolicSlice,
        UnboundedChunkSliceIter,
    };

    static CHUNK_REF_LOW: u8 = 11;
    static CHUNK_REF_HIGH: u8 = 23;

    fn chunk_reference(byte: &u8) -> &'static u8 {
        if *byte < 128 { &CHUNK_REF_LOW } else { &CHUNK_REF_HIGH }
    }

    impl SlotWitness for &u8 {
        type Witness = *const u8;

        fn witness(&self, _: usize) -> Self::Witness {
            *self
        }

        unsafe fn slot_matches(
            slot: *const Self,
            expected: *const Self::Witness,
            _: usize,
        ) -> bool {
            // SAFETY: Caller guarantees `slot` and `expected` point to live storage.
            // Check pointer identity as raw `*const u8`, retaining provenance.
            let pointer = unsafe { *(slot as *const *const u8) };
            pointer == unsafe { *expected }
                && (pointer == &raw const CHUNK_REF_LOW || pointer == &raw const CHUNK_REF_HIGH)
        }
    }

    fn check_chunk<T: SlotWitness, const N: usize, Source>(
        iter: UnboundedChunkSliceIter<'_, T, T, N, Source>,
        model: &ChunkModel<T, N>,
    ) {
        let len = iter.remaining();
        let mut filter = Filter::new(iter, |item: &T| {
            let keep: bool = kani::any();
            model.record(if keep { Some(item) } else { None });
            keep
        });
        let result = filter.next_chunk_dropless::<N>();
        model.check(result, len, filter.iter.remaining());
    }

    macro_rules! check_filled_chunk {
        ($($name:ident: $ty:ty, $n:literal;)*) => {
            $(
                #[kani::proof]
                fn $name() {
                    let model = ChunkModel::<$ty, $n>::new();
                    let mut input = SymbolicSlice::<$ty>::any_valid();
                    let len = input.as_slice().len();
                    if len != 0 {
                        let index = kani::any_where(|index| *index < len);
                        input.poke(index, kani::any());
                    }
                    check_chunk(UnboundedChunkSliceIter::new(input.as_slice(), &model), &model);
                }
            )*
        };
    }

    check_filled_chunk! {
        check_filter_next_chunk_dropless_u8_n1: u8, 1;
        check_filter_next_chunk_dropless_u8_n2: u8, 2;
        check_filter_next_chunk_dropless_u8_n4: u8, 4;
        check_filter_next_chunk_dropless_u8_n8: u8, 8;
        check_filter_next_chunk_dropless_unit: (), 4;
        check_filter_next_chunk_dropless_aligned_zst: AlignedZst, 4;
        check_filter_next_chunk_dropless_bool: bool, 4;
        check_filter_next_chunk_dropless_nonzero: NonZero<u8>, 4;
        check_filter_next_chunk_dropless_array3: [u8; 3], 4;
        check_filter_next_chunk_dropless_padded: Padded, 4;
        check_filter_next_chunk_dropless_aligned_word: AlignedWord, 4;
    }

    #[kani::proof]
    fn check_filter_next_chunk_dropless_large() {
        // SAFETY: Every byte is a valid u8.
        let input = unsafe { SymbolicSlice::<u8>::any_filled(kani::any()) };
        let model = ChunkModel::<LargeElem, 1>::new();
        let iter = UnboundedChunkSliceIter::with_projection(
            input.as_slice(),
            &model,
            LargeElem::from_chunk_byte,
        );
        check_chunk(iter, &model);
    }

    #[kani::proof]
    fn check_filter_next_chunk_dropless_ref() {
        let input = SymbolicSlice::any_distinct_u8();
        let slice = input.as_slice();
        let model = ChunkModel::<&u8, 4>::new();
        let iter = UnboundedChunkSliceIter::with_projection(slice, &model, chunk_reference);
        check_chunk(iter, &model);
        kani::cover(
            slice.len() > 100 && (slice[0] < 128) != (slice[1] < 128),
            "distinct bytes mapped to distinct static references",
        );
    }

    #[kani::proof]
    fn check_filter_next_chunk_dropless_distinct_u8() {
        let input = SymbolicSlice::any_distinct_u8();
        let slice = input.as_slice();
        let model = ChunkModel::<u8, 4>::new();
        check_chunk(UnboundedChunkSliceIter::new(slice, &model), &model);
        kani::cover(
            slice.len() > 100 && slice[0] != slice[1],
            "distinct bytes on an unbounded slice",
        );
    }
}
