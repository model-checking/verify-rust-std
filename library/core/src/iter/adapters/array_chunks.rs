use crate::array;
use crate::iter::adapters::SourceIter;
use crate::iter::{FusedIterator, InPlaceIterable, TrustedFused, TrustedRandomAccessNoCoerce};
#[cfg(kani)]
use crate::kani;
use crate::num::NonZero;
use crate::ops::{ControlFlow, NeverShortCircuit, Try};

/// An iterator over `N` elements of the iterator at a time.
///
/// The chunks do not overlap. If `N` does not divide the length of the
/// iterator, then the last up to `N-1` elements will be omitted.
///
/// This `struct` is created by the [`array_chunks`][Iterator::array_chunks]
/// method on [`Iterator`]. See its documentation for more.
#[derive(Debug, Clone)]
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[unstable(feature = "iter_array_chunks", issue = "100450")]
pub struct ArrayChunks<I: Iterator, const N: usize> {
    iter: I,
    remainder: Option<array::IntoIter<I::Item, N>>,
}

impl<I, const N: usize> ArrayChunks<I, N>
where
    I: Iterator,
{
    #[track_caller]
    pub(in crate::iter) const fn new(iter: I) -> Self {
        assert!(N != 0, "chunk size must be non-zero");
        Self { iter, remainder: None }
    }

    /// Returns an iterator over the remaining elements of the original iterator
    /// that are not going to be returned by this iterator. The returned
    /// iterator will yield at most `N-1` elements.
    ///
    /// # Example
    /// ```
    /// # // Also serves as a regression test for https://github.com/rust-lang/rust/issues/123333
    /// # #![feature(iter_array_chunks)]
    /// let x = [1,2,3,4,5].into_iter().array_chunks::<2>();
    /// let mut rem = x.into_remainder();
    /// assert_eq!(rem.next(), Some(5));
    /// assert_eq!(rem.next(), None);
    /// ```
    #[unstable(feature = "iter_array_chunks", issue = "100450")]
    #[inline]
    pub fn into_remainder(mut self) -> array::IntoIter<I::Item, N> {
        if self.remainder.is_none() {
            while let Some(_) = self.next() {}
        }
        self.remainder.unwrap_or_default()
    }
}

#[unstable(feature = "iter_array_chunks", issue = "100450")]
impl<I, const N: usize> Iterator for ArrayChunks<I, N>
where
    I: Iterator,
{
    type Item = [I::Item; N];

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.try_for_each(ControlFlow::Break).break_value()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let (lower, upper) = self.iter.size_hint();

        (lower / N, upper.map(|n| n / N))
    }

    #[inline]
    fn count(self) -> usize {
        self.iter.count() / N
    }

    fn try_fold<B, F, R>(&mut self, init: B, mut f: F) -> R
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> R,
        R: Try<Output = B>,
    {
        let mut acc = init;
        loop {
            match self.iter.next_chunk() {
                Ok(chunk) => acc = f(acc, chunk)?,
                Err(remainder) => {
                    // Make sure to not overwrite `self.remainder` with an empty array
                    // when `next` is called after `ArrayChunks` exhaustion.
                    self.remainder.get_or_insert(remainder);

                    break try { acc };
                }
            }
        }
    }

    fn fold<B, F>(self, init: B, f: F) -> B
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> B,
    {
        <Self as SpecFold>::fold(self, init, f)
    }
}

#[unstable(feature = "iter_array_chunks", issue = "100450")]
impl<I, const N: usize> DoubleEndedIterator for ArrayChunks<I, N>
where
    I: DoubleEndedIterator + ExactSizeIterator,
{
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.try_rfold((), |(), x| ControlFlow::Break(x)).break_value()
    }

    fn try_rfold<B, F, R>(&mut self, init: B, mut f: F) -> R
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> R,
        R: Try<Output = B>,
    {
        // We are iterating from the back we need to first handle the remainder.
        self.next_back_remainder();

        let mut acc = init;

        // NB remainder is handled by `next_back_remainder`, so
        // `next_chunk_back` can't return `Err` with non-empty remainder
        // (assuming correct `I as ExactSizeIterator` impl).
        while let Ok(chunk) = self.iter.next_chunk_back() {
            acc = f(acc, chunk)?
        }

        try { acc }
    }

    impl_fold_via_try_fold! { rfold -> try_rfold }
}

impl<I, const N: usize> ArrayChunks<I, N>
where
    I: DoubleEndedIterator + ExactSizeIterator,
{
    /// Updates `self.remainder` such that `self.iter.len` is divisible by `N`.
    fn next_back_remainder(&mut self) {
        // Make sure to not override `self.remainder` with an empty array
        // when `next_back` is called after `ArrayChunks` exhaustion.
        if self.remainder.is_some() {
            return;
        }

        // We use the `ExactSizeIterator` implementation of the underlying
        // iterator to know how many remaining elements there are.
        let rem = self.iter.len() % N;

        // First-class loop (not a `rev().take(rem).next_chunk()` chain) so a
        // Kani loop contract can attach: pull the last `rem` elements from the
        // back, writing them in forward order directly. Do not fold back into
        // the combinator form.
        let mut remainder: [crate::mem::MaybeUninit<I::Item>; N] =
            [const { crate::mem::MaybeUninit::uninit() }; N];
        let mut i: usize = 0;
        #[cfg_attr(kani, kani::loop_invariant(i <= rem && rem < N))]
        #[cfg_attr(kani, kani::loop_modifies(&remainder, &i, &self.iter))]
        while i < rem {
            let elem = match self.iter.next_back() {
                Some(e) => e,
                // Unreachable: ExactSizeIterator guarantees `rem` elements remain.
                None => break,
            };
            // SAFETY: i < rem < N by the loop invariant.
            unsafe { remainder.get_unchecked_mut(rem - 1 - i) }.write(elem);
            i += 1;
        }

        // SAFETY: writes landed at rem-1, rem-2, …, rem-i, so exactly the
        // suffix (rem - i)..rem is initialized (== 0..rem on the normal path,
        // where ExactSizeIterator guarantees i == rem).
        self.remainder = Some(unsafe { array::IntoIter::new_unchecked(remainder, (rem - i)..rem) });
    }
}

#[unstable(feature = "iter_array_chunks", issue = "100450")]
impl<I, const N: usize> FusedIterator for ArrayChunks<I, N> where I: FusedIterator {}

#[unstable(issue = "none", feature = "trusted_fused")]
unsafe impl<I, const N: usize> TrustedFused for ArrayChunks<I, N> where I: TrustedFused + Iterator {}

#[unstable(feature = "iter_array_chunks", issue = "100450")]
impl<I, const N: usize> ExactSizeIterator for ArrayChunks<I, N>
where
    I: ExactSizeIterator,
{
    #[inline]
    fn len(&self) -> usize {
        self.iter.len() / N
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.iter.len() < N
    }
}

trait SpecFold: Iterator {
    fn fold<B, F>(self, init: B, f: F) -> B
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> B;
}

impl<I, const N: usize> SpecFold for ArrayChunks<I, N>
where
    I: Iterator,
{
    #[inline]
    default fn fold<B, F>(mut self, init: B, f: F) -> B
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> B,
    {
        self.try_fold(init, NeverShortCircuit::wrap_mut_2(f)).0
    }
}

impl<I, const N: usize> SpecFold for ArrayChunks<I, N>
where
    I: Iterator + TrustedRandomAccessNoCoerce,
{
    #[inline]
    fn fold<B, F>(mut self, init: B, mut f: F) -> B
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> B,
    {
        let mut accum = init;
        let inner_len = self.iter.size();
        let mut i = 0;
        // Use a while loop because (0..len).step_by(N) doesn't optimize well.
        // Safety argument: __iterator_get_unchecked is read-only for
        // TrustedRandomAccessNoCoerce iterators, so iter.size() is preserved.
        // Safety argument: i tracks the consumed element count and stays within
        // inner_len. Combined with the while condition (inner_len - i >= N),
        // this ensures i + local < inner_len = iter.size() for all accesses.
        #[cfg_attr(kani, kani::loop_invariant(i <= inner_len))]
        #[cfg_attr(kani, kani::loop_modifies(&i, &accum))]
        while inner_len - i >= N {
            let chunk = crate::array::from_fn(|local| {
                // SAFETY: The method consumes the iterator and the loop condition ensures that
                // all accesses are in bounds and only happen once.
                unsafe {
                    let idx = i + local;
                    self.iter.__iterator_get_unchecked(idx)
                }
            });
            accum = f(accum, chunk);
            i += N;
        }

        // unlike try_fold this method does not need to take care of the remainder
        // since `self` will be dropped

        accum
    }
}

#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<I, const N: usize> SourceIter for ArrayChunks<I, N>
where
    I: SourceIter + Iterator,
{
    type Source = I::Source;

    #[inline]
    unsafe fn as_inner(&mut self) -> &mut I::Source {
        // SAFETY: unsafe function forwarding to unsafe function with the same requirements
        unsafe { SourceIter::as_inner(&mut self.iter) }
    }
}

#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<I: InPlaceIterable + Iterator, const N: usize> InPlaceIterable for ArrayChunks<I, N> {
    const EXPAND_BY: Option<NonZero<usize>> = I::EXPAND_BY;
    const MERGE_BY: Option<NonZero<usize>> = const {
        match (I::MERGE_BY, NonZero::new(N)) {
            (Some(m), Some(n)) => m.checked_mul(n),
            _ => None,
        }
    };
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    use super::*;

    // next_back_remainder (uses get_unchecked_mut, IntoIter::new_unchecked)
    // Unbounded harness: the back-pull loop carries a source-level loop
    // contract; the inner iterator's state is index-based (Range + ZST
    // closure), so the loop-head havoc ranges over valid states; input length
    // is fully symbolic, no unwind bound. The direct call keeps the contracted
    // loop as the only loop (the public next_back path adds the un-contracted
    // next_chunk_back machinery — the old kani#4967 --dfcc hang).
    #[kani::proof]
    fn check_array_chunks_next_back_remainder_unbounded() {
        let n: usize = kani::any();
        let mut chunks = ArrayChunks::<_, 3>::new((0..n).map(|i: usize| (i % 251) as u8));
        chunks.next_back_remainder();
        kani::cover(chunks.remainder.is_some(), "remainder populated");
    }

    // fold (TRANC specialized — uses __iterator_get_unchecked in a loop)
    // Arbitrary-length: the fold while-loop carries a source-level loop
    // contract (invariant i <= inner_len, explicit loop_modifies), so no
    // unwind cap is needed; the backing slice length is symbolic.
    #[kani::proof]
    fn check_array_chunks_fold_n2_u8() {
        const MAX_LEN: usize = 256;
        let array: [u8; MAX_LEN] = kani::any();
        let slice = kani::slice::any_slice_of_array(&array);
        let chunks = ArrayChunks::<_, 2>::new(slice.iter());
        // Exercises TRANC fold path — proves absence of UB in get_unchecked loop.
        // Scalar accumulator: loop_modifies targets must lower to scalar/slice
        // assigns; a ZST accumulator crashes CBMC's l2 renaming.
        Iterator::fold(chunks, 0u32, |acc, _| acc);
    }

    // Note: only the N=2 u8 fold harness is kept. The loop safety logic
    // (i + local < inner_len) is identical for all N and T, so this single
    // harness suffices to exercise it.

    // Arbitrary-length instantiation of the same TRANC fold path:
    // `Range<usize>` is TrustedRandomAccessNoCoerce, so the inner length is
    // fully symbolic (no backing array to cap it).
    #[kani::proof]
    fn check_array_chunks_fold_unbounded() {
        let n: usize = kani::any();
        let chunks = ArrayChunks::<_, 2>::new(0..n);
        Iterator::fold(chunks, 0u32, |acc, _| acc);
    }
}
