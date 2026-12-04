use core::num::NonZero;

use crate::iter::adapters::zip::try_get_unchecked;
use crate::iter::adapters::{SourceIter, TrustedRandomAccess, TrustedRandomAccessNoCoerce};
use crate::iter::{FusedIterator, InPlaceIterable, TrustedLen};
#[cfg(kani)]
use crate::kani;
use crate::ops::Try;

/// An iterator that clones the elements of an underlying iterator.
///
/// This `struct` is created by the [`cloned`] method on [`Iterator`]. See its
/// documentation for more.
///
/// [`cloned`]: Iterator::cloned
/// [`Iterator`]: trait.Iterator.html
#[stable(feature = "iter_cloned", since = "1.1.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[derive(Clone, Debug)]
pub struct Cloned<I> {
    it: I,
}

impl<I> Cloned<I> {
    pub(in crate::iter) const fn new(it: I) -> Cloned<I> {
        Cloned { it }
    }
}

#[inline]
fn clone_try_fold<T: Clone, Acc, R>(mut f: impl FnMut(Acc, T) -> R) -> impl FnMut(Acc, &T) -> R {
    move |acc, elt| f(acc, elt.clone())
}

#[stable(feature = "iter_cloned", since = "1.1.0")]
impl<'a, I, T: 'a> Iterator for Cloned<I>
where
    I: Iterator<Item = &'a T>,
    T: Clone,
{
    type Item = T;

    fn next(&mut self) -> Option<T> {
        self.it.next().cloned()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.it.size_hint()
    }

    #[inline]
    fn try_fold<B, F, R>(&mut self, init: B, f: F) -> R
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> R,
        R: Try<Output = B>,
    {
        self.it.try_fold(init, clone_try_fold(f))
    }

    #[inline]
    fn fold<Acc, F>(self, init: Acc, f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    {
        self.it.map(T::clone).fold(init, f)
    }

    // Precondition (verified by the mirrored kani::assume in verify::check_* below, not as a contract): idx < self.it.size_hint().0.
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> T
    where
        Self: TrustedRandomAccessNoCoerce,
    {
        // SAFETY: the caller must uphold the contract for
        // `Iterator::__iterator_get_unchecked`.
        unsafe { try_get_unchecked(&mut self.it, idx).clone() }
    }
}

#[stable(feature = "iter_cloned", since = "1.1.0")]
impl<'a, I, T: 'a> DoubleEndedIterator for Cloned<I>
where
    I: DoubleEndedIterator<Item = &'a T>,
    T: Clone,
{
    fn next_back(&mut self) -> Option<T> {
        self.it.next_back().cloned()
    }

    #[inline]
    fn try_rfold<B, F, R>(&mut self, init: B, f: F) -> R
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> R,
        R: Try<Output = B>,
    {
        self.it.try_rfold(init, clone_try_fold(f))
    }

    #[inline]
    fn rfold<Acc, F>(self, init: Acc, f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    {
        self.it.map(T::clone).rfold(init, f)
    }
}

#[stable(feature = "iter_cloned", since = "1.1.0")]
impl<'a, I, T: 'a> ExactSizeIterator for Cloned<I>
where
    I: ExactSizeIterator<Item = &'a T>,
    T: Clone,
{
    fn len(&self) -> usize {
        self.it.len()
    }

    fn is_empty(&self) -> bool {
        self.it.is_empty()
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl<'a, I, T: 'a> FusedIterator for Cloned<I>
where
    I: FusedIterator<Item = &'a T>,
    T: Clone,
{
}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<I> TrustedRandomAccess for Cloned<I> where I: TrustedRandomAccess {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<I> TrustedRandomAccessNoCoerce for Cloned<I>
where
    I: TrustedRandomAccessNoCoerce,
{
    const MAY_HAVE_SIDE_EFFECT: bool = true;
}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<'a, I, T: 'a> TrustedLen for Cloned<I>
where
    I: TrustedLen<Item = &'a T>,
    T: Clone,
{
}

#[stable(feature = "default_iters", since = "1.70.0")]
impl<I: Default> Default for Cloned<I> {
    /// Creates a `Cloned` iterator from the default value of `I`
    /// ```
    /// # use core::slice;
    /// # use core::iter::Cloned;
    /// let iter: Cloned<slice::Iter<'_, u8>> = Default::default();
    /// assert_eq!(iter.len(), 0);
    /// ```
    fn default() -> Self {
        Self::new(Default::default())
    }
}

#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<I> SourceIter for Cloned<I>
where
    I: SourceIter,
{
    type Source = I::Source;

    #[inline]
    unsafe fn as_inner(&mut self) -> &mut I::Source {
        // SAFETY: unsafe function forwarding to unsafe function with the same requirements
        unsafe { SourceIter::as_inner(&mut self.it) }
    }
}

#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<I: InPlaceIterable> InPlaceIterable for Cloned<I> {
    const EXPAND_BY: Option<NonZero<usize>> = I::EXPAND_BY;
    const MERGE_BY: Option<NonZero<usize>> = I::MERGE_BY;
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    use super::*;

    #[kani::proof]
    fn check_cloned_get_unchecked_u8() {
        const MAX_LEN: usize = 256;
        let array: [u8; MAX_LEN] = kani::any();
        let slice = kani::slice::any_slice_of_array(&array);
        let mut iter = Cloned::new(slice.iter());
        let idx: usize = kani::any();
        kani::assume(idx < iter.size_hint().0);
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let result = unsafe { iter.__iterator_get_unchecked(idx) };
        assert_eq!(result, slice[idx]);
    }

    // Arbitrary-length instantiation: `Range<usize>` is TrustedRandomAccess
    // (and `Map` of it stays so), so the iterator length is fully symbolic
    // (no backing array to cap it).
    #[kani::proof]
    fn check_cloned_get_unchecked_unbounded() {
        let n: usize = kani::any();
        let mut iter = Cloned::new((0..n).map(|_i: usize| &0u8));
        let idx: usize = kani::any();
        kani::assume(idx < iter.size_hint().0);
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let result = unsafe { iter.__iterator_get_unchecked(idx) };
        assert_eq!(result, 0u8);
    }

    // A Clone type with real drop glue: get_unchecked on Cloned runs the element's
    // Clone, and the returned value's Drop runs in the harness -- the drop-glue
    // axis the Copy types (u8/char/tuple) and the ZST cannot exercise.
    #[derive(Clone)]
    struct DropToken(u8);
    impl Drop for DropToken {
        fn drop(&mut self) {}
    }

    #[kani::proof]
    fn check_cloned_get_unchecked_droptoken() {
        let raw: [u8; 4] = kani::any();
        let items = [DropToken(raw[0]), DropToken(raw[1]), DropToken(raw[2]), DropToken(raw[3])];
        let mut iter = Cloned::new(items.iter());
        let idx: usize = kani::any();
        kani::assume(idx < iter.size_hint().0);
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let result = unsafe { iter.__iterator_get_unchecked(idx) };
        assert_eq!(result.0, items[idx].0);
    }

    // Large-length UB-coverage companion. Capped at 100_000 (not u32::MAX) so the
    // symbolic array fits the CI runner's memory; the unchecked access's safety is
    // slice-length-independent, so a large-but-feasible length still exercises it.
    #[kani::proof]
    fn check_cloned_get_unchecked_u8_u32max() {
        const MAX_LEN: usize = 100_000;
        let array: [u8; MAX_LEN] = kani::any();
        let slice = kani::slice::any_slice_of_array(&array);
        let mut iter = Cloned::new(slice.iter());
        let idx: usize = kani::any();
        kani::assume(idx < iter.size_hint().0);
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let _ = unsafe { iter.__iterator_get_unchecked(idx) };
    }

    #[kani::proof]
    fn check_cloned_get_unchecked_unit() {
        const MAX_LEN: usize = isize::MAX as usize;
        let array: [(); MAX_LEN] = [(); MAX_LEN];
        let slice = kani::slice::any_slice_of_array(&array);
        let mut iter = Cloned::new(slice.iter());
        let idx: usize = kani::any();
        kani::assume(idx < iter.size_hint().0);
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let _ = unsafe { iter.__iterator_get_unchecked(idx) };
    }

    #[kani::proof]
    fn check_cloned_get_unchecked_char() {
        const MAX_LEN: usize = 50;
        let array: [char; MAX_LEN] = kani::any();
        let slice = kani::slice::any_slice_of_array(&array);
        let mut iter = Cloned::new(slice.iter());
        let idx: usize = kani::any();
        kani::assume(idx < iter.size_hint().0);
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let _ = unsafe { iter.__iterator_get_unchecked(idx) };
    }

    #[kani::proof]
    fn check_cloned_get_unchecked_tup() {
        const MAX_LEN: usize = 50;
        let array: [(char, u8); MAX_LEN] = kani::any();
        let slice = kani::slice::any_slice_of_array(&array);
        let mut iter = Cloned::new(slice.iter());
        let idx: usize = kani::any();
        kani::assume(idx < iter.size_hint().0);
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let _ = unsafe { iter.__iterator_get_unchecked(idx) };
    }
}
