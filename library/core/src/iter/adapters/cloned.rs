use core::num::NonZero;

use safety::requires;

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

    #[cfg(kani)]
    #[inline(always)]
    pub(crate) const fn kani_inner(&self) -> &I {
        &self.it
    }

    #[cfg(kani)]
    #[inline(always)]
    pub(crate) const fn kani_inv_inner(&self) -> &I {
        &self.it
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

    #[requires(idx < self.it.size_hint().0)]
    #[cfg_attr(kani, kani::modifies(self))]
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
    use crate::iter::Iterator;
    use crate::iter::adapters::verify_common::{
        AlignedWord, AlignedZst, CountedDrop, LargeBytes, Padded, PanickingDrop,
        SideEffectSliceIter, SymbolicSlice, TrackedDrop, ValidFill, drop_counter,
        reset_drop_counter,
    };
    use crate::slice;

    fn verify_cloned_get_unchecked<T: ValidFill + Clone>() {
        let mut backing = SymbolicSlice::<T>::any();
        let idx: usize = kani::any();
        if idx < backing.len() {
            backing.poke(idx, kani::any());
        }
        let mut iter = Cloned::new(backing.iter());
        kani::cover(idx < iter.it.size_hint().0, "valid in-bounds index");
        kani::cover(
            iter.it.size_hint().0 > 16 && idx < iter.it.size_hint().0,
            "unbounded slice length > 16",
        );
        let val = unsafe { iter.__iterator_get_unchecked(idx) };
        drop(val);
    }

    macro_rules! instantiate_cloned_get_unchecked {
        ($name:ident, $ty:ty) => {
            #[kani::proof_for_contract(<Cloned<slice::Iter<'static, $ty>> as Iterator>::__iterator_get_unchecked)]
            fn $name() {
                verify_cloned_get_unchecked::<$ty>();
            }
        };
    }

    instantiate_cloned_get_unchecked!(check_cloned_get_unchecked_unit, ());
    instantiate_cloned_get_unchecked!(check_cloned_get_unchecked_aligned_zst, AlignedZst);
    instantiate_cloned_get_unchecked!(check_cloned_get_unchecked_u8, u8);
    instantiate_cloned_get_unchecked!(check_cloned_get_unchecked_bool, bool);
    instantiate_cloned_get_unchecked!(check_cloned_get_unchecked_nonzero, NonZero<u8>);
    instantiate_cloned_get_unchecked!(check_cloned_get_unchecked_arr3, [u8; 3]);
    instantiate_cloned_get_unchecked!(check_cloned_get_unchecked_padded, Padded);
    instantiate_cloned_get_unchecked!(check_cloned_get_unchecked_aligned_word, AlignedWord);
    instantiate_cloned_get_unchecked!(check_cloned_get_unchecked_large_bytes, LargeBytes);
    instantiate_cloned_get_unchecked!(check_cloned_get_unchecked_tracked_drop, TrackedDrop);

    #[kani::proof_for_contract(<Cloned<slice::Iter<'static, CountedDrop>> as Iterator>::__iterator_get_unchecked)]
    fn check_cloned_get_unchecked_counted_drop() {
        reset_drop_counter();
        verify_cloned_get_unchecked::<CountedDrop>();
        kani::assert(drop_counter() == 1, "cloned owned CountedDrop value dropped exactly once");
    }

    #[kani::proof_for_contract(<Cloned<SideEffectSliceIter<'static, u8>> as Iterator>::__iterator_get_unchecked)]
    fn check_cloned_get_unchecked_side_effect_u8() {
        let mut backing = SymbolicSlice::<u8>::any();
        let idx: usize = kani::any();
        if idx < backing.len() {
            backing.poke(idx, kani::any());
        }
        let mut iter = Cloned::new(SideEffectSliceIter::new(backing.as_slice()));
        kani::cover(idx < iter.it.size_hint().0, "valid side-effect index");
        let _ = unsafe { iter.__iterator_get_unchecked(idx) };
    }

    // Panicking-drop coverage for `Cloned::__iterator_get_unchecked` (B2/B15).
    // Note: Kani compiles with `-C panic=abort` and does not model stack unwinding.
    #[kani::proof_for_contract(<Cloned<slice::Iter<'static, PanickingDrop>> as Iterator>::__iterator_get_unchecked)]
    #[kani::should_panic]
    fn check_cloned_get_unchecked_panicking_drop() {
        let mut backing = SymbolicSlice::<PanickingDrop>::any();
        let idx: usize = kani::any();
        if idx < backing.len() {
            backing.poke(idx, kani::any());
        }
        let mut iter = Cloned::new(backing.iter());
        kani::cover(idx < iter.it.size_hint().0, "valid in-bounds panicking-drop index");
        let val = unsafe { iter.__iterator_get_unchecked(idx) };
        drop(val);
    }
}
