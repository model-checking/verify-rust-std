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
impl<I> Cloned<I> {
    // MIR-level force-inlining keeps `kani_backing_token`, `kani_iter_valid`, and
    // `loop_modifies` accessors call-graph disjoint under CBMC DFCC (`kani#4796`).
    #[rustc_force_inline]
    pub(super) fn kani_inner(&self) -> &I {
        &self.it
    }
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    use super::*;
    use crate::iter::Iterator;
    use crate::iter::verify_common::{
        AlignedWord, AlignedZst, CountedDrop, KaniIterInv, LargeElem, Padded, SideEffectSliceIter,
        SlotWitness, SymbolicSlice, TrackedDrop, TrackedDropNoNiche, verify_large_get_unchecked,
        verify_value_get_unchecked,
    };
    use crate::slice;

    macro_rules! check_cloned {
        ($($name:ident: $ty:ty, $full_cover:literal;)*) => {
            $(
                #[kani::proof_for_contract(
                    <Cloned<slice::Iter<'static, $ty>> as Iterator>::__iterator_get_unchecked
                )]
                fn $name() {
                    type Adapter<'a> = Cloned<slice::Iter<'a, $ty>>;
                    let (backing, obs, expected) = SymbolicSlice::<$ty>::any_with_observed();
                    let slice = backing.as_slice();
                    let mut iter: Adapter<'_> = slice.iter().cloned();
                    verify_value_get_unchecked(
                        &mut iter,
                        slice,
                        (obs, &expected),
                        $full_cover,
                        |v| v.witness(0),
                        |iter, idx| {
                            // SAFETY: The target contract supplies the index bound.
                            unsafe {
                                <Adapter<'_> as Iterator>::__iterator_get_unchecked(iter, idx)
                            }
                        },
                        |_| {},
                    );
                }
            )*
        };
    }

    check_cloned! {
        check_cloned_get_unchecked_unit: (), true;
        check_cloned_get_unchecked_aligned_zst: AlignedZst, false;
        check_cloned_get_unchecked_u8: u8, true;
        check_cloned_get_unchecked_bool: bool, false;
        check_cloned_get_unchecked_nonzero: NonZero<u8>, false;
        check_cloned_get_unchecked_array3: [u8; 3], false;
        check_cloned_get_unchecked_padded: Padded, false;
        check_cloned_get_unchecked_aligned_word: AlignedWord, false;
        check_cloned_get_unchecked_tracked_drop: TrackedDrop, true;
        check_cloned_get_unchecked_tracked_drop_no_niche: TrackedDropNoNiche, false;
    }

    #[kani::proof_for_contract(
        <Cloned<slice::Iter<'static, LargeElem>> as Iterator>::__iterator_get_unchecked
    )]
    fn check_cloned_get_unchecked_large() {
        let backing = SymbolicSlice::<LargeElem>::any_valid();
        let slice = backing.as_slice();
        let mut iter = slice.iter().cloned();
        verify_large_get_unchecked(
            &mut iter,
            &backing,
            |iter, idx| {
                // SAFETY: The target contract supplies the index bound.
                unsafe { iter.__iterator_get_unchecked(idx) }
            },
            |_| {},
        );
    }

    #[kani::proof_for_contract(
        <Cloned<SideEffectSliceIter<'static, u8>> as Iterator>::__iterator_get_unchecked
    )]
    fn check_cloned_get_unchecked_side_effect() {
        type Adapter<'a> = Cloned<SideEffectSliceIter<'a, u8>>;
        let (backing, obs, expected) = SymbolicSlice::<u8>::any_with_observed();
        let slice = backing.as_slice();
        let mut iter: Adapter<'_> = SideEffectSliceIter::new(slice).cloned();
        verify_value_get_unchecked(
            &mut iter,
            slice,
            (obs, &expected),
            true,
            |v| v.witness(0),
            |iter, idx| {
                // SAFETY: The target contract supplies the index bound.
                unsafe { <Adapter<'_> as Iterator>::__iterator_get_unchecked(iter, idx) }
            },
            |iter| assert_eq!(iter.it.kani_effect_count(), 1),
        );
    }

    #[kani::proof_for_contract(
        <Cloned<slice::Iter<'static, CountedDrop>> as Iterator>::__iterator_get_unchecked
    )]
    fn check_cloned_get_unchecked_counted_drop() {
        type Adapter<'a> = Cloned<slice::Iter<'a, CountedDrop>>;
        let (backing, obs, expected) = SymbolicSlice::<CountedDrop>::any_with_observed();
        let slice = backing.as_slice();
        let mut iter: Adapter<'_> = slice.iter().cloned();
        let size = iter.size_hint();
        let before = CountedDrop::count();
        let idx: usize = kani::any();
        // SAFETY: The target contract supplies the index bound.
        let value = unsafe { <Adapter<'_> as Iterator>::__iterator_get_unchecked(&mut iter, idx) };
        assert_eq!(value.0, slice[idx].0);
        if idx == obs {
            assert_eq!(value.0, expected.0);
        }
        assert_eq!(iter.size_hint(), size);
        assert_eq!(CountedDrop::count(), before);
        drop(value);
        assert_eq!(CountedDrop::count().wrapping_sub(before), 1);
        kani::cover(
            slice.len() > 100 && idx == obs,
            "drop of the observed element on a large slice",
        );
    }
}
