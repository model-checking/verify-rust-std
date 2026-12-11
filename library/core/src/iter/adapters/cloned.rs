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
    pub(super) fn kani_inner(&self) -> &I {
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
    use crate::iter::verify_common::{
        AlignedWord, AlignedZst, KaniIterInv, KaniIterToken, LargeElem, Padded, PanickingDrop,
        SideEffectSliceIter, SymbolicSlice, TrackedDrop, TrackedDropNoNiche, ValidFill,
    };
    use crate::slice;

    impl<T> KaniIterInv for Cloned<slice::Iter<'_, T>> {
        fn kani_backing_token(&self) -> KaniIterToken
        where
            Self: TrustedRandomAccessNoCoerce + Iterator,
        {
            KaniIterToken::for_slice(&self.it)
        }

        fn kani_token_for_len(&self, _: usize) -> KaniIterToken {
            KaniIterToken::for_slice(&self.it)
        }

        fn kani_iter_valid(&self, token: KaniIterToken) -> bool
        where
            Self: TrustedRandomAccessNoCoerce,
        {
            // Clone and drop leave the slice intact. Backward iteration can move its end.
            token.slice_valid(&self.it)
        }

        fn kani_back_cursor(&self) -> *mut usize {
            self.it.kani_back_cursor()
        }
    }

    impl<'a, T, R> KaniIterInv for Cloned<SideEffectSliceIter<'a, T, R>> {
        fn kani_tracks_effects(&self) -> bool {
            true
        }

        fn kani_backing_token(&self) -> KaniIterToken
        where
            Self: TrustedRandomAccessNoCoerce + Iterator,
        {
            self.it.kani_backing_token()
        }

        fn kani_token_for_len(&self, remaining: usize) -> KaniIterToken {
            self.it.kani_token_for_len(remaining)
        }

        fn kani_iter_valid(&self, token: KaniIterToken) -> bool
        where
            Self: TrustedRandomAccessNoCoerce,
        {
            self.it.kani_iter_valid(token)
        }

        fn kani_effect_count(&self) -> usize {
            self.it.kani_effect_count()
        }

        fn kani_effects_since(&self, initial: usize, count: usize) -> bool {
            self.it.kani_effects_since(initial, count)
        }

        fn kani_effect_counter(&self) -> *mut usize {
            self.it.kani_effect_counter()
        }

        fn kani_back_cursor(&self) -> *mut usize {
            self.it.kani_back_cursor()
        }
    }

    macro_rules! check_cloned {
        ($name:ident, $ty:ty, $fill:expr) => {
            #[kani::proof_for_contract(
                <Cloned<slice::Iter<'static, $ty>> as Iterator>::__iterator_get_unchecked
            )]
            fn $name() {
                type Adapter<'a> = Cloned<slice::Iter<'a, $ty>>;
                // SAFETY: Each invocation supplies a valid fill byte for its element type.
                let mut backing = unsafe { SymbolicSlice::<$ty>::any_filled($fill) };
                let len = backing.as_slice().len();
                let idx: usize = kani::any();
                kani::assume(idx < len);
                let expected: $ty = kani::any();
                // A symbolic byte checks every payload byte of LargeElem.
                let byte: usize = kani::any_where(|byte| *byte < <$ty as ValidFill>::OBSERVED_BYTES);
                let witness = expected.witness(byte);
                backing.poke(idx, expected);

                let mut iter: Adapter<'_> = backing.as_slice().iter().cloned();
                let size = iter.size_hint();
                // SAFETY: The selected index is in bounds and this is the only access.
                let value = unsafe { <Adapter<'_> as Iterator>::__iterator_get_unchecked(&mut iter, idx) };
                assert!(value.witness(byte) == witness);
                assert_eq!(iter.size_hint(), size);
                kani::cover(idx == 0, "first element");
                kani::cover(idx == len - 1, "last element");
                kani::cover(len > 100 && idx > 0 && idx < len - 1, "large slice interior");
            }
        };
    }

    check_cloned!(check_cloned_get_unchecked_unit, (), 0);
    check_cloned!(check_cloned_get_unchecked_aligned_zst, AlignedZst, 0);
    check_cloned!(check_cloned_get_unchecked_u8, u8, 0);
    check_cloned!(check_cloned_get_unchecked_bool, bool, 0);
    check_cloned!(check_cloned_get_unchecked_nonzero, NonZero<u8>, 1);
    check_cloned!(check_cloned_get_unchecked_array, [u8; 3], 0);
    check_cloned!(check_cloned_get_unchecked_padded, Padded, 0);
    check_cloned!(check_cloned_get_unchecked_aligned_word, AlignedWord, 0);
    check_cloned!(check_cloned_get_unchecked_tracked_drop, TrackedDrop, 1);
    check_cloned!(check_cloned_get_unchecked_drop_no_niche, TrackedDropNoNiche, 0);

    #[kani::proof_for_contract(
        <Cloned<slice::Iter<'static, LargeElem>> as Iterator>::__iterator_get_unchecked
    )]
    fn check_cloned_get_unchecked_large() {
        // SAFETY: The all-zero representation is valid for LargeElem.
        let backing = unsafe { SymbolicSlice::<LargeElem>::any_filled(0) };
        let len = backing.as_slice().len();
        let idx: usize = kani::any_where(|idx| *idx < len);
        let mut iter = backing.as_slice().iter().cloned();

        // SAFETY: The selected index is in bounds and this is the only access.
        let out = unsafe { iter.__iterator_get_unchecked(idx) };
        assert!(out.head == 0 && out.tail == 0);
        assert_eq!(iter.size_hint(), (len, Some(len)));
        kani::cover(idx == 0, "first element");
        kani::cover(idx == len - 1, "last element");
        kani::cover(len > 100 && idx > 0 && idx < len - 1, "large slice interior");
    }

    #[kani::proof_for_contract(
        <Cloned<SideEffectSliceIter<'static, u8>> as Iterator>::__iterator_get_unchecked
    )]
    fn check_cloned_get_unchecked_side_effect() {
        type Adapter<'a> = Cloned<SideEffectSliceIter<'a, u8>>;
        let mut backing = unsafe { SymbolicSlice::<u8>::any_filled(0) };
        let len = backing.as_slice().len();
        let idx: usize = kani::any();
        kani::assume(idx < len);
        let expected: u8 = kani::any();
        backing.poke(idx, expected);

        let mut iter: Adapter<'_> = SideEffectSliceIter::new(backing.as_slice()).cloned();
        let size = iter.size_hint();
        let value = unsafe { <Adapter<'_> as Iterator>::__iterator_get_unchecked(&mut iter, idx) };
        assert_eq!(value, expected);
        assert_eq!(iter.it.kani_effect_count(), 1);
        assert_eq!(iter.size_hint(), size);
        kani::cover(len > 100 && idx > 0, "side effect on a large slice");
    }

    impl Clone for PanickingDrop {
        fn clone(&self) -> Self {
            Self(self.0)
        }
    }

    fn panicking_drop_input() -> (SymbolicSlice<PanickingDrop>, usize, NonZero<u8>) {
        // SAFETY: One is a valid NonZero<u8> payload.
        let mut backing = unsafe { SymbolicSlice::<PanickingDrop>::any_filled(1) };
        let len = backing.as_slice().len();
        let idx: usize = kani::any();
        kani::assume(idx < len);
        let expected: NonZero<u8> = kani::any();
        backing.poke(idx, PanickingDrop(expected));
        (backing, idx, expected)
    }

    #[kani::proof_for_contract(
        <Cloned<slice::Iter<'static, PanickingDrop>> as Iterator>::__iterator_get_unchecked
    )]
    #[kani::should_panic]
    fn check_cloned_get_unchecked_panicking_drop() {
        type Adapter<'a> = Cloned<slice::Iter<'a, PanickingDrop>>;
        let (backing, idx, _) = panicking_drop_input();
        let len = backing.as_slice().len();
        let mut iter: Adapter<'_> = backing.as_slice().iter().cloned();
        let value = unsafe { <Adapter<'_> as Iterator>::__iterator_get_unchecked(&mut iter, idx) };
        kani::cover(len > 100 && idx == len - 1, "last element reaches its destructor");
        drop(value);
        kani::assert(false, "expected PanickingDrop::drop to panic");
    }

    #[kani::proof_for_contract(
        <Cloned<slice::Iter<'static, PanickingDrop>> as Iterator>::__iterator_get_unchecked
    )]
    fn check_cloned_get_unchecked_panicking_drop_payload() {
        let (backing, idx, expected) = panicking_drop_input();
        let mut iter = backing.as_slice().iter().cloned();
        let value = crate::mem::ManuallyDrop::new(unsafe { iter.__iterator_get_unchecked(idx) });
        kani::assert(value.0 == expected, "cloned the selected PanickingDrop");
        kani::cover(backing.as_slice().len() > 100 && expected.get() != 1, "non-fill payload");
    }
}
