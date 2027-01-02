use safety::requires;

#[cfg(kani)]
use self::verify::KaniSkipIter;
#[cfg(kani)]
use super::verify_common::{KaniIndexedLoop, KaniIterToken};
use crate::intrinsics::unlikely;
use crate::iter::adapters::SourceIter;
use crate::iter::adapters::zip::try_get_unchecked;
use crate::iter::{
    FusedIterator, InPlaceIterable, TrustedFused, TrustedLen, TrustedRandomAccess,
    TrustedRandomAccessNoCoerce,
};
#[cfg(kani)]
use crate::kani;
use crate::num::NonZero;
use crate::ops::{ControlFlow, Try};

/// An iterator that skips over `n` elements of `iter`.
///
/// This `struct` is created by the [`skip`] method on [`Iterator`]. See its
/// documentation for more.
///
/// [`skip`]: Iterator::skip
/// [`Iterator`]: trait.Iterator.html
#[derive(Clone, Debug)]
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[stable(feature = "rust1", since = "1.0.0")]
pub struct Skip<I> {
    iter: I,
    n: usize,
}

impl<I> Skip<I> {
    pub(in crate::iter) const fn new(iter: I, n: usize) -> Skip<I> {
        Skip { iter, n }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<I> Iterator for Skip<I>
where
    I: Iterator,
{
    type Item = <I as Iterator>::Item;

    #[inline]
    fn next(&mut self) -> Option<I::Item> {
        if unlikely(self.n > 0) {
            self.iter.nth(crate::mem::take(&mut self.n))
        } else {
            self.iter.next()
        }
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<I::Item> {
        if self.n > 0 {
            let skip: usize = crate::mem::take(&mut self.n);
            // Checked add to handle overflow case.
            let n = match skip.checked_add(n) {
                Some(nth) => nth,
                None => {
                    // In case of overflow, load skip value, before loading `n`.
                    // Because the amount of elements to iterate is beyond `usize::MAX`, this
                    // is split into two `nth` calls where the `skip` `nth` call is discarded.
                    self.iter.nth(skip - 1)?;
                    n
                }
            };
            // Load nth element including skip.
            self.iter.nth(n)
        } else {
            self.iter.nth(n)
        }
    }

    #[inline]
    fn count(mut self) -> usize {
        if self.n > 0 {
            // nth(n) skips n+1
            if self.iter.nth(self.n - 1).is_none() {
                return 0;
            }
        }
        self.iter.count()
    }

    #[inline]
    fn last(mut self) -> Option<I::Item> {
        if self.n > 0 {
            // nth(n) skips n+1
            self.iter.nth(self.n - 1)?;
        }
        self.iter.last()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let (lower, upper) = self.iter.size_hint();

        let lower = lower.saturating_sub(self.n);
        let upper = match upper {
            Some(x) => Some(x.saturating_sub(self.n)),
            None => None,
        };

        (lower, upper)
    }

    #[inline]
    fn try_fold<Acc, Fold, R>(&mut self, init: Acc, fold: Fold) -> R
    where
        Self: Sized,
        Fold: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        let n = self.n;
        self.n = 0;
        if n > 0 {
            // nth(n) skips n+1
            if self.iter.nth(n - 1).is_none() {
                return try { init };
            }
        }
        self.iter.try_fold(init, fold)
    }

    #[inline]
    fn fold<Acc, Fold>(mut self, init: Acc, fold: Fold) -> Acc
    where
        Fold: FnMut(Acc, Self::Item) -> Acc,
    {
        if self.n > 0 {
            // nth(n) skips n+1
            if self.iter.nth(self.n - 1).is_none() {
                return init;
            }
        }
        self.iter.fold(init, fold)
    }

    #[inline]
    #[rustc_inherit_overflow_checks]
    fn advance_by(&mut self, mut n: usize) -> Result<(), NonZero<usize>> {
        if self.n > 0 && n == 0 {
            // If we try to process our skips now, we might witness the end of the inner iterator,
            // but there's no valid `Err(k)` that we could return. This is especially a problem for
            // unfused iterators that might end up called again by `Chain`, for example, so it's
            // better that we do nothing at all.
            return Ok(());
        }

        let skip_inner = self.n;
        let skip_and_advance = skip_inner.saturating_add(n);

        let remainder = match self.iter.advance_by(skip_and_advance) {
            Ok(()) => 0,
            Err(n) => n.get(),
        };
        let advanced_inner = skip_and_advance - remainder;
        n -= advanced_inner.saturating_sub(skip_inner);
        self.n = self.n.saturating_sub(advanced_inner);

        // skip_and_advance may have saturated
        if unlikely(remainder == 0 && n > 0) {
            n = match self.iter.advance_by(n) {
                Ok(()) => 0,
                Err(n) => n.get(),
            }
        }

        NonZero::new(n).map_or(Ok(()), Err)
    }

    #[doc(hidden)]
    // Express the translated index bound without overflowing in the contract.
    #[requires(idx < self.iter.size_hint().0.saturating_sub(self.n))]
    #[cfg_attr(kani, kani::modifies(self))]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item
    where
        Self: TrustedRandomAccessNoCoerce,
    {
        // SAFETY: the caller must uphold the contract for
        // `Iterator::__iterator_get_unchecked`.
        //
        // Dropping the skipped prefix when index 0 is passed is safe
        // since
        // * the caller passing index 0 means that the inner iterator has more items than `self.n`
        // * TRA contract requires that get_unchecked will only be called once
        //   (unless elements are copyable)
        // * it does not conflict with in-place iteration since index 0 must be accessed
        //   before something is written into the storage used by the prefix
        unsafe {
            if Self::MAY_HAVE_SIDE_EFFECT && idx == 0 {
                #[safety::loop_invariant(
                    kani::index <= self.n
                        && on_entry(self.iter.kani_skip_token()).is_some_and(|entry| {
                            self.n < entry.remaining
                                && self.iter.kani_skip_valid(entry, kani::index)
                        })
                )]
                #[cfg_attr(kani, kani::loop_modifies(self.iter.kani_skip_effect_counter()))]
                for skipped_idx in 0..self.n {
                    drop(try_get_unchecked(&mut self.iter, skipped_idx));
                }
            }

            try_get_unchecked(&mut self.iter, idx + self.n)
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<I> ExactSizeIterator for Skip<I> where I: ExactSizeIterator {}

#[stable(feature = "double_ended_skip_iterator", since = "1.9.0")]
impl<I> DoubleEndedIterator for Skip<I>
where
    I: DoubleEndedIterator + ExactSizeIterator,
{
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.len() > 0 { self.iter.next_back() } else { None }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<I::Item> {
        let len = self.len();
        if n < len {
            self.iter.nth_back(n)
        } else {
            if len > 0 {
                // consume the original iterator
                self.iter.nth_back(len - 1);
            }
            None
        }
    }

    fn try_rfold<Acc, Fold, R>(&mut self, init: Acc, fold: Fold) -> R
    where
        Self: Sized,
        Fold: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        fn check<T, Acc, R: Try<Output = Acc>>(
            mut n: usize,
            mut fold: impl FnMut(Acc, T) -> R,
        ) -> impl FnMut(Acc, T) -> ControlFlow<R, Acc> {
            move |acc, x| {
                n -= 1;
                let r = fold(acc, x);
                if n == 0 { ControlFlow::Break(r) } else { ControlFlow::from_try(r) }
            }
        }

        let n = self.len();
        if n == 0 { try { init } } else { self.iter.try_rfold(init, check(n, fold)).into_try() }
    }

    impl_fold_via_try_fold! { rfold -> try_rfold }

    #[inline]
    fn advance_back_by(&mut self, n: usize) -> Result<(), NonZero<usize>> {
        let min = crate::cmp::min(self.len(), n);
        let rem = self.iter.advance_back_by(min);
        assert!(rem.is_ok(), "ExactSizeIterator contract violation");
        NonZero::new(n - min).map_or(Ok(()), Err)
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl<I> FusedIterator for Skip<I> where I: FusedIterator {}

#[unstable(issue = "none", feature = "trusted_fused")]
unsafe impl<I: TrustedFused> TrustedFused for Skip<I> {}

#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<I> SourceIter for Skip<I>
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
unsafe impl<I: InPlaceIterable> InPlaceIterable for Skip<I> {
    const EXPAND_BY: Option<NonZero<usize>> = I::EXPAND_BY;
    const MERGE_BY: Option<NonZero<usize>> = I::MERGE_BY;
}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<I> TrustedRandomAccess for Skip<I> where I: TrustedRandomAccess {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<I> TrustedRandomAccessNoCoerce for Skip<I>
where
    I: TrustedRandomAccessNoCoerce,
{
    const MAY_HAVE_SIDE_EFFECT: bool = I::MAY_HAVE_SIDE_EFFECT;
}

// SAFETY: This adapter is shortening. TrustedLen requires the upper bound to be calculated correctly.
// These requirements can only be satisfied when the upper bound of the inner iterator's upper
// bound is never `None`. I: TrustedRandomAccess happens to provide this guarantee while
// I: TrustedLen would not.
#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<I> TrustedLen for Skip<I> where I: Iterator + TrustedRandomAccess {}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    use super::*;
    use crate::iter::verify_common::{
        AlignedWord, AlignedZst, KaniIterInv, LargeElem, NoCoerceSliceIter, Padded,
        SideEffectSliceIter, SymbolicSlice, TrackedDrop, TrackedDropNoNiche,
    };
    use crate::iter::{Cloned, Iterator, Map};
    use crate::{ptr, slice};

    // Skip's Iterator impl sees only I: Iterator, so dispatch to the indexed input model.
    pub(super) trait KaniSkipIter {
        fn kani_skip_token(&self) -> Option<KaniIterToken>;
        fn kani_skip_valid(&self, entry: KaniIterToken, skipped: usize) -> bool;
        fn kani_skip_effect_counter(&self) -> *mut usize;
    }

    impl<I: Iterator> KaniSkipIter for I {
        default fn kani_skip_token(&self) -> Option<KaniIterToken> {
            None
        }

        default fn kani_skip_valid(&self, _: KaniIterToken, _: usize) -> bool {
            false
        }

        default fn kani_skip_effect_counter(&self) -> *mut usize {
            ptr::null_mut()
        }
    }

    impl<I: Iterator + TrustedRandomAccessNoCoerce> KaniSkipIter for I {
        fn kani_skip_token(&self) -> Option<KaniIterToken> {
            Some(self.kani_indexed_token())
        }

        fn kani_skip_valid(&self, entry: KaniIterToken, skipped: usize) -> bool {
            self.kani_indexed_valid(entry, skipped)
        }

        fn kani_skip_effect_counter(&self) -> *mut usize {
            self.kani_indexed_effects()
        }
    }

    fn cover_access(len: usize, n: usize, idx: usize) {
        kani::cover(n == 0 && idx == 0, "first element with no skipped prefix");
        kani::cover(n > 16 && idx == 0 && len > 100, "first element after a long skipped prefix");
        kani::cover(n > 0 && idx > 0, "nonzero index with a pending prefix");
        kani::cover(idx == len - n - 1, "last element");
    }

    macro_rules! check_skip {
        ($($name:ident: $ty:ty, $full_cover:literal;)*) => {
            $(
                #[kani::proof_for_contract(
                    <Skip<slice::Iter<'static, $ty>> as Iterator>::__iterator_get_unchecked
                )]
                fn $name() {
                    type Adapter<'a> = Skip<slice::Iter<'a, $ty>>;
                    let backing = SymbolicSlice::<$ty>::any_valid();
                    let slice = backing.as_slice();
                    let len = slice.len();
                    let n: usize = kani::any();

                    let mut iter: Adapter<'_> = slice.iter().skip(n);
                    let size = iter.size_hint();
                    let idx: usize = kani::any();
                    // SAFETY: The target contract bounds the index after the pending skip.
                    let value = unsafe {
                        <Adapter<'_> as Iterator>::__iterator_get_unchecked(&mut iter, idx)
                    };
                    assert!(ptr::eq(value, &slice[n + idx]));
                    assert_eq!(iter.n, n);
                    assert_eq!(iter.size_hint(), size);
                    if $full_cover {
                        cover_access(len, n, idx);
                    } else {
                        kani::cover(len > 100, "large slice");
                    }
                }
            )*
        };
    }

    check_skip! {
        check_skip_get_unchecked_unit: (), true;
        check_skip_get_unchecked_aligned_zst: AlignedZst, false;
        check_skip_get_unchecked_u8: u8, true;
        check_skip_get_unchecked_bool: bool, false;
        check_skip_get_unchecked_nonzero: NonZero<u8>, false;
        check_skip_get_unchecked_array3: [u8; 3], false;
        check_skip_get_unchecked_padded: Padded, false;
        check_skip_get_unchecked_aligned_word: AlignedWord, false;
        check_skip_get_unchecked_large: LargeElem, false;
        check_skip_get_unchecked_tracked_drop: TrackedDrop, false;
        check_skip_get_unchecked_tracked_drop_no_niche: TrackedDropNoNiche, false;
    }

    #[kani::proof_for_contract(
        <Skip<SideEffectSliceIter<'static, u8>> as Iterator>::__iterator_get_unchecked
    )]
    fn check_skip_get_unchecked_side_effect() {
        type Adapter<'a> = Skip<SideEffectSliceIter<'a, u8>>;
        let backing = SymbolicSlice::<u8>::any_valid();
        let slice = backing.as_slice();
        let len = slice.len();
        let n: usize = kani::any();

        let mut iter: Adapter<'_> = SideEffectSliceIter::new(slice).skip(n);
        let size = iter.size_hint();
        let idx: usize = kani::any();
        // SAFETY: The target contract bounds the index after the pending skip.
        let value = unsafe { <Adapter<'_> as Iterator>::__iterator_get_unchecked(&mut iter, idx) };
        assert!(ptr::eq(value, &slice[n + idx]));
        assert_eq!(iter.iter.kani_effect_count(), if idx == 0 { n + 1 } else { 1 });
        assert_eq!(iter.n, n);
        assert_eq!(iter.size_hint(), size);
        cover_access(len, n, idx);
    }

    #[kani::proof_for_contract(
        <Skip<Cloned<slice::Iter<'static, TrackedDrop>>> as Iterator>::__iterator_get_unchecked
    )]
    fn check_skip_get_unchecked_cloned_drop() {
        type Adapter<'a> = Skip<Cloned<slice::Iter<'a, TrackedDrop>>>;
        let (backing, obs, expected) = SymbolicSlice::<TrackedDrop>::any_with_observed();
        let slice = backing.as_slice();
        let len = slice.len();
        let n: usize = kani::any();

        let mut iter: Adapter<'_> = slice.iter().cloned().skip(n);
        let size = iter.size_hint();
        let idx: usize = kani::any();
        // SAFETY: The target contract bounds the index after the pending skip.
        let value = unsafe { <Adapter<'_> as Iterator>::__iterator_get_unchecked(&mut iter, idx) };
        assert!(value == slice[n + idx]);
        if n + idx == obs {
            assert_eq!(value, expected);
        }
        assert_eq!(iter.n, n);
        assert_eq!(iter.size_hint(), size);
        cover_access(len, n, idx);
    }

    #[kani::proof_for_contract(
        <Skip<Map<NoCoerceSliceIter<'static, u8>, for<'b> fn(&'b u8) -> u8>> as Iterator>
            ::__iterator_get_unchecked
    )]
    fn check_skip_get_unchecked_no_coerce_map() {
        type Adapter<'a> = Skip<Map<NoCoerceSliceIter<'a, u8>, for<'b> fn(&'b u8) -> u8>>;
        let (backing, obs, expected) = SymbolicSlice::<u8>::any_with_observed();
        let slice = backing.as_slice();
        let len = slice.len();
        let n: usize = kani::any();

        let source = NoCoerceSliceIter::new(slice);
        let mut iter: Adapter<'_> = source.map(u8::clone as for<'b> fn(&'b u8) -> u8).skip(n);
        let size = iter.size_hint();
        let idx: usize = kani::any();
        // SAFETY: The target contract bounds the index after the pending skip.
        let value = unsafe { <Adapter<'_> as Iterator>::__iterator_get_unchecked(&mut iter, idx) };
        assert_eq!(value, slice[n + idx]);
        if n + idx == obs {
            assert_eq!(value, expected);
        }
        assert_eq!(iter.n, n);
        assert_eq!(iter.size_hint(), size);
        cover_access(len, n, idx);
    }
}
