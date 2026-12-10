use safety::requires;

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

/*@
pred<I> <iter::adapters::skip::Skip<I>>.own(t, s) = <I>.own(t, s.iter);

lem iter::adapters::skip::Skip_drop<I>()
    req iter::adapters::skip::Skip_own::<I>(?t, ?s);
    ens <I>.own(t, s.iter) &*& <usize>.own(t, s.n);
{
    open iter::adapters::skip::Skip_own::<I>(t, s);
    close usize_own(t, s.n);
}

lem iter::adapters::skip::Skip_own_mono<I0, I1>()
    req type_interp::<I0>() &*& type_interp::<I1>() &*& iter::adapters::skip::Skip_own::<I0>(?t, ?v) &*& is_subtype_of::<I0, I1>() == true;
    ens type_interp::<I0>() &*& type_interp::<I1>() &*& iter::adapters::skip::Skip_own::<I1>(t, iter::adapters::skip::Skip::<I1> { iter: upcast(v.iter), n: upcast(v.n) });
{
    open iter::adapters::skip::Skip_own::<I0>(t, v);
    own_mono::<I0, I1>(t, v.iter);
    close iter::adapters::skip::Skip_own::<I1>(t, iter::adapters::skip::Skip::<I1> { iter: upcast(v.iter), n: upcast(v.n) });
}

lem iter::adapters::skip::Skip_send<I>(t1: thread_id_t)
    req type_interp::<I>() &*& is_Send(typeid(iter::adapters::skip::Skip<I>)) == true &*& iter::adapters::skip::Skip_own::<I>(?t0, ?v);
    ens type_interp::<I>() &*& iter::adapters::skip::Skip_own::<I>(t1, v);
{
    open iter::adapters::skip::Skip_own::<I>(t0, v);
    Send::send::<I>(t0, t1, v.iter);
    close iter::adapters::skip::Skip_own::<I>(t1, v);
}
@*/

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
    #[requires(idx + self.n < self.iter.size_hint().0)]
    #[cfg_attr(kani, kani::modifies(self))]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item
    where
        Self: TrustedRandomAccessNoCoerce,
    //@ req thread_token(?t) &*& *self |-> ?s0 &*& std::iter::tra_active::<I>(t, s0.iter, ?id, ?sz) &*& 0 <= idx &*& idx + s0.n < sz &*& sz <= usize::MAX &*& iter::tra_slot::<I>(t, id, idx + s0.n) &*& if idx == 0 { iter::tra_slots::<I>(t, id, 0, s0.n) } else { true };
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& std::iter::tra_active::<I>(t, s1.iter, id, sz) &*& s1.n == s0.n &*& < <I as iter::Iterator>::Item>.own(t, result) &*& exists::<bool>(?prefix_consumed) &*& if idx == 0 && !prefix_consumed { iter::tra_slots::<I>(t, id, 0, s0.n) } else { true };
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?s1 &*& std::iter::tra_active::<I>(t, s1.iter, id, sz);
    {
        //@ open_points_to(self);
        //@ let prefix_consumed = false;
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
                let r = 0..self.n;
                let mut r_iter = std::iter::IntoIterator::into_iter(r);
                loop { // for skipped_idx in 0..self.n {
                    //@ inv r_iter |-> ?r_iter_ &*& 0 <= r_iter_.start &*& r_iter_.start <= r_iter_.end &*& r_iter_.end == s0.n &*& thread_token(t) &*& (*self).iter |-> ?it_cur &*& std::iter::tra_active::<I>(t, it_cur, id, sz) &*& (*self).n |-> s0.n &*& iter::tra_slots::<I>(t, id, r_iter_.start, s0.n);
                    let r_iter_ref = &mut r_iter;
                    match std::iter::Iterator::next(r_iter_ref) {
                        None => {
                            //@ open iter::tra_slots::<I>(t, id, r_iter_.start, s0.n);
                            break;
                        }
                        Some(skipped_idx) => {
                            //@ open iter::tra_slots::<I>(t, id, skipped_idx, s0.n);
                            drop(try_get_unchecked(&mut self.iter, skipped_idx));
                        }
                    }
                }
                //@ prefix_consumed = true;
            }

            let res = try_get_unchecked(&mut self.iter, idx + self.n);
            //@ close_points_to(self);
            //@ close exists::<bool>(prefix_consumed);
            res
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
