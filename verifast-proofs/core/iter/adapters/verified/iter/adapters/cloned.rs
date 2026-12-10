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

/*@
pred<I> <iter::adapters::cloned::Cloned<I>>.own(t, s) = <I>.own(t, s.it);

lem iter::adapters::cloned::Cloned_drop<I>()
    req iter::adapters::cloned::Cloned_own::<I>(?t, ?s);
    ens <I>.own(t, s.it);
{
    open iter::adapters::cloned::Cloned_own::<I>(t, s);
}

lem iter::adapters::cloned::Cloned_own_mono<I0, I1>()
    req type_interp::<I0>() &*& type_interp::<I1>() &*& iter::adapters::cloned::Cloned_own::<I0>(?t, ?v) &*& is_subtype_of::<I0, I1>() == true;
    ens type_interp::<I0>() &*& type_interp::<I1>() &*& iter::adapters::cloned::Cloned_own::<I1>(t, iter::adapters::cloned::Cloned::<I1> { it: upcast(v.it) });
{
    open iter::adapters::cloned::Cloned_own::<I0>(t, v);
    own_mono::<I0, I1>(t, v.it);
    close iter::adapters::cloned::Cloned_own::<I1>(t, iter::adapters::cloned::Cloned::<I1> { it: upcast(v.it) });
}

lem iter::adapters::cloned::Cloned_send<I>(t1: thread_id_t)
    req type_interp::<I>() &*& is_Send(typeid(iter::adapters::cloned::Cloned<I>)) == true &*& iter::adapters::cloned::Cloned_own::<I>(?t0, ?v);
    ens type_interp::<I>() &*& iter::adapters::cloned::Cloned_own::<I>(t1, v);
{
    open iter::adapters::cloned::Cloned_own::<I>(t0, v);
    Send::send::<I>(t0, t1, v.it);
    close iter::adapters::cloned::Cloned_own::<I>(t1, v);
}
@*/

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
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> T
    where
        Self: TrustedRandomAccessNoCoerce,
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& std::iter::tra_active::<I>(t, s0.it, ?id, ?sz) &*& 0 <= idx &*& idx < sz &*& sz <= usize::MAX &*& iter::tra_slot::<I>(t, id, idx);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& std::iter::tra_active::<I>(t, s1.it, id, sz) &*& <T>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& std::iter::tra_active::<I>(t, s1.it, id, sz);
    {
        //@ open_points_to(self);
        // SAFETY: the caller must uphold the contract for
        // `Iterator::__iterator_get_unchecked`.
        let r = unsafe { try_get_unchecked(&mut self.it, idx) };
        //@ close_points_to(self);
        //@ std::marker::open_ref_own::<'a, T>(t, r);
        //@ let r_ref = precreate_ref(r);
        //@ produce_type_interp::<T>();
        //@ init_ref_share::<T>('a, t, r_ref);
        //@ leak type_interp::<T>();
        //@ open_frac_borrow('a, ref_initialized_(r_ref), qa/2);
        //@ open [?f]ref_initialized_::<T>(r_ref)();
        let r_rebor = unsafe { &*(r as *const T) };
        //@ close [f]ref_initialized_::<T>(r_ref)();
        //@ close_frac_borrow(f, ref_initialized_(r_ref));
        r_rebor.clone()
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
