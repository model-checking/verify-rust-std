use safety::requires;

use crate::fmt;
use crate::iter::adapters::zip::try_get_unchecked;
use crate::iter::adapters::{SourceIter, TrustedRandomAccess, TrustedRandomAccessNoCoerce};
use crate::iter::{FusedIterator, InPlaceIterable, TrustedFused, TrustedLen};
#[cfg(kani)]
use crate::kani;
use crate::num::NonZero;
use crate::ops::Try;

/// An iterator that maps the values of `iter` with `f`.
///
/// This `struct` is created by the [`map`] method on [`Iterator`]. See its
/// documentation for more.
///
/// [`map`]: Iterator::map
/// [`Iterator`]: trait.Iterator.html
///
/// # Notes about side effects
///
/// The [`map`] iterator implements [`DoubleEndedIterator`], meaning that
/// you can also [`map`] backwards:
///
/// ```rust
/// let v: Vec<i32> = [1, 2, 3].into_iter().map(|x| x + 1).rev().collect();
///
/// assert_eq!(v, [4, 3, 2]);
/// ```
///
/// [`DoubleEndedIterator`]: trait.DoubleEndedIterator.html
///
/// But if your closure has state, iterating backwards may act in a way you do
/// not expect. Let's go through an example. First, in the forward direction:
///
/// ```rust
/// let mut c = 0;
///
/// for pair in ['a', 'b', 'c'].into_iter()
///                                .map(|letter| { c += 1; (letter, c) }) {
///     println!("{pair:?}");
/// }
/// ```
///
/// This will print `('a', 1), ('b', 2), ('c', 3)`.
///
/// Now consider this twist where we add a call to `rev`. This version will
/// print `('c', 1), ('b', 2), ('a', 3)`. Note that the letters are reversed,
/// but the values of the counter still go in order. This is because `map()` is
/// still being called lazily on each item, but we are popping items off the
/// back of the vector now, instead of shifting them from the front.
///
/// ```rust
/// let mut c = 0;
///
/// for pair in ['a', 'b', 'c'].into_iter()
///                                .map(|letter| { c += 1; (letter, c) })
///                                .rev() {
///     println!("{pair:?}");
/// }
/// ```
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[stable(feature = "rust1", since = "1.0.0")]
#[derive(Clone)]
pub struct Map<I, F> {
    // Used for `SplitWhitespace` and `SplitAsciiWhitespace` `as_str` methods
    pub(crate) iter: I,
    f: F,
}

/*@
pred<I, F> <iter::adapters::map::Map<I, F>>.own(t, s) = <I>.own(t, s.iter) &*& <F>.own(t, s.f);

lem iter::adapters::map::Map_drop<I, F>()
    req iter::adapters::map::Map_own::<I, F>(?t, ?s);
    ens <I>.own(t, s.iter) &*& <F>.own(t, s.f);
{
    open iter::adapters::map::Map_own::<I, F>(t, s);
}

lem iter::adapters::map::Map_own_mono<I0, F0, I1, F1>()
    req type_interp::<I0>() &*& type_interp::<F0>() &*& type_interp::<I1>() &*& type_interp::<F1>() &*& iter::adapters::map::Map_own::<I0, F0>(?t, ?v) &*& is_subtype_of::<I0, I1>() == true &*& is_subtype_of::<F0, F1>() == true;
    ens type_interp::<I0>() &*& type_interp::<F0>() &*& type_interp::<I1>() &*& type_interp::<F1>() &*& iter::adapters::map::Map_own::<I1, F1>(t, iter::adapters::map::Map::<I1, F1> { iter: upcast(v.iter), f: upcast(v.f) });
{
    open iter::adapters::map::Map_own::<I0, F0>(t, v);
    own_mono::<I0, I1>(t, v.iter);
    own_mono::<F0, F1>(t, v.f);
    close iter::adapters::map::Map_own::<I1, F1>(t, iter::adapters::map::Map::<I1, F1> { iter: upcast(v.iter), f: upcast(v.f) });
}

lem iter::adapters::map::Map_send<I, F>(t1: thread_id_t)
    req type_interp::<I>() &*& type_interp::<F>() &*& is_Send(typeid(iter::adapters::map::Map<I, F>)) == true &*& iter::adapters::map::Map_own::<I, F>(?t0, ?v);
    ens type_interp::<I>() &*& type_interp::<F>() &*& iter::adapters::map::Map_own::<I, F>(t1, v);
{
    open iter::adapters::map::Map_own::<I, F>(t0, v);
    Send::send::<I>(t0, t1, v.iter);
    Send::send::<F>(t0, t1, v.f);
    close iter::adapters::map::Map_own::<I, F>(t1, v);
}
@*/

impl<I, F> Map<I, F> {
    pub(in crate::iter) const fn new(iter: I, f: F) -> Map<I, F> {
        Map { iter, f }
    }

    pub(crate) fn into_inner(self) -> I {
        self.iter
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<I: fmt::Debug, F> fmt::Debug for Map<I, F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Map").field("iter", &self.iter).finish()
    }
}

fn map_fold<T, B, Acc>(
    mut f: impl FnMut(T) -> B,
    mut g: impl FnMut(Acc, B) -> Acc,
) -> impl FnMut(Acc, T) -> Acc {
    move |acc, elt| g(acc, f(elt))
}

fn map_try_fold<'a, T, B, Acc, R>(
    f: &'a mut impl FnMut(T) -> B,
    mut g: impl FnMut(Acc, B) -> R + 'a,
) -> impl FnMut(Acc, T) -> R + 'a {
    move |acc, elt| g(acc, f(elt))
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<B, I: Iterator, F> Iterator for Map<I, F>
where
    F: FnMut(I::Item) -> B,
{
    type Item = B;

    #[inline]
    fn next(&mut self) -> Option<B> {
        self.iter.next().map(&mut self.f)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.iter.size_hint()
    }

    #[inline]
    fn try_fold<Acc, G, R>(&mut self, init: Acc, g: G) -> R
    where
        Self: Sized,
        G: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        self.iter.try_fold(init, map_try_fold(&mut self.f, g))
    }

    #[inline]
    fn fold<Acc, G>(self, init: Acc, g: G) -> Acc
    where
        G: FnMut(Acc, Self::Item) -> Acc,
    {
        self.iter.fold(init, map_fold(self.f, g))
    }

    #[inline]
    #[requires(idx < self.iter.size_hint().0)]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> B
    where
        Self: TrustedRandomAccessNoCoerce,
    //@ req thread_token(?t) &*& *self |-> ?s0 &*& std::iter::tra_active::<I>(t, s0.iter, ?id, ?sz) &*& <F>.own(t, s0.f) &*& 0 <= idx &*& idx < sz &*& sz <= usize::MAX &*& iter::tra_slot::<I>(t, id, idx);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& std::iter::tra_active::<I>(t, s1.iter, id, sz) &*& <F>.own(t, s1.f) &*& <B>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?s1 &*& std::iter::tra_active::<I>(t, s1.iter, id, sz) &*& <F>.own(t, s1.f);
    {
        //@ open_points_to(self);
        // SAFETY: the caller must uphold the contract for
        // `Iterator::__iterator_get_unchecked`.
        let f = &mut self.f;
        let item = unsafe { try_get_unchecked(&mut self.iter, idx) };
        //@ std::marker::close_tuple_1_own::< <I as iter::Iterator>::Item>(t, std_tuple_1_::< <I as iter::Iterator>::Item> { 0: item });
        let res = f(item);
        //@ close_points_to(self);
        res
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<B, I: DoubleEndedIterator, F> DoubleEndedIterator for Map<I, F>
where
    F: FnMut(I::Item) -> B,
{
    #[inline]
    fn next_back(&mut self) -> Option<B> {
        self.iter.next_back().map(&mut self.f)
    }

    #[inline]
    fn try_rfold<Acc, G, R>(&mut self, init: Acc, g: G) -> R
    where
        Self: Sized,
        G: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        self.iter.try_rfold(init, map_try_fold(&mut self.f, g))
    }

    #[inline]
    fn rfold<Acc, G>(self, init: Acc, g: G) -> Acc
    where
        G: FnMut(Acc, Self::Item) -> Acc,
    {
        self.iter.rfold(init, map_fold(self.f, g))
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<B, I: ExactSizeIterator, F> ExactSizeIterator for Map<I, F>
where
    F: FnMut(I::Item) -> B,
{
    fn len(&self) -> usize {
        self.iter.len()
    }

    fn is_empty(&self) -> bool {
        self.iter.is_empty()
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl<B, I: FusedIterator, F> FusedIterator for Map<I, F> where F: FnMut(I::Item) -> B {}

#[unstable(issue = "none", feature = "trusted_fused")]
unsafe impl<I: TrustedFused, F> TrustedFused for Map<I, F> {}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<B, I, F> TrustedLen for Map<I, F>
where
    I: TrustedLen,
    F: FnMut(I::Item) -> B,
{
}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<I, F> TrustedRandomAccess for Map<I, F> where I: TrustedRandomAccess {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<I, F> TrustedRandomAccessNoCoerce for Map<I, F>
where
    I: TrustedRandomAccessNoCoerce,
{
    const MAY_HAVE_SIDE_EFFECT: bool = true;
}

#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<I, F> SourceIter for Map<I, F>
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
unsafe impl<I: InPlaceIterable, F> InPlaceIterable for Map<I, F> {
    const EXPAND_BY: Option<NonZero<usize>> = I::EXPAND_BY;
    const MERGE_BY: Option<NonZero<usize>> = I::MERGE_BY;
}
