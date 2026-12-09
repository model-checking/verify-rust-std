use core::iter::{FusedIterator, TrustedLen, TrustedRandomAccess, TrustedRandomAccessNoCoerce};
#[cfg(kani)]
use core::kani;
use core::num::NonZero;
use core::ops::Try;
use core::{fmt, mem, slice};

use safety::requires;

/// An iterator over the elements of a `VecDeque`.
///
/// This `struct` is created by the [`iter`] method on [`super::VecDeque`]. See its
/// documentation for more.
///
/// [`iter`]: super::VecDeque::iter
#[stable(feature = "rust1", since = "1.0.0")]
pub struct Iter<'a, T: 'a> {
    i1: slice::Iter<'a, T>,
    i2: slice::Iter<'a, T>,
}

/*@
pred<'a, T> <collections::vec_deque::iter::Iter<'a, T>>.own(t, v) =
    <std::slice::Iter<'a, T>>.own(t, v.i1) &*& <std::slice::Iter<'a, T>>.own(t, v.i2);

lem collections::vec_deque::iter::Iter_drop<'a, T>()
    req <collections::vec_deque::iter::Iter<'a, T>>.own(?_t, ?_v);
    ens <std::slice::Iter<'a, T>>.own(_t, _v.i1) &*& <std::slice::Iter<'a, T>>.own(_t, _v.i2);
{
    open <collections::vec_deque::iter::Iter<'a, T>>.own(_t, _v);
}

lem collections::vec_deque::iter::Iter_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(collections::vec_deque::iter::Iter<'a, T>)) == true &*&
        <collections::vec_deque::iter::Iter<'a, T>>.own(?t0, ?v);
    ens type_interp::<T>() &*& <collections::vec_deque::iter::Iter<'a, T>>.own(t1, v);
{
    open <collections::vec_deque::iter::Iter<'a, T>>.own(t0, v);
    // Auto-trait Send on struct Iter<'a, T> { i1: slice::Iter<'a, T>, i2: slice::Iter<'a, T> } implies slice::Iter<'a, T>: Send.
    assume(is_Send(typeid(std::slice::Iter<'a, T>)) == true);
    slice_iter_spec::slice_iter_send::<T, std::slice::Iter<'a, T>>(t0, t1, v.i1);
    slice_iter_spec::slice_iter_send::<T, std::slice::Iter<'a, T>>(t0, t1, v.i2);
    close <collections::vec_deque::iter::Iter<'a, T>>.own(t1, v);
}

lem collections::vec_deque::iter::Iter_own_mono<'a0, 'a1, T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*&
        <collections::vec_deque::iter::Iter<'a0, T0>>.own(?t, ?v) &*&
        lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*&
        <collections::vec_deque::iter::Iter<'a1, T1>>.own(t, collections::vec_deque::iter::Iter::<'a1, T1> { i1: upcast(v.i1), i2: upcast(v.i2) });
{
    open <collections::vec_deque::iter::Iter<'a0, T0>>.own(t, v);
    // Rust variance: slice::Iter<'a, T> is covariant in both 'a and T.
    assume(is_subtype_of::<std::slice::Iter<'a0, T0>, std::slice::Iter<'a1, T1>>() == true);
    slice_iter_spec::slice_iter_own_mono::<T0, T1, std::slice::Iter<'a0, T0>, std::slice::Iter<'a1, T1>>(t, v.i1);
    slice_iter_spec::slice_iter_own_mono::<T0, T1, std::slice::Iter<'a0, T0>, std::slice::Iter<'a1, T1>>(t, v.i2);
    close <collections::vec_deque::iter::Iter<'a1, T1>>.own(t, collections::vec_deque::iter::Iter::<'a1, T1> { i1: upcast(v.i1), i2: upcast(v.i2) });
}
@*/

impl<'a, T> Iter<'a, T> {
    pub(super) fn new(i1: slice::Iter<'a, T>, i2: slice::Iter<'a, T>) -> Self
    //@ req thread_token(?t) &*& <std::slice::Iter<'a, T>>.own(t, i1) &*& <std::slice::Iter<'a, T>>.own(t, i2);
    //@ ens thread_token(t) &*& <collections::vec_deque::iter::Iter<'a, T>>.own(t, result);
    {
        let res = Self { i1, i2 };
        //@ close <collections::vec_deque::iter::Iter<'a, T>>.own(t, res);
        res
    }

    /// Views the underlying data as a pair of subslices of the original data.
    ///
    /// The slices contain, in order, the contents of the deque not yet yielded
    /// by the iterator.
    ///
    /// This has the same lifetime as the original `VecDeque`, and so the
    /// iterator can continue to be used while this exists.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(vec_deque_iter_as_slices)]
    ///
    /// use std::collections::VecDeque;
    ///
    /// let mut deque = VecDeque::new();
    /// deque.push_back(0);
    /// deque.push_back(1);
    /// deque.push_back(2);
    /// deque.push_front(10);
    /// deque.push_front(9);
    /// deque.push_front(8);
    ///
    /// let mut iter = deque.iter();
    /// iter.next();
    /// iter.next_back();
    ///
    /// assert_eq!(iter.as_slices(), (&[9, 10][..], &[0, 1][..]));
    /// ```
    #[unstable(feature = "vec_deque_iter_as_slices", issue = "133253")]
    pub fn as_slices(&self) -> (&'a [T], &'a [T]) {
        (self.i1.as_slice(), self.i2.as_slice())
    }
}

#[stable(feature = "collection_debug", since = "1.17.0")]
impl<T: fmt::Debug> fmt::Debug for Iter<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Iter").field(&self.i1.as_slice()).field(&self.i2.as_slice()).finish()
    }
}

#[stable(feature = "default_iters_sequel", since = "1.82.0")]
impl<T> Default for Iter<'_, T> {
    /// Creates an empty `vec_deque::Iter`.
    ///
    /// ```
    /// # use std::collections::vec_deque;
    /// let iter: vec_deque::Iter<'_, u8> = Default::default();
    /// assert_eq!(iter.len(), 0);
    /// ```
    fn default() -> Self {
        Iter { i1: Default::default(), i2: Default::default() }
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "rust1", since = "1.0.0")]
impl<T> Clone for Iter<'_, T> {
    fn clone(&self) -> Self {
        Iter { i1: self.i1.clone(), i2: self.i2.clone() }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> Iterator for Iter<'a, T> {
    type Item = &'a T;

    #[inline]
    fn next(&mut self) -> Option<&'a T> {
        match self.i1.next() {
            Some(val) => Some(val),
            None => {
                // most of the time, the iterator will either always
                // call next(), or always call next_back(). By swapping
                // the iterators once the first one is empty, we ensure
                // that the first branch is taken as often as possible,
                // without sacrificing correctness, as i1 is empty anyways
                mem::swap(&mut self.i1, &mut self.i2);
                self.i1.next()
            }
        }
    }

    fn advance_by(&mut self, n: usize) -> Result<(), NonZero<usize>> {
        let remaining = self.i1.advance_by(n);
        match remaining {
            Ok(()) => Ok(()),
            Err(n) => {
                mem::swap(&mut self.i1, &mut self.i2);
                self.i1.advance_by(n.get())
            }
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let len = self.len();
        (len, Some(len))
    }

    fn fold<Acc, F>(self, accum: Acc, mut f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    {
        let accum = self.i1.fold(accum, &mut f);
        self.i2.fold(accum, &mut f)
    }

    fn try_fold<B, F, R>(&mut self, init: B, mut f: F) -> R
    where
        F: FnMut(B, Self::Item) -> R,
        R: Try<Output = B>,
    {
        let acc = self.i1.try_fold(init, &mut f)?;
        self.i2.try_fold(acc, &mut f)
    }

    #[inline]
    fn last(mut self) -> Option<&'a T> {
        self.next_back()
    }

    #[inline]
    #[requires(idx < self.len())]
    #[cfg_attr(kani, kani::modifies(self))]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item {
        // SAFETY: The TrustedRandomAccess contract requires that callers only pass an index
        // that is in bounds.
        unsafe {
            let i1_len = self.i1.len();
            if idx < i1_len {
                self.i1.__iterator_get_unchecked(idx)
            } else {
                self.i2.__iterator_get_unchecked(idx - i1_len)
            }
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> DoubleEndedIterator for Iter<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a T> {
        match self.i2.next_back() {
            Some(val) => Some(val),
            None => {
                // most of the time, the iterator will either always
                // call next(), or always call next_back(). By swapping
                // the iterators once the second one is empty, we ensure
                // that the first branch is taken as often as possible,
                // without sacrificing correctness, as i2 is empty anyways
                mem::swap(&mut self.i1, &mut self.i2);
                self.i2.next_back()
            }
        }
    }

    fn advance_back_by(&mut self, n: usize) -> Result<(), NonZero<usize>> {
        match self.i2.advance_back_by(n) {
            Ok(()) => Ok(()),
            Err(n) => {
                mem::swap(&mut self.i1, &mut self.i2);
                self.i2.advance_back_by(n.get())
            }
        }
    }

    fn rfold<Acc, F>(self, accum: Acc, mut f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    {
        let accum = self.i2.rfold(accum, &mut f);
        self.i1.rfold(accum, &mut f)
    }

    fn try_rfold<B, F, R>(&mut self, init: B, mut f: F) -> R
    where
        F: FnMut(B, Self::Item) -> R,
        R: Try<Output = B>,
    {
        let acc = self.i2.try_rfold(init, &mut f)?;
        self.i1.try_rfold(acc, &mut f)
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T> ExactSizeIterator for Iter<'_, T> {
    fn len(&self) -> usize {
        self.i1.len() + self.i2.len()
    }

    fn is_empty(&self) -> bool {
        self.i1.is_empty() && self.i2.is_empty()
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl<T> FusedIterator for Iter<'_, T> {}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for Iter<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<T> TrustedRandomAccess for Iter<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<T> TrustedRandomAccessNoCoerce for Iter<'_, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}
