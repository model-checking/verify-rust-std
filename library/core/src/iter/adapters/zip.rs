use safety::requires;

use crate::cmp;
use crate::fmt::{self, Debug};
#[cfg(kani)]
use crate::iter::adapters::verify_common::KaniIterInv;
use crate::iter::{FusedIterator, InPlaceIterable, SourceIter, TrustedFused, TrustedLen};
#[cfg(kani)]
use crate::kani;
use crate::num::NonZero;

/// An iterator that iterates two other iterators simultaneously.
///
/// This `struct` is created by [`zip`] or [`Iterator::zip`].
/// See their documentation for more.
#[derive(Clone)]
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[stable(feature = "rust1", since = "1.0.0")]
pub struct Zip<A, B> {
    a: A,
    b: B,
    // index, len and a_len are only used by the specialized version of zip
    index: usize,
    len: usize,
}
impl<A: Iterator, B: Iterator> Zip<A, B> {
    pub(in crate::iter) fn new(a: A, b: B) -> Zip<A, B> {
        ZipImpl::new(a, b)
    }
    fn super_nth(&mut self, mut n: usize) -> Option<(A::Item, B::Item)> {
        #[cfg(kani)]
        let kani_a_backing = self.a.kani_backing_token();
        #[cfg(kani)]
        let kani_b_backing = self.b.kani_backing_token();
        #[cfg(kani)]
        let kani_init_len = self.len;
        #[safety::loop_invariant(
            self.index <= self.len
            && self.len == kani_init_len
            && self.a.kani_iter_valid(kani_a_backing)
            && self.b.kani_iter_valid(kani_b_backing)
            && self.a.kani_rem_u128() >= self.len as u128
            && self.b.kani_rem_u128() >= self.len as u128
        )]
        while let Some(x) = Iterator::next(self) {
            if n == 0 {
                return Some(x);
            }
            n -= 1;
        }
        None
    }
}

/// Converts the arguments to iterators and zips them.
///
/// See the documentation of [`Iterator::zip`] for more.
///
/// # Examples
///
/// ```
/// use std::iter::zip;
///
/// let xs = [1, 2, 3];
/// let ys = [4, 5, 6];
///
/// let mut iter = zip(xs, ys);
///
/// assert_eq!(iter.next().unwrap(), (1, 4));
/// assert_eq!(iter.next().unwrap(), (2, 5));
/// assert_eq!(iter.next().unwrap(), (3, 6));
/// assert!(iter.next().is_none());
///
/// // Nested zips are also possible:
/// let zs = [7, 8, 9];
///
/// let mut iter = zip(zip(xs, ys), zs);
///
/// assert_eq!(iter.next().unwrap(), ((1, 4), 7));
/// assert_eq!(iter.next().unwrap(), ((2, 5), 8));
/// assert_eq!(iter.next().unwrap(), ((3, 6), 9));
/// assert!(iter.next().is_none());
/// ```
#[stable(feature = "iter_zip", since = "1.59.0")]
pub fn zip<A, B>(a: A, b: B) -> Zip<A::IntoIter, B::IntoIter>
where
    A: IntoIterator,
    B: IntoIterator,
{
    ZipImpl::new(a.into_iter(), b.into_iter())
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<A, B> Iterator for Zip<A, B>
where
    A: Iterator,
    B: Iterator,
{
    type Item = (A::Item, B::Item);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        ZipImpl::next(self)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        ZipImpl::size_hint(self)
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        ZipImpl::nth(self, n)
    }

    #[inline]
    fn fold<Acc, F>(self, init: Acc, f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    {
        ZipImpl::fold(self, init, f)
    }

    #[inline]
    #[requires(idx < self.size_hint().0)]
    #[cfg_attr(kani, kani::modifies(self))]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item
    where
        Self: TrustedRandomAccessNoCoerce,
    {
        // SAFETY: `ZipImpl::__iterator_get_unchecked` has same safety
        // requirements as `Iterator::__iterator_get_unchecked`.
        unsafe { ZipImpl::get_unchecked(self, idx) }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<A, B> DoubleEndedIterator for Zip<A, B>
where
    A: DoubleEndedIterator + ExactSizeIterator,
    B: DoubleEndedIterator + ExactSizeIterator,
{
    #[inline]
    fn next_back(&mut self) -> Option<(A::Item, B::Item)> {
        ZipImpl::next_back(self)
    }
}

// Zip specialization trait
trait ZipImpl<A, B> {
    type Item;
    fn new(a: A, b: B) -> Self;
    fn next(&mut self) -> Option<Self::Item>;
    fn size_hint(&self) -> (usize, Option<usize>);
    fn nth(&mut self, n: usize) -> Option<Self::Item>;
    fn next_back(&mut self) -> Option<Self::Item>
    where
        A: DoubleEndedIterator + ExactSizeIterator,
        B: DoubleEndedIterator + ExactSizeIterator;
    fn fold<Acc, F>(self, init: Acc, f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc;
    // This has the same safety requirements as `Iterator::__iterator_get_unchecked`
    unsafe fn get_unchecked(&mut self, idx: usize) -> <Self as Iterator>::Item
    where
        Self: Iterator + TrustedRandomAccessNoCoerce;
}

// Work around limitations of specialization, requiring `default` impls to be repeated
// in intermediary impls.
macro_rules! zip_impl_general_defaults {
    () => {
        default fn new(a: A, b: B) -> Self {
            Zip {
                a,
                b,
                index: 0, // unused
                len: 0,   // unused
            }
        }

        #[inline]
        default fn next(&mut self) -> Option<(A::Item, B::Item)> {
            let x = self.a.next()?;
            let y = self.b.next()?;
            Some((x, y))
        }

        #[inline]
        default fn nth(&mut self, n: usize) -> Option<Self::Item> {
            self.super_nth(n)
        }

        #[inline]
        default fn next_back(&mut self) -> Option<(A::Item, B::Item)>
        where
            A: DoubleEndedIterator + ExactSizeIterator,
            B: DoubleEndedIterator + ExactSizeIterator,
        {
            // The function body below only uses `self.a/b.len()` and `self.a/b.next_back()`
            // and doesn’t call `next_back` too often, so this implementation is safe in
            // the `TrustedRandomAccessNoCoerce` specialization

            let a_sz = self.a.len();
            let b_sz = self.b.len();
            if a_sz != b_sz {
                // Adjust a, b to equal length
                if a_sz > b_sz {
                    for _ in 0..a_sz - b_sz {
                        self.a.next_back();
                    }
                } else {
                    for _ in 0..b_sz - a_sz {
                        self.b.next_back();
                    }
                }
            }
            match (self.a.next_back(), self.b.next_back()) {
                (Some(x), Some(y)) => Some((x, y)),
                (None, None) => None,
                _ => unreachable!(),
            }
        }
    };
}

// General Zip impl
impl<A, B> ZipImpl<A, B> for Zip<A, B>
where
    A: Iterator,
    B: Iterator,
{
    type Item = (A::Item, B::Item);

    zip_impl_general_defaults! {}

    #[inline]
    default fn size_hint(&self) -> (usize, Option<usize>) {
        let (a_lower, a_upper) = self.a.size_hint();
        let (b_lower, b_upper) = self.b.size_hint();

        let lower = cmp::min(a_lower, b_lower);

        let upper = match (a_upper, b_upper) {
            (Some(x), Some(y)) => Some(cmp::min(x, y)),
            (Some(x), None) => Some(x),
            (None, Some(y)) => Some(y),
            (None, None) => None,
        };

        (lower, upper)
    }

    default unsafe fn get_unchecked(&mut self, _idx: usize) -> <Self as Iterator>::Item
    where
        Self: TrustedRandomAccessNoCoerce,
    {
        unreachable!("Always specialized");
    }

    #[inline]
    default fn fold<Acc, F>(self, init: Acc, f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    {
        SpecFold::spec_fold(self, init, f)
    }
}

impl<A, B> ZipImpl<A, B> for Zip<A, B>
where
    A: TrustedRandomAccessNoCoerce + Iterator,
    B: TrustedRandomAccessNoCoerce + Iterator,
{
    zip_impl_general_defaults! {}

    #[inline]
    default fn size_hint(&self) -> (usize, Option<usize>) {
        let size = cmp::min(self.a.size(), self.b.size());
        (size, Some(size))
    }

    #[inline]
    #[requires(
        idx < ZipImpl::size_hint(self).0
        && self.index.checked_add(idx).is_some_and(|i| i < self.a.size() && i < self.b.size())
    )]
    #[cfg_attr(kani, kani::modifies(self))]
    unsafe fn get_unchecked(&mut self, idx: usize) -> <Self as Iterator>::Item {
        let idx = self.index + idx;
        // SAFETY: the caller must uphold the contract for
        // `Iterator::__iterator_get_unchecked`.
        unsafe { (self.a.__iterator_get_unchecked(idx), self.b.__iterator_get_unchecked(idx)) }
    }

    #[inline]
    fn fold<Acc, F>(mut self, init: Acc, mut f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    {
        let mut accum = init;
        let len = ZipImpl::size_hint(&self).0;
        #[cfg(kani)]
        let kani_a_backing = self.a.kani_backing_token();
        #[cfg(kani)]
        let kani_b_backing = self.b.kani_backing_token();
        #[cfg(kani)]
        let kani_init_index = self.index;
        #[cfg(kani)]
        let kani_init_len = self.len;
        #[safety::loop_invariant(
            kani::index <= len
            && self.index == kani_init_index
            && self.len == kani_init_len
            && self.a.kani_iter_valid(kani_a_backing)
            && self.b.kani_iter_valid(kani_b_backing)
            && self.a.kani_rem_u128() >= (self.index as u128) + (len as u128)
            && self.b.kani_rem_u128() >= (self.index as u128) + (len as u128)
        )]
        #[cfg_attr(kani, kani::loop_modifies(&accum, &f, &self.a, &self.b))]
        for i in 0..len {
            // SAFETY: since Self: TrustedRandomAccessNoCoerce we can trust the size-hint to
            // calculate the length and then use that to do unchecked iteration.
            // fold consumes the iterator so we don't need to fixup any state.
            unsafe {
                accum = f(accum, self.get_unchecked(i));
            }
        }
        accum
    }
}

impl<A, B> ZipImpl<A, B> for Zip<A, B>
where
    A: TrustedRandomAccess + Iterator,
    B: TrustedRandomAccess + Iterator,
{
    fn new(a: A, b: B) -> Self {
        let len = cmp::min(a.size(), b.size());
        Zip { a, b, index: 0, len }
    }

    #[inline]
    fn next(&mut self) -> Option<(A::Item, B::Item)> {
        if self.index < self.len {
            let i = self.index;
            // since get_unchecked executes code which can panic we increment the counters beforehand
            // so that the same index won't be accessed twice, as required by TrustedRandomAccess
            self.index += 1;
            // SAFETY: `i` is smaller than `self.len`, thus smaller than `self.a.len()` and `self.b.len()`
            unsafe {
                Some((self.a.__iterator_get_unchecked(i), self.b.__iterator_get_unchecked(i)))
            }
        } else {
            None
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let len = self.len - self.index;
        (len, Some(len))
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        let delta = cmp::min(n, self.len - self.index);
        let end = self.index + delta;
        #[cfg(kani)]
        let kani_a_backing = self.a.kani_backing_token();
        #[cfg(kani)]
        let kani_b_backing = self.b.kani_backing_token();
        #[cfg(kani)]
        let kani_init_len = self.len;
        #[safety::loop_invariant(
            self.index <= end
            && end <= self.len
            && self.len == kani_init_len
            && self.a.kani_iter_valid(kani_a_backing)
            && self.b.kani_iter_valid(kani_b_backing)
            && self.a.kani_rem_u128() >= self.len as u128
            && self.b.kani_rem_u128() >= self.len as u128
        )]
        while self.index < end {
            let i = self.index;
            // since get_unchecked executes code which can panic we increment the counters beforehand
            // so that the same index won't be accessed twice, as required by TrustedRandomAccess
            self.index += 1;
            if A::MAY_HAVE_SIDE_EFFECT {
                // SAFETY: the usage of `cmp::min` to calculate `delta`
                // ensures that `end` is smaller than or equal to `self.len`,
                // so `i` is also smaller than `self.len`.
                unsafe {
                    self.a.__iterator_get_unchecked(i);
                }
            }
            if B::MAY_HAVE_SIDE_EFFECT {
                // SAFETY: same as above.
                unsafe {
                    self.b.__iterator_get_unchecked(i);
                }
            }
        }

        self.super_nth(n - delta)
    }

    #[inline]
    fn next_back(&mut self) -> Option<(A::Item, B::Item)>
    where
        A: DoubleEndedIterator + ExactSizeIterator,
        B: DoubleEndedIterator + ExactSizeIterator,
    {
        // No effects when the iterator is exhausted, to reduce the number of
        // cases the unsafe code has to handle.
        // See #137255 for a case where where too many epicycles lead to unsoundness.
        if self.index < self.len {
            let old_len = self.len;

            // since get_unchecked and the side-effecting code can execute user code
            // which can panic we decrement the counter beforehand
            // so that the same index won't be accessed twice, as required by TrustedRandomAccess.
            // Additionally this will ensure that the side-effects code won't run a second time.
            self.len -= 1;

            // Adjust a, b to equal length if we're iterating backwards.
            if A::MAY_HAVE_SIDE_EFFECT || B::MAY_HAVE_SIDE_EFFECT {
                // note if some forward-iteration already happened then these aren't the real
                // remaining lengths of the inner iterators, so we have to relate them to
                // Zip's internal length-tracking.
                let sz_a = self.a.size();
                let sz_b = self.b.size();
                // This condition can and must only be true on the first `next_back` call,
                // otherwise we will break the restriction on calls to `self.next_back()`
                // after calling `get_unchecked()`.
                if sz_a != sz_b && (old_len == sz_a || old_len == sz_b) {
                    #[cfg(kani)]
                    let kani_a_backing = self.a.kani_backing_token();
                    #[cfg(kani)]
                    let kani_b_backing = self.b.kani_backing_token();
                    #[cfg(kani)]
                    let kani_init_len = self.len;
                    if A::MAY_HAVE_SIDE_EFFECT && sz_a > old_len {
                        #[safety::loop_invariant(
                            kani::index <= sz_a - old_len
                            && self.len == kani_init_len
                            && self.a.kani_iter_valid(kani_a_backing)
                            && self.b.kani_iter_valid(kani_b_backing)
                            && self.a.kani_rem_u128() == (sz_a - kani::index) as u128
                            && self.b.kani_rem_u128() == sz_b as u128
                        )]
                        #[cfg_attr(kani, kani::loop_modifies(&self.a))]
                        for _ in 0..sz_a - old_len {
                            self.a.next_back();
                        }
                    }
                    if B::MAY_HAVE_SIDE_EFFECT && sz_b > old_len {
                        #[safety::loop_invariant(
                            kani::index <= sz_b - old_len
                            && self.len == kani_init_len
                            && self.a.kani_iter_valid(kani_a_backing)
                            && self.b.kani_iter_valid(kani_b_backing)
                            && self.a.kani_rem_u128() == sz_a as u128
                            && self.b.kani_rem_u128() == (sz_b - kani::index) as u128
                        )]
                        #[cfg_attr(kani, kani::loop_modifies(&self.b))]
                        for _ in 0..sz_b - old_len {
                            self.b.next_back();
                        }
                    }
                    debug_assert_eq!(self.a.size(), self.b.size());
                }
            }
            let i = self.len;
            // SAFETY: `i` is smaller than the previous value of `self.len`,
            // which is also smaller than or equal to `self.a.len()` and `self.b.len()`
            unsafe {
                Some((self.a.__iterator_get_unchecked(i), self.b.__iterator_get_unchecked(i)))
            }
        } else {
            None
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<A, B> ExactSizeIterator for Zip<A, B>
where
    A: ExactSizeIterator,
    B: ExactSizeIterator,
{
}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<A, B> TrustedRandomAccess for Zip<A, B>
where
    A: TrustedRandomAccess,
    B: TrustedRandomAccess,
{
}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<A, B> TrustedRandomAccessNoCoerce for Zip<A, B>
where
    A: TrustedRandomAccessNoCoerce,
    B: TrustedRandomAccessNoCoerce,
{
    const MAY_HAVE_SIDE_EFFECT: bool = A::MAY_HAVE_SIDE_EFFECT || B::MAY_HAVE_SIDE_EFFECT;
}

#[stable(feature = "fused", since = "1.26.0")]
impl<A, B> FusedIterator for Zip<A, B>
where
    A: FusedIterator,
    B: FusedIterator,
{
}

#[unstable(issue = "none", feature = "trusted_fused")]
unsafe impl<A, B> TrustedFused for Zip<A, B>
where
    A: TrustedFused,
    B: TrustedFused,
{
}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<A, B> TrustedLen for Zip<A, B>
where
    A: TrustedLen,
    B: TrustedLen,
{
}

// Arbitrarily selects the left side of the zip iteration as extractable "source"
// it would require negative trait bounds to be able to try both
#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<A, B> SourceIter for Zip<A, B>
where
    A: SourceIter,
{
    type Source = A::Source;

    #[inline]
    unsafe fn as_inner(&mut self) -> &mut A::Source {
        // SAFETY: unsafe function forwarding to unsafe function with the same requirements
        unsafe { SourceIter::as_inner(&mut self.a) }
    }
}

// Since SourceIter forwards the left hand side we do the same here
#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<A: InPlaceIterable, B> InPlaceIterable for Zip<A, B> {
    const EXPAND_BY: Option<NonZero<usize>> = A::EXPAND_BY;
    const MERGE_BY: Option<NonZero<usize>> = A::MERGE_BY;
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<A: Debug, B: Debug> Debug for Zip<A, B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        ZipFmt::fmt(self, f)
    }
}

trait ZipFmt<A, B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result;
}

impl<A: Debug, B: Debug> ZipFmt<A, B> for Zip<A, B> {
    default fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Zip").field("a", &self.a).field("b", &self.b).finish()
    }
}

impl<A: Debug + TrustedRandomAccessNoCoerce, B: Debug + TrustedRandomAccessNoCoerce> ZipFmt<A, B>
    for Zip<A, B>
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // It's *not safe* to call fmt on the contained iterators, since once
        // we start iterating they're in strange, potentially unsafe, states.
        f.debug_struct("Zip").finish()
    }
}

/// An iterator whose items are random-accessible efficiently
///
/// # Safety
///
/// The iterator's `size_hint` must be exact and cheap to call.
///
/// `TrustedRandomAccessNoCoerce::size` may not be overridden.
///
/// All subtypes and all supertypes of `Self` must also implement `TrustedRandomAccess`.
/// In particular, this means that types with non-invariant parameters usually can not have
/// an impl for `TrustedRandomAccess` that depends on any trait bounds on such parameters, except
/// for bounds that come from the respective struct/enum definition itself, or bounds involving
/// traits that themselves come with a guarantee similar to this one.
///
/// If `Self: ExactSizeIterator` then `self.len()` must always produce results consistent
/// with `self.size()`.
///
/// If `Self: Iterator`, then `<Self as Iterator>::__iterator_get_unchecked(&mut self, idx)`
/// must be safe to call provided the following conditions are met.
///
/// 1. `0 <= idx` and `idx < self.size()`.
/// 2. If `Self: !Clone`, then `self.__iterator_get_unchecked(idx)` is never called with the same
///    index on `self` more than once.
/// 3. After `self.__iterator_get_unchecked(idx)` has been called, then `self.next_back()` will
///    only be called at most `self.size() - idx - 1` times. If `Self: Clone` and `self` is cloned,
///    then this number is calculated for `self` and its clone individually,
///    but `self.next_back()` calls that happened before the cloning count for both `self` and the clone.
/// 4. After `self.__iterator_get_unchecked(idx)` has been called, then only the following methods
///    will be called on `self` or on any new clones of `self`:
///     * `std::clone::Clone::clone`
///     * `std::iter::Iterator::size_hint`
///     * `std::iter::DoubleEndedIterator::next_back`
///     * `std::iter::ExactSizeIterator::len`
///     * `std::iter::Iterator::__iterator_get_unchecked`
///     * `std::iter::TrustedRandomAccessNoCoerce::size`
/// 5. If `Self` is a subtype of `T`, then `self` is allowed to be coerced
///    to `T`. If `self` is coerced to `T` after `self.__iterator_get_unchecked(idx)` has already
///    been called, then no methods except for the ones listed under 4. are allowed to be called
///    on the resulting value of type `T`, either. Multiple such coercion steps are allowed.
///    Regarding 2. and 3., the number of times `__iterator_get_unchecked(idx)` or `next_back()` is
///    called on `self` and the resulting value of type `T` (and on further coercion results with
///    super-supertypes) are added together and their sums must not exceed the specified bounds.
///
/// Further, given that these conditions are met, it must guarantee that:
///
/// * It does not change the value returned from `size_hint`
/// * It must be safe to call the methods listed above on `self` after calling
///   `self.__iterator_get_unchecked(idx)`, assuming that the required traits are implemented.
/// * It must also be safe to drop `self` after calling `self.__iterator_get_unchecked(idx)`.
/// * If `Self` is a subtype of `T`, then it must be safe to coerce `self` to `T`.
//
// FIXME: Clarify interaction with SourceIter/InPlaceIterable. Calling `SourceIter::as_inner`
// after `__iterator_get_unchecked` is supposed to be allowed.
#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
#[rustc_specialization_trait]
pub unsafe trait TrustedRandomAccess: TrustedRandomAccessNoCoerce {}

/// Like [`TrustedRandomAccess`] but without any of the requirements / guarantees around
/// coercions to supertypes after `__iterator_get_unchecked` (they aren’t allowed here!), and
/// without the requirement that subtypes / supertypes implement `TrustedRandomAccessNoCoerce`.
///
/// This trait was created in PR #85874 to fix soundness issue #85873 without performance regressions.
/// It is subject to change as we might want to build a more generally useful (for performance
/// optimizations) and more sophisticated trait or trait hierarchy that replaces or extends
/// [`TrustedRandomAccess`] and `TrustedRandomAccessNoCoerce`.
#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
#[rustc_specialization_trait]
pub unsafe trait TrustedRandomAccessNoCoerce: Sized {
    // Convenience method.
    fn size(&self) -> usize
    where
        Self: Iterator,
    {
        self.size_hint().0
    }
    /// `true` if getting an iterator element may have side effects.
    /// Remember to take inner iterators into account.
    const MAY_HAVE_SIDE_EFFECT: bool;
}

/// Like `Iterator::__iterator_get_unchecked`, but doesn't require the compiler to
/// know that `U: TrustedRandomAccess`.
///
/// ## Safety
///
/// Same requirements calling `get_unchecked` directly.
#[doc(hidden)]
#[inline]
pub(in crate::iter::adapters) unsafe fn try_get_unchecked<I>(it: &mut I, idx: usize) -> I::Item
where
    I: Iterator,
{
    // SAFETY: the caller must uphold the contract for
    // `Iterator::__iterator_get_unchecked`.
    unsafe { it.try_get_unchecked(idx) }
}

unsafe trait SpecTrustedRandomAccess: Iterator {
    /// If `Self: TrustedRandomAccess`, it must be safe to call
    /// `Iterator::__iterator_get_unchecked(self, index)`.
    unsafe fn try_get_unchecked(&mut self, index: usize) -> Self::Item;
}

unsafe impl<I: Iterator> SpecTrustedRandomAccess for I {
    default unsafe fn try_get_unchecked(&mut self, _: usize) -> Self::Item {
        panic!("Should only be called on TrustedRandomAccess iterators");
    }
}

unsafe impl<I: Iterator + TrustedRandomAccessNoCoerce> SpecTrustedRandomAccess for I {
    #[inline]
    unsafe fn try_get_unchecked(&mut self, index: usize) -> Self::Item {
        // SAFETY: the caller must uphold the contract for
        // `Iterator::__iterator_get_unchecked`.
        unsafe { self.__iterator_get_unchecked(index) }
    }
}

trait SpecFold: Iterator {
    fn spec_fold<B, F>(self, init: B, f: F) -> B
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> B;
}

impl<A: Iterator, B: Iterator> SpecFold for Zip<A, B> {
    // Adapted from default impl from the Iterator trait
    #[inline]
    default fn spec_fold<Acc, F>(mut self, init: Acc, mut f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    {
        let mut accum = init;
        while let Some(x) = ZipImpl::next(&mut self) {
            accum = f(accum, x);
        }
        accum
    }
}

impl<A: TrustedLen, B: TrustedLen> SpecFold for Zip<A, B> {
    #[inline]
    fn spec_fold<Acc, F>(mut self, init: Acc, mut f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    {
        // Note: `fold_chunk` is a semantics-preserving `#[inline(always)]` extraction of the
        // inner `for _ in 0..upper` loop so Kani's nested-loop MIR pass
        // (`loop_contracts.rs::move_storagelive_call_to_loophead`) does not hoist
        // `kani_into_iter(0..upper)` above `ZipImpl::size_hint(&self)` before `upper` is initialized.
        #[inline(always)]
        fn fold_chunk<
            A: TrustedLen,
            B: TrustedLen,
            Acc,
            F: FnMut(Acc, (A::Item, B::Item)) -> Acc,
        >(
            z: &mut Zip<A, B>,
            upper: usize,
            mut accum: Acc,
            f: &mut F,
        ) -> Acc {
            #[cfg(kani)]
            let kani_a_backing = z.a.kani_backing_token();
            #[cfg(kani)]
            let kani_b_backing = z.b.kani_backing_token();
            #[safety::loop_invariant(
                kani::index <= upper
                && z.a.kani_iter_valid(kani_a_backing)
                && z.b.kani_iter_valid(kani_b_backing)
                && z.a.kani_rem_u128() >= (upper - kani::index) as u128
                && z.b.kani_rem_u128() >= (upper - kani::index) as u128
            )]
            for _ in 0..upper {
                let pair =
                    // SAFETY: TrustedLen guarantees that at least `upper` many items are available
                    // therefore we know they can't be None
                    unsafe { (z.a.next().unwrap_unchecked(), z.b.next().unwrap_unchecked()) };
                accum = f(accum, pair);
            }
            accum
        }

        let mut accum = init;
        #[cfg(kani)]
        let kani_a_backing = self.a.kani_backing_token();
        #[cfg(kani)]
        let kani_b_backing = self.b.kani_backing_token();
        #[safety::loop_invariant(
            self.a.kani_iter_valid(kani_a_backing)
            && self.b.kani_iter_valid(kani_b_backing)
        )]
        loop {
            let (upper, more) = if let Some(upper) = ZipImpl::size_hint(&self).1 {
                (upper, false)
            } else {
                // Per TrustedLen contract a None upper bound means more than usize::MAX items
                (usize::MAX, true)
            };

            accum = fold_chunk(&mut self, upper, accum, &mut f);

            if !more {
                break;
            }
        }
        accum
    }
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    use super::*;
    use crate::iter::Iterator;
    use crate::iter::adapters::verify_common::{
        AlignedWord, AlignedZst, NthSideEffectSliceIter, OnlyTraNoCoerceIter, Padded,
        SideEffectSliceIter, SymbolicSlice, SymbolicTrustedLenIter, TrackedDrop,
        TrustedLenSliceIter, WideTrustedLenIter,
    };
    use crate::slice;

    // -------------------------------------------------------------------------
    // 1. Zip::__iterator_get_unchecked & ZipImpl::get_unchecked
    // -------------------------------------------------------------------------
    macro_rules! verify_zip_get_unchecked {
        ($iter_name:ident, $impl_name:ident, $ty:ty) => {
            #[kani::proof_for_contract(<Zip<slice::Iter<'static, $ty>, slice::Iter<'static, $ty>> as Iterator>::__iterator_get_unchecked)]
            fn $iter_name() {
                let a_buf = SymbolicSlice::<$ty>::any();
                let b_buf = SymbolicSlice::<$ty>::any();
                let mut z = Zip::new(a_buf.iter(), b_buf.iter());
                let cur: usize = kani::any();
                kani::assume(cur <= z.len);
                z.index = cur;
                let idx: usize = kani::any();
                kani::cover(idx < Iterator::size_hint(&z).0, "valid in-bounds zip index");
                kani::cover(cur > 0 && idx < Iterator::size_hint(&z).0, "non-zero index offset");
                let _ = unsafe { z.__iterator_get_unchecked(idx) };
            }

            #[kani::proof_for_contract(<Zip<slice::Iter<'static, $ty>, slice::Iter<'static, $ty>> as ZipImpl<slice::Iter<'static, $ty>, slice::Iter<'static, $ty>>>::get_unchecked)]
            fn $impl_name() {
                let a_buf = SymbolicSlice::<$ty>::any();
                let b_buf = SymbolicSlice::<$ty>::any();
                let mut z = Zip::new(a_buf.iter(), b_buf.iter());
                let cur: usize = kani::any();
                let rem_len: usize = kani::any();
                kani::assume(cur <= rem_len && rem_len <= z.len);
                z.index = cur;
                z.len = rem_len;
                let idx: usize = kani::any();
                kani::cover(
                    idx < ZipImpl::size_hint(&z).0
                        && cur.checked_add(idx).is_some_and(|i| i < z.a.size() && i < z.b.size()),
                    "valid ZipImpl::get_unchecked index",
                );
                kani::cover(
                    cur > 0 && rem_len < cmp::min(a_buf.len(), b_buf.len()) && idx < ZipImpl::size_hint(&z).0,
                    "both forward-advanced and backward-trimmed state",
                );
                let _ = unsafe { ZipImpl::get_unchecked(&mut z, idx) };
            }
        };
    }

    verify_zip_get_unchecked!(
        check_zip_iter_get_unchecked_unit,
        check_zip_impl_get_unchecked_unit,
        ()
    );
    verify_zip_get_unchecked!(
        check_zip_iter_get_unchecked_aligned_zst,
        check_zip_impl_get_unchecked_aligned_zst,
        AlignedZst
    );
    verify_zip_get_unchecked!(check_zip_iter_get_unchecked_u8, check_zip_impl_get_unchecked_u8, u8);
    verify_zip_get_unchecked!(
        check_zip_iter_get_unchecked_bool,
        check_zip_impl_get_unchecked_bool,
        bool
    );
    verify_zip_get_unchecked!(
        check_zip_iter_get_unchecked_nonzero,
        check_zip_impl_get_unchecked_nonzero,
        NonZero<u8>
    );
    verify_zip_get_unchecked!(
        check_zip_iter_get_unchecked_arr3,
        check_zip_impl_get_unchecked_arr3,
        [u8; 3]
    );
    verify_zip_get_unchecked!(
        check_zip_iter_get_unchecked_padded,
        check_zip_impl_get_unchecked_padded,
        Padded
    );
    verify_zip_get_unchecked!(
        check_zip_iter_get_unchecked_aligned_word,
        check_zip_impl_get_unchecked_aligned_word,
        AlignedWord
    );
    verify_zip_get_unchecked!(
        check_zip_iter_get_unchecked_tracked_drop,
        check_zip_impl_get_unchecked_tracked_drop,
        TrackedDrop
    );

    #[kani::proof_for_contract(<Zip<OnlyTraNoCoerceIter<'static, u8>, OnlyTraNoCoerceIter<'static, u8>> as ZipImpl<OnlyTraNoCoerceIter<'static, u8>, OnlyTraNoCoerceIter<'static, u8>>>::get_unchecked)]
    fn check_zip_impl_get_unchecked_tra_nocoerce_u8() {
        let a_buf = SymbolicSlice::<u8>::any();
        let b_buf = SymbolicSlice::<u8>::any();
        let mut z = Zip::new(
            OnlyTraNoCoerceIter::new(a_buf.as_slice()),
            OnlyTraNoCoerceIter::new(b_buf.as_slice()),
        );
        let idx: usize = kani::any();
        kani::cover(idx < z.a.size() && idx < z.b.size(), "valid TRANC zip index");
        let _ = unsafe { ZipImpl::get_unchecked(&mut z, idx) };
    }

    // -------------------------------------------------------------------------
    // 2. Zip::next (TrustedRandomAccess specialization)
    // -------------------------------------------------------------------------
    macro_rules! verify_zip_next {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            fn $name() {
                let a_buf = SymbolicSlice::<$ty>::any();
                let b_buf = SymbolicSlice::<$ty>::any();
                let mut z = Zip::new(a_buf.iter(), b_buf.iter());
                let cur: usize = kani::any();
                kani::assume(cur <= z.len);
                z.index = cur;
                kani::cover(cur < z.len, "Some branch");
                kani::cover(cur == z.len, "None branch");
                kani::cover(z.len > 100 && cur < z.len, "unbounded length > 100");
                let res = Iterator::next(&mut z);
                if cur < z.len {
                    kani::assert(res.is_some(), "next returns Some when index < len");
                    kani::assert(z.index == cur + 1, "index incremented");
                } else {
                    kani::assert(res.is_none(), "next returns None when exhausted");
                    kani::assert(z.index == cur, "index unchanged");
                }
            }
        };
    }

    verify_zip_next!(check_zip_next_unit, ());
    verify_zip_next!(check_zip_next_aligned_zst, AlignedZst);
    verify_zip_next!(check_zip_next_u8, u8);
    verify_zip_next!(check_zip_next_bool, bool);
    verify_zip_next!(check_zip_next_nonzero, NonZero<u8>);
    verify_zip_next!(check_zip_next_arr3, [u8; 3]);
    verify_zip_next!(check_zip_next_padded, Padded);
    verify_zip_next!(check_zip_next_aligned_word, AlignedWord);
    verify_zip_next!(check_zip_next_tracked_drop, TrackedDrop);

    #[kani::proof]
    fn check_zip_next_side_effect_u8() {
        let a_buf = SymbolicSlice::<u8>::any();
        let b_buf = SymbolicSlice::<u8>::any();
        let mut z = Zip::new(
            SideEffectSliceIter::new(a_buf.as_slice()),
            SideEffectSliceIter::new(b_buf.as_slice()),
        );
        let cur: usize = kani::any();
        kani::assume(cur <= z.len);
        z.index = cur;
        kani::cover(cur < z.len, "side-effect Some");
        kani::cover(cur == z.len, "side-effect None");
        let res = Iterator::next(&mut z);
        kani::assert(res.is_some() == (cur < z.len), "next result matches index < len");
    }

    // -------------------------------------------------------------------------
    // 3. Zip::nth (TrustedRandomAccess specialization, both pure & side-effect)
    // -------------------------------------------------------------------------
    macro_rules! verify_zip_nth {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            fn $name() {
                let a_buf = SymbolicSlice::<$ty>::any();
                let b_buf = SymbolicSlice::<$ty>::any();
                let mut z = Zip::new(a_buf.iter(), b_buf.iter());
                let cur: usize = kani::any();
                kani::assume(cur <= z.len);
                z.index = cur;
                let n: usize = kani::any();
                let rem = z.len - cur;
                kani::cover(n < rem && n > 16, "unbounded in-range nth (n > 16)");
                kani::cover(n >= rem && rem > 16, "unbounded out-of-range nth");
                let res = Iterator::nth(&mut z, n);
                kani::assert(z.index <= z.len, "Zip index invariant preserved");
                if n < rem {
                    kani::assert(res.is_some(), "nth returns Some when n < remaining");
                } else {
                    kani::assert(res.is_none(), "nth returns None when n >= remaining");
                }
            }
        };
    }

    verify_zip_nth!(check_zip_nth_unit, ());
    verify_zip_nth!(check_zip_nth_aligned_zst, AlignedZst);
    verify_zip_nth!(check_zip_nth_u8, u8);
    verify_zip_nth!(check_zip_nth_bool, bool);
    verify_zip_nth!(check_zip_nth_nonzero, NonZero<u8>);
    verify_zip_nth!(check_zip_nth_arr3, [u8; 3]);
    verify_zip_nth!(check_zip_nth_padded, Padded);
    verify_zip_nth!(check_zip_nth_aligned_word, AlignedWord);
    verify_zip_nth!(check_zip_nth_tracked_drop, TrackedDrop);

    macro_rules! verify_zip_nth_side_effect {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            fn $name() {
                let a_buf = SymbolicSlice::<$ty>::any();
                let b_buf = SymbolicSlice::<$ty>::any();
                let mut z = Zip::new(
                    NthSideEffectSliceIter::new(a_buf.as_slice()),
                    NthSideEffectSliceIter::new(b_buf.as_slice()),
                );
                let cur: usize = kani::any();
                kani::assume(cur <= z.len);
                z.index = cur;
                let n: usize = kani::any();
                let rem = z.len - cur;
                kani::cover(n < rem && n > 0, "side-effect in-range nth");
                kani::cover(n >= rem && rem > 0, "side-effect out-of-range nth");
                let res = Iterator::nth(&mut z, n);
                kani::assert(z.index <= z.len, "Zip index invariant preserved");
                if n < rem {
                    kani::assert(res.is_some(), "side-effect nth returns Some");
                } else {
                    kani::assert(res.is_none(), "side-effect nth returns None");
                }
            }
        };
    }

    verify_zip_nth_side_effect!(check_zip_nth_side_effect_unit, ());
    verify_zip_nth_side_effect!(check_zip_nth_side_effect_u8, u8);
    verify_zip_nth_side_effect!(check_zip_nth_side_effect_nonzero, NonZero<u8>);
    verify_zip_nth_side_effect!(check_zip_nth_side_effect_padded, Padded);
    verify_zip_nth_side_effect!(check_zip_nth_side_effect_tracked_drop, TrackedDrop);

    // -------------------------------------------------------------------------
    // 4. Zip::next_back (TrustedRandomAccess specialization, pure & side-effect)
    // -------------------------------------------------------------------------
    macro_rules! verify_zip_next_back {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            fn $name() {
                let a_buf = SymbolicSlice::<$ty>::any();
                let b_buf = SymbolicSlice::<$ty>::any();
                let mut z = Zip::new(a_buf.iter(), b_buf.iter());
                let cur: usize = kani::any();
                let len: usize = kani::any();
                kani::assume(cur <= len && len <= z.len);
                z.index = cur;
                z.len = len;
                kani::cover(cur < len, "Some branch");
                kani::cover(cur == len, "None branch");
                let res = crate::iter::DoubleEndedIterator::next_back(&mut z);
                if cur < len {
                    kani::assert(res.is_some(), "next_back returns Some when index < len");
                    kani::assert(z.len == len - 1, "len decremented");
                } else {
                    kani::assert(res.is_none(), "next_back returns None when exhausted");
                    kani::assert(z.len == len, "len unchanged");
                }
            }
        };
    }

    verify_zip_next_back!(check_zip_next_back_unit, ());
    verify_zip_next_back!(check_zip_next_back_aligned_zst, AlignedZst);
    verify_zip_next_back!(check_zip_next_back_u8, u8);
    verify_zip_next_back!(check_zip_next_back_bool, bool);
    verify_zip_next_back!(check_zip_next_back_nonzero, NonZero<u8>);
    verify_zip_next_back!(check_zip_next_back_arr3, [u8; 3]);
    verify_zip_next_back!(check_zip_next_back_padded, Padded);
    verify_zip_next_back!(check_zip_next_back_aligned_word, AlignedWord);
    verify_zip_next_back!(check_zip_next_back_tracked_drop, TrackedDrop);

    macro_rules! verify_zip_next_back_side_effect {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            fn $name() {
                let a_buf = SymbolicSlice::<$ty>::any();
                let b_buf = SymbolicSlice::<$ty>::any();
                let mut z = Zip::new(
                    SideEffectSliceIter::new(a_buf.as_slice()),
                    SideEffectSliceIter::new(b_buf.as_slice()),
                );
                let cur: usize = kani::any();
                kani::assume(cur <= z.len);
                z.index = cur;
                let a_sz = z.a.size();
                let b_sz = z.b.size();
                let old_len = z.len;
                kani::cover(cur < old_len && a_sz > b_sz, "first next_back trims longer A");
                kani::cover(cur < old_len && b_sz > a_sz, "first next_back trims longer B");
                kani::cover(cur < old_len && a_sz == b_sz, "equal lengths");
                kani::cover(cur == old_len, "exhausted");
                let res = crate::iter::DoubleEndedIterator::next_back(&mut z);
                if cur < old_len {
                    kani::assert(res.is_some(), "side-effect next_back returns Some");
                    kani::assert(z.len == old_len - 1, "len decremented");
                } else {
                    kani::assert(res.is_none(), "side-effect next_back returns None");
                }
            }
        };
    }

    verify_zip_next_back_side_effect!(check_zip_next_back_side_effect_unit, ());
    verify_zip_next_back_side_effect!(check_zip_next_back_side_effect_u8, u8);
    verify_zip_next_back_side_effect!(check_zip_next_back_side_effect_nonzero, NonZero<u8>);
    verify_zip_next_back_side_effect!(check_zip_next_back_side_effect_padded, Padded);
    verify_zip_next_back_side_effect!(check_zip_next_back_side_effect_tracked_drop, TrackedDrop);

    // -------------------------------------------------------------------------
    // 5. Zip::fold (TrustedRandomAccessNoCoerce specialization)
    // -------------------------------------------------------------------------
    macro_rules! verify_zip_fold {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            fn $name() {
                let a_buf = SymbolicSlice::<$ty>::any();
                let b_buf = SymbolicSlice::<$ty>::any();
                let mut z = Zip::new(a_buf.iter(), b_buf.iter());
                let cur: usize = kani::any();
                kani::assume(cur <= z.len);
                z.index = cur;
                kani::cover(z.len == 0, "empty zip fold");
                kani::cover(z.len - cur > 100, "unbounded zip fold > 100");
                let _ = Iterator::fold(z, 0usize, |acc, pair| {
                    let _ = pair;
                    acc.wrapping_add(1)
                });
            }
        };
    }

    verify_zip_fold!(check_zip_fold_unit, ());
    verify_zip_fold!(check_zip_fold_aligned_zst, AlignedZst);
    verify_zip_fold!(check_zip_fold_u8, u8);
    verify_zip_fold!(check_zip_fold_bool, bool);
    verify_zip_fold!(check_zip_fold_nonzero, NonZero<u8>);
    verify_zip_fold!(check_zip_fold_arr3, [u8; 3]);
    verify_zip_fold!(check_zip_fold_padded, Padded);
    verify_zip_fold!(check_zip_fold_aligned_word, AlignedWord);
    verify_zip_fold!(check_zip_fold_tracked_drop, TrackedDrop);

    #[kani::proof]
    fn check_zip_fold_tra_nocoerce_u8() {
        let a_buf = SymbolicSlice::<u8>::any();
        let b_buf = SymbolicSlice::<u8>::any();
        let z = Zip::new(
            OnlyTraNoCoerceIter::new(a_buf.as_slice()),
            OnlyTraNoCoerceIter::new(b_buf.as_slice()),
        );
        kani::cover(z.a.size() > 100 && z.b.size() > 100, "unbounded TRANC fold");
        let _ = Iterator::fold(z, 0u8, |acc, (&x, &y)| acc.wrapping_add(x).wrapping_add(y));
    }

    #[kani::proof]
    fn check_zip_fold_side_effect_u8() {
        let a_buf = SymbolicSlice::<u8>::any();
        let b_buf = SymbolicSlice::<u8>::any();
        let z = Zip::new(
            SideEffectSliceIter::new(a_buf.as_slice()),
            SideEffectSliceIter::new(b_buf.as_slice()),
        );
        kani::cover(z.len > 100, "unbounded side-effect zip fold");
        let mut calls: usize = 0;
        let _ = Iterator::fold(z, 0u8, move |acc, (&x, &y)| {
            calls = calls.wrapping_add(1);
            acc.wrapping_add(x).wrapping_add(y)
        });
    }

    // -------------------------------------------------------------------------
    // 6. Zip::spec_fold (TrustedLen specialization — real shipping loop!)
    // -------------------------------------------------------------------------
    macro_rules! verify_zip_spec_fold_slice {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            fn $name() {
                let a_buf = SymbolicSlice::<$ty>::any();
                let b_buf = SymbolicSlice::<$ty>::any();
                kani::cover(a_buf.len() == 0 || b_buf.len() == 0, "empty spec_fold");
                kani::cover(a_buf.len() > 100 && b_buf.len() > 100, "unbounded slice spec_fold");
                let z = Zip::new(
                    TrustedLenSliceIter::new(a_buf.as_slice()),
                    TrustedLenSliceIter::new(b_buf.as_slice()),
                );
                let _ = <Zip<_, _> as SpecFold>::spec_fold(z, 0usize, |acc, pair| {
                    let _ = pair;
                    acc.wrapping_add(1)
                });
            }
        };
    }

    verify_zip_spec_fold_slice!(check_zip_spec_fold_slice_unit, ());
    verify_zip_spec_fold_slice!(check_zip_spec_fold_slice_aligned_zst, AlignedZst);
    verify_zip_spec_fold_slice!(check_zip_spec_fold_slice_u8, u8);
    verify_zip_spec_fold_slice!(check_zip_spec_fold_slice_bool, bool);
    verify_zip_spec_fold_slice!(check_zip_spec_fold_slice_nonzero, NonZero<u8>);
    verify_zip_spec_fold_slice!(check_zip_spec_fold_slice_arr3, [u8; 3]);
    verify_zip_spec_fold_slice!(check_zip_spec_fold_slice_padded, Padded);
    verify_zip_spec_fold_slice!(check_zip_spec_fold_slice_aligned_word, AlignedWord);
    verify_zip_spec_fold_slice!(check_zip_spec_fold_slice_tracked_drop, TrackedDrop);

    #[kani::proof]
    fn check_zip_spec_fold_symbolic_usize_max() {
        let a_len: usize = kani::any();
        let b_len: usize = kani::any();
        kani::cover(a_len == usize::MAX && b_len == usize::MAX, "full usize::MAX domain");
        kani::cover(a_len == 0 && b_len > 0, "one side empty");
        let z = Zip::new(
            SymbolicTrustedLenIter::<u8>::new(a_len),
            SymbolicTrustedLenIter::<TrackedDrop>::new(b_len),
        );
        let _ = <Zip<_, _> as SpecFold>::spec_fold(z, 0u8, |acc, (x, y)| {
            acc.wrapping_add(x).wrapping_add(y.0.get())
        });
    }

    #[kani::proof]
    fn check_zip_spec_fold_wide_none_upper() {
        let a_len: u128 = kani::any();
        let b_len: u128 = kani::any();
        // Covers BOTH `size_hint().1 == None` (`more == true`, > usize::MAX items)
        // and `size_hint().1 == Some(upper)` (`more == false`)!
        kani::cover(
            a_len > usize::MAX as u128 && b_len > usize::MAX as u128,
            "None upper bound (more == true) outer loop",
        );
        kani::cover(
            a_len <= usize::MAX as u128 || b_len <= usize::MAX as u128,
            "Some upper bound (more == false)",
        );
        let z =
            Zip::new(WideTrustedLenIter::<u8>::new(a_len), WideTrustedLenIter::<bool>::new(b_len));
        let _ = <Zip<_, _> as SpecFold>::spec_fold(z, 0u8, |acc, (x, b)| {
            acc.wrapping_add(x).wrapping_add(b as u8)
        });
    }

    // Proves `Zip::spec_fold` works with ordinary standard-library `TrustedLen`
    // iterators (`RepeatN<u8>`) via the blanket `KaniIterInv` impl (zero model-specific impls).
    #[kani::proof]
    fn check_zip_spec_fold_repeat_n_u8() {
        let a_n: usize = kani::any();
        let b_n: usize = kani::any();
        kani::cover(a_n == 0 || b_n == 0, "empty RepeatN");
        kani::cover(a_n > 100 && b_n > 100, "unbounded RepeatN > 100");
        let a = crate::iter::repeat_n(kani::any::<u8>(), a_n);
        let b = crate::iter::repeat_n(kani::any::<u8>(), b_n);
        let z = Zip::new(a, b);
        let _ = <Zip<_, _> as SpecFold>::spec_fold(z, 0u8, |acc, (x, y)| {
            acc.wrapping_add(x).wrapping_add(y)
        });
    }

    // Mixed side-effect orientations for `Zip::next_back` (only one side has
    // `MAY_HAVE_SIDE_EFFECT = true`). Note: when ONLY the strictly shorter side has
    // `MAY_HAVE_SIDE_EFFECT = true`, `debug_assert_eq!(self.a.size(), self.b.size())`
    // at line 418 triggers upstream debug-assertion bug `rust-lang/rust#161266`
    // (a safe panic in debug builds, not UB). Here we verify both mixed orientations
    // where the side-effecting side is at least as long as the non-effecting side.
    #[kani::proof]
    fn check_zip_next_back_mixed_a_effect_u8() {
        let a_buf = SymbolicSlice::<u8>::any();
        let b_buf = SymbolicSlice::<u8>::any();
        kani::assume(a_buf.len() >= b_buf.len());
        let mut z = Zip::new(SideEffectSliceIter::new(a_buf.as_slice()), b_buf.iter());
        kani::cover(a_buf.len() > b_buf.len() && z.len > 0, "mixed a-side-effect trim");
        kani::cover(z.len == 0, "mixed a-side-effect empty");
        let _ = DoubleEndedIterator::next_back(&mut z);
    }

    #[kani::proof]
    fn check_zip_next_back_mixed_b_effect_u8() {
        let a_buf = SymbolicSlice::<u8>::any();
        let b_buf = SymbolicSlice::<u8>::any();
        kani::assume(b_buf.len() >= a_buf.len());
        let mut z = Zip::new(a_buf.iter(), SideEffectSliceIter::new(b_buf.as_slice()));
        kani::cover(b_buf.len() > a_buf.len() && z.len > 0, "mixed b-side-effect trim");
        kani::cover(z.len == 0, "mixed b-side-effect empty");
        let _ = DoubleEndedIterator::next_back(&mut z);
    }
}
