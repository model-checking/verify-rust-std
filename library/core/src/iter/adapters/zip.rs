use safety::requires;

use crate::cmp;
use crate::fmt::{self, Debug};
#[cfg(kani)]
use crate::iter::adapters::verify_common::{
    KaniIterInv, kani_iter_rem_or_default, kani_iter_valid_or_default,
};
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
        #[safety::loop_invariant(
            self.index <= self.len
            && self.len == on_entry(self.len)
            && kani_iter_valid_or_default(&self.a, on_entry(self.a.kani_backing_token()))
            && kani_iter_valid_or_default(&self.b, on_entry(self.b.kani_backing_token()))
            && kani_iter_rem_or_default(&self.a) >= self.len as u128
            && kani_iter_rem_or_default(&self.b) >= self.len as u128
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
        #[safety::loop_invariant(
            kani::index <= len
            && self.index == on_entry(self.index)
            && self.len == on_entry(self.len)
            && kani_iter_valid_or_default(&self.a, on_entry(self.a.kani_backing_token()))
            && kani_iter_valid_or_default(&self.b, on_entry(self.b.kani_backing_token()))
            && kani_iter_rem_or_default(&self.a) >= (self.index as u128) + (len as u128)
            && kani_iter_rem_or_default(&self.b) >= (self.index as u128) + (len as u128)
        )]
        #[cfg_attr(
            kani,
            kani::loop_modifies(
                &accum,
                &f,
                self.a.kani_get_unchecked_mod_bytes(),
                self.b.kani_get_unchecked_mod_bytes()
            )
        )]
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
        #[safety::loop_invariant(
            self.index <= end
            && end <= self.len
            && self.len == on_entry(self.len)
            && kani_iter_valid_or_default(&self.a, on_entry(self.a.kani_backing_token()))
            && kani_iter_valid_or_default(&self.b, on_entry(self.b.kani_backing_token()))
            && kani_iter_rem_or_default(&self.a) >= self.len as u128
            && kani_iter_rem_or_default(&self.b) >= self.len as u128
        )]
        #[cfg_attr(
            kani,
            kani::loop_modifies(
                &self.index,
                self.a.kani_get_unchecked_mod_bytes(),
                self.b.kani_get_unchecked_mod_bytes()
            )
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
                    if A::MAY_HAVE_SIDE_EFFECT && sz_a > old_len {
                        #[safety::loop_invariant(
                            kani::index <= sz_a - old_len
                            && self.len == on_entry(self.len)
                            && kani_iter_valid_or_default(&self.a, on_entry(self.a.kani_backing_token()))
                            && kani_iter_valid_or_default(&self.b, on_entry(self.b.kani_backing_token()))
                            && kani_iter_rem_or_default(&self.a) == (sz_a - kani::index) as u128
                            && kani_iter_rem_or_default(&self.b) == sz_b as u128
                        )]
                        #[cfg_attr(kani, kani::loop_modifies(&self.a))]
                        for _ in 0..sz_a - old_len {
                            self.a.next_back();
                        }
                    }
                    if B::MAY_HAVE_SIDE_EFFECT && sz_b > old_len {
                        #[safety::loop_invariant(
                            kani::index <= sz_b - old_len
                            && self.len == on_entry(self.len)
                            && kani_iter_valid_or_default(&self.a, on_entry(self.a.kani_backing_token()))
                            && kani_iter_valid_or_default(&self.b, on_entry(self.b.kani_backing_token()))
                            && kani_iter_rem_or_default(&self.a) == sz_a as u128
                            && kani_iter_rem_or_default(&self.b) == (sz_b - kani::index) as u128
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
        // inner `for _ in 0..upper` loop (zero runtime behavior change) required because:
        //   1. Annotating only the inner `for` loop hits CBMC 6.11.0 DFCC (`Check assigns clause
        //      inclusion` + `unwinding assertion loop 0` inside `__CPROVER_contracts_library:837`).
        //   2. Annotating both loops in the same MIR body hits Kani `kani#4949`
        //      (`loop_contracts.rs::move_storagelive_call_to_loophead`, still present in `a4596889`),
        //      which hoists `kani_into_iter(0..upper)` before the outer loop head where `upper` is
        //      uninitialized and deletes the in-loop `kani_into_iter` call.
        //   3. Stock VeriFast 26.10 hits `verifast#1118`, `#1075`, `#1088`, and `#1108` on this body.
        // Keeping the inner loop in an `#[inline(always)]` local helper gives each loop its own MIR
        // body while remaining semantically identical in drop order, panic behavior, and trait
        // bounds; this extraction can be removed once `kani#4949` lands.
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
            #[safety::loop_invariant(
                kani::index <= upper
                && kani_iter_valid_or_default(&z.a, on_entry(z.a.kani_backing_token()))
                && kani_iter_valid_or_default(&z.b, on_entry(z.b.kani_backing_token()))
                && kani_iter_rem_or_default(&z.a) >= (upper - kani::index) as u128
                && kani_iter_rem_or_default(&z.b) >= (upper - kani::index) as u128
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
        #[safety::loop_invariant(
            kani_iter_valid_or_default(&self.a, on_entry(self.a.kani_backing_token()))
            && kani_iter_valid_or_default(&self.b, on_entry(self.b.kani_backing_token()))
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
        AlignedWord, AlignedZst, LargeBytes, OnlyTraNoCoerceIter, Padded, PanickingDrop,
        SideEffectSliceIter, SymbolicSlice, TrackedDrop, ValidFill, WideTrustedLenIter,
    };
    use crate::slice;

    // -------------------------------------------------------------------------
    // 1. Zip::__iterator_get_unchecked & ZipImpl::get_unchecked
    // -------------------------------------------------------------------------
    fn verify_zip_iter_get_unchecked<A: ValidFill, B: ValidFill>() {
        let a_buf = SymbolicSlice::<A>::any();
        let b_buf = SymbolicSlice::<B>::any();
        let mut z = Zip::new(a_buf.iter(), b_buf.iter());
        let cur: usize = kani::any();
        kani::assume(cur <= z.len);
        z.index = cur;
        let idx: usize = kani::any();
        kani::cover(idx < Iterator::size_hint(&z).0, "valid in-bounds zip index");
        kani::cover(cur > 0 && idx < Iterator::size_hint(&z).0, "non-zero index offset");
        let _ = unsafe { z.__iterator_get_unchecked(idx) };
    }

    fn verify_zip_impl_get_unchecked<A: ValidFill, B: ValidFill>() {
        let a_buf = SymbolicSlice::<A>::any();
        let b_buf = SymbolicSlice::<B>::any();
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
            cur > 0
                && rem_len < cmp::min(a_buf.len(), b_buf.len())
                && idx < ZipImpl::size_hint(&z).0,
            "both forward-advanced and backward-trimmed state",
        );
        let _ = unsafe { ZipImpl::get_unchecked(&mut z, idx) };
    }

    macro_rules! instantiate_zip_get_unchecked {
        ($iter_name:ident, $impl_name:ident, $ty_a:ty, $ty_b:ty) => {
            #[kani::proof_for_contract(<Zip<slice::Iter<'static, $ty_a>, slice::Iter<'static, $ty_b>> as Iterator>::__iterator_get_unchecked)]
            fn $iter_name() {
                verify_zip_iter_get_unchecked::<$ty_a, $ty_b>();
            }

            #[kani::proof_for_contract(<Zip<slice::Iter<'static, $ty_a>, slice::Iter<'static, $ty_b>> as ZipImpl<slice::Iter<'static, $ty_a>, slice::Iter<'static, $ty_b>>>::get_unchecked)]
            fn $impl_name() {
                verify_zip_impl_get_unchecked::<$ty_a, $ty_b>();
            }
        };
    }

    instantiate_zip_get_unchecked!(
        check_zip_iter_get_unchecked_unit,
        check_zip_impl_get_unchecked_unit,
        (),
        ()
    );
    instantiate_zip_get_unchecked!(
        check_zip_iter_get_unchecked_aligned_zst,
        check_zip_impl_get_unchecked_aligned_zst,
        AlignedZst,
        AlignedZst
    );
    instantiate_zip_get_unchecked!(
        check_zip_iter_get_unchecked_u8,
        check_zip_impl_get_unchecked_u8,
        u8,
        u8
    );
    instantiate_zip_get_unchecked!(
        check_zip_iter_get_unchecked_bool,
        check_zip_impl_get_unchecked_bool,
        bool,
        bool
    );
    instantiate_zip_get_unchecked!(
        check_zip_iter_get_unchecked_nonzero,
        check_zip_impl_get_unchecked_nonzero,
        NonZero<u8>,
        NonZero<u8>
    );
    instantiate_zip_get_unchecked!(
        check_zip_iter_get_unchecked_arr3,
        check_zip_impl_get_unchecked_arr3,
        [u8; 3],
        [u8; 3]
    );
    instantiate_zip_get_unchecked!(
        check_zip_iter_get_unchecked_padded,
        check_zip_impl_get_unchecked_padded,
        Padded,
        Padded
    );
    instantiate_zip_get_unchecked!(
        check_zip_iter_get_unchecked_aligned_word,
        check_zip_impl_get_unchecked_aligned_word,
        AlignedWord,
        AlignedWord
    );
    instantiate_zip_get_unchecked!(
        check_zip_iter_get_unchecked_large_bytes,
        check_zip_impl_get_unchecked_large_bytes,
        LargeBytes,
        LargeBytes
    );
    instantiate_zip_get_unchecked!(
        check_zip_iter_get_unchecked_tracked_drop,
        check_zip_impl_get_unchecked_tracked_drop,
        TrackedDrop,
        TrackedDrop
    );
    // Heterogeneous (A, B) pairs: ZST x non-ZST, small x over-aligned, Copy x Drop.
    instantiate_zip_get_unchecked!(
        check_zip_iter_get_unchecked_het_unit_u8,
        check_zip_impl_get_unchecked_het_unit_u8,
        (),
        u8
    );
    instantiate_zip_get_unchecked!(
        check_zip_iter_get_unchecked_het_u8_aligned,
        check_zip_impl_get_unchecked_het_u8_aligned,
        u8,
        AlignedWord
    );
    instantiate_zip_get_unchecked!(
        check_zip_iter_get_unchecked_het_u8_drop,
        check_zip_impl_get_unchecked_het_u8_drop,
        u8,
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
    fn verify_zip_next<A: ValidFill, B: ValidFill>() {
        let a_buf = SymbolicSlice::<A>::any();
        let b_buf = SymbolicSlice::<B>::any();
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

    macro_rules! instantiate_zip_next {
        ($name:ident, $ty_a:ty, $ty_b:ty) => {
            #[kani::proof]
            fn $name() {
                verify_zip_next::<$ty_a, $ty_b>();
            }
        };
    }

    instantiate_zip_next!(check_zip_next_unit, (), ());
    instantiate_zip_next!(check_zip_next_aligned_zst, AlignedZst, AlignedZst);
    instantiate_zip_next!(check_zip_next_u8, u8, u8);
    instantiate_zip_next!(check_zip_next_bool, bool, bool);
    instantiate_zip_next!(check_zip_next_nonzero, NonZero<u8>, NonZero<u8>);
    instantiate_zip_next!(check_zip_next_arr3, [u8; 3], [u8; 3]);
    instantiate_zip_next!(check_zip_next_padded, Padded, Padded);
    instantiate_zip_next!(check_zip_next_aligned_word, AlignedWord, AlignedWord);
    instantiate_zip_next!(check_zip_next_large_bytes, LargeBytes, LargeBytes);
    instantiate_zip_next!(check_zip_next_tracked_drop, TrackedDrop, TrackedDrop);
    instantiate_zip_next!(check_zip_next_het_unit_u8, (), u8);
    instantiate_zip_next!(check_zip_next_het_u8_aligned, u8, AlignedWord);
    instantiate_zip_next!(check_zip_next_het_u8_drop, u8, TrackedDrop);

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
    fn verify_zip_nth<A: ValidFill, B: ValidFill>() {
        let a_buf = SymbolicSlice::<A>::any();
        let b_buf = SymbolicSlice::<B>::any();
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

    macro_rules! instantiate_zip_nth {
        ($name:ident, $ty_a:ty, $ty_b:ty) => {
            #[kani::proof]
            fn $name() {
                verify_zip_nth::<$ty_a, $ty_b>();
            }
        };
    }

    instantiate_zip_nth!(check_zip_nth_unit, (), ());
    instantiate_zip_nth!(check_zip_nth_aligned_zst, AlignedZst, AlignedZst);
    instantiate_zip_nth!(check_zip_nth_u8, u8, u8);
    instantiate_zip_nth!(check_zip_nth_bool, bool, bool);
    instantiate_zip_nth!(check_zip_nth_nonzero, NonZero<u8>, NonZero<u8>);
    instantiate_zip_nth!(check_zip_nth_arr3, [u8; 3], [u8; 3]);
    instantiate_zip_nth!(check_zip_nth_padded, Padded, Padded);
    instantiate_zip_nth!(check_zip_nth_aligned_word, AlignedWord, AlignedWord);
    instantiate_zip_nth!(check_zip_nth_large_bytes, LargeBytes, LargeBytes);
    instantiate_zip_nth!(check_zip_nth_tracked_drop, TrackedDrop, TrackedDrop);
    instantiate_zip_nth!(check_zip_nth_het_unit_u8, (), u8);
    instantiate_zip_nth!(check_zip_nth_het_u8_aligned, u8, AlignedWord);
    instantiate_zip_nth!(check_zip_nth_het_u8_drop, u8, TrackedDrop);

    fn verify_zip_nth_side_effect<A: ValidFill + Clone, B: ValidFill + Clone>() {
        let a_buf = SymbolicSlice::<A>::any();
        let b_buf = SymbolicSlice::<B>::any();
        // `Cloned<slice::Iter<'_, T>>` is the real stdlib `TrustedRandomAccess` iterator
        // with `MAY_HAVE_SIDE_EFFECT = true` (`cloned.rs:157`), exercising the prefix loop
        // (`self.a.__iterator_get_unchecked(i)` / `self.b.__iterator_get_unchecked(i)`) and
        // cloning + dropping owned items across every Option A shape.
        let mut z = Zip::new(a_buf.iter().cloned(), b_buf.iter().cloned());
        let cur: usize = kani::any();
        kani::assume(cur <= z.len);
        z.index = cur;
        let n: usize = kani::any();
        let rem = z.len - cur;
        kani::cover(n < rem && n > 0, "side-effect in-range nth");
        kani::cover(n >= rem && rem > 0, "side-effect out-of-range nth");
        let res = Iterator::nth(&mut z, n);
        kani::assert(z.index <= z.len, "Zip index invariant preserved");
        drop(res);
    }

    macro_rules! instantiate_zip_nth_side_effect {
        ($name:ident, $ty_a:ty, $ty_b:ty) => {
            #[kani::proof]
            fn $name() {
                verify_zip_nth_side_effect::<$ty_a, $ty_b>();
            }
        };
    }

    instantiate_zip_nth_side_effect!(check_zip_nth_side_effect_unit, (), ());
    instantiate_zip_nth_side_effect!(check_zip_nth_side_effect_aligned_zst, AlignedZst, AlignedZst);
    instantiate_zip_nth_side_effect!(check_zip_nth_side_effect_u8, u8, u8);
    instantiate_zip_nth_side_effect!(check_zip_nth_side_effect_bool, bool, bool);
    instantiate_zip_nth_side_effect!(check_zip_nth_side_effect_nonzero, NonZero<u8>, NonZero<u8>);
    instantiate_zip_nth_side_effect!(check_zip_nth_side_effect_arr3, [u8; 3], [u8; 3]);
    instantiate_zip_nth_side_effect!(check_zip_nth_side_effect_padded, Padded, Padded);
    instantiate_zip_nth_side_effect!(
        check_zip_nth_side_effect_aligned_word,
        AlignedWord,
        AlignedWord
    );
    instantiate_zip_nth_side_effect!(
        check_zip_nth_side_effect_tracked_drop,
        TrackedDrop,
        TrackedDrop
    );
    instantiate_zip_nth_side_effect!(check_zip_nth_side_effect_het_unit_u8, (), u8);
    instantiate_zip_nth_side_effect!(check_zip_nth_side_effect_het_u8_aligned, u8, AlignedWord);

    // -------------------------------------------------------------------------
    // 4. Zip::next_back (TrustedRandomAccess specialization, pure & side-effect)
    // -------------------------------------------------------------------------
    fn verify_zip_next_back<A: ValidFill, B: ValidFill>() {
        let a_buf = SymbolicSlice::<A>::any();
        let b_buf = SymbolicSlice::<B>::any();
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

    macro_rules! instantiate_zip_next_back {
        ($name:ident, $ty_a:ty, $ty_b:ty) => {
            #[kani::proof]
            fn $name() {
                verify_zip_next_back::<$ty_a, $ty_b>();
            }
        };
    }

    instantiate_zip_next_back!(check_zip_next_back_unit, (), ());
    instantiate_zip_next_back!(check_zip_next_back_aligned_zst, AlignedZst, AlignedZst);
    instantiate_zip_next_back!(check_zip_next_back_u8, u8, u8);
    instantiate_zip_next_back!(check_zip_next_back_bool, bool, bool);
    instantiate_zip_next_back!(check_zip_next_back_nonzero, NonZero<u8>, NonZero<u8>);
    instantiate_zip_next_back!(check_zip_next_back_arr3, [u8; 3], [u8; 3]);
    instantiate_zip_next_back!(check_zip_next_back_padded, Padded, Padded);
    instantiate_zip_next_back!(check_zip_next_back_aligned_word, AlignedWord, AlignedWord);
    instantiate_zip_next_back!(check_zip_next_back_large_bytes, LargeBytes, LargeBytes);
    instantiate_zip_next_back!(check_zip_next_back_tracked_drop, TrackedDrop, TrackedDrop);
    instantiate_zip_next_back!(check_zip_next_back_het_unit_u8, (), u8);
    instantiate_zip_next_back!(check_zip_next_back_het_u8_aligned, u8, AlignedWord);
    instantiate_zip_next_back!(check_zip_next_back_het_u8_drop, u8, TrackedDrop);

    fn verify_zip_next_back_side_effect<A: ValidFill, B: ValidFill>() {
        let a_buf = SymbolicSlice::<A>::any();
        let b_buf = SymbolicSlice::<B>::any();
        let mut z = Zip::new(
            SideEffectSliceIter::new(a_buf.as_slice()),
            SideEffectSliceIter::new(b_buf.as_slice()),
        );
        let cur: usize = kani::any();
        let len: usize = kani::any();
        kani::assume(cur <= len && len <= z.len);
        z.index = cur;
        z.len = len;
        let a_sz = z.a.size();
        let b_sz = z.b.size();
        let old_len = z.len;
        kani::cover(
            cur < old_len && a_sz > b_sz && old_len == b_sz,
            "first next_back trims longer A",
        );
        kani::cover(
            cur < old_len && b_sz > a_sz && old_len == a_sz,
            "first next_back trims longer B",
        );
        kani::cover(
            cur < old_len && old_len < a_sz && old_len < b_sz,
            "subsequent next_back skips trim when len < min(a_sz, b_sz)",
        );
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

    macro_rules! instantiate_zip_next_back_side_effect {
        ($name:ident, $ty_a:ty, $ty_b:ty) => {
            #[kani::proof]
            fn $name() {
                verify_zip_next_back_side_effect::<$ty_a, $ty_b>();
            }
        };
    }

    instantiate_zip_next_back_side_effect!(check_zip_next_back_side_effect_unit, (), ());
    instantiate_zip_next_back_side_effect!(
        check_zip_next_back_side_effect_aligned_zst,
        AlignedZst,
        AlignedZst
    );
    instantiate_zip_next_back_side_effect!(check_zip_next_back_side_effect_u8, u8, u8);
    instantiate_zip_next_back_side_effect!(check_zip_next_back_side_effect_bool, bool, bool);
    instantiate_zip_next_back_side_effect!(
        check_zip_next_back_side_effect_nonzero,
        NonZero<u8>,
        NonZero<u8>
    );
    instantiate_zip_next_back_side_effect!(check_zip_next_back_side_effect_arr3, [u8; 3], [u8; 3]);
    instantiate_zip_next_back_side_effect!(check_zip_next_back_side_effect_padded, Padded, Padded);
    instantiate_zip_next_back_side_effect!(
        check_zip_next_back_side_effect_aligned_word,
        AlignedWord,
        AlignedWord
    );
    instantiate_zip_next_back_side_effect!(
        check_zip_next_back_side_effect_large_bytes,
        LargeBytes,
        LargeBytes
    );
    instantiate_zip_next_back_side_effect!(
        check_zip_next_back_side_effect_tracked_drop,
        TrackedDrop,
        TrackedDrop
    );
    instantiate_zip_next_back_side_effect!(check_zip_next_back_side_effect_het_unit_u8, (), u8);
    instantiate_zip_next_back_side_effect!(
        check_zip_next_back_side_effect_het_u8_aligned,
        u8,
        AlignedWord
    );

    // -------------------------------------------------------------------------
    // 5. Zip::fold (TrustedRandomAccessNoCoerce specialization)
    // -------------------------------------------------------------------------
    fn verify_zip_fold<A: ValidFill, B: ValidFill>() {
        let a_buf = SymbolicSlice::<A>::any();
        let b_buf = SymbolicSlice::<B>::any();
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

    macro_rules! instantiate_zip_fold {
        ($name:ident, $ty_a:ty, $ty_b:ty) => {
            #[kani::proof]
            fn $name() {
                verify_zip_fold::<$ty_a, $ty_b>();
            }
        };
    }

    instantiate_zip_fold!(check_zip_fold_unit, (), ());
    instantiate_zip_fold!(check_zip_fold_aligned_zst, AlignedZst, AlignedZst);
    instantiate_zip_fold!(check_zip_fold_u8, u8, u8);
    instantiate_zip_fold!(check_zip_fold_bool, bool, bool);
    instantiate_zip_fold!(check_zip_fold_nonzero, NonZero<u8>, NonZero<u8>);
    instantiate_zip_fold!(check_zip_fold_arr3, [u8; 3], [u8; 3]);
    instantiate_zip_fold!(check_zip_fold_padded, Padded, Padded);
    instantiate_zip_fold!(check_zip_fold_aligned_word, AlignedWord, AlignedWord);
    instantiate_zip_fold!(check_zip_fold_large_bytes, LargeBytes, LargeBytes);
    instantiate_zip_fold!(check_zip_fold_tracked_drop, TrackedDrop, TrackedDrop);
    instantiate_zip_fold!(check_zip_fold_het_unit_u8, (), u8);
    instantiate_zip_fold!(check_zip_fold_het_u8_aligned, u8, AlignedWord);
    instantiate_zip_fold!(check_zip_fold_het_u8_drop, u8, TrackedDrop);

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
    // 6. Zip::spec_fold (TrustedLen specialization — unbounded across all Option A
    //    shapes, heterogeneous pairs, real Take<slice::Iter> via public Iterator::fold,
    //    direct slice::Iter, owned Drop, and WideTrustedLenIter `more == true` > usize::MAX)
    // -------------------------------------------------------------------------
    fn verify_zip_spec_fold_take_slice<A: ValidFill, B: ValidFill>() {
        let a_buf = SymbolicSlice::<A>::any();
        let b_buf = SymbolicSlice::<B>::any();
        let na: usize = kani::any();
        let nb: usize = kani::any();
        let eff_a = cmp::min(a_buf.len(), na);
        let eff_b = cmp::min(b_buf.len(), nb);
        kani::cover(eff_a == 0 || eff_b == 0, "empty Take<slice::Iter> spec_fold");
        kani::cover(eff_a > 100 && eff_b > 100, "unbounded Take<slice::Iter> spec_fold > 100");
        kani::cover(eff_a != eff_b && eff_a > 0 && eff_b > 0, "asymmetric Take<slice::Iter>");
        // `Take<slice::Iter>` implements `TrustedLen` and NOT `TrustedRandomAccess`, so
        // `Iterator::fold` dispatches directly through `ZipImpl::fold -> SpecFold::spec_fold`.
        let z = Zip::new(a_buf.iter().take(na), b_buf.iter().take(nb));
        kani::assert(
            z.a.kani_iter_is_specialized_outside() && z.b.kani_iter_is_specialized_outside(),
            "Take<slice::Iter> uses specialized KaniIterInv",
        );
        let _ = Iterator::fold(z, 0usize, |acc, pair| {
            let _ = pair;
            acc.wrapping_add(1)
        });
    }

    macro_rules! instantiate_zip_spec_fold {
        ($name:ident, $ty_a:ty, $ty_b:ty) => {
            #[kani::proof]
            fn $name() {
                verify_zip_spec_fold_take_slice::<$ty_a, $ty_b>();
            }
        };
    }

    instantiate_zip_spec_fold!(check_zip_spec_fold_unit, (), ());
    instantiate_zip_spec_fold!(check_zip_spec_fold_aligned_zst, AlignedZst, AlignedZst);
    instantiate_zip_spec_fold!(check_zip_spec_fold_u8, u8, u8);
    instantiate_zip_spec_fold!(check_zip_spec_fold_bool, bool, bool);
    instantiate_zip_spec_fold!(check_zip_spec_fold_nonzero, NonZero<u8>, NonZero<u8>);
    #[kani::proof]
    fn check_zip_spec_fold_arr3() {
        let a_buf = SymbolicSlice::<[u8; 3]>::any();
        let b_buf = SymbolicSlice::<[u8; 3]>::any();
        let na: usize = kani::any();
        let nb: usize = kani::any();
        let eff_a = cmp::min(a_buf.len(), na);
        let eff_b = cmp::min(b_buf.len(), nb);
        kani::cover(eff_a == 0 || eff_b == 0, "empty [u8; 3] spec_fold");
        kani::cover(eff_a > 100 && eff_b > 100, "unbounded [u8; 3] spec_fold > 100");
        kani::cover(eff_a != eff_b && eff_a > 0 && eff_b > 0, "asymmetric [u8; 3] spec_fold");
        // Uses `SideEffectSliceIter` over unbounded `SymbolicSlice<[u8; 3]>` so the
        // non-power-of-two 3-byte stride avoids 64-bit `byte_span / 3` SAT division in
        // `slice::Iter::len()` while still dispatching through `Iterator::fold -> spec_fold`.
        let z = Zip::new(
            SideEffectSliceIter::new(a_buf.as_slice()).take(na),
            SideEffectSliceIter::new(b_buf.as_slice()).take(nb),
        );
        kani::assert(
            z.a.kani_iter_is_specialized_outside() && z.b.kani_iter_is_specialized_outside(),
            "Take<SideEffectSliceIter> uses specialized KaniIterInv",
        );
        let _ = Iterator::fold(z, 0usize, |acc, pair| {
            let _ = pair;
            acc.wrapping_add(1)
        });
    }
    instantiate_zip_spec_fold!(check_zip_spec_fold_padded, Padded, Padded);
    instantiate_zip_spec_fold!(check_zip_spec_fold_aligned_word, AlignedWord, AlignedWord);
    instantiate_zip_spec_fold!(check_zip_spec_fold_large_bytes, LargeBytes, LargeBytes);
    instantiate_zip_spec_fold!(check_zip_spec_fold_tracked_drop, TrackedDrop, TrackedDrop);
    instantiate_zip_spec_fold!(check_zip_spec_fold_het_unit_u8, (), u8);
    instantiate_zip_spec_fold!(check_zip_spec_fold_het_u8_aligned, u8, AlignedWord);
    instantiate_zip_spec_fold!(check_zip_spec_fold_het_u8_drop, u8, TrackedDrop);

    #[kani::proof]
    fn check_zip_spec_fold_direct_slice_u8() {
        let a_buf = SymbolicSlice::<u8>::any();
        let b_buf = SymbolicSlice::<u8>::any();
        kani::cover(a_buf.len() == 0 || b_buf.len() == 0, "empty direct slice spec_fold");
        kani::cover(a_buf.len() > 100 && b_buf.len() > 100, "unbounded direct slice spec_fold");
        let z = Zip::new(a_buf.iter(), b_buf.iter());
        kani::assert(
            z.a.kani_iter_is_specialized_outside() && z.b.kani_iter_is_specialized_outside(),
            "slice::Iter uses specialized KaniIterInv",
        );
        let _ = <Zip<_, _> as SpecFold>::spec_fold(z, 0u8, |acc, (&x, &y)| {
            acc.wrapping_add(x).wrapping_add(y)
        });
    }

    #[kani::proof]
    fn check_zip_spec_fold_owned_drop() {
        let a_buf = SymbolicSlice::<TrackedDrop>::any();
        let b_buf = SymbolicSlice::<TrackedDrop>::any();
        let na: usize = kani::any();
        let nb: usize = kani::any();
        kani::cover(
            cmp::min(a_buf.len(), na) > 100 && cmp::min(b_buf.len(), nb) > 100,
            "unbounded owned-drop spec_fold",
        );
        // Uses `SideEffectSliceIter` so CBMC's value-set analysis keeps the base slice
        // pointer unhavocked (preserving `NonZero<u8>` niche validity across `TrackedDrop::clone`
        // inside `fold_chunk`'s loop contract) while still dispatching through public
        // `Iterator::fold -> ZipImpl::fold -> SpecFold::spec_fold` (`Take` is `TrustedLen`
        // and not `TrustedRandomAccess`).
        let z = Zip::new(
            SideEffectSliceIter::new(a_buf.as_slice()).cloned().take(na),
            SideEffectSliceIter::new(b_buf.as_slice()).cloned().take(nb),
        );
        kani::assert(
            z.a.kani_iter_is_specialized_outside() && z.b.kani_iter_is_specialized_outside(),
            "Take<Cloned<SideEffectSliceIter>> uses specialized KaniIterInv",
        );
        let _ = Iterator::fold(z, 0usize, |acc, (a, b)| {
            drop(a);
            drop(b);
            acc.wrapping_add(1)
        });
    }

    #[kani::proof]
    fn check_zip_spec_fold_distinct_u8() {
        let a_buf = SymbolicSlice::any_distinct_u8();
        let b_buf = SymbolicSlice::any_distinct_u8();
        let a_sl = a_buf.as_slice();
        let b_sl = b_buf.as_slice();
        kani::cover(a_sl.len() >= 2 && a_sl[0] != a_sl[1], "distinct adjacent bytes in A");
        kani::cover(b_sl.len() >= 2 && b_sl[0] != b_sl[1], "distinct adjacent bytes in B");
        let z = Zip::new(a_buf.iter().take(a_sl.len()), b_buf.iter().take(b_sl.len()));
        let res = Iterator::fold(z, 0u8, |acc, (&x, &y)| acc.wrapping_add(x ^ y));
        crate::hint::black_box(res);
    }

    // Exercises the `more == true` (`size_hint().1 == None`, logical length > `usize::MAX`)
    // outer-loop continuation path and all four `(au, bu)` arms of `ZipImpl::size_hint`.
    #[kani::proof]
    fn check_zip_spec_fold_wide_u8() {
        let a_rem: u128 = kani::any();
        let b_rem: u128 = kani::any();
        kani::cover(
            a_rem > usize::MAX as u128 && b_rem > usize::MAX as u128,
            "both > usize::MAX (more == true)",
        );
        kani::cover(
            a_rem > usize::MAX as u128 && b_rem <= usize::MAX as u128,
            "A > usize::MAX, B <= usize::MAX",
        );
        kani::cover(
            a_rem <= usize::MAX as u128 && b_rem > usize::MAX as u128,
            "A <= usize::MAX, B > usize::MAX",
        );
        kani::cover(a_rem == 0 || b_rem == 0, "empty wide side");
        let z =
            Zip::new(WideTrustedLenIter::<u8>::new(a_rem), WideTrustedLenIter::<u8>::new(b_rem));
        kani::assert(
            z.a.kani_iter_is_specialized_outside() && z.b.kani_iter_is_specialized_outside(),
            "WideTrustedLenIter uses specialized KaniIterInv",
        );
        let _ = Iterator::fold(z, 0u8, |acc, (x, y)| acc.wrapping_add(x).wrapping_add(y));
    }

    #[kani::proof]
    fn check_zip_spec_fold_wide_unit() {
        let a_rem: u128 = kani::any();
        let b_rem: u128 = kani::any();
        kani::cover(
            a_rem > usize::MAX as u128 && b_rem > usize::MAX as u128,
            "ZST both > usize::MAX (more == true)",
        );
        let z =
            Zip::new(WideTrustedLenIter::<()>::new(a_rem), WideTrustedLenIter::<()>::new(b_rem));
        let _ = Iterator::fold(z, 0usize, |acc, ((), ())| acc.wrapping_add(1));
    }

    #[kani::proof]
    fn check_zip_spec_fold_wide_tracked_drop() {
        let a_rem: u128 = kani::any();
        let b_rem: u128 = kani::any();
        kani::cover(
            a_rem > usize::MAX as u128 && b_rem > usize::MAX as u128,
            "TrackedDrop both > usize::MAX (more == true)",
        );
        let z = Zip::new(
            WideTrustedLenIter::<TrackedDrop>::new(a_rem),
            WideTrustedLenIter::<TrackedDrop>::new(b_rem),
        );
        let _ = Iterator::fold(z, 0usize, |acc, (a, b)| {
            drop(a);
            drop(b);
            acc.wrapping_add(1)
        });
    }

    // -------------------------------------------------------------------------
    // 6b. Repo-wide non-regression proofs for `Zip::nth` / `Zip::super_nth` across
    //     unrelated core iterators (`Range<usize>`, `slice::IterMut`,
    //     `array::IntoIter`, `iter::Empty`, and an unlisted pointer-free iterator).
    // -------------------------------------------------------------------------
    #[kani::proof]
    fn check_zip_nth_range_usize() {
        let a1: usize = kani::any();
        let a2: usize = kani::any();
        let b1: usize = kani::any();
        let b2: usize = kani::any();
        let mut z = (a1..a2).zip(b1..b2);
        let n: usize = kani::any();
        let rem = cmp::min(a2.saturating_sub(a1), b2.saturating_sub(b1));
        kani::cover(n < rem && n > 16, "Range<usize> zip nth in-bounds");
        kani::cover(n >= rem, "Range<usize> zip nth out-of-bounds");
        let res = Iterator::nth(&mut z, n);
        kani::assert(res.is_some() == (n < rem), "Range<usize> zip nth matches len");
    }

    // Exercises the generic default `KaniIterInv` (`size_hint()`) path on both
    // `Zip::super_nth` and `Zip::spec_fold` for an unlisted pointer-free, niche-free
    // `TrustedLen` iterator. (Unlisted iterators carrying raw pointers or enum/niche
    // discriminants, such as `iter::Once` or `Map<slice::Iter, _>`, require a
    // `KaniIterInv` specialization and fail conservatively rather than passing unsoundly.)
    #[kani::proof]
    fn check_zip_nth_unlisted_custom_iter() {
        struct UnlistedZipIter {
            rem: usize,
        }
        impl Iterator for UnlistedZipIter {
            type Item = u8;
            fn next(&mut self) -> Option<u8> {
                if self.rem > 0 {
                    self.rem -= 1;
                    Some(kani::any())
                } else {
                    None
                }
            }
            fn size_hint(&self) -> (usize, Option<usize>) {
                (self.rem, Some(self.rem))
            }
        }
        let a_rem: usize = kani::any();
        let b_rem: usize = kani::any();
        let n: usize = kani::any();
        let mut z = UnlistedZipIter { rem: a_rem }.zip(UnlistedZipIter { rem: b_rem });
        kani::assert(
            !z.a.kani_iter_is_specialized_outside() && !z.b.kani_iter_is_specialized_outside(),
            "unlisted custom iter exercises non-breaking default KaniIterInv in super_nth",
        );
        let res = Iterator::nth(&mut z, n);
        kani::cover(res.is_some(), "unlisted super_nth returns Some");
        kani::cover(res.is_none(), "unlisted super_nth returns None");
    }

    #[kani::proof]
    fn check_zip_spec_fold_unlisted_trusted_len() {
        struct UnlistedTrustedIter {
            rem: usize,
        }
        impl Iterator for UnlistedTrustedIter {
            type Item = u8;
            fn next(&mut self) -> Option<u8> {
                if self.rem > 0 {
                    self.rem -= 1;
                    Some(kani::any())
                } else {
                    None
                }
            }
            fn size_hint(&self) -> (usize, Option<usize>) {
                (self.rem, Some(self.rem))
            }
        }
        unsafe impl crate::iter::TrustedLen for UnlistedTrustedIter {}

        let a_rem: usize = kani::any();
        let b_rem: usize = kani::any();
        kani::cover(a_rem > 100 && b_rem > 100, "unlisted TrustedLen spec_fold > 100");
        kani::cover(a_rem == 0 || b_rem == 0, "unlisted TrustedLen spec_fold empty");
        let z = Zip::new(UnlistedTrustedIter { rem: a_rem }, UnlistedTrustedIter { rem: b_rem });
        kani::assert(
            !z.a.kani_iter_is_specialized_outside() && !z.b.kani_iter_is_specialized_outside(),
            "unlisted TrustedLen iter exercises non-breaking default KaniIterInv in spec_fold",
        );
        let _ = Iterator::fold(z, 0u8, |acc, (x, y)| acc.wrapping_add(x ^ y));
    }

    #[kani::proof]
    fn check_zip_nth_slice_iter_mut_u8() {
        let mut a: [u8; 8] = kani::any();
        let mut b: [u8; 8] = kani::any();
        let alen: usize = kani::any();
        let blen: usize = kani::any();
        kani::assume(alen <= 8 && blen <= 8);
        let mut z = a[..alen].iter_mut().zip(b[..blen].iter_mut());
        let n: usize = kani::any();
        let rem = cmp::min(alen, blen);
        kani::cover(n < rem, "IterMut zip nth in-bounds");
        kani::cover(n >= rem, "IterMut zip nth out-of-bounds");
        let res = Iterator::nth(&mut z, n);
        kani::assert(res.is_some() == (n < rem), "IterMut zip nth matches len");
    }

    #[kani::proof]
    fn check_zip_nth_array_into_iter_u8() {
        let a: [u8; 4] = kani::any();
        let b: [u8; 6] = kani::any();
        let mut z = a.into_iter().zip(b.into_iter());
        kani::assert(
            z.a.kani_iter_is_specialized_outside() && z.b.kani_iter_is_specialized_outside(),
            "array::IntoIter uses specialized KaniIterInv",
        );
        let n: usize = kani::any();
        kani::cover(n < 4, "array::IntoIter zip nth in-bounds");
        kani::cover(n >= 4, "array::IntoIter zip nth out-of-bounds");
        // `array::IntoIter` implements `TrustedRandomAccessNoCoerce` (not `TrustedRandomAccess`),
        // so `Zip::nth` executes `super_nth`, whose safety loop invariant proves full memory safety
        // without over-constraining the loop counter `n`.
        let res = Iterator::nth(&mut z, n);
        kani::cover(res.is_some(), "array::IntoIter zip nth returns Some");
        kani::cover(res.is_none(), "array::IntoIter zip nth returns None");
    }

    #[kani::proof]
    fn check_zip_nth_empty_u8() {
        let mut z = crate::iter::empty::<u8>().zip(crate::iter::empty::<u8>());
        let n: usize = kani::any();
        kani::cover(n == 0, "empty zip nth 0");
        kani::cover(n > 10, "empty zip nth > 10");
        let res = Iterator::nth(&mut z, n);
        kani::assert(res.is_none(), "empty zip nth is always None");
    }

    // Mixed side-effect orientations for `Zip::next_back` (only one side has
    // `MAY_HAVE_SIDE_EFFECT = true`). Note: when ONLY the strictly shorter non-empty side
    // has `MAY_HAVE_SIDE_EFFECT = true`, `debug_assert_eq!(self.a.size(), self.b.size())`
    // triggers upstream debug-assertion bug `rust-lang/rust#161266` (a safe panic in debug
    // builds, not UB). Below we partition the entire domain cleanly:
    //   - `check_zip_next_back_mixed_{a,b}_effect_u8`: empty or side-effecting side >= other
    //   - `check_zip_next_back_mixed_{a,b}_shorter_panics`: strictly shorter non-empty
    //     side-effecting side (`#[kani::should_panic]`, no trailing `kani::assert(false)`).
    #[kani::proof]
    fn check_zip_next_back_mixed_a_effect_u8() {
        let a_buf = SymbolicSlice::<u8>::any();
        let b_buf = SymbolicSlice::<u8>::any();
        kani::assume(a_buf.len() == 0 || a_buf.len() >= b_buf.len());
        let mut z = Zip::new(SideEffectSliceIter::new(a_buf.as_slice()), b_buf.iter());
        kani::cover(a_buf.len() > b_buf.len() && z.len > 0, "mixed a-side-effect trim");
        kani::cover(a_buf.len() == 0 && b_buf.len() > 0, "mixed a-side-effect empty shorter a");
        kani::cover(z.len == 0, "mixed a-side-effect empty");
        let _ = DoubleEndedIterator::next_back(&mut z);
    }

    #[kani::proof]
    fn check_zip_next_back_mixed_b_effect_u8() {
        let a_buf = SymbolicSlice::<u8>::any();
        let b_buf = SymbolicSlice::<u8>::any();
        kani::assume(b_buf.len() == 0 || b_buf.len() >= a_buf.len());
        let mut z = Zip::new(a_buf.iter(), SideEffectSliceIter::new(b_buf.as_slice()));
        kani::cover(b_buf.len() > a_buf.len() && z.len > 0, "mixed b-side-effect trim");
        kani::cover(b_buf.len() == 0 && a_buf.len() > 0, "mixed b-side-effect empty shorter b");
        kani::cover(z.len == 0, "mixed b-side-effect empty");
        let _ = DoubleEndedIterator::next_back(&mut z);
    }

    #[kani::proof]
    #[kani::should_panic]
    fn check_zip_next_back_mixed_a_shorter_panics() {
        let a_buf = SymbolicSlice::<u8>::any();
        let b_buf = SymbolicSlice::<u8>::any();
        kani::assume(a_buf.len() > 0 && a_buf.len() < b_buf.len());
        let mut z = Zip::new(SideEffectSliceIter::new(a_buf.as_slice()), b_buf.iter());
        kani::cover(true, "excluded mixed a-shorter path reaches debug_assert_eq");
        let _ = DoubleEndedIterator::next_back(&mut z);
    }

    #[kani::proof]
    #[kani::should_panic]
    fn check_zip_next_back_mixed_b_shorter_panics() {
        let a_buf = SymbolicSlice::<u8>::any();
        let b_buf = SymbolicSlice::<u8>::any();
        kani::assume(b_buf.len() > 0 && b_buf.len() < a_buf.len());
        let mut z = Zip::new(a_buf.iter(), SideEffectSliceIter::new(b_buf.as_slice()));
        kani::cover(true, "excluded mixed b-shorter path reaches debug_assert_eq");
        let _ = DoubleEndedIterator::next_back(&mut z);
    }

    // -------------------------------------------------------------------------
    // 7. Owned `needs_drop` items (`Cloned<SideEffectSliceIter<'_, TrackedDrop>>`)
    //    exercising `Zip::next_back` trim-loop drops, `Zip::nth` prefix drops,
    //    `Zip::fold`, `Zip::next`, `ZipImpl::get_unchecked`, and panicking drop.
    // -------------------------------------------------------------------------
    #[kani::proof]
    fn check_zip_next_back_owned_drop() {
        let a_buf = SymbolicSlice::<TrackedDrop>::any();
        let b_buf = SymbolicSlice::<TrackedDrop>::any();
        let mut z = Zip::new(
            SideEffectSliceIter::new(a_buf.as_slice()).cloned(),
            SideEffectSliceIter::new(b_buf.as_slice()).cloned(),
        );
        let cur: usize = kani::any();
        kani::assume(cur <= z.len);
        z.index = cur;
        let a_sz = z.a.size();
        let b_sz = z.b.size();
        let old_len = z.len;
        kani::cover(cur < old_len && a_sz > b_sz, "owned-drop next_back trims longer A");
        kani::cover(cur < old_len && b_sz > a_sz, "owned-drop next_back trims longer B");
        kani::cover(cur == old_len, "owned-drop next_back exhausted");
        let res = DoubleEndedIterator::next_back(&mut z);
        drop(res);
    }

    // Exercises `Zip::next_back` backward trimming (`MAY_HAVE_SIDE_EFFECT = true`)
    // directly over real `core::slice::Iter::cloned()` (verifying `kani_matches_subrange`
    // handles `end_or_len` decrement cleanly when `a.len() != b.len()`).
    #[kani::proof]
    fn check_zip_next_back_real_slice_cloned_u8() {
        let a_buf = SymbolicSlice::<u8>::any();
        let b_buf = SymbolicSlice::<u8>::any();
        let mut z = Zip::new(a_buf.iter().cloned(), b_buf.iter().cloned());
        kani::assert(
            z.a.kani_iter_is_specialized_outside() && z.b.kani_iter_is_specialized_outside(),
            "Cloned<slice::Iter> uses specialized KaniIterInv",
        );
        let cur: usize = kani::any();
        kani::assume(cur <= z.len);
        z.index = cur;
        let a_sz = z.a.size();
        let b_sz = z.b.size();
        let old_len = z.len;
        kani::cover(cur < old_len && a_sz > b_sz, "real Cloned<slice::Iter> trims longer A");
        kani::cover(cur < old_len && b_sz > a_sz, "real Cloned<slice::Iter> trims longer B");
        kani::cover(cur < old_len && a_sz == b_sz, "real Cloned<slice::Iter> equal lengths");
        kani::cover(cur == old_len, "real Cloned<slice::Iter> exhausted");
        let res = DoubleEndedIterator::next_back(&mut z);
        kani::assert(res.is_some() == (cur < old_len), "next_back Some iff cur < old_len");
    }

    #[kani::proof]
    fn check_zip_next_back_real_slice_cloned_nonzero() {
        let a_buf = SymbolicSlice::<NonZero<u8>>::any();
        let b_buf = SymbolicSlice::<NonZero<u8>>::any();
        let mut z = Zip::new(a_buf.iter().cloned(), b_buf.iter().cloned());
        let cur: usize = kani::any();
        kani::assume(cur <= z.len);
        z.index = cur;
        let a_sz = z.a.size();
        let b_sz = z.b.size();
        let old_len = z.len;
        kani::cover(cur < old_len && a_sz > b_sz, "real Cloned<slice::Iter<NonZero>> trims A");
        kani::cover(cur < old_len && b_sz > a_sz, "real Cloned<slice::Iter<NonZero>> trims B");
        let res = DoubleEndedIterator::next_back(&mut z);
        if let Some((x, y)) = res {
            kani::assert(x.get() != 0 && y.get() != 0, "valid NonZero pair");
        }
    }

    #[kani::proof]
    fn check_zip_nth_owned_drop() {
        let a_buf = SymbolicSlice::<TrackedDrop>::any();
        let b_buf = SymbolicSlice::<TrackedDrop>::any();
        let mut z = Zip::new(a_buf.iter().cloned(), b_buf.iter().cloned());
        let cur: usize = kani::any();
        kani::assume(cur <= z.len);
        z.index = cur;
        let n: usize = kani::any();
        let rem = z.len - cur;
        kani::cover(n < rem && n > 0, "owned-drop nth drops skipped prefix");
        kani::cover(n >= rem && rem > 0, "owned-drop nth exhausts iterator");
        let res = Iterator::nth(&mut z, n);
        drop(res);
    }

    #[kani::proof]
    fn check_zip_fold_owned_drop() {
        let a_buf = SymbolicSlice::<TrackedDrop>::any();
        let b_buf = SymbolicSlice::<TrackedDrop>::any();
        let z = Zip::new(
            SideEffectSliceIter::new(a_buf.as_slice()).cloned(),
            SideEffectSliceIter::new(b_buf.as_slice()).cloned(),
        );
        kani::cover(z.len > 100, "unbounded owned-drop zip fold");
        let _ = Iterator::fold(z, 0usize, |acc, (a, b)| {
            drop(a);
            drop(b);
            acc.wrapping_add(1)
        });
    }

    #[kani::proof]
    fn check_zip_next_owned_drop() {
        let a_buf = SymbolicSlice::<TrackedDrop>::any();
        let b_buf = SymbolicSlice::<TrackedDrop>::any();
        let mut z = Zip::new(
            SideEffectSliceIter::new(a_buf.as_slice()).cloned(),
            SideEffectSliceIter::new(b_buf.as_slice()).cloned(),
        );
        let cur: usize = kani::any();
        kani::assume(cur <= z.len);
        z.index = cur;
        kani::cover(cur < z.len, "owned-drop zip next Some");
        kani::cover(cur == z.len, "owned-drop zip next None");
        let res = Iterator::next(&mut z);
        drop(res);
    }

    #[kani::proof_for_contract(<Zip<crate::iter::Cloned<SideEffectSliceIter<'static, TrackedDrop>>, crate::iter::Cloned<SideEffectSliceIter<'static, TrackedDrop>>> as ZipImpl<crate::iter::Cloned<SideEffectSliceIter<'static, TrackedDrop>>, crate::iter::Cloned<SideEffectSliceIter<'static, TrackedDrop>>>>::get_unchecked)]
    fn check_zip_get_unchecked_owned_drop() {
        let a_buf = SymbolicSlice::<TrackedDrop>::any();
        let b_buf = SymbolicSlice::<TrackedDrop>::any();
        let mut z = Zip::new(
            SideEffectSliceIter::new(a_buf.as_slice()).cloned(),
            SideEffectSliceIter::new(b_buf.as_slice()).cloned(),
        );
        let cur: usize = kani::any();
        kani::assume(cur <= z.len);
        z.index = cur;
        let idx: usize = kani::any();
        kani::cover(idx < ZipImpl::size_hint(&z).0, "owned-drop get_unchecked in bounds");
        let pair = unsafe { ZipImpl::get_unchecked(&mut z, idx) };
        drop(pair);
    }

    // Forgets the returned pair so the `#[kani::should_panic]` obligation can ONLY be
    // satisfied by the trim-loop destructor (`self.a.next_back();` at line 444), not by
    // dropping `res` afterward. No trailing `kani::assert(false)` is placed after `forget`
    // because CBMC's loop-contract abstraction explores the post-loop exit branch
    // independently of the panicking loop-step branch; suppressing the trim destructor
    // produces 0 panics and fails `#[kani::should_panic]`.
    #[kani::proof]
    #[kani::should_panic]
    fn check_zip_next_back_owned_panicking_drop() {
        let a_buf = SymbolicSlice::<PanickingDrop>::any();
        let b_buf = SymbolicSlice::<PanickingDrop>::any();
        kani::assume(a_buf.len() > b_buf.len() && b_buf.len() > 0);
        let mut z = Zip::new(
            SideEffectSliceIter::new(a_buf.as_slice()).cloned(),
            SideEffectSliceIter::new(b_buf.as_slice()).cloned(),
        );
        kani::cover(true, "panicking-drop trim loop reached");
        let res = DoubleEndedIterator::next_back(&mut z);
        crate::mem::forget(res);
    }

    // Distinct per-element byte contents (`SymbolicSlice::any_distinct_u8`)
    #[kani::proof]
    fn check_zip_fold_distinct_u8() {
        let a_buf = SymbolicSlice::any_distinct_u8();
        let b_buf = SymbolicSlice::any_distinct_u8();
        let a_sl = a_buf.as_slice();
        let b_sl = b_buf.as_slice();
        kani::cover(a_sl.len() >= 2 && a_sl[0] != a_sl[1], "distinct adjacent bytes in A");
        kani::cover(b_sl.len() >= 2 && b_sl[0] != b_sl[1], "distinct adjacent bytes in B");
        let z = Zip::new(a_buf.iter(), b_buf.iter());
        let res = Iterator::fold(z, 0u8, |acc, (&x, &y)| acc.wrapping_add(x ^ y));
        crate::hint::black_box(res);
    }
}
