use crate::cmp;
use crate::fmt::{self, Debug};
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
        // n only decreases, so nth is provable at arbitrary length with no
        // unwind bound on this loop.
        #[cfg_attr(kani, kani::loop_invariant(n <= on_entry(n)))]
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
    // Precondition (verified by the mirrored kani::assume in verify::check_* below, not as a contract): idx < self.size_hint().0.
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
    // Precondition (verified by the mirrored kani::assume in verify::check_* below, not as a contract): self.index <= self.a.size() && idx < self.a.size() - self.index && self.index <= self.b.size() && idx < self.b.size() - self.index.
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
        // For TrustedRandomAccessNoCoerce iterators, get_unchecked is a
        // read-only operation, so sizes are preserved.
        // Safety of get_unchecked(i) is established by the pre-loop state:
        // len = min(a.size(), b.size()) - index, and get_unchecked adds index
        // back, so the actual index is always < both sizes.
        #[cfg_attr(kani, kani::loop_invariant(kani::index <= len))]
        #[cfg_attr(kani, kani::loop_modifies(&accum))]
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
        // The loop only advances index up to end; end <= len holds from
        // delta = min(n, len - index), and len/a/b are not written here, so
        // index stays a valid offset for the get_unchecked calls below.
        #[cfg_attr(kani, kani::loop_invariant(self.index <= end && end <= self.len))]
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
                        for _ in 0..sz_a - old_len {
                            self.a.next_back();
                        }
                    }
                    if B::MAY_HAVE_SIDE_EFFECT && sz_b > old_len {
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
        let mut accum = init;
        loop {
            let (upper, more) = if let Some(upper) = ZipImpl::size_hint(&self).1 {
                (upper, false)
            } else {
                // Per TrustedLen contract a None upper bound means more than usize::MAX items
                (usize::MAX, true)
            };

            for _ in 0..upper {
                let pair =
                    // SAFETY: TrustedLen guarantees that at least `upper` many items are available
                    // therefore we know they can't be None
                    unsafe { (self.a.next().unwrap_unchecked(), self.b.next().unwrap_unchecked()) };
                accum = f(accum, pair);
            }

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

    // --- Unsafe functions ---

    // __iterator_get_unchecked (delegates to ZipImpl::get_unchecked)
    #[kani::proof]
    fn check_zip_iterator_get_unchecked_u8() {
        const MAX_LEN: usize = 256;
        let arr_a: [u8; MAX_LEN] = kani::any();
        let arr_b: [u8; MAX_LEN] = kani::any();
        let slice_a = kani::slice::any_slice_of_array(&arr_a);
        let slice_b = kani::slice::any_slice_of_array(&arr_b);
        let mut zip = Zip::new(slice_a.iter(), slice_b.iter());
        let idx: usize = kani::any();
        kani::assume(idx < Iterator::size_hint(&zip).0);
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let _ = unsafe { zip.__iterator_get_unchecked(idx) };
    }

    #[kani::proof]
    fn check_zip_iterator_get_unchecked_unit() {
        const MAX_LEN: usize = isize::MAX as usize;
        let arr_a: [(); MAX_LEN] = [(); MAX_LEN];
        let arr_b: [(); MAX_LEN] = [(); MAX_LEN];
        let slice_a = kani::slice::any_slice_of_array(&arr_a);
        let slice_b = kani::slice::any_slice_of_array(&arr_b);
        let mut zip = Zip::new(slice_a.iter(), slice_b.iter());
        let idx: usize = kani::any();
        kani::assume(idx < Iterator::size_hint(&zip).0);
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let _ = unsafe { zip.__iterator_get_unchecked(idx) };
    }

    // Arbitrary-length instantiation: `Range<usize>` is TrustedRandomAccess,
    // so both lengths are fully symbolic (no backing array to cap them).
    #[kani::proof]
    fn check_zip_iterator_get_unchecked_unbounded() {
        let n: usize = kani::any();
        let m: usize = kani::any();
        let mut zip = Zip::new(0..n, 0..m);
        let idx: usize = kani::any();
        kani::assume(idx < Iterator::size_hint(&zip).0);
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let (a, b) = unsafe { zip.__iterator_get_unchecked(idx) };
        assert_eq!(a, idx);
        assert_eq!(b, idx);
    }

    // --- Safe abstractions ---

    // next (TRA specialized — uses __iterator_get_unchecked internally)
    // next() makes a single get_unchecked call per invocation with no length-dependent
    // loop, so this harness covers the access over slices up to MAX_LEN.
    #[kani::proof]
    fn check_zip_next_u8() {
        const MAX_LEN: usize = 256;
        let arr_a: [u8; MAX_LEN] = kani::any();
        let arr_b: [u8; MAX_LEN] = kani::any();
        let slice_a = kani::slice::any_slice_of_array(&arr_a);
        let slice_b = kani::slice::any_slice_of_array(&arr_b);
        let mut zip = Zip::new(slice_a.iter(), slice_b.iter());
        let _ = Iterator::next(&mut zip);
    }

    // Arbitrary-length next: single TRA get_unchecked call, lengths fully symbolic.
    #[kani::proof]
    fn check_zip_next_unbounded() {
        let n: usize = kani::any();
        let m: usize = kani::any();
        let mut zip = Zip::new(0..n, 0..m);
        let _ = Iterator::next(&mut zip);
    }

    // Direct proof of the TrustedRandomAccess `get_unchecked` over arbitrary
    // reachable Zip state: `index` is havoced across its full valid range
    // (`index <= len`) instead of only the states next/nth/fold pass through.
    // The assume mirrors the `#[requires]` on `get_unchecked` (see the note
    // there); the asserts pin the returned pair to the source slices at the
    // internally offset position.
    #[kani::proof]
    fn check_zip_get_unchecked_arbitrary_state_u8() {
        const MAX_LEN: usize = 256;
        let arr_a: [u8; MAX_LEN] = kani::any();
        let arr_b: [u8; MAX_LEN] = kani::any();
        let slice_a = kani::slice::any_slice_of_array(&arr_a);
        let slice_b = kani::slice::any_slice_of_array(&arr_b);
        let mut zip = Zip::new(slice_a.iter(), slice_b.iter());
        let index: usize = kani::any();
        kani::assume(index <= zip.len);
        zip.index = index;
        let idx: usize = kani::any();
        kani::assume(
            zip.index <= slice_a.len()
                && idx < slice_a.len() - zip.index
                && zip.index <= slice_b.len()
                && idx < slice_b.len() - zip.index,
        );
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let (a, b) = unsafe { ZipImpl::get_unchecked(&mut zip, idx) };
        assert_eq!(*a, slice_a[index + idx]);
        assert_eq!(*b, slice_b[index + idx]);
    }

    // The same arbitrary-state proof at arbitrary length: `Range<usize>` inners,
    // so `index` AND both lengths are fully symbolic.
    #[kani::proof]
    fn check_zip_get_unchecked_arbitrary_state_unbounded() {
        let n: usize = kani::any();
        let m: usize = kani::any();
        let mut zip = Zip::new(0..n, 0..m);
        let index: usize = kani::any();
        kani::assume(index <= zip.len);
        zip.index = index;
        let idx: usize = kani::any();
        kani::assume(index <= n && idx < n - index && index <= m && idx < m - index);
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let (a, b) = unsafe { ZipImpl::get_unchecked(&mut zip, idx) };
        assert_eq!(a, index + idx);
        assert_eq!(b, index + idx);
    }

    // Side-effecting source: `Map<slice::Iter, _>` has MAY_HAVE_SIDE_EFFECT =
    // true, exercising the specialized Zip paths that the pure slice::Iter
    // sources skip.
    #[kani::proof]
    fn check_zip_next_sideeffect_source_u8() {
        const MAX_LEN: usize = 256;
        let arr_a: [u8; MAX_LEN] = kani::any();
        let arr_b: [u8; MAX_LEN] = kani::any();
        let slice_a = kani::slice::any_slice_of_array(&arr_a);
        let slice_b = kani::slice::any_slice_of_array(&arr_b);
        let mut zip = Zip::new(slice_a.iter().map(|&x| x), slice_b.iter());
        let _ = Iterator::next(&mut zip);
        let _ = Iterator::next(&mut zip);
    }

    // nth (TRA specialized -- an index-advance loop whose own get_unchecked
    // calls are live only for side-effecting sources, then super_nth -> next).
    // The two bounded harnesses here pin the Some/None boundary over
    // slice-backed sources under an explicit unwind bound; the two unbounded
    // harnesses after them cover arbitrary lengths and element values, carried
    // by the loop invariants on the advance loop and super_nth (Zip's own
    // index/len fields name the progress that generic inner-iterator state
    // could not).
    #[kani::proof]
    #[kani::unwind(8)]
    fn check_zip_nth_bounded_e2e() {
        const MAX_LEN: usize = 4;
        let arr_a: [u8; MAX_LEN] = kani::any();
        let arr_b: [u8; MAX_LEN] = kani::any();
        let slice_a = kani::slice::any_slice_of_array(&arr_a);
        let slice_b = kani::slice::any_slice_of_array(&arr_b);
        let len = cmp::min(slice_a.len(), slice_b.len());
        let mut zip = Zip::new(slice_a.iter(), slice_b.iter());
        let n: usize = kani::any();
        kani::assume(n <= MAX_LEN + 1);
        let res = Iterator::nth(&mut zip, n);
        assert_eq!(res.is_some(), n < len);
        kani::cover(res.is_some(), "nth hit: n within the zipped length");
        kani::cover(res.is_none(), "nth miss: n at or past the zipped length");
    }

    // Side-effecting source: Map's MAY_HAVE_SIDE_EFFECT = true makes nth's own
    // per-step get_unchecked calls live (that loop is dead code for pure
    // slice/Range sources).
    #[kani::proof]
    #[kani::unwind(8)]
    fn check_zip_nth_sideeffect_source_u8() {
        const MAX_LEN: usize = 4;
        let arr_a: [u8; MAX_LEN] = kani::any();
        let arr_b: [u8; MAX_LEN] = kani::any();
        let slice_a = kani::slice::any_slice_of_array(&arr_a);
        let slice_b = kani::slice::any_slice_of_array(&arr_b);
        let len = cmp::min(slice_a.len(), slice_b.len());
        let mut zip = Zip::new(slice_a.iter().map(|&x| x), slice_b.iter());
        let n: usize = kani::any();
        kani::assume(n <= MAX_LEN + 1);
        let res = Iterator::nth(&mut zip, n);
        assert_eq!(res.is_some(), n < len);
        kani::cover(res.is_some(), "nth hit: n within the zipped length");
        kani::cover(res.is_none(), "nth miss: n at or past the zipped length");
    }

    // Arbitrary-length nth over pure TRA sources (Range): both lengths and n
    // symbolic, no backing array, no unwind bound -- the advance loop is carried
    // by its loop invariant. Values double as the index (second source offset
    // by one so a swapped pair fails), pinning element correctness, not just
    // the Some/None boundary.
    #[kani::proof]
    fn check_zip_nth_unbounded_pure() {
        let a_len: usize = kani::any();
        let b_len: usize = kani::any();
        kani::assume(b_len < usize::MAX); // else 1..b_len+1 wraps to an empty range
        let n: usize = kani::any();
        let len = cmp::min(a_len, b_len);
        let mut zip = Zip::new(0..a_len, 1..b_len.wrapping_add(1));
        let res = Iterator::nth(&mut zip, n);
        assert_eq!(res.is_some(), n < len);
        if let Some((x, y)) = res {
            assert_eq!(x, n);
            assert_eq!(y, n + 1);
        }
        kani::cover(res.is_some(), "nth hit: n within the zipped length");
        kani::cover(res.is_none(), "nth miss: n at or past the zipped length");
    }

    // Side-effecting twin of the harness above: Map's MAY_HAVE_SIDE_EFFECT =
    // true makes the advance loop's per-step get_unchecked calls live, still
    // at arbitrary length with no unwind bound.
    #[kani::proof]
    fn check_zip_nth_unbounded_sideeffect() {
        let a_len: usize = kani::any();
        let b_len: usize = kani::any();
        kani::assume(b_len < usize::MAX); // else 1..b_len+1 wraps to an empty range
        let n: usize = kani::any();
        let len = cmp::min(a_len, b_len);
        let mut zip = Zip::new((0..a_len).map(|x| x), 1..b_len.wrapping_add(1));
        let res = Iterator::nth(&mut zip, n);
        assert_eq!(res.is_some(), n < len);
        if let Some((x, y)) = res {
            assert_eq!(x, n);
            assert_eq!(y, n + 1);
        }
        kani::cover(res.is_some(), "nth hit: n within the zipped length");
        kani::cover(res.is_none(), "nth miss: n at or past the zipped length");
    }

    // next_back (TRA specialized — uses __iterator_get_unchecked internally)
    // Single call on large array: next_back() makes one get_unchecked call per invocation.
    #[kani::proof]
    fn check_zip_next_back_u8() {
        const MAX_LEN: usize = 256;
        let arr_a: [u8; MAX_LEN] = kani::any();
        let arr_b: [u8; MAX_LEN] = kani::any();
        let slice_a = kani::slice::any_slice_of_array(&arr_a);
        let slice_b = kani::slice::any_slice_of_array(&arr_b);
        let mut zip = Zip::new(slice_a.iter(), slice_b.iter());
        let _ = DoubleEndedIterator::next_back(&mut zip);
    }

    // Arbitrary-length next_back. For TrustedRandomAccess inners without side
    // effects (Range here, slice::Iter above), the length-adjust drain loop is
    // dead (MAY_HAVE_SIDE_EFFECT guard), so next_back is a single get_unchecked at
    // symbolic length — covered unbounded for equal and unequal lengths by the two
    // harnesses below. The drain runs only for a side-effecting TRA inner; proving
    // get_unchecked safe after it rests on the inner's remaining count, the same
    // generic loop-invariant gap as spec_fold below (model-checking/kani#4993).
    #[kani::proof]
    fn check_zip_next_back_unbounded_equal_lengths() {
        let n: usize = kani::any();
        let mut zip = Zip::new(0..n, 0..n);
        let _ = DoubleEndedIterator::next_back(&mut zip);
    }

    // Unequal inner lengths exercise get_unchecked bounded by the shorter inner
    // (Zip's min-length tracking), a case the equal-length harness above cannot.
    #[kani::proof]
    fn check_zip_next_back_unbounded_unequal_lengths() {
        let n: usize = kani::any();
        let m: usize = kani::any();
        let mut zip = Zip::new(0..n, 0..m);
        let _ = DoubleEndedIterator::next_back(&mut zip);
    }

    // fold (TRANC specialized — uses get_unchecked in a loop)
    // Unbounded: the fold loop carries a source-level loop contract, so no
    // unwind cap is needed; the slice lengths are symbolic.
    #[kani::proof]
    fn check_zip_fold_unbounded_u8_u16() {
        const MAX_LEN: usize = 32;
        let arr_a: [u8; MAX_LEN] = kani::any();
        let arr_b: [u16; MAX_LEN] = kani::any();
        let sa = kani::slice::any_slice_of_array(&arr_a);
        let sb = kani::slice::any_slice_of_array(&arr_b);
        let z = sa.iter().zip(sb.iter());
        // Scalar accumulator (a ZST accumulator crashes CBMC's l2 renaming);
        // wrapping_add because the loop-head havoc makes accum arbitrary.
        let n = Iterator::fold(z, 0usize, |acc, _| acc.wrapping_add(1));
        kani::cover(n > 0, "fold consumed at least one pair");
    }

    // Arbitrary-length instantiation of the same TRA fold path: `Range<usize>`
    // is TrustedRandomAccess, so both lengths are fully symbolic (no backing
    // array to cap them). The slice-backed harness above is kept for concrete
    // pointer-dereference coverage.
    #[kani::proof]
    fn check_zip_fold_unbounded_ranges() {
        let n: usize = kani::any();
        let m: usize = kani::any();
        let z = (0..n).zip(0..m);
        let c = Iterator::fold(z, 0usize, |acc, _| acc.wrapping_add(1));
        kani::cover(c > 0, "fold consumed at least one pair");
    }

    // Minimal TrustedLen iterator with trivial state for spec_fold verification.
    struct CountDown(usize);
    impl Iterator for CountDown {
        type Item = u8;
        fn next(&mut self) -> Option<u8> {
            if self.0 > 0 {
                self.0 -= 1;
                Some(1)
            } else {
                None
            }
        }
        fn size_hint(&self) -> (usize, Option<usize>) {
            (self.0, Some(self.0))
        }
    }
    impl ExactSizeIterator for CountDown {}
    // SAFETY: size_hint() returns (n, Some(n)) and next() yields exactly n items.
    unsafe impl TrustedLen for CountDown {}

    // spec_fold (TrustedLen specialized — uses unwrap_unchecked)
    // End-to-end bounded harness: exercises the full TrustedLen spec_fold loop path.
    // A source-level loop contract on the inner for-loop is not expressible at the
    // pinned Kani: the contract must havoc the advanced iterators, and the fact that
    // makes unwrap_unchecked safe (remaining == upper - index, a TrustedLen property
    // of iterator state) cannot appear in a loop_invariant — it needs a size_hint
    // call on generic Self, and no field-level spelling exists for arbitrary
    // TrustedLen sources. Upstream capability gap (model-checking/kani#4993).
    #[kani::proof]
    #[kani::unwind(9)]
    fn check_zip_spec_fold() {
        const MAX_LEN: usize = 8;
        let len_a: u8 = kani::any();
        let len_b: u8 = kani::any();
        kani::assume(len_a as usize <= MAX_LEN);
        kani::assume(len_b as usize <= MAX_LEN);
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let zip = Zip::new(CountDown(len_a as usize), CountDown(len_b as usize));
        Iterator::fold(zip, (), |(), _| ());
    }

    #[kani::proof]
    fn check_zip_iterator_get_unchecked_char() {
        const MAX_LEN: usize = 50;
        let arr_a: [char; MAX_LEN] = kani::any();
        let arr_b: [char; MAX_LEN] = kani::any();
        let slice_a = kani::slice::any_slice_of_array(&arr_a);
        let slice_b = kani::slice::any_slice_of_array(&arr_b);
        let mut zip = Zip::new(slice_a.iter(), slice_b.iter());
        let idx: usize = kani::any();
        kani::assume(idx < Iterator::size_hint(&zip).0);
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let _ = unsafe { zip.__iterator_get_unchecked(idx) };
    }

    #[kani::proof]
    fn check_zip_iterator_get_unchecked_tup() {
        const MAX_LEN: usize = 50;
        let arr_a: [(char, u8); MAX_LEN] = kani::any();
        let arr_b: [(char, u8); MAX_LEN] = kani::any();
        let slice_a = kani::slice::any_slice_of_array(&arr_a);
        let slice_b = kani::slice::any_slice_of_array(&arr_b);
        let mut zip = Zip::new(slice_a.iter(), slice_b.iter());
        let idx: usize = kani::any();
        kani::assume(idx < Iterator::size_hint(&zip).0);
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let _ = unsafe { zip.__iterator_get_unchecked(idx) };
    }

    #[kani::proof]
    fn check_zip_next_char() {
        const MAX_LEN: usize = 50;
        let arr_a: [char; MAX_LEN] = kani::any();
        let arr_b: [char; MAX_LEN] = kani::any();
        let slice_a = kani::slice::any_slice_of_array(&arr_a);
        let slice_b = kani::slice::any_slice_of_array(&arr_b);
        let mut zip = Zip::new(slice_a.iter(), slice_b.iter());
        let _ = Iterator::next(&mut zip);
    }
}
