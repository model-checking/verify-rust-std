use safety::requires;

#[cfg(kani)]
use super::verify_common::{KaniFoldProgress, KaniIndexedLoop, KaniIterInv};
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
        // The indexed caller reaches this loop with a zero offset or an exhausted zip.
        // `prev` lets Kani check the first `next` before summarizing later iterations.
        #[safety::loop_invariant(
            n <= prev(n)
                && prev(n) <= on_entry(n)
                && self.index <= self.len
                && self.len == on_entry(self.len)
                && on_entry(self.index) <= self.index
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
        self.index <= self.len
            && self.len <= self.a.size().min(self.b.size())
            && idx < TrustedRandomAccessNoCoerce::size(self)
            && (TrustedRandomAccessNoCoerce::size(self) == self.len - self.index
                || (self.index == 0
                    && TrustedRandomAccessNoCoerce::size(self)
                        == self.a.size().min(self.b.size())))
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
        #[safety::loop_invariant({
            let a = on_entry(self.a.kani_indexed_token());
            let b = on_entry(self.b.kani_indexed_token());
            kani::index <= len
                && self.index <= a.remaining
                && len <= a.remaining - self.index
                && self.index <= b.remaining
                && len <= b.remaining - self.index
                && self.a.kani_indexed_valid(a, kani::index)
                && self.b.kani_indexed_valid(b, kani::index)
                && accum.kani_fold_progress(kani::index)
        })]
        #[cfg_attr(kani, kani::loop_modifies(
            &raw mut accum, self.a.kani_indexed_effects(), self.b.kani_indexed_effects(),
        ))]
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
            on_entry(self.index) <= self.index
                && self.index <= end
                && end <= self.len
                && (n == delta || end == self.len)
                && {
                    let a = on_entry(self.a.kani_backing_token());
                    let b = on_entry(self.b.kani_backing_token());
                    let skipped = self.index - on_entry(self.index);
                    self.len <= a.remaining
                        && self.len <= b.remaining
                        && self.a.kani_iter_valid(
                            a.after(0, skipped * self.a.kani_tracks_effects() as usize),
                        )
                        && self.b.kani_iter_valid(
                            b.after(0, skipped * self.b.kani_tracks_effects() as usize),
                        )
                }
        )]
        #[cfg_attr(kani, kani::loop_modifies(
            &raw mut self.index, self.a.kani_effect_counter(), self.b.kani_effect_counter(),
        ))]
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
                                && self.a.kani_iter_valid(
                                    on_entry(self.a.kani_backing_token()).after(
                                        kani::index,
                                        kani::index * self.a.kani_tracks_effects() as usize,
                                    ),
                                )
                        )]
                        #[cfg_attr(kani, kani::loop_modifies(
                            self.a.kani_back_cursor(), self.a.kani_effect_counter(),
                        ))]
                        for _ in 0..sz_a - old_len {
                            self.a.next_back();
                        }
                    }
                    if B::MAY_HAVE_SIDE_EFFECT && sz_b > old_len {
                        #[safety::loop_invariant(
                            kani::index <= sz_b - old_len
                                && self.b.kani_iter_valid(
                                    on_entry(self.b.kani_backing_token()).after(
                                        kani::index,
                                        kani::index * self.b.kani_tracks_effects() as usize,
                                    ),
                                )
                        )]
                        #[cfg_attr(kani, kani::loop_modifies(
                            self.b.kani_back_cursor(), self.b.kani_effect_counter(),
                        ))]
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
    use crate::iter::verify_common::{
        PanickingDrop, SideEffectSliceIter, SymbolicSlice, TrackedDrop,
    };
    use crate::{mem, ptr};

    mod unchecked {
        use super::*;
        use crate::iter::verify_common::{
            AlignedWord, AlignedZst, LargeElem, NoCoerceSliceIter, Padded,
        };
        use crate::iter::{Cloned, Iterator};
        use crate::slice::Iter as SliceIter;

        fn advance_front<A: Iterator, B: Iterator>(zip: &mut Zip<A, B>) -> usize {
            usize::from(kani::any::<bool>() && Iterator::next(zip).is_some())
        }

        fn arbitrary_valid_pure_position<A, B>(zip: &mut Zip<A, B>) -> usize
        where
            A: Iterator + TrustedRandomAccess,
            B: Iterator + TrustedRandomAccess,
        {
            // Pure TRA inputs keep their cursors untouched when Zip advances from either end,
            // so any `0 <= index <= len <= min(a.size(), b.size())` is a reachable receiver state.
            let capacity = zip.a.size().min(zip.b.size());
            zip.len = kani::any_where(|len| *len <= capacity);
            zip.index = kani::any_where(|index| *index <= zip.len);
            zip.index
        }

        fn advance_no_coerce<A: Iterator, B: Iterator>(zip: &mut Zip<A, B>) -> usize {
            let prefix = advance_front(zip);
            assert_eq!(zip.index, 0, "the no-coerce specialization advances its inputs");
            prefix
        }

        fn arbitrary_pure_position<A, B>(zip: &mut Zip<A, B>) {
            // Pure TRA inputs keep their cursors when Zip advances from either end.
            zip.len = kani::any();
            zip.index = kani::any();
        }

        fn assert_translated_index<A, B>(zip: &Zip<A, B>, idx: usize)
        where
            A: Iterator + TrustedRandomAccessNoCoerce,
            B: Iterator + TrustedRandomAccessNoCoerce,
        {
            let capacity = zip.a.size().min(zip.b.size());
            let remaining = TrustedRandomAccessNoCoerce::size(zip);
            assert!(
                zip.index <= zip.len
                    && zip.len <= capacity
                    && idx < remaining
                    && (remaining == zip.len - zip.index
                        || (zip.index == 0 && remaining == capacity)),
                "Zip's remaining length establishes the ZipImpl precondition",
            );
            assert!(
                zip.index.checked_add(idx).is_some_and(|i| i < zip.a.size() && i < zip.b.size()),
                "Zip's remaining length bounds the translated index in both inputs",
            );
        }

        fn cover_zip_access(a: usize, b: usize, prefix: usize, remaining: usize, idx: usize) {
            kani::cover(prefix == 0 && idx == 0, "first pair");
            kani::cover(prefix > 0 && idx == 0, "first pair after a forward step");
            kani::cover(idx == remaining - 1, "last pair");
            kani::cover(a < b && remaining > 100, "left input is shorter in a large zip");
            kani::cover(b < a && remaining > 100, "right input is shorter in a large zip");
        }

        macro_rules! check_zip_refs {
            (
                $outer:ident,
                $inner:ident,
                $source:ident,
                $left:ty,
                $right:ty,
                $outer_position:ident,
                $inner_position:ident,
                $full_cover:literal
                $(, $zst_edge:literal)?
            ) => {
                #[kani::proof_for_contract(
                    <Zip<$source<'static, $left>, $source<'static, $right>> as Iterator>
                        ::__iterator_get_unchecked
                )]
                fn $outer() {
                    check_zip_refs!(
                        @run $source, $left, $right, $outer_position, outer, $full_cover $(, $zst_edge)?
                    );
                }

                #[kani::proof_for_contract(
                    <Zip<$source<'static, $left>, $source<'static, $right>> as ZipImpl<
                        $source<'static, $left>, $source<'static, $right>
                    >>::get_unchecked
                )]
                fn $inner() {
                    check_zip_refs!(
                        @run $source, $left, $right, $inner_position, inner, $full_cover $(, $zst_edge)?
                    );
                }
            };
            (
                @run $source:ident, $left:ty, $right:ty, $position:ident, $which:ident,
                $full_cover:literal
                $(, $zst_edge:literal)?
            ) => {{
                type Left<'a> = $source<'a, $left>;
                type Right<'a> = $source<'a, $right>;
                type Adapter<'a> = Zip<Left<'a>, Right<'a>>;
                let (a, b) = SymbolicSlice::<$left>::any_pair::<$right>();
                let (a, b) = (a.as_slice(), b.as_slice());
                let mut zip: Adapter<'_> =
                    Zip::new(check_zip_refs!(@new $source, a), check_zip_refs!(@new $source, b));
                let advanced_prefix = check_zip_refs!(@position $position, zip);
                let (index, len) = (zip.index, zip.len);
                let size_before = check_zip_refs!(@size_before $which, zip);
                let idx: usize = kani::any();

                let (left, right) = check_zip_refs!(
                    @observe $source,
                    zip,
                    check_zip_refs!(@get $which, Adapter, Left, Right, zip, idx)
                );
                // For an arbitrary pure state the contract has now validated `zip.index`.
                // For no-coerce inputs the source cursors carry the prefix.
                let prefix = advanced_prefix.unwrap_or(zip.index);
                let size = Iterator::size_hint(&zip);
                assert_translated_index(&zip, idx);
                assert!(ptr::eq(left, &a[prefix + idx]));
                assert!(ptr::eq(right, &b[prefix + idx]));
                assert_eq!((zip.index, zip.len), (index, len));
                if let Some(size_before) = size_before {
                    assert_eq!(size, size_before);
                }
                if $full_cover {
                    cover_zip_access(a.len(), b.len(), prefix, size.0, idx);
                    check_zip_refs!(@cover_multi_step $position, a, b, prefix, len);
                } else {
                    kani::cover(size.0 > 100, "large zip");
                }
                $(kani::cover(
                    a.len() == usize::MAX
                        && b.len() == usize::MAX
                        && prefix + idx == usize::MAX - 1,
                    $zst_edge,
                );)?
            }};
            (@new SliceIter, $slice:ident) => {
                $slice.iter()
            };
            (@new $source:ident, $slice:ident) => {
                $source::new($slice)
            };
            (@position arbitrary_pure_position, $zip:ident) => {{
                arbitrary_pure_position(&mut $zip);
                None::<usize>
            }};
            (@position $position:ident, $zip:ident) => {
                Some($position(&mut $zip))
            };
            (@size_before outer, $zip:ident) => {
                Some(Iterator::size_hint(&$zip))
            };
            (@size_before inner, $zip:ident) => {
                None::<(usize, Option<usize>)>
            };
            (@get outer, $adapter:ident, $left:ident, $right:ident, $zip:ident, $idx:ident) => {
                // SAFETY: The target contract bounds the index by the remaining zip length.
                unsafe { <$adapter<'_> as Iterator>::__iterator_get_unchecked(&mut $zip, $idx) }
            };
            (@get inner, $adapter:ident, $left:ident, $right:ident, $zip:ident, $idx:ident) => {
                // SAFETY: The target contract constrains the zip state and the translated index.
                unsafe {
                    <$adapter<'_> as ZipImpl<$left<'_>, $right<'_>>>::get_unchecked(&mut $zip, $idx)
                }
            };
            (@observe SideEffectSliceIter, $zip:ident, $read:expr) => {{
                let a = $zip.a.kani_effect_count();
                let b = $zip.b.kani_effect_count();
                let pair = $read;
                assert_eq!($zip.a.kani_effect_count(), a + 1);
                assert_eq!($zip.b.kani_effect_count(), b + 1);
                pair
            }};
            (@observe $source:ident, $zip:ident, $read:expr) => {
                $read
            };
            (@cover_multi_step arbitrary_valid_pure_position, $a:ident, $b:ident, $prefix:ident, $len:ident) => {
                kani::cover(
                    $prefix > 1 && $a.len().min($b.len()) - $len > 1,
                    "multi-step front and back cursor positions",
                );
            };
            (@cover_multi_step arbitrary_pure_position, $a:ident, $b:ident, $prefix:ident, $len:ident) => {
                kani::cover(
                    $prefix > 1 && $a.len().min($b.len()) - $len > 1,
                    "multi-step front and back cursor positions",
                );
            };
            (@cover_multi_step $position:ident, $a:ident, $b:ident, $prefix:ident, $len:ident) => {};
        }

        check_zip_refs!(
            check_zip_iter_get_unchecked_unit,
            check_zip_impl_get_unchecked_unit,
            SliceIter,
            (),
            (),
            arbitrary_valid_pure_position,
            arbitrary_pure_position,
            true,
            "last pair at the maximum ZST length"
        );
        check_zip_refs!(
            check_zip_iter_get_unchecked_aligned_zst,
            check_zip_impl_get_unchecked_aligned_zst,
            SliceIter,
            AlignedZst,
            AlignedZst,
            arbitrary_valid_pure_position,
            arbitrary_pure_position,
            false
        );
        check_zip_refs!(
            check_zip_iter_get_unchecked_mixed,
            check_zip_impl_get_unchecked_mixed,
            SliceIter,
            u8,
            Padded,
            arbitrary_valid_pure_position,
            arbitrary_pure_position,
            true
        );
        check_zip_refs!(
            check_zip_iter_get_unchecked_strided,
            check_zip_impl_get_unchecked_strided,
            SliceIter,
            [u8; 3],
            AlignedWord,
            arbitrary_valid_pure_position,
            arbitrary_pure_position,
            false
        );
        check_zip_refs!(
            check_zip_iter_get_unchecked_large,
            check_zip_impl_get_unchecked_large,
            SliceIter,
            LargeElem,
            LargeElem,
            arbitrary_valid_pure_position,
            arbitrary_pure_position,
            false
        );
        check_zip_refs!(
            check_zip_iter_get_unchecked_side_effect,
            check_zip_impl_get_unchecked_side_effect,
            SideEffectSliceIter,
            u8,
            u8,
            advance_front,
            advance_front,
            true
        );
        check_zip_refs!(
            check_zip_iter_get_unchecked_no_coerce,
            check_zip_impl_get_unchecked_no_coerce,
            NoCoerceSliceIter,
            u8,
            u8,
            advance_no_coerce,
            advance_no_coerce,
            true
        );

        type Borrowed<'a> = SideEffectSliceIter<'a, TrackedDrop>;
        type Owned<'a> = Cloned<Borrowed<'a>>;
        type OwnedZip<'a> = Zip<Owned<'a>, Borrowed<'a>>;

        fn verify_owned_pair(
            access: impl for<'a> FnOnce(&mut OwnedZip<'a>, usize) -> (TrackedDrop, &'a TrackedDrop),
        ) {
            let (mut a, b) = SymbolicSlice::<TrackedDrop>::any_pair::<TrackedDrop>();
            let shortest = a.as_slice().len().min(b.as_slice().len());
            let prefix = usize::from(kani::any::<bool>());
            kani::assume(prefix <= shortest);
            let obs: usize = kani::any();
            let expected: TrackedDrop = kani::any();
            if obs < a.as_slice().len() {
                a.poke(obs, expected.clone());
            }

            let (a, b) = (a.as_slice(), b.as_slice());
            let mut zip: OwnedZip<'_> =
                SideEffectSliceIter::new(a).cloned().zip(SideEffectSliceIter::new(b));
            if prefix != 0 {
                assert!(Iterator::next(&mut zip).is_some(), "prefix advances by one pair");
            }
            let size = Iterator::size_hint(&zip);
            let a_effects = zip.a.kani_inner().kani_effect_count();
            let b_effects = zip.b.kani_effect_count();

            let idx: usize = kani::any();
            let (left, right) = access(&mut zip, idx);
            assert_translated_index(&zip, idx);
            assert!(ptr::eq(right, &b[prefix + idx]));
            assert!(left == a[prefix + idx]);
            if prefix + idx == obs {
                assert!(left == expected);
            }
            assert_eq!(zip.a.kani_inner().kani_effect_count(), a_effects + 1);
            assert_eq!(zip.b.kani_effect_count(), b_effects + 1);
            assert_eq!(zip.index, prefix);
            assert_eq!(Iterator::size_hint(&zip), size);
            cover_zip_access(a.len(), b.len(), prefix, size.0, idx);
        }

        #[kani::proof_for_contract(
            <Zip<
                Cloned<SideEffectSliceIter<'static, TrackedDrop>>,
                SideEffectSliceIter<'static, TrackedDrop>,
            > as Iterator>::__iterator_get_unchecked
        )]
        fn check_zip_iter_get_unchecked_cloned_drop() {
            verify_owned_pair(|zip, idx| {
                // SAFETY: The target contract bounds the index by the remaining zip length.
                unsafe { <OwnedZip<'_> as Iterator>::__iterator_get_unchecked(zip, idx) }
            });
        }

        #[kani::proof_for_contract(
            <Zip<
                Cloned<SideEffectSliceIter<'static, TrackedDrop>>,
                SideEffectSliceIter<'static, TrackedDrop>,
            > as ZipImpl<
                Cloned<SideEffectSliceIter<'static, TrackedDrop>>,
                SideEffectSliceIter<'static, TrackedDrop>,
            >>::get_unchecked
        )]
        fn check_zip_impl_get_unchecked_cloned_drop() {
            verify_owned_pair(|zip, idx| {
                // SAFETY: The target contract constrains the zip state and the translated index.
                unsafe {
                    <OwnedZip<'_> as ZipImpl<Owned<'_>, Borrowed<'_>>>::get_unchecked(zip, idx)
                }
            });
        }
    }

    fn indexed_zip<A, B>(a: A, b: B) -> (Zip<A, B>, usize)
    where
        A: Iterator + TrustedRandomAccess,
        B: Iterator + TrustedRandomAccess,
    {
        let capacity = a.size().min(b.size());
        let mut zip = Zip::new(a, b);
        // Keep the backing iterators and vary the forward and backward cursors.
        zip.len = kani::any_where(|len| *len <= capacity);
        zip.index = kani::any_where(|index| *index <= zip.len);
        (zip, capacity)
    }

    fn cover_zip_state(capacity: usize, index: usize, len: usize) {
        kani::cover(len < capacity, "a shortened zip");
        kani::cover(index > 0 && index < len, "nonzero index with items left");
        kani::cover(index == len && index > 0, "exhausted at a nonzero index");
    }

    fn cover_pairs(a_len: usize, b_len: usize, remaining: usize, full_cover: bool) {
        if full_cover {
            kani::cover(remaining == 0, "no pairs left");
            kani::cover(remaining > 0 && a_len < b_len, "left side is shorter");
            kani::cover(remaining > 0 && b_len < a_len, "right side is shorter");
            kani::cover(remaining > 100 && a_len == b_len, "long matching inputs");
        } else {
            kani::cover(remaining > 100, "long zip");
        }
    }

    macro_rules! check_zip_pairs {
        ($verify:ident, $iter:expr; $($name:ident: $left:ty, $right:ty, $full_cover:literal;)*) => {
            $(
                #[kani::proof]
                fn $name() {
                    let (a, b) = SymbolicSlice::<$left>::any_pair::<$right>();
                    let (a, b) = (a.as_slice(), b.as_slice());
                    $verify(($iter)(a), ($iter)(b), $full_cover, |i, left, right| {
                        assert!(ptr::eq(left, &a[i]) && ptr::eq(right, &b[i]));
                    });
                }
            )*
        };
    }

    fn distinct_byte_slice() -> SymbolicSlice<u8> {
        let mut input = SymbolicSlice::<u8>::any_valid();
        let len = input.as_slice().len();
        if len != 0 {
            // A symbolic slot can distinguish any two positions in the input.
            let slot = kani::any_where(|slot| *slot < len);
            input.poke(slot, kani::any());
        }
        input
    }

    macro_rules! check_zip_values {
        ($verify:ident, $cloned_drop:ident, $distinct_u8:ident, $min_rem:literal) => {
            #[kani::proof]
            fn $cloned_drop() {
                let (a, b) = SymbolicSlice::<TrackedDrop>::any_pair::<TrackedDrop>();
                let (a, b) = (a.as_slice(), b.as_slice());
                $verify(
                    SideEffectSliceIter::new(a).cloned(),
                    SideEffectSliceIter::new(b),
                    true,
                    |i, left, right| {
                        assert_eq!(left, a[i]);
                        assert!(ptr::eq(right, &b[i]));
                    },
                );
            }

            #[kani::proof]
            fn $distinct_u8() {
                let a = distinct_byte_slice();
                let b = distinct_byte_slice();
                let (a, b) = (a.as_slice(), b.as_slice());
                let (index, remaining) = $verify(a.iter(), b.iter(), true, |i, left, right| {
                    assert_eq!(*left, a[i]);
                    assert_eq!(*right, b[i]);
                });
                kani::cover(
                    remaining >= $min_rem
                        && index + 1 < a.len()
                        && index + 1 < b.len()
                        && a.len() > 100
                        && b.len() > 100
                        && a[index] != b[index]
                        && a[index] != a[index + 1]
                        && b[index] != b[index + 1],
                    "consumed pairs with distinct bytes within and across sources",
                );
            }
        };
    }

    mod fold {
        use super::*;
        use crate::iter::verify_common::{
            AlignedWord, AlignedZst, LargeElem, NoCoerceSliceIter, Padded, verify_fold_count,
        };

        fn verify_indexed_fold<A, B>(
            a: A,
            b: B,
            full_cover: bool,
            check: impl Fn(usize, A::Item, B::Item),
        ) -> (usize, usize)
        where
            A: Iterator + TrustedRandomAccess,
            B: Iterator + TrustedRandomAccess,
        {
            let (a_len, b_len) = (a.size(), b.size());
            let (zip, capacity) = indexed_zip(a, b);
            let (index, len) = (zip.index, zip.len);
            let remaining = len - index;
            verify_fold_count(zip, remaining, |offset, (left, right)| {
                check(index + offset, left, right);
            });
            if full_cover {
                cover_zip_state(capacity, index, len);
            }
            cover_pairs(a_len, b_len, remaining, full_cover);
            (index, remaining)
        }

        fn verify_no_coerce_fold<A, B>(
            a: A,
            b: B,
            full_cover: bool,
            check: impl Fn(usize, A::Item, B::Item),
        ) where
            A: Iterator + TrustedRandomAccessNoCoerce,
            B: Iterator + TrustedRandomAccessNoCoerce,
        {
            let (a_len, b_len) = (a.size(), b.size());
            let remaining = a_len.min(b_len);
            verify_fold_count(Zip::new(a, b), remaining, |i, (left, right)| check(i, left, right));
            cover_pairs(a_len, b_len, remaining, full_cover);
        }

        check_zip_pairs!(verify_indexed_fold, <[_]>::iter;
            check_zip_fold_unit: (), (), true;
            check_zip_fold_aligned_zst: AlignedZst, AlignedZst, false;
            check_zip_fold_u8: u8, u8, true;
            check_zip_fold_bool: bool, bool, false;
            check_zip_fold_nonzero: NonZero<u8>, NonZero<u8>, false;
            check_zip_fold_array3: [u8; 3], [u8; 3], false;
            check_zip_fold_padded: Padded, Padded, false;
            check_zip_fold_aligned_word: AlignedWord, AlignedWord, false;
            check_zip_fold_large: LargeElem, LargeElem, false;
            check_zip_fold_tracked_drop: TrackedDrop, TrackedDrop, false;
            check_zip_fold_mixed: u8, Padded, false;
        );

        check_zip_pairs!(verify_no_coerce_fold, NoCoerceSliceIter::new;
            check_zip_fold_no_coerce_unit: (), (), true;
            check_zip_fold_no_coerce_aligned_zst: AlignedZst, AlignedZst, false;
            check_zip_fold_no_coerce_u8: u8, u8, true;
            check_zip_fold_no_coerce_bool: bool, bool, false;
            check_zip_fold_no_coerce_nonzero: NonZero<u8>, NonZero<u8>, false;
            check_zip_fold_no_coerce_array3: [u8; 3], [u8; 3], false;
            check_zip_fold_no_coerce_padded: Padded, Padded, false;
            check_zip_fold_no_coerce_aligned_word: AlignedWord, AlignedWord, false;
            check_zip_fold_no_coerce_large: LargeElem, LargeElem, false;
            check_zip_fold_no_coerce_tracked_drop: TrackedDrop, TrackedDrop, false;
            check_zip_fold_no_coerce_mixed: u8, Padded, false;
        );

        check_zip_pairs!(verify_indexed_fold, SideEffectSliceIter::new;
            check_zip_fold_side_effect: u8, u8, true;
        );
        check_zip_values!(
            verify_indexed_fold,
            check_zip_fold_cloned_drop,
            check_zip_fold_distinct_u8,
            2
        );
    }

    mod next {
        use super::*;
        use crate::iter::verify_common::{AlignedWord, AlignedZst, LargeElem, Padded};

        fn verify_next<A, B>(
            a: A,
            b: B,
            full_cover: bool,
            check: impl FnOnce(usize, A::Item, B::Item),
        ) -> (usize, usize)
        where
            A: Iterator + TrustedRandomAccess,
            B: Iterator + TrustedRandomAccess,
        {
            let (a_len, b_len) = (a.size(), b.size());
            let (mut zip, capacity) = indexed_zip(a, b);
            let (index, len) = (zip.index, zip.len);
            let remaining = len - index;
            let a_effects = zip.a.kani_effect_count();
            let b_effects = zip.b.kani_effect_count();

            let pair = Iterator::next(&mut zip);
            assert_eq!(pair.is_some(), index < len);
            if let Some((left, right)) = pair {
                check(index, left, right);
            }
            let advanced = usize::from(index < len);
            assert_eq!(zip.index, index + advanced);
            assert_eq!(zip.len, len);
            assert_eq!(
                Iterator::size_hint(&zip),
                (remaining - advanced, Some(remaining - advanced))
            );
            assert!(zip.a.kani_effects_since(a_effects, advanced));
            assert!(zip.b.kani_effects_since(b_effects, advanced));
            if full_cover {
                cover_zip_state(capacity, index, len);
            }
            cover_pairs(a_len, b_len, remaining, full_cover);
            (index, remaining)
        }

        check_zip_pairs!(verify_next, <[_]>::iter;
            check_zip_next_front_unit: (), (), true;
            check_zip_next_front_aligned_zst: AlignedZst, AlignedZst, false;
            check_zip_next_front_u8: u8, u8, true;
            check_zip_next_front_bool: bool, bool, false;
            check_zip_next_front_nonzero: NonZero<u8>, NonZero<u8>, false;
            check_zip_next_front_array3: [u8; 3], [u8; 3], false;
            check_zip_next_front_padded: Padded, Padded, false;
            check_zip_next_front_aligned_word: AlignedWord, AlignedWord, false;
            check_zip_next_front_large: LargeElem, LargeElem, false;
            check_zip_next_front_tracked_drop: TrackedDrop, TrackedDrop, false;
            check_zip_next_front_mixed: u8, Padded, false;
        );

        check_zip_pairs!(verify_next, SideEffectSliceIter::new;
            check_zip_next_front_side_effect: u8, u8, true;
        );
        check_zip_values!(
            verify_next,
            check_zip_next_front_cloned_drop,
            check_zip_next_front_distinct_u8,
            1
        );
    }

    fn cloned_drop_pair(
        valid_lengths: impl FnOnce(usize, usize) -> bool,
        target_index: impl FnOnce(usize, usize) -> Option<usize>,
    ) -> (SymbolicSlice<TrackedDrop>, SymbolicSlice<u8>, NonZero<u8>) {
        let (mut a, b) = SymbolicSlice::<TrackedDrop>::any_pair::<u8>();
        let (a_len, b_len) = (a.as_slice().len(), b.as_slice().len());
        kani::assume(valid_lengths(a_len, b_len));
        let expected: NonZero<u8> = kani::any();
        if let Some(slot) = target_index(a_len, b_len) {
            a.poke(slot, TrackedDrop(expected));
        }
        (a, b, expected)
    }

    mod nth {
        use super::*;
        use crate::iter::verify_common::AlignedZst;

        fn verify_zip_nth<'a, T: 'a, A, B>(mut zip: Zip<A, B>, a: &'a [T], b: &'a [T], full: bool)
        where
            A: TrustedRandomAccess + Iterator<Item = &'a T>,
            B: TrustedRandomAccess + Iterator<Item = &'a T>,
        {
            if kani::any() {
                let _ = Iterator::next(&mut zip);
            }
            let index = zip.index;
            let rem = a.len().min(b.len()) - index;
            let n: usize = kani::any();
            let a_effects = zip.a.kani_effect_count();
            let b_effects = zip.b.kani_effect_count();
            let result = Iterator::nth(&mut zip, n);
            assert_eq!(result.is_some(), n < rem);
            if let Some((left, right)) = result {
                assert!(ptr::eq(left, &a[index + n]));
                assert!(ptr::eq(right, &b[index + n]));
            }
            let consumed = if n < rem { n + 1 } else { rem };
            assert_eq!(Iterator::size_hint(&zip).0, rem - consumed);
            assert!(zip.a.kani_effects_since(a_effects, consumed));
            assert!(zip.b.kani_effects_since(b_effects, consumed));
            if full {
                kani::cover(index > 0 && rem > 0, "nth after a forward step");
                kani::cover(rem == 0, "exhausted zip");
                kani::cover(n == 0 && rem > 0, "zero offset");
                kani::cover(n > 16 && n < rem && rem > 100, "unbounded skip within the zip");
                kani::cover(n == rem && rem > 0, "offset equals the remaining length");
                kani::cover(n > rem && n < usize::MAX, "offset exceeds the remaining length");
                kani::cover(n == usize::MAX, "maximum offset");
            } else {
                kani::cover(n > 16 && n < rem && rem > 100, "unbounded skip within the zip");
            }
            if mem::size_of::<T>() == 0 {
                kani::cover(
                    a.len() == usize::MAX
                        && b.len() == usize::MAX
                        && index == 0
                        && n == usize::MAX - 1,
                    "last pair at the maximum ZST length",
                );
            }
        }

        macro_rules! check_zip_nth {
            ($($name:ident: $ty:ty, $left:expr, $right:expr, $full:literal;)*) => {
                $(
                    #[kani::proof]
                    fn $name() {
                        let (a, b) = SymbolicSlice::<$ty>::any_pair::<$ty>();
                        let (a, b) = (a.as_slice(), b.as_slice());
                        verify_zip_nth(($left)(a).zip(($right)(b)), a, b, $full);
                    }
                )*
            };
        }

        check_zip_nth! {
            check_zip_nth_pure: u8, <[u8]>::iter, <[u8]>::iter, true;
            check_zip_nth_left: u8, SideEffectSliceIter::new, <[u8]>::iter, true;
            check_zip_nth_right: u8, <[u8]>::iter, SideEffectSliceIter::new, true;
            check_zip_nth_both: u8, SideEffectSliceIter::new, SideEffectSliceIter::new, true;
            check_zip_nth_unit: (), <[()]>::iter, <[()]>::iter, true;
            check_zip_nth_aligned_zst: AlignedZst, <[AlignedZst]>::iter, <[AlignedZst]>::iter, false;
            check_zip_nth_unit_both: (), SideEffectSliceIter::new, SideEffectSliceIter::new, true;
        }

        #[kani::proof]
        fn check_zip_nth_cloned_unit() {
            let (a, b) = SymbolicSlice::<()>::any_pair::<()>();
            let (a, b) = (a.as_slice(), b.as_slice());
            let len = a.len().min(b.len());
            let n: usize = kani::any();
            let mut zip = a.iter().cloned().zip(b.iter());
            let result = Iterator::nth(&mut zip, n);
            assert_eq!(result.is_some(), n < len);
            if let Some(((), borrowed)) = result {
                assert!(ptr::eq(borrowed, &b[n]));
            }
            assert_eq!(zip.len(), len.saturating_sub(n).saturating_sub(1));
            kani::cover(
                a.len() == usize::MAX && b.len() == usize::MAX && n == usize::MAX - 1,
                "cloned ZST reaches the last pair at maximum length",
            );
            kani::cover(n == usize::MAX, "maximum offset");
        }

        #[kani::proof]
        fn check_zip_nth_cloned_drop() {
            let n: usize = kani::any();
            let (a, b, expected) = cloned_drop_pair(
                |a_len, b_len| a_len != b_len,
                |a_len, b_len| (n < a_len.min(b_len)).then_some(n),
            );
            let (a, b) = (a.as_slice(), b.as_slice());
            let len = a.len().min(b.len());

            let mut zip = a.iter().cloned().zip(b.iter());
            let result = Iterator::nth(&mut zip, n);
            assert_eq!(result.is_some(), n < len);
            if let Some((owned, borrowed)) = result {
                assert_eq!(owned.0, expected);
                assert!(ptr::eq(borrowed, &b[n]));
            }
            assert_eq!(zip.len(), len.saturating_sub(n).saturating_sub(1));
            kani::cover(n > 16 && n < len && a.len() > b.len(), "long skipped cloned prefix");
            kani::cover(n < len && a.len() < b.len(), "shorter cloned input");
            kani::cover(n == usize::MAX, "maximum offset");
        }
    }

    mod next_back {
        use super::*;
        use crate::iter::verify_common::{AlignedZst, ValidFill};

        fn verify_zip_back_step<'a, T: 'a, A, B>(zip: &mut Zip<A, B>, a: &'a [T], b: &'a [T])
        where
            A: TrustedRandomAccess + DoubleEndedIterator<Item = &'a T> + ExactSizeIterator,
            B: TrustedRandomAccess + DoubleEndedIterator<Item = &'a T> + ExactSizeIterator,
        {
            let old_len = zip.len;
            let rem = zip.len();
            let result = DoubleEndedIterator::next_back(zip);
            assert_eq!(result.is_some(), rem > 0);
            if let Some((left, right)) = result {
                assert!(ptr::eq(left, &a[old_len - 1]));
                assert!(ptr::eq(right, &b[old_len - 1]));
            }
            assert_eq!(zip.len(), rem.saturating_sub(1));
        }

        fn verify_zip_next_back<'a, T: 'a, A, B>(
            mut zip: Zip<A, B>,
            a: &'a [T],
            b: &'a [T],
            cover_trim: impl FnOnce(usize, usize, usize),
        ) where
            A: TrustedRandomAccess + DoubleEndedIterator<Item = &'a T> + ExactSizeIterator,
            B: TrustedRandomAccess + DoubleEndedIterator<Item = &'a T> + ExactSizeIterator,
        {
            let shortest = a.len().min(b.len());
            // Debug builds require trim to equalize both backing lengths.
            #[cfg(debug_assertions)]
            kani::assume(
                (!A::MAY_HAVE_SIDE_EFFECT || B::MAY_HAVE_SIDE_EFFECT || a.len() >= b.len())
                    && (!B::MAY_HAVE_SIDE_EFFECT || A::MAY_HAVE_SIDE_EFFECT || b.len() >= a.len()),
            );
            zip.index = kani::any_where(|index| *index <= shortest);
            if kani::any() {
                let _ = Iterator::next(&mut zip);
            }
            let index = zip.index;
            let rem = shortest - index;

            let a_effects = zip.a.kani_effect_count();
            let b_effects = zip.b.kani_effect_count();
            verify_zip_back_step(&mut zip, a, b);
            verify_zip_back_step(&mut zip, a, b);
            let paired = rem.min(2);
            let a_trim = if rem != 0 { a.len() - shortest } else { 0 };
            let b_trim = if rem != 0 { b.len() - shortest } else { 0 };
            assert!(zip.a.kani_effects_since(a_effects, a_trim + paired));
            assert!(zip.b.kani_effects_since(b_effects, b_trim + paired));
            kani::cover(rem == 0, "exhausted zip");
            kani::cover(
                index > 16 && rem >= 2 && shortest > 100,
                "two back steps at a later index",
            );
            kani::cover(a.len() == b.len() && rem > 0, "matching lengths");
            if mem::size_of::<T>() == 0 {
                kani::cover(a.len() == usize::MAX && rem >= 2, "maximum ZST length");
            }
            cover_trim(a.len(), b.len(), rem);
        }

        macro_rules! check_zip_next_back {
            ($($name:ident: $ty:ty, $left:expr, $right:expr $(, $trim:ident)*;)*) => {
                $(
                    #[kani::proof]
                    fn $name() {
                        let (a, b) = SymbolicSlice::<$ty>::any_pair::<$ty>();
                        let (a, b) = (a.as_slice(), b.as_slice());
                        verify_zip_next_back(
                            ($left)(a).zip(($right)(b)),
                            a,
                            b,
                            |_a_len, _b_len, _rem| {
                                $(check_zip_next_back!(@trim $trim, _a_len, _b_len, _rem);)*
                            },
                        );
                    }
                )*
            };
            (@trim left, $a:ident, $b:ident, $rem:ident) => {
                kani::cover($rem > 0 && $a > $b && $a - $b > 16, "left trim loop")
            };
            (@trim right, $a:ident, $b:ident, $rem:ident) => {
                kani::cover($rem > 0 && $b > $a && $b - $a > 16, "right trim loop")
            };
            (@trim short_left, $a:ident, $b:ident, $rem:ident) => {
                #[cfg(not(debug_assertions))]
                kani::cover($rem >= 2 && $a < $b, "short side-effecting left takes two back steps")
            };
            (@trim short_right, $a:ident, $b:ident, $rem:ident) => {
                #[cfg(not(debug_assertions))]
                kani::cover($rem >= 2 && $b < $a, "short side-effecting right takes two back steps")
            };
        }

        check_zip_next_back! {
            check_zip_next_back_pure: u8, <[u8]>::iter, <[u8]>::iter;
            check_zip_next_back_left: u8, SideEffectSliceIter::new, <[u8]>::iter, left, short_left;
            check_zip_next_back_right: u8, <[u8]>::iter, SideEffectSliceIter::new, right, short_right;
            check_zip_next_back_both: u8, SideEffectSliceIter::new, SideEffectSliceIter::new, left, right;
            check_zip_next_back_unit: (), <[()]>::iter, <[()]>::iter;
            check_zip_next_back_aligned_zst: AlignedZst, <[AlignedZst]>::iter, <[AlignedZst]>::iter;
            check_zip_next_back_unit_both: (), SideEffectSliceIter::new, SideEffectSliceIter::new, left, right;
        }

        #[kani::proof]
        fn check_zip_next_back_cloned_unit() {
            let (a, b) = SymbolicSlice::<()>::any_pair::<()>();
            let (a, b) = (a.as_slice(), b.as_slice());
            kani::assume(!b.is_empty() && a.len() > b.len());
            let last = b.len() - 1;
            let mut zip = a.iter().cloned().zip(b.iter());
            let ((), borrowed) = DoubleEndedIterator::next_back(&mut zip).unwrap();
            assert!(ptr::eq(borrowed, &b[last]));
            assert_eq!(zip.a.len(), b.len());
            assert_eq!(zip.len(), last);
            kani::cover(
                a.len() == usize::MAX && a.len() - b.len() > 16 && b.len() > 100,
                "cloned ZST tail trimmed from maximum length",
            );
        }

        #[kani::proof]
        fn check_zip_next_back_cloned_drop() {
            let (a, b, expected) = cloned_drop_pair(
                |a_len, b_len| b_len != 0 && a_len > b_len,
                |_, b_len| Some(b_len - 1),
            );
            let (a, b) = (a.as_slice(), b.as_slice());
            let last = b.len() - 1;

            let mut zip = a.iter().cloned().zip(b.iter());
            let (owned, borrowed) = DoubleEndedIterator::next_back(&mut zip).unwrap();
            assert_eq!(owned.0, expected);
            assert!(ptr::eq(borrowed, &b[last]));
            assert_eq!(zip.a.len(), b.len());
            assert_eq!(zip.len(), last);
            kani::cover(a.len() - b.len() > 16 && b.len() > 100, "long cloned tail is trimmed");
        }

        fn short_side_inputs<T: ValidFill>() -> (SymbolicSlice<T>, SymbolicSlice<T>) {
            let (short, long) = SymbolicSlice::<T>::any_pair::<T>();
            kani::assume(
                !short.as_slice().is_empty() && short.as_slice().len() < long.as_slice().len(),
            );
            (short, long)
        }

        #[kani::proof]
        fn check_zip_next_back_owned() {
            let (short, long) = short_side_inputs::<NonZero<u8>>();
            let (short, long) = (short.as_slice(), long.as_slice());
            let source = SideEffectSliceIter::with_projection(long, |value| TrackedDrop(*value));
            let mut zip = source.zip(short.iter());
            let (owned, borrowed) = DoubleEndedIterator::next_back(&mut zip).unwrap();
            let last = short.len() - 1;
            assert_eq!(owned.0, long[last]);
            assert!(ptr::eq(borrowed, &short[last]));
            assert_eq!(zip.a.kani_effect_count(), long.len() - short.len() + 1);
            assert_eq!(zip.len(), last);
            kani::cover(short.len() > 100, "unequal nonempty lengths above 100");
        }

        #[kani::proof]
        #[kani::should_panic]
        fn check_zip_next_back_panicking_drop() {
            let (short, long) = short_side_inputs::<NonZero<u8>>();
            let source = SideEffectSliceIter::with_projection(long.as_slice(), |value| {
                PanickingDrop(*value)
            });
            let mut zip = source.zip(short.as_slice().iter());
            mem::forget(DoubleEndedIterator::next_back(&mut zip));
            kani::assert(false, "expected PanickingDrop in the trim loop");
        }

        #[cfg_attr(debug_assertions, allow(unused_variables))]
        fn verify_zip_short_side<'a, A, B>(mut zip: Zip<A, B>, a: &'a [u8], b: &'a [u8])
        where
            A: TrustedRandomAccess + DoubleEndedIterator<Item = &'a u8> + ExactSizeIterator,
            B: TrustedRandomAccess + DoubleEndedIterator<Item = &'a u8> + ExactSizeIterator,
        {
            #[cfg(debug_assertions)]
            {
                let _ = DoubleEndedIterator::next_back(&mut zip);
                kani::assert(false, "expected debug_assert_eq! panic");
            }
            #[cfg(not(debug_assertions))]
            {
                verify_zip_back_step(&mut zip, a, b);
                verify_zip_back_step(&mut zip, a, b);
                kani::cover(
                    a.len().min(b.len()) > 1,
                    "two pairs from a short side-effecting input",
                );
            }
        }

        #[kani::proof]
        #[cfg_attr(debug_assertions, kani::should_panic)]
        fn check_zip_next_back_short_left() {
            let (short, long) = short_side_inputs::<u8>();
            let (a, b) = (short.as_slice(), long.as_slice());
            verify_zip_short_side(SideEffectSliceIter::new(a).zip(b.iter()), a, b);
        }

        #[kani::proof]
        #[cfg_attr(debug_assertions, kani::should_panic)]
        fn check_zip_next_back_short_right() {
            let (short, long) = short_side_inputs::<u8>();
            let (a, b) = (long.as_slice(), short.as_slice());
            verify_zip_short_side(a.iter().zip(SideEffectSliceIter::new(b)), a, b);
        }
    }
}
