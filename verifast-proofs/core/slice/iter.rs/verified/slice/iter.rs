//! Definitions of a bunch of iterators for `[T]`.

#[macro_use] // import iterator! and forward_iterator!
mod macros;

use safety::{ensures, requires};

use super::{from_raw_parts, from_raw_parts_mut};
use crate::hint::assert_unchecked;
use crate::iter::{FusedIterator, TrustedLen, TrustedRandomAccess, TrustedRandomAccessNoCoerce};
#[cfg(kani)]
use crate::kani;
use crate::marker::PhantomData;
use crate::mem::{self, SizedTypeProperties};
use crate::num::NonZero;
use crate::ptr::{NonNull, without_provenance, without_provenance_mut};
use crate::ub_checks::Invariant;
use crate::{cmp, fmt};

#[stable(feature = "boxed_slice_into_iter", since = "1.80.0")]
impl<T> !Iterator for [T] {}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> IntoIterator for &'a [T] {
    type Item = &'a T;
    type IntoIter = Iter<'a, T>;

    fn into_iter(self) -> Iter<'a, T> {
        self.iter()
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> IntoIterator for &'a mut [T] {
    type Item = &'a mut T;
    type IntoIter = IterMut<'a, T>;

    fn into_iter(self) -> IterMut<'a, T> {
        self.iter_mut()
    }
}

/// Immutable slice iterator
///
/// This struct is created by the [`iter`] method on [slices].
///
/// # Examples
///
/// Basic usage:
///
/// ```
/// // First, we need a slice to call the `iter` method on:
/// let slice = &[1, 2, 3];
///
/// // Then we call `iter` on the slice to get the `Iter` iterator,
/// // and iterate over it:
/// for element in slice.iter() {
///     println!("{element}");
/// }
///
/// // This for loop actually already works without calling `iter`:
/// for element in slice {
///     println!("{element}");
/// }
/// ```
///
/// [`iter`]: slice::iter
/// [slices]: slice
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[rustc_diagnostic_item = "SliceIter"]
pub struct Iter<'a, T: 'a> {
    /// The pointer to the next element to return, or the past-the-end location
    /// if the iterator is empty.
    ///
    /// This address will be used for all ZST elements, never changed.
    ptr: NonNull<T>,
    /// For non-ZSTs, the non-null pointer to the past-the-end element.
    ///
    /// For ZSTs, this is `ptr::without_provenance_mut(len)`.
    end_or_len: *const T,
    _marker: PhantomData<&'a T>,
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<T: fmt::Debug> fmt::Debug for Iter<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Iter").field(&self.as_slice()).finish()
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T: Sync> Sync for Iter<'_, T> {}
#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T: Sync> Send for Iter<'_, T> {}

impl<'a, T> Iter<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a [T]) -> Self {
        let len = slice.len();
        let ptr: NonNull<T> = NonNull::from_ref(slice).cast();
        // SAFETY: Similar to `IterMut::new`.
        unsafe {
            let end_or_len =
                if T::IS_ZST { without_provenance(len) } else { ptr.as_ptr().add(len) };

            Self { ptr, end_or_len, _marker: PhantomData }
        }
    }

    /// Views the underlying data as a subslice of the original data.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// // First, we need a slice to call the `iter` method on:
    /// let slice = &[1, 2, 3];
    ///
    /// // Then we call `iter` on the slice to get the `Iter` iterator:
    /// let mut iter = slice.iter();
    /// // Here `as_slice` still returns the whole slice, so this prints "[1, 2, 3]":
    /// println!("{:?}", iter.as_slice());
    ///
    /// // Now, we call the `next` method to remove the first element from the iterator:
    /// iter.next();
    /// // Here the iterator does not contain the first element of the slice any more,
    /// // so `as_slice` only returns the last two elements of the slice,
    /// // and so this prints "[2, 3]":
    /// println!("{:?}", iter.as_slice());
    ///
    /// // The underlying slice has not been modified and still contains three elements,
    /// // so this prints "[1, 2, 3]":
    /// println!("{:?}", slice);
    /// ```
    #[must_use]
    #[stable(feature = "iter_to_slice", since = "1.4.0")]
    #[inline]
    pub fn as_slice(&self) -> &'a [T] {
        self.make_slice()
    }
}

iterator! {struct Iter -> *const T, &'a T, const, {/* no mut */}, as_ref, each_ref, {
    fn is_sorted_by<F>(self, mut compare: F) -> bool
    where
        Self: Sized,
        F: FnMut(&Self::Item, &Self::Item) -> bool,
    {
        self.as_slice().is_sorted_by(|a, b| compare(&a, &b))
    }
}}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T> Clone for Iter<'_, T> {
    #[inline]
    fn clone(&self) -> Self {
        Iter { ptr: self.ptr, end_or_len: self.end_or_len, _marker: self._marker }
    }
}

#[stable(feature = "slice_iter_as_ref", since = "1.13.0")]
impl<T> AsRef<[T]> for Iter<'_, T> {
    #[inline]
    fn as_ref(&self) -> &[T] {
        self.as_slice()
    }
}

#[unstable(feature = "ub_checks", issue = "none")]
impl<T> Invariant for Iter<'_, T> {
    /// An iterator can be safely used if its pointer can be read for its current length.
    ///
    /// If the type is a ZST or the encoded length is `0`, the only safety requirement is that
    /// its pointer is aligned (since zero-size access is always safe for aligned pointers).
    ///
    /// For other cases, we need to ensure that it is safe to read the memory between
    /// `self.ptr` and `self.end_or_len`.
    fn is_safe(&self) -> bool {
        let ty_size = crate::mem::size_of::<T>();
        // Use `abs_diff` since `end_or_len` may be smaller than `ptr` if `T` is a ZST.
        let distance = self.ptr.addr().get().abs_diff(self.end_or_len.addr());
        if ty_size == 0 || distance == 0 {
            self.ptr.is_aligned()
        } else {
            let slice_ptr: *const [T] =
                crate::ptr::from_raw_parts(self.ptr.as_ptr(), distance / ty_size);
            crate::ub_checks::same_allocation(self.ptr.as_ptr(), self.end_or_len)
                && self.ptr.addr().get() <= self.end_or_len.addr()
                && distance % ty_size == 0
                && crate::ub_checks::can_dereference(slice_ptr)
        }
    }
}

/// Mutable slice iterator.
///
/// This struct is created by the [`iter_mut`] method on [slices].
///
/// # Examples
///
/// Basic usage:
///
/// ```
/// // First, we need a slice to call the `iter_mut` method on:
/// let slice = &mut [1, 2, 3];
///
/// // Then we call `iter_mut` on the slice to get the `IterMut` iterator,
/// // iterate over it and increment each element value:
/// for element in slice.iter_mut() {
///     *element += 1;
/// }
///
/// // We now have "[2, 3, 4]":
/// println!("{slice:?}");
/// ```
///
/// [`iter_mut`]: slice::iter_mut
/// [slices]: slice
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct IterMut<'a, T: 'a> {
    /// The pointer to the next element to return, or the past-the-end location
    /// if the iterator is empty.
    ///
    /// This address will be used for all ZST elements, never changed.
    ptr: NonNull<T>,
    /// For non-ZSTs, the non-null pointer to the past-the-end element.
    ///
    /// For ZSTs, this is `ptr::without_provenance_mut(len)`.
    end_or_len: *mut T,
    _marker: PhantomData<&'a mut T>,
}

#[unstable(feature = "ub_checks", issue = "none")]
impl<T> Invariant for IterMut<'_, T> {
    /// This is similar to [Iter] with an extra write requirement.
    ///
    /// It must be safe to write in the memory interval between `self.ptr`
    /// and `self.end_or_len`.
    fn is_safe(&self) -> bool {
        let ty_size = crate::mem::size_of::<T>();
        let distance = self.ptr.addr().get().abs_diff(self.end_or_len.addr());
        if ty_size == 0 || distance == 0 {
            self.ptr.is_aligned()
        } else {
            let slice_ptr: *mut [T] =
                crate::ptr::from_raw_parts_mut(self.ptr.as_ptr(), distance / ty_size);
            crate::ub_checks::same_allocation(self.ptr.as_ptr(), self.end_or_len)
                && self.ptr.addr().get() <= self.end_or_len.addr()
                && distance % ty_size == 0
                && crate::ub_checks::can_dereference(slice_ptr)
                && crate::ub_checks::can_write(slice_ptr)
        }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<T: fmt::Debug> fmt::Debug for IterMut<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("IterMut").field(&self.make_slice()).finish()
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T: Sync> Sync for IterMut<'_, T> {}
#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T: Send> Send for IterMut<'_, T> {}

impl<'a, T> IterMut<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a mut [T]) -> Self {
        let len = slice.len();
        let ptr: NonNull<T> = NonNull::from_mut(slice).cast();
        // SAFETY: There are several things here:
        //
        // `ptr` has been obtained by `slice.as_ptr()` where `slice` is a valid
        // reference thus it is non-NUL and safe to use and pass to
        // `NonNull::new_unchecked` .
        //
        // Adding `slice.len()` to the starting pointer gives a pointer
        // at the end of `slice`. `end` will never be dereferenced, only checked
        // for direct pointer equality with `ptr` to check if the iterator is
        // done.
        //
        // In the case of a ZST, the end pointer is just the length.  It's never
        // used as a pointer at all, and thus it's fine to have no provenance.
        //
        // See the `next_unchecked!` and `is_empty!` macros as well as the
        // `post_inc_start` method for more information.
        unsafe {
            let end_or_len =
                if T::IS_ZST { without_provenance_mut(len) } else { ptr.as_ptr().add(len) };

            Self { ptr, end_or_len, _marker: PhantomData }
        }
    }

    /// Views the underlying data as a subslice of the original data.
    ///
    /// To avoid creating `&mut` references that alias, this is forced
    /// to consume the iterator.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// // First, we need a slice to call the `iter_mut` method on:
    /// let mut slice = &mut [1, 2, 3];
    ///
    /// // Then we call `iter_mut` on the slice to get the `IterMut` struct:
    /// let mut iter = slice.iter_mut();
    /// // Now, we call the `next` method to remove the first element of the iterator,
    /// // unwrap and dereference what we get from `next` and increase its value by 1:
    /// *iter.next().unwrap() += 1;
    /// // Here the iterator does not contain the first element of the slice any more,
    /// // so `into_slice` only returns the last two elements of the slice,
    /// // and so this prints "[2, 3]":
    /// println!("{:?}", iter.into_slice());
    /// // The underlying slice still contains three elements, but its first element
    /// // was increased by 1, so this prints "[2, 2, 3]":
    /// println!("{:?}", slice);
    /// ```
    #[must_use = "`self` will be dropped if the result is not used"]
    #[stable(feature = "iter_to_slice", since = "1.4.0")]
    pub fn into_slice(self) -> &'a mut [T] {
        // SAFETY: the iterator was created from a mutable slice with pointer
        // `self.ptr` and length `len!(self)`. This guarantees that all the prerequisites
        // for `from_raw_parts_mut` are fulfilled.
        unsafe { from_raw_parts_mut(self.ptr.as_ptr(), len!(self)) }
    }

    /// Views the underlying data as a subslice of the original data.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// // First, we need a slice to call the `iter_mut` method on:
    /// let slice = &mut [1, 2, 3];
    ///
    /// // Then we call `iter_mut` on the slice to get the `IterMut` iterator:
    /// let mut iter = slice.iter_mut();
    /// // Here `as_slice` still returns the whole slice, so this prints "[1, 2, 3]":
    /// println!("{:?}", iter.as_slice());
    ///
    /// // Now, we call the `next` method to remove the first element from the iterator
    /// // and increment its value:
    /// *iter.next().unwrap() += 1;
    /// // Here the iterator does not contain the first element of the slice any more,
    /// // so `as_slice` only returns the last two elements of the slice,
    /// // and so this prints "[2, 3]":
    /// println!("{:?}", iter.as_slice());
    ///
    /// // The underlying slice still contains three elements, but its first element
    /// // was increased by 1, so this prints "[2, 2, 3]":
    /// println!("{:?}", slice);
    /// ```
    #[must_use]
    #[stable(feature = "slice_iter_mut_as_slice", since = "1.53.0")]
    #[inline]
    pub fn as_slice(&self) -> &[T] {
        self.make_slice()
    }

    /// Views the underlying data as a mutable subslice of the original data.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// #![feature(slice_iter_mut_as_mut_slice)]
    ///
    /// let mut slice: &mut [usize] = &mut [1, 2, 3];
    ///
    /// // First, we get the iterator:
    /// let mut iter = slice.iter_mut();
    /// // Then, we get a mutable slice from it:
    /// let mut_slice = iter.as_mut_slice();
    /// // So if we check what the `as_mut_slice` method returned, we have "[1, 2, 3]":
    /// assert_eq!(mut_slice, &mut [1, 2, 3]);
    ///
    /// // We can use it to mutate the slice:
    /// mut_slice[0] = 4;
    /// mut_slice[2] = 5;
    ///
    /// // Next, we can move to the second element of the slice, checking that
    /// // it yields the value we just wrote:
    /// assert_eq!(iter.next(), Some(&mut 4));
    /// // Now `as_mut_slice` returns "[2, 5]":
    /// assert_eq!(iter.as_mut_slice(), &mut [2, 5]);
    /// ```
    #[must_use]
    // FIXME: Uncomment the `AsMut<[T]>` impl when this gets stabilized.
    #[unstable(feature = "slice_iter_mut_as_mut_slice", issue = "93079")]
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        // SAFETY: the iterator was created from a mutable slice with pointer
        // `self.ptr` and length `len!(self)`. This guarantees that all the prerequisites
        // for `from_raw_parts_mut` are fulfilled.
        unsafe { from_raw_parts_mut(self.ptr.as_ptr(), len!(self)) }
    }
}

#[stable(feature = "slice_iter_mut_as_slice", since = "1.53.0")]
impl<T> AsRef<[T]> for IterMut<'_, T> {
    #[inline]
    fn as_ref(&self) -> &[T] {
        self.as_slice()
    }
}

// #[stable(feature = "slice_iter_mut_as_mut_slice", since = "FIXME")]
// impl<T> AsMut<[T]> for IterMut<'_, T> {
//     fn as_mut(&mut self) -> &mut [T] {
//         self.as_mut_slice()
//     }
// }

iterator! {struct IterMut -> *mut T, &'a mut T, mut, {mut}, as_mut, each_mut, {}}

/// An internal abstraction over the splitting iterators, so that
/// splitn, splitn_mut etc can be implemented once.
#[doc(hidden)]
pub(super) trait SplitIter: DoubleEndedIterator {
    /// Marks the underlying iterator as complete, extracting the remaining
    /// portion of the slice.
    fn finish(&mut self) -> Option<Self::Item>;
}

/// An iterator over subslices separated by elements that match a predicate
/// function.
///
/// This struct is created by the [`split`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = [10, 40, 33, 20];
/// let mut iter = slice.split(|num| num % 3 == 0);
/// assert_eq!(iter.next(), Some(&[10, 40][..]));
/// assert_eq!(iter.next(), Some(&[20][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`split`]: slice::split
/// [slices]: slice
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct Split<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    // Used for `SplitWhitespace` and `SplitAsciiWhitespace` `as_str` methods
    pub(crate) v: &'a [T],
    pred: P,
    // Used for `SplitAsciiWhitespace` `as_str` method
    pub(crate) finished: bool,
}

impl<'a, T: 'a, P: FnMut(&T) -> bool> Split<'a, T, P> {
    #[inline]
    pub(super) fn new(slice: &'a [T], pred: P) -> Self {
        Self { v: slice, pred, finished: false }
    }
    /// Returns a slice which contains items not yet handled by split.
    /// # Example
    ///
    /// ```
    /// #![feature(split_as_slice)]
    /// let slice = [1,2,3,4,5];
    /// let mut split = slice.split(|v| v % 2 == 0);
    /// assert!(split.next().is_some());
    /// assert_eq!(split.as_slice(), &[3,4,5]);
    /// ```
    #[unstable(feature = "split_as_slice", issue = "96137")]
    pub fn as_slice(&self) -> &'a [T] {
        if self.finished { &[] } else { self.v }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<T: fmt::Debug, P> fmt::Debug for Split<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Split").field("v", &self.v).field("finished", &self.finished).finish()
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "rust1", since = "1.0.0")]
impl<T, P> Clone for Split<'_, T, P>
where
    P: Clone + FnMut(&T) -> bool,
{
    fn clone(&self) -> Self {
        Split { v: self.v, pred: self.pred.clone(), finished: self.finished }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T, P> Iterator for Split<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]> {
        if self.finished {
            return None;
        }

        match self.v.iter().position(|x| (self.pred)(x)) {
            None => self.finish(),
            Some(idx) => {
                let (left, right) =
                    // SAFETY: if v.iter().position returns Some(idx), that
                    // idx is definitely a valid index for v
                    unsafe { (self.v.get_unchecked(..idx), self.v.get_unchecked(idx + 1..)) };
                let ret = Some(left);
                self.v = right;
                ret
            }
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.finished {
            (0, Some(0))
        } else {
            // If the predicate doesn't match anything, we yield one slice.
            // If it matches every element, we yield `len() + 1` empty slices.
            (1, Some(self.v.len() + 1))
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T, P> DoubleEndedIterator for Split<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T]> {
        if self.finished {
            return None;
        }

        match self.v.iter().rposition(|x| (self.pred)(x)) {
            None => self.finish(),
            Some(idx) => {
                let (left, right) =
                    // SAFETY: if v.iter().rposition returns Some(idx), then
                    // idx is definitely a valid index for v
                    unsafe { (self.v.get_unchecked(..idx), self.v.get_unchecked(idx + 1..)) };
                let ret = Some(right);
                self.v = left;
                ret
            }
        }
    }
}

impl<'a, T, P> SplitIter for Split<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn finish(&mut self) -> Option<&'a [T]> {
        if self.finished {
            None
        } else {
            self.finished = true;
            Some(self.v)
        }
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl<T, P> FusedIterator for Split<'_, T, P> where P: FnMut(&T) -> bool {}

/// An iterator over subslices separated by elements that match a predicate
/// function. Unlike `Split`, it contains the matched part as a terminator
/// of the subslice.
///
/// This struct is created by the [`split_inclusive`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = [10, 40, 33, 20];
/// let mut iter = slice.split_inclusive(|num| num % 3 == 0);
/// assert_eq!(iter.next(), Some(&[10, 40, 33][..]));
/// assert_eq!(iter.next(), Some(&[20][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`split_inclusive`]: slice::split_inclusive
/// [slices]: slice
#[stable(feature = "split_inclusive", since = "1.51.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct SplitInclusive<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    v: &'a [T],
    pred: P,
    finished: bool,
}

impl<'a, T: 'a, P: FnMut(&T) -> bool> SplitInclusive<'a, T, P> {
    #[inline]
    pub(super) fn new(slice: &'a [T], pred: P) -> Self {
        let finished = slice.is_empty();
        Self { v: slice, pred, finished }
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<T: fmt::Debug, P> fmt::Debug for SplitInclusive<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SplitInclusive")
            .field("v", &self.v)
            .field("finished", &self.finished)
            .finish()
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<T, P> Clone for SplitInclusive<'_, T, P>
where
    P: Clone + FnMut(&T) -> bool,
{
    fn clone(&self) -> Self {
        SplitInclusive { v: self.v, pred: self.pred.clone(), finished: self.finished }
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<'a, T, P> Iterator for SplitInclusive<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]> {
        if self.finished {
            return None;
        }

        let idx =
            self.v.iter().position(|x| (self.pred)(x)).map(|idx| idx + 1).unwrap_or(self.v.len());
        if idx == self.v.len() {
            self.finished = true;
        }
        let ret = Some(&self.v[..idx]);
        self.v = &self.v[idx..];
        ret
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.finished {
            (0, Some(0))
        } else {
            // If the predicate doesn't match anything, we yield one slice.
            // If it matches every element, we yield `len()` one-element slices,
            // or a single empty slice.
            (1, Some(cmp::max(1, self.v.len())))
        }
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<'a, T, P> DoubleEndedIterator for SplitInclusive<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T]> {
        if self.finished {
            return None;
        }

        // The last index of self.v is already checked and found to match
        // by the last iteration, so we start searching a new match
        // one index to the left.
        let remainder = if self.v.is_empty() { &[] } else { &self.v[..(self.v.len() - 1)] };
        let idx = remainder.iter().rposition(|x| (self.pred)(x)).map(|idx| idx + 1).unwrap_or(0);
        if idx == 0 {
            self.finished = true;
        }
        let ret = Some(&self.v[idx..]);
        self.v = &self.v[..idx];
        ret
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<T, P> FusedIterator for SplitInclusive<'_, T, P> where P: FnMut(&T) -> bool {}

/// An iterator over the mutable subslices of the vector which are separated
/// by elements that match `pred`.
///
/// This struct is created by the [`split_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut v = [10, 40, 30, 20, 60, 50];
/// let iter = v.split_mut(|num| *num % 3 == 0);
/// ```
///
/// [`split_mut`]: slice::split_mut
/// [slices]: slice
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct SplitMut<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    v: &'a mut [T],
    pred: P,
    finished: bool,
}

impl<'a, T: 'a, P: FnMut(&T) -> bool> SplitMut<'a, T, P> {
    #[inline]
    pub(super) fn new(slice: &'a mut [T], pred: P) -> Self {
        Self { v: slice, pred, finished: false }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<T: fmt::Debug, P> fmt::Debug for SplitMut<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SplitMut").field("v", &self.v).field("finished", &self.finished).finish()
    }
}

impl<'a, T, P> SplitIter for SplitMut<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn finish(&mut self) -> Option<&'a mut [T]> {
        if self.finished {
            None
        } else {
            self.finished = true;
            Some(mem::take(&mut self.v))
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T, P> Iterator for SplitMut<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    type Item = &'a mut [T];

    #[inline]
    fn next(&mut self) -> Option<&'a mut [T]> {
        if self.finished {
            return None;
        }

        match self.v.iter().position(|x| (self.pred)(x)) {
            None => self.finish(),
            Some(idx) => {
                let tmp = mem::take(&mut self.v);
                // idx is the index of the element we are splitting on. We want to set self to the
                // region after idx, and return the subslice before and not including idx.
                // So first we split after idx
                let (head, tail) = tmp.split_at_mut(idx + 1);
                self.v = tail;
                // Then return the subslice up to but not including the found element
                Some(&mut head[..idx])
            }
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.finished {
            (0, Some(0))
        } else {
            // If the predicate doesn't match anything, we yield one slice.
            // If it matches every element, we yield `len() + 1` empty slices.
            (1, Some(self.v.len() + 1))
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T, P> DoubleEndedIterator for SplitMut<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<&'a mut [T]> {
        if self.finished {
            return None;
        }

        let idx_opt = {
            // work around borrowck limitations
            let pred = &mut self.pred;
            self.v.iter().rposition(|x| (*pred)(x))
        };
        match idx_opt {
            None => self.finish(),
            Some(idx) => {
                let tmp = mem::take(&mut self.v);
                let (head, tail) = tmp.split_at_mut(idx);
                self.v = head;
                Some(&mut tail[1..])
            }
        }
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl<T, P> FusedIterator for SplitMut<'_, T, P> where P: FnMut(&T) -> bool {}

/// An iterator over the mutable subslices of the vector which are separated
/// by elements that match `pred`. Unlike `SplitMut`, it contains the matched
/// parts in the ends of the subslices.
///
/// This struct is created by the [`split_inclusive_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut v = [10, 40, 30, 20, 60, 50];
/// let iter = v.split_inclusive_mut(|num| *num % 3 == 0);
/// ```
///
/// [`split_inclusive_mut`]: slice::split_inclusive_mut
/// [slices]: slice
#[stable(feature = "split_inclusive", since = "1.51.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct SplitInclusiveMut<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    v: &'a mut [T],
    pred: P,
    finished: bool,
}

impl<'a, T: 'a, P: FnMut(&T) -> bool> SplitInclusiveMut<'a, T, P> {
    #[inline]
    pub(super) fn new(slice: &'a mut [T], pred: P) -> Self {
        let finished = slice.is_empty();
        Self { v: slice, pred, finished }
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<T: fmt::Debug, P> fmt::Debug for SplitInclusiveMut<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SplitInclusiveMut")
            .field("v", &self.v)
            .field("finished", &self.finished)
            .finish()
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<'a, T, P> Iterator for SplitInclusiveMut<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    type Item = &'a mut [T];

    #[inline]
    fn next(&mut self) -> Option<&'a mut [T]> {
        if self.finished {
            return None;
        }

        let idx_opt = {
            // work around borrowck limitations
            let pred = &mut self.pred;
            self.v.iter().position(|x| (*pred)(x))
        };
        let idx = idx_opt.map(|idx| idx + 1).unwrap_or(self.v.len());
        if idx == self.v.len() {
            self.finished = true;
        }
        let tmp = mem::take(&mut self.v);
        let (head, tail) = tmp.split_at_mut(idx);
        self.v = tail;
        Some(head)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.finished {
            (0, Some(0))
        } else {
            // If the predicate doesn't match anything, we yield one slice.
            // If it matches every element, we yield `len()` one-element slices,
            // or a single empty slice.
            (1, Some(cmp::max(1, self.v.len())))
        }
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<'a, T, P> DoubleEndedIterator for SplitInclusiveMut<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<&'a mut [T]> {
        if self.finished {
            return None;
        }

        let idx_opt = if self.v.is_empty() {
            None
        } else {
            // work around borrowck limitations
            let pred = &mut self.pred;

            // The last index of self.v is already checked and found to match
            // by the last iteration, so we start searching a new match
            // one index to the left.
            let remainder = &self.v[..(self.v.len() - 1)];
            remainder.iter().rposition(|x| (*pred)(x))
        };
        let idx = idx_opt.map(|idx| idx + 1).unwrap_or(0);
        if idx == 0 {
            self.finished = true;
        }
        let tmp = mem::take(&mut self.v);
        let (head, tail) = tmp.split_at_mut(idx);
        self.v = head;
        Some(tail)
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<T, P> FusedIterator for SplitInclusiveMut<'_, T, P> where P: FnMut(&T) -> bool {}

/// An iterator over subslices separated by elements that match a predicate
/// function, starting from the end of the slice.
///
/// This struct is created by the [`rsplit`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = [11, 22, 33, 0, 44, 55];
/// let mut iter = slice.rsplit(|num| *num == 0);
/// assert_eq!(iter.next(), Some(&[44, 55][..]));
/// assert_eq!(iter.next(), Some(&[11, 22, 33][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`rsplit`]: slice::rsplit
/// [slices]: slice
#[stable(feature = "slice_rsplit", since = "1.27.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct RSplit<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    inner: Split<'a, T, P>,
}

impl<'a, T: 'a, P: FnMut(&T) -> bool> RSplit<'a, T, P> {
    #[inline]
    pub(super) fn new(slice: &'a [T], pred: P) -> Self {
        Self { inner: Split::new(slice, pred) }
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<T: fmt::Debug, P> fmt::Debug for RSplit<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RSplit")
            .field("v", &self.inner.v)
            .field("finished", &self.inner.finished)
            .finish()
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<T, P> Clone for RSplit<'_, T, P>
where
    P: Clone + FnMut(&T) -> bool,
{
    fn clone(&self) -> Self {
        RSplit { inner: self.inner.clone() }
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<'a, T, P> Iterator for RSplit<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]> {
        self.inner.next_back()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.inner.size_hint()
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<'a, T, P> DoubleEndedIterator for RSplit<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T]> {
        self.inner.next()
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<'a, T, P> SplitIter for RSplit<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn finish(&mut self) -> Option<&'a [T]> {
        self.inner.finish()
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<T, P> FusedIterator for RSplit<'_, T, P> where P: FnMut(&T) -> bool {}

/// An iterator over the subslices of the vector which are separated
/// by elements that match `pred`, starting from the end of the slice.
///
/// This struct is created by the [`rsplit_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut slice = [11, 22, 33, 0, 44, 55];
/// let iter = slice.rsplit_mut(|num| *num == 0);
/// ```
///
/// [`rsplit_mut`]: slice::rsplit_mut
/// [slices]: slice
#[stable(feature = "slice_rsplit", since = "1.27.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct RSplitMut<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    inner: SplitMut<'a, T, P>,
}

impl<'a, T: 'a, P: FnMut(&T) -> bool> RSplitMut<'a, T, P> {
    #[inline]
    pub(super) fn new(slice: &'a mut [T], pred: P) -> Self {
        Self { inner: SplitMut::new(slice, pred) }
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<T: fmt::Debug, P> fmt::Debug for RSplitMut<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RSplitMut")
            .field("v", &self.inner.v)
            .field("finished", &self.inner.finished)
            .finish()
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<'a, T, P> SplitIter for RSplitMut<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn finish(&mut self) -> Option<&'a mut [T]> {
        self.inner.finish()
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<'a, T, P> Iterator for RSplitMut<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    type Item = &'a mut [T];

    #[inline]
    fn next(&mut self) -> Option<&'a mut [T]> {
        self.inner.next_back()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.inner.size_hint()
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<'a, T, P> DoubleEndedIterator for RSplitMut<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<&'a mut [T]> {
        self.inner.next()
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<T, P> FusedIterator for RSplitMut<'_, T, P> where P: FnMut(&T) -> bool {}

/// An private iterator over subslices separated by elements that
/// match a predicate function, splitting at most a fixed number of
/// times.
#[derive(Debug)]
struct GenericSplitN<I> {
    iter: I,
    count: usize,
}

impl<T, I: SplitIter<Item = T>> Iterator for GenericSplitN<I> {
    type Item = T;

    #[inline]
    fn next(&mut self) -> Option<T> {
        match self.count {
            0 => None,
            1 => {
                self.count -= 1;
                self.iter.finish()
            }
            _ => {
                self.count -= 1;
                self.iter.next()
            }
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let (lower, upper_opt) = self.iter.size_hint();
        (
            cmp::min(self.count, lower),
            Some(upper_opt.map_or(self.count, |upper| cmp::min(self.count, upper))),
        )
    }
}

/// An iterator over subslices separated by elements that match a predicate
/// function, limited to a given number of splits.
///
/// This struct is created by the [`splitn`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = [10, 40, 30, 20, 60, 50];
/// let mut iter = slice.splitn(2, |num| *num % 3 == 0);
/// assert_eq!(iter.next(), Some(&[10, 40][..]));
/// assert_eq!(iter.next(), Some(&[20, 60, 50][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`splitn`]: slice::splitn
/// [slices]: slice
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct SplitN<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    inner: GenericSplitN<Split<'a, T, P>>,
}

impl<'a, T: 'a, P: FnMut(&T) -> bool> SplitN<'a, T, P> {
    #[inline]
    pub(super) fn new(s: Split<'a, T, P>, n: usize) -> Self {
        Self { inner: GenericSplitN { iter: s, count: n } }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<T: fmt::Debug, P> fmt::Debug for SplitN<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SplitN").field("inner", &self.inner).finish()
    }
}

/// An iterator over subslices separated by elements that match a
/// predicate function, limited to a given number of splits, starting
/// from the end of the slice.
///
/// This struct is created by the [`rsplitn`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = [10, 40, 30, 20, 60, 50];
/// let mut iter = slice.rsplitn(2, |num| *num % 3 == 0);
/// assert_eq!(iter.next(), Some(&[50][..]));
/// assert_eq!(iter.next(), Some(&[10, 40, 30, 20][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`rsplitn`]: slice::rsplitn
/// [slices]: slice
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct RSplitN<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    inner: GenericSplitN<RSplit<'a, T, P>>,
}

impl<'a, T: 'a, P: FnMut(&T) -> bool> RSplitN<'a, T, P> {
    #[inline]
    pub(super) fn new(s: RSplit<'a, T, P>, n: usize) -> Self {
        Self { inner: GenericSplitN { iter: s, count: n } }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<T: fmt::Debug, P> fmt::Debug for RSplitN<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RSplitN").field("inner", &self.inner).finish()
    }
}

/// An iterator over subslices separated by elements that match a predicate
/// function, limited to a given number of splits.
///
/// This struct is created by the [`splitn_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut slice = [10, 40, 30, 20, 60, 50];
/// let iter = slice.splitn_mut(2, |num| *num % 3 == 0);
/// ```
///
/// [`splitn_mut`]: slice::splitn_mut
/// [slices]: slice
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct SplitNMut<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    inner: GenericSplitN<SplitMut<'a, T, P>>,
}

impl<'a, T: 'a, P: FnMut(&T) -> bool> SplitNMut<'a, T, P> {
    #[inline]
    pub(super) fn new(s: SplitMut<'a, T, P>, n: usize) -> Self {
        Self { inner: GenericSplitN { iter: s, count: n } }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<T: fmt::Debug, P> fmt::Debug for SplitNMut<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SplitNMut").field("inner", &self.inner).finish()
    }
}

/// An iterator over subslices separated by elements that match a
/// predicate function, limited to a given number of splits, starting
/// from the end of the slice.
///
/// This struct is created by the [`rsplitn_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut slice = [10, 40, 30, 20, 60, 50];
/// let iter = slice.rsplitn_mut(2, |num| *num % 3 == 0);
/// ```
///
/// [`rsplitn_mut`]: slice::rsplitn_mut
/// [slices]: slice
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct RSplitNMut<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    inner: GenericSplitN<RSplitMut<'a, T, P>>,
}

impl<'a, T: 'a, P: FnMut(&T) -> bool> RSplitNMut<'a, T, P> {
    #[inline]
    pub(super) fn new(s: RSplitMut<'a, T, P>, n: usize) -> Self {
        Self { inner: GenericSplitN { iter: s, count: n } }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<T: fmt::Debug, P> fmt::Debug for RSplitNMut<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RSplitNMut").field("inner", &self.inner).finish()
    }
}

forward_iterator! { SplitN: T, &'a [T] }
forward_iterator! { RSplitN: T, &'a [T] }
forward_iterator! { SplitNMut: T, &'a mut [T] }
forward_iterator! { RSplitNMut: T, &'a mut [T] }

/// An iterator over overlapping subslices of length `size`.
///
/// This struct is created by the [`windows`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = ['r', 'u', 's', 't'];
/// let mut iter = slice.windows(2);
/// assert_eq!(iter.next(), Some(&['r', 'u'][..]));
/// assert_eq!(iter.next(), Some(&['u', 's'][..]));
/// assert_eq!(iter.next(), Some(&['s', 't'][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`windows`]: slice::windows
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct Windows<'a, T: 'a> {
    v: &'a [T],
    size: NonZero<usize>,
}

impl<'a, T: 'a> Windows<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a [T], size: NonZero<usize>) -> Self {
        Self { v: slice, size }
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "rust1", since = "1.0.0")]
impl<T> Clone for Windows<'_, T> {
    fn clone(&self) -> Self {
        Windows { v: self.v, size: self.size }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> Iterator for Windows<'a, T> {
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]> {
        if self.size.get() > self.v.len() {
            None
        } else {
            let ret = Some(&self.v[..self.size.get()]);
            self.v = &self.v[1..];
            ret
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.size.get() > self.v.len() {
            (0, Some(0))
        } else {
            let size = self.v.len() - self.size.get() + 1;
            (size, Some(size))
        }
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        let size = self.size.get();
        if let Some(rest) = self.v.get(n..)
            && let Some(nth) = rest.get(..size)
        {
            self.v = &rest[1..];
            Some(nth)
        } else {
            // setting length to 0 is cheaper than overwriting the pointer when assigning &[]
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }

    #[inline]
    fn last(self) -> Option<Self::Item> {
        if self.size.get() > self.v.len() {
            None
        } else {
            let start = self.v.len() - self.size.get();
            Some(&self.v[start..])
        }
    }

    #[cfg_attr(kani, kani::modifies())]
    #[requires(idx < self.len())]
    #[ensures(|result: &&'a [T]| {
        (result.len() == old(self.size.get()))
        && (result.as_ptr() == old(self.v.as_ptr()).wrapping_add(idx))
        && (self.v.len() == old(self.v.len()))
        && (self.v.as_ptr() == old(self.v.as_ptr()))
        && (self.size.get() == old(self.size.get()))
        && (crate::ub_checks::can_dereference(*result as *const [T]))
    })]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item {
        // SAFETY: since the caller guarantees that `i` is in bounds,
        // which means that `i` cannot overflow an `isize`, and the
        // slice created by `from_raw_parts` is a subslice of `self.v`
        // thus is guaranteed to be valid for the lifetime `'a` of `self.v`.
        unsafe { from_raw_parts(self.v.as_ptr().add(idx), self.size.get()) }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> DoubleEndedIterator for Windows<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.nth_back(0)
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        if let Some(end) = self.v.len().checked_sub(n)
            && let Some(start) = end.checked_sub(self.size.get())
        {
            let res = &self.v[start..end];
            self.v = &self.v[..end - 1];
            Some(res)
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T> ExactSizeIterator for Windows<'_, T> {}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for Windows<'_, T> {}

#[stable(feature = "fused", since = "1.26.0")]
impl<T> FusedIterator for Windows<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for Windows<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for Windows<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

/// An iterator over a slice in (non-overlapping) chunks (`chunk_size` elements at a
/// time), starting at the beginning of the slice.
///
/// When the slice len is not evenly divided by the chunk size, the last slice
/// of the iteration will be the remainder.
///
/// This struct is created by the [`chunks`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = ['l', 'o', 'r', 'e', 'm'];
/// let mut iter = slice.chunks(2);
/// assert_eq!(iter.next(), Some(&['l', 'o'][..]));
/// assert_eq!(iter.next(), Some(&['r', 'e'][..]));
/// assert_eq!(iter.next(), Some(&['m'][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`chunks`]: slice::chunks
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct Chunks<'a, T: 'a> {
    v: &'a [T],
    chunk_size: usize,
}

impl<'a, T: 'a> Chunks<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a [T], size: usize) -> Self {
        Self { v: slice, chunk_size: size }
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "rust1", since = "1.0.0")]
impl<T> Clone for Chunks<'_, T> {
    fn clone(&self) -> Self {
        Chunks { v: self.v, chunk_size: self.chunk_size }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> Iterator for Chunks<'a, T> {
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]> {
        if self.v.is_empty() {
            None
        } else {
            let chunksz = cmp::min(self.v.len(), self.chunk_size);
            let (fst, snd) = self.v.split_at(chunksz);
            self.v = snd;
            Some(fst)
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.v.is_empty() {
            (0, Some(0))
        } else {
            let n = self.v.len().div_ceil(self.chunk_size);
            (n, Some(n))
        }
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        if let Some(start) = n.checked_mul(self.chunk_size)
            && start < self.v.len()
        {
            let rest = &self.v[start..];
            let (chunk, rest) = rest.split_at(self.chunk_size.min(rest.len()));
            self.v = rest;
            Some(chunk)
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }

    #[inline]
    fn last(self) -> Option<Self::Item> {
        if self.v.is_empty() {
            None
        } else {
            let start = (self.v.len() - 1) / self.chunk_size * self.chunk_size;
            Some(&self.v[start..])
        }
    }

    #[cfg_attr(kani, kani::modifies())]
    #[requires(
        self.chunk_size > 0 && idx.checked_mul(self.chunk_size).is_some_and(|p| p < self.v.len())
    )]
    #[ensures(|result: &&'a [T]| {
        let lo = idx.wrapping_mul(self.chunk_size);
        let width = self.chunk_size.min(self.v.len().wrapping_sub(lo));
        (result.len() == width)
        && (result.as_ptr() == self.v.as_ptr().wrapping_add(lo))
        && (self.v.len() == old(self.v.len()))
        && (self.v.as_ptr() == old(self.v.as_ptr()))
        && (self.chunk_size == old(self.chunk_size))
        && (crate::ub_checks::can_dereference(*result as *const [T]))
    })]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item {
        let start = idx * self.chunk_size;
        // SAFETY: the caller guarantees that `i` is in bounds,
        // which means that `start` must be in bounds of the
        // underlying `self.v` slice, and we made sure that `len`
        // is also in bounds of `self.v`. Thus, `start` cannot overflow
        // an `isize`, and the slice constructed by `from_raw_parts`
        // is a subslice of `self.v` which is guaranteed to be valid
        // for the lifetime `'a` of `self.v`.
        unsafe {
            let len = cmp::min(self.v.len().unchecked_sub(start), self.chunk_size);
            from_raw_parts(self.v.as_ptr().add(start), len)
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> DoubleEndedIterator for Chunks<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T]> {
        if self.v.is_empty() {
            None
        } else {
            let remainder = self.v.len() % self.chunk_size;
            let chunksz = if remainder != 0 { remainder } else { self.chunk_size };
            // SAFETY: split_at_unchecked requires the argument be less than or
            // equal to the length. This is guaranteed, but subtle: `chunksz`
            // will always either be `self.v.len() % self.chunk_size`, which
            // will always evaluate to strictly less than `self.v.len()` (or
            // panic, in the case that `self.chunk_size` is zero), or it can be
            // `self.chunk_size`, in the case that the length is exactly
            // divisible by the chunk size.
            //
            // While it seems like using `self.chunk_size` in this case could
            // lead to a value greater than `self.v.len()`, it cannot: if
            // `self.chunk_size` were greater than `self.v.len()`, then
            // `self.v.len() % self.chunk_size` would return nonzero (note that
            // in this branch of the `if`, we already know that `self.v` is
            // non-empty).
            let (fst, snd) = unsafe { self.v.split_at_unchecked(self.v.len() - chunksz) };
            self.v = fst;
            Some(snd)
        }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        let len = self.len();
        if n < len {
            let start = (len - 1 - n) * self.chunk_size;
            let end = start + (self.v.len() - start).min(self.chunk_size);
            let nth_back = &self.v[start..end];
            self.v = &self.v[..start];
            Some(nth_back)
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T> ExactSizeIterator for Chunks<'_, T> {}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for Chunks<'_, T> {}

#[stable(feature = "fused", since = "1.26.0")]
impl<T> FusedIterator for Chunks<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for Chunks<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for Chunks<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

/// An iterator over a slice in (non-overlapping) mutable chunks (`chunk_size`
/// elements at a time), starting at the beginning of the slice.
///
/// When the slice len is not evenly divided by the chunk size, the last slice
/// of the iteration will be the remainder.
///
/// This struct is created by the [`chunks_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut slice = ['l', 'o', 'r', 'e', 'm'];
/// let iter = slice.chunks_mut(2);
/// ```
///
/// [`chunks_mut`]: slice::chunks_mut
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct ChunksMut<'a, T: 'a> {
    /// # Safety
    /// This slice pointer must point at a valid region of `T` with at least length `v.len()`. Normally,
    /// those requirements would mean that we could instead use a `&mut [T]` here, but we cannot
    /// because `__iterator_get_unchecked` needs to return `&mut [T]`, which guarantees certain aliasing
    /// properties that we cannot uphold if we hold on to the full original `&mut [T]`. Wrapping a raw
    /// slice instead lets us hand out non-overlapping `&mut [T]` subslices of the slice we wrap.
    v: *mut [T],
    chunk_size: usize,
    _marker: PhantomData<&'a mut T>,
}

impl<'a, T: 'a> ChunksMut<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a mut [T], size: usize) -> Self {
        Self { v: slice, chunk_size: size, _marker: PhantomData }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> Iterator for ChunksMut<'a, T> {
    type Item = &'a mut [T];

    #[inline]
    fn next(&mut self) -> Option<&'a mut [T]> {
        if self.v.is_empty() {
            None
        } else {
            let sz = cmp::min(self.v.len(), self.chunk_size);
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (head, tail) = unsafe { self.v.split_at_mut(sz) };
            self.v = tail;
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            Some(unsafe { &mut *head })
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.v.is_empty() {
            (0, Some(0))
        } else {
            let n = self.v.len().div_ceil(self.chunk_size);
            (n, Some(n))
        }
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<&'a mut [T]> {
        if let Some(start) = n.checked_mul(self.chunk_size)
            && start < self.v.len()
        {
            // SAFETY: `start < self.v.len()` ensures this is in bounds
            let (_, rest) = unsafe { self.v.split_at_mut(start) };
            // SAFETY: `.min(rest.len()` ensures this is in bounds
            let (chunk, rest) = unsafe { rest.split_at_mut(self.chunk_size.min(rest.len())) };
            self.v = rest;
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            Some(unsafe { &mut *chunk })
        } else {
            self.v = &mut [];
            None
        }
    }

    #[inline]
    fn last(self) -> Option<Self::Item> {
        if self.v.is_empty() {
            None
        } else {
            let start = (self.v.len() - 1) / self.chunk_size * self.chunk_size;
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            Some(unsafe { &mut *self.v.get_unchecked_mut(start..) })
        }
    }

    #[cfg_attr(kani, kani::modifies())]
    #[requires(
        self.chunk_size > 0 && idx.checked_mul(self.chunk_size).is_some_and(|p| p < self.v.len())
    )]
    #[ensures(|result: &&'a mut [T]| {
        let lo = idx.wrapping_mul(self.chunk_size);
        let width = self.chunk_size.min(self.v.len().wrapping_sub(lo));
        (result.len() == width)
        && (result.as_ptr() == self.v.as_mut_ptr().cast_const().wrapping_add(lo))
        && (self.v.len() == old(self.v.len()))
        && (self.v.as_mut_ptr().cast_const() == old(self.v.as_mut_ptr().cast_const()))
        && (self.chunk_size == old(self.chunk_size))
        && (crate::ub_checks::can_dereference(&**result as *const [T]))
        && (crate::ub_checks::can_write(crate::ptr::slice_from_raw_parts_mut(result.as_ptr().cast_mut(), result.len())))
    })]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item {
        let start = idx * self.chunk_size;
        // SAFETY: see comments for `Chunks::__iterator_get_unchecked` and `self.v`.
        //
        // Also note that the caller also guarantees that we're never called
        // with the same index again, and that no other methods that will
        // access this subslice are called, so it is valid for the returned
        // slice to be mutable.
        unsafe {
            let len = cmp::min(self.v.len().unchecked_sub(start), self.chunk_size);
            from_raw_parts_mut(self.v.as_mut_ptr().add(start), len)
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> DoubleEndedIterator for ChunksMut<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a mut [T]> {
        if self.v.is_empty() {
            None
        } else {
            let remainder = self.v.len() % self.chunk_size;
            let sz = if remainder != 0 { remainder } else { self.chunk_size };
            let len = self.v.len();
            // SAFETY: Similar to `Chunks::next_back`
            let (head, tail) = unsafe { self.v.split_at_mut_unchecked(len - sz) };
            self.v = head;
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            Some(unsafe { &mut *tail })
        }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        let len = self.len();
        if n < len {
            let start = (len - 1 - n) * self.chunk_size;
            let end = match start.checked_add(self.chunk_size) {
                Some(res) => cmp::min(self.v.len(), res),
                None => self.v.len(),
            };
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (temp, _tail) = unsafe { self.v.split_at_mut(end) };
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (head, nth_back) = unsafe { temp.split_at_mut(start) };
            self.v = head;
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            Some(unsafe { &mut *nth_back })
        } else {
            self.v = &mut [];
            None
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T> ExactSizeIterator for ChunksMut<'_, T> {}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for ChunksMut<'_, T> {}

#[stable(feature = "fused", since = "1.26.0")]
impl<T> FusedIterator for ChunksMut<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for ChunksMut<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for ChunksMut<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T> Send for ChunksMut<'_, T> where T: Send {}

#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T> Sync for ChunksMut<'_, T> where T: Sync {}

/// An iterator over a slice in (non-overlapping) chunks (`chunk_size` elements at a
/// time), starting at the beginning of the slice.
///
/// When the slice len is not evenly divided by the chunk size, the last
/// up to `chunk_size-1` elements will be omitted but can be retrieved from
/// the [`remainder`] function from the iterator.
///
/// This struct is created by the [`chunks_exact`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = ['l', 'o', 'r', 'e', 'm'];
/// let mut iter = slice.chunks_exact(2);
/// assert_eq!(iter.next(), Some(&['l', 'o'][..]));
/// assert_eq!(iter.next(), Some(&['r', 'e'][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`chunks_exact`]: slice::chunks_exact
/// [`remainder`]: ChunksExact::remainder
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "chunks_exact", since = "1.31.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct ChunksExact<'a, T: 'a> {
    v: &'a [T],
    rem: &'a [T],
    chunk_size: usize,
}

impl<'a, T> ChunksExact<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a [T], chunk_size: usize) -> Self {
        let rem = slice.len() % chunk_size;
        let fst_len = slice.len() - rem;
        // SAFETY: 0 <= fst_len <= slice.len() by construction above
        let (fst, snd) = unsafe { slice.split_at_unchecked(fst_len) };
        Self { v: fst, rem: snd, chunk_size }
    }

    /// Returns the remainder of the original slice that is not going to be
    /// returned by the iterator. The returned slice has at most `chunk_size-1`
    /// elements.
    ///
    /// # Example
    ///
    /// ```
    /// let slice = ['l', 'o', 'r', 'e', 'm'];
    /// let mut iter = slice.chunks_exact(2);
    /// assert_eq!(iter.remainder(), &['m'][..]);
    /// assert_eq!(iter.next(), Some(&['l', 'o'][..]));
    /// assert_eq!(iter.remainder(), &['m'][..]);
    /// assert_eq!(iter.next(), Some(&['r', 'e'][..]));
    /// assert_eq!(iter.remainder(), &['m'][..]);
    /// assert_eq!(iter.next(), None);
    /// assert_eq!(iter.remainder(), &['m'][..]);
    /// ```
    #[must_use]
    #[stable(feature = "chunks_exact", since = "1.31.0")]
    pub fn remainder(&self) -> &'a [T] {
        self.rem
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<T> Clone for ChunksExact<'_, T> {
    fn clone(&self) -> Self {
        ChunksExact { v: self.v, rem: self.rem, chunk_size: self.chunk_size }
    }
}

#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<'a, T> Iterator for ChunksExact<'a, T> {
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]> {
        self.v.split_at_checked(self.chunk_size).map(|(chunk, rest)| {
            self.v = rest;
            chunk
        })
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.v.len() / self.chunk_size;
        (n, Some(n))
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        if let Some(start) = n.checked_mul(self.chunk_size)
            && start < self.v.len()
        {
            self.v = &self.v[start..];
            self.next()
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }

    #[cfg_attr(kani, kani::modifies())]
    #[requires(
        self.chunk_size > 0
            && self.chunk_size <= self.v.len()
            && idx.checked_mul(self.chunk_size).is_some_and(|p| p <= self.v.len() - self.chunk_size)
    )]
    #[ensures(|result: &&'a [T]| {
        let lo = idx.wrapping_mul(self.chunk_size);
        let width = self.chunk_size;
        (result.len() == width)
        && (result.as_ptr() == self.v.as_ptr().wrapping_add(lo))
        && (self.v.len() == old(self.v.len()))
        && (self.v.as_ptr() == old(self.v.as_ptr()))
        && (self.chunk_size == old(self.chunk_size))
        && (self.rem.len() == old(self.rem.len()))
        && (self.rem.as_ptr() == old(self.rem.as_ptr()))
        && (crate::ub_checks::can_dereference(*result as *const [T]))
    })]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item {
        let start = idx * self.chunk_size;
        // SAFETY: mostly identical to `Chunks::__iterator_get_unchecked`.
        unsafe { from_raw_parts(self.v.as_ptr().add(start), self.chunk_size) }
    }
}

#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<'a, T> DoubleEndedIterator for ChunksExact<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T]> {
        if self.v.len() < self.chunk_size {
            None
        } else {
            let (fst, snd) = self.v.split_at(self.v.len() - self.chunk_size);
            self.v = fst;
            Some(snd)
        }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        let len = self.len();
        if n < len {
            let start = (len - 1 - n) * self.chunk_size;
            let end = start + self.chunk_size;
            let nth_back = &self.v[start..end];
            self.v = &self.v[..start];
            Some(nth_back)
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }
}

#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<T> ExactSizeIterator for ChunksExact<'_, T> {
    fn is_empty(&self) -> bool {
        self.v.is_empty()
    }
}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for ChunksExact<'_, T> {}

#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<T> FusedIterator for ChunksExact<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for ChunksExact<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for ChunksExact<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

/// An iterator over a slice in (non-overlapping) mutable chunks (`chunk_size`
/// elements at a time), starting at the beginning of the slice.
///
/// When the slice len is not evenly divided by the chunk size, the last up to
/// `chunk_size-1` elements will be omitted but can be retrieved from the
/// [`into_remainder`] function from the iterator.
///
/// This struct is created by the [`chunks_exact_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut slice = ['l', 'o', 'r', 'e', 'm'];
/// let iter = slice.chunks_exact_mut(2);
/// ```
///
/// [`chunks_exact_mut`]: slice::chunks_exact_mut
/// [`into_remainder`]: ChunksExactMut::into_remainder
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "chunks_exact", since = "1.31.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct ChunksExactMut<'a, T: 'a> {
    /// # Safety
    /// This slice pointer must point at a valid region of `T` with at least length `v.len()`. Normally,
    /// those requirements would mean that we could instead use a `&mut [T]` here, but we cannot
    /// because `__iterator_get_unchecked` needs to return `&mut [T]`, which guarantees certain aliasing
    /// properties that we cannot uphold if we hold on to the full original `&mut [T]`. Wrapping a raw
    /// slice instead lets us hand out non-overlapping `&mut [T]` subslices of the slice we wrap.
    v: *mut [T],
    rem: &'a mut [T], // The iterator never yields from here, so this can be unique
    chunk_size: usize,
    _marker: PhantomData<&'a mut T>,
}

impl<'a, T> ChunksExactMut<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a mut [T], chunk_size: usize) -> Self {
        let rem = slice.len() % chunk_size;
        let fst_len = slice.len() - rem;
        // SAFETY: 0 <= fst_len <= slice.len() by construction above
        let (fst, snd) = unsafe { slice.split_at_mut_unchecked(fst_len) };
        Self { v: fst, rem: snd, chunk_size, _marker: PhantomData }
    }

    /// Returns the remainder of the original slice that is not going to be
    /// returned by the iterator. The returned slice has at most `chunk_size-1`
    /// elements.
    #[must_use = "`self` will be dropped if the result is not used"]
    #[stable(feature = "chunks_exact", since = "1.31.0")]
    pub fn into_remainder(self) -> &'a mut [T] {
        self.rem
    }
}

#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<'a, T> Iterator for ChunksExactMut<'a, T> {
    type Item = &'a mut [T];

    #[inline]
    fn next(&mut self) -> Option<&'a mut [T]> {
        // Capture the slot before the match, just as the original closure does.
        let pair = unsafe { &mut *self.v }.split_at_mut_checked(self.chunk_size);
        let v = &mut self.v;
        match pair {
            Some(parts) => {
                let (chunk, rest) = parts;
                *v = rest;
                Some(chunk)
            }
            None => None,
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.v.len() / self.chunk_size;
        (n, Some(n))
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<&'a mut [T]> {
        if let Some(start) = n.checked_mul(self.chunk_size)
            && start < self.v.len()
        {
            // SAFETY: `start < self.v.len()`
            self.v = unsafe { self.v.split_at_mut(start).1 };
            self.next()
        } else {
            self.v = &mut [];
            None
        }
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }

    #[cfg_attr(kani, kani::modifies())]
    #[requires(
        self.chunk_size > 0
            && self.chunk_size <= self.v.len()
            && idx.checked_mul(self.chunk_size).is_some_and(|p| p <= self.v.len() - self.chunk_size)
    )]
    #[ensures(|result: &&'a mut [T]| {
        let lo = idx.wrapping_mul(self.chunk_size);
        let width = self.chunk_size;
        (result.len() == width)
        && (result.as_ptr() == self.v.as_mut_ptr().cast_const().wrapping_add(lo))
        && (self.v.len() == old(self.v.len()))
        && (self.v.as_mut_ptr().cast_const() == old(self.v.as_mut_ptr().cast_const()))
        && (self.chunk_size == old(self.chunk_size))
        && (self.rem.len() == old(self.rem.len()))
        && (self.rem.as_ptr() == old(self.rem.as_ptr()))
        && (crate::ub_checks::can_dereference(&**result as *const [T]))
        && (crate::ub_checks::can_write(crate::ptr::slice_from_raw_parts_mut(result.as_ptr().cast_mut(), result.len())))
    })]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item {
        let start = idx * self.chunk_size;
        // SAFETY: see comments for `Chunks::__iterator_get_unchecked` and `self.v`.
        unsafe { from_raw_parts_mut(self.v.as_mut_ptr().add(start), self.chunk_size) }
    }
}

#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<'a, T> DoubleEndedIterator for ChunksExactMut<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a mut [T]> {
        if self.v.len() < self.chunk_size {
            None
        } else {
            // SAFETY: This subtraction is inbounds because of the check above
            let (head, tail) = unsafe { self.v.split_at_mut(self.v.len() - self.chunk_size) };
            self.v = head;
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            Some(unsafe { &mut *tail })
        }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        let len = self.len();
        if n < len {
            let start = (len - 1 - n) * self.chunk_size;
            let end = start + self.chunk_size;
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (temp, _tail) = unsafe { mem::replace(&mut self.v, &mut []).split_at_mut(end) };
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (head, nth_back) = unsafe { temp.split_at_mut(start) };
            self.v = head;
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            Some(unsafe { &mut *nth_back })
        } else {
            self.v = &mut [];
            None
        }
    }
}

#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<T> ExactSizeIterator for ChunksExactMut<'_, T> {
    fn is_empty(&self) -> bool {
        self.v.is_empty()
    }
}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for ChunksExactMut<'_, T> {}

#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<T> FusedIterator for ChunksExactMut<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for ChunksExactMut<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for ChunksExactMut<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

#[stable(feature = "chunks_exact", since = "1.31.0")]
unsafe impl<T> Send for ChunksExactMut<'_, T> where T: Send {}

#[stable(feature = "chunks_exact", since = "1.31.0")]
unsafe impl<T> Sync for ChunksExactMut<'_, T> where T: Sync {}

/// A windowed iterator over a slice in overlapping chunks (`N` elements at a
/// time), starting at the beginning of the slice
///
/// This struct is created by the [`array_windows`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = [0, 1, 2, 3];
/// let mut iter = slice.array_windows::<2>();
/// assert_eq!(iter.next(), Some(&[0, 1]));
/// assert_eq!(iter.next(), Some(&[1, 2]));
/// assert_eq!(iter.next(), Some(&[2, 3]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`array_windows`]: slice::array_windows
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "array_windows", since = "1.94.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct ArrayWindows<'a, T: 'a, const N: usize> {
    v: &'a [T],
}

impl<'a, T: 'a, const N: usize> ArrayWindows<'a, T, N> {
    #[inline]
    pub(super) const fn new(slice: &'a [T]) -> Self {
        Self { v: slice }
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "array_windows", since = "1.94.0")]
impl<T, const N: usize> Clone for ArrayWindows<'_, T, N> {
    fn clone(&self) -> Self {
        Self { v: self.v }
    }
}

#[stable(feature = "array_windows", since = "1.94.0")]
impl<'a, T, const N: usize> Iterator for ArrayWindows<'a, T, N> {
    type Item = &'a [T; N];

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let ret = self.v.first_chunk();
        if ret.is_some() {
            self.v = &self.v[1..];
        }
        ret
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let size = self.v.len().saturating_sub(N - 1);
        (size, Some(size))
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        let idx = n.min(self.v.len());
        self.v = &self.v[idx..];
        self.next()
    }

    #[inline]
    fn last(self) -> Option<Self::Item> {
        self.v.last_chunk()
    }

    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item {
        // SAFETY: since the caller guarantees that `idx` is in bounds,
        // which means that `idx` cannot overflow an `isize`, and the
        // "slice" created by `cast_array` is a subslice of `self.v`
        // thus is guaranteed to be valid for the lifetime `'a` of `self.v`.
        unsafe { &*self.v.as_ptr().add(idx).cast_array() }
    }
}

#[stable(feature = "array_windows", since = "1.94.0")]
impl<'a, T, const N: usize> DoubleEndedIterator for ArrayWindows<'a, T, N> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T; N]> {
        let ret = self.v.last_chunk();
        if ret.is_some() {
            self.v = &self.v[..self.v.len() - 1];
        }
        ret
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<&'a [T; N]> {
        let idx = self.v.len().saturating_sub(n);
        self.v = &self.v[..idx];
        self.next_back()
    }
}

#[stable(feature = "array_windows", since = "1.94.0")]
impl<T, const N: usize> ExactSizeIterator for ArrayWindows<'_, T, N> {
    fn is_empty(&self) -> bool {
        self.v.len() < N
    }
}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T, const N: usize> TrustedLen for ArrayWindows<'_, T, N> {}

#[stable(feature = "array_windows", since = "1.94.0")]
impl<T, const N: usize> FusedIterator for ArrayWindows<'_, T, N> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<T, const N: usize> TrustedRandomAccess for ArrayWindows<'_, T, N> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<T, const N: usize> TrustedRandomAccessNoCoerce for ArrayWindows<'_, T, N> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

/// An iterator over a slice in (non-overlapping) chunks (`chunk_size` elements at a
/// time), starting at the end of the slice.
///
/// When the slice len is not evenly divided by the chunk size, the last slice
/// of the iteration will be the remainder.
///
/// This struct is created by the [`rchunks`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = ['l', 'o', 'r', 'e', 'm'];
/// let mut iter = slice.rchunks(2);
/// assert_eq!(iter.next(), Some(&['e', 'm'][..]));
/// assert_eq!(iter.next(), Some(&['o', 'r'][..]));
/// assert_eq!(iter.next(), Some(&['l'][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`rchunks`]: slice::rchunks
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "rchunks", since = "1.31.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct RChunks<'a, T: 'a> {
    v: &'a [T],
    chunk_size: usize,
}

impl<'a, T: 'a> RChunks<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a [T], size: usize) -> Self {
        Self { v: slice, chunk_size: size }
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "rchunks", since = "1.31.0")]
impl<T> Clone for RChunks<'_, T> {
    fn clone(&self) -> Self {
        RChunks { v: self.v, chunk_size: self.chunk_size }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> Iterator for RChunks<'a, T> {
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]> {
        if self.v.is_empty() {
            None
        } else {
            let idx = self.v.len().saturating_sub(self.chunk_size);
            // SAFETY: self.chunk_size() > 0, so 0 <= idx < self.v.len().
            // Thus `idx` is in-bounds for `self.v` and can be used as a valid argument for `split_at_mut_unchecked`.
            let (rest, chunk) = unsafe { self.v.split_at_unchecked(idx) };
            self.v = rest;
            Some(chunk)
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.v.is_empty() {
            (0, Some(0))
        } else {
            let n = self.v.len().div_ceil(self.chunk_size);
            (n, Some(n))
        }
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        if let Some(end) = n.checked_mul(self.chunk_size)
            && end < self.v.len()
        {
            let end = self.v.len() - end;
            let rest = &self.v[..end];
            let (rest, chunk) = rest.split_at(end.saturating_sub(self.chunk_size));
            self.v = rest;
            Some(chunk)
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }

    #[inline]
    fn last(self) -> Option<Self::Item> {
        if self.v.is_empty() {
            None
        } else {
            let rem = self.v.len() % self.chunk_size;
            let end = if rem == 0 { self.chunk_size } else { rem };
            Some(&self.v[0..end])
        }
    }

    #[cfg_attr(kani, kani::modifies())]
    #[requires(
        self.chunk_size > 0 && idx.checked_mul(self.chunk_size).is_some_and(|p| p < self.v.len())
    )]
    #[ensures(|result: &&'a [T]| {
        let end = self.v.len().wrapping_sub(idx.wrapping_mul(self.chunk_size));
        let lo = end.saturating_sub(self.chunk_size);
        let width = end.wrapping_sub(lo);
        (result.len() == width)
        && (result.as_ptr() == self.v.as_ptr().wrapping_add(lo))
        && (self.v.len() == old(self.v.len()))
        && (self.v.as_ptr() == old(self.v.as_ptr()))
        && (self.chunk_size == old(self.chunk_size))
        && (crate::ub_checks::can_dereference(*result as *const [T]))
    })]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item {
        let end = self.v.len() - idx * self.chunk_size;
        let start = end.saturating_sub(self.chunk_size);
        // SAFETY: mostly identical to `Chunks::__iterator_get_unchecked`.
        unsafe { from_raw_parts(self.v.as_ptr().add(start), end - start) }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> DoubleEndedIterator for RChunks<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T]> {
        if self.v.is_empty() {
            None
        } else {
            let remainder = self.v.len() % self.chunk_size;
            let chunksz = if remainder != 0 { remainder } else { self.chunk_size };
            // SAFETY: similar to Chunks::next_back
            let (fst, snd) = unsafe { self.v.split_at_unchecked(chunksz) };
            self.v = snd;
            Some(fst)
        }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        let len = self.len();
        if n < len {
            let offset_from_end = (len - 1 - n) * self.chunk_size;
            let end = self.v.len() - offset_from_end;
            let start = end.saturating_sub(self.chunk_size);
            let nth_back = &self.v[start..end];
            self.v = &self.v[end..];
            Some(nth_back)
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<T> ExactSizeIterator for RChunks<'_, T> {}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for RChunks<'_, T> {}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<T> FusedIterator for RChunks<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for RChunks<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for RChunks<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

/// An iterator over a slice in (non-overlapping) mutable chunks (`chunk_size`
/// elements at a time), starting at the end of the slice.
///
/// When the slice len is not evenly divided by the chunk size, the last slice
/// of the iteration will be the remainder.
///
/// This struct is created by the [`rchunks_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut slice = ['l', 'o', 'r', 'e', 'm'];
/// let iter = slice.rchunks_mut(2);
/// ```
///
/// [`rchunks_mut`]: slice::rchunks_mut
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "rchunks", since = "1.31.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct RChunksMut<'a, T: 'a> {
    /// # Safety
    /// This slice pointer must point at a valid region of `T` with at least length `v.len()`. Normally,
    /// those requirements would mean that we could instead use a `&mut [T]` here, but we cannot
    /// because `__iterator_get_unchecked` needs to return `&mut [T]`, which guarantees certain aliasing
    /// properties that we cannot uphold if we hold on to the full original `&mut [T]`. Wrapping a raw
    /// slice instead lets us hand out non-overlapping `&mut [T]` subslices of the slice we wrap.
    v: *mut [T],
    chunk_size: usize,
    _marker: PhantomData<&'a mut T>,
}

impl<'a, T: 'a> RChunksMut<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a mut [T], size: usize) -> Self {
        Self { v: slice, chunk_size: size, _marker: PhantomData }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> Iterator for RChunksMut<'a, T> {
    type Item = &'a mut [T];

    #[inline]
    fn next(&mut self) -> Option<&'a mut [T]> {
        if self.v.is_empty() {
            None
        } else {
            let idx = self.v.len().saturating_sub(self.chunk_size);
            // SAFETY: self.chunk_size() > 0, so 0 <= idx < self.v.len().
            // Thus `idx` is in-bounds for `self.v` and can be used as a valid argument for `split_at_mut_unchecked`.
            let (rest, chunk) = unsafe { self.v.split_at_mut_unchecked(idx) };
            self.v = rest;
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            Some(unsafe { &mut *chunk })
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.v.is_empty() {
            (0, Some(0))
        } else {
            let n = self.v.len().div_ceil(self.chunk_size);
            (n, Some(n))
        }
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<&'a mut [T]> {
        if let Some(end) = n.checked_mul(self.chunk_size)
            && end < self.v.len()
        {
            let end = self.v.len() - end;
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (rest, _) = unsafe { self.v.split_at_mut(end) };
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (rest, chunk) = unsafe { rest.split_at_mut(end.saturating_sub(self.chunk_size)) };
            self.v = rest;
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            Some(unsafe { &mut *chunk })
        } else {
            self.v = &mut [];
            None
        }
    }

    #[inline]
    fn last(self) -> Option<Self::Item> {
        if self.v.is_empty() {
            None
        } else {
            let rem = self.v.len() % self.chunk_size;
            let end = if rem == 0 { self.chunk_size } else { rem };
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            Some(unsafe { &mut *self.v.get_unchecked_mut(0..end) })
        }
    }

    #[cfg_attr(kani, kani::modifies())]
    #[requires(
        self.chunk_size > 0 && idx.checked_mul(self.chunk_size).is_some_and(|p| p < self.v.len())
    )]
    #[ensures(|result: &&'a mut [T]| {
        let end = self.v.len().wrapping_sub(idx.wrapping_mul(self.chunk_size));
        let lo = end.saturating_sub(self.chunk_size);
        let width = end.wrapping_sub(lo);
        (result.len() == width)
        && (result.as_ptr() == self.v.as_mut_ptr().cast_const().wrapping_add(lo))
        && (self.v.len() == old(self.v.len()))
        && (self.v.as_mut_ptr().cast_const() == old(self.v.as_mut_ptr().cast_const()))
        && (self.chunk_size == old(self.chunk_size))
        && (crate::ub_checks::can_dereference(&**result as *const [T]))
        && (crate::ub_checks::can_write(crate::ptr::slice_from_raw_parts_mut(result.as_ptr().cast_mut(), result.len())))
    })]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item {
        let end = self.v.len() - idx * self.chunk_size;
        let start = end.saturating_sub(self.chunk_size);
        // SAFETY: see comments for `RChunks::__iterator_get_unchecked` and
        // `ChunksMut::__iterator_get_unchecked`, `self.v`.
        unsafe { from_raw_parts_mut(self.v.as_mut_ptr().add(start), end - start) }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> DoubleEndedIterator for RChunksMut<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a mut [T]> {
        if self.v.is_empty() {
            None
        } else {
            let remainder = self.v.len() % self.chunk_size;
            let sz = if remainder != 0 { remainder } else { self.chunk_size };
            // SAFETY: Similar to `Chunks::next_back`
            let (head, tail) = unsafe { self.v.split_at_mut_unchecked(sz) };
            self.v = tail;
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            Some(unsafe { &mut *head })
        }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        let len = self.len();
        if n < len {
            // can't underflow because `n < len`
            let offset_from_end = (len - 1 - n) * self.chunk_size;
            let end = self.v.len() - offset_from_end;
            let start = end.saturating_sub(self.chunk_size);
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (tmp, tail) = unsafe { self.v.split_at_mut(end) };
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (_, nth_back) = unsafe { tmp.split_at_mut(start) };
            self.v = tail;
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            Some(unsafe { &mut *nth_back })
        } else {
            self.v = &mut [];
            None
        }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<T> ExactSizeIterator for RChunksMut<'_, T> {}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for RChunksMut<'_, T> {}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<T> FusedIterator for RChunksMut<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for RChunksMut<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for RChunksMut<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

#[stable(feature = "rchunks", since = "1.31.0")]
unsafe impl<T> Send for RChunksMut<'_, T> where T: Send {}

#[stable(feature = "rchunks", since = "1.31.0")]
unsafe impl<T> Sync for RChunksMut<'_, T> where T: Sync {}

/// An iterator over a slice in (non-overlapping) chunks (`chunk_size` elements at a
/// time), starting at the end of the slice.
///
/// When the slice len is not evenly divided by the chunk size, the last
/// up to `chunk_size-1` elements will be omitted but can be retrieved from
/// the [`remainder`] function from the iterator.
///
/// This struct is created by the [`rchunks_exact`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = ['l', 'o', 'r', 'e', 'm'];
/// let mut iter = slice.rchunks_exact(2);
/// assert_eq!(iter.next(), Some(&['e', 'm'][..]));
/// assert_eq!(iter.next(), Some(&['o', 'r'][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`rchunks_exact`]: slice::rchunks_exact
/// [`remainder`]: RChunksExact::remainder
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "rchunks", since = "1.31.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct RChunksExact<'a, T: 'a> {
    v: &'a [T],
    rem: &'a [T],
    chunk_size: usize,
}

impl<'a, T> RChunksExact<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a [T], chunk_size: usize) -> Self {
        let rem = slice.len() % chunk_size;
        // SAFETY: 0 <= rem <= slice.len() by construction above
        let (fst, snd) = unsafe { slice.split_at_unchecked(rem) };
        Self { v: snd, rem: fst, chunk_size }
    }

    /// Returns the remainder of the original slice that is not going to be
    /// returned by the iterator. The returned slice has at most `chunk_size-1`
    /// elements.
    ///
    /// # Example
    ///
    /// ```
    /// let slice = ['l', 'o', 'r', 'e', 'm'];
    /// let mut iter = slice.rchunks_exact(2);
    /// assert_eq!(iter.remainder(), &['l'][..]);
    /// assert_eq!(iter.next(), Some(&['e', 'm'][..]));
    /// assert_eq!(iter.remainder(), &['l'][..]);
    /// assert_eq!(iter.next(), Some(&['o', 'r'][..]));
    /// assert_eq!(iter.remainder(), &['l'][..]);
    /// assert_eq!(iter.next(), None);
    /// assert_eq!(iter.remainder(), &['l'][..]);
    /// ```
    #[must_use]
    #[stable(feature = "rchunks", since = "1.31.0")]
    #[rustc_const_unstable(feature = "const_slice_make_iter", issue = "137737")]
    pub const fn remainder(&self) -> &'a [T] {
        self.rem
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> Clone for RChunksExact<'a, T> {
    fn clone(&self) -> RChunksExact<'a, T> {
        RChunksExact { v: self.v, rem: self.rem, chunk_size: self.chunk_size }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> Iterator for RChunksExact<'a, T> {
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]> {
        if self.v.len() < self.chunk_size {
            None
        } else {
            let (fst, snd) = self.v.split_at(self.v.len() - self.chunk_size);
            self.v = fst;
            Some(snd)
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.v.len() / self.chunk_size;
        (n, Some(n))
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        if let Some(end) = n.checked_mul(self.chunk_size)
            && end < self.v.len()
        {
            self.v = &self.v[..self.v.len() - end];
            self.next()
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }

    #[cfg_attr(kani, kani::modifies())]
    #[requires(
        self.chunk_size > 0
            && self.chunk_size <= self.v.len()
            && idx.checked_mul(self.chunk_size).is_some_and(|p| p <= self.v.len() - self.chunk_size)
    )]
    #[ensures(|result: &&'a [T]| {
        let width = self.chunk_size;
        let lo = self.v.len().wrapping_sub(idx.wrapping_mul(self.chunk_size)).wrapping_sub(width);
        (result.len() == width)
        && (result.as_ptr() == self.v.as_ptr().wrapping_add(lo))
        && (self.v.len() == old(self.v.len()))
        && (self.v.as_ptr() == old(self.v.as_ptr()))
        && (self.chunk_size == old(self.chunk_size))
        && (self.rem.len() == old(self.rem.len()))
        && (self.rem.as_ptr() == old(self.rem.as_ptr()))
        && (crate::ub_checks::can_dereference(*result as *const [T]))
    })]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item {
        let end = self.v.len() - idx * self.chunk_size;
        let start = end - self.chunk_size;
        // SAFETY: mostly identical to `Chunks::__iterator_get_unchecked`.
        unsafe { from_raw_parts(self.v.as_ptr().add(start), self.chunk_size) }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> DoubleEndedIterator for RChunksExact<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T]> {
        if self.v.len() < self.chunk_size {
            None
        } else {
            let (fst, snd) = self.v.split_at(self.chunk_size);
            self.v = snd;
            Some(fst)
        }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        let len = self.len();
        if n < len {
            // now that we know that `n` corresponds to a chunk,
            // none of these operations can underflow/overflow
            let offset = (len - n) * self.chunk_size;
            let start = self.v.len() - offset;
            let end = start + self.chunk_size;
            let nth_back = &self.v[start..end];
            self.v = &self.v[end..];
            Some(nth_back)
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> ExactSizeIterator for RChunksExact<'a, T> {
    fn is_empty(&self) -> bool {
        self.v.is_empty()
    }
}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for RChunksExact<'_, T> {}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<T> FusedIterator for RChunksExact<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for RChunksExact<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for RChunksExact<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

/// An iterator over a slice in (non-overlapping) mutable chunks (`chunk_size`
/// elements at a time), starting at the end of the slice.
///
/// When the slice len is not evenly divided by the chunk size, the last up to
/// `chunk_size-1` elements will be omitted but can be retrieved from the
/// [`into_remainder`] function from the iterator.
///
/// This struct is created by the [`rchunks_exact_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut slice = ['l', 'o', 'r', 'e', 'm'];
/// let iter = slice.rchunks_exact_mut(2);
/// ```
///
/// [`rchunks_exact_mut`]: slice::rchunks_exact_mut
/// [`into_remainder`]: RChunksExactMut::into_remainder
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "rchunks", since = "1.31.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct RChunksExactMut<'a, T: 'a> {
    /// # Safety
    /// This slice pointer must point at a valid region of `T` with at least length `v.len()`. Normally,
    /// those requirements would mean that we could instead use a `&mut [T]` here, but we cannot
    /// because `__iterator_get_unchecked` needs to return `&mut [T]`, which guarantees certain aliasing
    /// properties that we cannot uphold if we hold on to the full original `&mut [T]`. Wrapping a raw
    /// slice instead lets us hand out non-overlapping `&mut [T]` subslices of the slice we wrap.
    v: *mut [T],
    rem: &'a mut [T],
    chunk_size: usize,
}

impl<'a, T> RChunksExactMut<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a mut [T], chunk_size: usize) -> Self {
        let rem = slice.len() % chunk_size;
        // SAFETY: 0 <= rem <= slice.len() by construction above
        let (fst, snd) = unsafe { slice.split_at_mut_unchecked(rem) };
        Self { v: snd, rem: fst, chunk_size }
    }

    /// Returns the remainder of the original slice that is not going to be
    /// returned by the iterator. The returned slice has at most `chunk_size-1`
    /// elements.
    #[must_use = "`self` will be dropped if the result is not used"]
    #[stable(feature = "rchunks", since = "1.31.0")]
    #[rustc_const_unstable(feature = "const_slice_make_iter", issue = "137737")]
    pub const fn into_remainder(self) -> &'a mut [T] {
        self.rem
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> Iterator for RChunksExactMut<'a, T> {
    type Item = &'a mut [T];

    #[inline]
    fn next(&mut self) -> Option<&'a mut [T]> {
        if self.v.len() < self.chunk_size {
            None
        } else {
            let len = self.v.len();
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (head, tail) = unsafe { self.v.split_at_mut(len - self.chunk_size) };
            self.v = head;
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            Some(unsafe { &mut *tail })
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.v.len() / self.chunk_size;
        (n, Some(n))
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<&'a mut [T]> {
        if let Some(end) = n.checked_mul(self.chunk_size)
            && end < self.v.len()
        {
            let idx = self.v.len() - end;
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (fst, _) = unsafe { self.v.split_at_mut(idx) };
            self.v = fst;
            self.next()
        } else {
            self.v = &mut [];
            None
        }
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }

    #[cfg_attr(kani, kani::modifies())]
    #[requires(
        self.chunk_size > 0
            && self.chunk_size <= self.v.len()
            && idx.checked_mul(self.chunk_size).is_some_and(|p| p <= self.v.len() - self.chunk_size)
    )]
    #[ensures(|result: &&'a mut [T]| {
        let width = self.chunk_size;
        let lo = self.v.len().wrapping_sub(idx.wrapping_mul(self.chunk_size)).wrapping_sub(width);
        (result.len() == width)
        && (result.as_ptr() == self.v.as_mut_ptr().cast_const().wrapping_add(lo))
        && (self.v.len() == old(self.v.len()))
        && (self.v.as_mut_ptr().cast_const() == old(self.v.as_mut_ptr().cast_const()))
        && (self.chunk_size == old(self.chunk_size))
        && (self.rem.len() == old(self.rem.len()))
        && (self.rem.as_ptr() == old(self.rem.as_ptr()))
        && (crate::ub_checks::can_dereference(&**result as *const [T]))
        && (crate::ub_checks::can_write(crate::ptr::slice_from_raw_parts_mut(result.as_ptr().cast_mut(), result.len())))
    })]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item {
        let end = self.v.len() - idx * self.chunk_size;
        let start = end - self.chunk_size;
        // SAFETY: see comments for `RChunksMut::__iterator_get_unchecked` and `self.v`.
        unsafe { from_raw_parts_mut(self.v.as_mut_ptr().add(start), self.chunk_size) }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> DoubleEndedIterator for RChunksExactMut<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a mut [T]> {
        if self.v.len() < self.chunk_size {
            None
        } else {
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (head, tail) = unsafe { self.v.split_at_mut(self.chunk_size) };
            self.v = tail;
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            Some(unsafe { &mut *head })
        }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        let len = self.len();
        if n < len {
            // now that we know that `n` corresponds to a chunk,
            // none of these operations can underflow/overflow
            let offset = (len - n) * self.chunk_size;
            let start = self.v.len() - offset;
            let end = start + self.chunk_size;
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (tmp, tail) = unsafe { self.v.split_at_mut(end) };
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (_, nth_back) = unsafe { tmp.split_at_mut(start) };
            self.v = tail;
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            Some(unsafe { &mut *nth_back })
        } else {
            self.v = &mut [];
            None
        }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<T> ExactSizeIterator for RChunksExactMut<'_, T> {
    fn is_empty(&self) -> bool {
        self.v.is_empty()
    }
}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for RChunksExactMut<'_, T> {}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<T> FusedIterator for RChunksExactMut<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for RChunksExactMut<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for RChunksExactMut<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

#[stable(feature = "rchunks", since = "1.31.0")]
unsafe impl<T> Send for RChunksExactMut<'_, T> where T: Send {}

#[stable(feature = "rchunks", since = "1.31.0")]
unsafe impl<T> Sync for RChunksExactMut<'_, T> where T: Sync {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for Iter<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for Iter<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for IterMut<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for IterMut<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

/// An iterator over slice in (non-overlapping) chunks separated by a predicate.
///
/// This struct is created by the [`chunk_by`] method on [slices].
///
/// [`chunk_by`]: slice::chunk_by
/// [slices]: slice
#[stable(feature = "slice_group_by", since = "1.77.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct ChunkBy<'a, T: 'a, P> {
    slice: &'a [T],
    predicate: P,
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a, P> ChunkBy<'a, T, P> {
    pub(super) const fn new(slice: &'a [T], predicate: P) -> Self {
        ChunkBy { slice, predicate }
    }
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a, P> Iterator for ChunkBy<'a, T, P>
where
    P: FnMut(&T, &T) -> bool,
{
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if self.slice.is_empty() {
            None
        } else {
            let mut len = 1;
            let mut iter = self.slice.windows(2);
            while let Some([l, r]) = iter.next() {
                if (self.predicate)(l, r) { len += 1 } else { break }
            }
            let (head, tail) = self.slice.split_at(len);
            self.slice = tail;
            Some(head)
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.slice.is_empty() { (0, Some(0)) } else { (1, Some(self.slice.len())) }
    }

    #[inline]
    fn count(mut self) -> usize {
        let Some((mut previous, rest)) = self.slice.split_first() else {
            return 0;
        };

        let mut count = 1;
        for current in rest {
            count += usize::from(!(self.predicate)(previous, current));
            previous = current;
        }
        count
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a, P> DoubleEndedIterator for ChunkBy<'a, T, P>
where
    P: FnMut(&T, &T) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.slice.is_empty() {
            None
        } else {
            let mut len = 1;
            let mut iter = self.slice.windows(2);
            while let Some([l, r]) = iter.next_back() {
                if (self.predicate)(l, r) { len += 1 } else { break }
            }
            let (head, tail) = self.slice.split_at(self.slice.len() - len);
            self.slice = head;
            Some(tail)
        }
    }
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a, P> FusedIterator for ChunkBy<'a, T, P> where P: FnMut(&T, &T) -> bool {}

#[stable(feature = "slice_group_by_clone", since = "1.89.0")]
impl<'a, T: 'a, P: Clone> Clone for ChunkBy<'a, T, P> {
    fn clone(&self) -> Self {
        Self { slice: self.slice, predicate: self.predicate.clone() }
    }
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a + fmt::Debug, P> fmt::Debug for ChunkBy<'a, T, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ChunkBy").field("slice", &self.slice).finish()
    }
}

/// An iterator over slice in (non-overlapping) mutable chunks separated
/// by a predicate.
///
/// This struct is created by the [`chunk_by_mut`] method on [slices].
///
/// [`chunk_by_mut`]: slice::chunk_by_mut
/// [slices]: slice
#[stable(feature = "slice_group_by", since = "1.77.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct ChunkByMut<'a, T: 'a, P> {
    slice: &'a mut [T],
    predicate: P,
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a, P> ChunkByMut<'a, T, P> {
    pub(super) const fn new(slice: &'a mut [T], predicate: P) -> Self {
        ChunkByMut { slice, predicate }
    }
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a, P> Iterator for ChunkByMut<'a, T, P>
where
    P: FnMut(&T, &T) -> bool,
{
    type Item = &'a mut [T];

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if self.slice.is_empty() {
            None
        } else {
            let mut len = 1;
            let mut iter = self.slice.windows(2);
            while let Some([l, r]) = iter.next() {
                if (self.predicate)(l, r) { len += 1 } else { break }
            }
            let slice = mem::take(&mut self.slice);
            let (head, tail) = slice.split_at_mut(len);
            self.slice = tail;
            Some(head)
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.slice.is_empty() { (0, Some(0)) } else { (1, Some(self.slice.len())) }
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a, P> DoubleEndedIterator for ChunkByMut<'a, T, P>
where
    P: FnMut(&T, &T) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.slice.is_empty() {
            None
        } else {
            let mut len = 1;
            let mut iter = self.slice.windows(2);
            while let Some([l, r]) = iter.next_back() {
                if (self.predicate)(l, r) { len += 1 } else { break }
            }
            let slice = mem::take(&mut self.slice);
            let (head, tail) = slice.split_at_mut(slice.len() - len);
            self.slice = head;
            Some(tail)
        }
    }
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a, P> FusedIterator for ChunkByMut<'a, T, P> where P: FnMut(&T, &T) -> bool {}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a + fmt::Debug, P> fmt::Debug for ChunkByMut<'a, T, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ChunkByMut").field("slice", &self.slice).finish()
    }
}

/// Verify the safety of the code implemented in this module (including generated code from macros).
#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    //! Unbounded input models and Kani safety harnesses for Challenge 18.
    //!
    //! Slice lengths and skip counts are symbolic. Element types and
    //! array-window widths use concrete instantiations.
    //!
    //! Kani verifies 80 of the 84 Challenge 18 targets across seven concrete
    //! layouts with zero `should_panic` on Challenge 18 safety-proof harnesses
    //! (the only `#[kani::should_panic]` harnesses in this module are 8
    //! deliberate maximal-ZST `SplitN` overflow panic regression tests) and
    //! zero modifications to Kani or `ptr/mut_ptr.rs`. The remaining four mutable
    //! chunk `nth_back` methods (`ChunksMut`, `ChunksExactMut`, `RChunksMut`,
    //! `RChunksExactMut`) require 64-bit `bvudiv * bvmul` / `bvmul` monotonicity
    //! which exceeds CBMC 6.11.0 bit-blasting timeouts under all pinned solvers;
    //! those four methods, their `size_hint` / Euclidean division-multiplication
    //! lemmas, and generic `T` / Tree Borrows lifetime soundness for `Iter` and
    //! `IterMut` (`make_slice` / `as_slice`) are verified unboundedly with stock
    //! VeriFast 26.10 in `verifast-proofs/core/slice/iter.rs/`.
    //!
    //! `IterMut::make_slice(&self) -> &'a [T]` (iter/macros.rs:99-104) can
    //! outlive its receiver borrow. The direct production callers are
    //! `Debug::fmt` (262), whose temporary shared view must not escape
    //! formatting, and `as_slice` (366), which shortens the lifetime to
    //! that of `&self`. Its indirect caller `AsRef::as_ref` (412) uses
    //! the same shortened lifetime. The sole direct verification call
    //! in `check_new_and_queries` ends before reuse.
    //!
    //! Properties observed by the 84 targets (#734):
    //!
    //! | Layout | Property |
    //! | --- | --- |
    //! | (), AlignedZst | zero stride, alignment 1 or 16, usize length |
    //! | u8, [u8; 3] | arbitrary bytes, unit or odd stride |
    //! | Padded, AlignedWord | padding and alignment 4 or 32 |
    //! | bool | restricted byte representation, 0 or 1 |
    //!
    //! The targets form pointers, references and views. They neither move
    //! elements out of storage nor invoke `drop_in_place::<T>`. Callback
    //! results are symbolic. The bool input is valid throughout before any
    //! reference is formed. Mutable loop frames (`fold`, `for_each`, `position`,
    //! `rposition`) havoc the initial element region. Their invariants retain
    //! validity at one arbitrary observation only. They do not prove joint
    //! value validity, lifetime ownership or arbitrary closure write sets.

    use super::*;
    use crate::ffi::c_int;
    use crate::{kani, ptr};

    // -------------------------------------------------------------------------
    // Assertion & solver helpers
    // -------------------------------------------------------------------------

    // Keep proof diagnostics out of Rust's formatting machinery, avoiding
    // unnecessary recursive formatter types in SMT input. Using explicit names
    // avoids shadowing prelude `assert!` / `assert_eq!`.
    macro_rules! check {
        ($condition:expr $(,)?) => {
            kani::safety_check_no_assume($condition, stringify!($condition))
        };
        ($condition:expr, $message:literal $(,)?) => {
            kani::safety_check_no_assume($condition, $message)
        };
    }

    macro_rules! check_eq {
        ($left:expr, $right:expr $(,)?) => {
            kani::safety_check_no_assume(
                ($left) == ($right),
                concat!(stringify!($left), " == ", stringify!($right)),
            )
        };
    }

    // Abstract raw slice splitting in the five odd-stride `[u8; 3]` mutable
    // chunk steps where nested `* 3` byte offsets slow CaDiCaL down.
    macro_rules! chunk_step_solver {
        (byte_triplet, ChunksMut, nth, $harness:item) => {
            #[kani::solver(cadical)]
            #[kani::stub_verified(<*mut [[u8; 3]]>::split_at_mut_unchecked)]
            $harness
        };
        (byte_triplet, ChunksExactMut, next_back, $harness:item) => {
            #[kani::solver(cadical)]
            #[kani::stub_verified(<*mut [[u8; 3]]>::split_at_mut_unchecked)]
            $harness
        };
        (byte_triplet, ChunksExactMut, nth, $harness:item) => {
            #[kani::solver(cadical)]
            #[kani::stub_verified(<*mut [[u8; 3]]>::split_at_mut_unchecked)]
            $harness
        };
        (byte_triplet, RChunksMut, nth, $harness:item) => {
            #[kani::solver(cadical)]
            #[kani::stub_verified(<*mut [[u8; 3]]>::split_at_mut_unchecked)]
            $harness
        };
        (byte_triplet, RChunksExactMut, nth, $harness:item) => {
            #[kani::solver(cadical)]
            #[kani::stub_verified(<*mut [[u8; 3]]>::split_at_mut_unchecked)]
            $harness
        };
        ($module:ident, $iterator:ident, $method:ident, $harness:item) => {
            #[kani::solver(cadical)]
            $harness
        };
    }

    // -------------------------------------------------------------------------
    // Callback state models for iterator loop contracts
    // -------------------------------------------------------------------------

    macro_rules! impl_fn_once_via_mut {
        ($lt:lifetime, $elem:ident => $ty:ty, args = $args:ty, output = $out:ty) => {
            impl<$lt, $elem: VerifyElem> FnOnce<$args> for $ty {
                type Output = $out;

                extern "rust-call" fn call_once(mut self, args: $args) -> $out {
                    self.call_mut(args)
                }
            }
        };
    }

    /// State a callback may change, and its safety invariant at a loop head.
    ///
    /// A closure's bytes are not its captured referents. Consuming callbacks
    /// default to their own state; borrowed state needs a specialization.
    /// Predicate frames are supplied per model so call-through closures keep
    /// their capture pointers. An omitted target fails its assigns check.
    pub(super) trait CallbackState {
        fn frame(&self) -> *const [u8];
        fn predicate_frame(&self) -> *const [u8];
        fn invariant(&self, base: *const (), visited: usize) -> bool;
    }

    impl<F> CallbackState for F {
        default fn frame(&self) -> *const [u8] {
            ptr::slice_from_raw_parts(self as *const F as *const u8, mem::size_of::<F>())
        }

        default fn predicate_frame(&self) -> *const [u8] {
            ptr::slice_from_raw_parts(self as *const F as *const u8, 0)
        }

        default fn invariant(&self, _base: *const (), _visited: usize) -> bool {
            true
        }
    }

    impl<F> CallbackState for &mut F {
        fn frame(&self) -> *const [u8] {
            CallbackState::frame(&**self)
        }

        fn predicate_frame(&self) -> *const [u8] {
            CallbackState::predicate_frame(&**self)
        }

        fn invariant(&self, base: *const (), visited: usize) -> bool {
            CallbackState::invariant(&**self, base, visited)
        }
    }

    /// A callback with state behind a reference, like a borrowing closure.
    /// Its capture pointer stays fixed; only the pointed-to Option is writable.
    struct RetainFirst<'state, 'a, T> {
        retained: &'state mut Option<&'a mut T>,
    }

    impl<T> CallbackState for RetainFirst<'_, '_, T> {
        fn frame(&self) -> *const [u8] {
            ptr::slice_from_raw_parts(
                self.retained as *const Option<&mut T> as *const u8,
                mem::size_of::<Option<&mut T>>(),
            )
        }

        fn invariant(&self, base: *const (), visited: usize) -> bool {
            // Option<&mut T> has the reference's representation, with null for
            // None. Read that representation before interpreting havocked bytes
            // as a reference. A retained reference belongs to the visited prefix.
            let retained = unsafe { *(self.retained as *const Option<&mut T> as *const *mut T) };
            if visited == 0 {
                retained as usize == 0
            } else {
                retained as *mut () == base as *mut ()
                    // The loop frame also havocs visited elements. Keep the
                    // retained referent valid, not just the pointer's bits.
                    && unsafe { loop_elements_valid(base as *const T, 1) }
            }
        }
    }

    impl_fn_once_via_mut!('a, T => RetainFirst<'_, 'a, T>, args = (&'a mut T,), output = ());

    impl<'a, T: VerifyElem> FnMut<(&'a mut T,)> for RetainFirst<'_, 'a, T> {
        extern "rust-call" fn call_mut(&mut self, (item,): (&'a mut T,)) {
            check!(element_is_readable(ptr::from_ref(item)));
            if self.retained.is_none() {
                *self.retained = Some(item);
            } else {
                *item = kani::any();
            }
        }
    }

    impl_fn_once_via_mut!('a, T => RetainFirst<'_, 'a, T>, args = ((), &'a mut T), output = ());

    impl<'a, T: VerifyElem> FnMut<((), &'a mut T)> for RetainFirst<'_, 'a, T> {
        extern "rust-call" fn call_mut(&mut self, ((), item): ((), &'a mut T)) {
            self.call_mut((item,));
        }
    }

    /// Like a move closure updating one of its own captures. Together with
    /// RetainFirst this exercises owned and borrowed callback state. The
    /// iterator observes only callback results and valid writes through items;
    /// other safe captured state does not affect its pointer arithmetic.
    struct Toggle(u8);

    impl CallbackState for Toggle {
        fn frame(&self) -> *const [u8] {
            ptr::slice_from_raw_parts(&self.0, 1)
        }
    }

    impl_fn_once_via_mut!('a, T => Toggle, args = (&'a mut T,), output = ());

    impl<'a, T: VerifyElem> FnMut<(&'a mut T,)> for Toggle {
        extern "rust-call" fn call_mut(&mut self, (item,): (&'a mut T,)) {
            check!(element_is_readable(ptr::from_ref(item)));
            self.0 ^= 1;
            *item = kani::any();
        }
    }

    impl_fn_once_via_mut!('a, T => Toggle, args = ((), &'a mut T), output = ());

    impl<'a, T: VerifyElem> FnMut<((), &'a mut T)> for Toggle {
        extern "rust-call" fn call_mut(&mut self, ((), item): ((), &'a mut T)) {
            self.call_mut((item,));
        }
    }

    struct Predicate(u8);

    impl CallbackState for Predicate {
        fn predicate_frame(&self) -> *const [u8] {
            ptr::slice_from_raw_parts(&self.0, 1)
        }
    }

    impl_fn_once_via_mut!('a, T => Predicate, args = (&'a T,), output = bool);

    impl<'a, T: VerifyElem> FnMut<(&'a T,)> for Predicate {
        extern "rust-call" fn call_mut(&mut self, (item,): (&'a T,)) -> bool {
            check!(element_is_readable(ptr::from_ref(item)));
            let _value = *item;
            self.0 ^= 1;
            kani::any()
        }
    }

    impl_fn_once_via_mut!('a, T => Predicate, args = (&'a mut T,), output = bool);

    impl<'a, T: VerifyElem> FnMut<(&'a mut T,)> for Predicate {
        extern "rust-call" fn call_mut(&mut self, (item,): (&'a mut T,)) -> bool {
            check!(element_is_readable(ptr::from_ref(item)));
            *item = kani::any();
            self.0 ^= 1;
            kani::any()
        }
    }

    // -------------------------------------------------------------------------
    // Pure arithmetic & index-domain proofs
    // -------------------------------------------------------------------------

    // Specification-only encodings must admit exactly the same index domain.
    // The division equivalence (`partial <==> index < len.div_ceil(size)` and
    // `exact <==> index < len / size`) is proved unboundedly in VeriFast 26.10.
    #[kani::proof]
    #[kani::solver(cadical)]
    fn check_chunk_precondition_encodings() {
        let index: usize = kani::any();
        let size: usize = kani::any();
        let len: usize = kani::any();
        let product = index.checked_mul(size);
        let partial = size > 0 && product.is_some_and(|p| p < len);
        let partial_wrapping = size > 0 && product.is_some() && index.wrapping_mul(size) < len;
        let exact = size > 0 && size <= len && product.is_some_and(|p| p <= len - size);
        let exact_wrapping = size > 0
            && product.is_some()
            && index.wrapping_mul(size).checked_add(size).is_some_and(|end| end <= len);
        check_eq!(partial, partial_wrapping);
        check_eq!(exact, exact_wrapping);
        if exact {
            check!(partial);
        }
        if size == 0 {
            check!(!partial && !exact);
        }
        kani::cover(partial && !exact && len == 5 && size == 2, "admissible partial chunk only");
        kani::cover(partial && !exact && len == 1 && size == 2, "only a partial chunk");
        kani::cover(exact && len == 4 && size == 2, "admissible complete chunk");
        kani::cover(product.is_none(), "overflowing product excluded");
        kani::cover(size == 0, "zero chunk size excluded");
        kani::cover(len == usize::MAX && size == 1, "maximal chunk count");
    }

    // The auxiliary bounds used to select getter arguments are consequences
    // of the original range preconditions, not smaller verification limits.
    #[kani::proof]
    fn check_getter_argument_bounds() {
        let index: usize = kani::any();
        let size: usize = kani::any();
        let len: usize = kani::any();
        if size > 0 {
            if let Some(start) = index.checked_mul(size) {
                if start < len {
                    check!(index < len);
                    kani::cover(index == 0, "first partial chunk index");
                    kani::cover(index > isize::MAX as usize, "large ZST-compatible index");
                }
                if let Some(end) = start.checked_add(size) {
                    if end <= len {
                        check!(index < len);
                        check!(size <= len);
                        kani::cover(size == len, "one exact chunk");
                        kani::cover(index > 0, "nonzero exact chunk index");
                        kani::cover(len == usize::MAX, "maximal exact input length");
                    }
                }
            }
        }
    }

    // The subtraction form used by exact getters avoids addition overflow in
    // the specification while admitting precisely the same complete ranges.
    #[kani::proof]
    fn check_exact_chunk_range() {
        let start: usize = kani::any();
        let size: usize = kani::any();
        let len: usize = kani::any();
        let checked = start.checked_add(size).is_some_and(|end| end <= len);
        let subtraction = size <= len && start <= len.wrapping_sub(size);
        check_eq!(checked, subtraction);
        kani::cover(checked && size > 0, "nonempty complete range");
        kani::cover(checked && start > 0, "interior complete range");
        kani::cover(checked && len == usize::MAX, "maximal complete range");
        kani::cover(start.checked_add(size).is_none(), "overflowing range excluded");
        kani::cover(size > len && !subtraction, "oversized chunk excluded");
    }

    // ArrayWindows' four step methods branch on the remaining length, not on
    // particular positive values of N. Check their index bounds for arbitrary N;
    // the typed-pointer paths still run in the N = 1, 2, 4 harnesses below.
    #[kani::proof]
    fn check_array_window_bounds() {
        let len: usize = kani::any();
        let width: usize = kani::any();
        let n: usize = kani::any();
        if width == 0 {
            // slice::array_windows rejects zero before constructing the iterator.
            return;
        }

        let skipped = n.min(len);
        let forward = len - skipped;
        let backward = len.saturating_sub(n);
        check_eq!(forward, backward);
        if forward >= width {
            check!(skipped < len);
            check!(skipped + width <= len);
            check!(skipped + 1 <= len);
            kani::cover(true, "forward window and iterator advance fit");
        }
        if backward >= width {
            let start = backward - width;
            check!(start + width == backward);
            check!(backward <= len);
            check!(backward - 1 < len);
            kani::cover(true, "backward window and iterator retreat fit");
        }
        if len >= width {
            check!(len - width + 1 <= len);
        }
        kani::cover(width == 1 && len == 0, "single-element window absent");
        kani::cover(width == 2 && len == 3 && n == 1, "nonzero skip to a full window");
        kani::cover(width == 4 && len == 6 && n == 1, "overlapping windows remain");
        kani::cover(width > 4 && len == usize::MAX && n == 0, "other and maximal widths");
        kani::cover(n > len, "saturating skip past the input");
    }

    // -------------------------------------------------------------------------
    // Preserved upstream regression harnesses
    // -------------------------------------------------------------------------

    // Getter harnesses target the original Iterator implementation directly.
    // For positive chunk size, a checked start strictly below len is equivalent
    // to idx < ceil(len / size); a full remaining chunk is equivalent to
    // idx < floor(len / size). These spatial forms admit every documented index
    // without a division oracle or a replacement getter.
    // TrustedRandomAccess's history-dependent caller obligations still apply.

    fn any_slice<T>(orig_slice: &[T]) -> &[T] {
        if kani::any() {
            let len = kani::any_where(|len: &usize| *len <= orig_slice.len());
            let start = kani::any_where(|start: &usize| *start <= orig_slice.len() - len);
            // SAFETY: start + len <= orig_slice.len(); the original borrow
            // keeps this initialized subregion alive for the returned lifetime.
            unsafe { from_raw_parts(orig_slice.as_ptr().wrapping_add(start), len) }
        } else {
            let ptr = kani::any_where::<usize, _>(|val| *val != 0) as *const T;
            kani::assume(ptr.is_aligned());
            // SAFETY: an empty slice only needs a non-null, aligned pointer.
            unsafe { crate::slice::from_raw_parts(ptr, 0) }
        }
    }

    // Preserve the upstream checks for iterator APIs and types outside the
    // symbolic suites. The fixed-size arrays belong to these regression proofs.
    fn any_iter<T>(orig_slice: &[T]) -> Iter<'_, T> {
        Iter::new(any_slice(orig_slice))
    }

    /// Macro that generates a harness for a given `Iter` method.
    ///
    /// Takes the name of the harness, the element type, and an expression to check.
    macro_rules! check_safe_abstraction {
        ($harness:ident, $ty:ty, $call:expr) => {
            #[kani::proof]
            fn $harness() {
                let array: [$ty; MAX_LEN] = kani::any();
                let mut iter = any_iter(&array);
                let target = $call;
                target(&mut iter);
                check!(iter.is_safe());
                kani::cover(true, "iterator remains safe after the call");
            }
        };
    }

    macro_rules! check_iter_wrappers {
        ($ty:ty) => {
            #[kani::proof]
            fn check_default() {
                let iter: Iter<'_, $ty> = Iter::default();
                check!(iter.is_safe());
                kani::cover(iter.is_empty(), "default iterator is empty");
            }

            // Public functions that call safe abstraction `make_slice`.
            check_safe_abstraction!(check_as_slice, $ty, |iter: &mut Iter<'_, $ty>| {
                iter.as_slice();
            });
            check_safe_abstraction!(check_as_ref, $ty, |iter: &mut Iter<'_, $ty>| {
                iter.as_ref();
            });
            // Ensure that clone always generates a safe object.
            check_safe_abstraction!(check_clone, $ty, |iter: &mut Iter<'_, $ty>| {
                check!(iter.clone().is_safe());
            });
        };
    }

    /// Macro that generates a harness for a given unsafe `Iter` method.
    ///
    /// Takes:
    /// 1. The name of the harness
    /// 2. the element type
    /// 3. the target function
    /// 4. the optional arguments.
    macro_rules! check_unsafe_contracts {
        ($harness:ident, $ty:ty, $func:ident($($arg:expr),*)) => {
            #[kani::proof_for_contract(Iter::$func)]
            fn $harness() {
                let array: [$ty; MAX_LEN] = kani::any();
                let mut iter = any_iter(&array);
                let _ = unsafe { iter.$func($($arg),*) };
                kani::cover(true, "iterator contract exercised");
            }
        };
    }

    macro_rules! check_iter_with_ty {
        ($module:ident, $ty:ty) => {
            mod $module {
                use super::*;
                const MAX_LEN: usize = 50;

                check_iter_wrappers!($ty);

                #[kani::proof]
                fn check_new_iter() {
                    let array: [$ty; MAX_LEN] = kani::any();
                    let iter = any_iter(&array);
                    check!(iter.is_safe());
                    kani::cover(true, "iterator construction reached");
                }

                /// Count consumes the value, thus, invoke it directly.
                #[kani::proof]
                fn check_count() {
                    let array: [$ty; MAX_LEN] = kani::any();
                    let iter = any_iter(&array);
                    iter.count();
                    kani::cover(true, "iterator count reached");
                }

                check_unsafe_contracts!(check_next_back_unchecked, $ty, next_back_unchecked());
                check_unsafe_contracts!(check_post_inc_start, $ty, post_inc_start(kani::any()));
                check_unsafe_contracts!(check_pre_dec_end, $ty, pre_dec_end(kani::any()));

                check_safe_abstraction!(check_advance_back_by, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.advance_back_by(kani::any());
                });
                check_safe_abstraction!(check_is_empty, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.is_empty();
                });
                check_safe_abstraction!(check_len, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.len();
                });
                check_safe_abstraction!(check_size_hint, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.size_hint();
                });
                check_safe_abstraction!(check_nth, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.nth(kani::any());
                });
                check_safe_abstraction!(check_advance_by, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.advance_by(kani::any());
                });
                check_safe_abstraction!(check_next_back, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.next_back();
                });
                check_safe_abstraction!(check_nth_back, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.nth_back(kani::any());
                });
                check_safe_abstraction!(check_next, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.next();
                });
            }
        };
    }

    mod verify_unit {
        use super::*;
        const MAX_LEN: usize = isize::MAX as usize;
        check_iter_wrappers!(());
    }

    mod verify_u8 {
        use super::*;
        const MAX_LEN: usize = u32::MAX as usize;
        check_iter_wrappers!(u8);
    }

    check_iter_with_ty!(verify_char, char);
    check_iter_with_ty!(verify_tup, (char, u8));

    // Challenge 18 asks for access safety, not full iterator semantics. All
    // lengths and positive chunk sizes are symbolic; no loop over a slice is
    // unwound. Exact steps admit any remaining main view. Constructors and
    // disjoint main/remainder partitions are also checked separately.
    //
    // Non-ZST storage covers the backend-representable allocation domain;
    // ZST lengths cover every usize. Concrete type instantiations and N = 1,
    // 2, 4 do not establish the challenge's no-monomorphization requirement.
    // Memory predicates establish spatial validity, not lifetime ownership or
    // the complete history-dependent TrustedRandomAccess caller protocol.

    // Sized byte pointers have the same C ABI as void pointers. The allocation contains
    // untyped storage, not a Rust c_void enum value; byte-pointer declarations also avoid
    // Kani's unsupported c_void mutable-cast validity check. No target checks are disabled.
    unsafe extern "C" {
        fn posix_memalign(out: *mut *mut u8, alignment: usize, size: usize) -> c_int;
        fn free(ptr: *const u8);
        // CBMC's input-model primitive: initializes every byte of a fresh allocation
        // nondeterministically. It changes object contents, not allocation metadata.
        fn __CPROVER_havoc_object(ptr: *mut u8);
        // Set by CBMC from --object-bits, not a host allocation or a guessed size constant.
        static __CPROVER_max_malloc_size: usize;
    }

    const fn same_type_name(left: &str, right: &str) -> bool {
        let left = left.as_bytes();
        let right = right.as_bytes();
        if left.len() != right.len() {
            return false;
        }
        let mut index = 0;
        while index < left.len() {
            if left[index] != right[index] {
                return false;
            }
            index += 1;
        }
        true
    }

    #[rustc_const_unstable(feature = "kani", issue = "none")]
    pub(super) const fn element_validity_kind<T>() -> u8 {
        let name = crate::any::type_name::<T>();
        if same_type_name(name, "bool") {
            1
        } else if same_type_name(name, "u8")
            || same_type_name(name, "()")
            || same_type_name(name, "[u8; 3]")
            || same_type_name(name, "core::slice::iter::verify::Padded")
            || same_type_name(name, "core::slice::iter::verify::AlignedZst")
            || same_type_name(name, "core::slice::iter::verify::AlignedWord")
        {
            0
        } else {
            255
        }
    }

    // Only loop clauses need unconstrained T dispatch (see kani#4796 below).
    // Ordinary harness code uses this private, closed set of element models.
    // Only types accepting every bit pattern may use the default initialization.
    trait VerifyElem: Copy + kani::Arbitrary {
        // SAFETY: data denotes len aligned, writable elements in fresh storage.
        unsafe fn initialize(allocation: *mut u8, _bytes: usize, _data: *mut Self, _len: usize) {
            unsafe { __CPROVER_havoc_object(allocation) }
        }

        unsafe fn valid(_point: *const Self) -> bool {
            true
        }

        fn cover_observation(_data: *const Self, _len: usize) {}
    }

    impl VerifyElem for () {}
    impl VerifyElem for AlignedZst {}
    impl VerifyElem for u8 {}
    impl VerifyElem for [u8; 3] {}
    impl VerifyElem for Padded {}
    impl VerifyElem for AlignedWord {}

    impl VerifyElem for bool {
        unsafe fn initialize(allocation: *mut u8, bytes: usize, data: *mut Self, len: usize) {
            let fill: bool = kani::any();
            // SAFETY: this fresh allocation is exclusively owned, including
            // its prefix and suffix. Filling the whole object avoids a symbolic
            // interior array replacement in CBMC. Every bool byte is 0 or 1.
            unsafe { ptr::write_bytes(allocation, fill as u8, bytes) };
            if len > 0 {
                let obs_idx = kani::any_where(|i: &usize| *i < len);
                let point = data.wrapping_add(obs_idx);
                // SAFETY: the index is in bounds and no typed slice exists yet.
                unsafe {
                    point.write(kani::any::<bool>());
                    OBSERVED_ELEMENT = point.cast::<u8>();
                }
            }
        }

        unsafe fn valid(point: *const Self) -> bool {
            // Inspect initialized storage without materializing a possibly invalid bool.
            unsafe { *point.cast::<u8>() <= 1 }
        }

        fn cover_observation(data: *const Self, len: usize) {
            kani::cover(observes_region(data, len), "observation in returned region");
        }
    }

    // Single-threaded Kani ghost state; plain `static mut` avoids extra `Cell`
    // abstraction in DFCC contract/loop clauses without forming `&mut` references.
    static mut OBSERVED_ELEMENT: *const u8 = ptr::null();
    static mut SYMBOLIC_SLICE_ACTIVE: bool = false;

    // Contract proofs havoc mutable statics. Initialize only this model's
    // verification state at harness entry, before constructing any input.
    fn reset_observation() {
        unsafe {
            OBSERVED_ELEMENT = ptr::null();
            SYMBOLIC_SLICE_ACTIVE = false;
        }
    }

    // Keep clause-only functions separate from ordinary code. Sharing a
    // callee can lose DFCC's internal write-set argument (kani#4796).
    macro_rules! observation_in_region {
        ($ty:ty, $data:expr, $len:expr) => {{
            let data: *const $ty = $data;
            let len: usize = $len;
            let size = const { mem::size_of::<$ty>() };
            // SAFETY: this ghost pointer is initialized before creating an input.
            let observed = unsafe { OBSERVED_ELEMENT };
            if size == 0 || len == 0 || observed as usize == 0 {
                false
            } else if len > usize::MAX / size {
                false
            } else {
                let bytes = len * size;
                let offset = (observed as usize).wrapping_sub(data as usize);
                offset < bytes && offset % size == 0
            }
        }};
    }

    /// Whether the arbitrary observation lies on an element of this interval.
    fn observes_region<T>(data: *const T, len: usize) -> bool {
        observation_in_region!(T, data, len)
    }

    /// Validity at the arbitrary observed element, if it belongs to this region.
    ///
    /// # Safety
    /// This region must have live initialized storage, aligned for T. No value
    /// validity is required: this predicate checks it at the observed element.
    unsafe fn observed_elements_valid<T: VerifyElem>(data: *const T, len: usize) -> bool {
        !observes_region(data, len) || unsafe { T::valid(OBSERVED_ELEMENT.cast::<T>()) }
    }

    /// The same predicate for loop clauses, avoiding shared DFCC callees (#4796).
    ///
    /// # Safety
    /// The storage requirements are the same as for `observed_elements_valid`.
    pub(super) unsafe fn loop_elements_valid<T>(data: *const T, len: usize) -> bool {
        if const { element_validity_kind::<T>() == 1 } {
            !observation_in_region!(T, data, len) || unsafe { *OBSERVED_ELEMENT <= 1 }
        } else {
            // Non-`bool` types outside the closed `VerifyElem` harness set (such as
            // upstream callers like `[u16]::contains`) must not fail closed here;
            // `SymbolicSlice::allocate` statically enforces exhaustiveness for `VerifyElem`.
            true
        }
    }

    // Check spatial readability separately from the representation at the
    // observed element. Padding is not an initialized-value obligation.
    fn region_is_readable<T: VerifyElem>(data: *const T, len: usize) -> bool {
        crate::ub_checks::can_dereference(ptr::slice_from_raw_parts(
            data.cast::<mem::MaybeUninit<T>>(),
            len,
        )) && unsafe { observed_elements_valid(data, len) }
    }

    fn element_is_readable<T: VerifyElem>(data: *const T) -> bool {
        region_is_readable(data, 1)
    }

    /// Describes a remaining interval without first loading a potentially havocked NonNull.
    /// The exact pointer identities recover the original allocation and alignment; actual
    /// accesses in the iterator body are still checked by Kani.
    ///
    /// # Safety
    /// ptr_field must point to an initialized NonNull field (its bytes may encode an invalid
    /// NonNull while checking a loop hypothesis). initial_ptr must describe live initialized
    /// storage for initial_len elements, or be aligned/non-null for an empty or ZST region.
    pub(super) unsafe fn iter_state_matches<T>(
        ptr_field: *const NonNull<T>,
        end_or_len: *const T,
        initial_ptr: *mut T,
        initial_len: usize,
        front: usize,
        back: usize,
    ) -> bool {
        if front > initial_len || back > initial_len - front {
            return false;
        }
        // NonNull is transparent over a pointer. Read its representation as a raw pointer
        // so an invalid hypothesis is rejected by comparison before any NonNull method call.
        let current = unsafe { *(ptr_field as *const *mut T) };
        // SAFETY: arith_offset implements wrapping pointer arithmetic with no
        // preconditions, including ZST indices above isize::MAX.
        let expected = unsafe { crate::intrinsics::arith_offset(initial_ptr, front as isize) };
        if current != expected as *mut T {
            return false;
        }
        let remaining = initial_len - front - back;
        let end_matches = if T::IS_ZST {
            end_or_len as usize == remaining
        } else {
            // SAFETY: as above; this computes a pointer without dereferencing it.
            end_or_len
                == unsafe {
                    crate::intrinsics::arith_offset(initial_ptr, (initial_len - back) as isize)
                }
        };
        end_matches
            && ((const { element_validity_kind::<T>() == 0 })
                || unsafe { loop_elements_valid(current, remaining) })
    }

    /// Initialized, valid inputs for the seven concrete Copy layouts. A bool
    /// slice uses a uniform fill plus one independent arbitrary element. This
    /// covers values at any one position, not arbitrary joint distributions.
    struct SymbolicSlice<T: VerifyElem> {
        data: *mut T,
        len: usize,
        allocation: *mut u8,
    }

    impl<T: VerifyElem> SymbolicSlice<T> {
        fn any() -> Self {
            Self::allocate(kani::any(), 0)
        }

        fn with_suffix() -> Self {
            Self::allocate(kani::any(), kani::any())
        }

        // In the odd-stride proofs, choose the remaining view directly.
        // The arbitrary byte prefix absorbs any consumed elements, the suffix
        // absorbs the rest (check_triplet_direct_next_allocation). This avoids
        // recovering element counts from two nested pointer differences.
        fn for_view() -> Self {
            if mem::size_of::<T>() == 3 { Self::with_suffix() } else { Self::any() }
        }

        fn remaining_view(&mut self) -> (&mut [T], bool) {
            if mem::size_of::<T>() == 3 {
                let prefix = self.data.addr().wrapping_sub(self.allocation.addr());
                (self.as_mut_slice(), prefix >= 3)
            } else {
                let len = self.len;
                let view = any_slice_mut(self.as_mut_slice());
                let proper = view.len() < len;
                (view, proper)
            }
        }

        fn allocate(len: usize, suffix: usize) -> Self {
            const {
                assert!(
                    element_validity_kind::<T>() != 255,
                    "VerifyElem types must be explicitly classified in element_validity_kind"
                );
            }
            check!(!unsafe { SYMBOLIC_SLICE_ACTIVE }, "one active symbolic slice per harness");
            unsafe {
                SYMBOLIC_SLICE_ACTIVE = true;
                OBSERVED_ELEMENT = ptr::null();
            }
            let element_size = mem::size_of::<T>();
            // size_of::<T>() is a multiple of align_of::<T>(). Thus this
            // division is exactly the Layout::array bound, without bringing
            // Result::unwrap's formatting types into SMT's datatype graph.
            if element_size != 0 {
                kani::assume(len <= isize::MAX as usize / element_size);
            }
            let bytes = len * element_size;
            if bytes == 0 && suffix == 0 {
                // For a nonempty ZST slice, establish that T has an inhabitant as well.
                if len != 0 {
                    let _: T = kani::any();
                }
                let address: usize = kani::any();
                let data = address as *mut T;
                kani::assume(!data.is_null() && data.is_aligned());
                return Self { data, len, allocation: ptr::null_mut() };
            }

            // The pointer encoding reserves object-id bits. Requests outside its offset
            // domain are not representable allocations (and also violate loop-frame CAR
            // bounds). Read the backend's own limit so changing --object-bits stays coherent.
            // SAFETY: CBMC provides this immutable, initialized runtime constant.
            let model_limit = unsafe { __CPROVER_max_malloc_size };
            kani::assume(bytes < model_limit);
            // Model an arbitrary aligned interior start, not just the stronger
            // alignment of a POSIX allocation. In particular, u8 slices may
            // start at odd addresses, and a prefix need not be a multiple of
            // size_of::<T>(). Only align_of::<T>() is required.
            let prefix: usize = kani::any();
            kani::assume(prefix % mem::align_of::<T>() == 0);
            kani::assume(prefix < model_limit - bytes);
            let used = prefix + bytes;
            kani::assume(suffix < model_limit - used);
            let allocation_bytes = used + suffix;
            let mut memory = ptr::null_mut();
            let alignment = mem::align_of::<T>().max(mem::size_of::<*mut u8>());
            // SAFETY: alignment is a power of two and a multiple of sizeof(void*), and out
            // points to a live local. The prefix and slice both fit in this allocation.
            let status = unsafe { posix_memalign(&mut memory, alignment, allocation_bytes) };
            // We need valid existing slices, so allocation failure is not an input case.
            kani::assume(status == 0);
            let data = memory.wrapping_add(prefix).cast::<T>();
            check!(!data.is_null() && data.is_aligned());
            check!(crate::ub_checks::can_write(ptr::slice_from_raw_parts_mut(data, len)));
            // SAFETY: the allocation is fresh and the aligned view fits in it.
            unsafe { T::initialize(memory, allocation_bytes, data, len) };
            Self { data, len, allocation: memory }
        }

        fn as_slice(&self) -> &[T] {
            // SAFETY: initialize established valid elements before any view.
            unsafe { from_raw_parts(self.data, self.len) }
        }

        fn as_mut_slice(&mut self) -> &mut [T] {
            // SAFETY (Kani model): the same storage abstraction applies, and
            // the mutable borrow prevents another view while this one is live.
            unsafe { from_raw_parts_mut(self.data, self.len) }
        }
    }

    impl<T: VerifyElem> Drop for SymbolicSlice<T> {
        fn drop(&mut self) {
            // Include early returns/breaks from consuming iterator methods.
            // No operation may leave the arbitrary original element invalid.
            check!(unsafe { observed_elements_valid(self.data, self.len) });
            unsafe {
                OBSERVED_ELEMENT = ptr::null();
                SYMBOLIC_SLICE_ACTIVE = false;
            }
            if !self.allocation.is_null() {
                // SAFETY: free the allocation base, not its interior slice pointer.
                // T is Copy, so no element destructor is skipped.
                unsafe { free(self.allocation.cast_const()) };
            }
        }
    }

    #[kani::proof]
    fn check_symbolic_byte_slice_domain() {
        reset_observation();
        let mut storage = SymbolicSlice::<u8>::any();
        let len = storage.len;
        let data = storage.data;
        let prefix = data.addr().wrapping_sub(storage.allocation.addr());
        let mut slice = storage.as_mut_slice();
        check_slice(slice, data, 0, len);
        touch_mut(&mut slice);
        kani::cover(len == 0, "empty symbolic slice");
        kani::cover(len > 1 && data.addr() % 8 == 1, "odd byte-slice address");
        kani::cover(len > 1 && prefix > 8, "arbitrary interior allocation offset");
        kani::cover(
            len == unsafe { __CPROVER_max_malloc_size } - 1,
            "full backend allocation length remains possible",
        );
    }

    #[kani::proof]
    fn check_bool_validity_predicate() {
        reset_observation();
        let bytes: [u8; 2] = kani::any();
        let index = kani::any_where(|index: &usize| *index < bytes.len());
        kani::cover(true, "admissible symbolic index");
        let point = bytes.as_ptr().wrapping_add(index).cast::<bool>();
        unsafe { OBSERVED_ELEMENT = point.cast::<u8>() };
        let valid = unsafe { observed_elements_valid(point, 1) };
        check_eq!(valid, bytes[index] <= 1);
        let other = bytes.as_ptr().wrapping_add(1 - index).cast::<bool>();
        check!(unsafe { observed_elements_valid(other, 1) });
        kani::cover(valid, "valid observed boolean");
        kani::cover(!valid, "invalid observed boolean");
    }

    #[kani::proof]
    fn check_observed_invalid_write_is_detected() {
        reset_observation();
        let initial: [bool; 2] = kani::any();
        let mut bytes = [initial[0] as u8, initial[1] as u8];
        let observed = kani::any_where(|index: &usize| *index < bytes.len());
        kani::cover(true, "admissible symbolic observed");
        let changed = kani::any_where(|index: &usize| *index < bytes.len());
        kani::cover(true, "admissible symbolic changed");
        let data = bytes.as_ptr().cast::<bool>();
        unsafe { OBSERVED_ELEMENT = data.wrapping_add(observed).cast::<u8>() };
        let invalid = kani::any_where(|byte: &u8| *byte > 1);
        kani::cover(true, "admissible invalid boolean representation");
        bytes[changed] = invalid;
        let valid = unsafe { observed_elements_valid(data, bytes.len()) };
        check_eq!(valid, observed != changed);
        kani::cover(valid, "mutation outside observation preserves observed validity");
        kani::cover(observed == changed && !valid, "invalid mutation detected at observation");
    }

    #[kani::proof]
    fn check_bool_input_domain() {
        reset_observation();
        let storage = SymbolicSlice::<bool>::any();
        kani::cover(storage.len == 0, "empty iterator");
        kani::cover(storage.len > 1, "multiple elements");
        let index: usize = kani::any();
        if index < storage.len {
            // SAFETY: this independent index also checks bytes outside the observation.
            let bits = unsafe { *storage.data.wrapping_add(index).cast::<u8>() };
            check!(bits <= 1);
            kani::cover(bits == 0, "false is possible");
            kani::cover(bits == 1, "true is possible");
            kani::cover(!observes_region(storage.data.wrapping_add(index), 1), "unobserved byte");
        }
    }

    fn any_slice_mut<T>(original: &mut [T]) -> &mut [T] {
        if kani::any() {
            let len = kani::any_where(|len: &usize| *len <= original.len());
            let start = kani::any_where(|start: &usize| *start <= original.len() - len);
            // SAFETY: start + len <= original.len(). This constructs an input
            // view without introducing slice-index panic formatting into SMT.
            unsafe { from_raw_parts_mut(original.as_mut_ptr().wrapping_add(start), len) }
        } else {
            let data = kani::any::<usize>() as *mut T;
            kani::assume(!data.is_null() && data.is_aligned());
            // SAFETY: empty slices require non-null, aligned pointers, not an allocation.
            unsafe { from_raw_parts_mut(data, 0) }
        }
    }

    // Both parameterizations describe exactly every interval in a slice.
    // This check has no assumptions and includes the full usize domain.
    #[kani::proof]
    fn check_view_domain_equivalence() {
        let total: usize = kani::any();
        let first: usize = kani::any();
        let last: usize = kani::any();
        if first <= last && last <= total {
            let len = last - first;
            check!(len <= total);
            check!(first <= total - len);
            check_eq!(first + len, last);
            // The same interval after advancing from both ends.
            let back = total - last;
            check!(back <= total - first);
            check_eq!(total - first - back, len);
            kani::cover(len == 0, "empty interval in endpoint form");
            kani::cover(first > 0 && len > 0, "interior interval in endpoint form");
            kani::cover(len == usize::MAX, "maximal interval in endpoint form");
            kani::cover(
                first > 0 && last < total && len > 0,
                "nonempty interval after advancing both ends",
            );
        }
        let len: usize = kani::any();
        let start: usize = kani::any();
        if len <= total && start <= total - len {
            let end = start + len;
            check!(start <= end && end <= total);
            check_eq!(end - start, len);
            let back = total - end;
            check!(back <= total - start);
            check_eq!(total - start - back, len);
            kani::cover(len == 0 && start == total, "empty interval at the end");
            kani::cover(start > 0 && len > 0, "interior interval in length form");
            kani::cover(len == usize::MAX, "maximal interval in length form");
        }
    }

    // -------------------------------------------------------------------------
    // Shared verification helpers
    // -------------------------------------------------------------------------

    fn check_writable_region<T>(data: *const T, len: usize, writable: bool) {
        if writable {
            check!(crate::ub_checks::can_write(ptr::slice_from_raw_parts_mut(
                data.cast_mut(),
                len,
            )));
        }
    }

    fn check_slice<T: VerifyElem>(slice: &[T], base: *const T, start: usize, len: usize) {
        check!(slice.len() == len, "slice length matches the expected length");
        check!(
            slice.as_ptr() == base.wrapping_add(start),
            "slice pointer matches the expected start"
        );
        check!(region_is_readable(slice.as_ptr(), slice.len()));
        T::cover_observation(slice.as_ptr(), slice.len());
        // Check the first and last element accesses; scalar loads and writes
        // belong to the callers. Padding bytes are not compared.
        if let Some(first) = slice.first() {
            check!(element_is_readable(first), "first slice element is readable");
        }
        if let Some(last) = slice.last() {
            check!(element_is_readable(last), "last slice element is readable");
        }
    }

    fn touch_shared<T: VerifyElem>(slice: &mut &[T]) {
        check!(region_is_readable(slice.as_ptr(), slice.len()));
        if let Some(first) = slice.first() {
            let _value = *first;
        }
    }

    fn touch_mut<T: VerifyElem>(slice: &mut &mut [T]) {
        check_writable_region(slice.as_ptr(), slice.len(), true);
        check!(unsafe { observed_elements_valid(slice.as_ptr(), slice.len()) });
        if let Some(first) = slice.first_mut() {
            *first = kani::any();
        }
        if let Some(last) = slice.last_mut() {
            *last = kani::any();
        }
    }

    fn check_exact_hint<I>(iter: &I, count: usize)
    where
        I: ExactSizeIterator + TrustedRandomAccessNoCoerce,
    {
        check!(iter.size_hint() == (count, Some(count)), "size_hint matches exact remaining count");
        check!(iter.len() == count, "len matches exact remaining count");
        check!(
            TrustedRandomAccessNoCoerce::size(iter) == count,
            "trusted size matches exact remaining count"
        );
    }

    // Describe a known remaining interval without inverse pointer-distance queries.
    fn check_iter_region<T: VerifyElem>(
        ptr_field: NonNull<T>,
        end_or_len: *const T,
        base: *const T,
        start: usize,
        remaining: usize,
        writable: bool,
    ) {
        let current = base.wrapping_add(start);
        check!(ptr_field.as_ptr().cast_const() == current);
        if T::IS_ZST {
            check_eq!(end_or_len.addr(), remaining);
        } else {
            check!(end_or_len == current.wrapping_add(remaining));
        }
        check!(region_is_readable(current, remaining));
        check_writable_region(current, remaining, writable);
    }

    fn predicate_remainder(reverse: bool, result: Option<usize>, len: usize) -> (usize, usize) {
        if reverse {
            (0, result.unwrap_or(0))
        } else {
            match result {
                Some(index) => (index + 1, len - index - 1),
                None => (len, 0),
            }
        }
    }

    fn check_chunk_step_post<T: VerifyElem>(
        chunk: Option<&[T]>,
        base: *const T,
        len: usize,
        remaining_ptr: *const T,
        remaining: usize,
        size: usize,
        writable: bool,
        reverse: bool,
        exact: bool,
        back: bool,
    ) {
        kani::cover(chunk.is_some(), "chunk returned");
        kani::cover(chunk.is_none(), "no chunk returned");
        kani::cover(size > len, "chunk size exceeds remaining length");
        if let Some(chunk) = chunk {
            let chunk_len = chunk.len();
            check!(chunk_len <= size);
            check!(chunk_len <= len - remaining);
            let from_back = reverse != back;
            let start = if from_back { remaining } else { len - remaining - chunk_len };
            check_slice(chunk, base, start, chunk_len);
            check_writable_region(chunk.as_ptr(), chunk_len, writable);
            let remaining_start = if from_back { 0 } else { len - remaining };
            check!(remaining_ptr == base.wrapping_add(remaining_start));
        } else {
            check!(if exact { remaining < size } else { remaining == 0 });
        }
    }

    fn check_retained_ref<T: VerifyElem>(retained: Option<&mut T>) -> bool {
        if let Some(first) = retained {
            check!(element_is_readable(ptr::from_ref(first)));
            *first = kani::any();
            true
        } else {
            false
        }
    }

    fn check_disjoint_mut_pair<T: VerifyElem + PartialEq>(
        a: &mut T,
        b: &mut T,
        base: *const T,
        idx_a: usize,
        idx_b: usize,
        ordered: bool,
    ) {
        let a = crate::slice::from_mut(a);
        let b = crate::slice::from_mut(b);
        check_eq!(a.as_ptr(), base.wrapping_add(idx_a));
        check_eq!(b.as_ptr(), base.wrapping_add(idx_b));
        check_writable_region(a.as_ptr(), 1, true);
        check_writable_region(b.as_ptr(), 1, true);
        if !T::IS_ZST {
            if ordered {
                check!(a.as_ptr().wrapping_add(1).addr() <= b.as_ptr().addr());
            } else {
                check!(
                    a.as_ptr().wrapping_add(1).addr() <= b.as_ptr().addr()
                        || b.as_ptr().wrapping_add(1).addr() <= a.as_ptr().addr()
                );
            }
        }
        let first: T = kani::any();
        let second: T = kani::any();
        a[0] = first;
        b[0] = second;
        check!(a[0] == first && b[0] == second);
    }

    // All field bit patterns are valid; padding is deliberately unconstrained.
    // The byte model must not treat padding as an initialized-value obligation.
    #[repr(C)]
    #[derive(Clone, Copy, kani::Arbitrary)]
    struct Padded {
        byte: u8,
        word: u32,
    }

    #[repr(align(16))]
    #[derive(Clone, Copy, PartialEq, kani::Arbitrary)]
    struct AlignedZst;

    #[repr(align(32))]
    #[derive(Clone, Copy, kani::Arbitrary)]
    struct AlignedWord(u8);

    // Getter inputs deliberately overapproximate constructor states: every safe split
    // is admitted, including partitions whose main length is not a multiple of size.
    // Every original constructor partition is included (the constructor proofs below
    // establish its bounds). The getter's complete selected-range precondition suffices
    // even on these additional states. No constructor invariant is assumed away.
    //
    // Safe splitting preserves the allocation and mutable-region disjointness. Actual
    // constructors remain checked by gen_exact_constructor, and getter bodies execute
    // without stubs. This is a local getter proof, not a proof that the extra states
    // satisfy every other iterator method's invariants.
    fn any_exact_partition(len: usize) -> usize {
        kani::any_where(|split: &usize| *split <= len)
    }

    macro_rules! contract_iterator {
        (ChunksExact, $slice:expr, $size:expr) => {{
            let slice = $slice;
            let size = $size;
            let main_len = any_exact_partition(slice.len());
            let (main, rem) = slice.split_at(main_len);
            let v = any_slice(main);
            ChunksExact { v, rem, chunk_size: size }
        }};
        (ChunksExactMut, $slice:expr, $size:expr) => {{
            let slice = $slice;
            let size = $size;
            let main_len = any_exact_partition(slice.len());
            let (main, rem) = slice.split_at_mut(main_len);
            let v = any_slice_mut(main);
            ChunksExactMut { v, rem, chunk_size: size, _marker: PhantomData }
        }};
        (RChunksExact, $slice:expr, $size:expr) => {{
            let slice = $slice;
            let size = $size;
            let rem_len = any_exact_partition(slice.len());
            let (rem, main) = slice.split_at(rem_len);
            let v = any_slice(main);
            RChunksExact { v, rem, chunk_size: size }
        }};
        (RChunksExactMut, $slice:expr, $size:expr) => {{
            let slice = $slice;
            let size = $size;
            let rem_len = any_exact_partition(slice.len());
            let (rem, main) = slice.split_at_mut(rem_len);
            let v = any_slice_mut(main);
            RChunksExactMut { v, rem, chunk_size: size }
        }};
        ($iterator:ident, $slice:expr, $size:expr) => {
            $iterator::new($slice, $size)
        };
    }

    // These steps use only v and chunk_size. Project out rem while retaining
    // arbitrary offsets and the original allocation (check_exact_step_input_domain
    // and check_triplet_direct_next_allocation). Constructors, getters and access
    // sequences exercise the separate remainder itself.
    macro_rules! step_iterator {
        (ChunksExactMut, $storage:ident, $view:ident, $size:ident) => {
            ChunksExactMut {
                v: $storage.remaining_view().0,
                rem: &mut [],
                chunk_size: $size,
                _marker: PhantomData,
            }
        };
        (RChunksExactMut, $storage:ident, $view:ident, $size:ident) => {
            RChunksExactMut { v: $storage.remaining_view().0, rem: &mut [], chunk_size: $size }
        };
        ($iterator:ident, $storage:ident, $view:ident, $size:ident) => {
            $iterator::new($storage.$view(), $size)
        };
    }

    #[kani::proof]
    fn check_exact_step_input_domain() {
        let original_len: usize = kani::any();
        let main_len: usize = kani::any();
        let view_len: usize = kani::any();
        let start: usize = kani::any();
        if main_len <= original_len && view_len <= main_len && start <= main_len - view_len {
            check!(view_len <= original_len);
            check!(start <= original_len - view_len);
            kani::cover(main_len < original_len && view_len > 0, "nonempty ignored remainder");
            kani::cover(start > 0, "interior remaining slice");
            kani::cover(original_len == usize::MAX, "maximal length domain");
        }
        if view_len <= original_len && start <= original_len - view_len {
            let witness = original_len;
            check!(witness <= original_len && view_len <= witness && start <= witness - view_len);
            kani::cover(view_len == 0, "empty remaining slice has an original-state witness");
            kani::cover(
                view_len > 0 && view_len == original_len,
                "whole remaining slice has a witness",
            );
        }
    }

    #[kani::proof]
    fn check_triplet_direct_next_allocation() {
        let prefix: usize = kani::any();
        let original_bytes: usize = kani::any();
        let start_bytes: usize = kani::any();
        let view_bytes: usize = kani::any();
        if original_bytes < usize::MAX - prefix
            && view_bytes <= original_bytes
            && start_bytes <= original_bytes - view_bytes
        {
            let direct_prefix = prefix + start_bytes;
            let trailing = original_bytes - start_bytes - view_bytes;
            check!(direct_prefix + view_bytes + trailing == prefix + original_bytes);
            check!(trailing < usize::MAX - (direct_prefix + view_bytes));
            kani::cover(start_bytes > 0 && trailing > 0 && view_bytes > 0, "interior triplet view");
            kani::cover(view_bytes == 0 && trailing > 0, "allocated empty triplet view");
            kani::cover(view_bytes == original_bytes && original_bytes > 0, "whole triplet view");
        }
    }

    // -------------------------------------------------------------------------
    // Chunk getter contracts & odd-stride ([u8; 3]) helpers
    // -------------------------------------------------------------------------

    // A fresh iterator has no access history. The contract checks the result,
    // the unchanged iterator fields and whole-region access permissions.
    macro_rules! cover_chunk_getter {
        (partial, $iter:ident, $len:ident, $size:ident, $index:ident) => {
            kani::cover($len == 5 && $size == 2 && $index == 2, "partial final chunk");
            kani::cover($len == 1 && $size == 2 && $index == 0, "only a partial chunk");
        };
        (exact, $iter:ident, $len:ident, $size:ident, $index:ident) => {
            kani::cover($index == 0 && $size == 1 && $iter.rem.is_empty(), "empty remainder");
            // Concrete constructor-compatible split, also for the reverse direction.
            kani::cover(
                $index == 0 && $size == 2 && $len == 2 && $iter.rem.len() == 1,
                "one complete chunk and a shorter remainder",
            );
        };
    }

    macro_rules! gen_chunk_contract {
        ($iterator:ident, $ty:ty, $view:ident, $kind:ident) => {
            #[kani::proof_for_contract(
                <$iterator<'_, $ty> as crate::iter::traits::iterator::Iterator>::__iterator_get_unchecked
            )]
            #[kani::solver(cadical)]
            fn check_get_unchecked_contract() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::any();
                let size = kani::any_where(|n: &usize| *n > 0);
                let mut iter = contract_iterator!($iterator, storage.$view(), size);
                let len = iter.v.len();
                // The wrapper supplies the complete checked-product precondition.
                // The redundant index bound follows from check_getter_argument_bounds.
                let index = kani::any_where(|i: &usize| *i < len);
                let result = unsafe { iter.__iterator_get_unchecked(index) };
                check!(region_is_readable(result.as_ptr(), result.len()));
                <$ty>::cover_observation(result.as_ptr(), result.len());
                kani::cover(index == 0 && size == 1 && len == 1, "first unchecked item");
                kani::cover(index == 1 && size == 1 && len == 2, "nonzero final index");
                cover_chunk_getter!($kind, iter, len, size, index);
            }
        };
    }

    // Choose the allocation and views independently. This avoids carrying
    // the constructor's split operations into the exact getter proofs.
    fn triplet_getter_input<const REVERSE: bool, const WRITABLE: bool>()
    -> (SymbolicSlice<[u8; 3]>, *mut [u8; 3], usize) {
        const WIDTH: usize = mem::size_of::<[u8; 3]>();
        const CAP: usize = isize::MAX as usize / WIDTH;
        // SAFETY: CBMC supplies the immutable allocation limit.
        let limit = unsafe { __CPROVER_max_malloc_size };
        let bytes = kani::any_where(|bytes: &usize| *bytes > 0 && *bytes < limit);
        let len = kani::any_where(|len: &usize| *len > 0 && *len <= CAP && *len * WIDTH <= bytes);
        let main_bytes = len * WIDTH;
        let start = kani::any_where(|start: &usize| *start <= bytes - main_bytes);
        let space = if REVERSE { start } else { bytes - start - main_bytes };
        let rem_len = kani::any_where(|len: &usize| *len <= CAP && *len * WIDTH <= space);
        let gap = kani::any_where(|gap: &usize| *gap <= space - rem_len * WIDTH);
        let rem_start = if REVERSE { gap } else { start + main_bytes + gap };
        check!(if REVERSE {
            rem_start + rem_len * WIDTH <= start
        } else {
            start + main_bytes <= rem_start
        });
        kani::cover(rem_len > 0, "disjoint nonempty input views");

        let mut allocation = ptr::null_mut();
        // SAFETY: the requested size is positive and fits the backend's
        // pointer model. The output pointer is live and alignment is valid.
        let status = unsafe { posix_memalign(&mut allocation, mem::size_of::<*mut u8>(), bytes) };
        kani::assume(status == 0);
        // SAFETY: this is live, exclusively owned storage with no references.
        unsafe { __CPROVER_havoc_object(allocation) };

        let data = allocation.wrapping_add(start).cast::<[u8; 3]>();
        let rem = allocation.wrapping_add(rem_start).cast::<[u8; 3]>();
        // Derive both permissions from the checked placement and allocation.
        check!(crate::ub_checks::can_dereference(ptr::slice_from_raw_parts(data, len)));
        check!(crate::ub_checks::can_dereference(ptr::slice_from_raw_parts(rem, rem_len)));
        check_writable_region(data, len, WRITABLE);
        check_writable_region(rem, rem_len, WRITABLE);
        unsafe { SYMBOLIC_SLICE_ACTIVE = true };
        (SymbolicSlice { data, len, allocation }, rem, rem_len)
    }

    // Byte coordinates in the original allocation. The input guard is
    // shared so the two placements and the allocation proof cannot diverge.
    struct TripletPlacement {
        input: usize,
        prefix: usize,
        start: usize,
        main: usize,
        partition: usize,
    }

    fn triplet_placement(reverse: bool) -> TripletPlacement {
        let input: usize = kani::any();
        let prefix: usize = kani::any();
        let start: usize = kani::any();
        let main: usize = kani::any();
        let partition: usize = kani::any();
        // SAFETY: CBMC supplies this immutable allocation limit.
        let limit = unsafe { __CPROVER_max_malloc_size };
        kani::assume(
            input < limit
                && prefix < limit - input
                && input <= isize::MAX as usize
                && partition <= input
                && start <= input
                && main > 0
                && main <= input - start
                && if reverse { partition <= start } else { start + main <= partition },
        );
        TripletPlacement { input, prefix, start, main, partition }
    }

    // Scale arbitrary element counts up to Rust's layout bound. When the
    // partition represents this split, check both positions in the allocation.
    #[kani::proof]
    #[kani::solver(cadical)]
    fn check_triplet_getter_input_domain_scale() {
        const WIDTH: usize = mem::size_of::<[u8; 3]>();
        let TripletPlacement { prefix, input, partition, .. } = triplet_placement(kani::any());
        let elements: usize = kani::any();
        let split: usize = kani::any();
        if split <= elements && elements <= isize::MAX as usize / WIDTH {
            let bytes = elements * WIDTH;
            let before = split * WIDTH;
            let after = (elements - split) * WIDTH;
            check!(before <= bytes && bytes <= isize::MAX as usize);
            check_eq!(after, bytes - before);
            if input == bytes && partition == before {
                check_eq!(prefix + partition + after, prefix + input);
                kani::cover(prefix == 1 && split > 0 && split < elements, "interior element split");
            }
            kani::cover(elements == isize::MAX as usize / WIDTH, "largest representable layout");
        }
    }

    #[kani::proof]
    #[kani::solver(cadical)]
    fn check_triplet_getter_input_domain_forward() {
        let TripletPlacement { input, prefix, start, main, partition } = triplet_placement(false);
        let data = prefix + start;
        let remainder = prefix + partition;
        let rem = input - partition;
        let space = prefix + input - data - main;
        let gap = remainder - data - main;
        check!(rem <= space && gap <= space - rem);
        check_eq!(data + main + gap, remainder);
        kani::cover(gap == 0 && rem > 0, "adjacent trailing remainder");
        kani::cover(gap > 0 && rem == 0, "empty trailing remainder after a gap");
    }

    #[kani::proof]
    #[kani::solver(cadical)]
    fn check_triplet_getter_input_domain_reverse() {
        let TripletPlacement { prefix, start, partition, .. } = triplet_placement(true);
        let data = prefix + start;
        let rem = partition;
        let space = data;
        // Reverse gap is measured from the allocation base, not from the main view.
        let remainder = prefix;
        let gap = remainder;
        check!(rem <= space && gap <= space - rem);
        check_eq!(gap, prefix);
        check_eq!(gap + rem + (start - partition), data);
        kani::cover(prefix == 1 && rem > 0 && start == rem, "unaligned prefix, adjacent views");
        kani::cover(prefix > 0 && rem == 0, "empty leading remainder");
    }

    #[kani::proof]
    #[kani::solver(cadical)]
    fn check_triplet_getter_input_domain_allocation() {
        let TripletPlacement { input, prefix, start, main, .. } = triplet_placement(kani::any());
        let bytes = prefix + input;
        let data = prefix + start;
        check!(0 < bytes && bytes < unsafe { __CPROVER_max_malloc_size });
        check!(main <= bytes && data <= bytes - main);
        kani::cover(start > 0 && start + main < input, "interior main view");
        kani::cover(prefix == 1 && main == 3, "prefix need not be a multiple of three");
    }

    // A subregion of an accessible triplet slice has the same allocation
    // and access permissions. Prove this in element coordinates, independently
    // of the getter's calculation of its starting index.
    #[cfg_attr(kani, kani::modifies())]
    #[requires(
        size > 0 && size <= len && start <= len.wrapping_sub(size)
            && len <= isize::MAX as usize / 3
            && crate::ub_checks::can_dereference(ptr::slice_from_raw_parts(base, len))
            && (!writable || crate::ub_checks::can_write(
                ptr::slice_from_raw_parts_mut(base.cast_mut(), len)
            ))
    )]
    #[ensures(|_| {
        let selected = base.wrapping_add(start);
        crate::ub_checks::same_allocation(base, selected)
            && crate::ub_checks::can_dereference(ptr::slice_from_raw_parts(selected, size))
            && (!writable || crate::ub_checks::can_write(
                ptr::slice_from_raw_parts_mut(selected.cast_mut(), size)
            ))
    })]
    fn triplet_chunk_region(
        base: *const [u8; 3],
        len: usize,
        start: usize,
        size: usize,
        writable: bool,
    ) {
    }

    #[kani::proof_for_contract(triplet_chunk_region)]
    fn check_triplet_chunk_region() {
        reset_observation();
        let storage = SymbolicSlice::<[u8; 3]>::with_suffix();
        let size = kani::any_where(|size: &usize| *size > 0 && *size <= storage.len);
        let start = kani::any_where(|start: &usize| *start <= storage.len - size);
        let writable = kani::any();
        triplet_chunk_region(storage.data, storage.len, start, size, writable);
        kani::cover(start == 0 && size == storage.len, "whole-region access");
        kani::cover(start > 0 && writable, "interior writable chunk");
        kani::cover(!writable, "read-only contract branch");
    }

    impl kani::Arbitrary for *mut [[u8; 3]] {
        fn any() -> Self {
            // This is a raw wide pointer: both data bits and length are
            // unconstrained. The verified split postcondition constrains its
            // result to the original allocation and precise subslice.
            ptr::slice_from_raw_parts_mut(kani::any::<usize>() as *mut [u8; 3], kani::any())
        }
    }

    #[kani::proof_for_contract(<*mut [[u8; 3]]>::split_at_mut_unchecked)]
    #[kani::solver(cadical)]
    fn check_triplet_split_at_mut_unchecked_contract() {
        reset_observation();
        let mut storage = SymbolicSlice::<[u8; 3]>::with_suffix();
        let slice = storage.as_mut_slice();
        let raw: *mut [[u8; 3]] = slice;
        let mid: usize = kani::any();
        let (head, tail) = unsafe { raw.split_at_mut_unchecked(mid) };
        kani::cover(head.len() == 0, "empty prefix");
        kani::cover(tail.len() == 0, "empty suffix");
        kani::cover(head.len() > 0 && tail.len() > 0, "interior split");
    }

    macro_rules! gen_exact_chunk_contract {
        (
            byte_triplet,
            $iterator:ident,
            $standard:tt,
            ($raw_view:ident, $reverse:literal, $writable:literal $(, $marker:ident)?)
        ) => {
            #[kani::proof_for_contract(
                <$iterator<'_, [u8; 3]> as crate::iter::traits::iterator::Iterator>::__iterator_get_unchecked
            )]
            #[kani::solver(cadical)]
            #[kani::stub_verified(triplet_chunk_region)]
            fn check_get_unchecked_contract() {
                reset_observation();
                let (storage, rem, rem_len) = triplet_getter_input::<$reverse, $writable>();
                let base = storage.data.cast_const();
                let len = storage.len;
                let size = kani::any_where(|size: &usize| *size > 0 && *size <= len);
                // SAFETY: both views have live, initialized, aligned storage,
                // and their byte ranges are disjoint.
                let mut iter = $iterator {
                    v: unsafe { $raw_view(storage.data, len) },
                    rem: unsafe { $raw_view(rem, rem_len) },
                    chunk_size: size,
                    $(_marker: $marker,)?
                };
                // Select exactly the indices allowed by the native range precondition.
                let index = kani::any_where(|index: &usize| {
                    *index < len
                        && index.checked_mul(size).is_some_and(|skipped| skipped <= len - size)
                });
                let skipped = index.wrapping_mul(size);
                let remaining = len.wrapping_sub(skipped);
                let start = if $reverse { remaining.wrapping_sub(size) } else { skipped };
                triplet_chunk_region(base, len, start, size, $writable);
                // SAFETY: the complete selected range fits and no earlier
                // unchecked access has taken place on this iterator.
                let result = unsafe { iter.__iterator_get_unchecked(index) };
                check!(crate::ub_checks::same_allocation(base, result.as_ptr()));
                check!(region_is_readable(result.as_ptr(), result.len()));
                kani::cover(index == 0 && size == 1 && len == 1, "first unchecked item");
                kani::cover(index == 1 && size == 1 && len == 2, "nonzero final index");
                cover_chunk_getter!(exact, iter, len, size, index);
            }
        };
        ($module:ident, $iterator:ident, ($ty:ty, $view:ident), $triplet:tt) => {
            gen_chunk_contract!($iterator, $ty, $view, exact);
        };
    }

    // -------------------------------------------------------------------------
    // Per-iterator harness generators
    // -------------------------------------------------------------------------

    macro_rules! is_writable {
        (as_slice) => {
            false
        };
        (as_mut_slice) => {
            true
        };
    }

    macro_rules! call_step {
        (next, $iter:ident, $n:ident) => {
            $iter.next()
        };
        (next_back, $iter:ident, $n:ident) => {
            $iter.next_back()
        };
        (nth, $iter:ident, $n:ident) => {
            $iter.nth($n)
        };
        (nth_back, $iter:ident, $n:ident) => {
            $iter.nth_back($n)
        };
    }

    macro_rules! step_index {
        (next, $n:ident) => {
            0
        };
        (next_back, $n:ident) => {
            0
        };
        (nth, $n:ident) => {
            $n
        };
        (nth_back, $n:ident) => {
            $n
        };
    }

    // Check the actual step, including the raw splits, and both resulting regions.
    macro_rules! gen_chunk_step {
        (@cover_overflow nth, $n:ident, $size:ident) => {
            kani::cover($n.checked_mul($size).is_none(), "nth multiplication overflow");
        };
        (@cover_overflow $other:ident, $n:ident, $size:ident) => {};
        (
            $module:ident,
            $name:ident,
            $ty:ty,
            $iterator:ident,
            $method:ident,
            $view:ident,
            $pointer:ident,
            $reverse:expr,
            $exact:expr,
            $back:expr,
            $touch:ident
        ) => {
            chunk_step_solver!($module, $iterator, $method,
                #[kani::proof]
                fn $name() {
                    reset_observation();
                    let mut storage = if $exact {
                        SymbolicSlice::<$ty>::for_view()
                    } else {
                        SymbolicSlice::<$ty>::any()
                    };
                    let size = kani::any_where(|size: &usize| *size > 0);
                    kani::cover(true, "admissible symbolic size");
                    let mut iter = step_iterator!($iterator, storage, $view, size);
                    let base = iter.v.$pointer() as *const $ty;
                    let len = iter.v.len();
                    let n: usize = kani::any();
                    let mut result = call_step!($method, iter, n);
                    let remaining = iter.v.len();
                    check!(remaining <= len);
                    let remaining_ptr = iter.v.$pointer() as *const $ty;
                    check!(region_is_readable(remaining_ptr, remaining));
                    check_writable_region(remaining_ptr, remaining, is_writable!($view));
                    check_chunk_step_post(
                        result.as_deref(),
                        base,
                        len,
                        remaining_ptr,
                        remaining,
                        size,
                        is_writable!($view),
                        $reverse,
                        $exact,
                        $back,
                    );
                    if let Some(ref mut chunk) = result {
                        $touch(chunk);
                    }
                    gen_chunk_step!(@cover_overflow $method, n, size);
                }
            );
        };
    }

    // Mutable chunk `nth_back` and `size_hint` are verified unboundedly for
    // generic `T` with stock VeriFast 26.10 in `verifast-proofs/core/slice/iter.rs/`.
    macro_rules! gen_chunk_methods {
        (
            $module:ident,
            $ty:ty,
            $iterator:ident,
            $view:ident,
            $pointer:ident,
            $reverse:expr,
            $exact:expr,
            $touch:ident
        ) => {
            gen_chunk_step!(
                $module, check_next, $ty, $iterator, next, $view, $pointer, $reverse, $exact,
                false, $touch
            );
            gen_chunk_step!(
                $module, check_nth, $ty, $iterator, nth, $view, $pointer, $reverse, $exact, false,
                $touch
            );
            gen_chunk_step!(
                $module,
                check_next_back,
                $ty,
                $iterator,
                next_back,
                $view,
                $pointer,
                $reverse,
                $exact,
                true,
                $touch
            );
        };
    }

    macro_rules! gen_exact_constructor {
        ($ty:ty, $iterator:ident, $view:ident, $pointer:ident, $reverse:expr) => {
            #[kani::proof]
            #[kani::solver(cadical)]
            fn check_new() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::any();
                let slice = storage.$view();
                let base = slice.as_ptr();
                let len = slice.len();
                let size = kani::any_where(|size: &usize| *size > 0);
                kani::cover(true, "admissible symbolic size");
                let iter = $iterator::new(slice, size);
                let main_len = iter.v.len();
                let rem_len = iter.rem.len();
                check!(main_len <= len && rem_len == len - main_len);
                check!(rem_len < size);
                let main_start = if $reverse { rem_len } else { 0 };
                let rem_start = if $reverse { 0 } else { main_len };
                let main_ptr = iter.v.$pointer() as *const $ty;
                check!(main_ptr == base.wrapping_add(main_start));
                check_slice(&iter.rem, base, rem_start, rem_len);
                check!(region_is_readable(main_ptr, main_len));
                check_writable_region(main_ptr, main_len, is_writable!($view));
                check_writable_region(iter.rem.as_ptr(), rem_len, is_writable!($view));
                kani::cover(rem_len == 0, "empty remainder");
                kani::cover(
                    size == 2 && main_len == 2 && rem_len == 1,
                    "one complete chunk and a nonempty remainder",
                );
                kani::cover(size > len, "whole input is remainder");
            }
        };
    }

    macro_rules! gen_chunk_last {
        ($ty:ty, $iterator:ident, $view:ident, $pointer:ident, $reverse:expr, $touch:ident) => {
            #[kani::proof]
            #[kani::solver(cadical)]
            fn check_last() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::any();
                let slice = storage.$view();
                let size = kani::any_where(|size: &usize| *size > 0);
                kani::cover(true, "admissible symbolic size");
                let iter = $iterator::new(slice, size);
                let base = iter.v.$pointer() as *const $ty;
                let len = iter.v.len();
                let mut result = iter.last();
                if let Some(ref mut chunk) = result {
                    check!(chunk.len() > 0 && chunk.len() <= len);
                    let start = if $reverse { 0 } else { len - chunk.len() };
                    check_slice(chunk, base, start, chunk.len());
                    $touch(chunk);
                }
                kani::cover(result.is_some(), "last chunk returned");
                kani::cover(result.is_none(), "empty iterator");
            }
        };
    }

    macro_rules! gen_iter_step {
        (
            @remainder nth_back, $view:ident, $iter:ident, $base:ident,
            $len:ident, $index:ident, $returned:ident, $back:expr
        ) => {
            let remaining = if $returned { $len - $index - 1 } else { 0 };
            check_iter_region(
                $iter.ptr,
                $iter.end_or_len,
                $base,
                0,
                remaining,
                is_writable!($view),
            );
        };
        (
            @remainder $other:ident, $view:ident, $iter:ident, $base:ident,
            $len:ident, $index:ident, $returned:ident, $back:expr
        ) => {
            if $returned {
                check_eq!($iter.len(), $len - $index - 1);
                let rem_start = if $back { 0 } else { $index + 1 };
                check!($iter.ptr.as_ptr().cast_const() == $base.wrapping_add(rem_start));
            } else {
                check_eq!($iter.len(), 0);
            }
            check!($iter.is_safe());
        };
        ($name:ident, $ty:ty, $iterator:ident, $view:ident, $method:ident, $back:expr) => {
            #[kani::proof]
            #[kani::solver(cadical)]
            fn $name() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::any();
                let slice = storage.$view();
                let base = slice.as_ptr();
                let len = slice.len();
                let mut iter = $iterator::new(slice);
                let n: usize = kani::any();
                let index = step_index!($method, n);
                let result = call_step!($method, iter, n);
                check_eq!(result.is_some(), index < len);
                let returned = result.is_some();
                if let Some(item) = result {
                    let offset = if $back { len - 1 - index } else { index };
                    check!(ptr::from_ref(item) == base.wrapping_add(offset));
                    check!(element_is_readable(ptr::from_ref(item)));
                    let _value = *item;
                }
                gen_iter_step!(
                    @remainder $method, $view, iter, base, len, index, returned, $back
                );
                kani::cover(returned, "element returned and iterator remains safe");
                kani::cover(!returned, "element absent and iterator remains safe");
            }
        };
    }

    macro_rules! gen_iter_advance {
        ($name:ident, $ty:ty, $iterator:ident, $view:ident, $method:ident, $back:expr) => {
            #[kani::proof]
            #[kani::solver(cadical)]
            fn $name() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::any();
                let slice = storage.$view();
                let base = slice.as_ptr();
                let len = slice.len();
                let mut iter = $iterator::new(slice);
                let n: usize = kani::any();
                let advanced = n.min(len);
                let result = iter.$method(n);
                match result {
                    Ok(()) => check!(n <= len),
                    Err(remaining) => {
                        check!(n > len);
                        check_eq!(remaining.get(), n - advanced);
                    }
                }
                check_eq!(iter.len(), len - advanced);
                let start = if $back { 0 } else { advanced };
                check!(iter.ptr.as_ptr().cast_const() == base.wrapping_add(start));
                check!(iter.is_safe());
                kani::cover(n == 0, "advance zero");
                kani::cover(n == len, "advance exactly to end");
                kani::cover(n > len, "advance past end");
            }
        };
    }

    macro_rules! gen_predicate_state {
        (@invoke owned, $iter:ident, $method:ident, $state:ident) => {
            $iter.$method($state)
        };
        (@invoke borrowed, $iter:ident, $method:ident, $state:ident) => {
            $iter.$method(&mut $state)
        };
        (
            $name:ident, $ty:ty, $iterator:ident, $view:ident, $method:ident, $rev:expr, $mode:ident
        ) => {
            #[kani::proof]
            #[kani::solver(cadical)]
            fn $name() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::any();
                let slice = storage.$view();
                let base = slice.as_ptr();
                let len = slice.len();
                let mut iter = $iterator::new(slice);
                #[allow(unused_mut)]
                let mut state = Predicate(kani::any());
                let result = gen_predicate_state!(@invoke $mode, iter, $method, state);
                if let Some(index) = result {
                    check!(index < len);
                }
                let (start, remaining) = predicate_remainder($rev, result, len);
                check_iter_region(
                    iter.ptr,
                    iter.end_or_len,
                    base,
                    start,
                    remaining,
                    is_writable!($view),
                );
                kani::cover(result.is_some(), "stateful predicate matches");
                kani::cover(result.is_none() && len > 0, "stateful predicate does not match");
            }
        };
    }

    macro_rules! gen_iter_predicate {
        (
            $name:ident,
            $ty:ty,
            $iterator:ident,
            $view:ident,
            $method:ident,
            $rev:expr,
            $match_msg:literal,
            $miss_msg:literal
        ) => {
            #[kani::proof]
            #[kani::solver(cadical)]
            fn $name() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::any();
                let slice = storage.$view();
                let base = slice.as_ptr();
                let len = slice.len();
                let mut iter = $iterator::new(slice);
                let result = iter.$method(|item| {
                    check!(element_is_readable(ptr::from_ref(item)));
                    let _value = *item;
                    kani::any::<bool>()
                });
                if let Some(index) = result {
                    check!(index < len);
                }
                let (start, remaining) = predicate_remainder($rev, result, len);
                check_iter_region(
                    iter.ptr,
                    iter.end_or_len,
                    base,
                    start,
                    remaining,
                    is_writable!($view),
                );
                kani::cover(result.is_some(), $match_msg);
                kani::cover(result.is_none() && len > 0, $miss_msg);
            }
        };
    }

    macro_rules! gen_iter_family {
        ($ty:ty, $iterator:ident, $view:ident) => {
            gen_predicate_state!(
                check_position_owned_state,
                $ty,
                $iterator,
                $view,
                position,
                false,
                owned
            );
            gen_predicate_state!(
                check_position_borrowed_state,
                $ty,
                $iterator,
                $view,
                position,
                false,
                borrowed
            );
            gen_predicate_state!(
                check_rposition_owned_state,
                $ty,
                $iterator,
                $view,
                rposition,
                true,
                owned
            );
            gen_predicate_state!(
                check_rposition_borrowed_state,
                $ty,
                $iterator,
                $view,
                rposition,
                true,
                borrowed
            );

            #[kani::proof]
            #[kani::solver(cadical)]
            fn check_new_and_queries() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::any();
                let slice = storage.$view();
                let base = slice.as_ptr();
                let len = slice.len();
                let iter = $iterator::new(slice);
                check!(iter.is_safe());
                check_slice(iter.make_slice(), base, 0, len);
                check_eq!(iter.len(), len);
                check_eq!(iter.is_empty(), len == 0);
                check_eq!(iter.size_hint(), (len, Some(len)));
                check_eq!(iter.count(), len);
                kani::cover(len == 0, "empty iterator");
                kani::cover(len > 1, "multiple elements");
            }

            gen_iter_step!(check_next, $ty, $iterator, $view, next, false);
            gen_iter_step!(check_nth, $ty, $iterator, $view, nth, false);
            gen_iter_step!(check_next_back, $ty, $iterator, $view, next_back, true);
            gen_iter_step!(check_nth_back, $ty, $iterator, $view, nth_back, true);
            gen_iter_advance!(check_advance_by, $ty, $iterator, $view, advance_by, false);
            gen_iter_advance!(check_advance_back_by, $ty, $iterator, $view, advance_back_by, true);

            #[kani::proof]
            #[kani::solver(cadical)]
            fn check_last() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::any();
                let slice = storage.$view();
                let base = slice.as_ptr();
                let len = slice.len();
                let result = $iterator::new(slice).last();
                check_eq!(result.is_some(), len > 0);
                if let Some(item) = result {
                    check!(ptr::from_ref(item) == base.wrapping_add(len - 1));
                    check!(element_is_readable(ptr::from_ref(item)));
                    let _value = *item;
                }
                kani::cover(len == 0, "last on empty iterator");
                kani::cover(len > 0, "last element returned");
            }

            #[kani::proof]
            #[kani::solver(cadical)]
            fn check_fold() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::any();
                // Unit accumulator isolates access safety from arithmetic in the callback.
                $iterator::new(storage.$view()).fold((), |(), item| {
                    check!(element_is_readable(ptr::from_ref(item)));
                    let _value = *item;
                    kani::cover(true, "fold callback reached");
                });
            }

            #[kani::proof]
            #[kani::solver(cadical)]
            fn check_for_each() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::any();
                $iterator::new(storage.$view()).for_each(|item| {
                    check!(element_is_readable(ptr::from_ref(item)));
                    let _value = *item;
                    kani::cover(true, "for_each callback reached");
                });
            }

            gen_iter_predicate!(
                check_position,
                $ty,
                $iterator,
                $view,
                position,
                false,
                "position match",
                "position no match on nonempty input"
            );
            gen_iter_predicate!(
                check_rposition,
                $ty,
                $iterator,
                $view,
                rposition,
                true,
                "rposition match",
                "rposition no match on nonempty input"
            );
        };
    }

    macro_rules! gen_iter_mut_shared_view {
        ($name:ident, $ty:ty, $view:ident) => {
            #[kani::proof]
            #[kani::solver(cadical)]
            fn $name() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::for_view();
                let (slice, _) = storage.remaining_view();
                let base = slice.as_ptr();
                let len = slice.len();
                let mut iter = IterMut::new(slice);
                let view: &[$ty] = iter.$view();
                check_slice(view, base, 0, len);
                check_eq!(iter.len(), len);
                // The returned shared borrow has ended before mutable reuse.
                let reused = iter.next();
                check_eq!(reused.is_some(), len != 0);
                kani::cover(len == 0, "empty shared view");
                kani::cover(reused.is_some(), "mutable reuse after shared view");
            }
        };
    }

    macro_rules! gen_iter_mut_loop_callbacks {
        (
            $ty:ty,
            $owned:ident,
            $mutating:ident,
            $retaining:ident,
            $run:ident,
            $owned_msg:literal,
            $mut_msg:literal,
            $retain_msg:literal
        ) => {
            #[kani::proof]
            #[kani::solver(cadical)]
            fn $owned() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::any();
                gen_iter_mut_loop_callbacks!(@call $run, storage, Toggle(kani::any()));
                kani::cover(storage.len > 0, $owned_msg);
            }

            #[kani::proof]
            #[kani::solver(cadical)]
            fn $mutating() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::any();
                gen_iter_mut_loop_callbacks!(@mut $run, storage, $mut_msg);
            }

            // Also exercises writes through an external closure capture so loop
            // frame inference accounts for the capture as well as slice storage.
            #[kani::proof]
            #[kani::solver(cadical)]
            fn $retaining() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::any();
                let mut retained = None;
                gen_iter_mut_loop_callbacks!(
                    @call $run, storage, RetainFirst { retained: &mut retained }
                );
                if check_retained_ref(retained) {
                    kani::cover(true, $retain_msg);
                }
            }
        };
        (@call fold, $storage:ident, $cb:expr) => {
            IterMut::new($storage.as_mut_slice()).fold((), $cb);
        };
        (@call for_each, $storage:ident, $cb:expr) => {
            IterMut::new($storage.as_mut_slice()).for_each($cb);
        };
        (@mut fold, $storage:ident, $msg:literal) => {
            IterMut::new($storage.as_mut_slice()).fold((), |(), item| {
                check!(element_is_readable(ptr::from_ref(item)));
                *item = kani::any();
                kani::cover(true, $msg);
            });
        };
        (@mut for_each, $storage:ident, $msg:literal) => {
            IterMut::new($storage.as_mut_slice()).for_each(|item| {
                check!(element_is_readable(ptr::from_ref(item)));
                *item = kani::any();
                kani::cover(true, $msg);
            });
        };
    }

    macro_rules! gen_iter_mut_views {
        ($ty:ty) => {
            gen_iter_mut_loop_callbacks!(
                $ty,
                check_fold_owned_state,
                check_fold_mutating,
                check_fold_mutating_and_retaining,
                fold,
                "nonempty iterator after owned-state fold",
                "fold writes through returned mutable reference",
                "first reference retained across fold callbacks"
            );
            gen_iter_mut_loop_callbacks!(
                $ty,
                check_for_each_owned_state,
                check_for_each_mutating,
                check_for_each_mutating_and_retaining,
                for_each,
                "nonempty iterator after owned-state for_each",
                "for_each writes through returned mutable reference",
                "first reference retained across later callbacks"
            );

            #[kani::proof]
            #[kani::solver(cadical)]
            fn check_into_slice() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::for_view();
                let (slice, proper) = storage.remaining_view();
                let base = slice.as_ptr();
                let len = slice.len();
                let iter = IterMut::new(slice);
                let mut remaining = iter.into_slice();
                check_slice(remaining, base, 0, len);
                touch_mut(&mut remaining);
                kani::cover(remaining.is_empty(), "empty remaining slice");
                kani::cover(!remaining.is_empty(), "nonempty remaining slice");
                kani::cover(len > 0 && proper, "nonempty remaining subregion");
            }

            #[kani::proof]
            #[kani::solver(cadical)]
            fn check_as_mut_slice() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::for_view();
                let (slice, proper) = storage.remaining_view();
                let base = slice.as_ptr();
                let len = slice.len();
                let mut iter = IterMut::new(slice);
                {
                    let mut view = iter.as_mut_slice();
                    check_slice(view, base, 0, len);
                    touch_mut(&mut view);
                }
                check!(iter.len() == len, "reborrow preserves the remaining length");
                check!(iter.is_safe(), "iterator remains safe after the reborrow");
                kani::cover(len > 0 && proper, "nonempty reborrowed subregion");
                let reused = iter.next();
                check_eq!(reused.is_some(), len > 0);
                kani::cover(reused.is_some(), "iterator reused after reborrow ends");
            }

            #[kani::proof]
            #[kani::solver(cadical)]
            fn check_retained_mutable_elements() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::any();
                let slice = storage.as_mut_slice();
                let base = slice.as_ptr();
                let len = slice.len();
                kani::assume(len >= 2);
                kani::cover(true, "two retained ends are admissible");
                let mut iter = IterMut::new(slice);
                let first = iter.next().unwrap();
                let last = iter.next_back().unwrap();
                check!(ptr::from_ref(first) == base);
                check!(ptr::from_ref(last) == base.wrapping_add(len - 1));
                let mut middle = iter.into_slice();
                check_slice(middle, base, 1, len - 2);
                *first = kani::any();
                touch_mut(&mut middle);
                *last = kani::any();
                kani::cover(len == 2, "two retained ends and empty middle");
                kani::cover(len > 2, "two retained ends and nonempty middle");
            }
        };
    }

    macro_rules! gen_windows {
        ($ty:ty) => {
            #[kani::proof_for_contract(
                <Windows<'_, $ty> as crate::iter::traits::iterator::Iterator>::__iterator_get_unchecked
            )]
            #[kani::solver(cadical)]
            fn check_get_unchecked_contract() {
                reset_observation();
                let storage = SymbolicSlice::<$ty>::any();
                let size: NonZero<usize> = kani::any();
                let mut iter = Windows::new(storage.as_slice(), size);
                let len = iter.v.len();
                let base = iter.v.as_ptr();
                let count = if len < size.get() { 0 } else { len - size.get() + 1 };
                check_exact_hint(&iter, count);
                let index: usize = kani::any();
                // SAFETY: target precondition is assumed by proof_for_contract; no history.
                let result = unsafe { iter.__iterator_get_unchecked(index) };
                check_slice(result, base, index, size.get());
                check_exact_hint(&iter, count);
                kani::cover(index == 0, "first window");
                kani::cover(index == count - 1, "last window");
            }
        };
    }

    macro_rules! gen_array_windows_step {
        ($name:ident, $ty:ty, $n:expr, $method:ident, $back:expr) => {
            #[kani::proof]
            #[kani::solver(cadical)]
            fn $name() {
                reset_observation();
                let storage = SymbolicSlice::<$ty>::any();
                let slice = storage.as_slice();
                let base = slice.as_ptr();
                let len = slice.len();
                let mut iter = ArrayWindows::<$ty, $n>::new(slice);
                let n: usize = kani::any();
                let index = step_index!($method, n);
                let count = len.checked_sub($n).map_or(0, |n| n + 1);
                let result = call_step!($method, iter, n);
                check_eq!(result.is_some(), index < count);
                let skipped = index.min(len);
                let remaining = len - skipped - usize::from(result.is_some());
                let remaining_start =
                    if $back { 0 } else { skipped + usize::from(result.is_some()) };
                check_eq!(iter.v.len(), remaining);
                check!(iter.v.as_ptr() == base.wrapping_add(remaining_start));
                if let Some(window) = result {
                    let start = if $back { len - index - $n } else { index };
                    check_slice(window, base, start, $n);
                }
                let expected_count = count.saturating_sub(index).saturating_sub(1);
                check_exact_hint(&iter, expected_count);
                kani::cover(result.is_some(), "array window returned");
                kani::cover(result.is_none(), "array window absent");
                kani::cover(len < $n, "input shorter than window");
                kani::cover(len == $n, "input exactly one window");
            }
        };
    }

    macro_rules! gen_array_windows {
        ($ty:ty, $n:expr) => {
            // Native proof_for_contract cannot resolve const-generic Self yet
            // (kani#4999). Execute the real getter with its caller bounds here.
            #[kani::proof]
            #[kani::solver(cadical)]
            fn check_get_unchecked() {
                reset_observation();
                let storage = SymbolicSlice::<$ty>::any();
                let slice = storage.as_slice();
                let base = slice.as_ptr();
                let len = slice.len();
                let mut iter = ArrayWindows::<$ty, $n>::new(slice);
                // The instantiated widths are positive. A valid index selects
                // a complete array inside the remaining input.
                let count = len.checked_sub($n).map_or(0, |n| n + 1);
                let index = kani::any_where(|index: &usize| *index < count);
                kani::cover(true, "admissible unchecked array-window index");
                // SAFETY: index < len - N + 1. This fresh iterator has no
                // access history; only the result and iterator metadata follow.
                let window = unsafe { iter.__iterator_get_unchecked(index) };
                check_slice(window, base, index, $n);
                check_eq!(iter.v.len(), len);
                check!(iter.v.as_ptr() == base);
                kani::cover(index == 0, "first unchecked array window");
                kani::cover(index == count - 1, "last unchecked array window");
                kani::cover(index > 0, "nonzero unchecked array-window index");
            }
            gen_array_windows_step!(check_next, $ty, $n, next, false);
            gen_array_windows_step!(check_nth, $ty, $n, nth, false);
            gen_array_windows_step!(check_next_back, $ty, $n, next_back, true);
            gen_array_windows_step!(check_nth_back, $ty, $n, nth_back, true);
        };
    }

    macro_rules! gen_split_step {
        ($name:ident, $ty:ty, $method:ident, $back:expr) => {
            #[kani::proof]
            #[kani::solver(cadical)]
            fn $name() {
                reset_observation();
                let storage = SymbolicSlice::<$ty>::any();
                let slice = storage.as_slice();
                let base = slice.as_ptr();
                let len = slice.len();
                let mut iter = Split::new(slice, |item| {
                    check!(element_is_readable(ptr::from_ref(item)));
                    let _value = *item;
                    kani::any::<bool>()
                });
                let finished: bool = kani::any();
                iter.finished = finished;
                let result = iter.$method();
                check_eq!(result.is_some(), !finished);
                if let Some(part) = result {
                    check!(part.len() <= len);
                    if iter.finished {
                        check_slice(part, base, 0, len);
                    } else if $back {
                        let split = len - part.len() - 1;
                        check_slice(part, base, split + 1, part.len());
                        check_slice(iter.v, base, 0, split);
                    } else {
                        check_slice(part, base, 0, part.len());
                        check_slice(iter.v, base, part.len() + 1, len - part.len() - 1);
                    }
                }
                kani::cover(finished, "already finished");
                kani::cover(!finished && iter.finished, "no separator remains");
                kani::cover(!iter.finished, "separator found");
                kani::cover(!finished && len == 0, "empty split yields one empty slice");
            }
        };
    }

    // The reverse wrappers add one layer around the same Split{Mut} state.
    // Set up either finished state without relying on an earlier next call.
    macro_rules! splitn_inner {
        (rsplitn, $iter:ident) => {
            $iter.inner.iter.inner
        };
        (rsplitn_mut, $iter:ident) => {
            $iter.inner.iter.inner
        };
        ($iterator:ident, $iter:ident) => {
            $iter.inner.iter
        };
    }

    // Split::finish retains its shared view. SplitMut::finish transfers the
    // unique borrow with mem::take, leaving an empty slice in the iterator.
    macro_rules! set_split_state {
        (@after as_slice, $inner:expr) => {};
        (@after as_mut_slice, $inner:expr) => {
            check!(!$inner.finished || $inner.v.is_empty());
        };
        (as_slice, $inner:expr, $finished:ident) => {
            $inner.finished = $finished;
        };
        (as_mut_slice, $inner:expr, $finished:ident) => {
            $inner.finished = $finished;
            if $finished {
                $inner.v = &mut [];
            }
        };
    }

    macro_rules! gen_splitn {
        ($ty:ty, $iterator:ident, $view:ident, $touch:ident) => {
            #[kani::proof]
            #[kani::solver(cadical)]
            fn check_next() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::any();
                let slice = storage.$view();
                let base = slice.as_ptr();
                let len = slice.len();
                let limit: usize = kani::any();
                let mut iter = slice.$iterator(limit, |item| {
                    check!(element_is_readable(ptr::from_ref(item)));
                    let _value = *item;
                    kani::any::<bool>()
                });
                let finished: bool = kani::any();
                set_split_state!($view, splitn_inner!($iterator, iter), finished);
                let mut result = iter.next();
                check_eq!(result.is_some(), limit != 0 && !finished);
                check_eq!(iter.inner.count, limit.saturating_sub(1));
                set_split_state!(@after $view, splitn_inner!($iterator, iter));
                if let Some(ref mut part) = result {
                    check!(part.len() <= len);
                    if limit == 1 {
                        check_slice(part, base, 0, len);
                    }
                    $touch(part);
                }
                kani::cover(limit == 0, "zero split limit");
                kani::cover(limit == 1 && !finished, "finish path");
                kani::cover(limit > 1 && !finished, "delegated next path");
                kani::cover(limit > 0 && finished, "exhausted inner iterator");
            }

            #[kani::proof]
            #[kani::solver(cadical)]
            fn check_size_hint() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::any();
                let slice = storage.$view();
                let len = slice.len();
                let limit: usize = kani::any();
                let mut iter = slice.$iterator(limit, |_| kani::any::<bool>());
                let finished: bool = kani::any();
                set_split_state!($view, splitn_inner!($iterator, iter), finished);
                // The complementary maximal-ZST harness checks the unfinished
                // len+1 panic. The original input can have any length after finish.
                kani::assume(finished || len < usize::MAX);
                kani::cover(true, "non-overflowing or finished split hint is admissible");
                let hint = iter.size_hint();
                let expected = if finished {
                    (0, Some(0))
                } else {
                    (limit.min(1), Some((len + 1).min(limit)))
                };
                check_eq!(hint, expected);
                kani::cover(limit == 0 && !finished, "unfinished zero-limit hint");
                kani::cover(limit == 1 && !finished, "unfinished one-limit hint");
                kani::cover(finished, "exhausted inner hint");
                set_split_state!(@after $view, splitn_inner!($iterator, iter));
            }
        };
    }

    macro_rules! gen_max_splitn_panic {
        (zst, $ty:ty, $iterator:ident, $view:ident) => {
            #[kani::proof]
            #[kani::solver(cadical)]
            #[kani::should_panic]
            fn check_size_hint_maximal_zst_panics() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::any();
                kani::assume(storage.len == usize::MAX);
                kani::cover(true, "maximal ZST length is admissible");
                let slice = storage.$view();
                let limit: usize = kani::any();
                let iter = slice.$iterator(limit, |_| kani::any::<bool>());
                // Split{Mut}::size_hint computes len+1 even when limit is zero.
                // should_panic accepts panic failures only: a memory-safety
                // failure still makes this harness fail.
                kani::cover(limit == 0, "maximal ZST with a zero split limit");
                iter.size_hint();
            }
        };
    }

    macro_rules! gen_internal_offset_contract {
        (
            $name:ident,
            $ty:ty,
            $iterator:ident,
            $view:ident,
            $method:ident,
            $zero_msg:literal,
            $nonzero_msg:literal
        ) => {
            #[kani::proof_for_contract($iterator::$method)]
            #[kani::solver(cadical)]
            fn $name() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::any();
                let mut iter = $iterator::new(storage.$view());
                let offset: usize = kani::any();
                let _ = unsafe { iter.$method(offset) };
                kani::cover(offset == 0, $zero_msg);
                kani::cover(offset > 0, $nonzero_msg);
            }
        };
    }

    macro_rules! gen_internal_contracts {
        ($ty:ty, $iterator:ident, $view:ident) => {
            gen_internal_offset_contract!(
                check_post_inc_start_contract,
                $ty,
                $iterator,
                $view,
                post_inc_start,
                "zero forward pointer adjustment",
                "nonzero forward pointer adjustment"
            );
            gen_internal_offset_contract!(
                check_pre_dec_end_contract,
                $ty,
                $iterator,
                $view,
                pre_dec_end,
                "zero backward pointer adjustment",
                "nonzero backward pointer adjustment"
            );

            #[kani::proof_for_contract($iterator::next_back_unchecked)]
            #[kani::solver(cadical)]
            fn check_next_back_unchecked_contract() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::any();
                let mut iter = $iterator::new(storage.$view());
                let result = unsafe { iter.next_back_unchecked() };
                check!(element_is_readable(ptr::from_ref(result)));
                let _value = *result;
                kani::cover(true, "unchecked back element reached under precondition");
            }
        };
    }

    // Check a single access here. Multi-step harnesses also exercise next_back.
    macro_rules! gen_iter_get_unchecked_contract {
        ($ty:ty, $iterator:ident, $view:ident) => {
            #[kani::proof_for_contract(
                <$iterator<'_, $ty> as crate::iter::traits::iterator::Iterator>::__iterator_get_unchecked
            )]
            #[kani::solver(cadical)]
            fn check_get_unchecked_contract() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::any();
                let mut iter = $iterator::new(storage.$view());
                let base = iter.ptr.as_ptr().cast_const();
                let len = iter.len();
                let index: usize = kani::any();
                // SAFETY: proof_for_contract supplies the documented index bound.
                // There are no earlier accesses or repeated indices.
                let item = unsafe { iter.__iterator_get_unchecked(index) };
                check!(ptr::from_ref(item) == base.wrapping_add(index));
                check!(element_is_readable(ptr::from_ref(item)));
                check_writable_region(ptr::from_ref(item), 1, is_writable!($view));
                let _value = *item;
                check!(iter.ptr.as_ptr().cast_const() == base);
                check_eq!(iter.len(), len);
                kani::cover(index == 0, "first unchecked iterator element");
                kani::cover(index > 0, "nonzero unchecked iterator index");
                kani::cover(index == len - 1, "last unchecked iterator element");
            }
        };
    }

    // TrustedRandomAccess (iter/adapters/zip.rs): distinct unchecked
    // indices may coexist, and one subsequent next_back is allowed when
    // the unchecked index precedes the last element. For IterMut (stride 1)
    // this runs directly in Kani across the four representative layouts;
    // for mutable chunk iterators (arbitrary chunk_size multiplication
    // monotonicity), the disjoint multi-step protocol is verified unboundedly
    // for generic T in `verifast-proofs/core/slice/iter.rs/`.
    macro_rules! gen_iter_mut_access_protocol {
        ($ty:ty) => {
            #[kani::proof]
            #[kani::solver(cadical)]
            fn check_get_unchecked_pair() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::any();
                let mut iter = IterMut::new(storage.as_mut_slice());
                let base = iter.ptr.as_ptr().cast_const();
                let len = iter.len();
                let j: usize = kani::any();
                let k: usize = kani::any();
                kani::assume(j != k && j < len && k < len);
                // SAFETY: the iterator is fresh and j, k are distinct in-range indices.
                let a = unsafe { iter.__iterator_get_unchecked(j) };
                check_exact_hint(&iter, len);
                let b = unsafe { iter.__iterator_get_unchecked(k) };
                check_exact_hint(&iter, len);
                check_disjoint_mut_pair(a, b, base, j, k, false);
                kani::cover(j < k, "ascending pair");
                kani::cover(j > k, "descending pair");
                kani::cover(len == 2, "two live items at the minimum length");
            }

            #[kani::proof]
            #[kani::solver(cadical)]
            fn check_get_unchecked_next_back() {
                reset_observation();
                let mut storage = SymbolicSlice::<$ty>::any();
                let mut iter = IterMut::new(storage.as_mut_slice());
                let base = iter.ptr.as_ptr().cast_const();
                let len = iter.len();
                let j: usize = kani::any();
                kani::assume(len >= 2 && j < len - 1);
                // SAFETY: the iterator is fresh and j strictly precedes the last item.
                let a = unsafe { iter.__iterator_get_unchecked(j) };
                check_exact_hint(&iter, len);
                let b = iter.next_back().unwrap();
                check_exact_hint(&iter, len - 1);
                check_disjoint_mut_pair(a, b, base, j, len - 1, true);
                kani::cover(j == 0, "first item paired with next_back");
                kani::cover(j > 0, "interior item paired with next_back");
                kani::cover(len == 2, "two live items at the minimum length");
            }
        };
        (unit, $ty:ty) => {
            gen_iter_mut_access_protocol!($ty);
        };
        (aligned_zst, $ty:ty) => {
            gen_iter_mut_access_protocol!($ty);
        };
        (byte, $ty:ty) => {
            gen_iter_mut_access_protocol!($ty);
        };
        (byte_triplet, $ty:ty) => {
            gen_iter_mut_access_protocol!($ty);
        };
        ($other:ident, $ty:ty) => {};
    }

    // -------------------------------------------------------------------------
    // Per-layout suite instantiation & cross-type regressions
    // -------------------------------------------------------------------------

    macro_rules! gen_type_suite {
        ($module:ident, $ty:ty $(, $zst:ident)?) => {
            mod $module {
                use super::*;

                mod iter {
                    use super::*;
                    gen_iter_family!($ty, Iter, as_slice);
                    gen_internal_contracts!($ty, Iter, as_slice);
                    gen_iter_get_unchecked_contract!($ty, Iter, as_slice);
                }
                mod iter_mut {
                    use super::*;
                    gen_iter_mut_access_protocol!($module, $ty);
                    gen_iter_family!($ty, IterMut, as_mut_slice);
                    gen_internal_contracts!($ty, IterMut, as_mut_slice);
                    gen_iter_get_unchecked_contract!($ty, IterMut, as_mut_slice);
                    gen_iter_mut_views!($ty);
                    gen_iter_mut_shared_view!(check_as_slice, $ty, as_slice);
                    gen_iter_mut_shared_view!(check_as_ref, $ty, as_ref);
                }
                mod split {
                    use super::*;
                    gen_split_step!(check_next, $ty, next, false);
                    gen_split_step!(check_next_back, $ty, next_back, true);
                }
                mod windows {
                    use super::*;
                    gen_windows!($ty);
                }
                mod chunks {
                    use super::*;
                    gen_chunk_contract!(Chunks, $ty, as_slice, partial);
                    gen_chunk_step!(
                        $module,
                        check_next_back,
                        $ty,
                        Chunks,
                        next_back,
                        as_slice,
                        as_ptr,
                        false,
                        false,
                        true,
                        touch_shared
                    );
                }
                mod chunks_mut {
                    use super::*;
                    gen_chunk_contract!(ChunksMut, $ty, as_mut_slice, partial);
                    gen_chunk_methods!(
                        $module,
                        $ty,
                        ChunksMut,
                        as_mut_slice,
                        as_mut_ptr,
                        false,
                        false,
                        touch_mut
                    );
                }
                mod chunks_exact {
                    use super::*;
                    gen_exact_chunk_contract!(
                        $module, ChunksExact, ($ty, as_slice), (from_raw_parts, false, false)
                    );
                    gen_exact_constructor!($ty, ChunksExact, as_slice, as_ptr, false);
                }
                mod chunks_exact_mut {
                    use super::*;
                    gen_exact_chunk_contract!(
                        $module,
                        ChunksExactMut,
                        ($ty, as_mut_slice),
                        (from_raw_parts_mut, false, true, PhantomData)
                    );
                    gen_chunk_methods!(
                        $module,
                        $ty,
                        ChunksExactMut,
                        as_mut_slice,
                        as_mut_ptr,
                        false,
                        true,
                        touch_mut
                    );
                    gen_exact_constructor!($ty, ChunksExactMut, as_mut_slice, as_mut_ptr, false);
                }
                mod rchunks {
                    use super::*;
                    gen_chunk_contract!(RChunks, $ty, as_slice, partial);
                    gen_chunk_step!(
                        $module,
                        check_next,
                        $ty,
                        RChunks,
                        next,
                        as_slice,
                        as_ptr,
                        true,
                        false,
                        false,
                        touch_shared
                    );
                    gen_chunk_step!(
                        $module,
                        check_next_back,
                        $ty,
                        RChunks,
                        next_back,
                        as_slice,
                        as_ptr,
                        true,
                        false,
                        true,
                        touch_shared
                    );
                }
                mod rchunks_mut {
                    use super::*;
                    gen_chunk_contract!(RChunksMut, $ty, as_mut_slice, partial);
                    gen_chunk_methods!(
                        $module,
                        $ty,
                        RChunksMut,
                        as_mut_slice,
                        as_mut_ptr,
                        true,
                        false,
                        touch_mut
                    );
                    gen_chunk_last!($ty, RChunksMut, as_mut_slice, as_mut_ptr, true, touch_mut);
                }
                mod rchunks_exact {
                    use super::*;
                    gen_exact_chunk_contract!(
                        $module, RChunksExact, ($ty, as_slice), (from_raw_parts, true, false)
                    );
                    gen_exact_constructor!($ty, RChunksExact, as_slice, as_ptr, true);
                }
                mod rchunks_exact_mut {
                    use super::*;
                    gen_exact_chunk_contract!(
                        $module,
                        RChunksExactMut,
                        ($ty, as_mut_slice),
                        (from_raw_parts_mut, true, true)
                    );
                    gen_chunk_methods!(
                        $module,
                        $ty,
                        RChunksExactMut,
                        as_mut_slice,
                        as_mut_ptr,
                        true,
                        true,
                        touch_mut
                    );
                    gen_exact_constructor!($ty, RChunksExactMut, as_mut_slice, as_mut_ptr, true);
                }
                mod array_windows_1 {
                    use super::*;
                    gen_array_windows!($ty, 1);
                }
                mod array_windows_2 {
                    use super::*;
                    gen_array_windows!($ty, 2);
                }
                mod array_windows_4 {
                    use super::*;
                    gen_array_windows!($ty, 4);
                }
                mod splitn {
                    use super::*;
                    gen_splitn!($ty, splitn, as_slice, touch_shared);
                    $(gen_max_splitn_panic!($zst, $ty, splitn, as_slice);)?
                }
                mod rsplitn {
                    use super::*;
                    gen_splitn!($ty, rsplitn, as_slice, touch_shared);
                    $(gen_max_splitn_panic!($zst, $ty, rsplitn, as_slice);)?
                }
                mod splitn_mut {
                    use super::*;
                    gen_splitn!($ty, splitn_mut, as_mut_slice, touch_mut);
                    $(gen_max_splitn_panic!($zst, $ty, splitn_mut, as_mut_slice);)?
                }
                mod rsplitn_mut {
                    use super::*;
                    gen_splitn!($ty, rsplitn_mut, as_mut_slice, touch_mut);
                    $(gen_max_splitn_panic!($zst, $ty, rsplitn_mut, as_mut_slice);)?
                }
            }
        };
    }

    // Regression for external non-VerifyElem types (element_validity_kind == 255)
    // entering the loop invariants in iter/macros.rs (fold, for_each, position, rposition).
    #[kani::proof]
    #[kani::solver(cadical)]
    fn check_external_u16_loops() {
        reset_observation();
        let arr: [u16; 4] = kani::any();
        let needle: u16 = kani::any();
        let _found = arr.contains(&needle);
        let pos = arr.iter().position(|&x| x == needle);
        let rpos = arr.iter().rposition(|&x| x == needle);
        if let Some(i) = pos {
            check!(i < arr.len());
        }
        if let Some(i) = rpos {
            check!(i < arr.len());
        }
        arr.iter().fold((), |(), &x| {
            let _ = x;
        });
        arr.iter().for_each(|&x| {
            let _ = x;
        });
        kani::cover(pos.is_some(), "u16 position match");
        kani::cover(pos.is_none(), "u16 position miss");
        kani::cover(rpos.is_some(), "u16 rposition match");
    }

    gen_type_suite!(unit, (), zst);
    gen_type_suite!(byte, u8);
    gen_type_suite!(boolean, bool);
    gen_type_suite!(byte_triplet, [u8; 3]);
    gen_type_suite!(padded, Padded);
    gen_type_suite!(aligned_zst, AlignedZst, zst);
    gen_type_suite!(aligned_word, AlignedWord);
}
