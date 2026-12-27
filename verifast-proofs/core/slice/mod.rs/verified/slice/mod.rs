//! Slice management and manipulation.
//!
//! For more details see [`std::slice`].
//!
//! [`std::slice`]: ../../std/slice/index.html

#![stable(feature = "rust1", since = "1.0.0")]

use safety::{ensures, requires};

use crate::clone::TrivialClone;
use crate::cmp::Ordering::{self, Equal, Greater, Less};
use crate::intrinsics::{exact_div, unchecked_sub};
#[cfg(kani)]
use crate::kani;
use crate::marker::Destruct;
use crate::mem::{self, MaybeUninit, SizedTypeProperties};
use crate::num::NonZero;
use crate::ops::{OneSidedRange, OneSidedRangeBound, Range, RangeBounds, RangeInclusive};
use crate::panic::const_panic;
use crate::simd::{self, Simd};
use crate::ub_checks::assert_unsafe_precondition;
use crate::{fmt, hint, ptr, range, slice};

#[unstable(
    feature = "slice_internals",
    issue = "none",
    reason = "exposed from core to be reused in std; use the memchr crate"
)]
#[doc(hidden)]
/// Pure Rust memchr implementation, taken from rust-memchr
pub mod memchr;

#[unstable(
    feature = "slice_internals",
    issue = "none",
    reason = "exposed from core to be reused in std;"
)]
#[doc(hidden)]
pub mod sort;

mod ascii;
mod cmp;
pub(crate) mod index;
mod iter;
mod raw;
mod rotate;
mod specialize;

#[stable(feature = "inherent_ascii_escape", since = "1.60.0")]
pub use ascii::EscapeAscii;
#[unstable(feature = "u8_split_ascii_whitespace", issue = "147878")]
pub use ascii::SplitAsciiWhitespace;
#[unstable(feature = "str_internals", issue = "none")]
#[doc(hidden)]
pub use ascii::is_ascii_simple;
#[stable(feature = "slice_get_slice", since = "1.28.0")]
pub use index::SliceIndex;
#[unstable(feature = "slice_range", issue = "76393")]
pub use index::{range, try_range};
#[stable(feature = "array_windows", since = "1.94.0")]
pub use iter::ArrayWindows;
#[stable(feature = "slice_group_by", since = "1.77.0")]
pub use iter::{ChunkBy, ChunkByMut};
#[stable(feature = "rust1", since = "1.0.0")]
pub use iter::{Chunks, ChunksMut, Windows};
#[stable(feature = "chunks_exact", since = "1.31.0")]
pub use iter::{ChunksExact, ChunksExactMut};
#[stable(feature = "rust1", since = "1.0.0")]
pub use iter::{Iter, IterMut};
#[stable(feature = "rchunks", since = "1.31.0")]
pub use iter::{RChunks, RChunksExact, RChunksExactMut, RChunksMut};
#[stable(feature = "slice_rsplit", since = "1.27.0")]
pub use iter::{RSplit, RSplitMut};
#[stable(feature = "rust1", since = "1.0.0")]
pub use iter::{RSplitN, RSplitNMut, Split, SplitMut, SplitN, SplitNMut};
#[stable(feature = "split_inclusive", since = "1.51.0")]
pub use iter::{SplitInclusive, SplitInclusiveMut};
#[stable(feature = "from_ref", since = "1.28.0")]
pub use raw::{from_mut, from_ref};
#[unstable(feature = "slice_from_ptr_range", issue = "89792")]
pub use raw::{from_mut_ptr_range, from_ptr_range};
#[stable(feature = "rust1", since = "1.0.0")]
pub use raw::{from_raw_parts, from_raw_parts_mut};

/// Calculates the direction and split point of a one-sided range.
///
/// This is a helper function for `split_off` and `split_off_mut` that returns
/// the direction of the split (front or back) as well as the index at
/// which to split. Returns `None` if the split index would overflow.
#[inline]
fn split_point_of(range: impl OneSidedRange<usize>) -> Option<(Direction, usize)> {
    use OneSidedRangeBound::{End, EndInclusive, StartInclusive};

    Some(match range.bound() {
        (StartInclusive, i) => (Direction::Back, i),
        (End, i) => (Direction::Front, i),
        (EndInclusive, i) => (Direction::Front, i.checked_add(1)?),
    })
}

enum Direction {
    Front,
    Back,
}

/*@

lem array_share_get<T>(k: lifetime_t, t: thread_id_t, p: *T, len: usize, idx: usize)
    req [_]array_share::<T>(k, t, p, len) &*& 0 <= idx &*& idx < len;
    ens [_](<T>.share(k, t, p + idx));
{
    open array_share::<T>(k, t, p, len);
    if idx != 0 {
        array_share_get::<T>(k, t, p + 1, len - 1, idx - 1);
    }
}

@*/

impl<T> [T] {
    /// Returns the number of elements in the slice.
    ///
    /// # Examples
    ///
    /// ```
    /// let a = [1, 2, 3];
    /// assert_eq!(a.len(), 3);
    /// ```
    #[lang = "slice_len_fn"]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_slice_len", since = "1.39.0")]
    #[rustc_no_implicit_autorefs]
    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize
    //@ req true;
    //@ ens result == self.len();
    //@ on_unwind_ens false;
    //@ safety_proof { call(); }
    {
        unsafe { crate::vf_wrappers::ptr_metadata_slice__VeriFast_wrapper(self) }
    }

    /// Returns `true` if the slice has a length of 0.
    ///
    /// # Examples
    ///
    /// ```
    /// let a = [1, 2, 3];
    /// assert!(!a.is_empty());
    ///
    /// let b: &[i32] = &[];
    /// assert!(b.is_empty());
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_slice_is_empty", since = "1.39.0")]
    #[rustc_no_implicit_autorefs]
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Returns the first element of the slice, or `None` if it is empty.
    ///
    /// # Examples
    ///
    /// ```
    /// let v = [10, 40, 30];
    /// assert_eq!(Some(&10), v.first());
    ///
    /// let w: &[i32] = &[];
    /// assert_eq!(None, w.first());
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_slice_first_last_not_mut", since = "1.56.0")]
    #[inline]
    #[must_use]
    pub const fn first(&self) -> Option<&T> {
        if let [first, ..] = self { Some(first) } else { None }
    }

    /// Returns a mutable reference to the first element of the slice, or `None` if it is empty.
    ///
    /// # Examples
    ///
    /// ```
    /// let x = &mut [0, 1, 2];
    ///
    /// if let Some(first) = x.first_mut() {
    ///     *first = 5;
    /// }
    /// assert_eq!(x, &[5, 1, 2]);
    ///
    /// let y: &mut [i32] = &mut [];
    /// assert_eq!(None, y.first_mut());
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_slice_first_last", since = "1.83.0")]
    #[inline]
    #[must_use]
    pub const fn first_mut(&mut self) -> Option<&mut T> {
        if let [first, ..] = self { Some(first) } else { None }
    }

    /// Returns the first and all the rest of the elements of the slice, or `None` if it is empty.
    ///
    /// # Examples
    ///
    /// ```
    /// let many = &[0, 1, 2];
    /// assert_eq!(many.split_first(), Some((&0, &[1, 2][..])));
    ///
    /// let one = &[42];
    /// assert_eq!(one.split_first(), Some((&42, &[][..])));
    ///
    /// let none: &[i32] = &[];
    /// assert_eq!(none.split_first(), None);
    /// ```
    #[stable(feature = "slice_splits", since = "1.5.0")]
    #[rustc_const_stable(feature = "const_slice_first_last_not_mut", since = "1.56.0")]
    #[inline]
    #[must_use]
    pub const fn split_first(&self) -> Option<(&T, &[T])> {
        if let [first, tail @ ..] = self { Some((first, tail)) } else { None }
    }

    /// Returns the first and all the rest of the elements of the slice, or `None` if it is empty.
    ///
    /// # Examples
    ///
    /// ```
    /// let many = &mut [0, 1, 2];
    ///
    /// if let Some((first, rest)) = many.split_first_mut() {
    ///     *first = 3;
    ///     rest[0] = 4;
    ///     rest[1] = 5;
    /// }
    /// assert_eq!(many, &[3, 4, 5]);
    ///
    /// let mut one = [42];
    /// let (first, rest) = one.split_first_mut().unwrap();
    /// assert_eq!(*first, 42);
    /// assert!(rest.is_empty());
    ///
    /// let none: &mut [i32] = &mut [];
    /// assert!(none.split_first_mut().is_none());
    /// ```
    #[stable(feature = "slice_splits", since = "1.5.0")]
    #[rustc_const_stable(feature = "const_slice_first_last", since = "1.83.0")]
    #[inline]
    #[must_use]
    pub const fn split_first_mut(&mut self) -> Option<(&mut T, &mut [T])> {
        if let [first, tail @ ..] = self { Some((first, tail)) } else { None }
    }

    /// Returns the last and all the rest of the elements of the slice, or `None` if it is empty.
    ///
    /// # Examples
    ///
    /// ```
    /// let many = &[0, 1, 2];
    /// assert_eq!(many.split_last(), Some((&2, &[0, 1][..])));
    ///
    /// let one = &[42];
    /// assert_eq!(one.split_last(), Some((&42, &[][..])));
    ///
    /// let none: &[i32] = &[];
    /// assert_eq!(none.split_last(), None);
    /// ```
    #[stable(feature = "slice_splits", since = "1.5.0")]
    #[rustc_const_stable(feature = "const_slice_first_last_not_mut", since = "1.56.0")]
    #[inline]
    #[must_use]
    pub const fn split_last(&self) -> Option<(&T, &[T])> {
        if let [init @ .., last] = self { Some((last, init)) } else { None }
    }

    /// Returns the last and all the rest of the elements of the slice, or `None` if it is empty.
    ///
    /// # Examples
    ///
    /// ```
    /// let many = &mut [0, 1, 2];
    ///
    /// if let Some((last, rest)) = many.split_last_mut() {
    ///     *last = 3;
    ///     rest[0] = 4;
    ///     rest[1] = 5;
    /// }
    /// assert_eq!(many, &[4, 5, 3]);
    ///
    /// let mut one = [42];
    /// let (last, rest) = one.split_last_mut().unwrap();
    /// assert_eq!(*last, 42);
    /// assert!(rest.is_empty());
    ///
    /// let none: &mut [i32] = &mut [];
    /// assert!(none.split_last_mut().is_none());
    /// ```
    #[stable(feature = "slice_splits", since = "1.5.0")]
    #[rustc_const_stable(feature = "const_slice_first_last", since = "1.83.0")]
    #[inline]
    #[must_use]
    pub const fn split_last_mut(&mut self) -> Option<(&mut T, &mut [T])> {
        if let [init @ .., last] = self { Some((last, init)) } else { None }
    }

    /// Returns the last element of the slice, or `None` if it is empty.
    ///
    /// # Examples
    ///
    /// ```
    /// let v = [10, 40, 30];
    /// assert_eq!(Some(&30), v.last());
    ///
    /// let w: &[i32] = &[];
    /// assert_eq!(None, w.last());
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_slice_first_last_not_mut", since = "1.56.0")]
    #[inline]
    #[must_use]
    pub const fn last(&self) -> Option<&T> {
        if let [.., last] = self { Some(last) } else { None }
    }

    /// Returns a mutable reference to the last item in the slice, or `None` if it is empty.
    ///
    /// # Examples
    ///
    /// ```
    /// let x = &mut [0, 1, 2];
    ///
    /// if let Some(last) = x.last_mut() {
    ///     *last = 10;
    /// }
    /// assert_eq!(x, &[0, 1, 10]);
    ///
    /// let y: &mut [i32] = &mut [];
    /// assert_eq!(None, y.last_mut());
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_slice_first_last", since = "1.83.0")]
    #[inline]
    #[must_use]
    pub const fn last_mut(&mut self) -> Option<&mut T> {
        if let [.., last] = self { Some(last) } else { None }
    }

    /// Returns an array reference to the first `N` items in the slice.
    ///
    /// If the slice is not at least `N` in length, this will return `None`.
    ///
    /// # Examples
    ///
    /// ```
    /// let u = [10, 40, 30];
    /// assert_eq!(Some(&[10, 40]), u.first_chunk::<2>());
    ///
    /// let v: &[i32] = &[10];
    /// assert_eq!(None, v.first_chunk::<2>());
    ///
    /// let w: &[i32] = &[];
    /// assert_eq!(Some(&[]), w.first_chunk::<0>());
    /// ```
    #[inline]
    #[stable(feature = "slice_first_last_chunk", since = "1.77.0")]
    #[rustc_const_stable(feature = "slice_first_last_chunk", since = "1.77.0")]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn first_chunk<const N: usize>(&self) -> Option<&[T; N]> {
        if self.len() < N {
            None
        } else {
            // SAFETY: We explicitly check for the correct number of elements,
            //   and do not let the reference outlive the slice.
            Some(unsafe { &*(self.as_ptr().cast_array()) })
        }
    }

    /// Returns a mutable array reference to the first `N` items in the slice.
    ///
    /// If the slice is not at least `N` in length, this will return `None`.
    ///
    /// # Examples
    ///
    /// ```
    /// let x = &mut [0, 1, 2];
    ///
    /// if let Some(first) = x.first_chunk_mut::<2>() {
    ///     first[0] = 5;
    ///     first[1] = 4;
    /// }
    /// assert_eq!(x, &[5, 4, 2]);
    ///
    /// assert_eq!(None, x.first_chunk_mut::<4>());
    /// ```
    #[inline]
    #[stable(feature = "slice_first_last_chunk", since = "1.77.0")]
    #[rustc_const_stable(feature = "const_slice_first_last_chunk", since = "1.83.0")]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn first_chunk_mut<const N: usize>(&mut self) -> Option<&mut [T; N]> {
        if self.len() < N {
            None
        } else {
            // SAFETY: We explicitly check for the correct number of elements,
            //   do not let the reference outlive the slice,
            //   and require exclusive access to the entire slice to mutate the chunk.
            Some(unsafe { &mut *(self.as_mut_ptr().cast_array()) })
        }
    }

    /// Returns an array reference to the first `N` items in the slice and the remaining slice.
    ///
    /// If the slice is not at least `N` in length, this will return `None`.
    ///
    /// # Examples
    ///
    /// ```
    /// let x = &[0, 1, 2];
    ///
    /// if let Some((first, elements)) = x.split_first_chunk::<2>() {
    ///     assert_eq!(first, &[0, 1]);
    ///     assert_eq!(elements, &[2]);
    /// }
    ///
    /// assert_eq!(None, x.split_first_chunk::<4>());
    /// ```
    #[inline]
    #[stable(feature = "slice_first_last_chunk", since = "1.77.0")]
    #[rustc_const_stable(feature = "slice_first_last_chunk", since = "1.77.0")]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn split_first_chunk<const N: usize>(&self) -> Option<(&[T; N], &[T])> {
        let Some((first, tail)) = self.split_at_checked(N) else { return None };

        // SAFETY: We explicitly check for the correct number of elements,
        //   and do not let the references outlive the slice.
        Some((unsafe { &*(first.as_ptr().cast_array()) }, tail))
    }

    /// Returns a mutable array reference to the first `N` items in the slice and the remaining
    /// slice.
    ///
    /// If the slice is not at least `N` in length, this will return `None`.
    ///
    /// # Examples
    ///
    /// ```
    /// let x = &mut [0, 1, 2];
    ///
    /// if let Some((first, elements)) = x.split_first_chunk_mut::<2>() {
    ///     first[0] = 3;
    ///     first[1] = 4;
    ///     elements[0] = 5;
    /// }
    /// assert_eq!(x, &[3, 4, 5]);
    ///
    /// assert_eq!(None, x.split_first_chunk_mut::<4>());
    /// ```
    #[inline]
    #[stable(feature = "slice_first_last_chunk", since = "1.77.0")]
    #[rustc_const_stable(feature = "const_slice_first_last_chunk", since = "1.83.0")]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn split_first_chunk_mut<const N: usize>(
        &mut self,
    ) -> Option<(&mut [T; N], &mut [T])> {
        let Some((first, tail)) = self.split_at_mut_checked(N) else { return None };

        // SAFETY: We explicitly check for the correct number of elements,
        //   do not let the reference outlive the slice,
        //   and enforce exclusive mutability of the chunk by the split.
        Some((unsafe { &mut *(first.as_mut_ptr().cast_array()) }, tail))
    }

    /// Returns an array reference to the last `N` items in the slice and the remaining slice.
    ///
    /// If the slice is not at least `N` in length, this will return `None`.
    ///
    /// # Examples
    ///
    /// ```
    /// let x = &[0, 1, 2];
    ///
    /// if let Some((elements, last)) = x.split_last_chunk::<2>() {
    ///     assert_eq!(elements, &[0]);
    ///     assert_eq!(last, &[1, 2]);
    /// }
    ///
    /// assert_eq!(None, x.split_last_chunk::<4>());
    /// ```
    #[inline]
    #[stable(feature = "slice_first_last_chunk", since = "1.77.0")]
    #[rustc_const_stable(feature = "slice_first_last_chunk", since = "1.77.0")]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn split_last_chunk<const N: usize>(&self) -> Option<(&[T], &[T; N])> {
        let Some(index) = self.len().checked_sub(N) else { return None };
        let (init, last) = self.split_at(index);

        // SAFETY: We explicitly check for the correct number of elements,
        //   and do not let the references outlive the slice.
        Some((init, unsafe { &*(last.as_ptr().cast_array()) }))
    }

    /// Returns a mutable array reference to the last `N` items in the slice and the remaining
    /// slice.
    ///
    /// If the slice is not at least `N` in length, this will return `None`.
    ///
    /// # Examples
    ///
    /// ```
    /// let x = &mut [0, 1, 2];
    ///
    /// if let Some((elements, last)) = x.split_last_chunk_mut::<2>() {
    ///     last[0] = 3;
    ///     last[1] = 4;
    ///     elements[0] = 5;
    /// }
    /// assert_eq!(x, &[5, 3, 4]);
    ///
    /// assert_eq!(None, x.split_last_chunk_mut::<4>());
    /// ```
    #[inline]
    #[stable(feature = "slice_first_last_chunk", since = "1.77.0")]
    #[rustc_const_stable(feature = "const_slice_first_last_chunk", since = "1.83.0")]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn split_last_chunk_mut<const N: usize>(
        &mut self,
    ) -> Option<(&mut [T], &mut [T; N])> {
        let Some(index) = self.len().checked_sub(N) else { return None };
        let (init, last) = self.split_at_mut(index);

        // SAFETY: We explicitly check for the correct number of elements,
        //   do not let the reference outlive the slice,
        //   and enforce exclusive mutability of the chunk by the split.
        Some((init, unsafe { &mut *(last.as_mut_ptr().cast_array()) }))
    }

    /// Returns an array reference to the last `N` items in the slice.
    ///
    /// If the slice is not at least `N` in length, this will return `None`.
    ///
    /// # Examples
    ///
    /// ```
    /// let u = [10, 40, 30];
    /// assert_eq!(Some(&[40, 30]), u.last_chunk::<2>());
    ///
    /// let v: &[i32] = &[10];
    /// assert_eq!(None, v.last_chunk::<2>());
    ///
    /// let w: &[i32] = &[];
    /// assert_eq!(Some(&[]), w.last_chunk::<0>());
    /// ```
    #[inline]
    #[stable(feature = "slice_first_last_chunk", since = "1.77.0")]
    #[rustc_const_stable(feature = "const_slice_last_chunk", since = "1.80.0")]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn last_chunk<const N: usize>(&self) -> Option<&[T; N]> {
        // FIXME(const-hack): Without const traits, we need this instead of `get`.
        let Some(index) = self.len().checked_sub(N) else { return None };
        let (_, last) = self.split_at(index);

        // SAFETY: We explicitly check for the correct number of elements,
        //   and do not let the references outlive the slice.
        Some(unsafe { &*(last.as_ptr().cast_array()) })
    }

    /// Returns a mutable array reference to the last `N` items in the slice.
    ///
    /// If the slice is not at least `N` in length, this will return `None`.
    ///
    /// # Examples
    ///
    /// ```
    /// let x = &mut [0, 1, 2];
    ///
    /// if let Some(last) = x.last_chunk_mut::<2>() {
    ///     last[0] = 10;
    ///     last[1] = 20;
    /// }
    /// assert_eq!(x, &[0, 10, 20]);
    ///
    /// assert_eq!(None, x.last_chunk_mut::<4>());
    /// ```
    #[inline]
    #[stable(feature = "slice_first_last_chunk", since = "1.77.0")]
    #[rustc_const_stable(feature = "const_slice_first_last_chunk", since = "1.83.0")]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn last_chunk_mut<const N: usize>(&mut self) -> Option<&mut [T; N]> {
        // FIXME(const-hack): Without const traits, we need this instead of `get`.
        let Some(index) = self.len().checked_sub(N) else { return None };
        let (_, last) = self.split_at_mut(index);

        // SAFETY: We explicitly check for the correct number of elements,
        //   do not let the reference outlive the slice,
        //   and require exclusive access to the entire slice to mutate the chunk.
        Some(unsafe { &mut *(last.as_mut_ptr().cast_array()) })
    }

    /// Returns a reference to an element or subslice depending on the type of
    /// index.
    ///
    /// - If given a position, returns a reference to the element at that
    ///   position or `None` if out of bounds.
    /// - If given a range, returns the subslice corresponding to that range,
    ///   or `None` if out of bounds.
    ///
    /// # Examples
    ///
    /// ```
    /// let v = [10, 40, 30];
    /// assert_eq!(Some(&40), v.get(1));
    /// assert_eq!(Some(&[10, 40][..]), v.get(0..2));
    /// assert_eq!(None, v.get(3));
    /// assert_eq!(None, v.get(0..4));
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_no_implicit_autorefs]
    #[inline]
    #[must_use]
    #[rustc_const_unstable(feature = "const_index", issue = "143775")]
    pub const fn get<I>(&self, index: I) -> Option<&I::Output>
    where
        I: [const] SliceIndex<Self>,
    {
        index.get(self)
    }

    /// Returns a mutable reference to an element or subslice depending on the
    /// type of index (see [`get`]) or `None` if the index is out of bounds.
    ///
    /// [`get`]: slice::get
    ///
    /// # Examples
    ///
    /// ```
    /// let x = &mut [0, 1, 2];
    ///
    /// if let Some(elem) = x.get_mut(1) {
    ///     *elem = 42;
    /// }
    /// assert_eq!(x, &[0, 42, 2]);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_no_implicit_autorefs]
    #[inline]
    #[must_use]
    #[rustc_const_unstable(feature = "const_index", issue = "143775")]
    #[rustc_no_writable]
    pub const fn get_mut<I>(&mut self, index: I) -> Option<&mut I::Output>
    where
        I: [const] SliceIndex<Self>,
    {
        index.get_mut(self)
    }

    /// Returns a reference to an element or subslice, without doing bounds
    /// checking.
    ///
    /// For a safe alternative see [`get`].
    ///
    /// # Safety
    ///
    /// Calling this method with an out-of-bounds index is *[undefined behavior]*
    /// even if the resulting reference is not used.
    ///
    /// You can think of this like `.get(index).unwrap_unchecked()`.  It's UB
    /// to call `.get_unchecked(len)`, even if you immediately convert to a
    /// pointer.  And it's UB to call `.get_unchecked(..len + 1)`,
    /// `.get_unchecked(..=len)`, or similar.
    ///
    /// [`get`]: slice::get
    /// [undefined behavior]: https://doc.rust-lang.org/reference/behavior-considered-undefined.html
    ///
    /// # Examples
    ///
    /// ```
    /// let x = &[1, 2, 4];
    ///
    /// unsafe {
    ///     assert_eq!(x.get_unchecked(1), &2);
    /// }
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_no_implicit_autorefs]
    #[inline]
    #[must_use]
    #[track_caller]
    #[rustc_const_unstable(feature = "const_index", issue = "143775")]
    #[cfg_attr(rapx, rapx::verify)]
    #[cfg_attr(rapx, rapx::requires(InBound(self, index)))]
    #[requires(verify::KaniSliceBounds::kani_in_bounds(&index, self.len()))]
    pub const unsafe fn get_unchecked<I>(&self, index: I) -> &I::Output
    where
        I: [const] SliceIndex<Self>,
    {
        // SAFETY: the caller must uphold most of the safety requirements for `get_unchecked`;
        // the slice is dereferenceable because `self` is a safe reference.
        // The returned pointer is safe because impls of `SliceIndex` have to guarantee that it is.
        unsafe { &*index.get_unchecked(self) }
    }

    /// Returns a mutable reference to an element or subslice, without doing
    /// bounds checking.
    ///
    /// For a safe alternative see [`get_mut`].
    ///
    /// # Safety
    ///
    /// Calling this method with an out-of-bounds index is *[undefined behavior]*
    /// even if the resulting reference is not used.
    ///
    /// You can think of this like `.get_mut(index).unwrap_unchecked()`.  It's
    /// UB to call `.get_unchecked_mut(len)`, even if you immediately convert
    /// to a pointer.  And it's UB to call `.get_unchecked_mut(..len + 1)`,
    /// `.get_unchecked_mut(..=len)`, or similar.
    ///
    /// [`get_mut`]: slice::get_mut
    /// [undefined behavior]: https://doc.rust-lang.org/reference/behavior-considered-undefined.html
    ///
    /// # Examples
    ///
    /// ```
    /// let x = &mut [1, 2, 4];
    ///
    /// unsafe {
    ///     let elem = x.get_unchecked_mut(1);
    ///     *elem = 13;
    /// }
    /// assert_eq!(x, &[1, 13, 4]);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_no_implicit_autorefs]
    #[inline]
    #[must_use]
    #[track_caller]
    #[rustc_const_unstable(feature = "const_index", issue = "143775")]
    #[cfg_attr(rapx, rapx::verify)]
    #[cfg_attr(rapx, rapx::requires(InBound(self, index)))]
    #[rustc_no_writable]
    #[requires(verify::KaniSliceBounds::kani_in_bounds(&index, self.len()))]
    pub const unsafe fn get_unchecked_mut<I>(&mut self, index: I) -> &mut I::Output
    where
        I: [const] SliceIndex<Self>,
    {
        // SAFETY: the caller must uphold the safety requirements for `get_unchecked_mut`;
        // the slice is dereferenceable because `self` is a safe reference.
        // The returned pointer is safe because impls of `SliceIndex` have to guarantee that it is.
        unsafe { &mut *index.get_unchecked_mut(self) }
    }

    /// Returns a raw pointer to the slice's buffer.
    ///
    /// The caller must ensure that the slice outlives the pointer this
    /// function returns, or else it will end up dangling.
    ///
    /// The caller must also ensure that the memory the pointer (non-transitively) points to
    /// is never written to (except inside an `UnsafeCell`) using this pointer or any pointer
    /// derived from it. If you need to mutate the contents of the slice, use [`as_mut_ptr`].
    ///
    /// Modifying the container referenced by this slice may cause its buffer
    /// to be reallocated, which would also make any pointers to it invalid.
    ///
    /// # Examples
    ///
    /// ```
    /// let x = &[1, 2, 4];
    /// let x_ptr = x.as_ptr();
    ///
    /// unsafe {
    ///     for i in 0..x.len() {
    ///         assert_eq!(x.get_unchecked(i), &*x_ptr.add(i));
    ///     }
    /// }
    /// ```
    ///
    /// [`as_mut_ptr`]: slice::as_mut_ptr
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_slice_as_ptr", since = "1.32.0")]
    #[inline(always)]
    #[must_use]
    #[lint::as_ptr]
    #[lint::never_returns_null_ptr]
    pub const fn as_ptr(&self) -> *const T {
        self as *const [T] as *const T
    }

    /// Returns an unsafe mutable pointer to the slice's buffer.
    ///
    /// The caller must ensure that the slice outlives the pointer this
    /// function returns, or else it will end up dangling.
    ///
    /// Modifying the container referenced by this slice may cause its buffer
    /// to be reallocated, which would also make any pointers to it invalid.
    ///
    /// # Examples
    ///
    /// ```
    /// let x = &mut [1, 2, 4];
    /// let x_ptr = x.as_mut_ptr();
    ///
    /// unsafe {
    ///     for i in 0..x.len() {
    ///         *x_ptr.add(i) += 2;
    ///     }
    /// }
    /// assert_eq!(x, &[3, 4, 6]);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_ptr_offset", since = "1.61.0")]
    #[lint::as_ptr]
    #[lint::never_returns_null_ptr]
    #[inline(always)]
    #[must_use]
    #[rustc_no_writable]
    pub const fn as_mut_ptr(&mut self) -> *mut T
    //@ req true;
    //@ ens result == strip_pointer_metadata(self as pointer) as *T;
    //@ on_unwind_ens false;
    //@ safety_proof { call(); }
    {
        unsafe { crate::vf_wrappers::slice_as_mut_ptr__VeriFast_wrapper(self) }
    }

    /// Returns the two raw pointers spanning the slice.
    ///
    /// The returned range is half-open, which means that the end pointer
    /// points *one past* the last element of the slice. This way, an empty
    /// slice is represented by two equal pointers, and the difference between
    /// the two pointers represents the size of the slice.
    ///
    /// See [`as_ptr`] for warnings on using these pointers. The end pointer
    /// requires extra caution, as it does not point to a valid element in the
    /// slice.
    ///
    /// This function is useful for interacting with foreign interfaces which
    /// use two pointers to refer to a range of elements in memory, as is
    /// common in C++.
    ///
    /// It can also be useful to check if a pointer to an element refers to an
    /// element of this slice:
    ///
    /// ```
    /// let a = [1, 2, 3];
    /// let x = &a[1] as *const _;
    /// let y = &5 as *const _;
    ///
    /// assert!(a.as_ptr_range().contains(&x));
    /// assert!(!a.as_ptr_range().contains(&y));
    /// ```
    ///
    /// [`as_ptr`]: slice::as_ptr
    #[stable(feature = "slice_ptr_range", since = "1.48.0")]
    #[rustc_const_stable(feature = "const_ptr_offset", since = "1.61.0")]
    #[inline]
    #[must_use]
    pub const fn as_ptr_range(&self) -> Range<*const T> {
        let start = self.as_ptr();
        // SAFETY: The `add` here is safe, because:
        //
        //   - Both pointers are part of the same object, as pointing directly
        //     past the object also counts.
        //
        //   - The size of the slice is never larger than `isize::MAX` bytes, as
        //     noted here:
        //       - https://github.com/rust-lang/unsafe-code-guidelines/issues/102#issuecomment-473340447
        //       - https://doc.rust-lang.org/reference/behavior-considered-undefined.html
        //       - https://doc.rust-lang.org/core/slice/fn.from_raw_parts.html#safety
        //     (This doesn't seem normative yet, but the very same assumption is
        //     made in many places, including the Index implementation of slices.)
        //
        //   - There is no wrapping around involved, as slices do not wrap past
        //     the end of the address space.
        //
        // See the documentation of [`pointer::add`].
        let end = unsafe { start.add(self.len()) };
        start..end
    }

    /// Returns the two unsafe mutable pointers spanning the slice.
    ///
    /// The returned range is half-open, which means that the end pointer
    /// points *one past* the last element of the slice. This way, an empty
    /// slice is represented by two equal pointers, and the difference between
    /// the two pointers represents the size of the slice.
    ///
    /// See [`as_mut_ptr`] for warnings on using these pointers. The end
    /// pointer requires extra caution, as it does not point to a valid element
    /// in the slice.
    ///
    /// This function is useful for interacting with foreign interfaces which
    /// use two pointers to refer to a range of elements in memory, as is
    /// common in C++.
    ///
    /// [`as_mut_ptr`]: slice::as_mut_ptr
    #[stable(feature = "slice_ptr_range", since = "1.48.0")]
    #[rustc_const_stable(feature = "const_ptr_offset", since = "1.61.0")]
    #[inline]
    #[must_use]
    pub const fn as_mut_ptr_range(&mut self) -> Range<*mut T> {
        let start = self.as_mut_ptr();
        // SAFETY: See as_ptr_range() above for why `add` here is safe.
        let end = unsafe { start.add(self.len()) };
        start..end
    }

    /// Gets a reference to the underlying array.
    ///
    /// If `N` is not exactly equal to the length of `self`, then this method returns `None`.
    #[stable(feature = "core_slice_as_array", since = "1.93.0")]
    #[rustc_const_stable(feature = "core_slice_as_array", since = "1.93.0")]
    #[inline]
    #[must_use]
    pub const fn as_array<const N: usize>(&self) -> Option<&[T; N]> {
        if self.len() == N {
            let ptr = self.as_ptr().cast_array();

            // SAFETY: The underlying array of a slice can be reinterpreted as an actual array `[T; N]` if `N` is not greater than the slice's length.
            let me = unsafe { &*ptr };
            Some(me)
        } else {
            None
        }
    }

    /// Gets a mutable reference to the slice's underlying array.
    ///
    /// If `N` is not exactly equal to the length of `self`, then this method returns `None`.
    #[stable(feature = "core_slice_as_array", since = "1.93.0")]
    #[rustc_const_stable(feature = "core_slice_as_array", since = "1.93.0")]
    #[inline]
    #[must_use]
    pub const fn as_mut_array<const N: usize>(&mut self) -> Option<&mut [T; N]> {
        if self.len() == N {
            let ptr = self.as_mut_ptr().cast_array();

            // SAFETY: The underlying array of a slice can be reinterpreted as an actual array `[T; N]` if `N` is not greater than the slice's length.
            let me = unsafe { &mut *ptr };
            Some(me)
        } else {
            None
        }
    }

    /// Swaps two elements in the slice.
    ///
    /// If `a` equals `b`, it's guaranteed that elements won't change value.
    ///
    /// # Arguments
    ///
    /// * a - The index of the first element
    /// * b - The index of the second element
    ///
    /// # Panics
    ///
    /// Panics if `a` or `b` are out of bounds.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut v = ["a", "b", "c", "d", "e"];
    /// v.swap(2, 4);
    /// assert!(v == ["a", "b", "e", "d", "c"]);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_swap", since = "1.85.0")]
    #[inline]
    #[track_caller]
    pub const fn swap(&mut self, a: usize, b: usize) {
        // Bounds checks that panic exactly like indexing would.
        let _ = &self[a];
        let _ = &self[b];
        // SAFETY: `a` and `b` were checked to be in bounds above.
        unsafe {
            self.swap_unchecked(a, b);
        }
    }

    /// Swaps two elements in the slice, without doing bounds checking.
    ///
    /// For a safe alternative see [`swap`].
    ///
    /// # Arguments
    ///
    /// * a - The index of the first element
    /// * b - The index of the second element
    ///
    /// # Safety
    ///
    /// Calling this method with an out-of-bounds index is *[undefined behavior]*.
    /// The caller has to ensure that `a < self.len()` and `b < self.len()`.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(slice_swap_unchecked)]
    ///
    /// let mut v = ["a", "b", "c", "d"];
    /// // SAFETY: we know that 1 and 3 are both indices of the slice
    /// unsafe { v.swap_unchecked(1, 3) };
    /// assert!(v == ["a", "d", "c", "b"]);
    /// ```
    ///
    /// [`swap`]: slice::swap
    /// [undefined behavior]: https://doc.rust-lang.org/reference/behavior-considered-undefined.html
    #[unstable(feature = "slice_swap_unchecked", issue = "88539")]
    #[track_caller]
    #[cfg_attr(rapx, rapx::verify)]
    #[cfg_attr(rapx, rapx::requires(ValidNum(a, "[0,self.len())")))]
    #[cfg_attr(rapx, rapx::requires(ValidNum(b, "[0,self.len())")))]
    #[requires(a < self.len() && b < self.len())]
    #[cfg_attr(kani, kani::modifies(self))]
    #[ensures(|_| self.len() == old(self.len()))]
    pub const unsafe fn swap_unchecked(&mut self, a: usize, b: usize) {
        assert_unsafe_precondition!(
            check_library_ub,
            "slice::swap_unchecked requires that the indices are within the slice",
            (
                len: usize = self.len(),
                a: usize = a,
                b: usize = b,
            ) => a < len && b < len,
        );

        let ptr = self.as_mut_ptr();
        // SAFETY: caller has to guarantee that `a < self.len()` and `b < self.len()`
        unsafe {
            ptr::swap(ptr.add(a), ptr.add(b));
        }
    }

    /// Reverses the order of elements in the slice, in place.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut v = [1, 2, 3];
    /// v.reverse();
    /// assert!(v == [3, 2, 1]);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_slice_reverse", since = "1.90.0")]
    #[inline]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn reverse(&mut self) {
        let half_len = self.len() / 2;
        let Range { start, end } = self.as_mut_ptr_range();

        // These slices will skip the middle item for an odd length,
        // since that one doesn't need to move.
        let (front_half, back_half) =
            // SAFETY: Both are subparts of the original slice, so the memory
            // range is valid, and they don't overlap because they're each only
            // half (or less) of the original slice.
            unsafe {
                (
                    slice::from_raw_parts_mut(start, half_len),
                    slice::from_raw_parts_mut(end.sub(half_len), half_len),
                )
            };

        // Introducing a function boundary here means that the two halves
        // get `noalias` markers, allowing better optimization as LLVM
        // knows that they're disjoint, unlike in the original slice.
        revswap(front_half, back_half, half_len);

        #[inline]
        const fn revswap<T>(a: &mut [T], b: &mut [T], n: usize) {
            debug_assert!(a.len() == n);
            debug_assert!(b.len() == n);

            // Because this function is first compiled in isolation,
            // this check tells LLVM that the indexing below is
            // in-bounds. Then after inlining -- once the actual
            // lengths of the slices are known -- it's removed.
            // FIXME(const_trait_impl) replace with let (a, b) = (&mut a[..n], &mut b[..n]);
            let (a, _) = a.split_at_mut(n);
            let (b, _) = b.split_at_mut(n);

            let mut i = 0;
            #[safety::loop_invariant(i <= n)]
            #[cfg_attr(kani,
                       kani::loop_modifies(
                           unsafe {slice::from_raw_parts_mut(a.as_mut_ptr(), n)},
                           unsafe {slice::from_raw_parts_mut(b.as_mut_ptr(), n)},
                           &i)
            )]
            while i < n {
                mem::swap(&mut a[i], &mut b[n - 1 - i]);
                i += 1;
            }
        }
    }

    /// Returns an iterator over the slice.
    ///
    /// The iterator yields all items from start to end.
    ///
    /// # Examples
    ///
    /// ```
    /// let x = &[1, 2, 4];
    /// let mut iterator = x.iter();
    ///
    /// assert_eq!(iterator.next(), Some(&1));
    /// assert_eq!(iterator.next(), Some(&2));
    /// assert_eq!(iterator.next(), Some(&4));
    /// assert_eq!(iterator.next(), None);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_unstable(feature = "const_slice_make_iter", issue = "137737")]
    #[inline]
    #[rustc_diagnostic_item = "slice_iter"]
    pub const fn iter(&self) -> Iter<'_, T> {
        Iter::new(self)
    }

    /// Returns an iterator that allows modifying each value.
    ///
    /// The iterator yields all items from start to end.
    ///
    /// # Examples
    ///
    /// ```
    /// let x = &mut [1, 2, 4];
    /// for elem in x.iter_mut() {
    ///     *elem += 2;
    /// }
    /// assert_eq!(x, &[3, 4, 6]);
    /// ```
    #[rustc_const_unstable(feature = "const_slice_make_iter", issue = "137737")]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub const fn iter_mut(&mut self) -> IterMut<'_, T> {
        IterMut::new(self)
    }

    /// Returns an iterator over all contiguous windows of length
    /// `size`. The windows overlap. If the slice is shorter than
    /// `size`, the iterator returns no values.
    ///
    /// # Panics
    ///
    /// Panics if `size` is zero.
    ///
    /// # Examples
    ///
    /// ```
    /// let slice = ['l', 'o', 'r', 'e', 'm'];
    /// let mut iter = slice.windows(3);
    /// assert_eq!(iter.next().unwrap(), &['l', 'o', 'r']);
    /// assert_eq!(iter.next().unwrap(), &['o', 'r', 'e']);
    /// assert_eq!(iter.next().unwrap(), &['r', 'e', 'm']);
    /// assert!(iter.next().is_none());
    /// ```
    ///
    /// If the slice is shorter than `size`:
    ///
    /// ```
    /// let slice = ['f', 'o', 'o'];
    /// let mut iter = slice.windows(4);
    /// assert!(iter.next().is_none());
    /// ```
    ///
    /// Because the [Iterator] trait cannot represent the required lifetimes,
    /// there is no `windows_mut` analog to `windows`;
    /// `[0,1,2].windows_mut(2).collect()` would violate [the rules of references]
    /// (though a [LendingIterator] analog is possible). You can sometimes use
    /// [`Cell::as_slice_of_cells`](crate::cell::Cell::as_slice_of_cells) in
    /// conjunction with `windows` instead:
    ///
    /// [the rules of references]: https://doc.rust-lang.org/book/ch04-02-references-and-borrowing.html#the-rules-of-references
    /// [LendingIterator]: https://blog.rust-lang.org/2022/10/28/gats-stabilization.html
    /// ```
    /// use std::cell::Cell;
    ///
    /// let mut array = ['R', 'u', 's', 't', ' ', '2', '0', '1', '5'];
    /// let slice = &mut array[..];
    /// let slice_of_cells: &[Cell<char>] = Cell::from_mut(slice).as_slice_of_cells();
    /// for w in slice_of_cells.windows(3) {
    ///     Cell::swap(&w[0], &w[2]);
    /// }
    /// assert_eq!(array, ['s', 't', ' ', '2', '0', '1', '5', 'u', 'R']);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_unstable(feature = "const_slice_make_iter", issue = "137737")]
    #[inline]
    #[track_caller]
    pub const fn windows(&self, size: usize) -> Windows<'_, T> {
        let size = NonZero::new(size).expect("window size must be non-zero");
        Windows::new(self, size)
    }

    /// Returns an iterator over `chunk_size` elements of the slice at a time, starting at the
    /// beginning of the slice.
    ///
    /// The chunks are slices and do not overlap. If `chunk_size` does not divide the length of the
    /// slice, then the last chunk will not have length `chunk_size`.
    ///
    /// See [`chunks_exact`] for a variant of this iterator that returns chunks of always exactly
    /// `chunk_size` elements, and [`rchunks`] for the same iterator but starting at the end of the
    /// slice.
    ///
    /// If your `chunk_size` is a constant, consider using [`as_chunks`] instead, which will
    /// give references to arrays of exactly that length, rather than slices.
    ///
    /// # Panics
    ///
    /// Panics if `chunk_size` is zero.
    ///
    /// # Examples
    ///
    /// ```
    /// let slice = ['l', 'o', 'r', 'e', 'm'];
    /// let mut iter = slice.chunks(2);
    /// assert_eq!(iter.next().unwrap(), &['l', 'o']);
    /// assert_eq!(iter.next().unwrap(), &['r', 'e']);
    /// assert_eq!(iter.next().unwrap(), &['m']);
    /// assert!(iter.next().is_none());
    /// ```
    ///
    /// [`chunks_exact`]: slice::chunks_exact
    /// [`rchunks`]: slice::rchunks
    /// [`as_chunks`]: slice::as_chunks
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_unstable(feature = "const_slice_make_iter", issue = "137737")]
    #[inline]
    #[track_caller]
    pub const fn chunks(&self, chunk_size: usize) -> Chunks<'_, T> {
        assert!(chunk_size != 0, "chunk size must be non-zero");
        Chunks::new(self, chunk_size)
    }

    /// Returns an iterator over `chunk_size` elements of the slice at a time, starting at the
    /// beginning of the slice.
    ///
    /// The chunks are mutable slices, and do not overlap. If `chunk_size` does not divide the
    /// length of the slice, then the last chunk will not have length `chunk_size`.
    ///
    /// See [`chunks_exact_mut`] for a variant of this iterator that returns chunks of always
    /// exactly `chunk_size` elements, and [`rchunks_mut`] for the same iterator but starting at
    /// the end of the slice.
    ///
    /// If your `chunk_size` is a constant, consider using [`as_chunks_mut`] instead, which will
    /// give references to arrays of exactly that length, rather than slices.
    ///
    /// # Panics
    ///
    /// Panics if `chunk_size` is zero.
    ///
    /// # Examples
    ///
    /// ```
    /// let v = &mut [0, 0, 0, 0, 0];
    /// let mut count = 1;
    ///
    /// for chunk in v.chunks_mut(2) {
    ///     for elem in chunk.iter_mut() {
    ///         *elem += count;
    ///     }
    ///     count += 1;
    /// }
    /// assert_eq!(v, &[1, 1, 2, 2, 3]);
    /// ```
    ///
    /// [`chunks_exact_mut`]: slice::chunks_exact_mut
    /// [`rchunks_mut`]: slice::rchunks_mut
    /// [`as_chunks_mut`]: slice::as_chunks_mut
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_unstable(feature = "const_slice_make_iter", issue = "137737")]
    #[inline]
    #[track_caller]
    pub const fn chunks_mut(&mut self, chunk_size: usize) -> ChunksMut<'_, T> {
        assert!(chunk_size != 0, "chunk size must be non-zero");
        ChunksMut::new(self, chunk_size)
    }

    /// Returns an iterator over `chunk_size` elements of the slice at a time, starting at the
    /// beginning of the slice.
    ///
    /// The chunks are slices and do not overlap. If `chunk_size` does not divide the length of the
    /// slice, then the last up to `chunk_size-1` elements will be omitted and can be retrieved
    /// from the `remainder` function of the iterator.
    ///
    /// Due to each chunk having exactly `chunk_size` elements, the compiler can often optimize the
    /// resulting code better than in the case of [`chunks`].
    ///
    /// See [`chunks`] for a variant of this iterator that also returns the remainder as a smaller
    /// chunk, and [`rchunks_exact`] for the same iterator but starting at the end of the slice.
    ///
    /// If your `chunk_size` is a constant, consider using [`as_chunks`] instead, which will
    /// give references to arrays of exactly that length, rather than slices.
    ///
    /// # Panics
    ///
    /// Panics if `chunk_size` is zero.
    ///
    /// # Examples
    ///
    /// ```
    /// let slice = ['l', 'o', 'r', 'e', 'm'];
    /// let mut iter = slice.chunks_exact(2);
    /// assert_eq!(iter.next().unwrap(), &['l', 'o']);
    /// assert_eq!(iter.next().unwrap(), &['r', 'e']);
    /// assert!(iter.next().is_none());
    /// assert_eq!(iter.remainder(), &['m']);
    /// ```
    ///
    /// [`chunks`]: slice::chunks
    /// [`rchunks_exact`]: slice::rchunks_exact
    /// [`as_chunks`]: slice::as_chunks
    #[stable(feature = "chunks_exact", since = "1.31.0")]
    #[rustc_const_unstable(feature = "const_slice_make_iter", issue = "137737")]
    #[inline]
    #[track_caller]
    pub const fn chunks_exact(&self, chunk_size: usize) -> ChunksExact<'_, T> {
        assert!(chunk_size != 0, "chunk size must be non-zero");
        ChunksExact::new(self, chunk_size)
    }

    /// Returns an iterator over `chunk_size` elements of the slice at a time, starting at the
    /// beginning of the slice.
    ///
    /// The chunks are mutable slices, and do not overlap. If `chunk_size` does not divide the
    /// length of the slice, then the last up to `chunk_size-1` elements will be omitted and can be
    /// retrieved from the `into_remainder` function of the iterator.
    ///
    /// Due to each chunk having exactly `chunk_size` elements, the compiler can often optimize the
    /// resulting code better than in the case of [`chunks_mut`].
    ///
    /// See [`chunks_mut`] for a variant of this iterator that also returns the remainder as a
    /// smaller chunk, and [`rchunks_exact_mut`] for the same iterator but starting at the end of
    /// the slice.
    ///
    /// If your `chunk_size` is a constant, consider using [`as_chunks_mut`] instead, which will
    /// give references to arrays of exactly that length, rather than slices.
    ///
    /// # Panics
    ///
    /// Panics if `chunk_size` is zero.
    ///
    /// # Examples
    ///
    /// ```
    /// let v = &mut [0, 0, 0, 0, 0];
    /// let mut count = 1;
    ///
    /// for chunk in v.chunks_exact_mut(2) {
    ///     for elem in chunk.iter_mut() {
    ///         *elem += count;
    ///     }
    ///     count += 1;
    /// }
    /// assert_eq!(v, &[1, 1, 2, 2, 0]);
    /// ```
    ///
    /// [`chunks_mut`]: slice::chunks_mut
    /// [`rchunks_exact_mut`]: slice::rchunks_exact_mut
    /// [`as_chunks_mut`]: slice::as_chunks_mut
    #[stable(feature = "chunks_exact", since = "1.31.0")]
    #[rustc_const_unstable(feature = "const_slice_make_iter", issue = "137737")]
    #[inline]
    #[track_caller]
    pub const fn chunks_exact_mut(&mut self, chunk_size: usize) -> ChunksExactMut<'_, T> {
        assert!(chunk_size != 0, "chunk size must be non-zero");
        ChunksExactMut::new(self, chunk_size)
    }

    /// Splits the slice into a slice of `N`-element arrays,
    /// assuming that there's no remainder.
    ///
    /// This is the inverse operation to [`as_flattened`].
    ///
    /// [`as_flattened`]: slice::as_flattened
    ///
    /// As this is `unsafe`, consider whether you could use [`as_chunks`] or
    /// [`as_rchunks`] instead, perhaps via something like
    /// `if let (chunks, []) = slice.as_chunks()` or
    /// `let (chunks, []) = slice.as_chunks() else { unreachable!() };`.
    ///
    /// [`as_chunks`]: slice::as_chunks
    /// [`as_rchunks`]: slice::as_rchunks
    ///
    /// # Safety
    ///
    /// This may only be called when
    /// - The slice splits exactly into `N`-element chunks (aka `self.len() % N == 0`).
    /// - `N != 0`.
    ///
    /// # Examples
    ///
    /// ```
    /// let slice: &[char] = &['l', 'o', 'r', 'e', 'm', '!'];
    /// let chunks: &[[char; 1]] =
    ///     // SAFETY: 1-element chunks never have remainder
    ///     unsafe { slice.as_chunks_unchecked() };
    /// assert_eq!(chunks, &[['l'], ['o'], ['r'], ['e'], ['m'], ['!']]);
    /// let chunks: &[[char; 3]] =
    ///     // SAFETY: The slice length (6) is a multiple of 3
    ///     unsafe { slice.as_chunks_unchecked() };
    /// assert_eq!(chunks, &[['l', 'o', 'r'], ['e', 'm', '!']]);
    ///
    /// // These would be unsound:
    /// // let chunks: &[[_; 5]] = slice.as_chunks_unchecked() // The slice length is not a multiple of 5
    /// // let chunks: &[[_; 0]] = slice.as_chunks_unchecked() // Zero-length chunks are never allowed
    /// ```
    #[stable(feature = "slice_as_chunks", since = "1.88.0")]
    #[rustc_const_stable(feature = "slice_as_chunks", since = "1.88.0")]
    #[inline]
    #[must_use]
    #[track_caller]
    #[cfg_attr(rapx, rapx::verify)]
    #[cfg_attr(rapx, rapx::requires(ValidNum(N, "[1,)")))]
    #[cfg_attr(rapx, rapx::requires(ValidNum(len(self) % N == 0)))]
    #[requires(N != 0 && self.len().is_multiple_of(N))]
    #[ensures(|res: &&[[T; N]]| res.len() == self.len() / N && res.as_ptr() == self.as_ptr().cast())]
    pub const unsafe fn as_chunks_unchecked<#[rustc_panics_when_zero] const N: usize>(
        &self,
    ) -> &[[T; N]] {
        assert_unsafe_precondition!(
            check_language_ub,
            "slice::as_chunks_unchecked requires `N != 0` and the slice to split exactly into `N`-element chunks",
            (n: usize = N, len: usize = self.len()) => n != 0 && len.is_multiple_of(n),
        );
        // SAFETY: Caller must guarantee that `N` is nonzero and exactly divides the slice length
        let new_len = unsafe { exact_div(self.len(), N) };
        // SAFETY: We cast a slice of `new_len * N` elements into
        // a slice of `new_len` many `N` elements chunks.
        unsafe { from_raw_parts(self.as_ptr().cast(), new_len) }
    }

    /// Splits the slice into a slice of `N`-element arrays,
    /// starting at the beginning of the slice,
    /// and a remainder slice with length strictly less than `N`.
    ///
    /// The remainder is meaningful in the division sense.  Given
    /// `let (chunks, remainder) = slice.as_chunks()`, then:
    /// - `chunks.len()` equals `slice.len() / N`,
    /// - `remainder.len()` equals `slice.len() % N`, and
    /// - `slice.len()` equals `chunks.len() * N + remainder.len()`.
    ///
    /// You can flatten the chunks back into a slice-of-`T` with [`as_flattened`].
    ///
    /// [`as_flattened`]: slice::as_flattened
    ///
    /// # Panics
    ///
    /// Panics if `N` is zero.
    ///
    /// Note that this check is against a const generic parameter, not a runtime
    /// value, and thus a particular monomorphization will either always panic
    /// or it will never panic.
    ///
    /// # Examples
    ///
    /// ```
    /// let slice = ['l', 'o', 'r', 'e', 'm'];
    /// let (chunks, remainder) = slice.as_chunks();
    /// assert_eq!(chunks, &[['l', 'o'], ['r', 'e']]);
    /// assert_eq!(remainder, &['m']);
    /// ```
    ///
    /// If you expect the slice to be an exact multiple, you can combine
    /// `let`-`else` with an empty slice pattern:
    /// ```
    /// let slice = ['R', 'u', 's', 't'];
    /// let (chunks, []) = slice.as_chunks::<2>() else {
    ///     panic!("slice didn't have even length")
    /// };
    /// assert_eq!(chunks, &[['R', 'u'], ['s', 't']]);
    /// ```
    #[stable(feature = "slice_as_chunks", since = "1.88.0")]
    #[rustc_const_stable(feature = "slice_as_chunks", since = "1.88.0")]
    #[inline]
    #[track_caller]
    #[must_use]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn as_chunks<#[rustc_panics_when_zero] const N: usize>(&self) -> (&[[T; N]], &[T]) {
        assert!(N != 0, "chunk size must be non-zero");
        let len_rounded_down = self.len() / N * N;
        // SAFETY: The rounded-down value is always the same or smaller than the
        // original length, and thus must be in-bounds of the slice.
        let (multiple_of_n, remainder) = unsafe { self.split_at_unchecked(len_rounded_down) };
        // SAFETY: We already panicked for zero, and ensured by construction
        // that the length of the subslice is a multiple of N.
        let array_slice = unsafe { multiple_of_n.as_chunks_unchecked() };
        (array_slice, remainder)
    }

    /// Splits the slice into a slice of `N`-element arrays,
    /// starting at the end of the slice,
    /// and a remainder slice with length strictly less than `N`.
    ///
    /// The remainder is meaningful in the division sense.  Given
    /// `let (remainder, chunks) = slice.as_rchunks()`, then:
    /// - `remainder.len()` equals `slice.len() % N`,
    /// - `chunks.len()` equals `slice.len() / N`, and
    /// - `slice.len()` equals `chunks.len() * N + remainder.len()`.
    ///
    /// You can flatten the chunks back into a slice-of-`T` with [`as_flattened`].
    ///
    /// [`as_flattened`]: slice::as_flattened
    ///
    /// # Panics
    ///
    /// Panics if `N` is zero.
    ///
    /// Note that this check is against a const generic parameter, not a runtime
    /// value, and thus a particular monomorphization will either always panic
    /// or it will never panic.
    ///
    /// # Examples
    ///
    /// ```
    /// let slice = ['l', 'o', 'r', 'e', 'm'];
    /// let (remainder, chunks) = slice.as_rchunks();
    /// assert_eq!(remainder, &['l']);
    /// assert_eq!(chunks, &[['o', 'r'], ['e', 'm']]);
    /// ```
    #[stable(feature = "slice_as_chunks", since = "1.88.0")]
    #[rustc_const_stable(feature = "slice_as_chunks", since = "1.88.0")]
    #[inline]
    #[track_caller]
    #[must_use]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn as_rchunks<#[rustc_panics_when_zero] const N: usize>(&self) -> (&[T], &[[T; N]]) {
        assert!(N != 0, "chunk size must be non-zero");
        let len = self.len() / N;
        let (remainder, multiple_of_n) = self.split_at(self.len() - len * N);
        // SAFETY: We already panicked for zero, and ensured by construction
        // that the length of the subslice is a multiple of N.
        let array_slice = unsafe { multiple_of_n.as_chunks_unchecked() };
        (remainder, array_slice)
    }

    /// Splits the slice into a slice of `N`-element arrays,
    /// assuming that there's no remainder.
    ///
    /// This is the inverse operation to [`as_flattened_mut`].
    ///
    /// [`as_flattened_mut`]: slice::as_flattened_mut
    ///
    /// As this is `unsafe`, consider whether you could use [`as_chunks_mut`] or
    /// [`as_rchunks_mut`] instead, perhaps via something like
    /// `if let (chunks, []) = slice.as_chunks_mut()` or
    /// `let (chunks, []) = slice.as_chunks_mut() else { unreachable!() };`.
    ///
    /// [`as_chunks_mut`]: slice::as_chunks_mut
    /// [`as_rchunks_mut`]: slice::as_rchunks_mut
    ///
    /// # Safety
    ///
    /// This may only be called when
    /// - The slice splits exactly into `N`-element chunks (aka `self.len() % N == 0`).
    /// - `N != 0`.
    ///
    /// # Examples
    ///
    /// ```
    /// let slice: &mut [char] = &mut ['l', 'o', 'r', 'e', 'm', '!'];
    /// let chunks: &mut [[char; 1]] =
    ///     // SAFETY: 1-element chunks never have remainder
    ///     unsafe { slice.as_chunks_unchecked_mut() };
    /// chunks[0] = ['L'];
    /// assert_eq!(chunks, &[['L'], ['o'], ['r'], ['e'], ['m'], ['!']]);
    /// let chunks: &mut [[char; 3]] =
    ///     // SAFETY: The slice length (6) is a multiple of 3
    ///     unsafe { slice.as_chunks_unchecked_mut() };
    /// chunks[1] = ['a', 'x', '?'];
    /// assert_eq!(slice, &['L', 'o', 'r', 'a', 'x', '?']);
    ///
    /// // These would be unsound:
    /// // let chunks: &[[_; 5]] = slice.as_chunks_unchecked_mut() // The slice length is not a multiple of 5
    /// // let chunks: &[[_; 0]] = slice.as_chunks_unchecked_mut() // Zero-length chunks are never allowed
    /// ```
    #[stable(feature = "slice_as_chunks", since = "1.88.0")]
    #[rustc_const_stable(feature = "slice_as_chunks", since = "1.88.0")]
    #[inline]
    #[must_use]
    #[track_caller]
    #[cfg_attr(rapx, rapx::verify)]
    #[cfg_attr(rapx, rapx::requires(ValidNum(N, "[1,)")))]
    #[cfg_attr(rapx, rapx::requires(ValidNum(len(self) % N == 0)))]
    #[requires(N != 0 && self.len().is_multiple_of(N))]
    #[ensures(|res: &&mut [[T; N]]| res.len() == old(self.len()) / N && res.as_ptr() == old(self.as_ptr()).cast())]
    pub const unsafe fn as_chunks_unchecked_mut<#[rustc_panics_when_zero] const N: usize>(
        &mut self,
    ) -> &mut [[T; N]] {
        assert_unsafe_precondition!(
            check_language_ub,
            "slice::as_chunks_unchecked requires `N != 0` and the slice to split exactly into `N`-element chunks",
            (n: usize = N, len: usize = self.len()) => n != 0 && len.is_multiple_of(n)
        );
        // SAFETY: Caller must guarantee that `N` is nonzero and exactly divides the slice length
        let new_len = unsafe { exact_div(self.len(), N) };
        // SAFETY: We cast a slice of `new_len * N` elements into
        // a slice of `new_len` many `N` elements chunks.
        unsafe { from_raw_parts_mut(self.as_mut_ptr().cast(), new_len) }
    }

    /// Splits the slice into a slice of `N`-element arrays,
    /// starting at the beginning of the slice,
    /// and a remainder slice with length strictly less than `N`.
    ///
    /// The remainder is meaningful in the division sense.  Given
    /// `let (chunks, remainder) = slice.as_chunks_mut()`, then:
    /// - `chunks.len()` equals `slice.len() / N`,
    /// - `remainder.len()` equals `slice.len() % N`, and
    /// - `slice.len()` equals `chunks.len() * N + remainder.len()`.
    ///
    /// You can flatten the chunks back into a slice-of-`T` with [`as_flattened_mut`].
    ///
    /// [`as_flattened_mut`]: slice::as_flattened_mut
    ///
    /// # Panics
    ///
    /// Panics if `N` is zero.
    ///
    /// Note that this check is against a const generic parameter, not a runtime
    /// value, and thus a particular monomorphization will either always panic
    /// or it will never panic.
    ///
    /// # Examples
    ///
    /// ```
    /// let v = &mut [0, 0, 0, 0, 0];
    /// let mut count = 1;
    ///
    /// let (chunks, remainder) = v.as_chunks_mut();
    /// remainder[0] = 9;
    /// for chunk in chunks {
    ///     *chunk = [count; 2];
    ///     count += 1;
    /// }
    /// assert_eq!(v, &[1, 1, 2, 2, 9]);
    /// ```
    #[stable(feature = "slice_as_chunks", since = "1.88.0")]
    #[rustc_const_stable(feature = "slice_as_chunks", since = "1.88.0")]
    #[inline]
    #[track_caller]
    #[must_use]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn as_chunks_mut<#[rustc_panics_when_zero] const N: usize>(
        &mut self,
    ) -> (&mut [[T; N]], &mut [T]) {
        assert!(N != 0, "chunk size must be non-zero");
        let len_rounded_down = self.len() / N * N;
        // SAFETY: The rounded-down value is always the same or smaller than the
        // original length, and thus must be in-bounds of the slice.
        let (multiple_of_n, remainder) = unsafe { self.split_at_mut_unchecked(len_rounded_down) };
        // SAFETY: We already panicked for zero, and ensured by construction
        // that the length of the subslice is a multiple of N.
        let array_slice = unsafe { multiple_of_n.as_chunks_unchecked_mut() };
        (array_slice, remainder)
    }

    /// Splits the slice into a slice of `N`-element arrays,
    /// starting at the end of the slice,
    /// and a remainder slice with length strictly less than `N`.
    ///
    /// The remainder is meaningful in the division sense.  Given
    /// `let (remainder, chunks) = slice.as_rchunks_mut()`, then:
    /// - `remainder.len()` equals `slice.len() % N`,
    /// - `chunks.len()` equals `slice.len() / N`, and
    /// - `slice.len()` equals `chunks.len() * N + remainder.len()`.
    ///
    /// You can flatten the chunks back into a slice-of-`T` with [`as_flattened_mut`].
    ///
    /// [`as_flattened_mut`]: slice::as_flattened_mut
    ///
    /// # Panics
    ///
    /// Panics if `N` is zero.
    ///
    /// Note that this check is against a const generic parameter, not a runtime
    /// value, and thus a particular monomorphization will either always panic
    /// or it will never panic.
    ///
    /// # Examples
    ///
    /// ```
    /// let v = &mut [0, 0, 0, 0, 0];
    /// let mut count = 1;
    ///
    /// let (remainder, chunks) = v.as_rchunks_mut();
    /// remainder[0] = 9;
    /// for chunk in chunks {
    ///     *chunk = [count; 2];
    ///     count += 1;
    /// }
    /// assert_eq!(v, &[9, 1, 1, 2, 2]);
    /// ```
    #[stable(feature = "slice_as_chunks", since = "1.88.0")]
    #[rustc_const_stable(feature = "slice_as_chunks", since = "1.88.0")]
    #[inline]
    #[track_caller]
    #[must_use]
    pub const fn as_rchunks_mut<#[rustc_panics_when_zero] const N: usize>(
        &mut self,
    ) -> (&mut [T], &mut [[T; N]]) {
        assert!(N != 0, "chunk size must be non-zero");
        let len = self.len() / N;
        let (remainder, multiple_of_n) = self.split_at_mut(self.len() - len * N);
        // SAFETY: We already panicked for zero, and ensured by construction
        // that the length of the subslice is a multiple of N.
        let array_slice = unsafe { multiple_of_n.as_chunks_unchecked_mut() };
        (remainder, array_slice)
    }

    /// Returns an iterator over overlapping windows of `N` elements of a slice,
    /// starting at the beginning of the slice.
    ///
    /// This is the const generic equivalent of [`windows`].
    ///
    /// If `N` is greater than the size of the slice, it will return no windows.
    ///
    /// # Panics
    ///
    /// Panics if `N` is zero.
    ///
    /// Note that this check is against a const generic parameter, not a runtime
    /// value, and thus a particular monomorphization will either always panic
    /// or it will never panic.
    ///
    /// # Examples
    ///
    /// ```
    /// let slice = [0, 1, 2, 3];
    /// let mut iter = slice.array_windows();
    /// assert_eq!(iter.next().unwrap(), &[0, 1]);
    /// assert_eq!(iter.next().unwrap(), &[1, 2]);
    /// assert_eq!(iter.next().unwrap(), &[2, 3]);
    /// assert!(iter.next().is_none());
    /// ```
    ///
    /// [`windows`]: slice::windows
    #[stable(feature = "array_windows", since = "1.94.0")]
    #[rustc_const_unstable(feature = "const_slice_make_iter", issue = "137737")]
    #[inline]
    #[track_caller]
    pub const fn array_windows<#[rustc_panics_when_zero] const N: usize>(
        &self,
    ) -> ArrayWindows<'_, T, N> {
        assert!(N != 0, "window size must be non-zero");
        ArrayWindows::new(self)
    }

    /// Returns an iterator over `chunk_size` elements of the slice at a time, starting at the end
    /// of the slice.
    ///
    /// The chunks are slices and do not overlap. If `chunk_size` does not divide the length of the
    /// slice, then the last chunk will not have length `chunk_size`.
    ///
    /// See [`rchunks_exact`] for a variant of this iterator that returns chunks of always exactly
    /// `chunk_size` elements, and [`chunks`] for the same iterator but starting at the beginning
    /// of the slice.
    ///
    /// If your `chunk_size` is a constant, consider using [`as_rchunks`] instead, which will
    /// give references to arrays of exactly that length, rather than slices.
    ///
    /// # Panics
    ///
    /// Panics if `chunk_size` is zero.
    ///
    /// # Examples
    ///
    /// ```
    /// let slice = ['l', 'o', 'r', 'e', 'm'];
    /// let mut iter = slice.rchunks(2);
    /// assert_eq!(iter.next().unwrap(), &['e', 'm']);
    /// assert_eq!(iter.next().unwrap(), &['o', 'r']);
    /// assert_eq!(iter.next().unwrap(), &['l']);
    /// assert!(iter.next().is_none());
    /// ```
    ///
    /// [`rchunks_exact`]: slice::rchunks_exact
    /// [`chunks`]: slice::chunks
    /// [`as_rchunks`]: slice::as_rchunks
    #[stable(feature = "rchunks", since = "1.31.0")]
    #[rustc_const_unstable(feature = "const_slice_make_iter", issue = "137737")]
    #[inline]
    #[track_caller]
    pub const fn rchunks(&self, chunk_size: usize) -> RChunks<'_, T> {
        assert!(chunk_size != 0, "chunk size must be non-zero");
        RChunks::new(self, chunk_size)
    }

    /// Returns an iterator over `chunk_size` elements of the slice at a time, starting at the end
    /// of the slice.
    ///
    /// The chunks are mutable slices, and do not overlap. If `chunk_size` does not divide the
    /// length of the slice, then the last chunk will not have length `chunk_size`.
    ///
    /// See [`rchunks_exact_mut`] for a variant of this iterator that returns chunks of always
    /// exactly `chunk_size` elements, and [`chunks_mut`] for the same iterator but starting at the
    /// beginning of the slice.
    ///
    /// If your `chunk_size` is a constant, consider using [`as_rchunks_mut`] instead, which will
    /// give references to arrays of exactly that length, rather than slices.
    ///
    /// # Panics
    ///
    /// Panics if `chunk_size` is zero.
    ///
    /// # Examples
    ///
    /// ```
    /// let v = &mut [0, 0, 0, 0, 0];
    /// let mut count = 1;
    ///
    /// for chunk in v.rchunks_mut(2) {
    ///     for elem in chunk.iter_mut() {
    ///         *elem += count;
    ///     }
    ///     count += 1;
    /// }
    /// assert_eq!(v, &[3, 2, 2, 1, 1]);
    /// ```
    ///
    /// [`rchunks_exact_mut`]: slice::rchunks_exact_mut
    /// [`chunks_mut`]: slice::chunks_mut
    /// [`as_rchunks_mut`]: slice::as_rchunks_mut
    #[stable(feature = "rchunks", since = "1.31.0")]
    #[rustc_const_unstable(feature = "const_slice_make_iter", issue = "137737")]
    #[inline]
    #[track_caller]
    pub const fn rchunks_mut(&mut self, chunk_size: usize) -> RChunksMut<'_, T> {
        assert!(chunk_size != 0, "chunk size must be non-zero");
        RChunksMut::new(self, chunk_size)
    }

    /// Returns an iterator over `chunk_size` elements of the slice at a time, starting at the
    /// end of the slice.
    ///
    /// The chunks are slices and do not overlap. If `chunk_size` does not divide the length of the
    /// slice, then the last up to `chunk_size-1` elements will be omitted and can be retrieved
    /// from the `remainder` function of the iterator.
    ///
    /// Due to each chunk having exactly `chunk_size` elements, the compiler can often optimize the
    /// resulting code better than in the case of [`rchunks`].
    ///
    /// See [`rchunks`] for a variant of this iterator that also returns the remainder as a smaller
    /// chunk, and [`chunks_exact`] for the same iterator but starting at the beginning of the
    /// slice.
    ///
    /// If your `chunk_size` is a constant, consider using [`as_rchunks`] instead, which will
    /// give references to arrays of exactly that length, rather than slices.
    ///
    /// # Panics
    ///
    /// Panics if `chunk_size` is zero.
    ///
    /// # Examples
    ///
    /// ```
    /// let slice = ['l', 'o', 'r', 'e', 'm'];
    /// let mut iter = slice.rchunks_exact(2);
    /// assert_eq!(iter.next().unwrap(), &['e', 'm']);
    /// assert_eq!(iter.next().unwrap(), &['o', 'r']);
    /// assert!(iter.next().is_none());
    /// assert_eq!(iter.remainder(), &['l']);
    /// ```
    ///
    /// [`chunks`]: slice::chunks
    /// [`rchunks`]: slice::rchunks
    /// [`chunks_exact`]: slice::chunks_exact
    /// [`as_rchunks`]: slice::as_rchunks
    #[stable(feature = "rchunks", since = "1.31.0")]
    #[rustc_const_unstable(feature = "const_slice_make_iter", issue = "137737")]
    #[inline]
    #[track_caller]
    pub const fn rchunks_exact(&self, chunk_size: usize) -> RChunksExact<'_, T> {
        assert!(chunk_size != 0, "chunk size must be non-zero");
        RChunksExact::new(self, chunk_size)
    }

    /// Returns an iterator over `chunk_size` elements of the slice at a time, starting at the end
    /// of the slice.
    ///
    /// The chunks are mutable slices, and do not overlap. If `chunk_size` does not divide the
    /// length of the slice, then the last up to `chunk_size-1` elements will be omitted and can be
    /// retrieved from the `into_remainder` function of the iterator.
    ///
    /// Due to each chunk having exactly `chunk_size` elements, the compiler can often optimize the
    /// resulting code better than in the case of [`chunks_mut`].
    ///
    /// See [`rchunks_mut`] for a variant of this iterator that also returns the remainder as a
    /// smaller chunk, and [`chunks_exact_mut`] for the same iterator but starting at the beginning
    /// of the slice.
    ///
    /// If your `chunk_size` is a constant, consider using [`as_rchunks_mut`] instead, which will
    /// give references to arrays of exactly that length, rather than slices.
    ///
    /// # Panics
    ///
    /// Panics if `chunk_size` is zero.
    ///
    /// # Examples
    ///
    /// ```
    /// let v = &mut [0, 0, 0, 0, 0];
    /// let mut count = 1;
    ///
    /// for chunk in v.rchunks_exact_mut(2) {
    ///     for elem in chunk.iter_mut() {
    ///         *elem += count;
    ///     }
    ///     count += 1;
    /// }
    /// assert_eq!(v, &[0, 2, 2, 1, 1]);
    /// ```
    ///
    /// [`chunks_mut`]: slice::chunks_mut
    /// [`rchunks_mut`]: slice::rchunks_mut
    /// [`chunks_exact_mut`]: slice::chunks_exact_mut
    /// [`as_rchunks_mut`]: slice::as_rchunks_mut
    #[stable(feature = "rchunks", since = "1.31.0")]
    #[rustc_const_unstable(feature = "const_slice_make_iter", issue = "137737")]
    #[inline]
    #[track_caller]
    pub const fn rchunks_exact_mut(&mut self, chunk_size: usize) -> RChunksExactMut<'_, T> {
        assert!(chunk_size != 0, "chunk size must be non-zero");
        RChunksExactMut::new(self, chunk_size)
    }

    /// Returns an iterator over the slice producing non-overlapping runs
    /// of elements using the predicate to separate them.
    ///
    /// The predicate is called for every pair of consecutive elements,
    /// meaning that it is called on `slice[0]` and `slice[1]`,
    /// followed by `slice[1]` and `slice[2]`, and so on.
    ///
    /// # Examples
    ///
    /// ```
    /// let slice = &[1, 1, 1, 3, 3, 2, 2, 2];
    ///
    /// let mut iter = slice.chunk_by(|a, b| a == b);
    ///
    /// assert_eq!(iter.next(), Some(&[1, 1, 1][..]));
    /// assert_eq!(iter.next(), Some(&[3, 3][..]));
    /// assert_eq!(iter.next(), Some(&[2, 2, 2][..]));
    /// assert_eq!(iter.next(), None);
    /// ```
    ///
    /// This method can be used to extract the sorted subslices:
    ///
    /// ```
    /// let slice = &[1, 1, 2, 3, 2, 3, 2, 3, 4];
    ///
    /// let mut iter = slice.chunk_by(|a, b| a <= b);
    ///
    /// assert_eq!(iter.next(), Some(&[1, 1, 2, 3][..]));
    /// assert_eq!(iter.next(), Some(&[2, 3][..]));
    /// assert_eq!(iter.next(), Some(&[2, 3, 4][..]));
    /// assert_eq!(iter.next(), None);
    /// ```
    #[stable(feature = "slice_group_by", since = "1.77.0")]
    #[rustc_const_unstable(feature = "const_slice_make_iter", issue = "137737")]
    #[inline]
    pub const fn chunk_by<F>(&self, pred: F) -> ChunkBy<'_, T, F>
    where
        F: FnMut(&T, &T) -> bool,
    {
        ChunkBy::new(self, pred)
    }

    /// Returns an iterator over the slice producing non-overlapping mutable
    /// runs of elements using the predicate to separate them.
    ///
    /// The predicate is called for every pair of consecutive elements,
    /// meaning that it is called on `slice[0]` and `slice[1]`,
    /// followed by `slice[1]` and `slice[2]`, and so on.
    ///
    /// # Examples
    ///
    /// ```
    /// let slice = &mut [1, 1, 1, 3, 3, 2, 2, 2];
    ///
    /// let mut iter = slice.chunk_by_mut(|a, b| a == b);
    ///
    /// assert_eq!(iter.next(), Some(&mut [1, 1, 1][..]));
    /// assert_eq!(iter.next(), Some(&mut [3, 3][..]));
    /// assert_eq!(iter.next(), Some(&mut [2, 2, 2][..]));
    /// assert_eq!(iter.next(), None);
    /// ```
    ///
    /// This method can be used to extract the sorted subslices:
    ///
    /// ```
    /// let slice = &mut [1, 1, 2, 3, 2, 3, 2, 3, 4];
    ///
    /// let mut iter = slice.chunk_by_mut(|a, b| a <= b);
    ///
    /// assert_eq!(iter.next(), Some(&mut [1, 1, 2, 3][..]));
    /// assert_eq!(iter.next(), Some(&mut [2, 3][..]));
    /// assert_eq!(iter.next(), Some(&mut [2, 3, 4][..]));
    /// assert_eq!(iter.next(), None);
    /// ```
    #[stable(feature = "slice_group_by", since = "1.77.0")]
    #[rustc_const_unstable(feature = "const_slice_make_iter", issue = "137737")]
    #[inline]
    pub const fn chunk_by_mut<F>(&mut self, pred: F) -> ChunkByMut<'_, T, F>
    where
        F: FnMut(&T, &T) -> bool,
    {
        ChunkByMut::new(self, pred)
    }

    /// Divides one slice into two at an index.
    ///
    /// The first will contain all indices from `[0, mid)` (excluding
    /// the index `mid` itself) and the second will contain all
    /// indices from `[mid, len)` (excluding the index `len` itself).
    ///
    /// # Panics
    ///
    /// Panics if `mid > len`.  For a non-panicking alternative see
    /// [`split_at_checked`](slice::split_at_checked).
    ///
    /// # Examples
    ///
    /// ```
    /// let v = ['a', 'b', 'c'];
    ///
    /// {
    ///    let (left, right) = v.split_at(0);
    ///    assert_eq!(left, []);
    ///    assert_eq!(right, ['a', 'b', 'c']);
    /// }
    ///
    /// {
    ///     let (left, right) = v.split_at(2);
    ///     assert_eq!(left, ['a', 'b']);
    ///     assert_eq!(right, ['c']);
    /// }
    ///
    /// {
    ///     let (left, right) = v.split_at(3);
    ///     assert_eq!(left, ['a', 'b', 'c']);
    ///     assert_eq!(right, []);
    /// }
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_slice_split_at_not_mut", since = "1.71.0")]
    #[inline]
    #[track_caller]
    #[must_use]
    pub const fn split_at(&self, mid: usize) -> (&[T], &[T]) {
        match self.split_at_checked(mid) {
            Some(pair) => pair,
            None => panic!("mid > len"),
        }
    }

    /// Divides one mutable slice into two at an index.
    ///
    /// The first will contain all indices from `[0, mid)` (excluding
    /// the index `mid` itself) and the second will contain all
    /// indices from `[mid, len)` (excluding the index `len` itself).
    ///
    /// # Panics
    ///
    /// Panics if `mid > len`.  For a non-panicking alternative see
    /// [`split_at_mut_checked`](slice::split_at_mut_checked).
    ///
    /// # Examples
    ///
    /// ```
    /// let mut v = [1, 0, 3, 0, 5, 6];
    /// let (left, right) = v.split_at_mut(2);
    /// assert_eq!(left, [1, 0]);
    /// assert_eq!(right, [3, 0, 5, 6]);
    /// left[1] = 2;
    /// right[1] = 4;
    /// assert_eq!(v, [1, 2, 3, 4, 5, 6]);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    #[track_caller]
    #[must_use]
    #[rustc_const_stable(feature = "const_slice_split_at_mut", since = "1.83.0")]
    pub const fn split_at_mut(&mut self, mid: usize) -> (&mut [T], &mut [T]) {
        match self.split_at_mut_checked(mid) {
            Some(pair) => pair,
            None => panic!("mid > len"),
        }
    }

    /// Divides one slice into two at an index, without doing bounds checking.
    ///
    /// The first will contain all indices from `[0, mid)` (excluding
    /// the index `mid` itself) and the second will contain all
    /// indices from `[mid, len)` (excluding the index `len` itself).
    ///
    /// For a safe alternative see [`split_at`].
    ///
    /// # Safety
    ///
    /// Calling this method with an out-of-bounds index is *[undefined behavior]*
    /// even if the resulting reference is not used. The caller has to ensure that
    /// `0 <= mid <= self.len()`.
    ///
    /// [`split_at`]: slice::split_at
    /// [undefined behavior]: https://doc.rust-lang.org/reference/behavior-considered-undefined.html
    ///
    /// # Examples
    ///
    /// ```
    /// let v = ['a', 'b', 'c'];
    ///
    /// unsafe {
    ///    let (left, right) = v.split_at_unchecked(0);
    ///    assert_eq!(left, []);
    ///    assert_eq!(right, ['a', 'b', 'c']);
    /// }
    ///
    /// unsafe {
    ///     let (left, right) = v.split_at_unchecked(2);
    ///     assert_eq!(left, ['a', 'b']);
    ///     assert_eq!(right, ['c']);
    /// }
    ///
    /// unsafe {
    ///     let (left, right) = v.split_at_unchecked(3);
    ///     assert_eq!(left, ['a', 'b', 'c']);
    ///     assert_eq!(right, []);
    /// }
    /// ```
    #[stable(feature = "slice_split_at_unchecked", since = "1.79.0")]
    #[rustc_const_stable(feature = "const_slice_split_at_unchecked", since = "1.77.0")]
    #[inline]
    #[must_use]
    #[track_caller]
    #[cfg_attr(rapx, rapx::verify)]
    #[cfg_attr(rapx, rapx::requires(ValidNum(mid, [0,self.len()])))]
    #[requires(mid <= self.len())]
    #[ensures(|(left, right): &(&[T], &[T])|
        left.len() == mid
            && right.len() == self.len() - mid
            && left.as_ptr() == self.as_ptr()
            && right.as_ptr() == self.as_ptr().wrapping_add(mid)
    )]
    pub const unsafe fn split_at_unchecked(&self, mid: usize) -> (&[T], &[T]) {
        // FIXME(const-hack): the const function `from_raw_parts` is used to make this
        // function const; previously the implementation used
        // `(self.get_unchecked(..mid), self.get_unchecked(mid..))`

        let len = self.len();
        let ptr = self.as_ptr();

        assert_unsafe_precondition!(
            check_library_ub,
            "slice::split_at_unchecked requires the index to be within the slice",
            (mid: usize = mid, len: usize = len) => mid <= len,
        );

        // SAFETY: Caller has to check that `0 <= mid <= self.len()`
        unsafe { (from_raw_parts(ptr, mid), from_raw_parts(ptr.add(mid), unchecked_sub(len, mid))) }
    }

    /// Divides one mutable slice into two at an index, without doing bounds checking.
    ///
    /// The first will contain all indices from `[0, mid)` (excluding
    /// the index `mid` itself) and the second will contain all
    /// indices from `[mid, len)` (excluding the index `len` itself).
    ///
    /// For a safe alternative see [`split_at_mut`].
    ///
    /// # Safety
    ///
    /// Calling this method with an out-of-bounds index is *[undefined behavior]*
    /// even if the resulting reference is not used. The caller has to ensure that
    /// `0 <= mid <= self.len()`.
    ///
    /// [`split_at_mut`]: slice::split_at_mut
    /// [undefined behavior]: https://doc.rust-lang.org/reference/behavior-considered-undefined.html
    ///
    /// # Examples
    ///
    /// ```
    /// let mut v = [1, 0, 3, 0, 5, 6];
    /// // scoped to restrict the lifetime of the borrows
    /// unsafe {
    ///     let (left, right) = v.split_at_mut_unchecked(2);
    ///     assert_eq!(left, [1, 0]);
    ///     assert_eq!(right, [3, 0, 5, 6]);
    ///     left[1] = 2;
    ///     right[1] = 4;
    /// }
    /// assert_eq!(v, [1, 2, 3, 4, 5, 6]);
    /// ```
    #[stable(feature = "slice_split_at_unchecked", since = "1.79.0")]
    #[rustc_const_stable(feature = "const_slice_split_at_mut", since = "1.83.0")]
    #[inline]
    #[must_use]
    #[track_caller]
    #[cfg_attr(rapx, rapx::verify)]
    #[cfg_attr(rapx, rapx::requires(ValidNum(mid, [0,self.len()])))]
    #[requires(mid <= self.len())]
    #[ensures(|(left, right): &(&mut [T], &mut [T])|
        left.len() == mid
            && right.len() == old(self.len()) - mid
            && left.as_ptr() == old(self.as_ptr())
            && right.as_ptr() == old(self.as_ptr()).wrapping_add(mid)
    )]
    pub const unsafe fn split_at_mut_unchecked(&mut self, mid: usize) -> (&mut [T], &mut [T]) {
        let len = self.len();
        let ptr = self.as_mut_ptr();

        assert_unsafe_precondition!(
            check_library_ub,
            "slice::split_at_mut_unchecked requires the index to be within the slice",
            (mid: usize = mid, len: usize = len) => mid <= len,
        );

        // SAFETY: Caller has to check that `0 <= mid <= self.len()`.
        //
        // `[ptr; mid]` and `[mid; len]` are not overlapping, so returning a mutable reference
        // is fine.
        unsafe {
            (
                from_raw_parts_mut(ptr, mid),
                from_raw_parts_mut(ptr.add(mid), unchecked_sub(len, mid)),
            )
        }
    }

    /// Divides one slice into two at an index, returning `None` if the slice is
    /// too short.
    ///
    /// If `mid ≤ len`, returns a pair of slices where the first will contain all
    /// indices from `[0, mid)` (excluding the index `mid` itself) and the
    /// second will contain all indices from `[mid, len)` (excluding the index
    /// `len` itself).
    ///
    /// Otherwise, if `mid > len`, returns `None`.
    ///
    /// # Examples
    ///
    /// ```
    /// let v = [1, -2, 3, -4, 5, -6];
    ///
    /// {
    ///    let (left, right) = v.split_at_checked(0).unwrap();
    ///    assert_eq!(left, []);
    ///    assert_eq!(right, [1, -2, 3, -4, 5, -6]);
    /// }
    ///
    /// {
    ///     let (left, right) = v.split_at_checked(2).unwrap();
    ///     assert_eq!(left, [1, -2]);
    ///     assert_eq!(right, [3, -4, 5, -6]);
    /// }
    ///
    /// {
    ///     let (left, right) = v.split_at_checked(6).unwrap();
    ///     assert_eq!(left, [1, -2, 3, -4, 5, -6]);
    ///     assert_eq!(right, []);
    /// }
    ///
    /// assert_eq!(None, v.split_at_checked(7));
    /// ```
    #[stable(feature = "split_at_checked", since = "1.80.0")]
    #[rustc_const_stable(feature = "split_at_checked", since = "1.80.0")]
    #[inline]
    #[must_use]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn split_at_checked(&self, mid: usize) -> Option<(&[T], &[T])> {
        if mid <= self.len() {
            // SAFETY: `[ptr; mid]` and `[mid; len]` are inside `self`, which
            // fulfills the requirements of `split_at_unchecked`.
            Some(unsafe { self.split_at_unchecked(mid) })
        } else {
            None
        }
    }

    /// Divides one mutable slice into two at an index, returning `None` if the
    /// slice is too short.
    ///
    /// If `mid ≤ len`, returns a pair of slices where the first will contain all
    /// indices from `[0, mid)` (excluding the index `mid` itself) and the
    /// second will contain all indices from `[mid, len)` (excluding the index
    /// `len` itself).
    ///
    /// Otherwise, if `mid > len`, returns `None`.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut v = [1, 0, 3, 0, 5, 6];
    ///
    /// if let Some((left, right)) = v.split_at_mut_checked(2) {
    ///     assert_eq!(left, [1, 0]);
    ///     assert_eq!(right, [3, 0, 5, 6]);
    ///     left[1] = 2;
    ///     right[1] = 4;
    /// }
    /// assert_eq!(v, [1, 2, 3, 4, 5, 6]);
    ///
    /// assert_eq!(None, v.split_at_mut_checked(7));
    /// ```
    #[stable(feature = "split_at_checked", since = "1.80.0")]
    #[rustc_const_stable(feature = "const_slice_split_at_mut", since = "1.83.0")]
    #[inline]
    #[must_use]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn split_at_mut_checked(&mut self, mid: usize) -> Option<(&mut [T], &mut [T])> {
        if mid <= self.len() {
            // SAFETY: `[ptr; mid]` and `[mid; len]` are inside `self`, which
            // fulfills the requirements of `split_at_unchecked`.
            Some(unsafe { self.split_at_mut_unchecked(mid) })
        } else {
            None
        }
    }

    /// Returns an iterator over subslices separated by elements that match
    /// `pred`. The matched element is not contained in the subslices.
    ///
    /// # Examples
    ///
    /// ```
    /// let slice = [10, 40, 33, 20];
    /// let mut iter = slice.split(|num| num % 3 == 0);
    ///
    /// assert_eq!(iter.next().unwrap(), &[10, 40]);
    /// assert_eq!(iter.next().unwrap(), &[20]);
    /// assert!(iter.next().is_none());
    /// ```
    ///
    /// If the first element is matched, an empty slice will be the first item
    /// returned by the iterator. Similarly, if the last element in the slice
    /// is matched, an empty slice will be the last item returned by the
    /// iterator:
    ///
    /// ```
    /// let slice = [10, 40, 33];
    /// let mut iter = slice.split(|num| num % 3 == 0);
    ///
    /// assert_eq!(iter.next().unwrap(), &[10, 40]);
    /// assert_eq!(iter.next().unwrap(), &[]);
    /// assert!(iter.next().is_none());
    /// ```
    ///
    /// If two matched elements are directly adjacent, an empty slice will be
    /// present between them:
    ///
    /// ```
    /// let slice = [10, 6, 33, 20];
    /// let mut iter = slice.split(|num| num % 3 == 0);
    ///
    /// assert_eq!(iter.next().unwrap(), &[10]);
    /// assert_eq!(iter.next().unwrap(), &[]);
    /// assert_eq!(iter.next().unwrap(), &[20]);
    /// assert!(iter.next().is_none());
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub fn split<F>(&self, pred: F) -> Split<'_, T, F>
    where
        F: FnMut(&T) -> bool,
    {
        Split::new(self, pred)
    }

    /// Returns an iterator over mutable subslices separated by elements that
    /// match `pred`. The matched element is not contained in the subslices.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut v = [10, 40, 30, 20, 60, 50];
    ///
    /// for group in v.split_mut(|num| *num % 3 == 0) {
    ///     group[0] = 1;
    /// }
    /// assert_eq!(v, [1, 40, 30, 1, 60, 1]);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub fn split_mut<F>(&mut self, pred: F) -> SplitMut<'_, T, F>
    where
        F: FnMut(&T) -> bool,
    {
        SplitMut::new(self, pred)
    }

    /// Returns an iterator over subslices separated by elements that match
    /// `pred`. The matched element is contained in the end of the previous
    /// subslice as a terminator.
    ///
    /// # Examples
    ///
    /// ```
    /// let slice = [10, 40, 33, 20];
    /// let mut iter = slice.split_inclusive(|num| num % 3 == 0);
    ///
    /// assert_eq!(iter.next().unwrap(), &[10, 40, 33]);
    /// assert_eq!(iter.next().unwrap(), &[20]);
    /// assert!(iter.next().is_none());
    /// ```
    ///
    /// If the last element of the slice is matched,
    /// that element will be considered the terminator of the preceding slice.
    /// That slice will be the last item returned by the iterator.
    ///
    /// ```
    /// let slice = [3, 10, 40, 33];
    /// let mut iter = slice.split_inclusive(|num| num % 3 == 0);
    ///
    /// assert_eq!(iter.next().unwrap(), &[3]);
    /// assert_eq!(iter.next().unwrap(), &[10, 40, 33]);
    /// assert!(iter.next().is_none());
    /// ```
    #[stable(feature = "split_inclusive", since = "1.51.0")]
    #[inline]
    pub fn split_inclusive<F>(&self, pred: F) -> SplitInclusive<'_, T, F>
    where
        F: FnMut(&T) -> bool,
    {
        SplitInclusive::new(self, pred)
    }

    /// Returns an iterator over mutable subslices separated by elements that
    /// match `pred`. The matched element is contained in the previous
    /// subslice as a terminator.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut v = [10, 40, 30, 20, 60, 50];
    ///
    /// for group in v.split_inclusive_mut(|num| *num % 3 == 0) {
    ///     let terminator_idx = group.len()-1;
    ///     group[terminator_idx] = 1;
    /// }
    /// assert_eq!(v, [10, 40, 1, 20, 1, 1]);
    /// ```
    #[stable(feature = "split_inclusive", since = "1.51.0")]
    #[inline]
    pub fn split_inclusive_mut<F>(&mut self, pred: F) -> SplitInclusiveMut<'_, T, F>
    where
        F: FnMut(&T) -> bool,
    {
        SplitInclusiveMut::new(self, pred)
    }

    /// Returns an iterator over subslices separated by elements that match
    /// `pred`, starting at the end of the slice and working backwards.
    /// The matched element is not contained in the subslices.
    ///
    /// # Examples
    ///
    /// ```
    /// let slice = [11, 22, 33, 0, 44, 55];
    /// let mut iter = slice.rsplit(|num| *num == 0);
    ///
    /// assert_eq!(iter.next().unwrap(), &[44, 55]);
    /// assert_eq!(iter.next().unwrap(), &[11, 22, 33]);
    /// assert_eq!(iter.next(), None);
    /// ```
    ///
    /// As with `split()`, if the first or last element is matched, an empty
    /// slice will be the first (or last) item returned by the iterator.
    ///
    /// ```
    /// let v = &[0, 1, 1, 2, 3, 5, 8];
    /// let mut it = v.rsplit(|n| *n % 2 == 0);
    /// assert_eq!(it.next().unwrap(), &[]);
    /// assert_eq!(it.next().unwrap(), &[3, 5]);
    /// assert_eq!(it.next().unwrap(), &[1, 1]);
    /// assert_eq!(it.next().unwrap(), &[]);
    /// assert_eq!(it.next(), None);
    /// ```
    #[stable(feature = "slice_rsplit", since = "1.27.0")]
    #[inline]
    pub fn rsplit<F>(&self, pred: F) -> RSplit<'_, T, F>
    where
        F: FnMut(&T) -> bool,
    {
        RSplit::new(self, pred)
    }

    /// Returns an iterator over mutable subslices separated by elements that
    /// match `pred`, starting at the end of the slice and working
    /// backwards. The matched element is not contained in the subslices.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut v = [100, 400, 300, 200, 600, 500];
    ///
    /// let mut count = 0;
    /// for group in v.rsplit_mut(|num| *num % 3 == 0) {
    ///     count += 1;
    ///     group[0] = count;
    /// }
    /// assert_eq!(v, [3, 400, 300, 2, 600, 1]);
    /// ```
    ///
    #[stable(feature = "slice_rsplit", since = "1.27.0")]
    #[inline]
    pub fn rsplit_mut<F>(&mut self, pred: F) -> RSplitMut<'_, T, F>
    where
        F: FnMut(&T) -> bool,
    {
        RSplitMut::new(self, pred)
    }

    /// Returns an iterator over subslices separated by elements that match
    /// `pred`, limited to returning at most `n` items. The matched element is
    /// not contained in the subslices.
    ///
    /// The last element returned, if any, will contain the remainder of the
    /// slice.
    ///
    /// # Examples
    ///
    /// Print the slice split once by numbers divisible by 3 (i.e., `[10, 40]`,
    /// `[20, 60, 50]`):
    ///
    /// ```
    /// let v = [10, 40, 30, 20, 60, 50];
    ///
    /// for group in v.splitn(2, |num| *num % 3 == 0) {
    ///     println!("{group:?}");
    /// }
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub fn splitn<F>(&self, n: usize, pred: F) -> SplitN<'_, T, F>
    where
        F: FnMut(&T) -> bool,
    {
        SplitN::new(self.split(pred), n)
    }

    /// Returns an iterator over mutable subslices separated by elements that match
    /// `pred`, limited to returning at most `n` items. The matched element is
    /// not contained in the subslices.
    ///
    /// The last element returned, if any, will contain the remainder of the
    /// slice.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut v = [10, 40, 30, 20, 60, 50];
    ///
    /// for group in v.splitn_mut(2, |num| *num % 3 == 0) {
    ///     group[0] = 1;
    /// }
    /// assert_eq!(v, [1, 40, 30, 1, 60, 50]);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub fn splitn_mut<F>(&mut self, n: usize, pred: F) -> SplitNMut<'_, T, F>
    where
        F: FnMut(&T) -> bool,
    {
        SplitNMut::new(self.split_mut(pred), n)
    }

    /// Returns an iterator over subslices separated by elements that match
    /// `pred` limited to returning at most `n` items. This starts at the end of
    /// the slice and works backwards. The matched element is not contained in
    /// the subslices.
    ///
    /// The last element returned, if any, will contain the remainder of the
    /// slice.
    ///
    /// # Examples
    ///
    /// Print the slice split once, starting from the end, by numbers divisible
    /// by 3 (i.e., `[50]`, `[10, 40, 30, 20]`):
    ///
    /// ```
    /// let v = [10, 40, 30, 20, 60, 50];
    ///
    /// for group in v.rsplitn(2, |num| *num % 3 == 0) {
    ///     println!("{group:?}");
    /// }
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub fn rsplitn<F>(&self, n: usize, pred: F) -> RSplitN<'_, T, F>
    where
        F: FnMut(&T) -> bool,
    {
        RSplitN::new(self.rsplit(pred), n)
    }

    /// Returns an iterator over subslices separated by elements that match
    /// `pred` limited to returning at most `n` items. This starts at the end of
    /// the slice and works backwards. The matched element is not contained in
    /// the subslices.
    ///
    /// The last element returned, if any, will contain the remainder of the
    /// slice.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut s = [10, 40, 30, 20, 60, 50];
    ///
    /// for group in s.rsplitn_mut(2, |num| *num % 3 == 0) {
    ///     group[0] = 1;
    /// }
    /// assert_eq!(s, [1, 40, 30, 20, 60, 1]);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub fn rsplitn_mut<F>(&mut self, n: usize, pred: F) -> RSplitNMut<'_, T, F>
    where
        F: FnMut(&T) -> bool,
    {
        RSplitNMut::new(self.rsplit_mut(pred), n)
    }

    /// Splits the slice on the first element that matches the specified
    /// predicate.
    ///
    /// If any matching elements are present in the slice, returns the prefix
    /// before the match and suffix after. The matching element itself is not
    /// included. If no elements match, returns `None`.
    ///
    /// # Examples
    ///
    /// ```
    /// let s = [1, 2, 3, 2, 4];
    /// assert_eq!(s.split_once(|&x| x == 2), Some((
    ///     &[1][..],
    ///     &[3, 2, 4][..]
    /// )));
    /// assert_eq!(s.split_once(|&x| x == 0), None);
    /// ```
    #[stable(feature = "slice_split_once", since = "1.101.0")]
    #[inline]
    pub fn split_once<F>(&self, pred: F) -> Option<(&[T], &[T])>
    where
        F: FnMut(&T) -> bool,
    {
        let index = self.iter().position(pred)?;
        // Slice bounds checks optimized are away (as of June 2026)
        Some((&self[..index], &self[index + 1..]))
    }

    /// Splits the slice on the last element that matches the specified
    /// predicate.
    ///
    /// If any matching elements are present in the slice, returns the prefix
    /// before the match and suffix after. The matching element itself is not
    /// included. If no elements match, returns `None`.
    ///
    /// # Examples
    ///
    /// ```
    /// let s = [1, 2, 3, 2, 4];
    /// assert_eq!(s.rsplit_once(|&x| x == 2), Some((
    ///     &[1, 2, 3][..],
    ///     &[4][..]
    /// )));
    /// assert_eq!(s.rsplit_once(|&x| x == 0), None);
    /// ```
    #[stable(feature = "slice_split_once", since = "1.101.0")]
    #[inline]
    pub fn rsplit_once<F>(&self, pred: F) -> Option<(&[T], &[T])>
    where
        F: FnMut(&T) -> bool,
    {
        let index = self.iter().rposition(pred)?;
        // Slice bounds checks optimized are away (as of June 2026)
        Some((&self[..index], &self[index + 1..]))
    }

    /// Returns `true` if the slice contains an element with the given value.
    ///
    /// This operation is *O*(*n*).
    ///
    /// Note that if you have a sorted slice, [`binary_search`] may be faster.
    ///
    /// [`binary_search`]: slice::binary_search
    ///
    /// # Examples
    ///
    /// ```
    /// let v = [10, 40, 30];
    /// assert!(v.contains(&30));
    /// assert!(!v.contains(&50));
    /// ```
    ///
    /// If you do not have a `&T`, but some other value that you can compare
    /// with one (for example, `String` implements `PartialEq<str>`), you can
    /// use `iter().any`:
    ///
    /// ```
    /// let v = [String::from("hello"), String::from("world")]; // slice of `String`
    /// assert!(v.iter().any(|e| e == "hello")); // search with `&str`
    /// assert!(!v.iter().any(|e| e == "hi"));
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    #[must_use]
    pub fn contains(&self, x: &T) -> bool
    where
        T: PartialEq,
    {
        cmp::SliceContains::slice_contains(x, self)
    }

    /// Returns `true` if `needle` is a prefix of the slice or equal to the slice.
    ///
    /// # Examples
    ///
    /// ```
    /// let v = [10, 40, 30];
    /// assert!(v.starts_with(&[10]));
    /// assert!(v.starts_with(&[10, 40]));
    /// assert!(v.starts_with(&v));
    /// assert!(!v.starts_with(&[50]));
    /// assert!(!v.starts_with(&[10, 50]));
    /// ```
    ///
    /// Always returns `true` if `needle` is an empty slice:
    ///
    /// ```
    /// let v = &[10, 40, 30];
    /// assert!(v.starts_with(&[]));
    /// let v: &[u8] = &[];
    /// assert!(v.starts_with(&[]));
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[must_use]
    pub fn starts_with(&self, needle: &[T]) -> bool
    where
        T: PartialEq,
    {
        let n = needle.len();
        self.len() >= n && needle == &self[..n]
    }

    /// Returns `true` if `needle` is a suffix of the slice or equal to the slice.
    ///
    /// # Examples
    ///
    /// ```
    /// let v = [10, 40, 30];
    /// assert!(v.ends_with(&[30]));
    /// assert!(v.ends_with(&[40, 30]));
    /// assert!(v.ends_with(&v));
    /// assert!(!v.ends_with(&[50]));
    /// assert!(!v.ends_with(&[50, 30]));
    /// ```
    ///
    /// Always returns `true` if `needle` is an empty slice:
    ///
    /// ```
    /// let v = &[10, 40, 30];
    /// assert!(v.ends_with(&[]));
    /// let v: &[u8] = &[];
    /// assert!(v.ends_with(&[]));
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[must_use]
    pub fn ends_with(&self, needle: &[T]) -> bool
    where
        T: PartialEq,
    {
        let (m, n) = (self.len(), needle.len());
        m >= n && needle == &self[m - n..]
    }

    /// Returns a subslice with the prefix removed.
    ///
    /// If the slice starts with `prefix`, returns the subslice after the prefix, wrapped in `Some`.
    /// If `prefix` is empty, simply returns the original slice. If `prefix` is equal to the
    /// original slice, returns an empty slice.
    ///
    /// If the slice does not start with `prefix`, returns `None`.
    ///
    /// # Examples
    ///
    /// ```
    /// let v = &[10, 40, 30];
    /// assert_eq!(v.strip_prefix(&[10]), Some(&[40, 30][..]));
    /// assert_eq!(v.strip_prefix(&[10, 40]), Some(&[30][..]));
    /// assert_eq!(v.strip_prefix(&[10, 40, 30]), Some(&[][..]));
    /// assert_eq!(v.strip_prefix(&[50]), None);
    /// assert_eq!(v.strip_prefix(&[10, 50]), None);
    ///
    /// let prefix : &str = "he";
    /// assert_eq!(b"hello".strip_prefix(prefix.as_bytes()),
    ///            Some(b"llo".as_ref()));
    /// ```
    #[must_use = "returns the subslice without modifying the original"]
    #[stable(feature = "slice_strip", since = "1.51.0")]
    pub fn strip_prefix<P: SlicePattern<Item = T> + ?Sized>(&self, prefix: &P) -> Option<&[T]>
    where
        T: PartialEq,
    {
        // This function will need rewriting if and when SlicePattern becomes more sophisticated.
        let prefix = prefix.as_slice();
        let n = prefix.len();
        if n <= self.len() {
            let (head, tail) = self.split_at(n);
            if head == prefix {
                return Some(tail);
            }
        }
        None
    }

    /// Returns a subslice with the suffix removed.
    ///
    /// If the slice ends with `suffix`, returns the subslice before the suffix, wrapped in `Some`.
    /// If `suffix` is empty, simply returns the original slice. If `suffix` is equal to the
    /// original slice, returns an empty slice.
    ///
    /// If the slice does not end with `suffix`, returns `None`.
    ///
    /// # Examples
    ///
    /// ```
    /// let v = &[10, 40, 30];
    /// assert_eq!(v.strip_suffix(&[30]), Some(&[10, 40][..]));
    /// assert_eq!(v.strip_suffix(&[40, 30]), Some(&[10][..]));
    /// assert_eq!(v.strip_suffix(&[10, 40, 30]), Some(&[][..]));
    /// assert_eq!(v.strip_suffix(&[50]), None);
    /// assert_eq!(v.strip_suffix(&[50, 30]), None);
    /// ```
    #[must_use = "returns the subslice without modifying the original"]
    #[stable(feature = "slice_strip", since = "1.51.0")]
    pub fn strip_suffix<P: SlicePattern<Item = T> + ?Sized>(&self, suffix: &P) -> Option<&[T]>
    where
        T: PartialEq,
    {
        // This function will need rewriting if and when SlicePattern becomes more sophisticated.
        let suffix = suffix.as_slice();
        let (len, n) = (self.len(), suffix.len());
        if n <= len {
            let (head, tail) = self.split_at(len - n);
            if tail == suffix {
                return Some(head);
            }
        }
        None
    }

    /// Returns a subslice with the prefix and suffix removed.
    ///
    /// If the slice starts with `prefix`, ends with `suffix`, and
    /// the prefix and suffix don't overlap, returns the subslice after
    /// the prefix and before the suffix, wrapped in `Some`.
    ///
    /// If the slice does not start with `prefix`, does not end with `suffix`,
    /// or the prefix and suffix overlap in the slice, returns `None`.
    ///
    /// # Examples
    ///
    /// ```
    /// let v = &[10, 50, 40, 30];
    /// assert_eq!(v.strip_circumfix(&[10], &[30]), Some(&[50, 40][..]));
    /// assert_eq!(v.strip_circumfix(&[10], &[40, 30]), Some(&[50][..]));
    /// assert_eq!(v.strip_circumfix(&[10, 50], &[40, 30]), Some(&[][..]));
    /// assert_eq!(v.strip_circumfix(&[50], &[30]), None);
    /// assert_eq!(v.strip_circumfix(&[10], &[40]), None);
    /// assert_eq!(v.strip_circumfix(&[], &[40, 30]), Some(&[10, 50][..]));
    /// assert_eq!(v.strip_circumfix(&[10, 50], &[]), Some(&[40, 30][..]));
    /// assert_eq!(v.strip_circumfix(&[10, 50, 40], &[50, 40, 30]), None);
    /// ```
    #[must_use = "returns the subslice without modifying the original"]
    #[stable(feature = "strip_circumfix", since = "1.98.0")]
    pub fn strip_circumfix<S, P>(&self, prefix: &P, suffix: &S) -> Option<&[T]>
    where
        T: PartialEq,
        S: SlicePattern<Item = T> + ?Sized,
        P: SlicePattern<Item = T> + ?Sized,
    {
        self.strip_prefix(prefix)?.strip_suffix(suffix)
    }

    /// Returns a subslice with the optional prefix removed.
    ///
    /// If the slice starts with `prefix`, returns the subslice after the prefix.  If `prefix`
    /// is empty or the slice does not start with `prefix`, simply returns the original slice.
    /// If `prefix` is equal to the original slice, returns an empty slice.
    ///
    /// # Examples
    ///
    /// ```
    /// let v = &[10, 40, 30];
    ///
    /// // Prefix present - removes it
    /// assert_eq!(v.trim_prefix(&[10]), &[40, 30][..]);
    /// assert_eq!(v.trim_prefix(&[10, 40]), &[30][..]);
    /// assert_eq!(v.trim_prefix(&[10, 40, 30]), &[][..]);
    ///
    /// // Prefix absent - returns original slice
    /// assert_eq!(v.trim_prefix(&[50]), &[10, 40, 30][..]);
    /// assert_eq!(v.trim_prefix(&[10, 50]), &[10, 40, 30][..]);
    ///
    /// let prefix : &str = "he";
    /// assert_eq!(b"hello".trim_prefix(prefix.as_bytes()), b"llo".as_ref());
    /// ```
    #[must_use = "returns the subslice without modifying the original"]
    #[stable(feature = "trim_prefix_suffix", since = "1.100.0")]
    pub fn trim_prefix<P: SlicePattern<Item = T> + ?Sized>(&self, prefix: &P) -> &[T]
    where
        T: PartialEq,
    {
        // This function will need rewriting if and when SlicePattern becomes more sophisticated.
        let prefix = prefix.as_slice();
        let n = prefix.len();
        if n <= self.len() {
            let (head, tail) = self.split_at(n);
            if head == prefix {
                return tail;
            }
        }
        self
    }

    /// Returns a subslice with the optional suffix removed.
    ///
    /// If the slice ends with `suffix`, returns the subslice before the suffix.  If `suffix`
    /// is empty or the slice does not end with `suffix`, simply returns the original slice.
    /// If `suffix` is equal to the original slice, returns an empty slice.
    ///
    /// # Examples
    ///
    /// ```
    /// let v = &[10, 40, 30];
    ///
    /// // Suffix present - removes it
    /// assert_eq!(v.trim_suffix(&[30]), &[10, 40][..]);
    /// assert_eq!(v.trim_suffix(&[40, 30]), &[10][..]);
    /// assert_eq!(v.trim_suffix(&[10, 40, 30]), &[][..]);
    ///
    /// // Suffix absent - returns original slice
    /// assert_eq!(v.trim_suffix(&[50]), &[10, 40, 30][..]);
    /// assert_eq!(v.trim_suffix(&[50, 30]), &[10, 40, 30][..]);
    /// ```
    #[must_use = "returns the subslice without modifying the original"]
    #[stable(feature = "trim_prefix_suffix", since = "1.100.0")]
    pub fn trim_suffix<P: SlicePattern<Item = T> + ?Sized>(&self, suffix: &P) -> &[T]
    where
        T: PartialEq,
    {
        // This function will need rewriting if and when SlicePattern becomes more sophisticated.
        let suffix = suffix.as_slice();
        let (len, n) = (self.len(), suffix.len());
        if n <= len {
            let (head, tail) = self.split_at(len - n);
            if tail == suffix {
                return head;
            }
        }
        self
    }

    /// Binary searches this slice for a given element.
    /// If the slice is not sorted, the returned result is unspecified and
    /// meaningless.
    ///
    /// If the value is found then [`Result::Ok`] is returned, containing the
    /// index of the matching element. If there are multiple matches, then any
    /// one of the matches could be returned. The index is chosen
    /// deterministically, but is subject to change in future versions of Rust.
    /// If the value is not found then [`Result::Err`] is returned, containing
    /// the index where a matching element could be inserted while maintaining
    /// sorted order.
    ///
    /// See also [`binary_search_by`], [`binary_search_by_key`], and [`partition_point`].
    ///
    /// [`binary_search_by`]: slice::binary_search_by
    /// [`binary_search_by_key`]: slice::binary_search_by_key
    /// [`partition_point`]: slice::partition_point
    ///
    /// # Examples
    ///
    /// Looks up a series of four elements. The first is found, with a
    /// uniquely determined position; the second and third are not
    /// found; the fourth could match any position in `[1, 4]`.
    ///
    /// ```
    /// let s = [0, 1, 1, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55];
    ///
    /// assert_eq!(s.binary_search(&13),  Ok(9));
    /// assert_eq!(s.binary_search(&4),   Err(7));
    /// assert_eq!(s.binary_search(&100), Err(13));
    /// let r = s.binary_search(&1);
    /// assert!(match r { Ok(1..=4) => true, _ => false, });
    /// ```
    ///
    /// If you want to find that whole *range* of matching items, rather than
    /// an arbitrary matching one, that can be done using [`partition_point`]:
    /// ```
    /// let s = [0, 1, 1, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55];
    ///
    /// let low = s.partition_point(|x| x < &1);
    /// assert_eq!(low, 1);
    /// let high = s.partition_point(|x| x <= &1);
    /// assert_eq!(high, 5);
    /// let r = s.binary_search(&1);
    /// assert!((low..high).contains(&r.unwrap()));
    ///
    /// assert!(s[..low].iter().all(|&x| x < 1));
    /// assert!(s[low..high].iter().all(|&x| x == 1));
    /// assert!(s[high..].iter().all(|&x| x > 1));
    ///
    /// // For something not found, the "range" of equal items is empty
    /// assert_eq!(s.partition_point(|x| x < &11), 9);
    /// assert_eq!(s.partition_point(|x| x <= &11), 9);
    /// assert_eq!(s.binary_search(&11), Err(9));
    /// ```
    ///
    /// If you want to insert an item to a sorted vector, while maintaining
    /// sort order, consider using [`partition_point`]:
    ///
    /// ```
    /// let mut s = vec![0, 1, 1, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55];
    /// let num = 42;
    /// let idx = s.partition_point(|&x| x <= num);
    /// // If `num` is unique, `s.partition_point(|&x| x < num)` (with `<`) is equivalent to
    /// // `s.binary_search(&num).unwrap_or_else(|x| x)`, but using `<=` will allow `insert`
    /// // to shift less elements.
    /// s.insert(idx, num);
    /// assert_eq!(s, [0, 1, 1, 1, 1, 2, 3, 5, 8, 13, 21, 34, 42, 55]);
    /// ```
    #[rustc_const_unstable(feature = "const_binary_search", issue = "159532")]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub const fn binary_search(&self, x: &T) -> Result<usize, usize>
    where
        T: [const] Ord,
    {
        self.binary_search_by(const |p| p.cmp(x))
    }

    /// Binary searches this slice with a comparator function.
    ///
    /// The comparator function should return an order code that indicates
    /// whether its argument is `Less`, `Equal` or `Greater` the desired
    /// target.
    /// If the slice is not sorted or if the comparator function does not
    /// implement an order consistent with the sort order of the underlying
    /// slice, the returned result is unspecified and meaningless.
    ///
    /// If the value is found then [`Result::Ok`] is returned, containing the
    /// index of the matching element. If there are multiple matches, then any
    /// one of the matches could be returned. The index is chosen
    /// deterministically, but is subject to change in future versions of Rust.
    /// If the value is not found then [`Result::Err`] is returned, containing
    /// the index where a matching element could be inserted while maintaining
    /// sorted order.
    ///
    /// See also [`binary_search`], [`binary_search_by_key`], and [`partition_point`].
    ///
    /// [`binary_search`]: slice::binary_search
    /// [`binary_search_by_key`]: slice::binary_search_by_key
    /// [`partition_point`]: slice::partition_point
    ///
    /// # Examples
    ///
    /// Looks up a series of four elements. The first is found, with a
    /// uniquely determined position; the second and third are not
    /// found; the fourth could match any position in `[1, 4]`.
    ///
    /// ```
    /// let s = [0, 1, 1, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55];
    ///
    /// let seek = 13;
    /// assert_eq!(s.binary_search_by(|probe| probe.cmp(&seek)), Ok(9));
    /// let seek = 4;
    /// assert_eq!(s.binary_search_by(|probe| probe.cmp(&seek)), Err(7));
    /// let seek = 100;
    /// assert_eq!(s.binary_search_by(|probe| probe.cmp(&seek)), Err(13));
    /// let seek = 1;
    /// let r = s.binary_search_by(|probe| probe.cmp(&seek));
    /// assert!(match r { Ok(1..=4) => true, _ => false, });
    /// ```
    #[rustc_const_unstable(feature = "const_binary_search", issue = "159532")]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn binary_search_by<'a, F>(&'a self, mut f: F) -> Result<usize, usize>
    where
        F: [const] FnMut(&'a T) -> Ordering + [const] Destruct,
    /*@
    req thread_token(?t) &*&
        [?q]lifetime_token('a) &*&
        [_]array_share::<T>('a, t, strip_pointer_metadata(self as pointer) as *T, self.len()) &*&
        <F>.own(t, f);
    @*/
    /*@
    ens thread_token(t) &*&
        [q]lifetime_token('a) &*&
        match result {
            Result::Ok(idx) => idx < self.len(),
            Result::Err(idx) => idx <= self.len()
        };
    @*/
    //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
    /*@
    safety_proof {
        open slice_share::<T>()('a, _t, self);
        let outcome = call();
        match outcome {
            returning(result) => {
                match result {
                    Result::Ok(idx) => { close usize_own(_t, idx); }
                    Result::Err(idx) => { close usize_own(_t, idx); }
                }
                close <std::result::Result<usize, usize>>.own(_t, result);
            }
            unwinding => {}
        }
    }
    @*/
    {
        let mut size = self.len();
        if size == 0 {
            return Err(0);
        }
        let mut base = 0usize;

        // This loop intentionally doesn't have an early exit if the comparison
        // returns Equal. We want the number of loop iterations to depend *only*
        // on the size of the input slice so that the CPU can reliably predict
        // the loop count.
        //@ assert std_tuple_1__0_::<&'static mut F>(?p_arg0, _) &*& std_tuple_1__0_::<&'static mut F>(?p_arg1, _) &*& std_tuple_1__0_::<&'static std::cmp::Ordering>(?p_o0, _) &*& std_tuple_1__0_::<&'static std::cmp::Ordering>(?p_o1, _) &*& std_tuple_1__0_::<&'static std::cmp::Ordering>(?p_o2, _) &*& std_tuple_1__0_::<&'static std::cmp::Ordering>(?p_o3, _) &*& std_tuple_1__0_::<&'static std::cmp::Ordering>(?p_o4, _) &*& std_tuple_1__0_::<&'static std::cmp::Ordering>(?p_o5, _);
        loop {
            /*@
            inv thread_token(t) &*&
                [q]lifetime_token('a) &*&
                [_]array_share::<T>('a, t, strip_pointer_metadata(self as pointer) as *T, self.len()) &*&
                f |-> ?f_cur &*& <F>.own(t, f_cur) &*&
                [1/2](cmp |-?-> _) &*&
                [1/2](r.0 |-?-> _) &*&
                [1/2](c.0 |-?-> _) &*&
                [1/2](g.0 |-?-> _) &*&
                std_tuple_1__0_::<&'static mut F>(p_arg0, _) &*&
                std_tuple_1__0_::<&'static mut F>(p_arg1, _) &*&
                std_tuple_1__0_::<&'static std::cmp::Ordering>(p_o0, _) &*&
                std_tuple_1__0_::<&'static std::cmp::Ordering>(p_o1, _) &*&
                std_tuple_1__0_::<&'static std::cmp::Ordering>(p_o2, _) &*&
                std_tuple_1__0_::<&'static std::cmp::Ordering>(p_o3, _) &*&
                std_tuple_1__0_::<&'static std::cmp::Ordering>(p_o4, _) &*&
                std_tuple_1__0_::<&'static std::cmp::Ordering>(p_o5, _) &*&
                0 < size &*&
                0 <= base &*&
                base + size <= self.len();
            @*/
            if !(size > 1) {
                break;
            }
            let half = size / 2;
            //@ div_rem_nonneg(size, 2);
            let mid = base + half;

            // SAFETY: the call is made safe by the following invariants:
            // - `mid >= 0`: by definition
            // - `mid < size`: `mid = size / 2 + size / 4 + size / 8 ...`
            //@ array_share_get::<T>('a, t, strip_pointer_metadata(self as pointer) as *T, self.len(), mid);
            let r = (&mut f,);
            let cmp = unsafe {
                crate::vf_wrappers::call_cmp__VeriFast_wrapper/*@::<'a, T, F, 'a>@*/(
                    r,
                    crate::vf_wrappers::slice_get_unchecked_usize__VeriFast_wrapper/*@::<T, 'a>@*/(
                        self,
                        mid,
                    ),
                )
            };

            // Binary search interacts poorly with branch prediction, so force
            // the compiler to use conditional moves if supported by the target
            // architecture.
            let c = (&cmp,);
            let g = (&Greater,);
            let is_greater = unsafe { crate::vf_wrappers::ordering_eq__VeriFast_wrapper(c, g) };
            //@ leak <&'static std::cmp::Ordering>.own(t, _);
            base = crate::vf_wrappers::select_unpredictable_usize__VeriFast_wrapper(
                is_greater,
                base,
                mid,
            );

            // This is imprecise in the case where `size` is odd and the
            // comparison returns Greater: the mid element still gets included
            // by `size` even though it's known to be larger than the element
            // being searched for.
            //
            // This is fine though: we gain more performance by keeping the
            // loop iteration count invariant (and thus predictable) than we
            // lose from considering one additional element.
            size -= half;
        }

        // SAFETY: base is always in [0, size) because base <= mid.
        //@ array_share_get::<T>('a, t, strip_pointer_metadata(self as pointer) as *T, self.len(), base);
        let r = (&mut f,);
        let cmp = unsafe {
            crate::vf_wrappers::call_cmp__VeriFast_wrapper/*@::<'a, T, F, 'a>@*/(
                r,
                crate::vf_wrappers::slice_get_unchecked_usize__VeriFast_wrapper/*@::<T, 'a>@*/(
                    self,
                    base,
                ),
            )
        };
        let c = (&cmp,);
        let e = (&Equal,);
        let is_equal = unsafe { crate::vf_wrappers::ordering_eq__VeriFast_wrapper(c, e) };
        //@ leak <&'static std::cmp::Ordering>.own(t, _);
        if is_equal {
            // SAFETY: same as the `get_unchecked` above.
            unsafe { hint::assert_unchecked(base < self.len()) };
            Ok(base)
        } else {
            let c2 = (&cmp,);
            let l = (&Less,);
            let is_less = unsafe { crate::vf_wrappers::ordering_eq__VeriFast_wrapper(c2, l) };
            //@ leak <&'static std::cmp::Ordering>.own(t, _);
            let result = base + is_less as usize;
            // SAFETY: same as the `get_unchecked` above.
            // Note that this is `<=`, unlike the assume in the `Ok` path.
            unsafe { hint::assert_unchecked(result <= self.len()) };
            Err(result)
        }
    }

    /// Binary searches this slice with a key extraction function.
    ///
    /// Assumes that the slice is sorted by the key, for instance with
    /// [`sort_by_key`] using the same key extraction function.
    /// If the slice is not sorted by the key, the returned result is
    /// unspecified and meaningless.
    ///
    /// If the value is found then [`Result::Ok`] is returned, containing the
    /// index of the matching element. If there are multiple matches, then any
    /// one of the matches could be returned. The index is chosen
    /// deterministically, but is subject to change in future versions of Rust.
    /// If the value is not found then [`Result::Err`] is returned, containing
    /// the index where a matching element could be inserted while maintaining
    /// sorted order.
    ///
    /// See also [`binary_search`], [`binary_search_by`], and [`partition_point`].
    ///
    /// [`sort_by_key`]: slice::sort_by_key
    /// [`binary_search`]: slice::binary_search
    /// [`binary_search_by`]: slice::binary_search_by
    /// [`partition_point`]: slice::partition_point
    ///
    /// # Examples
    ///
    /// Looks up a series of four elements in a slice of pairs sorted by
    /// their second elements. The first is found, with a uniquely
    /// determined position; the second and third are not found; the
    /// fourth could match any position in `[1, 4]`.
    ///
    /// ```
    /// let s = [(0, 0), (2, 1), (4, 1), (5, 1), (3, 1),
    ///          (1, 2), (2, 3), (4, 5), (5, 8), (3, 13),
    ///          (1, 21), (2, 34), (4, 55)];
    ///
    /// assert_eq!(s.binary_search_by_key(&13, |&(a, b)| b),  Ok(9));
    /// assert_eq!(s.binary_search_by_key(&4, |&(a, b)| b),   Err(7));
    /// assert_eq!(s.binary_search_by_key(&100, |&(a, b)| b), Err(13));
    /// let r = s.binary_search_by_key(&1, |&(a, b)| b);
    /// assert!(match r { Ok(1..=4) => true, _ => false, });
    /// ```
    // Lint rustdoc::broken_intra_doc_links is allowed as `slice::sort_by_key` is
    // in crate `alloc`, and as such doesn't exists yet when building `core`: #74481.
    // This breaks links when slice is displayed in core, but changing it to use relative links
    // would break when the item is re-exported. So allow the core links to be broken for now.
    #[allow(rustdoc::broken_intra_doc_links)]
    #[rustc_const_unstable(feature = "const_binary_search", issue = "159532")]
    #[stable(feature = "slice_binary_search_by_key", since = "1.10.0")]
    #[inline]
    pub const fn binary_search_by_key<'a, B, F>(&'a self, b: &B, mut f: F) -> Result<usize, usize>
    where
        F: [const] FnMut(&'a T) -> B + [const] Destruct,
        B: [const] Ord + [const] Destruct,
    {
        self.binary_search_by(const |k| f(k).cmp(b))
    }

    /// Sorts the slice in ascending order **without** preserving the initial order of equal elements.
    ///
    /// This sort is unstable (i.e., may reorder equal elements), in-place (i.e., does not
    /// allocate), and *O*(*n* \* log(*n*)) worst-case.
    ///
    /// If the implementation of [`Ord`] for `T` does not implement a [total order], the function
    /// may panic; even if the function exits normally, the resulting order of elements in the slice
    /// is unspecified. See also the note on panicking below.
    ///
    /// For example `|a, b| (a - b).cmp(a)` is a comparison function that is neither transitive nor
    /// reflexive nor total, `a < b < c < a` with `a = 1, b = 2, c = 3`. For more information and
    /// examples see the [`Ord`] documentation.
    ///
    ///
    /// All original elements will remain in the slice and any possible modifications via interior
    /// mutability are observed in the input. Same is true if the implementation of [`Ord`] for `T` panics.
    ///
    /// Sorting types that only implement [`PartialOrd`] such as [`f32`] and [`f64`] require
    /// additional precautions. For example, `f32::NAN != f32::NAN`, which doesn't fulfill the
    /// reflexivity requirement of [`Ord`]. By using an alternative comparison function with
    /// `slice::sort_unstable_by` such as [`f32::total_cmp`] or [`f64::total_cmp`] that defines a
    /// [total order] users can sort slices containing floating-point values. Alternatively, if all
    /// values in the slice are guaranteed to be in a subset for which [`PartialOrd::partial_cmp`]
    /// forms a [total order], it's possible to sort the slice with `sort_unstable_by(|a, b|
    /// a.partial_cmp(b).unwrap())`.
    ///
    /// # Current implementation
    ///
    /// The current implementation is based on [ipnsort] by Lukas Bergdoll and Orson Peters, which
    /// combines the fast average case of quicksort with the fast worst case of heapsort, achieving
    /// linear time on fully sorted and reversed inputs. On inputs with k distinct elements, the
    /// expected time to sort the data is *O*(*n* \* log(*k*)).
    ///
    /// It is typically faster than stable sorting, except in a few special cases, e.g., when the
    /// slice is partially sorted.
    ///
    /// # Panics
    ///
    /// May panic if the implementation of [`Ord`] for `T` does not implement a [total order], or if
    /// the [`Ord`] implementation panics.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut v = [4, -5, 1, -3, 2];
    ///
    /// v.sort_unstable();
    /// assert_eq!(v, [-5, -3, 1, 2, 4]);
    /// ```
    ///
    /// [ipnsort]: https://github.com/Voultapher/sort-research-rs/tree/main/ipnsort
    /// [total order]: https://en.wikipedia.org/wiki/Total_order
    #[stable(feature = "sort_unstable", since = "1.20.0")]
    #[inline]
    pub fn sort_unstable(&mut self)
    where
        T: Ord,
    {
        sort::unstable::sort(self, &mut T::lt);
    }

    /// Sorts the slice in ascending order with a comparison function, **without** preserving the
    /// initial order of equal elements.
    ///
    /// This sort is unstable (i.e., may reorder equal elements), in-place (i.e., does not
    /// allocate), and *O*(*n* \* log(*n*)) worst-case.
    ///
    /// If the comparison function `compare` does not implement a [total order], the function
    /// may panic; even if the function exits normally, the resulting order of elements in the slice
    /// is unspecified. See also the note on panicking below.
    ///
    /// For example `|a, b| (a - b).cmp(a)` is a comparison function that is neither transitive nor
    /// reflexive nor total, `a < b < c < a` with `a = 1, b = 2, c = 3`. For more information and
    /// examples see the [`Ord`] documentation.
    ///
    /// All original elements will remain in the slice and any possible modifications via interior
    /// mutability are observed in the input. Same is true if `compare` panics.
    ///
    /// # Current implementation
    ///
    /// The current implementation is based on [ipnsort] by Lukas Bergdoll and Orson Peters, which
    /// combines the fast average case of quicksort with the fast worst case of heapsort, achieving
    /// linear time on fully sorted and reversed inputs. On inputs with k distinct elements, the
    /// expected time to sort the data is *O*(*n* \* log(*k*)).
    ///
    /// It is typically faster than stable sorting, except in a few special cases, e.g., when the
    /// slice is partially sorted.
    ///
    /// # Panics
    ///
    /// May panic if the `compare` does not implement a [total order], or if
    /// the `compare` itself panics.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut v = [4, -5, 1, -3, 2];
    /// v.sort_unstable_by(|a, b| a.cmp(b));
    /// assert_eq!(v, [-5, -3, 1, 2, 4]);
    ///
    /// // reverse sorting
    /// v.sort_unstable_by(|a, b| b.cmp(a));
    /// assert_eq!(v, [4, 2, 1, -3, -5]);
    /// ```
    ///
    /// [ipnsort]: https://github.com/Voultapher/sort-research-rs/tree/main/ipnsort
    /// [total order]: https://en.wikipedia.org/wiki/Total_order
    #[stable(feature = "sort_unstable", since = "1.20.0")]
    #[inline]
    pub fn sort_unstable_by<F>(&mut self, mut compare: F)
    where
        F: FnMut(&T, &T) -> Ordering,
    {
        sort::unstable::sort(self, &mut |a, b| compare(a, b) == Ordering::Less);
    }

    /// Sorts the slice in ascending order with a key extraction function, **without** preserving
    /// the initial order of equal elements.
    ///
    /// This sort is unstable (i.e., may reorder equal elements), in-place (i.e., does not
    /// allocate), and *O*(*n* \* log(*n*)) worst-case.
    ///
    /// If the implementation of [`Ord`] for `K` does not implement a [total order], the function
    /// may panic; even if the function exits normally, the resulting order of elements in the slice
    /// is unspecified. See also the note on panicking below.
    ///
    /// For example `|a, b| (a - b).cmp(a)` is a comparison function that is neither transitive nor
    /// reflexive nor total, `a < b < c < a` with `a = 1, b = 2, c = 3`. For more information and
    /// examples see the [`Ord`] documentation.
    ///
    /// All original elements will remain in the slice and any possible modifications via interior
    /// mutability are observed in the input. Same is true if the implementation of [`Ord`] for `K` panics.
    ///
    /// # Current implementation
    ///
    /// The current implementation is based on [ipnsort] by Lukas Bergdoll and Orson Peters, which
    /// combines the fast average case of quicksort with the fast worst case of heapsort, achieving
    /// linear time on fully sorted and reversed inputs. On inputs with k distinct elements, the
    /// expected time to sort the data is *O*(*n* \* log(*k*)).
    ///
    /// It is typically faster than stable sorting, except in a few special cases, e.g., when the
    /// slice is partially sorted.
    ///
    /// # Panics
    ///
    /// May panic if the implementation of [`Ord`] for `K` does not implement a [total order], or if
    /// the [`Ord`] implementation panics.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut v = [4i32, -5, 1, -3, 2];
    ///
    /// v.sort_unstable_by_key(|k| k.abs());
    /// assert_eq!(v, [1, 2, -3, 4, -5]);
    /// ```
    ///
    /// [ipnsort]: https://github.com/Voultapher/sort-research-rs/tree/main/ipnsort
    /// [total order]: https://en.wikipedia.org/wiki/Total_order
    #[stable(feature = "sort_unstable", since = "1.20.0")]
    #[inline]
    pub fn sort_unstable_by_key<K, F>(&mut self, mut f: F)
    where
        F: FnMut(&T) -> K,
        K: Ord,
    {
        sort::unstable::sort(self, &mut |a, b| f(a).lt(&f(b)));
    }

    /// Partially sorts the slice in ascending order **without** preserving the initial order of equal elements.
    ///
    /// Upon completion, for the specified range `start..end`, it's guaranteed that:
    ///
    /// 1. Every element in `self[..start]` is smaller than or equal to
    /// 2. Every element in `self[start..end]`, which is sorted, and smaller than or equal to
    /// 3. Every element in `self[end..]`.
    ///
    /// This partial sort is unstable, meaning it may reorder equal elements in the specified range.
    /// It may reorder elements outside the specified range as well, but the guarantees above still hold.
    ///
    /// This partial sort is in-place (i.e., does not allocate), and *O*(*n* + *k* \* log(*k*)) worst-case,
    /// where *n* is the length of the slice and *k* is the length of the specified range.
    ///
    /// See the documentation of [`sort_unstable`] for implementation notes.
    ///
    /// # Panics
    ///
    /// May panic if the implementation of [`Ord`] for `T` does not implement a total order, or if
    /// the [`Ord`] implementation panics, or if the specified range is out of bounds.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(slice_partial_sort_unstable)]
    ///
    /// let mut v = [4, -5, 1, -3, 2];
    ///
    /// // empty range at the beginning, nothing changed
    /// v.partial_sort_unstable(0..0);
    /// assert_eq!(v, [4, -5, 1, -3, 2]);
    ///
    /// // empty range in the middle, partitioning the slice
    /// v.partial_sort_unstable(2..2);
    /// for i in 0..2 {
    ///    assert!(v[i] <= v[2]);
    /// }
    /// for i in 3..v.len() {
    ///   assert!(v[2] <= v[i]);
    /// }
    ///
    /// // single element range, same as select_nth_unstable
    /// v.partial_sort_unstable(2..3);
    /// for i in 0..2 {
    ///    assert!(v[i] <= v[2]);
    /// }
    /// for i in 3..v.len() {
    ///   assert!(v[2] <= v[i]);
    /// }
    ///
    /// // partial sort a subrange
    /// v.partial_sort_unstable(1..4);
    /// assert_eq!(&v[1..4], [-3, 1, 2]);
    ///
    /// // partial sort the whole range, same as sort_unstable
    /// v.partial_sort_unstable(..);
    /// assert_eq!(v, [-5, -3, 1, 2, 4]);
    /// ```
    ///
    /// [`sort_unstable`]: slice::sort_unstable
    #[unstable(feature = "slice_partial_sort_unstable", issue = "149046")]
    #[inline]
    pub fn partial_sort_unstable<R>(&mut self, range: R)
    where
        T: Ord,
        R: RangeBounds<usize>,
    {
        sort::unstable::partial_sort(self, range, T::lt);
    }

    /// Partially sorts the slice in ascending order with a comparison function, **without**
    /// preserving the initial order of equal elements.
    ///
    /// Upon completion, for the specified range `start..end`, it's guaranteed that:
    ///
    /// 1. Every element in `self[..start]` is smaller than or equal to
    /// 2. Every element in `self[start..end]`, which is sorted, and smaller than or equal to
    /// 3. Every element in `self[end..]`.
    ///
    /// This partial sort is unstable, meaning it may reorder equal elements in the specified range.
    /// It may reorder elements outside the specified range as well, but the guarantees above still hold.
    ///
    /// This partial sort is in-place (i.e., does not allocate), and *O*(*n* + *k* \* log(*k*)) worst-case,
    /// where *n* is the length of the slice and *k* is the length of the specified range.
    ///
    /// See the documentation of [`sort_unstable_by`] for implementation notes.
    ///
    /// # Panics
    ///
    /// May panic if the `compare` does not implement a total order, or if
    /// the `compare` itself panics, or if the specified range is out of bounds.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(slice_partial_sort_unstable)]
    ///
    /// let mut v = [4, -5, 1, -3, 2];
    ///
    /// // empty range at the beginning, nothing changed
    /// v.partial_sort_unstable_by(0..0, |a, b| b.cmp(a));
    /// assert_eq!(v, [4, -5, 1, -3, 2]);
    ///
    /// // empty range in the middle, partitioning the slice
    /// v.partial_sort_unstable_by(2..2, |a, b| b.cmp(a));
    /// for i in 0..2 {
    ///    assert!(v[i] >= v[2]);
    /// }
    /// for i in 3..v.len() {
    ///   assert!(v[2] >= v[i]);
    /// }
    ///
    /// // single element range, same as select_nth_unstable
    /// v.partial_sort_unstable_by(2..3, |a, b| b.cmp(a));
    /// for i in 0..2 {
    ///    assert!(v[i] >= v[2]);
    /// }
    /// for i in 3..v.len() {
    ///   assert!(v[2] >= v[i]);
    /// }
    ///
    /// // partial sort a subrange
    /// v.partial_sort_unstable_by(1..4, |a, b| b.cmp(a));
    /// assert_eq!(&v[1..4], [2, 1, -3]);
    ///
    /// // partial sort the whole range, same as sort_unstable
    /// v.partial_sort_unstable_by(.., |a, b| b.cmp(a));
    /// assert_eq!(v, [4, 2, 1, -3, -5]);
    /// ```
    ///
    /// [`sort_unstable_by`]: slice::sort_unstable_by
    #[unstable(feature = "slice_partial_sort_unstable", issue = "149046")]
    #[inline]
    pub fn partial_sort_unstable_by<F, R>(&mut self, range: R, mut compare: F)
    where
        F: FnMut(&T, &T) -> Ordering,
        R: RangeBounds<usize>,
    {
        sort::unstable::partial_sort(self, range, |a, b| compare(a, b) == Less);
    }

    /// Partially sorts the slice in ascending order with a key extraction function, **without**
    /// preserving the initial order of equal elements.
    ///
    /// Upon completion, for the specified range `start..end`, it's guaranteed that:
    ///
    /// 1. Every element in `self[..start]` is smaller than or equal to
    /// 2. Every element in `self[start..end]`, which is sorted, and smaller than or equal to
    /// 3. Every element in `self[end..]`.
    ///
    /// This partial sort is unstable, meaning it may reorder equal elements in the specified range.
    /// It may reorder elements outside the specified range as well, but the guarantees above still hold.
    ///
    /// This partial sort is in-place (i.e., does not allocate), and *O*(*n* + *k* \* log(*k*)) worst-case,
    /// where *n* is the length of the slice and *k* is the length of the specified range.
    ///
    /// See the documentation of [`sort_unstable_by_key`] for implementation notes.
    ///
    /// # Panics
    ///
    /// May panic if the implementation of [`Ord`] for `K` does not implement a total order, or if
    /// the [`Ord`] implementation panics, or if the specified range is out of bounds.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(slice_partial_sort_unstable)]
    ///
    /// let mut v = [4i32, -5, 1, -3, 2];
    ///
    /// // empty range at the beginning, nothing changed
    /// v.partial_sort_unstable_by_key(0..0, |k| k.abs());
    /// assert_eq!(v, [4, -5, 1, -3, 2]);
    ///
    /// // empty range in the middle, partitioning the slice
    /// v.partial_sort_unstable_by_key(2..2, |k| k.abs());
    /// for i in 0..2 {
    ///    assert!(v[i].abs() <= v[2].abs());
    /// }
    /// for i in 3..v.len() {
    ///   assert!(v[2].abs() <= v[i].abs());
    /// }
    ///
    /// // single element range, same as select_nth_unstable
    /// v.partial_sort_unstable_by_key(2..3, |k| k.abs());
    /// for i in 0..2 {
    ///    assert!(v[i].abs() <= v[2].abs());
    /// }
    /// for i in 3..v.len() {
    ///   assert!(v[2].abs() <= v[i].abs());
    /// }
    ///
    /// // partial sort a subrange
    /// v.partial_sort_unstable_by_key(1..4, |k| k.abs());
    /// assert_eq!(&v[1..4], [2, -3, 4]);
    ///
    /// // partial sort the whole range, same as sort_unstable
    /// v.partial_sort_unstable_by_key(.., |k| k.abs());
    /// assert_eq!(v, [1, 2, -3, 4, -5]);
    /// ```
    ///
    /// [`sort_unstable_by_key`]: slice::sort_unstable_by_key
    #[unstable(feature = "slice_partial_sort_unstable", issue = "149046")]
    #[inline]
    pub fn partial_sort_unstable_by_key<K, F, R>(&mut self, range: R, mut f: F)
    where
        F: FnMut(&T) -> K,
        K: Ord,
        R: RangeBounds<usize>,
    {
        sort::unstable::partial_sort(self, range, |a, b| f(a).lt(&f(b)));
    }

    /// Reorders the slice such that the element at `index` is at a sort-order position. All
    /// elements before `index` will be `<=` to this value, and all elements after will be `>=` to
    /// it.
    ///
    /// This reordering is unstable (i.e. any element that compares equal to the nth element may end
    /// up at that position), in-place (i.e.  does not allocate), and runs in *O*(*n*) time. This
    /// function is also known as "kth element" in other libraries.
    ///
    /// Returns a triple that partitions the reordered slice:
    ///
    /// * The unsorted subslice before `index`, whose elements all satisfy `x <= self[index]`.
    ///
    /// * The element at `index`.
    ///
    /// * The unsorted subslice after `index`, whose elements all satisfy `x >= self[index]`.
    ///
    /// # Current implementation
    ///
    /// The current algorithm is an introselect implementation based on [ipnsort] by Lukas Bergdoll
    /// and Orson Peters, which is also the basis for [`sort_unstable`]. The fallback algorithm is
    /// Median of Medians using Tukey's Ninther for pivot selection, which guarantees linear runtime
    /// for all inputs.
    ///
    /// [`sort_unstable`]: slice::sort_unstable
    ///
    /// # Panics
    ///
    /// Panics when `index >= len()`, and so always panics on empty slices.
    ///
    /// May panic if the implementation of [`Ord`] for `T` does not implement a [total order].
    ///
    /// # Examples
    ///
    /// ```
    /// let mut v = [-5i32, 4, 2, -3, 1];
    ///
    /// // Find the items `<=` to the median, the median itself, and the items `>=` to it.
    /// let (lesser, median, greater) = v.select_nth_unstable(2);
    ///
    /// assert!(lesser == [-3, -5] || lesser == [-5, -3]);
    /// assert_eq!(median, &mut 1);
    /// assert!(greater == [4, 2] || greater == [2, 4]);
    ///
    /// // We are only guaranteed the slice will be one of the following, based on the way we sort
    /// // about the specified index.
    /// assert!(v == [-3, -5, 1, 2, 4] ||
    ///         v == [-5, -3, 1, 2, 4] ||
    ///         v == [-3, -5, 1, 4, 2] ||
    ///         v == [-5, -3, 1, 4, 2]);
    /// ```
    ///
    /// [ipnsort]: https://github.com/Voultapher/sort-research-rs/tree/main/ipnsort
    /// [total order]: https://en.wikipedia.org/wiki/Total_order
    #[stable(feature = "slice_select_nth_unstable", since = "1.49.0")]
    #[inline]
    pub fn select_nth_unstable(&mut self, index: usize) -> (&mut [T], &mut T, &mut [T])
    where
        T: Ord,
    {
        sort::select::partition_at_index(self, index, T::lt)
    }

    /// Reorders the slice with a comparator function such that the element at `index` is at a
    /// sort-order position. All elements before `index` will be `<=` to this value, and all
    /// elements after will be `>=` to it, according to the comparator function.
    ///
    /// This reordering is unstable (i.e. any element that compares equal to the nth element may end
    /// up at that position), in-place (i.e.  does not allocate), and runs in *O*(*n*) time. This
    /// function is also known as "kth element" in other libraries.
    ///
    /// Returns a triple partitioning the reordered slice:
    ///
    /// * The unsorted subslice before `index`, whose elements all satisfy
    ///   `compare(x, self[index]).is_le()`.
    ///
    /// * The element at `index`.
    ///
    /// * The unsorted subslice after `index`, whose elements all satisfy
    ///   `compare(x, self[index]).is_ge()`.
    ///
    /// # Current implementation
    ///
    /// The current algorithm is an introselect implementation based on [ipnsort] by Lukas Bergdoll
    /// and Orson Peters, which is also the basis for [`sort_unstable`]. The fallback algorithm is
    /// Median of Medians using Tukey's Ninther for pivot selection, which guarantees linear runtime
    /// for all inputs.
    ///
    /// [`sort_unstable`]: slice::sort_unstable
    ///
    /// # Panics
    ///
    /// Panics when `index >= len()`, and so always panics on empty slices.
    ///
    /// May panic if `compare` does not implement a [total order].
    ///
    /// # Examples
    ///
    /// ```
    /// let mut v = [-5i32, 4, 2, -3, 1];
    ///
    /// // Find the items `>=` to the median, the median itself, and the items `<=` to it, by using
    /// // a reversed comparator.
    /// let (before, median, after) = v.select_nth_unstable_by(2, |a, b| b.cmp(a));
    ///
    /// assert!(before == [4, 2] || before == [2, 4]);
    /// assert_eq!(median, &mut 1);
    /// assert!(after == [-3, -5] || after == [-5, -3]);
    ///
    /// // We are only guaranteed the slice will be one of the following, based on the way we sort
    /// // about the specified index.
    /// assert!(v == [2, 4, 1, -5, -3] ||
    ///         v == [2, 4, 1, -3, -5] ||
    ///         v == [4, 2, 1, -5, -3] ||
    ///         v == [4, 2, 1, -3, -5]);
    /// ```
    ///
    /// [ipnsort]: https://github.com/Voultapher/sort-research-rs/tree/main/ipnsort
    /// [total order]: https://en.wikipedia.org/wiki/Total_order
    #[stable(feature = "slice_select_nth_unstable", since = "1.49.0")]
    #[inline]
    pub fn select_nth_unstable_by<F>(
        &mut self,
        index: usize,
        mut compare: F,
    ) -> (&mut [T], &mut T, &mut [T])
    where
        F: FnMut(&T, &T) -> Ordering,
    {
        sort::select::partition_at_index(self, index, |a: &T, b: &T| compare(a, b) == Less)
    }

    /// Reorders the slice with a key extraction function such that the element at `index` is at a
    /// sort-order position. All elements before `index` will have keys `<=` to the key at `index`,
    /// and all elements after will have keys `>=` to it.
    ///
    /// This reordering is unstable (i.e. any element that compares equal to the nth element may end
    /// up at that position), in-place (i.e.  does not allocate), and runs in *O*(*n*) time. This
    /// function is also known as "kth element" in other libraries.
    ///
    /// Returns a triple partitioning the reordered slice:
    ///
    /// * The unsorted subslice before `index`, whose elements all satisfy `f(x) <= f(self[index])`.
    ///
    /// * The element at `index`.
    ///
    /// * The unsorted subslice after `index`, whose elements all satisfy `f(x) >= f(self[index])`.
    ///
    /// # Current implementation
    ///
    /// The current algorithm is an introselect implementation based on [ipnsort] by Lukas Bergdoll
    /// and Orson Peters, which is also the basis for [`sort_unstable`]. The fallback algorithm is
    /// Median of Medians using Tukey's Ninther for pivot selection, which guarantees linear runtime
    /// for all inputs.
    ///
    /// [`sort_unstable`]: slice::sort_unstable
    ///
    /// # Panics
    ///
    /// Panics when `index >= len()`, meaning it always panics on empty slices.
    ///
    /// May panic if `K: Ord` does not implement a total order.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut v = [-5i32, 4, 1, -3, 2];
    ///
    /// // Find the items `<=` to the absolute median, the absolute median itself, and the items
    /// // `>=` to it.
    /// let (lesser, median, greater) = v.select_nth_unstable_by_key(2, |a| a.abs());
    ///
    /// assert!(lesser == [1, 2] || lesser == [2, 1]);
    /// assert_eq!(median, &mut -3);
    /// assert!(greater == [4, -5] || greater == [-5, 4]);
    ///
    /// // We are only guaranteed the slice will be one of the following, based on the way we sort
    /// // about the specified index.
    /// assert!(v == [1, 2, -3, 4, -5] ||
    ///         v == [1, 2, -3, -5, 4] ||
    ///         v == [2, 1, -3, 4, -5] ||
    ///         v == [2, 1, -3, -5, 4]);
    /// ```
    ///
    /// [ipnsort]: https://github.com/Voultapher/sort-research-rs/tree/main/ipnsort
    /// [total order]: https://en.wikipedia.org/wiki/Total_order
    #[stable(feature = "slice_select_nth_unstable", since = "1.49.0")]
    #[inline]
    pub fn select_nth_unstable_by_key<K, F>(
        &mut self,
        index: usize,
        mut f: F,
    ) -> (&mut [T], &mut T, &mut [T])
    where
        F: FnMut(&T) -> K,
        K: Ord,
    {
        sort::select::partition_at_index(self, index, |a: &T, b: &T| f(a).lt(&f(b)))
    }

    /// Moves all consecutive repeated elements to the end of the slice according to the
    /// [`PartialEq`] trait implementation.
    ///
    /// Returns two slices. The first contains no consecutive repeated elements.
    /// The second contains all the duplicates in no specified order.
    ///
    /// If the slice is sorted, the first returned slice contains no duplicates.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(slice_partition_dedup)]
    ///
    /// let mut slice = [1, 2, 2, 3, 3, 2, 1, 1];
    ///
    /// let (dedup, duplicates) = slice.partition_dedup();
    ///
    /// assert_eq!(dedup, [1, 2, 3, 2, 1]);
    /// assert_eq!(duplicates, [2, 3, 1]);
    /// ```
    #[unstable(feature = "slice_partition_dedup", issue = "54279")]
    #[inline]
    pub fn partition_dedup(&mut self) -> (&mut [T], &mut [T])
    where
        T: PartialEq,
    {
        self.partition_dedup_by(|a, b| a == b)
    }

    /// Moves all but the first of consecutive elements to the end of the slice that are
    /// "equal" according to the given predicate function.
    ///
    /// Returns two slices. The first contains no consecutive repeated elements.
    /// The second contains all the duplicates in no specified order.
    ///
    /// The predicate `same_bucket(x, p)` is passed references to two elements from
    /// the slice and must determine if the elements compare equal. The element `p` occurs
    /// *before* `x` in the slice (`[.., p, .., x, ..]`), so `same_bucket(x, p)`
    /// is receiving them in reversed order.
    ///
    /// If the slice is sorted, the first returned slice contains no duplicates. For more
    /// complicated predicates however, the order (ascending vs. descending) can matter.
    ///
    /// Both references passed to `same_bucket` are mutable.
    /// This allows merged elements in the first slice by mutating `p` and returning `true`.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(slice_partition_dedup)]
    ///
    /// let mut slice = ["foo", "Foo", "BAZ", "Bar", "bar", "baz", "BAZ"];
    ///
    /// let (dedup, duplicates) = slice.partition_dedup_by(|x, p| x.eq_ignore_ascii_case(p));
    ///
    /// assert_eq!(dedup, ["foo", "BAZ", "Bar", "baz"]);
    /// assert_eq!(duplicates, ["bar", "Foo", "BAZ"]);
    /// ```
    #[unstable(feature = "slice_partition_dedup", issue = "54279")]
    #[inline]
    #[cfg_attr(rapx, rapx::verify)]
    pub fn partition_dedup_by<F>(&mut self, mut same_bucket: F) -> (&mut [T], &mut [T])
    where
        F: FnMut(&mut T, &mut T) -> bool,
    {
        // Although we have a mutable reference to `self`, we cannot make
        // *arbitrary* changes. The `same_bucket` calls could panic, so we
        // must ensure that the slice is in a valid state at all times.
        //
        // The way that we handle this is by using swaps; we iterate
        // over all the elements, swapping as we go so that at the end
        // the elements we wish to keep are in the front, and those we
        // wish to reject are at the back. We can then split the slice.
        // This operation is still `O(n)`.
        //
        // Example: We start in this state, where `r` represents "next
        // read" and `w` represents "next_write".
        //
        //           r
        //     +---+---+---+---+---+---+
        //     | 0 | 1 | 1 | 2 | 3 | 3 |
        //     +---+---+---+---+---+---+
        //           w
        //
        // Comparing self[r] against self[w-1], this is not a duplicate, so
        // we swap self[r] and self[w] (no effect as r==w) and then increment both
        // r and w, leaving us with:
        //
        //               r
        //     +---+---+---+---+---+---+
        //     | 0 | 1 | 1 | 2 | 3 | 3 |
        //     +---+---+---+---+---+---+
        //               w
        //
        // Comparing self[r] against self[w-1], this value is a duplicate,
        // so we increment `r` but leave everything else unchanged:
        //
        //                   r
        //     +---+---+---+---+---+---+
        //     | 0 | 1 | 1 | 2 | 3 | 3 |
        //     +---+---+---+---+---+---+
        //               w
        //
        // Comparing self[r] against self[w-1], this is not a duplicate,
        // so swap self[r] and self[w] and advance r and w:
        //
        //                       r
        //     +---+---+---+---+---+---+
        //     | 0 | 1 | 2 | 1 | 3 | 3 |
        //     +---+---+---+---+---+---+
        //                   w
        //
        // Not a duplicate, repeat:
        //
        //                           r
        //     +---+---+---+---+---+---+
        //     | 0 | 1 | 2 | 3 | 1 | 3 |
        //     +---+---+---+---+---+---+
        //                       w
        //
        // Duplicate, advance r. End of slice. Split at w.

        let len = self.len();
        if len <= 1 {
            return (self, &mut []);
        }

        let ptr = self.as_mut_ptr();
        let mut next_read: usize = 1;
        let mut next_write: usize = 1;

        // SAFETY: the `while` condition guarantees `next_read` and `next_write`
        // are less than `len`, thus are inside `self`. `prev_ptr_write` points to
        // one element before `ptr_write`, but `next_write` starts at 1, so
        // `prev_ptr_write` is never less than 0 and is inside the slice.
        // This fulfills the requirements for dereferencing `ptr_read`, `prev_ptr_write`
        // and `ptr_write`, and for using `ptr.add(next_read)`, `ptr.add(next_write - 1)`
        // and `prev_ptr_write.offset(1)`.
        //
        // `next_write` is also incremented at most once per loop at most meaning
        // no element is skipped when it may need to be swapped.
        //
        // `ptr_read` and `prev_ptr_write` never point to the same element. This
        // is required for `&mut *ptr_read`, `&mut *prev_ptr_write` to be safe.
        // The explanation is simply that `next_read >= next_write` is always true,
        // thus `next_read > next_write - 1` is too.
        unsafe {
            // Avoid bounds checks by using raw pointers.
            #[cfg_attr(
                kani,
                kani::loop_modifies(
                    ptr::slice_from_raw_parts_mut(ptr, len),
                    &next_read,
                    &next_write,
                    &same_bucket
                )
            )]
            #[safety::loop_invariant(
                1 <= next_write
                    && next_write <= next_read
                    && next_read <= len
                    && next_read - 1 == prev({
                        let prev_read;
                        if next_read > 0 { prev_read = next_read; } else { prev_read = 0; }
                        prev_read
                    })
            )]
            while next_read < len {
                let ptr_read = ptr.add(next_read);
                let prev_ptr_write = ptr.add(next_write - 1);
                if !same_bucket(&mut *ptr_read, &mut *prev_ptr_write) {
                    if next_read != next_write {
                        let ptr_write = prev_ptr_write.add(1);
                        mem::swap(&mut *ptr_read, &mut *ptr_write);
                    }
                    next_write += 1;
                }
                next_read += 1;
            }
        }

        self.split_at_mut(next_write)
    }

    /// Moves all but the first of consecutive elements to the end of the slice that resolve
    /// to the same key.
    ///
    /// Returns two slices. The first contains no consecutive repeated elements.
    /// The second contains all the duplicates in no specified order.
    ///
    /// If the slice is sorted, the first returned slice contains no duplicates.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(slice_partition_dedup)]
    ///
    /// let mut slice = [10, 20, 21, 30, 30, 20, 11, 13];
    ///
    /// let (dedup, duplicates) = slice.partition_dedup_by_key(|i| *i / 10);
    ///
    /// assert_eq!(dedup, [10, 20, 30, 20, 11]);
    /// assert_eq!(duplicates, [21, 30, 13]);
    /// ```
    #[unstable(feature = "slice_partition_dedup", issue = "54279")]
    #[inline]
    pub fn partition_dedup_by_key<K, F>(&mut self, mut key: F) -> (&mut [T], &mut [T])
    where
        F: FnMut(&mut T) -> K,
        K: PartialEq,
    {
        self.partition_dedup_by(|a, b| key(a) == key(b))
    }

    /// Rotates the slice in-place such that the first `mid` elements of the
    /// slice move to the end while the last `self.len() - mid` elements move to
    /// the front.
    ///
    /// After calling `rotate_left`, the element previously at index `mid` will
    /// become the first element in the slice.
    ///
    /// # Panics
    ///
    /// This function will panic if `mid` is greater than the length of the
    /// slice. Note that `mid == self.len()` does _not_ panic and is a no-op
    /// rotation.
    ///
    /// # Complexity
    ///
    /// Takes linear (in `self.len()`) time.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut a = ['a', 'b', 'c', 'd', 'e', 'f'];
    /// a.rotate_left(2);
    /// assert_eq!(a, ['c', 'd', 'e', 'f', 'a', 'b']);
    /// ```
    ///
    /// Rotating a subslice:
    ///
    /// ```
    /// let mut a = ['a', 'b', 'c', 'd', 'e', 'f'];
    /// a[1..5].rotate_left(1);
    /// assert_eq!(a, ['a', 'c', 'd', 'e', 'b', 'f']);
    /// ```
    #[stable(feature = "slice_rotate", since = "1.26.0")]
    #[rustc_const_stable(feature = "const_slice_rotate", since = "1.92.0")]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn rotate_left(&mut self, mid: usize)
    /*@
    req thread_token(?t) &*&
        (strip_pointer_metadata(self as pointer) as *T)[..self.len()] |-> ?vs &*&
        foreach(vs, own::<T>(t));
    @*/
    /*@
    ens thread_token(t) &*&
        (strip_pointer_metadata(self as pointer) as *T)[..self.len()] |-> ?vs1 &*&
        foreach(vs1, own::<T>(t));
    @*/
    /*@
    on_unwind_ens thread_token(t) &*&
        (strip_pointer_metadata(self as pointer) as *T)[..self.len()] |-> ?vs1 &*&
        foreach(vs1, own::<T>(t));
    @*/
    //@ safety_proof { call(); }
    {
        assert!(mid <= self.len());
        let k = self.len() - mid;
        let p = self.as_mut_ptr();
        //@ array_split(p, mid);
        //@ array_inv::<T>();
        //@ array_join(p);
        //@ close exists::<pred(T)>(own::<T>(t));

        // SAFETY: The range `[p.add(mid) - mid, p.add(mid) + k)` is trivially
        // valid for reading and writing, as required by `ptr_rotate`.
        unsafe {
            crate::vf_wrappers::ptr_rotate__VeriFast_wrapper(mid, p.add(mid), k);
        }
    }

    /// Rotates the slice in-place such that the first `self.len() - k`
    /// elements of the slice move to the end while the last `k` elements move
    /// to the front.
    ///
    /// After calling `rotate_right`, the element previously at index
    /// `self.len() - k` will become the first element in the slice.
    ///
    /// # Panics
    ///
    /// This function will panic if `k` is greater than the length of the
    /// slice. Note that `k == self.len()` does _not_ panic and is a no-op
    /// rotation.
    ///
    /// # Complexity
    ///
    /// Takes linear (in `self.len()`) time.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut a = ['a', 'b', 'c', 'd', 'e', 'f'];
    /// a.rotate_right(2);
    /// assert_eq!(a, ['e', 'f', 'a', 'b', 'c', 'd']);
    /// ```
    ///
    /// Rotating a subslice:
    ///
    /// ```
    /// let mut a = ['a', 'b', 'c', 'd', 'e', 'f'];
    /// a[1..5].rotate_right(1);
    /// assert_eq!(a, ['a', 'e', 'b', 'c', 'd', 'f']);
    /// ```
    #[stable(feature = "slice_rotate", since = "1.26.0")]
    #[rustc_const_stable(feature = "const_slice_rotate", since = "1.92.0")]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn rotate_right(&mut self, k: usize)
    /*@
    req thread_token(?t) &*&
        (strip_pointer_metadata(self as pointer) as *T)[..self.len()] |-> ?vs &*&
        foreach(vs, own::<T>(t));
    @*/
    /*@
    ens thread_token(t) &*&
        (strip_pointer_metadata(self as pointer) as *T)[..self.len()] |-> ?vs1 &*&
        foreach(vs1, own::<T>(t));
    @*/
    /*@
    on_unwind_ens thread_token(t) &*&
        (strip_pointer_metadata(self as pointer) as *T)[..self.len()] |-> ?vs1 &*&
        foreach(vs1, own::<T>(t));
    @*/
    //@ safety_proof { call(); }
    {
        assert!(k <= self.len());
        let mid = self.len() - k;
        let p = self.as_mut_ptr();
        //@ array_split(p, mid);
        //@ array_inv::<T>();
        //@ array_join(p);
        //@ close exists::<pred(T)>(own::<T>(t));

        // SAFETY: The range `[p.add(mid) - mid, p.add(mid) + k)` is trivially
        // valid for reading and writing, as required by `ptr_rotate`.
        unsafe {
            crate::vf_wrappers::ptr_rotate__VeriFast_wrapper(mid, p.add(mid), k);
        }
    }

    /// Moves the elements of this slice `N` places to the left, returning the ones
    /// that "fall off" the front, and putting `inserted` at the end.
    ///
    /// Equivalently, you can think of concatenating `self` and `inserted` into one
    /// long sequence, then returning the left-most `N` items and the rest into `self`:
    ///
    /// ```text
    ///           self (before)    inserted
    ///           vvvvvvvvvvvvvvv  vvv
    ///           [1, 2, 3, 4, 5]  [9]
    ///        ↙   ↙  ↙  ↙  ↙   ↙
    ///      [1]  [2, 3, 4, 5, 9]
    ///      ^^^  ^^^^^^^^^^^^^^^
    /// returned  self (after)
    /// ```
    ///
    /// See also [`Self::shift_right`] and compare [`Self::rotate_left`].
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(slice_shift)]
    ///
    /// // Same as the diagram above
    /// let mut a = [1, 2, 3, 4, 5];
    /// let inserted = [9];
    /// let returned = a.shift_left(inserted);
    /// assert_eq!(returned, [1]);
    /// assert_eq!(a, [2, 3, 4, 5, 9]);
    ///
    /// // You can shift multiple items at a time
    /// let mut a = *b"Hello world";
    /// assert_eq!(a.shift_left(*b" peace"), *b"Hello ");
    /// assert_eq!(a, *b"world peace");
    ///
    /// // The name comes from this operation's similarity to bitshifts
    /// let mut a: u8 = 0b10010110;
    /// a <<= 3;
    /// assert_eq!(a, 0b10110000_u8);
    /// let mut a: [_; 8] = [1, 0, 0, 1, 0, 1, 1, 0];
    /// a.shift_left([0; 3]);
    /// assert_eq!(a, [1, 0, 1, 1, 0, 0, 0, 0]);
    ///
    /// // Remember you can sub-slice to affect less that the whole slice.
    /// // For example, this is similar to `.remove(1)` + `.insert(4, 'Z')`
    /// let mut a = ['a', 'b', 'c', 'd', 'e', 'f'];
    /// assert_eq!(a[1..=4].shift_left(['Z']), ['b']);
    /// assert_eq!(a, ['a', 'c', 'd', 'e', 'Z', 'f']);
    ///
    /// // If the size matches it's equivalent to `mem::replace`
    /// let mut a = [1, 2, 3];
    /// assert_eq!(a.shift_left([7, 8, 9]), [1, 2, 3]);
    /// assert_eq!(a, [7, 8, 9]);
    ///
    /// // Some of the "inserted" elements end up returned if the slice is too short
    /// let mut a = [];
    /// assert_eq!(a.shift_left([1, 2, 3]), [1, 2, 3]);
    /// let mut a = [9];
    /// assert_eq!(a.shift_left([1, 2, 3]), [9, 1, 2]);
    /// assert_eq!(a, [3]);
    /// ```
    #[unstable(feature = "slice_shift", issue = "151772")]
    pub const fn shift_left<const N: usize>(&mut self, inserted: [T; N]) -> [T; N] {
        if let Some(shift) = self.len().checked_sub(N) {
            // SAFETY: Having just checked that the inserted/returned arrays are
            // shorter than (or the same length as) the slice:
            // 1. The read for the items to return is in-bounds
            // 2. We can `memmove` the slice over to cover the items we're returning
            //    to ensure those aren't double-dropped
            // 3. Then we write (in-bounds for the same reason as the read) the
            //    inserted items atop the items of the slice that we just duplicated
            //
            // And none of this can panic, so there's no risk of intermediate unwinds.
            unsafe {
                let ptr = self.as_mut_ptr();
                let returned = ptr.cast_array::<N>().read();
                ptr.copy_from(ptr.add(N), shift);
                ptr.add(shift).cast_array::<N>().write(inserted);
                returned
            }
        } else {
            // SAFETY: Having checked that the slice is strictly shorter than the
            // inserted/returned arrays, it means we'll be copying the whole slice
            // into the returned array, but that's not enough on its own.  We also
            // need to copy some of the inserted array into the returned array,
            // with the rest going into the slice.  Because `&mut` is exclusive
            // and we own both `inserted` and `returned`, they're all disjoint
            // allocations from each other as we can use `nonoverlapping` copies.
            //
            // We avoid double-frees by `ManuallyDrop`ing the inserted items,
            // since we always copy them to other locations that will drop them
            // instead.  Plus nothing in here can panic -- it's just memcpy three
            // times -- so there's no intermediate unwinds to worry about.
            unsafe {
                let len = self.len();
                let slice = self.as_mut_ptr();
                let inserted = mem::ManuallyDrop::new(inserted);
                let inserted = (&raw const inserted).cast::<T>();

                let mut returned = MaybeUninit::<[T; N]>::uninit();
                let ptr = returned.as_mut_ptr().cast::<T>();
                ptr.copy_from_nonoverlapping(slice, len);
                ptr.add(len).copy_from_nonoverlapping(inserted, N - len);
                slice.copy_from_nonoverlapping(inserted.add(N - len), len);
                returned.assume_init()
            }
        }
    }

    /// Moves the elements of this slice `N` places to the right, returning the ones
    /// that "fall off" the back, and putting `inserted` at the beginning.
    ///
    /// Equivalently, you can think of concatenating `inserted` and `self` into one
    /// long sequence, then returning the right-most `N` items and the rest into `self`:
    ///
    /// ```text
    /// inserted  self (before)
    ///      vvv  vvvvvvvvvvvvvvv
    ///      [0]  [5, 6, 7, 8, 9]
    ///        ↘   ↘  ↘  ↘  ↘   ↘
    ///           [0, 5, 6, 7, 8]  [9]
    ///           ^^^^^^^^^^^^^^^  ^^^
    ///           self (after)     returned
    /// ```
    ///
    /// See also [`Self::shift_left`] and compare [`Self::rotate_right`].
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(slice_shift)]
    ///
    /// // Same as the diagram above
    /// let mut a = [5, 6, 7, 8, 9];
    /// let inserted = [0];
    /// let returned = a.shift_right(inserted);
    /// assert_eq!(returned, [9]);
    /// assert_eq!(a, [0, 5, 6, 7, 8]);
    ///
    /// // The name comes from this operation's similarity to bitshifts
    /// let mut a: u8 = 0b10010110;
    /// a >>= 3;
    /// assert_eq!(a, 0b00010010_u8);
    /// let mut a: [_; 8] = [1, 0, 0, 1, 0, 1, 1, 0];
    /// a.shift_right([0; 3]);
    /// assert_eq!(a, [0, 0, 0, 1, 0, 0, 1, 0]);
    ///
    /// // Remember you can sub-slice to affect less that the whole slice.
    /// // For example, this is similar to `.remove(4)` + `.insert(1, 'Z')`
    /// let mut a = ['a', 'b', 'c', 'd', 'e', 'f'];
    /// assert_eq!(a[1..=4].shift_right(['Z']), ['e']);
    /// assert_eq!(a, ['a', 'Z', 'b', 'c', 'd', 'f']);
    ///
    /// // If the size matches it's equivalent to `mem::replace`
    /// let mut a = [1, 2, 3];
    /// assert_eq!(a.shift_right([7, 8, 9]), [1, 2, 3]);
    /// assert_eq!(a, [7, 8, 9]);
    ///
    /// // Some of the "inserted" elements end up returned if the slice is too short
    /// let mut a = [];
    /// assert_eq!(a.shift_right([1, 2, 3]), [1, 2, 3]);
    /// let mut a = [9];
    /// assert_eq!(a.shift_right([1, 2, 3]), [2, 3, 9]);
    /// assert_eq!(a, [1]);
    /// ```
    #[unstable(feature = "slice_shift", issue = "151772")]
    pub const fn shift_right<const N: usize>(&mut self, inserted: [T; N]) -> [T; N] {
        if let Some(shift) = self.len().checked_sub(N) {
            // SAFETY: Having just checked that the inserted/returned arrays are
            // shorter than (or the same length as) the slice:
            // 1. The read for the items to return is in-bounds
            // 2. We can `memmove` the slice over to cover the items we're returning
            //    to ensure those aren't double-dropped
            // 3. Then we write (in-bounds for the same reason as the read) the
            //    inserted items atop the items of the slice that we just duplicated
            //
            // And none of this can panic, so there's no risk of intermediate unwinds.
            unsafe {
                let ptr = self.as_mut_ptr();
                let returned = ptr.add(shift).cast_array::<N>().read();
                ptr.add(N).copy_from(ptr, shift);
                ptr.cast_array::<N>().write(inserted);
                returned
            }
        } else {
            // SAFETY: Having checked that the slice is strictly shorter than the
            // inserted/returned arrays, it means we'll be copying the whole slice
            // into the returned array, but that's not enough on its own.  We also
            // need to copy some of the inserted array into the returned array,
            // with the rest going into the slice.  Because `&mut` is exclusive
            // and we own both `inserted` and `returned`, they're all disjoint
            // allocations from each other as we can use `nonoverlapping` copies.
            //
            // We avoid double-frees by `ManuallyDrop`ing the inserted items,
            // since we always copy them to other locations that will drop them
            // instead.  Plus nothing in here can panic -- it's just memcpy three
            // times -- so there's no intermediate unwinds to worry about.
            unsafe {
                let len = self.len();
                let slice = self.as_mut_ptr();
                let inserted = mem::ManuallyDrop::new(inserted);
                let inserted = (&raw const inserted).cast::<T>();

                let mut returned = MaybeUninit::<[T; N]>::uninit();
                let ptr = returned.as_mut_ptr().cast::<T>();
                ptr.add(N - len).copy_from_nonoverlapping(slice, len);
                ptr.copy_from_nonoverlapping(inserted.add(len), N - len);
                slice.copy_from_nonoverlapping(inserted, len);
                returned.assume_init()
            }
        }
    }

    /// Fills `self` with elements by cloning `value`.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut buf = vec![0; 10];
    /// buf.fill(1);
    /// assert_eq!(buf, vec![1; 10]);
    /// ```
    #[doc(alias = "memset")]
    #[stable(feature = "slice_fill", since = "1.50.0")]
    pub fn fill(&mut self, value: T)
    where
        T: Clone,
    {
        specialize::SpecFill::spec_fill(self, value);
    }

    /// Fills `self` with elements returned by calling a closure repeatedly.
    ///
    /// This method uses a closure to create new values. If you'd rather
    /// [`Clone`] a given value, use [`fill`]. If you want to use the [`Default`]
    /// trait to generate values, you can pass [`Default::default`] as the
    /// argument.
    ///
    /// [`fill`]: slice::fill
    ///
    /// # Examples
    ///
    /// ```
    /// let mut buf = vec![1; 10];
    /// buf.fill_with(Default::default);
    /// assert_eq!(buf, vec![0; 10]);
    /// ```
    #[stable(feature = "slice_fill_with", since = "1.51.0")]
    pub fn fill_with<F>(&mut self, mut f: F)
    where
        F: FnMut() -> T,
    {
        for el in self {
            *el = f();
        }
    }

    /// Copies the elements from `src` into `self`.
    ///
    /// The length of `src` must be the same as `self`.
    ///
    /// # Panics
    ///
    /// This function will panic if the two slices have different lengths.
    ///
    /// # Examples
    ///
    /// Cloning two elements from a slice into another:
    ///
    /// ```
    /// let src = [1, 2, 3, 4];
    /// let mut dst = [0, 0];
    ///
    /// // Because the slices have to be the same length,
    /// // we slice the source slice from four elements
    /// // to two. It will panic if we don't do this.
    /// dst.clone_from_slice(&src[2..]);
    ///
    /// assert_eq!(src, [1, 2, 3, 4]);
    /// assert_eq!(dst, [3, 4]);
    /// ```
    ///
    /// Rust enforces that there can only be one mutable reference with no
    /// immutable references to a particular piece of data in a particular
    /// scope. Because of this, attempting to use `clone_from_slice` on a
    /// single slice will result in a compile failure:
    ///
    /// ```compile_fail
    /// let mut slice = [1, 2, 3, 4, 5];
    ///
    /// slice[..2].clone_from_slice(&slice[3..]); // compile fail!
    /// ```
    ///
    /// To work around this, we can use [`split_at_mut`] to create two distinct
    /// sub-slices from a slice:
    ///
    /// ```
    /// let mut slice = [1, 2, 3, 4, 5];
    ///
    /// {
    ///     let (left, right) = slice.split_at_mut(2);
    ///     left.clone_from_slice(&right[1..]);
    /// }
    ///
    /// assert_eq!(slice, [4, 5, 3, 4, 5]);
    /// ```
    ///
    /// [`copy_from_slice`]: slice::copy_from_slice
    /// [`split_at_mut`]: slice::split_at_mut
    #[stable(feature = "clone_from_slice", since = "1.7.0")]
    #[track_caller]
    #[rustc_const_unstable(feature = "const_clone", issue = "142757")]
    pub const fn clone_from_slice(&mut self, src: &[T])
    where
        T: [const] Clone + [const] Destruct,
    {
        self.spec_clone_from(src);
    }

    /// Copies all elements from `src` into `self`, using a memcpy.
    ///
    /// The length of `src` must be the same as `self`.
    ///
    /// If `T` does not implement `Copy`, use [`clone_from_slice`].
    ///
    /// # Panics
    ///
    /// This function will panic if the two slices have different lengths.
    ///
    /// # Examples
    ///
    /// Copying two elements from a slice into another:
    ///
    /// ```
    /// let src = [1, 2, 3, 4];
    /// let mut dst = [0, 0];
    ///
    /// // Because the slices have to be the same length,
    /// // we slice the source slice from four elements
    /// // to two. It will panic if we don't do this.
    /// dst.copy_from_slice(&src[2..]);
    ///
    /// assert_eq!(src, [1, 2, 3, 4]);
    /// assert_eq!(dst, [3, 4]);
    /// ```
    ///
    /// Rust enforces that there can only be one mutable reference with no
    /// immutable references to a particular piece of data in a particular
    /// scope. Because of this, attempting to use `copy_from_slice` on a
    /// single slice will result in a compile failure:
    ///
    /// ```compile_fail
    /// let mut slice = [1, 2, 3, 4, 5];
    ///
    /// slice[..2].copy_from_slice(&slice[3..]); // compile fail!
    /// ```
    ///
    /// To work around this, we can use [`split_at_mut`] to create two distinct
    /// sub-slices from a slice:
    ///
    /// ```
    /// let mut slice = [1, 2, 3, 4, 5];
    ///
    /// {
    ///     let (left, right) = slice.split_at_mut(2);
    ///     left.copy_from_slice(&right[1..]);
    /// }
    ///
    /// assert_eq!(slice, [4, 5, 3, 4, 5]);
    /// ```
    ///
    /// [`clone_from_slice`]: slice::clone_from_slice
    /// [`split_at_mut`]: slice::split_at_mut
    #[doc(alias = "memcpy")]
    #[inline]
    #[stable(feature = "copy_from_slice", since = "1.9.0")]
    #[rustc_const_stable(feature = "const_copy_from_slice", since = "1.87.0")]
    #[track_caller]
    #[cfg_attr(rapx, rapx::verify)]
    // Equal lengths select the non-panicking path and make `ptr::copy_nonoverlapping`
    // sound: both regions span `len` elements and cannot overlap (`&mut [T]` is
    // exclusive). Element equality is per type below (`T: Copy`, no `PartialEq`).
    #[requires(self.len() == src.len())]
    #[ensures(|_| self.len() == src.len())]
    #[cfg_attr(kani, kani::modifies(self))]
    pub const fn copy_from_slice(&mut self, src: &[T])
    where
        T: Copy,
    {
        // SAFETY: `T` implements `Copy`.
        unsafe { copy_from_slice_impl(self, src) }
    }

    /// Copies elements from one part of the slice to another part of itself,
    /// using a memmove.
    ///
    /// `src` is the range within `self` to copy from. `dest` is the starting
    /// index of the range within `self` to copy to, which will have the same
    /// length as `src`. The two ranges may overlap. The ends of the two ranges
    /// must be less than or equal to `self.len()`.
    ///
    /// # Panics
    ///
    /// This function will panic if either range exceeds the end of the slice,
    /// or if the end of `src` is before the start.
    ///
    /// # Examples
    ///
    /// Copying four bytes within a slice:
    ///
    /// ```
    /// let mut bytes = *b"Hello, World!";
    ///
    /// bytes.copy_within(1..5, 8);
    ///
    /// assert_eq!(&bytes, b"Hello, Wello!");
    /// ```
    #[inline]
    #[stable(feature = "copy_within", since = "1.37.0")]
    #[track_caller]
    #[cfg_attr(rapx, rapx::verify)]
    pub fn copy_within<R: RangeBounds<usize>>(&mut self, src: R, dest: usize)
    where
        T: Copy,
    {
        let Range { start: src_start, end: src_end } = slice::range(src, ..self.len());
        let count = src_end - src_start;
        assert!(dest <= self.len() - count, "dest is out of bounds");
        // SAFETY: the conditions for `ptr::copy` have all been checked above,
        // as have those for `ptr::add`.
        unsafe {
            // Derive both `src_ptr` and `dest_ptr` from the same loan
            let ptr = self.as_mut_ptr();
            let src_ptr = ptr.add(src_start);
            let dest_ptr = ptr.add(dest);
            ptr::copy(src_ptr, dest_ptr, count);
        }
    }

    /// Swaps all elements in `self` with those in `other`.
    ///
    /// The length of `other` must be the same as `self`.
    ///
    /// # Panics
    ///
    /// This function will panic if the two slices have different lengths.
    ///
    /// # Example
    ///
    /// Swapping two elements across slices:
    ///
    /// ```
    /// let mut slice1 = [0, 0];
    /// let mut slice2 = [1, 2, 3, 4];
    ///
    /// slice1.swap_with_slice(&mut slice2[2..]);
    ///
    /// assert_eq!(slice1, [3, 4]);
    /// assert_eq!(slice2, [1, 2, 0, 0]);
    /// ```
    ///
    /// Rust enforces that there can only be one mutable reference to a
    /// particular piece of data in a particular scope. Because of this,
    /// attempting to use `swap_with_slice` on a single slice will result in
    /// a compile failure:
    ///
    /// ```compile_fail
    /// let mut slice = [1, 2, 3, 4, 5];
    /// slice[..2].swap_with_slice(&mut slice[3..]); // compile fail!
    /// ```
    ///
    /// To work around this, we can use [`split_at_mut`] to create two distinct
    /// mutable sub-slices from a slice:
    ///
    /// ```
    /// let mut slice = [1, 2, 3, 4, 5];
    ///
    /// {
    ///     let (left, right) = slice.split_at_mut(2);
    ///     left.swap_with_slice(&mut right[1..]);
    /// }
    ///
    /// assert_eq!(slice, [4, 5, 3, 1, 2]);
    /// ```
    ///
    /// [`split_at_mut`]: slice::split_at_mut
    #[stable(feature = "swap_with_slice", since = "1.27.0")]
    #[rustc_const_unstable(feature = "const_swap_with_slice", issue = "142204")]
    #[track_caller]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn swap_with_slice(&mut self, other: &mut [T]) {
        assert!(self.len() == other.len(), "destination and source slices have different lengths");
        // SAFETY: `self` is valid for `self.len()` elements by definition, and `src` was
        // checked to have the same length. The slices cannot overlap because
        // mutable references are exclusive.
        unsafe {
            ptr::swap_nonoverlapping(self.as_mut_ptr(), other.as_mut_ptr(), self.len());
        }
    }

    const fn align_to_gcd(a: usize, b: usize) -> usize {
        if b == 0 { a } else { Self::align_to_gcd(b, a % b) }
    }

    /// Function to calculate lengths of the middle and trailing slice for `align_to{,_mut}`.
    fn align_to_offsets<U>(&self) -> (usize, usize) {
        // What we gonna do about `rest` is figure out what multiple of `U`s we can put in a
        // lowest number of `T`s. And how many `T`s we need for each such "multiple".
        //
        // Consider for example T=u8 U=u16. Then we can put 1 U in 2 Ts. Simple. Now, consider
        // for example a case where size_of::<T> = 16, size_of::<U> = 24. We can put 2 Us in
        // place of every 3 Ts in the `rest` slice. A bit more complicated.
        //
        // Formula to calculate this is:
        //
        // Us = lcm(size_of::<T>, size_of::<U>) / size_of::<U>
        // Ts = lcm(size_of::<T>, size_of::<U>) / size_of::<T>
        //
        // Expanded and simplified:
        //
        // Us = size_of::<T> / gcd(size_of::<T>, size_of::<U>)
        // Ts = size_of::<U> / gcd(size_of::<T>, size_of::<U>)
        //
        // Luckily since all this is constant-evaluated... performance here matters not!
        // Explicitly wrap the function call in a const block so it gets
        // constant-evaluated even in debug mode.
        let gcd: usize = const { Self::align_to_gcd(size_of::<T>(), size_of::<U>()) };
        let ts: usize = size_of::<U>() / gcd;
        let us: usize = size_of::<T>() / gcd;

        // Armed with this knowledge, we can find how many `U`s we can fit!
        let us_len = self.len() / ts * us;
        // And how many `T`s will be in the trailing slice!
        let ts_len = self.len() % ts;
        (us_len, ts_len)
    }

    #[cfg(kani)]
    fn align_to_middle_is_maximal<U>(
        addr: usize,
        len: usize,
        prefix: usize,
        middle: usize,
        suffix: usize,
    ) -> bool {
        let unsplit = prefix == len && middle == 0 && suffix == 0;
        if T::IS_ZST || U::IS_ZST {
            return unsplit;
        }

        // Moving by whole T elements preserves the address modulo this gcd.
        let alignment_gcd = const { Self::align_to_gcd(size_of::<T>(), align_of::<U>()) };
        if addr % alignment_gcd != 0 {
            return unsplit;
        }

        // Aligned starts repeat every alignment_period T elements. The contiguity
        // postcondition and the middle slice's alignment make the first such start
        // the only possible split within that period.
        let alignment_period = align_of::<U>() / alignment_gcd;
        let size_gcd = const { Self::align_to_gcd(size_of::<T>(), size_of::<U>()) };
        let group_len = size_of::<U>() / size_gcd;
        // A suffix shorter than one group cannot supply another whole group of U
        // elements. Each group spans at least one alignment period, so an entire
        // input shorter than the period cannot supply a group either.
        prefix < alignment_period && suffix < group_len && (prefix < len || unsplit)
    }

    /// Transmutes the slice to a slice of another type, ensuring alignment of the types is
    /// maintained.
    ///
    /// This method splits the slice into three distinct slices: prefix, correctly aligned middle
    /// slice of a new type, and the suffix slice. The middle part will be as big as possible under
    /// the given alignment constraint and element size.
    ///
    /// This method has no purpose when either input element `T` or output element `U` are
    /// zero-sized and will return the original slice without splitting anything.
    ///
    /// # Safety
    ///
    /// This method is essentially a `transmute` with respect to the elements in the returned
    /// middle slice, so all the usual caveats pertaining to `transmute::<T, U>` also apply here.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// unsafe {
    ///     let bytes: [u8; 7] = [1, 2, 3, 4, 5, 6, 7];
    ///     let (prefix, shorts, suffix) = bytes.align_to::<u16>();
    ///     // less_efficient_algorithm_for_bytes(prefix);
    ///     // more_efficient_algorithm_for_aligned_shorts(shorts);
    ///     // less_efficient_algorithm_for_bytes(suffix);
    /// }
    /// ```
    #[stable(feature = "slice_align_to", since = "1.30.0")]
    #[must_use]
    //Checks if the part that will be transmuted from type T to U is valid for type U
    //reuses most function logic up to use of from_raw_parts,
    //where the potentially unsafe transmute occurs
    #[requires(
        U::IS_ZST || T::IS_ZST || {
            let ptr = self.as_ptr();
            let offset = crate::ptr::align_offset(ptr, align_of::<U>());
            offset > self.len() || {
                let (_, rest) = self.split_at(offset);
                let (us_len, _) = rest.align_to_offsets::<U>();
                let middle = crate::ptr::slice_from_raw_parts(rest.as_ptr() as *const U, us_len);
                crate::ub_checks::can_dereference(middle)
            }
        }
    )]
    #[ensures(|(prefix, middle, suffix): &(&[T], &[U], &[T])|
        Self::align_to_middle_is_maximal::<U>(
            self.as_ptr().addr(), self.len(), prefix.len(), middle.len(), suffix.len(),
        )
    )]
    //Either align_to just returns self in the prefix, or the 3 returned slices
    //should be sequential, contiguous, and have same total length as self
    #[ensures(|(prefix, middle, suffix): &(&[T], &[U], &[T])|
        prefix.as_ptr() == self.as_ptr() &&
        (prefix.len() == self.len() ||  (
            ((prefix.as_ptr()).add(prefix.len()) as *const u8 == middle.as_ptr() as *const u8) &&
            ((middle.as_ptr()).add(middle.len()) as *const u8 == suffix.as_ptr() as *const u8) &&
            ((suffix.as_ptr()).add(suffix.len()) == (self.as_ptr()).add(self.len())) )
        )
    )]
    #[cfg_attr(rapx, rapx::requires(ValidTransmute(T, U)))]
    #[cfg_attr(rapx, rapx::verify)]
    pub unsafe fn align_to<U>(&self) -> (&[T], &[U], &[T]) {
        // Note that most of this function will be constant-evaluated,
        if U::IS_ZST || T::IS_ZST {
            // handle ZSTs specially, which is – don't handle them at all.
            return (self, &[], &[]);
        }

        // First, find at what point do we split between the first and 2nd slice. Easy with
        // ptr.align_offset.
        let ptr = self.as_ptr();
        // SAFETY: See the `align_to_mut` method for the detailed safety comment.
        let offset = unsafe { crate::ptr::align_offset(ptr, align_of::<U>()) };
        if offset > self.len() {
            (self, &[], &[])
        } else {
            let (left, rest) = self.split_at(offset);
            let (us_len, ts_len) = rest.align_to_offsets::<U>();
            // Inform Miri that we want to consider the "middle" pointer to be suitably aligned.
            #[cfg(miri)]
            crate::intrinsics::miri_promise_symbolic_alignment(
                rest.as_ptr().cast(),
                align_of::<U>(),
            );
            // SAFETY: now `rest` is definitely aligned, so `from_raw_parts` below is okay,
            // since the caller guarantees that we can transmute `T` to `U` safely.
            unsafe {
                (
                    left,
                    from_raw_parts(rest.as_ptr() as *const U, us_len),
                    from_raw_parts(rest.as_ptr().add(rest.len() - ts_len), ts_len),
                )
            }
        }
    }

    /// Transmutes the mutable slice to a mutable slice of another type, ensuring alignment of the
    /// types is maintained.
    ///
    /// This method splits the slice into three distinct slices: prefix, correctly aligned middle
    /// slice of a new type, and the suffix slice. The middle part will be as big as possible under
    /// the given alignment constraint and element size.
    ///
    /// This method has no purpose when either input element `T` or output element `U` are
    /// zero-sized and will return the original slice without splitting anything.
    ///
    /// # Safety
    ///
    /// This method is essentially a `transmute` with respect to the elements in the returned
    /// middle slice, so all the usual caveats pertaining to `transmute::<T, U>` also apply here.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// unsafe {
    ///     let mut bytes: [u8; 7] = [1, 2, 3, 4, 5, 6, 7];
    ///     let (prefix, shorts, suffix) = bytes.align_to_mut::<u16>();
    ///     // less_efficient_algorithm_for_bytes(prefix);
    ///     // more_efficient_algorithm_for_aligned_shorts(shorts);
    ///     // less_efficient_algorithm_for_bytes(suffix);
    /// }
    /// ```
    #[stable(feature = "slice_align_to", since = "1.30.0")]
    #[must_use]
    //Checks if the part that will be transmuted from type T to U is valid for type U
    //reuses most function logic up to use of from_raw_parts,
    //where the potentially unsafe transmute occurs
    #[requires(
        U::IS_ZST || T::IS_ZST || {
            let ptr = self.as_ptr();
            let offset = crate::ptr::align_offset(ptr, align_of::<U>());
            offset > self.len() || {
                let (_, rest) = self.split_at(offset);
                let (us_len, _) = rest.align_to_offsets::<U>();
                let middle = crate::ptr::slice_from_raw_parts(rest.as_ptr() as *const U, us_len);
                crate::ub_checks::can_dereference(middle)
            }
        }
    )]
    #[ensures(|(prefix, middle, suffix): &(&mut [T], &mut [U], &mut [T])|
        Self::align_to_middle_is_maximal::<U>(
            old(self.as_ptr().addr()), old(self.len()), prefix.len(), middle.len(), suffix.len(),
        )
    )]
    //Either align_to just returns self in the prefix, or the 3 returned slices
    //should be sequential, contiguous, and have same total length as self
    #[ensures(|(prefix, middle, suffix): &(&mut [T], &mut [U], &mut [T])|
        prefix.as_ptr() == old(self.as_ptr()) &&
        (prefix.len() == old(self.len()) ||  (
            ((prefix.as_ptr()).add(prefix.len()) as *const u8 == middle.as_ptr() as *const u8) &&
            ((middle.as_ptr()).add(middle.len()) as *const u8 == suffix.as_ptr() as *const u8) &&
            ((suffix.as_ptr()).add(suffix.len()) == old((self.as_ptr()).add(self.len())))
        ))
    )]
    #[cfg_attr(rapx, rapx::requires(ValidTransmute(T, U)))]
    #[cfg_attr(rapx, rapx::verify)]
    pub unsafe fn align_to_mut<U>(&mut self) -> (&mut [T], &mut [U], &mut [T]) {
        // Note that most of this function will be constant-evaluated,
        if U::IS_ZST || T::IS_ZST {
            // handle ZSTs specially, which is – don't handle them at all.
            return (self, &mut [], &mut []);
        }

        // First, find at what point do we split between the first and 2nd slice. Easy with
        // ptr.align_offset.
        let ptr = self.as_ptr();
        // SAFETY: Here we are ensuring we will use aligned pointers for U for the
        // rest of the method. This is done by passing a pointer to &[T] with an
        // alignment targeted for U.
        // `crate::ptr::align_offset` is called with a correctly aligned and
        // valid pointer `ptr` (it comes from a reference to `self`) and with
        // a size that is a power of two (since it comes from the alignment for U),
        // satisfying its safety constraints.
        let offset = unsafe { crate::ptr::align_offset(ptr, align_of::<U>()) };
        if offset > self.len() {
            (self, &mut [], &mut [])
        } else {
            let (left, rest) = self.split_at_mut(offset);
            let (us_len, ts_len) = rest.align_to_offsets::<U>();
            let rest_len = rest.len();
            let mut_ptr = rest.as_mut_ptr();
            // Inform Miri that we want to consider the "middle" pointer to be suitably aligned.
            #[cfg(miri)]
            crate::intrinsics::miri_promise_symbolic_alignment(
                mut_ptr.cast() as *const (),
                align_of::<U>(),
            );
            // We can't use `rest` again after this, that would invalidate its alias `mut_ptr`!
            // SAFETY: see comments for `align_to`.
            unsafe {
                (
                    left,
                    from_raw_parts_mut(mut_ptr as *mut U, us_len),
                    from_raw_parts_mut(mut_ptr.add(rest_len - ts_len), ts_len),
                )
            }
        }
    }

    /// Splits a slice into a prefix, a middle of aligned SIMD types, and a suffix.
    ///
    /// This is a safe wrapper around [`slice::align_to`], so inherits the same
    /// guarantees as that method.
    ///
    /// # Panics
    ///
    /// This will panic if the size of the SIMD type is different from
    /// `LANES` times that of the scalar.
    ///
    /// At the time of writing, the trait restrictions on `Simd<T, LANES>` keeps
    /// that from ever happening, as only power-of-two numbers of lanes are
    /// supported.  It's possible that, in the future, those restrictions might
    /// be lifted in a way that would make it possible to see panics from this
    /// method for something like `LANES == 3`.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(portable_simd)]
    /// use core::simd::prelude::*;
    ///
    /// let short = &[1, 2, 3];
    /// let (prefix, middle, suffix) = short.as_simd::<4>();
    /// assert_eq!(middle, []); // Not enough elements for anything in the middle
    ///
    /// // They might be split in any possible way between prefix and suffix
    /// let it = prefix.iter().chain(suffix).copied();
    /// assert_eq!(it.collect::<Vec<_>>(), vec![1, 2, 3]);
    ///
    /// fn basic_simd_sum(x: &[f32]) -> f32 {
    ///     use std::ops::Add;
    ///     let (prefix, middle, suffix) = x.as_simd();
    ///     let sums = f32x4::from_array([
    ///         prefix.iter().copied().sum(),
    ///         0.0,
    ///         0.0,
    ///         suffix.iter().copied().sum(),
    ///     ]);
    ///     let sums = middle.iter().copied().fold(sums, f32x4::add);
    ///     sums.reduce_sum()
    /// }
    ///
    /// let numbers: Vec<f32> = (1..101).map(|x| x as _).collect();
    /// assert_eq!(basic_simd_sum(&numbers[1..99]), 4949.0);
    /// ```
    #[unstable(feature = "portable_simd", issue = "86656")]
    #[must_use]
    #[cfg_attr(rapx, rapx::verify)]
    pub fn as_simd<const LANES: usize>(&self) -> (&[T], &[Simd<T, LANES>], &[T])
    where
        Simd<T, LANES>: AsRef<[T; LANES]>,
        T: simd::SimdElement,
    {
        // These are expected to always match, as vector types are laid out like
        // arrays per <https://llvm.org/docs/LangRef.html#vector-type>, but we
        // might as well double-check since it'll optimize away anyhow.
        assert_eq!(size_of::<Simd<T, LANES>>(), size_of::<[T; LANES]>());

        // SAFETY: The simd types have the same layout as arrays, just with
        // potentially-higher alignment, so the de-facto transmutes are sound.
        unsafe { self.align_to() }
    }

    /// Splits a mutable slice into a mutable prefix, a middle of aligned SIMD types,
    /// and a mutable suffix.
    ///
    /// This is a safe wrapper around [`slice::align_to_mut`], so inherits the same
    /// guarantees as that method.
    ///
    /// This is the mutable version of [`slice::as_simd`]; see that for examples.
    ///
    /// # Panics
    ///
    /// This will panic if the size of the SIMD type is different from
    /// `LANES` times that of the scalar.
    ///
    /// At the time of writing, the trait restrictions on `Simd<T, LANES>` keeps
    /// that from ever happening, as only power-of-two numbers of lanes are
    /// supported.  It's possible that, in the future, those restrictions might
    /// be lifted in a way that would make it possible to see panics from this
    /// method for something like `LANES == 3`.
    #[unstable(feature = "portable_simd", issue = "86656")]
    #[must_use]
    #[cfg_attr(rapx, rapx::verify)]
    pub fn as_simd_mut<const LANES: usize>(&mut self) -> (&mut [T], &mut [Simd<T, LANES>], &mut [T])
    where
        Simd<T, LANES>: AsMut<[T; LANES]>,
        T: simd::SimdElement,
    {
        // These are expected to always match, as vector types are laid out like
        // arrays per <https://llvm.org/docs/LangRef.html#vector-type>, but we
        // might as well double-check since it'll optimize away anyhow.
        assert_eq!(size_of::<Simd<T, LANES>>(), size_of::<[T; LANES]>());

        // SAFETY: The simd types have the same layout as arrays, just with
        // potentially-higher alignment, so the de-facto transmutes are sound.
        unsafe { self.align_to_mut() }
    }

    /// Checks if the elements of this slice are sorted.
    ///
    /// That is, for each element `a` and its following element `b`, `a <= b` must hold. If the
    /// slice yields exactly zero or one element, `true` is returned.
    ///
    /// Note that if `Self::Item` is only `PartialOrd`, but not `Ord`, the above definition
    /// implies that this function returns `false` if any two consecutive items are not
    /// comparable.
    ///
    /// # Examples
    ///
    /// ```
    /// let empty: [i32; 0] = [];
    ///
    /// assert!([1, 2, 2, 9].is_sorted());
    /// assert!(![1, 3, 2, 4].is_sorted());
    /// assert!([0].is_sorted());
    /// assert!(empty.is_sorted());
    /// assert!(![0.0, 1.0, f32::NAN].is_sorted());
    /// ```
    #[inline]
    #[stable(feature = "is_sorted", since = "1.82.0")]
    #[must_use]
    pub fn is_sorted(&self) -> bool
    where
        T: PartialOrd,
    {
        // This odd number works the best. 32 + 1 extra due to overlapping chunk boundaries.
        const CHUNK_SIZE: usize = 33;
        if self.len() < CHUNK_SIZE {
            return self.windows(2).all(|w| w[0] <= w[1]);
        }
        let mut i = 0;
        // Check in chunks for autovectorization.
        while i < self.len() - CHUNK_SIZE {
            let chunk = &self[i..i + CHUNK_SIZE];
            if !chunk.windows(2).fold(true, |acc, w| acc & (w[0] <= w[1])) {
                return false;
            }
            // We need to ensure that chunk boundaries are also sorted.
            // Overlap the next chunk with the last element of our last chunk.
            i += CHUNK_SIZE - 1;
        }
        self[i..].windows(2).all(|w| w[0] <= w[1])
    }

    /// Checks if the elements of this slice are sorted using the given comparator function.
    ///
    /// Instead of using `PartialOrd::partial_cmp`, this function uses the given `compare`
    /// function to determine whether two elements are to be considered in sorted order.
    ///
    /// # Examples
    ///
    /// ```
    /// assert!([1, 2, 2, 9].is_sorted_by(|a, b| a <= b));
    /// assert!(![1, 2, 2, 9].is_sorted_by(|a, b| a < b));
    ///
    /// assert!([0].is_sorted_by(|a, b| true));
    /// assert!([0].is_sorted_by(|a, b| false));
    ///
    /// let empty: [i32; 0] = [];
    /// assert!(empty.is_sorted_by(|a, b| false));
    /// assert!(empty.is_sorted_by(|a, b| true));
    /// ```
    #[stable(feature = "is_sorted", since = "1.82.0")]
    #[must_use]
    pub fn is_sorted_by<'a, F>(&'a self, mut compare: F) -> bool
    where
        F: FnMut(&'a T, &'a T) -> bool,
    {
        self.array_windows().all(|[a, b]| compare(a, b))
    }

    /// Checks if the elements of this slice are sorted using the given key extraction function.
    ///
    /// Instead of comparing the slice's elements directly, this function compares the keys of the
    /// elements, as determined by `f`. Apart from that, it's equivalent to [`is_sorted`]; see its
    /// documentation for more information.
    ///
    /// [`is_sorted`]: slice::is_sorted
    ///
    /// # Examples
    ///
    /// ```
    /// assert!(["c", "bb", "aaa"].is_sorted_by_key(|s| s.len()));
    /// assert!(![-2i32, -1, 0, 3].is_sorted_by_key(|n| n.abs()));
    /// ```
    #[inline]
    #[stable(feature = "is_sorted", since = "1.82.0")]
    #[must_use]
    pub fn is_sorted_by_key<'a, F, K>(&'a self, f: F) -> bool
    where
        F: FnMut(&'a T) -> K,
        K: PartialOrd,
    {
        self.iter().is_sorted_by_key(f)
    }

    /// Returns the index of the partition point according to the given predicate
    /// (the index of the first element of the second partition).
    ///
    /// The slice is assumed to be partitioned according to the given predicate.
    /// This means that all elements for which the predicate returns true are at the start of the slice
    /// and all elements for which the predicate returns false are at the end.
    /// For example, `[7, 15, 3, 5, 4, 12, 6]` is partitioned under the predicate `x % 2 != 0`
    /// (all odd numbers are at the start, all even at the end).
    ///
    /// If this slice is not partitioned, the returned result is unspecified and meaningless,
    /// as this method performs a kind of binary search.
    ///
    /// See also [`binary_search`], [`binary_search_by`], and [`binary_search_by_key`].
    ///
    /// [`binary_search`]: slice::binary_search
    /// [`binary_search_by`]: slice::binary_search_by
    /// [`binary_search_by_key`]: slice::binary_search_by_key
    ///
    /// # Examples
    ///
    /// ```
    /// let v = [1, 2, 3, 3, 5, 6, 7];
    /// let i = v.partition_point(|&x| x < 5);
    ///
    /// assert_eq!(i, 4);
    /// assert!(v[..i].iter().all(|&x| x < 5));
    /// assert!(v[i..].iter().all(|&x| !(x < 5)));
    /// ```
    ///
    /// If all elements of the slice match the predicate, including if the slice
    /// is empty, then the length of the slice will be returned:
    ///
    /// ```
    /// let a = [2, 4, 8];
    /// assert_eq!(a.partition_point(|x| x < &100), a.len());
    /// let a: [i32; 0] = [];
    /// assert_eq!(a.partition_point(|x| x < &100), 0);
    /// ```
    ///
    /// If you want to insert an item to a sorted vector, while maintaining
    /// sort order:
    ///
    /// ```
    /// let mut s = vec![0, 1, 1, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55];
    /// let num = 42;
    /// let idx = s.partition_point(|&x| x <= num);
    /// s.insert(idx, num);
    /// assert_eq!(s, [0, 1, 1, 1, 1, 2, 3, 5, 8, 13, 21, 34, 42, 55]);
    /// ```
    #[rustc_const_unstable(feature = "const_binary_search", issue = "159532")]
    #[stable(feature = "partition_point", since = "1.52.0")]
    #[must_use]
    pub const fn partition_point<P>(&self, mut pred: P) -> usize
    where
        P: [const] FnMut(&T) -> bool + [const] Destruct,
    {
        self.binary_search_by(const |x| if pred(x) { Less } else { Greater })
            .unwrap_or_else(const |i| i)
    }

    /// Removes the subslice corresponding to the given range
    /// and returns a reference to it.
    ///
    /// Returns `None` and does not modify the slice if the given
    /// range is out of bounds.
    ///
    /// Note that this method only accepts one-sided ranges such as
    /// `2..` or `..6`, but not `2..6`.
    ///
    /// # Examples
    ///
    /// Splitting off the first three elements of a slice:
    ///
    /// ```
    /// let mut slice: &[_] = &['a', 'b', 'c', 'd'];
    /// let mut first_three = slice.split_off(..3).unwrap();
    ///
    /// assert_eq!(slice, &['d']);
    /// assert_eq!(first_three, &['a', 'b', 'c']);
    /// ```
    ///
    /// Splitting off a slice starting with the third element:
    ///
    /// ```
    /// let mut slice: &[_] = &['a', 'b', 'c', 'd'];
    /// let mut tail = slice.split_off(2..).unwrap();
    ///
    /// assert_eq!(slice, &['a', 'b']);
    /// assert_eq!(tail, &['c', 'd']);
    /// ```
    ///
    /// Getting `None` when `range` is out of bounds:
    ///
    /// ```
    /// let mut slice: &[_] = &['a', 'b', 'c', 'd'];
    ///
    /// assert_eq!(None, slice.split_off(5..));
    /// assert_eq!(None, slice.split_off(..5));
    /// assert_eq!(None, slice.split_off(..=4));
    /// let expected: &[char] = &['a', 'b', 'c', 'd'];
    /// assert_eq!(Some(expected), slice.split_off(..4));
    /// ```
    #[inline]
    #[must_use = "method does not modify the slice if the range is out of bounds"]
    #[stable(feature = "slice_take", since = "1.87.0")]
    pub fn split_off<'a, R: OneSidedRange<usize>>(
        self: &mut &'a Self,
        range: R,
    ) -> Option<&'a Self> {
        let (direction, split_index) = split_point_of(range)?;
        if split_index > self.len() {
            return None;
        }
        let (front, back) = self.split_at(split_index);
        match direction {
            Direction::Front => {
                *self = back;
                Some(front)
            }
            Direction::Back => {
                *self = front;
                Some(back)
            }
        }
    }

    /// Removes the subslice corresponding to the given range
    /// and returns a mutable reference to it.
    ///
    /// Returns `None` and does not modify the slice if the given
    /// range is out of bounds.
    ///
    /// Note that this method only accepts one-sided ranges such as
    /// `2..` or `..6`, but not `2..6`.
    ///
    /// # Examples
    ///
    /// Splitting off the first three elements of a slice:
    ///
    /// ```
    /// let mut slice: &mut [_] = &mut ['a', 'b', 'c', 'd'];
    /// let mut first_three = slice.split_off_mut(..3).unwrap();
    ///
    /// assert_eq!(slice, &mut ['d']);
    /// assert_eq!(first_three, &mut ['a', 'b', 'c']);
    /// ```
    ///
    /// Splitting off a slice starting with the third element:
    ///
    /// ```
    /// let mut slice: &mut [_] = &mut ['a', 'b', 'c', 'd'];
    /// let mut tail = slice.split_off_mut(2..).unwrap();
    ///
    /// assert_eq!(slice, &mut ['a', 'b']);
    /// assert_eq!(tail, &mut ['c', 'd']);
    /// ```
    ///
    /// Getting `None` when `range` is out of bounds:
    ///
    /// ```
    /// let mut slice: &mut [_] = &mut ['a', 'b', 'c', 'd'];
    ///
    /// assert_eq!(None, slice.split_off_mut(5..));
    /// assert_eq!(None, slice.split_off_mut(..5));
    /// assert_eq!(None, slice.split_off_mut(..=4));
    /// let expected: &mut [_] = &mut ['a', 'b', 'c', 'd'];
    /// assert_eq!(Some(expected), slice.split_off_mut(..4));
    /// ```
    #[inline]
    #[must_use = "method does not modify the slice if the range is out of bounds"]
    #[stable(feature = "slice_take", since = "1.87.0")]
    pub fn split_off_mut<'a, R: OneSidedRange<usize>>(
        self: &mut &'a mut Self,
        range: R,
    ) -> Option<&'a mut Self> {
        let (direction, split_index) = split_point_of(range)?;
        if split_index > self.len() {
            return None;
        }
        let (front, back) = mem::take(self).split_at_mut(split_index);
        match direction {
            Direction::Front => {
                *self = back;
                Some(front)
            }
            Direction::Back => {
                *self = front;
                Some(back)
            }
        }
    }

    /// Removes the first element of the slice and returns a reference
    /// to it.
    ///
    /// Returns `None` if the slice is empty.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut slice: &[_] = &['a', 'b', 'c'];
    /// let first = slice.split_off_first().unwrap();
    ///
    /// assert_eq!(slice, &['b', 'c']);
    /// assert_eq!(first, &'a');
    /// ```
    #[inline]
    #[stable(feature = "slice_take", since = "1.87.0")]
    #[rustc_const_unstable(feature = "const_split_off_first_last", issue = "138539")]
    pub const fn split_off_first<'a>(self: &mut &'a Self) -> Option<&'a T> {
        // FIXME(const-hack): Use `?` when available in const instead of `let-else`.
        let Some((first, rem)) = self.split_first() else { return None };
        *self = rem;
        Some(first)
    }

    /// Removes the first element of the slice and returns a mutable
    /// reference to it.
    ///
    /// Returns `None` if the slice is empty.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut slice: &mut [_] = &mut ['a', 'b', 'c'];
    /// let first = slice.split_off_first_mut().unwrap();
    /// *first = 'd';
    ///
    /// assert_eq!(slice, &['b', 'c']);
    /// assert_eq!(first, &'d');
    /// ```
    #[inline]
    #[stable(feature = "slice_take", since = "1.87.0")]
    #[rustc_const_unstable(feature = "const_split_off_first_last", issue = "138539")]
    pub const fn split_off_first_mut<'a>(self: &mut &'a mut Self) -> Option<&'a mut T> {
        // FIXME(const-hack): Use `mem::take` and `?` when available in const.
        // Original: `mem::take(self).split_first_mut()?`
        let Some((first, rem)) = mem::replace(self, &mut []).split_first_mut() else { return None };
        *self = rem;
        Some(first)
    }

    /// Removes the last element of the slice and returns a reference
    /// to it.
    ///
    /// Returns `None` if the slice is empty.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut slice: &[_] = &['a', 'b', 'c'];
    /// let last = slice.split_off_last().unwrap();
    ///
    /// assert_eq!(slice, &['a', 'b']);
    /// assert_eq!(last, &'c');
    /// ```
    #[inline]
    #[stable(feature = "slice_take", since = "1.87.0")]
    #[rustc_const_unstable(feature = "const_split_off_first_last", issue = "138539")]
    pub const fn split_off_last<'a>(self: &mut &'a Self) -> Option<&'a T> {
        // FIXME(const-hack): Use `?` when available in const instead of `let-else`.
        let Some((last, rem)) = self.split_last() else { return None };
        *self = rem;
        Some(last)
    }

    /// Removes the last element of the slice and returns a mutable
    /// reference to it.
    ///
    /// Returns `None` if the slice is empty.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut slice: &mut [_] = &mut ['a', 'b', 'c'];
    /// let last = slice.split_off_last_mut().unwrap();
    /// *last = 'd';
    ///
    /// assert_eq!(slice, &['a', 'b']);
    /// assert_eq!(last, &'d');
    /// ```
    #[inline]
    #[stable(feature = "slice_take", since = "1.87.0")]
    #[rustc_const_unstable(feature = "const_split_off_first_last", issue = "138539")]
    pub const fn split_off_last_mut<'a>(self: &mut &'a mut Self) -> Option<&'a mut T> {
        // FIXME(const-hack): Use `mem::take` and `?` when available in const.
        // Original: `mem::take(self).split_last_mut()?`
        let Some((last, rem)) = mem::replace(self, &mut []).split_last_mut() else { return None };
        *self = rem;
        Some(last)
    }

    /// Returns mutable references to many indices at once, without doing any checks.
    ///
    /// An index can be either a `usize`, a [`Range`] or a [`RangeInclusive`]. Note
    /// that this method takes an array, so all indices must be of the same type.
    /// If passed an array of `usize`s this method gives back an array of mutable references
    /// to single elements, while if passed an array of ranges it gives back an array of
    /// mutable references to slices.
    ///
    /// For a safe alternative see [`get_disjoint_mut`].
    ///
    /// # Safety
    ///
    /// Calling this method with overlapping or out-of-bounds indices is *[undefined behavior]*
    /// even if the resulting references are not used.
    ///
    /// # Examples
    ///
    /// ```
    /// let x = &mut [1, 2, 4];
    ///
    /// unsafe {
    ///     let [a, b] = x.get_disjoint_unchecked_mut([0, 2]);
    ///     *a *= 10;
    ///     *b *= 100;
    /// }
    /// assert_eq!(x, &[10, 2, 400]);
    ///
    /// unsafe {
    ///     let [a, b] = x.get_disjoint_unchecked_mut([0..1, 1..3]);
    ///     a[0] = 8;
    ///     b[0] = 88;
    ///     b[1] = 888;
    /// }
    /// assert_eq!(x, &[8, 88, 888]);
    ///
    /// unsafe {
    ///     let [a, b] = x.get_disjoint_unchecked_mut([1..=2, 0..=0]);
    ///     a[0] = 11;
    ///     a[1] = 111;
    ///     b[0] = 1;
    /// }
    /// assert_eq!(x, &[1, 11, 111]);
    /// ```
    ///
    /// [`get_disjoint_mut`]: slice::get_disjoint_mut
    /// [undefined behavior]: https://doc.rust-lang.org/reference/behavior-considered-undefined.html
    #[stable(feature = "get_many_mut", since = "1.86.0")]
    #[inline]
    #[track_caller]
    #[cfg_attr(rapx, rapx::verify)]
    #[cfg_attr(rapx, rapx::requires(InBound(self, indices)))]
    #[cfg_attr(rapx, rapx::requires(NonOverlap(indices)))]
    #[requires(verify::kani_disjoint_valid(&indices, self.len()))]
    pub unsafe fn get_disjoint_unchecked_mut<I, const N: usize>(
        &mut self,
        indices: [I; N],
    ) -> [&mut I::Output; N]
    where
        I: GetDisjointMutIndex + SliceIndex<Self>,
    {
        // NB: This implementation is written as it is because any variation of
        // `indices.map(|i| self.get_unchecked_mut(i))` would make miri unhappy,
        // or generate worse code otherwise. This is also why we need to go
        // through a raw pointer here.
        let slice: *mut [T] = self;
        let mut arr: MaybeUninit<[&mut I::Output; N]> = MaybeUninit::uninit();
        let arr_ptr = arr.as_mut_ptr();

        // SAFETY: We expect `indices` to contain disjunct values that are
        // in bounds of `self`.
        unsafe {
            #[cfg_attr(rapx, rapx::loops::invariant(i <= N))]
            for i in 0..N {
                let idx = indices.get_unchecked(i).clone();
                arr_ptr.cast::<&mut I::Output>().add(i).write(&mut *slice.get_unchecked_mut(idx));
            }
            arr.assume_init()
        }
    }

    /// Returns mutable references to many indices at once.
    ///
    /// An index can be either a `usize`, a [`Range`] or a [`RangeInclusive`]. Note
    /// that this method takes an array, so all indices must be of the same type.
    /// If passed an array of `usize`s this method gives back an array of mutable references
    /// to single elements, while if passed an array of ranges it gives back an array of
    /// mutable references to slices.
    ///
    /// Returns an error if any index is out-of-bounds, or if there are overlapping indices.
    /// An empty range is not considered to overlap if it is located at the beginning or at
    /// the end of another range, but is considered to overlap if it is located in the middle.
    ///
    /// This method does a O(n^2) check to check that there are no overlapping indices, so be careful
    /// when passing many indices.
    ///
    /// # Examples
    ///
    /// ```
    /// let v = &mut [1, 2, 3];
    /// if let Ok([a, b]) = v.get_disjoint_mut([0, 2]) {
    ///     *a = 413;
    ///     *b = 612;
    /// }
    /// assert_eq!(v, &[413, 2, 612]);
    ///
    /// if let Ok([a, b]) = v.get_disjoint_mut([0..1, 1..3]) {
    ///     a[0] = 8;
    ///     b[0] = 88;
    ///     b[1] = 888;
    /// }
    /// assert_eq!(v, &[8, 88, 888]);
    ///
    /// if let Ok([a, b]) = v.get_disjoint_mut([1..=2, 0..=0]) {
    ///     a[0] = 11;
    ///     a[1] = 111;
    ///     b[0] = 1;
    /// }
    /// assert_eq!(v, &[1, 11, 111]);
    /// ```
    #[stable(feature = "get_many_mut", since = "1.86.0")]
    #[inline]
    #[cfg_attr(rapx, rapx::verify)]
    pub fn get_disjoint_mut<I, const N: usize>(
        &mut self,
        indices: [I; N],
    ) -> Result<[&mut I::Output; N], GetDisjointMutError>
    where
        I: GetDisjointMutIndex + SliceIndex<Self>,
    {
        get_disjoint_check_valid(&indices, self.len())?;
        // SAFETY: The `get_disjoint_check_valid()` call checked that all indices
        // are disjunct and in bounds.
        unsafe { Ok(self.get_disjoint_unchecked_mut(indices)) }
    }

    /// Returns the index that an element reference points to.
    ///
    /// Returns `None` if `element` does not point to the start of an element within the slice.
    ///
    /// This method is useful for extending slice iterators like [`slice::split`].
    ///
    /// Note that this uses pointer arithmetic and **does not compare elements**.
    /// To find the index of an element via comparison, use
    /// [`.iter().position()`](crate::iter::Iterator::position) instead.
    ///
    /// # Panics
    /// Panics if `T` is zero-sized.
    ///
    /// # Examples
    /// Basic usage:
    /// ```
    /// let nums: &[u32] = &[1, 7, 1, 1];
    /// let num = &nums[2];
    ///
    /// assert_eq!(num, &1);
    /// assert_eq!(nums.element_offset(num), Some(2));
    /// ```
    /// Returning `None` with an unaligned element:
    /// ```
    /// let arr: &[[u32; 2]] = &[[0, 1], [2, 3]];
    /// let flat_arr: &[u32] = arr.as_flattened();
    ///
    /// let ok_elm: &[u32; 2] = flat_arr[0..2].try_into().unwrap();
    /// let weird_elm: &[u32; 2] = flat_arr[1..3].try_into().unwrap();
    ///
    /// assert_eq!(ok_elm, &[0, 1]);
    /// assert_eq!(weird_elm, &[1, 2]);
    ///
    /// assert_eq!(arr.element_offset(ok_elm), Some(0)); // Points to element 0
    /// assert_eq!(arr.element_offset(weird_elm), None); // Points between element 0 and 1
    /// ```
    #[must_use]
    #[stable(feature = "element_offset", since = "1.94.0")]
    pub fn element_offset(&self, element: &T) -> Option<usize> {
        if T::IS_ZST {
            panic!("elements are zero-sized");
        }

        let self_start = self.as_ptr().addr();
        let elem_start = ptr::from_ref(element).addr();

        let byte_offset = elem_start.wrapping_sub(self_start);

        if !byte_offset.is_multiple_of(size_of::<T>()) {
            return None;
        }

        let offset = byte_offset / size_of::<T>();

        if offset < self.len() { Some(offset) } else { None }
    }

    /// Returns the range of indices that a subslice points to.
    ///
    /// Returns `None` if `subslice` does not point within the slice or if it is not aligned with the
    /// elements in the slice.
    ///
    /// This method **does not compare elements**. Instead, this method finds the location in the slice that
    /// `subslice` was obtained from. To find the index of a subslice via comparison, instead use
    /// [`.windows()`](slice::windows)[`.position()`](crate::iter::Iterator::position).
    ///
    /// This method is useful for extending slice iterators like [`slice::split`].
    ///
    /// Note that this may return a false positive (either `Some(0..0)` or `Some(self.len()..self.len())`)
    /// if `subslice` has a length of zero and points to the beginning or end of another, separate, slice.
    ///
    /// # Panics
    /// Panics if `T` is zero-sized.
    ///
    /// # Examples
    /// Basic usage:
    /// ```
    /// use core::range::Range;
    ///
    /// let nums = &[0, 5, 10, 0, 0, 5];
    ///
    /// let mut iter = nums
    ///     .split(|t| *t == 0)
    ///     .map(|n| nums.subslice_range(n).unwrap());
    ///
    /// assert_eq!(iter.next(), Some(Range { start: 0, end: 0 }));
    /// assert_eq!(iter.next(), Some(Range { start: 1, end: 3 }));
    /// assert_eq!(iter.next(), Some(Range { start: 4, end: 4 }));
    /// assert_eq!(iter.next(), Some(Range { start: 5, end: 6 }));
    /// ```
    /// Returning `None` with a slice not aligned to the elements of the base array:
    /// ```
    /// use core::range::Range;
    /// use core::slice::from_ref;
    ///
    /// let arr: &[[u8; 4]] = &[[0, 1, 2, 3], [4, 5, 6, 7]];
    /// let flattened: &[u8] = arr.as_flattened();
    ///
    /// // This sub-slice is aligned with the first element of `arr`:
    /// // &[[0, 1, 2, 3], [4, 5, 6, 7]]
    /// // &[[0, 1, 2, 3]]
    /// let aligned_elem: &[u8; 4] = flattened[0..4].try_into().unwrap();
    /// let aligned_slice: &[[u8; 4]] = from_ref(aligned_elem);
    ///
    /// // `aligned_slice` is `&arr[0..1]`
    /// assert_eq!(arr.subslice_range(aligned_slice), Some(Range { start: 0, end: 1 }));
    ///
    /// // This sub-slice is **not** aligned to the elements of `arr`, despite pointing inside it:
    /// // &[[0, 1, 2, 3], [4, 5, 6, 7]]
    /// //    &[[1, 2, 3,   4]]
    /// let misaligned_elem: &[u8; 4] = flattened[1..5].try_into().unwrap();
    /// let misaligned_slice: &[[u8; 4]] = from_ref(misaligned_elem);
    ///
    /// // `misaligned_slice` has no corresponding slice of `arr`
    /// assert_eq!(arr.subslice_range(misaligned_slice), None);
    /// ```
    #[must_use]
    #[stable(feature = "substr_range", since = "1.98.0")]
    pub fn subslice_range(&self, subslice: &[T]) -> Option<core::range::Range<usize>> {
        if T::IS_ZST {
            panic!("elements are zero-sized");
        }

        let self_start = self.as_ptr().addr();
        let subslice_start = subslice.as_ptr().addr();

        let byte_start = subslice_start.wrapping_sub(self_start);

        if !byte_start.is_multiple_of(size_of::<T>()) {
            return None;
        }

        let start = byte_start / size_of::<T>();
        let end = start.wrapping_add(subslice.len());

        if start <= self.len() && end <= self.len() {
            Some(core::range::Range { start, end })
        } else {
            None
        }
    }

    /// Returns the same slice `&[T]`.
    ///
    /// This method is redundant when used directly on `&[T]`, but
    /// it helps dereferencing other "container" types to slices,
    /// for example `Box<[T]>` or `Arc<[T]>`.
    #[inline]
    #[unstable(feature = "str_as_str", issue = "130366")]
    pub const fn as_slice(&self) -> &[T] {
        self
    }

    /// Returns the same slice `&mut [T]`.
    ///
    /// This method is redundant when used directly on `&mut [T]`, but
    /// it helps dereferencing other "container" types to slices,
    /// for example `Box<[T]>` or `MutexGuard<[T]>`.
    #[inline]
    #[unstable(feature = "str_as_str", issue = "130366")]
    pub const fn as_mut_slice(&mut self) -> &mut [T] {
        self
    }
}

impl<T> [MaybeUninit<T>] {
    /// Transmutes the mutable uninitialized slice to a mutable uninitialized slice of
    /// another type, ensuring alignment of the types is maintained.
    ///
    /// This is a safe wrapper around [`slice::align_to_mut`], so inherits the same
    /// guarantees as that method.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(align_to_uninit_mut)]
    /// use std::mem::MaybeUninit;
    ///
    /// pub struct BumpAllocator<'scope> {
    ///     memory: &'scope mut [MaybeUninit<u8>],
    /// }
    ///
    /// impl<'scope> BumpAllocator<'scope> {
    ///     pub fn new(memory: &'scope mut [MaybeUninit<u8>]) -> Self {
    ///         Self { memory }
    ///     }
    ///     pub fn try_alloc_uninit<T>(&mut self) -> Option<&'scope mut MaybeUninit<T>> {
    ///         let first_end = self.memory.as_ptr().align_offset(align_of::<T>()) + size_of::<T>();
    ///         let prefix = self.memory.split_off_mut(..first_end)?;
    ///         Some(&mut prefix.align_to_uninit_mut::<T>().1[0])
    ///     }
    ///     pub fn try_alloc_u32(&mut self, value: u32) -> Option<&'scope mut u32> {
    ///         let uninit = self.try_alloc_uninit()?;
    ///         Some(uninit.write(value))
    ///     }
    /// }
    ///
    /// let mut memory = [MaybeUninit::<u8>::uninit(); 10];
    /// let mut allocator = BumpAllocator::new(&mut memory);
    /// let v = allocator.try_alloc_u32(42);
    /// assert_eq!(v, Some(&mut 42));
    /// ```
    #[unstable(feature = "align_to_uninit_mut", issue = "139062")]
    #[inline]
    #[must_use]
    pub fn align_to_uninit_mut<U>(&mut self) -> (&mut Self, &mut [MaybeUninit<U>], &mut Self) {
        // SAFETY: `MaybeUninit` is transparent. Correct size and alignment are guaranteed by
        // `align_to_mut` itself. Therefore the only thing that we have to ensure for a safe
        // `transmute` is that the values are valid for the types involved. But for `MaybeUninit`
        // any values are valid, so this operation is safe.
        unsafe { self.align_to_mut() }
    }
}

impl<T, const N: usize> [[T; N]] {
    /// Takes a `&[[T; N]]`, and flattens it to a `&[T]`.
    ///
    /// For the opposite operation, see [`as_chunks`] and [`as_rchunks`].
    ///
    /// [`as_chunks`]: slice::as_chunks
    /// [`as_rchunks`]: slice::as_rchunks
    ///
    /// # Panics
    ///
    /// This panics if the length of the resulting slice would overflow a `usize`.
    ///
    /// This is only possible when flattening a slice of arrays of zero-sized
    /// types, and thus tends to be irrelevant in practice. If
    /// `size_of::<T>() > 0`, this will never panic.
    ///
    /// # Examples
    ///
    /// ```
    /// assert_eq!([[1, 2, 3], [4, 5, 6]].as_flattened(), &[1, 2, 3, 4, 5, 6]);
    ///
    /// assert_eq!(
    ///     [[1, 2, 3], [4, 5, 6]].as_flattened(),
    ///     [[1, 2], [3, 4], [5, 6]].as_flattened(),
    /// );
    ///
    /// let slice_of_empty_arrays: &[[i32; 0]] = &[[], [], [], [], []];
    /// assert!(slice_of_empty_arrays.as_flattened().is_empty());
    ///
    /// let empty_slice_of_arrays: &[[u32; 10]] = &[];
    /// assert!(empty_slice_of_arrays.as_flattened().is_empty());
    /// ```
    #[stable(feature = "slice_flatten", since = "1.80.0")]
    #[rustc_const_stable(feature = "const_slice_flatten", since = "1.87.0")]
    #[cfg_attr(rapx, rapx::verify)]
    #[cfg_attr(rapx, rapx::requires(ValidTransmute([T; N], T)))]
    pub const fn as_flattened(&self) -> &[T] {
        let len = if T::IS_ZST {
            self.len().checked_mul(N).expect("slice len overflow")
        } else {
            // SAFETY: `self.len() * N` cannot overflow because `self` is
            // already in the address space.
            unsafe { self.len().unchecked_mul(N) }
        };
        // SAFETY: `[T]` is layout-identical to `[T; N]`
        unsafe { from_raw_parts(self.as_ptr().cast(), len) }
    }

    /// Takes a `&mut [[T; N]]`, and flattens it to a `&mut [T]`.
    ///
    /// For the opposite operation, see [`as_chunks_mut`] and [`as_rchunks_mut`].
    ///
    /// [`as_chunks_mut`]: slice::as_chunks_mut
    /// [`as_rchunks_mut`]: slice::as_rchunks_mut
    ///
    /// # Panics
    ///
    /// This panics if the length of the resulting slice would overflow a `usize`.
    ///
    /// This is only possible when flattening a slice of arrays of zero-sized
    /// types, and thus tends to be irrelevant in practice. If
    /// `size_of::<T>() > 0`, this will never panic.
    ///
    /// # Examples
    ///
    /// ```
    /// fn add_5_to_all(slice: &mut [i32]) {
    ///     for i in slice {
    ///         *i += 5;
    ///     }
    /// }
    ///
    /// let mut array = [[1, 2, 3], [4, 5, 6], [7, 8, 9]];
    /// add_5_to_all(array.as_flattened_mut());
    /// assert_eq!(array, [[6, 7, 8], [9, 10, 11], [12, 13, 14]]);
    /// ```
    #[stable(feature = "slice_flatten", since = "1.80.0")]
    #[rustc_const_stable(feature = "const_slice_flatten", since = "1.87.0")]
    #[cfg_attr(rapx, rapx::verify)]
    #[cfg_attr(rapx, rapx::requires(ValidTransmute([T; N], T)))]
    pub const fn as_flattened_mut(&mut self) -> &mut [T] {
        let len = if T::IS_ZST {
            self.len().checked_mul(N).expect("slice len overflow")
        } else {
            // SAFETY: `self.len() * N` cannot overflow because `self` is
            // already in the address space.
            unsafe { self.len().unchecked_mul(N) }
        };
        // SAFETY: `[T]` is layout-identical to `[T; N]`
        unsafe { from_raw_parts_mut(self.as_mut_ptr().cast(), len) }
    }
}

impl [f32] {
    /// Sorts the slice of floats.
    ///
    /// This sort is in-place (i.e. does not allocate), *O*(*n* \* log(*n*)) worst-case, and uses
    /// the ordering defined by [`f32::total_cmp`].
    ///
    /// # Current implementation
    ///
    /// This uses the same sorting algorithm as [`sort_unstable_by`](slice::sort_unstable_by).
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(sort_floats)]
    /// let mut v = [2.6, -5e-8, f32::NAN, 8.29, f32::INFINITY, -1.0, 0.0, -f32::INFINITY, -0.0];
    ///
    /// v.sort_floats();
    /// let sorted = [-f32::INFINITY, -1.0, -5e-8, -0.0, 0.0, 2.6, 8.29, f32::INFINITY, f32::NAN];
    /// assert_eq!(&v[..8], &sorted[..8]);
    /// assert!(v[8].is_nan());
    /// ```
    #[unstable(feature = "sort_floats", issue = "93396")]
    #[inline]
    pub fn sort_floats(&mut self) {
        self.sort_unstable_by(f32::total_cmp);
    }
}

impl [f64] {
    /// Sorts the slice of floats.
    ///
    /// This sort is in-place (i.e. does not allocate), *O*(*n* \* log(*n*)) worst-case, and uses
    /// the ordering defined by [`f64::total_cmp`].
    ///
    /// # Current implementation
    ///
    /// This uses the same sorting algorithm as [`sort_unstable_by`](slice::sort_unstable_by).
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(sort_floats)]
    /// let mut v = [2.6, -5e-8, f64::NAN, 8.29, f64::INFINITY, -1.0, 0.0, -f64::INFINITY, -0.0];
    ///
    /// v.sort_floats();
    /// let sorted = [-f64::INFINITY, -1.0, -5e-8, -0.0, 0.0, 2.6, 8.29, f64::INFINITY, f64::NAN];
    /// assert_eq!(&v[..8], &sorted[..8]);
    /// assert!(v[8].is_nan());
    /// ```
    #[unstable(feature = "sort_floats", issue = "93396")]
    #[inline]
    pub fn sort_floats(&mut self) {
        self.sort_unstable_by(f64::total_cmp);
    }
}

/// Copies `src` to `dest`.
///
/// # Safety
/// `T` must implement one of `Copy` or `TrivialClone`.
#[track_caller]
#[cfg_attr(rapx, rapx::verify)]
#[cfg_attr(rapx, rapx::requires(any(Trait(T, Copy), Trait(T, TrivialClone))))]
const unsafe fn copy_from_slice_impl<T: Clone>(dest: &mut [T], src: &[T]) {
    // The panic code path was put into a cold function to not bloat the
    // call site.
    #[cfg_attr(not(panic = "immediate-abort"), inline(never), cold)]
    #[cfg_attr(panic = "immediate-abort", inline)]
    #[track_caller]
    const fn len_mismatch_fail(dst_len: usize, src_len: usize) -> ! {
        const_panic!(
            "copy_from_slice: source slice length does not match destination slice length",
            "copy_from_slice: source slice length ({src_len}) does not match destination slice length ({dst_len})",
            src_len: usize,
            dst_len: usize,
        )
    }

    if dest.len() != src.len() {
        len_mismatch_fail(dest.len(), src.len());
    }

    // SAFETY: `self` is valid for `self.len()` elements by definition, and `src` was
    // checked to have the same length. The slices cannot overlap because
    // mutable references are exclusive.
    unsafe {
        ptr::copy_nonoverlapping(src.as_ptr(), dest.as_mut_ptr(), dest.len());
    }
}

#[rustc_const_unstable(feature = "const_clone", issue = "142757")]
const trait CloneFromSpec<T> {
    fn spec_clone_from(&mut self, src: &[T])
    where
        T: [const] Destruct;
}

#[rustc_const_unstable(feature = "const_clone", issue = "142757")]
const impl<T> CloneFromSpec<T> for [T]
where
    T: [const] Clone + [const] Destruct,
{
    #[track_caller]
    default fn spec_clone_from(&mut self, src: &[T]) {
        assert!(self.len() == src.len(), "destination and source slices have different lengths");
        // NOTE: We need to explicitly slice them to the same length
        // to make it easier for the optimizer to elide bounds checking.
        // But since it can't be relied on we also have an explicit specialization for T: Copy.
        let len = self.len();
        let src = &src[..len];
        for i in 0..len {
            self[i].clone_from(&src[i]);
        }
    }
}

#[rustc_const_unstable(feature = "const_clone", issue = "142757")]
const impl<T> CloneFromSpec<T> for [T]
where
    T: [const] TrivialClone + [const] Destruct,
{
    #[track_caller]
    fn spec_clone_from(&mut self, src: &[T]) {
        // SAFETY: `T` implements `TrivialClone`.
        unsafe {
            copy_from_slice_impl(self, src);
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_const_unstable(feature = "const_default", issue = "143894")]
const impl<T> Default for &[T] {
    /// Creates an empty slice.
    fn default() -> Self {
        &[]
    }
}

#[stable(feature = "mut_slice_default", since = "1.5.0")]
#[rustc_const_unstable(feature = "const_default", issue = "143894")]
const impl<T> Default for &mut [T] {
    /// Creates a mutable empty slice.
    fn default() -> Self {
        &mut []
    }
}

#[unstable(feature = "slice_pattern", issue = "none", reason = "stopgap trait for slice patterns")]
/// Patterns in slices - currently, only used by `strip_prefix` and `strip_suffix`.  At a future
/// point, we hope to generalise `core::str::Pattern` (which at the time of writing is limited to
/// `str`) to slices, and then this trait will be replaced or abolished.
pub trait SlicePattern {
    /// The element type of the slice being matched on.
    type Item;

    /// Currently, the consumers of `SlicePattern` need a slice.
    fn as_slice(&self) -> &[Self::Item];
}

#[stable(feature = "slice_strip", since = "1.51.0")]
impl<T> SlicePattern for [T] {
    type Item = T;

    #[inline]
    fn as_slice(&self) -> &[Self::Item] {
        self
    }
}

#[stable(feature = "slice_strip", since = "1.51.0")]
impl<T, const N: usize> SlicePattern for [T; N] {
    type Item = T;

    #[inline]
    fn as_slice(&self) -> &[Self::Item] {
        self
    }
}

/// This checks every index against each other, and against `len`.
///
/// This will do `binomial(N + 1, 2) = N * (N + 1) / 2 = 0, 1, 3, 6, 10, ..`
/// comparison operations.
#[inline]
#[cfg_attr(rapx, rapx::verify)]
fn get_disjoint_check_valid<I: GetDisjointMutIndex, const N: usize>(
    indices: &[I; N],
    len: usize,
) -> Result<(), GetDisjointMutError> {
    // NB: The optimizer should inline the loops into a sequence
    // of instructions without additional branching.
    for (i, idx) in indices.iter().enumerate() {
        if !idx.is_in_bounds(len) {
            return Err(GetDisjointMutError::IndexOutOfBounds);
        }
        for idx2 in &indices[..i] {
            if idx.is_overlapping(idx2) {
                return Err(GetDisjointMutError::OverlappingIndices);
            }
        }
    }
    Ok(())
}

/// The error type returned by [`get_disjoint_mut`][`slice::get_disjoint_mut`].
///
/// It indicates one of two possible errors:
/// - An index is out-of-bounds.
/// - The same index appeared multiple times in the array
///   (or different but overlapping indices when ranges are provided).
///
/// # Examples
///
/// ```
/// use std::slice::GetDisjointMutError;
///
/// let v = &mut [1, 2, 3];
/// assert_eq!(v.get_disjoint_mut([0, 999]), Err(GetDisjointMutError::IndexOutOfBounds));
/// assert_eq!(v.get_disjoint_mut([1, 1]), Err(GetDisjointMutError::OverlappingIndices));
/// ```
#[stable(feature = "get_many_mut", since = "1.86.0")]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GetDisjointMutError {
    /// An index provided was out-of-bounds for the slice.
    IndexOutOfBounds,
    /// Two indices provided were overlapping.
    OverlappingIndices,
}

#[stable(feature = "get_many_mut", since = "1.86.0")]
impl fmt::Display for GetDisjointMutError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let msg = match self {
            GetDisjointMutError::IndexOutOfBounds => "an index is out of bounds",
            GetDisjointMutError::OverlappingIndices => "there were overlapping indices",
        };
        fmt::Display::fmt(msg, f)
    }
}

/// A helper trait for `<[T]>::get_disjoint_mut()`.
///
/// # Safety
///
/// If `is_in_bounds()` returns `true` and `is_overlapping()` returns `false`,
/// it must be safe to index the slice with the indices.
#[unstable(feature = "get_disjoint_mut_helpers", issue = "none")]
pub impl(self) unsafe trait GetDisjointMutIndex: Clone {
    /// Returns `true` if `self` is in bounds for `len` slice elements.
    #[unstable(feature = "get_disjoint_mut_helpers", issue = "none")]
    fn is_in_bounds(&self, len: usize) -> bool;

    /// Returns `true` if `self` overlaps with `other`.
    ///
    /// Note that we don't consider zero-length ranges to overlap at the beginning or the end,
    /// but do consider them to overlap in the middle.
    #[unstable(feature = "get_disjoint_mut_helpers", issue = "none")]
    fn is_overlapping(&self, other: &Self) -> bool;
}

#[unstable(feature = "get_disjoint_mut_helpers", issue = "none")]
// SAFETY: We implement `is_in_bounds()` and `is_overlapping()` correctly.
unsafe impl GetDisjointMutIndex for usize {
    #[inline]
    fn is_in_bounds(&self, len: usize) -> bool {
        *self < len
    }

    #[inline]
    fn is_overlapping(&self, other: &Self) -> bool {
        *self == *other
    }
}

#[unstable(feature = "get_disjoint_mut_helpers", issue = "none")]
// SAFETY: We implement `is_in_bounds()` and `is_overlapping()` correctly.
unsafe impl GetDisjointMutIndex for Range<usize> {
    #[inline]
    fn is_in_bounds(&self, len: usize) -> bool {
        (self.start <= self.end) & (self.end <= len)
    }

    #[inline]
    fn is_overlapping(&self, other: &Self) -> bool {
        (self.start < other.end) & (other.start < self.end)
    }
}

#[unstable(feature = "get_disjoint_mut_helpers", issue = "none")]
// SAFETY: We implement `is_in_bounds()` and `is_overlapping()` correctly.
unsafe impl GetDisjointMutIndex for RangeInclusive<usize> {
    #[inline]
    fn is_in_bounds(&self, len: usize) -> bool {
        (self.start <= self.end) & (self.end < len)
    }

    #[inline]
    fn is_overlapping(&self, other: &Self) -> bool {
        (self.start <= other.end) & (other.start <= self.end)
    }
}

#[unstable(feature = "get_disjoint_mut_helpers", issue = "none")]
// SAFETY: We implement `is_in_bounds()` and `is_overlapping()` correctly.
unsafe impl GetDisjointMutIndex for range::Range<usize> {
    #[inline]
    fn is_in_bounds(&self, len: usize) -> bool {
        Range::from(*self).is_in_bounds(len)
    }

    #[inline]
    fn is_overlapping(&self, other: &Self) -> bool {
        Range::from(*self).is_overlapping(&Range::from(*other))
    }
}

#[unstable(feature = "get_disjoint_mut_helpers", issue = "none")]
// SAFETY: We implement `is_in_bounds()` and `is_overlapping()` correctly.
unsafe impl GetDisjointMutIndex for range::RangeInclusive<usize> {
    #[inline]
    fn is_in_bounds(&self, len: usize) -> bool {
        RangeInclusive::from(*self).is_in_bounds(len)
    }

    #[inline]
    fn is_overlapping(&self, other: &Self) -> bool {
        RangeInclusive::from(*self).is_overlapping(&RangeInclusive::from(*other))
    }
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    use super::*;
    use crate::cmp::min;
    use crate::index::{Clamp, Last};
    use crate::num::NonZero;
    use crate::ops;

    //generates proof_of_contract harness for align_to given the T (src) and U (dst) types
    macro_rules! proof_of_contract_for_align_to {
        ($harness:ident, $src:ty, $dst:ty) => {
            #[kani::proof_for_contract(<[$src]>::align_to)]
            fn $harness() {
                const ARR_SIZE: usize = 100;
                let src_arr: [$src; ARR_SIZE] = kani::any();
                let src_slice = kani::slice::any_slice_of_array(&src_arr);
                let dst_slice = unsafe { src_slice.align_to::<$dst>() };
            }
        };
    }

    //generates harnesses for align_to where T is a given src type and U is one of the main primitives
    macro_rules! gen_align_to_harnesses {
        ($mod_name:ident, $src_type:ty) => {
            mod $mod_name {
                use super::*;

                proof_of_contract_for_align_to!(align_to_u8, $src_type, u8);
                proof_of_contract_for_align_to!(align_to_u16, $src_type, u16);
                proof_of_contract_for_align_to!(align_to_u32, $src_type, u32);
                proof_of_contract_for_align_to!(align_to_u64, $src_type, u64);
                proof_of_contract_for_align_to!(align_to_u128, $src_type, u128);
                proof_of_contract_for_align_to!(align_to_bool, $src_type, bool);
                proof_of_contract_for_align_to!(align_to_char, $src_type, char);
                proof_of_contract_for_align_to!(align_to_unit, $src_type, ());
            }
        };
    }

    gen_align_to_harnesses!(align_to_from_u8, u8);
    gen_align_to_harnesses!(align_to_from_u16, u16);
    gen_align_to_harnesses!(align_to_from_u32, u32);
    gen_align_to_harnesses!(align_to_from_u64, u64);
    gen_align_to_harnesses!(align_to_from_u128, u128);
    gen_align_to_harnesses!(align_to_from_bool, bool);
    gen_align_to_harnesses!(align_to_from_char, char);
    gen_align_to_harnesses!(align_to_from_unit, ());

    //generates proof_of_contract harness for align_to_mut given the T (src) and U (dst) types
    macro_rules! proof_of_contract_for_align_to_mut {
        ($harness:ident, $src:ty, $dst:ty) => {
            #[kani::proof_for_contract(<[$src]>::align_to_mut)]
            fn $harness() {
                const ARR_SIZE: usize = 100;
                let mut src_arr: [$src; ARR_SIZE] = kani::any();
                let src_slice = kani::slice::any_slice_of_array_mut(&mut src_arr);
                let dst_slice = unsafe { src_slice.align_to_mut::<$dst>() };
            }
        };
    }

    //generates harnesses between a given src type and all the main primitives
    macro_rules! gen_align_to_mut_harnesses {
        ($mod_name:ident, $src_type:ty) => {
            mod $mod_name {
                use super::*;

                proof_of_contract_for_align_to_mut!(align_to_mut_u8, $src_type, u8);
                proof_of_contract_for_align_to_mut!(align_to_mut_u16, $src_type, u16);
                proof_of_contract_for_align_to_mut!(align_to_mut_u32, $src_type, u32);
                proof_of_contract_for_align_to_mut!(align_to_mut_u64, $src_type, u64);
                proof_of_contract_for_align_to_mut!(align_to_mut_u128, $src_type, u128);
                proof_of_contract_for_align_to_mut!(align_to_mut_bool, $src_type, bool);
                proof_of_contract_for_align_to_mut!(align_to_mut_char, $src_type, char);
                proof_of_contract_for_align_to_mut!(align_to_mut_unit, $src_type, ());
            }
        };
    }

    gen_align_to_mut_harnesses!(align_to_mut_from_u8, u8);
    gen_align_to_mut_harnesses!(align_to_mut_from_u16, u16);
    gen_align_to_mut_harnesses!(align_to_mut_from_u32, u32);
    gen_align_to_mut_harnesses!(align_to_mut_from_u64, u64);
    gen_align_to_mut_harnesses!(align_to_mut_from_u128, u128);
    gen_align_to_mut_harnesses!(align_to_mut_from_bool, bool);
    gen_align_to_mut_harnesses!(align_to_mut_from_char, char);
    gen_align_to_mut_harnesses!(align_to_mut_from_unit, ());

    mod align_to_nontrivial_layouts {
        use super::*;

        proof_of_contract_for_align_to!(align_to_arr3_u16, [u8; 3], u16);
        proof_of_contract_for_align_to_mut!(align_to_mut_arr3_u16, [u8; 3], u16);
        proof_of_contract_for_align_to!(align_to_u32_u16x3, u32, [u16; 3]);
        proof_of_contract_for_align_to_mut!(align_to_mut_u32_u16x3, u32, [u16; 3]);

        #[repr(align(2))]
        struct AlignedBytes([u8; 9]);

        #[kani::proof_for_contract(<[[u8; 2]]>::align_to)]
        fn align_to_arr2_u16() {
            let bytes = AlignedBytes(kani::any());
            let start = usize::from(kani::any::<bool>());
            let len = kani::any_where(|len| *len <= 4);
            // SAFETY: At most 8 initialized bytes remain in bounds at either offset, and
            // [u8; 2] has byte alignment.
            let src = unsafe { from_raw_parts(bytes.0.as_ptr().add(start).cast::<[u8; 2]>(), len) };
            // SAFETY: Every initialized two-byte pattern is a valid u16.
            let (prefix, middle, suffix) = unsafe { src.align_to::<u16>() };
            kani::cover(start == 0 && !middle.is_empty(), "even offset produces a middle slice");
            kani::cover(
                start == 1 && !prefix.is_empty() && middle.is_empty() && suffix.is_empty(),
                "odd offset cannot reach u16 alignment",
            );
        }

        #[kani::proof_for_contract(<[[u8; 2]]>::align_to_mut)]
        fn align_to_mut_arr2_u16() {
            let mut bytes = AlignedBytes(kani::any());
            let start = usize::from(kani::any::<bool>());
            let len = kani::any_where(|len| *len <= 4);
            // SAFETY: At most 8 initialized bytes remain in bounds at either offset, and
            // [u8; 2] has byte alignment. The buffer is exclusively borrowed.
            let src = unsafe {
                from_raw_parts_mut(bytes.0.as_mut_ptr().add(start).cast::<[u8; 2]>(), len)
            };
            // SAFETY: The two types admit every initialized two-byte pattern, including writes.
            let (prefix, middle, suffix) = unsafe { src.align_to_mut::<u16>() };
            kani::cover(start == 0 && !middle.is_empty(), "even offset produces a middle slice");
            kani::cover(
                start == 1 && !prefix.is_empty() && middle.is_empty() && suffix.is_empty(),
                "odd offset cannot reach u16 alignment",
            );
        }
    }

    #[kani::proof]
    fn check_reverse() {
        let mut a: [u8; 100] = kani::any();
        a.reverse();
    }

    // -------------------------------------------------------------------------
    // copy_from_slice: safety harnesses use a nondeterministic `len <= N`; value
    // harnesses assert equality at one nondeterministic index over fixed `N`
    // (the `check_copy_untyped` idiom in `intrinsics`). Fixed length is required:
    // a symbolic index after a symbolic-length copy exceeds the memcpy model.
    macro_rules! check_copy_from_slice_for {
        ($safety:ident, $value:ident, $ty:ty) => {
            #[kani::proof_for_contract(<[$ty]>::copy_from_slice)]
            fn $safety() {
                const N: usize = 32;
                let src_arr: [$ty; N] = kani::any();
                let mut dst_arr: [$ty; N] = kani::any();
                let len = kani::any_where(|l: &usize| *l <= N);
                let src = &src_arr[..len];
                let dst = &mut dst_arr[..len];
                kani::cover(len > 0, "copy_from_slice copies a non-empty slice");
                dst.copy_from_slice(src);
            }

            #[kani::proof_for_contract(<[$ty]>::copy_from_slice)]
            fn $value() {
                const N: usize = 32;
                let src_arr: [$ty; N] = kani::any();
                let mut dst_arr: [$ty; N] = kani::any();
                let src = &src_arr[..];
                let dst = &mut dst_arr[..];
                kani::cover(N > 0, "copy_from_slice copies a non-empty slice");
                dst.copy_from_slice(src);
                let i = kani::any_where(|i: &usize| *i < N);
                assert!(dst[i] == src[i], "copy_from_slice preserves elements");
            }
        };
    }

    check_copy_from_slice_for!(check_copy_from_slice_u8, check_copy_from_slice_value_u8, u8);
    check_copy_from_slice_for!(check_copy_from_slice_u16, check_copy_from_slice_value_u16, u16);
    check_copy_from_slice_for!(check_copy_from_slice_u32, check_copy_from_slice_value_u32, u32);
    check_copy_from_slice_for!(check_copy_from_slice_u64, check_copy_from_slice_value_u64, u64);
    check_copy_from_slice_for!(check_copy_from_slice_char, check_copy_from_slice_value_char, char);

    // -------------------------------------------------------------------------
    // Shared unbounded verification infrastructure (`KaniSliceBounds`,
    // `SymbolicSlice<T>`, `SymbolicIndex`, and independent disjointness oracle).
    pub(super) trait KaniSliceBounds {
        fn kani_in_bounds(&self, len: usize) -> bool;
    }

    impl<I> KaniSliceBounds for I {
        default fn kani_in_bounds(&self, _: usize) -> bool {
            panic!("unhandled SliceIndex")
        }
    }

    macro_rules! slice_bounds {
        ($index:ty, |$this:ident, $len:ident| $bounds:expr) => {
            impl KaniSliceBounds for $index {
                fn kani_in_bounds(&self, $len: usize) -> bool {
                    let $this = self;
                    $bounds
                }
            }
        };
    }

    slice_bounds!(usize, |i, len| *i < len);
    slice_bounds!(ops::IndexRange, |r, len| r.end() <= len);
    slice_bounds!(ops::Range<usize>, |r, len| r.start <= r.end && r.end <= len);
    slice_bounds!(range::Range<usize>, |r, len| r.start <= r.end && r.end <= len);
    slice_bounds!(ops::RangeTo<usize>, |r, len| r.end <= len);
    slice_bounds!(ops::RangeFrom<usize>, |r, len| r.start <= len);
    slice_bounds!(range::RangeFrom<usize>, |r, len| r.start <= len);
    slice_bounds!(ops::RangeFull, |_r, _len| true);
    slice_bounds!(ops::RangeInclusive<usize>, |r, len| {
        r.end < len && (r.exhausted || r.start <= r.end + 1)
    });
    slice_bounds!(range::RangeInclusive<usize>, |r, len| { r.last < len && r.start <= r.last + 1 });
    slice_bounds!(ops::RangeToInclusive<usize>, |r, len| r.end < len);
    slice_bounds!(range::RangeToInclusive<usize>, |r, len| r.last < len);
    slice_bounds!((ops::Bound<usize>, ops::Bound<usize>), |r, len| {
        index::try_into_slice_range(len, *r).is_ok()
    });

    slice_bounds!(Clamp<usize>, |_r, len| len > 0);
    slice_bounds!(Clamp<ops::Range<usize>>, |r, len| { min(r.0.start, len) <= min(r.0.end, len) });
    slice_bounds!(Clamp<range::Range<usize>>, |r, len| {
        min(r.0.start, len) <= min(r.0.end, len)
    });
    slice_bounds!(Clamp<ops::RangeInclusive<usize>>, |r, len| {
        len > 0 && min(r.0.start, len - 1) <= min(r.0.end, len - 1) + 1
    });
    slice_bounds!(Clamp<range::RangeInclusive<usize>>, |r, len| {
        len > 0 && min(r.0.start, len - 1) <= min(r.0.last, len - 1) + 1
    });
    slice_bounds!(Clamp<ops::RangeFrom<usize>>, |_r, _len| true);
    slice_bounds!(Clamp<range::RangeFrom<usize>>, |_r, _len| true);
    slice_bounds!(Clamp<ops::RangeTo<usize>>, |_r, _len| true);
    slice_bounds!(Clamp<ops::RangeToInclusive<usize>>, |_r, len| len > 0);
    slice_bounds!(Clamp<range::RangeToInclusive<usize>>, |_r, len| len > 0);
    slice_bounds!(Clamp<ops::RangeFull>, |_r, _len| true);
    slice_bounds!(Last, |_r, len| len > 0);

    #[repr(align(16))]
    #[derive(Clone, Copy, kani::Arbitrary)]
    pub(super) struct AlignedZst;

    #[repr(align(32))]
    #[derive(Clone, Copy, kani::Arbitrary)]
    pub(super) struct Overaligned32(u8);

    #[repr(C)]
    #[derive(Clone, Copy, kani::Arbitrary)]
    pub(super) struct Padded(u8, u32);

    #[repr(C)]
    #[derive(kani::Arbitrary)]
    pub(super) struct NonCopyPadded(u8, u32);

    // Power-of-two/aligned test layouts exercising every stdlib rotation dispatch arm:
    // - ShortGcd32: 32B (not > 32B, buf cap = 8, so 9 + 9 = 18 < 24 hits short GCD)
    // - LargeGcd64: 64B, align 4 (< align_of::<usize>(), > 32B, buf cap = 4 -> large buffered)
    // - LargeGcd260: 260B, align 4 (< align_of::<usize>(), > 256B, buf cap = 0 -> large GCD at len 2..=5)
    // - Rescaled64: 64B, align 16 (>= align_of::<usize>(), > 32B, % 8 == 0 -> word rescaling)
    #[repr(C)]
    #[derive(Clone, Copy, kani::Arbitrary)]
    pub(super) struct ShortGcd32(u128, u128);

    #[repr(C, packed(4))]
    #[derive(Clone, Copy, kani::Arbitrary)]
    pub(super) struct LargeGcd64(u128, u128, u128, u128);

    #[repr(C, packed(4))]
    #[derive(Clone, Copy, kani::Arbitrary)]
    pub(super) struct LargeGcd260([u128; 16], u32);

    #[repr(C, align(16))]
    #[derive(Clone, Copy, kani::Arbitrary)]
    pub(super) struct Rescaled64(u128, u128, u128, u128);

    // Only types without drop glue whose uniform `FILL_BYTE` representation is
    // bit-valid may opt in (`free` releases backing storage without running drop).
    pub(super) trait SymbolicElement: Sized {
        const ANY_BYTE: bool = false;
        const FILL_BYTE: u8 = 0;
        fn any_valid() -> Self;
    }

    macro_rules! impl_symbolic_arb {
        ($ty:ty) => {
            impl SymbolicElement for $ty {
                fn any_valid() -> Self {
                    kani::any()
                }
            }
        };
        ($ty:ty, any_byte) => {
            impl SymbolicElement for $ty {
                const ANY_BYTE: bool = true;
                fn any_valid() -> Self {
                    kani::any()
                }
            }
        };
    }

    impl_symbolic_arb!(());
    impl_symbolic_arb!(AlignedZst);
    impl_symbolic_arb!(Overaligned32, any_byte);
    impl_symbolic_arb!(bool);
    impl_symbolic_arb!(char);
    impl_symbolic_arb!(Padded, any_byte);
    impl_symbolic_arb!(NonCopyPadded, any_byte);
    impl_symbolic_arb!(ShortGcd32, any_byte);
    impl_symbolic_arb!(LargeGcd64, any_byte);
    impl_symbolic_arb!(LargeGcd260, any_byte);
    impl_symbolic_arb!(Rescaled64, any_byte);
    impl_symbolic_arb!(u8, any_byte);
    impl_symbolic_arb!(u16, any_byte);
    impl_symbolic_arb!(u32, any_byte);
    impl_symbolic_arb!(u64, any_byte);
    impl_symbolic_arb!(u128, any_byte);
    impl_symbolic_arb!(usize, any_byte);

    impl SymbolicElement for NonZero<u32> {
        const FILL_BYTE: u8 = 1;
        fn any_valid() -> Self {
            let v: u32 = kani::any_where(|v| *v != 0);
            // SAFETY: `v != 0` is guaranteed by `kani::any_where`.
            unsafe { NonZero::new_unchecked(v) }
        }
    }

    impl SymbolicElement for MaybeUninit<usize> {
        const ANY_BYTE: bool = true;
        fn any_valid() -> Self {
            MaybeUninit::new(kani::any())
        }
    }

    impl<T: SymbolicElement + Copy, const N: usize> SymbolicElement for [T; N] {
        const ANY_BYTE: bool = T::ANY_BYTE;
        const FILL_BYTE: u8 = T::FILL_BYTE;
        fn any_valid() -> Self {
            [T::any_valid(); N]
        }
    }

    unsafe extern "C" {
        fn malloc(size: usize) -> *mut u8;
        fn free(ptr: *mut u8);
    }

    // Kani's default CBMC object encoding reserves 12 bits for the object ID
    // and one bit for the offset sign.
    const KANI_MAX_BYTES: usize = (1usize << 51) - 1;

    pub(super) struct SymbolicSlice<T> {
        base: *mut u8,
        data: *mut T,
        len: usize,
    }

    impl<T: SymbolicElement> SymbolicSlice<T> {
        pub(super) fn any() -> Self {
            Self::with_len(kani::any())
        }

        pub(super) fn len(&self) -> usize {
            self.len
        }

        pub(super) fn with_len(len: usize) -> Self {
            const { assert!(align_of::<T>().is_power_of_two()) };
            if size_of::<T>() == 0 || len == 0 {
                return Self { base: ptr::null_mut(), data: ptr::dangling_mut(), len };
            }

            let extra = if align_of::<T>() <= 16 { 0 } else { align_of::<T>() - 1 };
            kani::assume(len <= (KANI_MAX_BYTES - extra) / size_of::<T>());
            let bytes = len * size_of::<T>() + extra;
            // SAFETY: `0 < bytes <= KANI_MAX_BYTES`. For `align_of::<T>() <= 16`, `malloc`
            // satisfies `max_align_t` directly at offset 0; for over-aligned `T` (`> 16`),
            // `extra = align_of::<T>() - 1` reserves enough slack to align upward in-bounds.
            let base = unsafe { malloc(bytes) };
            kani::assume(!base.is_null());

            // SAFETY: Under Kani's CBMC `malloc` model (`scripts/run-kani.sh`), `malloc`
            // yields fresh unconstrained nondeterministic bytes across `0..bytes`, where
            // every byte/padding pattern is valid for `ANY_BYTE` types. For types with
            // bit-validity or niche invariants (`bool`, `char`, `NonZero<u32>`), fill all
            // elements in O(1) via `FILL_BYTE` and write arbitrary valid elements at index
            // `0` and an arbitrary witness index `obs < len`.
            let data = unsafe {
                let aligned = if align_of::<T>() <= 16 {
                    base
                } else {
                    let mask = align_of::<T>() - 1;
                    let pad = (align_of::<T>() - (base.addr() & mask)) & mask;
                    base.add(pad)
                };
                let data = aligned.cast::<T>();
                if !T::ANY_BYTE {
                    ptr::write_bytes(data, T::FILL_BYTE, len);
                    data.write(T::any_valid());
                    let obs = kani::any_where(|i: &usize| *i < len);
                    data.add(obs).write(T::any_valid());
                }
                data
            };
            Self { base, data, len }
        }

        pub(super) fn as_slice(&self) -> &[T] {
            // SAFETY: Construction guarantees alignment, extent, and valid elements.
            unsafe { from_raw_parts(self.data, self.len) }
        }

        pub(super) fn as_mut_slice(&mut self) -> &mut [T] {
            // SAFETY: As in `as_slice`, with exclusive access through this owner.
            unsafe { from_raw_parts_mut(self.data, self.len) }
        }
    }

    impl<T> Drop for SymbolicSlice<T> {
        fn drop(&mut self) {
            if !self.base.is_null() {
                // SAFETY: This owner frees the original `malloc` pointer exactly once.
                unsafe { free(self.base) };
            }
        }
    }

    fn symbolic_inclusive() -> ops::RangeInclusive<usize> {
        ops::RangeInclusive { start: kani::any(), end: kani::any(), exhausted: kani::any() }
    }

    fn symbolic_bound() -> ops::Bound<usize> {
        match kani::any::<u8>() % 3 {
            0 => ops::Bound::Included(kani::any()),
            1 => ops::Bound::Excluded(kani::any()),
            _ => ops::Bound::Unbounded,
        }
    }

    pub(super) fn kani_disjoint_valid<I: GetDisjointMutIndex, const N: usize>(
        indices: &[I; N],
        len: usize,
    ) -> bool {
        let mut i = 0;
        while i < N {
            if !indices[i].is_in_bounds(len) {
                return false;
            }
            let mut j = 0;
            while j < i {
                if indices[i].is_overlapping(&indices[j]) {
                    return false;
                }
                j += 1;
            }
            i += 1;
        }
        true
    }

    // Independent mathematical half-open interval specification `[lo, hi)` for
    // `get_disjoint_check_valid` and `get_disjoint_mut` (does not delegate to
    // `GetDisjointMutIndex::is_in_bounds` or `is_overlapping`).
    trait OracleDisjointInterval {
        fn half_open_interval(&self, len: usize) -> Option<(usize, usize)>;
    }

    impl OracleDisjointInterval for usize {
        fn half_open_interval(&self, len: usize) -> Option<(usize, usize)> {
            (*self < len).then(|| (*self, *self + 1))
        }
    }

    impl OracleDisjointInterval for ops::Range<usize> {
        fn half_open_interval(&self, len: usize) -> Option<(usize, usize)> {
            (self.start <= self.end && self.end <= len).then_some((self.start, self.end))
        }
    }

    impl OracleDisjointInterval for range::Range<usize> {
        fn half_open_interval(&self, len: usize) -> Option<(usize, usize)> {
            (self.start <= self.end && self.end <= len).then_some((self.start, self.end))
        }
    }

    impl OracleDisjointInterval for ops::RangeInclusive<usize> {
        fn half_open_interval(&self, len: usize) -> Option<(usize, usize)> {
            (self.start <= self.end && self.end < len).then(|| (self.start, self.end + 1))
        }
    }

    impl OracleDisjointInterval for range::RangeInclusive<usize> {
        fn half_open_interval(&self, len: usize) -> Option<(usize, usize)> {
            (self.start <= self.last && self.last < len).then(|| (self.start, self.last + 1))
        }
    }

    fn oracle_expected_disjoint<I: OracleDisjointInterval, const N: usize>(
        indices: &[I; N],
        len: usize,
    ) -> Result<(), GetDisjointMutError> {
        let mut i = 0;
        while i < N {
            let Some((lo_i, hi_i)) = indices[i].half_open_interval(len) else {
                return Err(GetDisjointMutError::IndexOutOfBounds);
            };
            let mut j = 0;
            while j < i {
                let (lo_j, hi_j) = indices[j].half_open_interval(len).unwrap();
                if lo_i < hi_j && lo_j < hi_i {
                    return Err(GetDisjointMutError::OverlappingIndices);
                }
                j += 1;
            }
            i += 1;
        }
        Ok(())
    }

    trait OutputByteRange<T> {
        fn byte_range(&self) -> (usize, usize);
    }

    impl<T> OutputByteRange<T> for T {
        fn byte_range(&self) -> (usize, usize) {
            let start = ptr::from_ref(self).addr();
            (start, start + size_of::<T>())
        }
    }

    impl<T> OutputByteRange<T> for [T] {
        fn byte_range(&self) -> (usize, usize) {
            let start = self.as_ptr().addr();
            (start, start + self.len() * size_of::<T>())
        }
    }

    trait SymbolicIndex: Sized {
        fn any_index() -> Self;
    }

    impl SymbolicIndex for usize {
        fn any_index() -> Self {
            kani::any()
        }
    }

    impl SymbolicIndex for ops::IndexRange {
        fn any_index() -> Self {
            let start: usize = kani::any();
            let end: usize = kani::any_where(|e| *e >= start);
            // SAFETY: `start <= end` holds by construction.
            unsafe { ops::IndexRange::new_unchecked(start, end) }
        }
    }

    impl SymbolicIndex for ops::Range<usize> {
        fn any_index() -> Self {
            ops::Range { start: kani::any(), end: kani::any() }
        }
    }

    impl SymbolicIndex for range::Range<usize> {
        fn any_index() -> Self {
            range::Range { start: kani::any(), end: kani::any() }
        }
    }

    impl SymbolicIndex for ops::RangeTo<usize> {
        fn any_index() -> Self {
            ops::RangeTo { end: kani::any() }
        }
    }

    impl SymbolicIndex for ops::RangeFrom<usize> {
        fn any_index() -> Self {
            ops::RangeFrom { start: kani::any() }
        }
    }

    impl SymbolicIndex for range::RangeFrom<usize> {
        fn any_index() -> Self {
            range::RangeFrom { start: kani::any() }
        }
    }

    impl SymbolicIndex for ops::RangeFull {
        fn any_index() -> Self {
            ops::RangeFull
        }
    }

    impl SymbolicIndex for ops::RangeInclusive<usize> {
        fn any_index() -> Self {
            symbolic_inclusive()
        }
    }

    impl SymbolicIndex for range::RangeInclusive<usize> {
        fn any_index() -> Self {
            range::RangeInclusive { start: kani::any(), last: kani::any() }
        }
    }

    impl SymbolicIndex for ops::RangeToInclusive<usize> {
        fn any_index() -> Self {
            ops::RangeToInclusive { end: kani::any() }
        }
    }

    impl SymbolicIndex for range::RangeToInclusive<usize> {
        fn any_index() -> Self {
            range::RangeToInclusive { last: kani::any() }
        }
    }

    impl SymbolicIndex for (ops::Bound<usize>, ops::Bound<usize>) {
        fn any_index() -> Self {
            (symbolic_bound(), symbolic_bound())
        }
    }

    impl<I: SymbolicIndex> SymbolicIndex for Clamp<I> {
        fn any_index() -> Self {
            Clamp(I::any_index())
        }
    }

    impl SymbolicIndex for Last {
        fn any_index() -> Self {
            Last
        }
    }

    fn any_index_array<I: SymbolicIndex, const N: usize>() -> [I; N] {
        crate::array::from_fn(|_| I::any_index())
    }

    // -------------------------------------------------------------------------
    // Contract proofs for `get_unchecked` and `get_unchecked_mut` across all 25
    // `SliceIndex<[T]>` implementations and representative element layouts.
    fn verify_get_unchecked<T: SymbolicElement, I: SymbolicIndex + SliceIndex<[T]>>() {
        let input = SymbolicSlice::<T>::any();
        let idx = I::any_index();
        // SAFETY: Precondition is enforced by `#[kani::proof_for_contract]`.
        let _ = unsafe { input.as_slice().get_unchecked(idx) };
    }

    fn verify_get_unchecked_mut<T: SymbolicElement, I: SymbolicIndex + SliceIndex<[T]>>() {
        let mut input = SymbolicSlice::<T>::any();
        let idx = I::any_index();
        // SAFETY: Precondition is enforced by `#[kani::proof_for_contract]`.
        let _ = unsafe { input.as_mut_slice().get_unchecked_mut(idx) };
    }

    macro_rules! proof_get_unchecked_pair {
        ($fn_ref:ident, $fn_mut:ident, $elem:ty, $idx:ty) => {
            #[kani::proof_for_contract(<[$elem]>::get_unchecked)]
            fn $fn_ref() {
                verify_get_unchecked::<$elem, $idx>();
            }

            #[kani::proof_for_contract(<[$elem]>::get_unchecked_mut)]
            fn $fn_mut() {
                verify_get_unchecked_mut::<$elem, $idx>();
            }
        };
    }

    proof_get_unchecked_pair!(
        check_get_unchecked_padded_usize,
        check_get_unchecked_mut_padded_usize,
        Padded,
        usize
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_padded_index_range,
        check_get_unchecked_mut_padded_index_range,
        Padded,
        ops::IndexRange
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_padded_ops_range,
        check_get_unchecked_mut_padded_ops_range,
        Padded,
        ops::Range<usize>
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_padded_new_range,
        check_get_unchecked_mut_padded_new_range,
        Padded,
        range::Range<usize>
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_padded_range_to,
        check_get_unchecked_mut_padded_range_to,
        Padded,
        ops::RangeTo<usize>
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_padded_ops_range_from,
        check_get_unchecked_mut_padded_ops_range_from,
        Padded,
        ops::RangeFrom<usize>
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_padded_new_range_from,
        check_get_unchecked_mut_padded_new_range_from,
        Padded,
        range::RangeFrom<usize>
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_padded_range_full,
        check_get_unchecked_mut_padded_range_full,
        Padded,
        ops::RangeFull
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_padded_new_inclusive,
        check_get_unchecked_mut_padded_new_inclusive,
        Padded,
        range::RangeInclusive<usize>
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_padded_ops_to_inclusive,
        check_get_unchecked_mut_padded_ops_to_inclusive,
        Padded,
        ops::RangeToInclusive<usize>
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_padded_new_to_inclusive,
        check_get_unchecked_mut_padded_new_to_inclusive,
        Padded,
        range::RangeToInclusive<usize>
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_padded_bound_pair,
        check_get_unchecked_mut_padded_bound_pair,
        Padded,
        (ops::Bound<usize>, ops::Bound<usize>)
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_padded_clamp_usize,
        check_get_unchecked_mut_padded_clamp_usize,
        Padded,
        Clamp<usize>
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_padded_clamp_ops_range,
        check_get_unchecked_mut_padded_clamp_ops_range,
        Padded,
        Clamp<ops::Range<usize>>
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_padded_clamp_new_range,
        check_get_unchecked_mut_padded_clamp_new_range,
        Padded,
        Clamp<range::Range<usize>>
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_padded_clamp_ops_inc,
        check_get_unchecked_mut_padded_clamp_ops_inc,
        Padded,
        Clamp<ops::RangeInclusive<usize>>
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_padded_clamp_new_inc,
        check_get_unchecked_mut_padded_clamp_new_inc,
        Padded,
        Clamp<range::RangeInclusive<usize>>
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_padded_clamp_ops_from,
        check_get_unchecked_mut_padded_clamp_ops_from,
        Padded,
        Clamp<ops::RangeFrom<usize>>
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_padded_clamp_new_from,
        check_get_unchecked_mut_padded_clamp_new_from,
        Padded,
        Clamp<range::RangeFrom<usize>>
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_padded_clamp_to,
        check_get_unchecked_mut_padded_clamp_to,
        Padded,
        Clamp<ops::RangeTo<usize>>
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_padded_clamp_ops_to_inc,
        check_get_unchecked_mut_padded_clamp_ops_to_inc,
        Padded,
        Clamp<ops::RangeToInclusive<usize>>
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_padded_clamp_new_to_inc,
        check_get_unchecked_mut_padded_clamp_new_to_inc,
        Padded,
        Clamp<range::RangeToInclusive<usize>>
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_padded_clamp_full,
        check_get_unchecked_mut_padded_clamp_full,
        Padded,
        Clamp<ops::RangeFull>
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_padded_last,
        check_get_unchecked_mut_padded_last,
        Padded,
        Last
    );

    proof_get_unchecked_pair!(
        check_get_unchecked_unit_usize,
        check_get_unchecked_mut_unit_usize,
        (),
        usize
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_unit_bounds,
        check_get_unchecked_mut_unit_bounds,
        (),
        (ops::Bound<usize>, ops::Bound<usize>)
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_azst_range,
        check_get_unchecked_mut_azst_range,
        AlignedZst,
        ops::Range<usize>
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_azst_last,
        check_get_unchecked_mut_azst_last,
        AlignedZst,
        Last
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_u8_usize,
        check_get_unchecked_mut_u8_usize,
        u8,
        usize
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_char_range,
        check_get_unchecked_mut_char_range,
        char,
        ops::Range<usize>
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_char_clamp_inc,
        check_get_unchecked_mut_char_clamp_inc,
        char,
        Clamp<ops::RangeInclusive<usize>>
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_nonzero_usize,
        check_get_unchecked_mut_nonzero_usize,
        NonZero<u32>,
        usize
    );
    proof_get_unchecked_pair!(
        check_get_unchecked_noncopy_range,
        check_get_unchecked_mut_noncopy_range,
        NonCopyPadded,
        ops::Range<usize>
    );

    #[kani::proof_for_contract(<[Padded]>::get_unchecked)]
    fn check_get_unchecked_padded_ops_inclusive() {
        let input = SymbolicSlice::<Padded>::any();
        let r = symbolic_inclusive();
        let exhausted = r.exhausted;
        // SAFETY: Precondition is enforced by `#[kani::proof_for_contract]`.
        let result = unsafe { input.as_slice().get_unchecked(r) };
        kani::cover(
            exhausted && result.is_empty(),
            "exhausted inclusive index yields an empty slice",
        );
    }

    #[kani::proof_for_contract(<[Padded]>::get_unchecked_mut)]
    fn check_get_unchecked_mut_padded_ops_inclusive() {
        verify_get_unchecked_mut::<Padded, ops::RangeInclusive<usize>>();
    }

    #[kani::proof_for_contract(<[u8]>::get_unchecked_mut)]
    fn check_get_unchecked_mut_u8_ops_inclusive() {
        let mut input = SymbolicSlice::<u8>::any();
        let r = symbolic_inclusive();
        let exhausted = r.exhausted;
        // SAFETY: Precondition is enforced by `#[kani::proof_for_contract]`.
        let result = unsafe { input.as_mut_slice().get_unchecked_mut(r) };
        kani::cover(
            !exhausted && !result.is_empty(),
            "inclusive index yields a nonempty mutable slice",
        );
    }

    #[kani::proof_for_contract(<[u8]>::get_unchecked)]
    fn check_get_unchecked_u8_clamp_truncates() {
        let input = SymbolicSlice::<u8>::any();
        let raw_end: usize = kani::any();
        let idx = Clamp(ops::Range { start: kani::any(), end: raw_end });
        let len = input.len();
        // SAFETY: Precondition is enforced by `#[kani::proof_for_contract]`.
        let out = unsafe { input.as_slice().get_unchecked(idx) };
        kani::cover(raw_end > len && out.len() <= len, "clamped range truncates past slice end");
    }

    // -------------------------------------------------------------------------
    // Contract proofs for `swap_unchecked`, `as_chunks_unchecked{,_mut}`,
    // `split_at{,_mut}_unchecked`, `align_to{,_mut}`, and `get_disjoint_unchecked_mut`.
    fn verify_swap_unchecked<T: SymbolicElement>() {
        let mut input = SymbolicSlice::<T>::any();
        let a: usize = kani::any();
        let b: usize = kani::any();
        // SAFETY: Precondition is enforced by `#[kani::proof_for_contract]`.
        unsafe { input.as_mut_slice().swap_unchecked(a, b) };
    }

    macro_rules! proof_swap_unchecked {
        ($name:ident, $elem:ty) => {
            #[kani::proof_for_contract(<[$elem]>::swap_unchecked)]
            fn $name() {
                verify_swap_unchecked::<$elem>();
            }
        };
    }

    proof_swap_unchecked!(check_swap_unchecked_unit, ());
    proof_swap_unchecked!(check_swap_unchecked_azst, AlignedZst);
    proof_swap_unchecked!(check_swap_unchecked_u8, u8);
    proof_swap_unchecked!(check_swap_unchecked_char, char);
    proof_swap_unchecked!(check_swap_unchecked_noncopy, NonCopyPadded);

    #[kani::proof_for_contract(<[Padded]>::swap_unchecked)]
    fn check_swap_unchecked_padded() {
        let mut input = SymbolicSlice::<Padded>::any();
        let a: usize = kani::any();
        let b: usize = kani::any();
        // SAFETY: Precondition is enforced by `#[kani::proof_for_contract]`.
        unsafe { input.as_mut_slice().swap_unchecked(a, b) };
        kani::cover(a == b, "swap_unchecked aliasing self-swap");
        kani::cover(a != b, "swap_unchecked distinct indices");
    }

    fn verify_as_chunks_unchecked<T: SymbolicElement, const N: usize>() -> usize {
        let input = SymbolicSlice::<T>::any();
        // SAFETY: Precondition is enforced by `#[kani::proof_for_contract]`.
        unsafe { input.as_slice().as_chunks_unchecked::<N>() }.len()
    }

    fn verify_as_chunks_unchecked_mut<T: SymbolicElement, const N: usize>() -> usize {
        let mut input = SymbolicSlice::<T>::any();
        // SAFETY: Precondition is enforced by `#[kani::proof_for_contract]`.
        unsafe { input.as_mut_slice().as_chunks_unchecked_mut::<N>() }.len()
    }

    macro_rules! proof_as_chunks_unchecked_pair {
        ($fn_ref:ident, $fn_mut:ident, $elem:ty, $n:expr) => {
            #[kani::proof_for_contract(<[$elem]>::as_chunks_unchecked)]
            fn $fn_ref() {
                let _ = verify_as_chunks_unchecked::<$elem, $n>();
            }

            #[kani::proof_for_contract(<[$elem]>::as_chunks_unchecked_mut)]
            fn $fn_mut() {
                let _ = verify_as_chunks_unchecked_mut::<$elem, $n>();
            }
        };
    }

    proof_as_chunks_unchecked_pair!(
        check_as_chunks_unchecked_unit_1,
        check_as_chunks_unchecked_mut_unit_1,
        (),
        1
    );
    proof_as_chunks_unchecked_pair!(
        check_as_chunks_unchecked_azst_3,
        check_as_chunks_unchecked_mut_azst_3,
        AlignedZst,
        3
    );
    proof_as_chunks_unchecked_pair!(
        check_as_chunks_unchecked_u8_1,
        check_as_chunks_unchecked_mut_u8_1,
        u8,
        1
    );
    proof_as_chunks_unchecked_pair!(
        check_as_chunks_unchecked_char_3,
        check_as_chunks_unchecked_mut_char_3,
        char,
        3
    );

    #[kani::proof_for_contract(<[Padded]>::as_chunks_unchecked)]
    fn check_as_chunks_unchecked_padded_3() {
        let chunks = verify_as_chunks_unchecked::<Padded, 3>();
        kani::cover(chunks > 0, "as_chunks_unchecked produces non-empty chunk slice");
    }

    #[kani::proof_for_contract(<[Padded]>::as_chunks_unchecked_mut)]
    fn check_as_chunks_unchecked_mut_padded_3() {
        let chunks = verify_as_chunks_unchecked_mut::<Padded, 3>();
        kani::cover(chunks > 0, "as_chunks_unchecked_mut produces non-empty chunk slice");
    }

    fn verify_split_at_unchecked<T: SymbolicElement>() {
        let input = SymbolicSlice::<T>::any();
        let mid: usize = kani::any();
        // SAFETY: Precondition is enforced by `#[kani::proof_for_contract]`.
        let _ = unsafe { input.as_slice().split_at_unchecked(mid) };
    }

    fn verify_split_at_mut_unchecked<T: SymbolicElement>() {
        let mut input = SymbolicSlice::<T>::any();
        let mid: usize = kani::any();
        // SAFETY: Precondition is enforced by `#[kani::proof_for_contract]`.
        let _ = unsafe { input.as_mut_slice().split_at_mut_unchecked(mid) };
    }

    macro_rules! proof_split_at_unchecked_pair {
        ($fn_ref:ident, $fn_mut:ident, $elem:ty) => {
            #[kani::proof_for_contract(<[$elem]>::split_at_unchecked)]
            fn $fn_ref() {
                verify_split_at_unchecked::<$elem>();
            }

            #[kani::proof_for_contract(<[$elem]>::split_at_mut_unchecked)]
            fn $fn_mut() {
                verify_split_at_mut_unchecked::<$elem>();
            }
        };
    }

    proof_split_at_unchecked_pair!(
        check_split_at_unchecked_unit,
        check_split_at_mut_unchecked_unit,
        ()
    );
    proof_split_at_unchecked_pair!(
        check_split_at_unchecked_azst,
        check_split_at_mut_unchecked_azst,
        AlignedZst
    );
    proof_split_at_unchecked_pair!(
        check_split_at_unchecked_u8,
        check_split_at_mut_unchecked_u8,
        u8
    );
    proof_split_at_unchecked_pair!(
        check_split_at_unchecked_char,
        check_split_at_mut_unchecked_char,
        char
    );

    #[kani::proof_for_contract(<[Padded]>::split_at_mut_unchecked)]
    fn check_split_at_mut_unchecked_padded() {
        let mut input = SymbolicSlice::<Padded>::any();
        let len = input.len();
        let mid: usize = kani::any();
        // SAFETY: Precondition is enforced by `#[kani::proof_for_contract]`.
        let (left, right) = unsafe { input.as_mut_slice().split_at_mut_unchecked(mid) };
        kani::cover(mid == 0 && left.is_empty(), "split_at_mut_unchecked empty left boundary");
        kani::cover(
            !left.is_empty() && !right.is_empty() && len >= 2,
            "split_at_mut_unchecked interior split",
        );
    }

    #[kani::proof_for_contract(<[Padded]>::split_at_unchecked)]
    fn check_split_at_unchecked_padded() {
        let input = SymbolicSlice::<Padded>::any();
        let len = input.len();
        let mid: usize = kani::any();
        // SAFETY: Precondition is enforced by `#[kani::proof_for_contract]`.
        let (left, right) = unsafe { input.as_slice().split_at_unchecked(mid) };
        kani::cover(
            !left.is_empty() && !right.is_empty() && len >= 2,
            "split_at_unchecked interior split",
        );
    }

    // Unbounded + arbitrary alignment-offset helper for `align_to{,_mut}` and `as_simd{,_mut}`
    // on byte-aligned sources (`u8`, `[u8; 2]`, `[u8; 3]`), exercising every sub-word byte
    // shift `0..=max_shift` on unbounded lengths.
    fn with_unbounded_byte_shifted_slice<T: SymbolicElement, R>(
        max_shift: usize,
        f: impl FnOnce(&mut [T]) -> R,
    ) -> R {
        const {
            assert!(align_of::<T>() == 1);
            assert!(T::ANY_BYTE);
        }
        let len: usize = kani::any();
        if size_of::<T>() == 0 || len == 0 {
            let mut empty: [T; 0] = [];
            return f(&mut empty);
        }
        kani::assume(len <= (KANI_MAX_BYTES - max_shift) / size_of::<T>());
        let shift: usize = kani::any_where(|s| *s <= max_shift);
        let total = len * size_of::<T>() + shift;
        // SAFETY: `0 < total <= KANI_MAX_BYTES`.
        let base = unsafe { malloc(total) };
        kani::assume(!base.is_null());
        // SAFETY: `shift + len * size_of::<T>() == total` lies within the `malloc` allocation,
        // `align_of::<T>() == 1` holds at any byte shift, and `T::ANY_BYTE` guarantees every
        // unconstrained byte sequence is a valid `[T]` without drop glue.
        let slice_ptr = unsafe { base.add(shift).cast::<T>() };
        let out = f(unsafe { from_raw_parts_mut(slice_ptr, len) });
        // SAFETY: `f` cannot retain references beyond its lexical call, and `base` is the
        // original non-null `malloc` pointer freed once.
        unsafe { free(base) };
        out
    }

    #[kani::proof_for_contract(<[u8]>::align_to)]
    fn check_align_to_u8_u32() {
        with_unbounded_byte_shifted_slice::<u8, _>(7, |s| {
            // SAFETY: Every 4-byte pattern is a valid `u32`.
            let (_p, m, _s) = unsafe { (&*s).align_to::<u32>() };
            kani::cover(!m.is_empty(), "unbounded u8->u32 produces aligned middle");
        });
    }

    #[kani::proof_for_contract(<[u8]>::align_to_mut)]
    fn check_align_to_mut_u8_u32() {
        with_unbounded_byte_shifted_slice::<u8, _>(7, |s| {
            // SAFETY: `u8` and `u32` admit every initialized byte pattern in both directions.
            let (_p, m, _s) = unsafe { s.align_to_mut::<u32>() };
            kani::cover(!m.is_empty(), "unbounded u8->u32 mut produces aligned middle");
        });
    }

    #[kani::proof_for_contract(<[[u8; 2]]>::align_to)]
    fn check_align_to_arr2_u16() {
        with_unbounded_byte_shifted_slice::<[u8; 2], _>(3, |s| {
            // SAFETY: Every 2-byte pattern is a valid `u16`.
            let (p, m, suf) = unsafe { (&*s).align_to::<u16>() };
            kani::cover(!m.is_empty(), "unbounded [u8;2]->u16 aligned middle");
            kani::cover(
                !p.is_empty() && m.is_empty() && suf.is_empty(),
                "unbounded [u8;2]->u16 odd address unalignable",
            );
        });
    }

    #[kani::proof_for_contract(<[[u8; 2]]>::align_to_mut)]
    fn check_align_to_mut_arr2_u16() {
        with_unbounded_byte_shifted_slice::<[u8; 2], _>(3, |s| {
            // SAFETY: `[u8; 2]` and `u16` admit every byte pattern in both directions.
            let (_p, _m, _s) = unsafe { s.align_to_mut::<u16>() };
        });
    }

    #[kani::proof_for_contract(<[[u8; 3]]>::align_to)]
    fn check_align_to_arr3_u16() {
        with_unbounded_byte_shifted_slice::<[u8; 3], _>(3, |s| {
            // SAFETY: Every 2-byte pattern is a valid `u16`.
            let (_p, _m, _s) = unsafe { (&*s).align_to::<u16>() };
        });
    }

    #[kani::proof_for_contract(<[[u8; 3]]>::align_to_mut)]
    fn check_align_to_mut_arr3_u16() {
        with_unbounded_byte_shifted_slice::<[u8; 3], _>(3, |s| {
            // SAFETY: `[u8; 3]` and `u16` admit every byte pattern in both directions.
            let (_p, _m, _s) = unsafe { s.align_to_mut::<u16>() };
        });
    }

    #[kani::proof_for_contract(<[u32]>::align_to)]
    fn check_align_to_u32_u8() {
        let input = SymbolicSlice::<u32>::any();
        // SAFETY: Every byte of an initialized `u32` is a valid `u8`.
        let _ = unsafe { input.as_slice().align_to::<u8>() };
    }

    #[kani::proof_for_contract(<[u32]>::align_to_mut)]
    fn check_align_to_mut_u32_u8() {
        let mut input = SymbolicSlice::<u32>::any();
        // SAFETY: `u32` and `u8` admit every byte pattern in both directions.
        let _ = unsafe { input.as_mut_slice().align_to_mut::<u8>() };
    }

    #[kani::proof_for_contract(<[AlignedZst]>::align_to)]
    fn check_align_to_azst_u64() {
        let input = SymbolicSlice::<AlignedZst>::any();
        // SAFETY: ZST source produces an empty byte span (`0` elements of `u64`).
        let _ = unsafe { input.as_slice().align_to::<u64>() };
    }

    #[kani::proof_for_contract(<[u8]>::align_to_mut)]
    fn check_align_to_mut_u8_unit() {
        let mut input = SymbolicSlice::<u8>::any();
        // SAFETY: Target `()` is a ZST, enforced by `align_to_mut`'s contract.
        let _ = unsafe { input.as_mut_slice().align_to_mut::<()>() };
    }

    fn verify_get_disjoint_unchecked_mut<
        T: SymbolicElement,
        I: SymbolicIndex + GetDisjointMutIndex + SliceIndex<[T]>,
        const N: usize,
    >() {
        let mut input = SymbolicSlice::<T>::any();
        let idx: [I; N] = any_index_array();
        // SAFETY: Precondition is enforced by `#[kani::proof_for_contract]`.
        let _ = unsafe { input.as_mut_slice().get_disjoint_unchecked_mut(idx) };
    }

    macro_rules! proof_get_disjoint_unchecked_mut_set {
        ($elem:ty, $idx:ty, $n0:ident, $n1:ident, $n2:ident, $n3:ident) => {
            #[kani::proof_for_contract(<[$elem]>::get_disjoint_unchecked_mut)]
            fn $n0() {
                let mut input = SymbolicSlice::<$elem>::any();
                let idx: [$idx; 0] = [];
                // SAFETY: Empty index array is vacuously in-bounds and disjoint.
                let _ = unsafe { input.as_mut_slice().get_disjoint_unchecked_mut(idx) };
            }

            #[kani::proof_for_contract(<[$elem]>::get_disjoint_unchecked_mut)]
            fn $n1() {
                verify_get_disjoint_unchecked_mut::<$elem, $idx, 1>();
            }

            #[kani::proof_for_contract(<[$elem]>::get_disjoint_unchecked_mut)]
            fn $n2() {
                verify_get_disjoint_unchecked_mut::<$elem, $idx, 2>();
            }

            #[kani::proof_for_contract(<[$elem]>::get_disjoint_unchecked_mut)]
            fn $n3() {
                verify_get_disjoint_unchecked_mut::<$elem, $idx, 3>();
            }
        };
    }

    proof_get_disjoint_unchecked_mut_set!(
        Padded,
        usize,
        check_get_disjoint_unchecked_mut_usize_0,
        check_get_disjoint_unchecked_mut_usize_1,
        check_get_disjoint_unchecked_mut_usize_2,
        check_get_disjoint_unchecked_mut_usize_3
    );
    proof_get_disjoint_unchecked_mut_set!(
        u8,
        ops::Range<usize>,
        check_get_disjoint_unchecked_mut_ops_range_0,
        check_get_disjoint_unchecked_mut_ops_range_1,
        check_get_disjoint_unchecked_mut_ops_range_2,
        check_get_disjoint_unchecked_mut_ops_range_3
    );
    proof_get_disjoint_unchecked_mut_set!(
        Padded,
        range::Range<usize>,
        check_get_disjoint_unchecked_mut_new_range_0,
        check_get_disjoint_unchecked_mut_new_range_1,
        check_get_disjoint_unchecked_mut_new_range_2,
        check_get_disjoint_unchecked_mut_new_range_3
    );
    proof_get_disjoint_unchecked_mut_set!(
        u8,
        ops::RangeInclusive<usize>,
        check_get_disjoint_unchecked_mut_ops_inc_0,
        check_get_disjoint_unchecked_mut_ops_inc_1,
        check_get_disjoint_unchecked_mut_ops_inc_2,
        check_get_disjoint_unchecked_mut_ops_inc_3
    );
    proof_get_disjoint_unchecked_mut_set!(
        AlignedZst,
        range::RangeInclusive<usize>,
        check_get_disjoint_unchecked_mut_new_inc_0,
        check_get_disjoint_unchecked_mut_new_inc_1,
        check_get_disjoint_unchecked_mut_new_inc_2,
        check_get_disjoint_unchecked_mut_new_inc_3
    );

    #[kani::proof_for_contract(<[Padded]>::get_disjoint_unchecked_mut)]
    fn check_get_disjoint_unchecked_mut_nonoverlap() {
        let mut input = SymbolicSlice::<Padded>::any();
        let idx: [ops::Range<usize>; 2] = any_index_array();
        // SAFETY: Precondition is enforced by `#[kani::proof_for_contract]`.
        let [a, b] = unsafe { input.as_mut_slice().get_disjoint_unchecked_mut(idx) };
        let (a_start, a_end) = a.byte_range();
        let (b_start, b_end) = b.byte_range();
        assert!(a_end <= b_start || b_end <= a_start);
        kani::cover(!a.is_empty() && !b.is_empty(), "two non-empty disjoint mutable subslices");
    }

    // -------------------------------------------------------------------------
    // Safe boundary chunk abstractions: `first_chunk{,_mut}`,
    // `split_first_chunk{,_mut}`, `split_last_chunk{,_mut}`, `last_chunk{,_mut}`.
    fn verify_first_chunk<T: SymbolicElement, const N: usize>() -> bool {
        let input = SymbolicSlice::<T>::any();
        let s = input.as_slice();
        let len = s.len();
        let ptr = s.as_ptr();
        let res = s.first_chunk::<N>();
        let hit = res.is_some();
        assert_eq!(hit, len >= N);
        if let Some(chunk) = res {
            assert_eq!(chunk.as_ptr(), ptr);
        }
        hit
    }

    fn verify_first_chunk_mut<T: SymbolicElement, const N: usize>() -> bool {
        let mut input = SymbolicSlice::<T>::any();
        let s = input.as_mut_slice();
        let len = s.len();
        let ptr = s.as_ptr();
        let res = s.first_chunk_mut::<N>();
        let hit = res.is_some();
        assert_eq!(hit, len >= N);
        if let Some(chunk) = res {
            assert_eq!(chunk.as_ptr(), ptr);
        }
        hit
    }

    fn verify_split_first_chunk<T: SymbolicElement, const N: usize>() -> bool {
        let input = SymbolicSlice::<T>::any();
        let s = input.as_slice();
        let len = s.len();
        let ptr = s.as_ptr();
        let res = s.split_first_chunk::<N>();
        let hit = res.is_some();
        assert_eq!(hit, len >= N);
        if let Some((first, tail)) = res {
            assert_eq!(tail.len(), len - N);
            assert_eq!(first.as_ptr(), ptr);
            assert_eq!(tail.as_ptr(), ptr.wrapping_add(N));
        }
        hit
    }

    fn verify_split_first_chunk_mut<T: SymbolicElement, const N: usize>() -> bool {
        let mut input = SymbolicSlice::<T>::any();
        let s = input.as_mut_slice();
        let len = s.len();
        let ptr = s.as_ptr();
        let res = s.split_first_chunk_mut::<N>();
        let hit = res.is_some();
        assert_eq!(hit, len >= N);
        if let Some((first, tail)) = res {
            assert_eq!(tail.len(), len - N);
            assert_eq!(first.as_ptr(), ptr);
            assert_eq!(tail.as_ptr(), ptr.wrapping_add(N));
        }
        hit
    }

    fn verify_split_last_chunk<T: SymbolicElement, const N: usize>() -> bool {
        let input = SymbolicSlice::<T>::any();
        let s = input.as_slice();
        let len = s.len();
        let ptr = s.as_ptr();
        let res = s.split_last_chunk::<N>();
        let hit = res.is_some();
        assert_eq!(hit, len >= N);
        if let Some((init, last)) = res {
            assert_eq!(init.len(), len - N);
            assert_eq!(init.as_ptr(), ptr);
            assert_eq!(last.as_ptr(), ptr.wrapping_add(len - N));
        }
        hit
    }

    fn verify_split_last_chunk_mut<T: SymbolicElement, const N: usize>() -> bool {
        let mut input = SymbolicSlice::<T>::any();
        let s = input.as_mut_slice();
        let len = s.len();
        let ptr = s.as_ptr();
        let res = s.split_last_chunk_mut::<N>();
        let hit = res.is_some();
        assert_eq!(hit, len >= N);
        if let Some((init, last)) = res {
            assert_eq!(init.len(), len - N);
            assert_eq!(init.as_ptr(), ptr);
            assert_eq!(last.as_ptr(), ptr.wrapping_add(len - N));
        }
        hit
    }

    fn verify_last_chunk<T: SymbolicElement, const N: usize>() -> bool {
        let input = SymbolicSlice::<T>::any();
        let s = input.as_slice();
        let len = s.len();
        let ptr = s.as_ptr();
        let res = s.last_chunk::<N>();
        let hit = res.is_some();
        assert_eq!(hit, len >= N);
        if let Some(chunk) = res {
            assert_eq!(chunk.as_ptr(), ptr.wrapping_add(len - N));
        }
        hit
    }

    fn verify_last_chunk_mut<T: SymbolicElement, const N: usize>() -> bool {
        let mut input = SymbolicSlice::<T>::any();
        let s = input.as_mut_slice();
        let len = s.len();
        let ptr = s.as_ptr();
        let res = s.last_chunk_mut::<N>();
        let hit = res.is_some();
        assert_eq!(hit, len >= N);
        if let Some(chunk) = res {
            assert_eq!(chunk.as_ptr(), ptr.wrapping_add(len - N));
        }
        hit
    }

    macro_rules! proof_boundary_chunk_suite {
        ($elem:ty, $n:expr,
         $fc:ident, $fcm:ident, $sfc:ident, $sfcm:ident,
         $slc:ident, $slcm:ident, $lc:ident, $lcm:ident) => {
            #[kani::proof]
            fn $fc() {
                let _ = verify_first_chunk::<$elem, $n>();
            }

            #[kani::proof]
            fn $fcm() {
                let _ = verify_first_chunk_mut::<$elem, $n>();
            }

            #[kani::proof]
            fn $sfc() {
                let _ = verify_split_first_chunk::<$elem, $n>();
            }

            #[kani::proof]
            fn $sfcm() {
                let _ = verify_split_first_chunk_mut::<$elem, $n>();
            }

            #[kani::proof]
            fn $slc() {
                let _ = verify_split_last_chunk::<$elem, $n>();
            }

            #[kani::proof]
            fn $slcm() {
                let _ = verify_split_last_chunk_mut::<$elem, $n>();
            }

            #[kani::proof]
            fn $lc() {
                let _ = verify_last_chunk::<$elem, $n>();
            }

            #[kani::proof]
            fn $lcm() {
                let _ = verify_last_chunk_mut::<$elem, $n>();
            }
        };
    }

    proof_boundary_chunk_suite!(
        u8,
        0,
        check_first_chunk_u8_0,
        check_first_chunk_mut_u8_0,
        check_split_first_chunk_u8_0,
        check_split_first_chunk_mut_u8_0,
        check_split_last_chunk_u8_0,
        check_split_last_chunk_mut_u8_0,
        check_last_chunk_u8_0,
        check_last_chunk_mut_u8_0
    );
    proof_boundary_chunk_suite!(
        Padded,
        3,
        check_first_chunk_padded_3,
        check_first_chunk_mut_padded_3,
        check_split_first_chunk_padded_3,
        check_split_first_chunk_mut_padded_3,
        check_split_last_chunk_padded_3,
        check_split_last_chunk_mut_padded_3,
        check_last_chunk_padded_3,
        check_last_chunk_mut_padded_3
    );
    proof_boundary_chunk_suite!(
        char,
        1,
        check_first_chunk_char_1,
        check_first_chunk_mut_char_1,
        check_split_first_chunk_char_1,
        check_split_first_chunk_mut_char_1,
        check_split_last_chunk_char_1,
        check_split_last_chunk_mut_char_1,
        check_last_chunk_char_1,
        check_last_chunk_mut_char_1
    );
    proof_boundary_chunk_suite!(
        AlignedZst,
        3,
        check_first_chunk_azst_3,
        check_first_chunk_mut_azst_3,
        check_split_first_chunk_azst_3,
        check_split_first_chunk_mut_azst_3,
        check_split_last_chunk_azst_3,
        check_split_last_chunk_mut_azst_3,
        check_last_chunk_azst_3,
        check_last_chunk_mut_azst_3
    );
    proof_boundary_chunk_suite!(
        (),
        0,
        check_first_chunk_unit_0,
        check_first_chunk_mut_unit_0,
        check_split_first_chunk_unit_0,
        check_split_first_chunk_mut_unit_0,
        check_split_last_chunk_unit_0,
        check_split_last_chunk_mut_unit_0,
        check_last_chunk_unit_0,
        check_last_chunk_mut_unit_0
    );

    #[kani::proof]
    fn check_first_chunk_overaligned_1() {
        let hit = verify_first_chunk::<Overaligned32, 1>();
        kani::cover(hit, "over-aligned first_chunk returns Some");
    }

    #[kani::proof]
    fn check_first_chunk_mut_overaligned_1() {
        let hit = verify_first_chunk_mut::<Overaligned32, 1>();
        kani::cover(hit, "over-aligned first_chunk_mut returns Some");
    }

    #[kani::proof]
    fn check_split_first_chunk_overaligned_1() {
        let hit = verify_split_first_chunk::<Overaligned32, 1>();
        kani::cover(hit, "over-aligned split_first_chunk returns Some");
    }

    #[kani::proof]
    fn check_split_first_chunk_mut_overaligned_1() {
        let hit = verify_split_first_chunk_mut::<Overaligned32, 1>();
        kani::cover(hit, "over-aligned split_first_chunk_mut returns Some");
    }

    #[kani::proof]
    fn check_split_last_chunk_overaligned_1() {
        let hit = verify_split_last_chunk::<Overaligned32, 1>();
        kani::cover(hit, "over-aligned split_last_chunk returns Some");
    }

    #[kani::proof]
    fn check_split_last_chunk_mut_overaligned_1() {
        let hit = verify_split_last_chunk_mut::<Overaligned32, 1>();
        kani::cover(hit, "over-aligned split_last_chunk_mut returns Some");
    }

    #[kani::proof]
    fn check_last_chunk_overaligned_1() {
        let hit = verify_last_chunk::<Overaligned32, 1>();
        kani::cover(hit, "over-aligned last_chunk returns Some");
    }

    #[kani::proof]
    fn check_last_chunk_mut_overaligned_1() {
        let hit = verify_last_chunk_mut::<Overaligned32, 1>();
        kani::cover(hit, "over-aligned last_chunk_mut returns Some");
    }

    #[kani::proof]
    fn check_split_last_chunk_mut_branches() {
        let mut input = SymbolicSlice::<Padded>::any();
        let len = input.len();
        let res = input.as_mut_slice().split_last_chunk_mut::<3>();
        kani::cover(res.is_none() && len < 3, "boundary chunk short slice returns None");
        kani::cover(
            matches!(res, Some((init, _)) if !init.is_empty()),
            "boundary chunk returns Some with non-empty prefix",
        );
    }

    // -------------------------------------------------------------------------
    // Safe chunking and flattening abstractions: `as_chunks`, `as_chunks_mut`,
    // `as_rchunks`, `as_flattened`, and `as_flattened_mut`.
    fn verify_as_chunks<T: SymbolicElement, const N: usize>() -> (usize, usize) {
        let input = SymbolicSlice::<T>::any();
        let s = input.as_slice();
        let len = s.len();
        let ptr = s.as_ptr();
        let (chunks, rem) = s.as_chunks::<N>();
        assert_eq!(chunks.len(), len / N);
        assert_eq!(rem.len(), len % N);
        assert_eq!(chunks.as_ptr().cast::<T>(), ptr);
        assert_eq!(rem.as_ptr(), ptr.wrapping_add(chunks.len() * N));
        (chunks.len(), rem.len())
    }

    fn verify_as_chunks_mut<T: SymbolicElement, const N: usize>() -> (usize, usize) {
        let mut input = SymbolicSlice::<T>::any();
        let s = input.as_mut_slice();
        let len = s.len();
        let ptr = s.as_ptr();
        let (chunks, rem) = s.as_chunks_mut::<N>();
        assert_eq!(chunks.len(), len / N);
        assert_eq!(rem.len(), len % N);
        assert_eq!(chunks.as_ptr().cast::<T>(), ptr);
        assert_eq!(rem.as_ptr(), ptr.wrapping_add(chunks.len() * N));
        (chunks.len(), rem.len())
    }

    fn verify_as_rchunks<T: SymbolicElement, const N: usize>() {
        let input = SymbolicSlice::<T>::any();
        let s = input.as_slice();
        let len = s.len();
        let ptr = s.as_ptr();
        let (rem, chunks) = s.as_rchunks::<N>();
        assert_eq!(chunks.len(), len / N);
        assert_eq!(rem.len(), len % N);
        assert_eq!(rem.as_ptr(), ptr);
        assert_eq!(chunks.as_ptr().cast::<T>(), ptr.wrapping_add(rem.len()));
    }

    macro_rules! proof_chunks_triple {
        ($elem:ty, $n:expr, $ac:ident, $acm:ident, $arc:ident) => {
            #[kani::proof]
            fn $ac() {
                let _ = verify_as_chunks::<$elem, $n>();
            }

            #[kani::proof]
            fn $acm() {
                let _ = verify_as_chunks_mut::<$elem, $n>();
            }

            #[kani::proof]
            fn $arc() {
                verify_as_rchunks::<$elem, $n>();
            }
        };
    }

    proof_chunks_triple!(
        (),
        3,
        check_as_chunks_unit_3,
        check_as_chunks_mut_unit_3,
        check_as_rchunks_unit_3
    );
    proof_chunks_triple!(
        AlignedZst,
        1,
        check_as_chunks_azst_1,
        check_as_chunks_mut_azst_1,
        check_as_rchunks_azst_1
    );
    proof_chunks_triple!(
        u8,
        3,
        check_as_chunks_u8_3,
        check_as_chunks_mut_u8_3,
        check_as_rchunks_u8_3
    );
    proof_chunks_triple!(
        char,
        3,
        check_as_chunks_char_3,
        check_as_chunks_mut_char_3,
        check_as_rchunks_char_3
    );

    #[kani::proof]
    fn check_as_chunks_padded_3() {
        let (chunks, rem) = verify_as_chunks::<Padded, 3>();
        kani::cover(chunks > 0 && rem > 0, "as_chunks produces both chunks and remainder");
    }

    #[kani::proof]
    fn check_as_chunks_mut_padded_3() {
        let (chunks, rem) = verify_as_chunks_mut::<Padded, 3>();
        kani::cover(chunks > 0 && rem > 0, "as_chunks_mut produces both chunks and remainder");
    }

    #[kani::proof]
    fn check_as_rchunks_padded_3() {
        verify_as_rchunks::<Padded, 3>();
    }

    #[kani::proof]
    fn check_as_rchunks_nonempty_rem() {
        let input = SymbolicSlice::<u8>::any();
        let (rem, chunks) = input.as_slice().as_rchunks::<3>();
        kani::cover(
            !chunks.is_empty() && !rem.is_empty(),
            "as_rchunks produces both remainder and chunks",
        );
    }

    #[allow(unconditional_panic)]
    #[kani::proof]
    #[kani::should_panic]
    fn check_as_chunks_zero_panic() {
        let input = SymbolicSlice::<u8>::any();
        let _ = input.as_slice().as_chunks::<0>();
    }

    #[allow(unconditional_panic)]
    #[kani::proof]
    #[kani::should_panic]
    fn check_as_chunks_mut_zero_panic() {
        let mut input = SymbolicSlice::<Padded>::any();
        let _ = input.as_mut_slice().as_chunks_mut::<0>();
    }

    #[allow(unconditional_panic)]
    #[kani::proof]
    #[kani::should_panic]
    fn check_as_rchunks_zero_panic() {
        let input = SymbolicSlice::<AlignedZst>::any();
        let _ = input.as_slice().as_rchunks::<0>();
    }

    fn verify_as_flattened<T: SymbolicElement + Copy, const N: usize>() {
        let input = SymbolicSlice::<[T; N]>::any();
        let s = input.as_slice();
        let len = s.len();
        let ptr = s.as_ptr();
        let flat = s.as_flattened();
        assert_eq!(flat.len(), len * N);
        assert_eq!(flat.as_ptr(), ptr.cast::<T>());
    }

    fn verify_as_flattened_mut<T: SymbolicElement + Copy, const N: usize>() {
        let mut input = SymbolicSlice::<[T; N]>::any();
        let s = input.as_mut_slice();
        let len = s.len();
        let ptr = s.as_ptr();
        let flat = s.as_flattened_mut();
        assert_eq!(flat.len(), len * N);
        assert_eq!(flat.as_ptr(), ptr.cast::<T>());
    }

    macro_rules! proof_as_flattened_pair {
        ($elem:ty, $n:expr, $af:ident, $afm:ident) => {
            #[kani::proof]
            fn $af() {
                verify_as_flattened::<$elem, $n>();
            }

            #[kani::proof]
            fn $afm() {
                verify_as_flattened_mut::<$elem, $n>();
            }
        };
    }

    proof_as_flattened_pair!(u8, 0, check_as_flattened_u8_0, check_as_flattened_mut_u8_0);
    proof_as_flattened_pair!(u8, 3, check_as_flattened_u8_3, check_as_flattened_mut_u8_3);
    proof_as_flattened_pair!(char, 3, check_as_flattened_char_3, check_as_flattened_mut_char_3);
    proof_as_flattened_pair!(
        Padded,
        2,
        check_as_flattened_padded_2,
        check_as_flattened_mut_padded_2
    );
    proof_as_flattened_pair!((), 0, check_as_flattened_unit_0, check_as_flattened_mut_unit_0);

    #[kani::proof]
    fn check_as_flattened_azst_3() {
        let input = SymbolicSlice::<[AlignedZst; 3]>::any();
        kani::assume(input.len() <= usize::MAX / 3);
        let len = input.len();
        let flat = input.as_slice().as_flattened();
        assert_eq!(flat.len(), len * 3);
        kani::cover(len > 0 && flat.len() == len * 3, "non-empty ZST slice flattens cleanly");
    }

    #[kani::proof]
    fn check_as_flattened_mut_azst_3() {
        let mut input = SymbolicSlice::<[AlignedZst; 3]>::any();
        kani::assume(input.len() <= usize::MAX / 3);
        let len = input.len();
        let flat = input.as_mut_slice().as_flattened_mut();
        assert_eq!(flat.len(), len * 3);
        kani::cover(len > 0 && flat.len() == len * 3, "non-empty ZST slice flattens_mut cleanly");
    }

    #[kani::proof]
    #[kani::should_panic]
    fn check_as_flattened_zst_overflow_panic() {
        let input = SymbolicSlice::<[(); 2]>::any();
        kani::assume(input.len() > usize::MAX / 2);
        let _ = input.as_slice().as_flattened();
    }

    #[kani::proof]
    #[kani::should_panic]
    fn check_as_flattened_mut_zst_overflow_panic() {
        let mut input = SymbolicSlice::<[AlignedZst; 3]>::any();
        kani::assume(input.len() > usize::MAX / 3);
        let _ = input.as_mut_slice().as_flattened_mut();
    }

    // -------------------------------------------------------------------------
    // Safe checked splitting and disjoint indexing: `split_at_checked`,
    // `split_at_mut_checked`, `get_disjoint_check_valid`, and `get_disjoint_mut`.
    fn verify_split_at_checked<T: SymbolicElement>() {
        let input = SymbolicSlice::<T>::any();
        let s = input.as_slice();
        let len = s.len();
        let ptr = s.as_ptr();
        let mid: usize = kani::any();
        let res = s.split_at_checked(mid);
        if mid <= len {
            let (l, r) = res.unwrap();
            assert_eq!(l.len(), mid);
            assert_eq!(r.len(), len - mid);
            assert_eq!(l.as_ptr(), ptr);
            assert_eq!(r.as_ptr(), ptr.wrapping_add(mid));
        } else {
            assert!(res.is_none());
        }
    }

    fn verify_split_at_mut_checked<T: SymbolicElement>() {
        let mut input = SymbolicSlice::<T>::any();
        let s = input.as_mut_slice();
        let len = s.len();
        let ptr = s.as_ptr();
        let mid: usize = kani::any();
        let res = s.split_at_mut_checked(mid);
        if mid <= len {
            let (l, r) = res.unwrap();
            assert_eq!(l.len(), mid);
            assert_eq!(r.len(), len - mid);
            assert_eq!(l.as_ptr(), ptr);
            assert_eq!(r.as_ptr(), ptr.wrapping_add(mid));
        } else {
            assert!(res.is_none());
        }
    }

    macro_rules! proof_split_at_checked_pair {
        ($elem:ty, $sc:ident, $scm:ident) => {
            #[kani::proof]
            fn $sc() {
                verify_split_at_checked::<$elem>();
            }

            #[kani::proof]
            fn $scm() {
                verify_split_at_mut_checked::<$elem>();
            }
        };
    }

    proof_split_at_checked_pair!((), check_split_at_checked_unit, check_split_at_mut_checked_unit);
    proof_split_at_checked_pair!(
        AlignedZst,
        check_split_at_checked_azst,
        check_split_at_mut_checked_azst
    );
    proof_split_at_checked_pair!(u8, check_split_at_checked_u8, check_split_at_mut_checked_u8);
    proof_split_at_checked_pair!(
        char,
        check_split_at_checked_char,
        check_split_at_mut_checked_char
    );

    #[kani::proof]
    fn check_split_at_checked_padded() {
        let input = SymbolicSlice::<Padded>::any();
        let len = input.len();
        let mid: usize = kani::any();
        let res = input.as_slice().split_at_checked(mid);
        assert_eq!(res.is_some(), mid <= len);
        kani::cover(res.is_some() && mid > 0 && mid < len, "split_at_checked interior Some");
        kani::cover(res.is_none() && mid > len, "split_at_checked out-of-bounds None");
    }

    #[kani::proof]
    fn check_split_at_mut_checked_padded() {
        let mut input = SymbolicSlice::<Padded>::any();
        let len = input.len();
        let mid: usize = kani::any();
        let res = input.as_mut_slice().split_at_mut_checked(mid);
        assert_eq!(res.is_some(), mid <= len);
        kani::cover(res.is_some() && mid > 0 && mid < len, "split_at_mut_checked interior Some");
        kani::cover(res.is_none() && mid > len, "split_at_mut_checked out-of-bounds None");
    }

    fn verify_get_disjoint_check_valid<
        I: SymbolicIndex + OracleDisjointInterval + GetDisjointMutIndex,
        const N: usize,
    >() {
        let len: usize = kani::any();
        let idx: [I; N] = any_index_array();
        assert_eq!(get_disjoint_check_valid(&idx, len), oracle_expected_disjoint(&idx, len));
    }

    fn verify_get_disjoint_mut<T, I, const N: usize>()
    where
        T: SymbolicElement,
        I: SymbolicIndex + OracleDisjointInterval + GetDisjointMutIndex + SliceIndex<[T]>,
        I::Output: OutputByteRange<T>,
    {
        let mut input = SymbolicSlice::<T>::any();
        let len = input.len();
        let idx: [I; N] = any_index_array();
        let expected = oracle_expected_disjoint(&idx, len);
        let res = input.as_mut_slice().get_disjoint_mut(idx);
        assert_eq!(res.as_ref().err(), expected.as_ref().err());
        if let Ok(outs) = res
            && size_of::<T>() > 0
        {
            if let (Some(o0), Some(o1)) = (outs.get(0), outs.get(1)) {
                let (s0, e0) = (**o0).byte_range();
                let (s1, e1) = (**o1).byte_range();
                assert!(e0 <= s1 || e1 <= s0);
                if let Some(o2) = outs.get(2) {
                    let (s2, e2) = (**o2).byte_range();
                    assert!(e0 <= s2 || e2 <= s0);
                    assert!(e1 <= s2 || e2 <= s1);
                }
            }
        }
    }

    macro_rules! proof_disjoint_safe_suite {
        ($elem:ty, $idx:ty,
         $cv0:ident, $cv1:ident, $cv2:ident, $cv3:ident,
         $gm0:ident, $gm1:ident, $gm2:ident, $gm3:ident) => {
            #[kani::proof]
            fn $cv0() {
                let len: usize = kani::any();
                let backing: [$idx; 1] = any_index_array();
                let idx: &[$idx; 0] = (&backing[..0]).try_into().unwrap();
                assert_eq!(get_disjoint_check_valid(idx, len), Ok(()));
            }

            #[kani::proof]
            fn $cv1() {
                verify_get_disjoint_check_valid::<$idx, 1>();
            }

            #[kani::proof]
            fn $cv2() {
                verify_get_disjoint_check_valid::<$idx, 2>();
            }

            #[kani::proof]
            fn $cv3() {
                verify_get_disjoint_check_valid::<$idx, 3>();
            }

            // `indices: [I; 0]` has compile-time constant length `N = 0` while `input` has
            // arbitrary unbounded slice length; `unwind(1)` with Kani's unwinding assertions
            // discharges CBMC's unsimplified dangling ZST-array iterator back-edge.
            #[kani::proof]
            #[kani::unwind(1)]
            fn $gm0() {
                let mut input = SymbolicSlice::<$elem>::any();
                let idx: [$idx; 0] = [];
                assert!(input.as_mut_slice().get_disjoint_mut(idx).is_ok());
            }

            #[kani::proof]
            fn $gm1() {
                verify_get_disjoint_mut::<$elem, $idx, 1>();
            }

            #[kani::proof]
            fn $gm2() {
                verify_get_disjoint_mut::<$elem, $idx, 2>();
            }

            #[kani::proof]
            fn $gm3() {
                verify_get_disjoint_mut::<$elem, $idx, 3>();
            }
        };
    }

    proof_disjoint_safe_suite!(
        Padded,
        usize,
        check_get_disjoint_check_valid_usize_0,
        check_get_disjoint_check_valid_usize_1,
        check_get_disjoint_check_valid_usize_2,
        check_get_disjoint_check_valid_usize_3,
        check_get_disjoint_mut_usize_0,
        check_get_disjoint_mut_usize_1,
        check_get_disjoint_mut_usize_2,
        check_get_disjoint_mut_usize_3
    );
    proof_disjoint_safe_suite!(
        u8,
        ops::Range<usize>,
        check_get_disjoint_check_valid_ops_range_0,
        check_get_disjoint_check_valid_ops_range_1,
        check_get_disjoint_check_valid_ops_range_2,
        check_get_disjoint_check_valid_ops_range_3,
        check_get_disjoint_mut_ops_range_0,
        check_get_disjoint_mut_ops_range_1,
        check_get_disjoint_mut_ops_range_2,
        check_get_disjoint_mut_ops_range_3
    );
    proof_disjoint_safe_suite!(
        Padded,
        range::Range<usize>,
        check_get_disjoint_check_valid_new_range_0,
        check_get_disjoint_check_valid_new_range_1,
        check_get_disjoint_check_valid_new_range_2,
        check_get_disjoint_check_valid_new_range_3,
        check_get_disjoint_mut_new_range_0,
        check_get_disjoint_mut_new_range_1,
        check_get_disjoint_mut_new_range_2,
        check_get_disjoint_mut_new_range_3
    );
    proof_disjoint_safe_suite!(
        char,
        ops::RangeInclusive<usize>,
        check_get_disjoint_check_valid_ops_inc_0,
        check_get_disjoint_check_valid_ops_inc_1,
        check_get_disjoint_check_valid_ops_inc_2,
        check_get_disjoint_check_valid_ops_inc_3,
        check_get_disjoint_mut_ops_inc_0,
        check_get_disjoint_mut_ops_inc_1,
        check_get_disjoint_mut_ops_inc_2,
        check_get_disjoint_mut_ops_inc_3
    );
    proof_disjoint_safe_suite!(
        AlignedZst,
        range::RangeInclusive<usize>,
        check_get_disjoint_check_valid_new_inc_0,
        check_get_disjoint_check_valid_new_inc_1,
        check_get_disjoint_check_valid_new_inc_2,
        check_get_disjoint_check_valid_new_inc_3,
        check_get_disjoint_mut_new_inc_0,
        check_get_disjoint_mut_new_inc_1,
        check_get_disjoint_mut_new_inc_2,
        check_get_disjoint_mut_new_inc_3
    );

    #[kani::proof]
    fn check_get_disjoint_check_valid_outcomes() {
        let len: usize = kani::any();
        let idx: [ops::Range<usize>; 2] = any_index_array();
        let res = get_disjoint_check_valid(&idx, len);
        assert_eq!(res, oracle_expected_disjoint(&idx, len));
        kani::cover(res == Ok(()), "get_disjoint_check_valid Ok");
        kani::cover(
            res == Err(GetDisjointMutError::IndexOutOfBounds),
            "get_disjoint_check_valid OOB",
        );
        kani::cover(
            res == Err(GetDisjointMutError::OverlappingIndices),
            "get_disjoint_check_valid Overlapping",
        );
    }

    #[kani::proof]
    fn check_get_disjoint_mut_empty_range() {
        let mut input = SymbolicSlice::<u8>::any();
        let len = input.len();
        let pos: usize = kani::any_where(|p| *p <= len);
        let res = input.as_mut_slice().get_disjoint_mut([pos..pos, 0..len]);
        if len == 0 || pos == 0 || pos == len {
            assert!(res.is_ok());
        } else {
            assert_eq!(res, Err(GetDisjointMutError::OverlappingIndices));
        }
        kani::cover(len >= 2 && pos == 0 && res.is_ok(), "boundary empty range does not overlap");
        kani::cover(
            len >= 2 && pos > 0 && pos < len && res == Err(GetDisjointMutError::OverlappingIndices),
            "interior empty range overlaps enclosing slice",
        );
    }

    // -------------------------------------------------------------------------
    // Safe loop-based algorithms: `reverse`, `binary_search_by`, and
    // `partition_dedup_by`.
    fn verify_reverse<T: SymbolicElement>() -> usize {
        let mut input = SymbolicSlice::<T>::any();
        let len = input.len();
        input.as_mut_slice().reverse();
        len
    }

    #[kani::proof]
    fn check_reverse_unit() {
        verify_reverse::<()>();
    }

    #[kani::proof]
    fn check_reverse_azst() {
        verify_reverse::<AlignedZst>();
    }

    #[kani::proof]
    fn check_reverse_u8() {
        let len = verify_reverse::<u8>();
        kani::cover(len == 0, "empty non-ZST slice reverse");
        kani::cover(len >= 4, "multi-element byte slice reverse");
    }

    #[kani::proof]
    fn check_reverse_char() {
        let len = verify_reverse::<char>();
        kani::cover(len >= 3 && !len.is_multiple_of(2), "odd-length char slice reverse");
    }

    #[kani::proof]
    fn check_reverse_padded() {
        verify_reverse::<Padded>();
    }

    #[kani::proof]
    fn check_reverse_noncopy() {
        verify_reverse::<NonCopyPadded>();
    }

    // Stock Kani 0.68.0's `LoopContractPass::move_storagelive_call_to_loophead` hoists
    // `self.get_unchecked(mid)` ahead of `while size > 1` if a loop contract is attached
    // to `binary_search_by`. Bounding `len <= 32` with `#[kani::unwind(6)]` verifies all
    // `0..=5` halving depths (including odd-size `select_unpredictable` rounding) completely
    // under Kani's unwinding assertions without modifying production code or Kani, while
    // `verifast-proofs/core/slice/mod.rs/` supplies the generic unbounded proof (for arbitrary
    // `T`, stateful `F: FnMut`, unbounded length, and unwind safety).
    fn verify_binary_search_by<T: SymbolicElement>() -> (usize, Result<usize, usize>) {
        let len: usize = kani::any_where(|l| *l <= 32);
        let input = SymbolicSlice::<T>::with_len(len);
        let mut steps: usize = 0;
        let step_ref = &mut steps;
        let result = input.as_slice().binary_search_by(|_| {
            *step_ref = step_ref.saturating_add(1);
            kani::any::<i8>().cmp(&0)
        });
        match result {
            Ok(i) => assert!(i < len),
            Err(i) => assert!(i <= len),
        }
        if len <= 1 {
            assert_eq!(steps, len);
        } else {
            assert!(steps >= 2 && steps <= 6);
        }
        (len, result)
    }

    macro_rules! proof_binary_search_by {
        ($name:ident, $elem:ty) => {
            #[kani::proof]
            #[kani::unwind(6)]
            fn $name() {
                let _ = verify_binary_search_by::<$elem>();
            }
        };
    }

    proof_binary_search_by!(check_binary_search_by_unit, ());
    proof_binary_search_by!(check_binary_search_by_azst, AlignedZst);
    proof_binary_search_by!(check_binary_search_by_u8, u8);
    proof_binary_search_by!(check_binary_search_by_char, char);

    #[kani::proof]
    #[kani::unwind(6)]
    fn check_binary_search_by_padded() {
        let (len, result) = verify_binary_search_by::<Padded>();
        kani::cover(len > 1 && result.is_ok(), "binary_search_by returns Ok");
        kani::cover(len > 1 && result.is_err(), "binary_search_by returns Err");
    }

    fn verify_partition_dedup_by<T: SymbolicElement>() {
        let mut input = SymbolicSlice::<T>::any();
        let len = input.len();
        let ptr = input.as_slice().as_ptr();
        let (dedup, dup) = input.as_mut_slice().partition_dedup_by(|_, _| kani::any());
        assert_eq!(dedup.len() + dup.len(), len);
        assert!(len == 0 || !dedup.is_empty());
        assert_eq!(dedup.as_ptr(), ptr);
        if len > 1 {
            assert_eq!(dup.as_ptr(), ptr.wrapping_add(dedup.len()));
        }
    }

    macro_rules! proof_partition_dedup_by {
        ($name:ident, $elem:ty) => {
            #[kani::proof]
            fn $name() {
                verify_partition_dedup_by::<$elem>();
            }
        };
    }

    proof_partition_dedup_by!(check_partition_dedup_by_unit, ());
    proof_partition_dedup_by!(check_partition_dedup_by_azst, AlignedZst);
    proof_partition_dedup_by!(check_partition_dedup_by_char, char);
    proof_partition_dedup_by!(check_partition_dedup_by_padded, Padded);
    proof_partition_dedup_by!(check_partition_dedup_by_noncopy, NonCopyPadded);

    #[kani::proof]
    fn check_partition_dedup_by_u8() {
        let mut input = SymbolicSlice::<u8>::any();
        let len = input.len();
        let mask: u8 = kani::any();
        let (dedup, dup) = input.as_mut_slice().partition_dedup_by(move |read, previous| {
            let same_bucket = (*read & mask) == (*previous & mask);
            kani::cover(
                !same_bucket && ptr::from_ref(read) != ptr::from_ref(previous).wrapping_add(1),
                "different buckets with next_read greater than next_write trigger a swap",
            );
            same_bucket
        });
        assert_eq!(dedup.len() + dup.len(), len);
        kani::cover(
            dedup.len() >= 2 && !dup.is_empty(),
            "partition_dedup_by completes with multi-element dedup and non-empty dup",
        );
    }

    // -------------------------------------------------------------------------
    // Safe rotation abstractions: `rotate_left` and `rotate_right` across ZST,
    // stack-buffered memmove, block-swap, word-rescaled block-swap, short/large
    // GCD cycle algorithms, and out-of-bounds panics (complemented by the
    // generic unbounded memory-safety and ownership-preservation proof, with
    // exact `list_rotate` postconditions on memmove/swap, in `verifast-proofs`).
    fn rotation_split(len: usize) -> usize {
        kani::any_where(|mid| *mid <= len)
    }

    fn bounded_swap_quotients(left: usize, right: usize, buf: usize) -> bool {
        let (hi, lo) = if left >= right { (left, right) } else { (right, left) };
        lo <= buf || hi - lo <= buf
    }

    #[kani::proof]
    #[kani::unwind(2)]
    fn check_rotate_left_u8_swap() {
        let mut input = SymbolicSlice::<u8>::any();
        let mid = rotation_split(input.len);
        let right = input.len - mid;
        let buffered = size_of::<[usize; 32]>();
        kani::assume(mid > buffered && right > buffered);
        kani::assume(bounded_swap_quotients(mid, right, buffered));
        input.as_mut_slice().rotate_left(mid);
        kani::cover(mid > right, "u8 asymmetric block-swap + tail memmove rotate_left");
    }

    #[kani::proof]
    #[kani::unwind(2)]
    fn check_rotate_right_u8_swap() {
        let mut input = SymbolicSlice::<u8>::any();
        let k = rotation_split(input.len);
        let left = input.len - k;
        let buffered = size_of::<[usize; 32]>();
        kani::assume(k > buffered && left > buffered);
        kani::assume(bounded_swap_quotients(left, k, buffered));
        input.as_mut_slice().rotate_right(k);
        kani::cover(k > left, "u8 asymmetric block-swap + tail memmove rotate_right");
    }

    #[kani::proof]
    #[kani::unwind(2)]
    fn check_rotate_left_rescaled() {
        let mut input = SymbolicSlice::<Rescaled64>::any();
        let mid = rotation_split(input.len);
        let right = input.len - mid;
        let buffered = size_of::<[usize; 32]>() / size_of::<usize>();
        let ratio = size_of::<Rescaled64>() / size_of::<usize>();
        kani::assume(ratio * min(mid, right) > buffered);
        kani::assume(bounded_swap_quotients(mid * ratio, right * ratio, buffered));
        input.as_mut_slice().rotate_left(mid);
        kani::cover(mid > 0 && right > 0, "machine-word rescaled rotate_left");
    }

    #[kani::proof]
    #[kani::unwind(2)]
    fn check_rotate_right_rescaled() {
        let mut input = SymbolicSlice::<Rescaled64>::any();
        let k = rotation_split(input.len);
        let left = input.len - k;
        let buffered = size_of::<[usize; 32]>() / size_of::<usize>();
        let ratio = size_of::<Rescaled64>() / size_of::<usize>();
        kani::assume(ratio * min(left, k) > buffered);
        kani::assume(bounded_swap_quotients(left * ratio, k * ratio, buffered));
        input.as_mut_slice().rotate_right(k);
        kani::cover(k > 0 && left > 0, "machine-word rescaled rotate_right");
    }

    #[kani::proof]
    #[kani::unwind(1)]
    fn check_rotate_left_u8_buffered() {
        let mut input = SymbolicSlice::<u8>::any();
        let mid = rotation_split(input.len);
        let right = input.len - mid;
        let buffered = size_of::<[usize; 32]>();
        kani::assume(mid <= buffered || right <= buffered);
        input.as_mut_slice().rotate_left(mid);
        kani::cover(mid == 0 || right == 0, "u8 rotate_left boundary no-op");
        kani::cover(mid > 0 && right > 0, "u8 rotate_left stack-buffered memmove");
    }

    #[kani::proof]
    #[kani::unwind(1)]
    fn check_rotate_right_u8_buffered() {
        let mut input = SymbolicSlice::<u8>::any();
        let k = rotation_split(input.len);
        let left = input.len - k;
        let buffered = size_of::<[usize; 32]>();
        kani::assume(k <= buffered || left <= buffered);
        input.as_mut_slice().rotate_right(k);
        kani::cover(k > 0 && left > 0, "u8 rotate_right stack-buffered memmove");
    }

    #[kani::proof]
    #[kani::unwind(1)]
    fn check_rotate_left_padded_buffered() {
        let mut input = SymbolicSlice::<Padded>::any();
        let mid = rotation_split(input.len);
        let right = input.len - mid;
        let buffered = size_of::<[usize; 32]>() / size_of::<Padded>();
        kani::assume(mid <= buffered || right <= buffered);
        input.as_mut_slice().rotate_left(mid);
    }

    #[kani::proof]
    #[kani::unwind(1)]
    fn check_rotate_right_char_buffered() {
        let mut input = SymbolicSlice::<char>::any();
        let k = rotation_split(input.len);
        let left = input.len - k;
        let buffered = size_of::<[usize; 32]>() / size_of::<char>();
        kani::assume(k <= buffered || left <= buffered);
        input.as_mut_slice().rotate_right(k);
    }

    #[kani::proof]
    #[kani::unwind(1)]
    fn check_rotate_right_large_buffered() {
        let mut input = SymbolicSlice::<LargeGcd64>::any();
        let len = input.len();
        let k = rotation_split(len);
        let left = len - k;
        let buffered = size_of::<[usize; 32]>() / size_of::<LargeGcd64>();
        kani::assume(min(left, k) <= buffered);
        input.as_mut_slice().rotate_right(k);
        kani::cover(k > 0 && left > 64, "unbounded large-element buffered rotate_right");
    }

    #[kani::proof]
    #[kani::unwind(10)]
    fn check_rotate_left_gcd_short() {
        let mut input = SymbolicSlice::<ShortGcd32>::with_len(18);
        let mid = 9;
        input.as_mut_slice().rotate_left(mid);
        kani::cover(input.len() == 18, "short GCD rotate_left with 9 cycles");
    }

    #[kani::proof]
    #[kani::unwind(10)]
    fn check_rotate_right_gcd_short() {
        let mut input = SymbolicSlice::<ShortGcd32>::with_len(18);
        let k = 9;
        input.as_mut_slice().rotate_right(k);
        kani::cover(input.len() == 18, "short GCD rotate_right with 9 cycles");
    }

    #[kani::proof]
    #[kani::unwind(6)]
    fn check_rotate_left_gcd_large() {
        let mut backing = SymbolicSlice::<LargeGcd260>::with_len(5);
        let len: usize = kani::any_where(|l| *l >= 2 && *l <= 5);
        let mid: usize = kani::any_where(|m| *m >= 1 && *m < len);
        let right = len - mid;
        backing.as_mut_slice()[..len].rotate_left(mid);
        kani::cover(mid != right, "large-element asymmetric GCD rotate_left");
        kani::cover(len == 4 && mid == 2, "large-element multi-cycle GCD rotate_left");
    }

    #[kani::proof]
    #[kani::unwind(6)]
    fn check_rotate_right_gcd_large() {
        let mut backing = SymbolicSlice::<LargeGcd260>::with_len(5);
        let len: usize = kani::any_where(|l| *l >= 2 && *l <= 5);
        let k: usize = kani::any_where(|m| *m >= 1 && *m < len);
        let left = len - k;
        backing.as_mut_slice()[..len].rotate_right(k);
        kani::cover(k != left, "large-element asymmetric GCD rotate_right");
        kani::cover(len == 4 && k == 2, "large-element multi-cycle GCD rotate_right");
    }

    #[kani::proof]
    #[kani::unwind(1)]
    fn check_rotate_left_zst() {
        let mut input = SymbolicSlice::<AlignedZst>::any();
        let len = input.len();
        let mid = rotation_split(len);
        input.as_mut_slice().rotate_left(mid);
        kani::cover(mid > 0 && mid < len, "unbounded ZST rotate_left");
    }

    #[kani::proof]
    #[kani::unwind(1)]
    fn check_rotate_right_zst() {
        let mut input = SymbolicSlice::<AlignedZst>::any();
        let len = input.len();
        let k = rotation_split(len);
        input.as_mut_slice().rotate_right(k);
        kani::cover(k > 0 && k < len, "unbounded ZST rotate_right");
    }

    #[kani::proof]
    #[kani::unwind(1)]
    #[kani::should_panic]
    fn check_rotate_left_oob_panic() {
        let mut input = SymbolicSlice::<u8>::any();
        let mid: usize = kani::any_where(|m| *m > input.len);
        input.as_mut_slice().rotate_left(mid);
    }

    #[kani::proof]
    #[kani::unwind(1)]
    #[kani::should_panic]
    fn check_rotate_right_oob_panic() {
        let mut input = SymbolicSlice::<Padded>::any();
        let k: usize = kani::any_where(|m| *m > input.len);
        input.as_mut_slice().rotate_right(k);
    }

    // -------------------------------------------------------------------------
    // Safe slice copying and swapping: `copy_from_slice`, `copy_within`, and
    // `swap_with_slice` (including length-mismatch and out-of-bounds panics).
    fn verify_copy_from_slice_unbounded<T: SymbolicElement + Copy>() -> usize {
        let mut dst = SymbolicSlice::<T>::any();
        let src = SymbolicSlice::<T>::any();
        let len = dst.len();
        dst.as_mut_slice().copy_from_slice(src.as_slice());
        len
    }

    macro_rules! proof_copy_from_slice_unbounded {
        ($name:ident, $elem:ty) => {
            #[kani::proof_for_contract(<[$elem]>::copy_from_slice)]
            fn $name() {
                let _ = verify_copy_from_slice_unbounded::<$elem>();
            }
        };
    }

    proof_copy_from_slice_unbounded!(check_copy_from_slice_unbounded_unit, ());
    proof_copy_from_slice_unbounded!(check_copy_from_slice_unbounded_azst, AlignedZst);
    proof_copy_from_slice_unbounded!(check_copy_from_slice_unbounded_char, char);
    proof_copy_from_slice_unbounded!(check_copy_from_slice_unbounded_padded, Padded);
    proof_copy_from_slice_unbounded!(check_copy_from_slice_unbounded_nonzero, NonZero<u32>);

    #[kani::proof_for_contract(<[u8]>::copy_from_slice)]
    fn check_copy_from_slice_unbounded_u8() {
        let len = verify_copy_from_slice_unbounded::<u8>();
        kani::cover(len > 64, "unbounded copy_from_slice beyond fixed 32-element harness");
    }

    #[kani::proof]
    #[kani::should_panic]
    fn check_copy_from_slice_len_mismatch_u8() {
        let mut dst = SymbolicSlice::<u8>::any();
        let src = SymbolicSlice::<u8>::any();
        kani::assume(dst.len() != src.len());
        dst.as_mut_slice().copy_from_slice(src.as_slice());
    }

    #[kani::proof]
    #[kani::should_panic]
    fn check_copy_from_slice_len_mismatch_padded() {
        let mut dst = SymbolicSlice::<Padded>::any();
        let src = SymbolicSlice::<Padded>::any();
        kani::assume(dst.len() != src.len());
        dst.as_mut_slice().copy_from_slice(src.as_slice());
    }

    #[kani::proof]
    fn check_copy_within_u8_overlap() {
        let mut input = SymbolicSlice::<u8>::any();
        let len = input.len();
        let start: usize = kani::any_where(|s| *s <= len);
        let end: usize = kani::any_where(|e| *e >= start && *e <= len);
        let count = end - start;
        let dest: usize = kani::any_where(|d| *d <= len - count);
        input.as_mut_slice().copy_within(start..end, dest);
        kani::cover(
            count >= 2 && dest > start && dest < end,
            "copy_within overlapping forward memmove",
        );
        kani::cover(
            count >= 2 && dest < start && dest + count > start,
            "copy_within overlapping backward memmove",
        );
    }

    #[kani::proof]
    fn check_copy_within_padded_inclusive() {
        let mut input = SymbolicSlice::<Padded>::any();
        let len = input.len();
        kani::assume(len > 0);
        let start: usize = kani::any_where(|s| *s < len);
        let end: usize = kani::any_where(|e| *e >= start && *e < len);
        let count = end - start + 1;
        let dest: usize = kani::any_where(|d| *d <= len - count);
        input.as_mut_slice().copy_within(start..=end, dest);
    }

    #[kani::proof]
    fn check_copy_within_char_one_sided() {
        let mut input = SymbolicSlice::<char>::any();
        let len = input.len();
        match kani::any::<u8>() % 4 {
            0 => {
                let start: usize = kani::any_where(|s| *s <= len);
                let dest: usize = kani::any_where(|d| *d <= start);
                input.as_mut_slice().copy_within(start.., dest);
            }
            1 => {
                let end: usize = kani::any_where(|e| *e <= len);
                let dest: usize = kani::any_where(|d| *d <= len - end);
                input.as_mut_slice().copy_within(..end, dest);
            }
            2 => {
                kani::assume(len > 0);
                let end: usize = kani::any_where(|e| *e < len);
                let dest: usize = kani::any_where(|d| *d <= len - (end + 1));
                input.as_mut_slice().copy_within(..=end, dest);
            }
            _ => {
                input.as_mut_slice().copy_within(.., 0);
            }
        }
    }

    #[kani::proof]
    fn check_copy_within_azst_bounds() {
        let mut input = SymbolicSlice::<AlignedZst>::any();
        let len = input.len();
        let b = (symbolic_bound(), symbolic_bound());
        let Ok(r) = index::try_into_slice_range(len, b) else { return };
        let count = r.end - r.start;
        let dest: usize = kani::any_where(|d| *d <= len - count);
        input.as_mut_slice().copy_within(b, dest);
    }

    #[kani::proof]
    fn check_copy_within_unit() {
        let mut input = SymbolicSlice::<()>::any();
        let len = input.len();
        let start: usize = kani::any_where(|s| *s <= len);
        let end: usize = kani::any_where(|e| *e >= start && *e <= len);
        let dest: usize = kani::any_where(|d| *d <= len - (end - start));
        input.as_mut_slice().copy_within(start..end, dest);
    }

    #[kani::proof]
    #[kani::should_panic]
    fn check_copy_within_reversed_range_panic() {
        let mut input = SymbolicSlice::<u8>::any();
        let len = input.len();
        let end: usize = kani::any_where(|e| *e < len);
        let start: usize = kani::any_where(|s| *s > end && *s <= len);
        input.as_mut_slice().copy_within(start..end, 0);
    }

    #[kani::proof]
    #[kani::should_panic]
    fn check_copy_within_src_oob_panic() {
        let mut input = SymbolicSlice::<Padded>::any();
        let len = input.len();
        kani::assume(len < usize::MAX);
        let start: usize = kani::any_where(|s| *s <= len);
        let end: usize = kani::any_where(|e| *e > len);
        input.as_mut_slice().copy_within(start..end, 0);
    }

    #[kani::proof]
    #[kani::should_panic]
    fn check_copy_within_dest_oob_panic() {
        let mut input = SymbolicSlice::<u8>::any();
        let len = input.len();
        let start: usize = kani::any_where(|s| *s <= len);
        let end: usize = kani::any_where(|e| *e >= start && *e <= len);
        let max_dest = len - (end - start);
        kani::assume(max_dest < usize::MAX);
        let dest: usize = kani::any_where(|d| *d > max_dest);
        input.as_mut_slice().copy_within(start..end, dest);
    }

    fn verify_swap_with_slice<T: SymbolicElement>() -> usize {
        let len = kani::any();
        let mut lhs = SymbolicSlice::<T>::with_len(len);
        let mut rhs = SymbolicSlice::<T>::with_len(len);
        lhs.as_mut_slice().swap_with_slice(rhs.as_mut_slice());
        len
    }

    macro_rules! proof_swap_with_slice {
        ($name:ident, $elem:ty) => {
            #[kani::proof]
            fn $name() {
                let _ = verify_swap_with_slice::<$elem>();
            }
        };
    }

    proof_swap_with_slice!(check_swap_with_slice_unit, ());
    proof_swap_with_slice!(check_swap_with_slice_azst, AlignedZst);
    proof_swap_with_slice!(check_swap_with_slice_char, char);
    proof_swap_with_slice!(check_swap_with_slice_padded, Padded);
    proof_swap_with_slice!(check_swap_with_slice_noncopy, NonCopyPadded);

    #[kani::proof]
    fn check_swap_with_slice_u8() {
        let len = verify_swap_with_slice::<u8>();
        let chunk = size_of::<*const ()>();
        kani::cover(
            len >= 2 * chunk + 1 && !len.is_multiple_of(chunk),
            "two or more chunks and a nonempty tail",
        );
    }

    #[kani::proof]
    #[kani::should_panic]
    fn check_swap_with_slice_len_mismatch_panic() {
        let mut lhs = SymbolicSlice::<Padded>::any();
        let mut rhs = SymbolicSlice::<Padded>::any();
        kani::assume(lhs.len() != rhs.len());
        lhs.as_mut_slice().swap_with_slice(rhs.as_mut_slice());
    }

    // -------------------------------------------------------------------------
    // Safe SIMD alignment splitting: `as_simd` and `as_simd_mut` across
    // `LANES in {1, 3, 4, 16}` (including non-power-of-two packed SIMD vectors)
    // and arbitrary sub-vector byte offsets.
    #[kani::proof]
    fn check_as_simd_u8_lanes_4() {
        with_unbounded_byte_shifted_slice::<u8, _>(7, |s| {
            let len = s.len();
            let (p, m, suf) = (&*s).as_simd::<4>();
            assert_eq!(p.len() + m.len() * 4 + suf.len(), len);
            assert!(m.is_empty() || m.as_ptr().addr().is_multiple_of(align_of::<Simd<u8, 4>>()));
            kani::cover(
                !p.is_empty() && !m.is_empty() && !suf.is_empty(),
                "as_simd::<4> produces non-empty prefix, middle, and suffix",
            );
        });
    }

    #[kani::proof]
    fn check_as_simd_mut_u8_lanes_4() {
        with_unbounded_byte_shifted_slice::<u8, _>(7, |s| {
            let len = s.len();
            let (p, m, suf) = s.as_simd_mut::<4>();
            assert_eq!(p.len() + m.len() * 4 + suf.len(), len);
            assert!(m.is_empty() || m.as_ptr().addr().is_multiple_of(align_of::<Simd<u8, 4>>()));
            kani::cover(
                !p.is_empty() && !m.is_empty() && !suf.is_empty(),
                "as_simd_mut::<4> produces non-empty prefix, middle, and suffix",
            );
        });
    }

    #[kani::proof]
    fn check_as_simd_u8_lanes_3() {
        with_unbounded_byte_shifted_slice::<u8, _>(7, |s| {
            let len = s.len();
            let (p, m, suf) = (&*s).as_simd::<3>();
            assert_eq!(p.len() + m.len() * 3 + suf.len(), len);
            assert!(m.is_empty() || m.as_ptr().addr().is_multiple_of(align_of::<Simd<u8, 3>>()));
            kani::cover(!m.is_empty(), "non-power-of-two LANES=3 packed Simd middle slice");
        });
    }

    #[kani::proof]
    fn check_as_simd_mut_u8_lanes_3() {
        with_unbounded_byte_shifted_slice::<u8, _>(7, |s| {
            let len = s.len();
            let (p, m, suf) = s.as_simd_mut::<3>();
            assert_eq!(p.len() + m.len() * 3 + suf.len(), len);
            assert!(m.is_empty() || m.as_ptr().addr().is_multiple_of(align_of::<Simd<u8, 3>>()));
        });
    }

    #[kani::proof]
    fn check_as_simd_u8_lanes_16() {
        with_unbounded_byte_shifted_slice::<u8, _>(31, |s| {
            let len = s.len();
            let (p, m, suf) = (&*s).as_simd::<16>();
            assert_eq!(p.len() + m.len() * 16 + suf.len(), len);
            assert!(m.is_empty() || m.as_ptr().addr().is_multiple_of(align_of::<Simd<u8, 16>>()));
        });
    }

    #[kani::proof]
    fn check_as_simd_mut_u8_lanes_16() {
        with_unbounded_byte_shifted_slice::<u8, _>(31, |s| {
            let len = s.len();
            let (p, m, suf) = s.as_simd_mut::<16>();
            assert_eq!(p.len() + m.len() * 16 + suf.len(), len);
            assert!(m.is_empty() || m.as_ptr().addr().is_multiple_of(align_of::<Simd<u8, 16>>()));
        });
    }

    #[kani::proof]
    fn check_as_simd_u32_lanes_1_and_4() {
        let input = SymbolicSlice::<u32>::any();
        let len = input.len();
        let (p1, m1, s1) = input.as_slice().as_simd::<1>();
        assert_eq!(p1.len() + m1.len() + s1.len(), len);
        let (p4, m4, s4) = input.as_slice().as_simd::<4>();
        assert_eq!(p4.len() + m4.len() * 4 + s4.len(), len);
    }

    #[kani::proof]
    fn check_as_simd_mut_u64_lanes_3() {
        let mut input = SymbolicSlice::<u64>::any();
        let len = input.len();
        let (p, m, suf) = input.as_mut_slice().as_simd_mut::<3>();
        assert_eq!(p.len() + m.len() * 3 + suf.len(), len);
        assert!(m.is_empty() || m.as_ptr().addr().is_multiple_of(align_of::<Simd<u64, 3>>()));
    }
}
