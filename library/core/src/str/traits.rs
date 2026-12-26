//! Trait implementations for `str`.

#[cfg(kani)]
use safety::{ensures, requires};

use super::ParseBoolError;
use crate::cmp::Ordering;
use crate::intrinsics::unchecked_sub;
#[cfg(kani)]
use crate::kani;
use crate::slice::SliceIndex;
use crate::ub_checks::assert_unsafe_precondition;
use crate::{ops, range};

/// Implements ordering of strings.
///
/// Strings are ordered  [lexicographically](Ord#lexicographical-comparison) by their byte values. This orders Unicode code
/// points based on their positions in the code charts. This is not necessarily the same as
/// "alphabetical" order, which varies by language and locale. Sorting strings according to
/// culturally-accepted standards requires locale-specific data that is outside the scope of
/// the `str` type.
#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_const_unstable(feature = "const_cmp", issue = "143800")]
const impl Ord for str {
    #[inline]
    fn cmp(&self, other: &str) -> Ordering {
        self.as_bytes().cmp(other.as_bytes())
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_const_unstable(feature = "const_cmp", issue = "143800")]
const impl PartialEq for str {
    #[inline]
    fn eq(&self, other: &str) -> bool {
        self.as_bytes() == other.as_bytes()
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_const_unstable(feature = "const_cmp", issue = "143800")]
const impl Eq for str {}

/// Implements comparison operations on strings.
///
/// Strings are compared [lexicographically](Ord#lexicographical-comparison) by their byte values. This compares Unicode code
/// points based on their positions in the code charts. This is not necessarily the same as
/// "alphabetical" order, which varies by language and locale. Comparing strings according to
/// culturally-accepted standards requires locale-specific data that is outside the scope of
/// the `str` type.
#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_const_unstable(feature = "const_cmp", issue = "143800")]
const impl PartialOrd for str {
    #[inline]
    fn partial_cmp(&self, other: &str) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_const_unstable(feature = "const_index", issue = "143775")]
const impl<I> ops::Index<I> for str
where
    I: [const] SliceIndex<str>,
{
    type Output = I::Output;

    #[inline]
    fn index(&self, index: I) -> &I::Output {
        index.index(self)
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_const_unstable(feature = "const_index", issue = "143775")]
const impl<I> ops::IndexMut<I> for str
where
    I: [const] SliceIndex<str>,
{
    #[inline]
    fn index_mut(&mut self, index: I) -> &mut I::Output {
        index.index_mut(self)
    }
}

/// Implements substring slicing with syntax `&self[..]` or `&mut self[..]`.
///
/// Returns a slice of the whole string, i.e., returns `&self` or `&mut
/// self`. Equivalent to `&self[0 .. len]` or `&mut self[0 .. len]`. Unlike
/// other indexing operations, this can never panic.
///
/// This operation is *O*(1).
///
/// Prior to 1.20.0, these indexing operations were still supported by
/// direct implementation of `Index` and `IndexMut`.
///
/// Equivalent to `&self[0 .. len]` or `&mut self[0 .. len]`.
#[stable(feature = "str_checked_slicing", since = "1.20.0")]
#[rustc_const_unstable(feature = "const_index", issue = "143775")]
const unsafe impl SliceIndex<str> for ops::RangeFull {
    type Output = str;
    #[inline]
    fn get(self, slice: &str) -> Option<&Self::Output> {
        Some(slice)
    }
    #[inline]
    fn get_mut(self, slice: &mut str) -> Option<&mut Self::Output> {
        Some(slice)
    }
    #[inline]
    #[cfg_attr(kani, requires(kani_spec::valid_str_raw_ptr(slice)))]
    #[cfg_attr(kani, ensures(|result|
        (*result).cast::<u8>() == old(slice.cast::<u8>())
            && (*result as *const [u8]).len() == old((slice as *const [u8]).len())
    ))]
    unsafe fn get_unchecked(self, slice: *const str) -> *const Self::Output {
        slice
    }
    #[inline]
    #[cfg_attr(kani, requires(kani_spec::valid_str_raw_ptr_mut(slice)))]
    #[cfg_attr(kani, ensures(|result|
        (*result).cast::<u8>() == old(slice.cast::<u8>())
            && (*result as *const [u8]).len() == old((slice as *const [u8]).len())
    ))]
    unsafe fn get_unchecked_mut(self, slice: *mut str) -> *mut Self::Output {
        slice
    }
    #[inline]
    fn index(self, slice: &str) -> &Self::Output {
        slice
    }
    #[inline]
    fn index_mut(self, slice: &mut str) -> &mut Self::Output {
        slice
    }
}

/// Check that a range is in bounds for slicing a string.
/// If this returns true, it is safe to call `slice.get_unchecked(range)` or
/// `slice.get_unchecked_mut(range)`.
#[inline(always)]
const fn check_range(slice: &str, range: crate::range::Range<usize>) -> bool {
    let crate::range::Range { start, end } = range;
    let bytes = slice.as_bytes();

    if start > end || end > slice.len() {
        return false;
    }

    if start == slice.len() {
        // If `start == slice.len()`, then `end == slice.len()` must also be true.
        return true;
    }

    // SAFETY:
    // `start > end || end > slice.len()` is false, so `start <= end <= slice.len()` is true.
    // `start == slice.len()` is false, so `start < slice.len()` is also true.
    //
    // No need to check for `end == 0`, because if `end == 0` is true then `start == slice.len()`
    // would also be true, which is already handled above.
    unsafe {
        (start == 0 || bytes.as_ptr().add(start).read().is_utf8_char_boundary())
            && (end == slice.len() || bytes.as_ptr().add(end).read().is_utf8_char_boundary())
    }
}

/// Implements substring slicing with syntax `&self[begin .. end]` or `&mut
/// self[begin .. end]`.
///
/// Returns a slice of the given string from the byte range
/// [`begin`, `end`).
///
/// This operation is *O*(1).
///
/// Prior to 1.20.0, these indexing operations were still supported by
/// direct implementation of `Index` and `IndexMut`.
///
/// # Panics
///
/// Panics if `begin` or `end` does not point to the starting byte offset of
/// a character (as defined by `is_char_boundary`), if `begin > end`, or if
/// `end > len`.
///
/// # Examples
///
/// ```
/// let s = "Löwe 老虎 Léopard";
/// assert_eq!(&s[0 .. 1], "L");
///
/// assert_eq!(&s[1 .. 9], "öwe 老");
///
/// // these will panic:
/// // byte 2 lies within `ö`:
/// // &s[2 ..3];
///
/// // byte 8 lies within `老`
/// // &s[1 .. 8];
///
/// // byte 100 is outside the string
/// // &s[3 .. 100];
/// ```
#[stable(feature = "str_checked_slicing", since = "1.20.0")]
#[rustc_const_unstable(feature = "const_index", issue = "143775")]
const unsafe impl SliceIndex<str> for ops::Range<usize> {
    type Output = str;
    #[inline]
    fn get(self, slice: &str) -> Option<&Self::Output> {
        range::Range::from(self).get(slice)
    }
    #[inline]
    fn get_mut(self, slice: &mut str) -> Option<&mut Self::Output> {
        range::Range::from(self).get_mut(slice)
    }
    #[inline]
    #[track_caller]
    #[cfg_attr(kani, requires(
        kani_spec::valid_str_raw_ptr(slice)
            && self.start <= self.end
            && self.end <= (slice as *const [u8]).len()
    ))]
    #[cfg_attr(kani, ensures(|result|
        (*result).cast::<u8>() == old(slice.cast::<u8>()).wrapping_add(old(self.start))
            && (*result as *const [u8]).len() == old(self.end) - old(self.start)
    ))]
    unsafe fn get_unchecked(self, slice: *const str) -> *const Self::Output {
        let slice = slice as *const [u8];

        assert_unsafe_precondition!(
            // We'd like to check that the bounds are on char boundaries,
            // but there's not really a way to do so without reading
            // behind the pointer, which has aliasing implications.
            // It's also not possible to move this check up to
            // `str::get_unchecked` without adding a special function
            // to `SliceIndex` just for this.
            check_library_ub,
            "str::get_unchecked requires that the range is within the string slice",
            (
                start: usize = self.start,
                end: usize = self.end,
                len: usize = slice.len()
            ) => end >= start && end <= len,
        );

        // SAFETY: the caller guarantees that `self` is in bounds of `slice`
        // which satisfies all the conditions for `add`.
        unsafe {
            let new_len = unchecked_sub(self.end, self.start);
            slice.as_ptr().add(self.start).cast_slice(new_len) as *const str
        }
    }
    #[inline]
    #[track_caller]
    #[cfg_attr(kani, requires(
        kani_spec::valid_str_raw_ptr_mut(slice)
            && self.start <= self.end
            && self.end <= (slice as *const [u8]).len()
    ))]
    #[cfg_attr(kani, ensures(|result|
        (*result).cast::<u8>() == old(slice.cast::<u8>()).wrapping_add(old(self.start))
            && (*result as *const [u8]).len() == old(self.end) - old(self.start)
    ))]
    unsafe fn get_unchecked_mut(self, slice: *mut str) -> *mut Self::Output {
        let slice = slice as *mut [u8];

        assert_unsafe_precondition!(
            check_library_ub,
            "str::get_unchecked_mut requires that the range is within the string slice",
            (
                start: usize = self.start,
                end: usize = self.end,
                len: usize = slice.len()
            ) => end >= start && end <= len,
        );

        // SAFETY: see comments for `get_unchecked`.
        unsafe {
            let new_len = unchecked_sub(self.end, self.start);
            slice.as_mut_ptr().add(self.start).cast_slice(new_len) as *mut str
        }
    }
    #[inline]
    fn index(self, slice: &str) -> &Self::Output {
        range::Range::from(self).index(slice)
    }
    #[inline]
    fn index_mut(self, slice: &mut str) -> &mut Self::Output {
        range::Range::from(self).index_mut(slice)
    }
}

#[stable(feature = "new_range_api", since = "1.96.0")]
#[rustc_const_unstable(feature = "const_index", issue = "143775")]
const unsafe impl SliceIndex<str> for range::Range<usize> {
    type Output = str;
    #[inline]
    fn get(self, slice: &str) -> Option<&Self::Output> {
        if check_range(slice, self) {
            // SAFETY: just checked that `self` is in bounds,
            // and we are passing in a safe reference, so the return value will also be one.
            // We also checked char boundaries, so this is valid UTF-8.
            Some(unsafe { &*self.get_unchecked(slice) })
        } else {
            None
        }
    }
    #[inline]
    fn get_mut(self, slice: &mut str) -> Option<&mut Self::Output> {
        if check_range(slice, self) {
            // SAFETY: just checked that `self` is in bounds.
            // We know the pointer is unique because we got it from `slice`.
            Some(unsafe { &mut *self.get_unchecked_mut(slice) })
        } else {
            None
        }
    }
    #[inline]
    #[track_caller]
    #[cfg_attr(kani, requires(
        kani_spec::valid_str_raw_ptr(slice)
            && self.start <= self.end
            && self.end <= (slice as *const [u8]).len()
    ))]
    #[cfg_attr(kani, ensures(|result|
        (*result).cast::<u8>() == old(slice.cast::<u8>()).wrapping_add(old(self.start))
            && (*result as *const [u8]).len() == old(self.end) - old(self.start)
    ))]
    unsafe fn get_unchecked(self, slice: *const str) -> *const Self::Output {
        let slice = slice as *const [u8];

        assert_unsafe_precondition!(
            // We'd like to check that the bounds are on char boundaries,
            // but there's not really a way to do so without reading
            // behind the pointer, which has aliasing implications.
            // It's also not possible to move this check up to
            // `str::get_unchecked` without adding a special function
            // to `SliceIndex` just for this.
            check_library_ub,
            "str::get_unchecked requires that the range is within the string slice",
            (
                start: usize = self.start,
                end: usize = self.end,
                len: usize = slice.len()
            ) => end >= start && end <= len,
        );

        // SAFETY: the caller guarantees that `self` is in bounds of `slice`
        // which satisfies all the conditions for `add`.
        unsafe {
            let new_len = unchecked_sub(self.end, self.start);
            slice.as_ptr().add(self.start).cast_slice(new_len) as *const str
        }
    }
    #[inline]
    #[track_caller]
    #[cfg_attr(kani, requires(
        kani_spec::valid_str_raw_ptr_mut(slice)
            && self.start <= self.end
            && self.end <= (slice as *const [u8]).len()
    ))]
    #[cfg_attr(kani, ensures(|result|
        (*result).cast::<u8>() == old(slice.cast::<u8>()).wrapping_add(old(self.start))
            && (*result as *const [u8]).len() == old(self.end) - old(self.start)
    ))]
    unsafe fn get_unchecked_mut(self, slice: *mut str) -> *mut Self::Output {
        let slice = slice as *mut [u8];

        assert_unsafe_precondition!(
            check_library_ub,
            "str::get_unchecked_mut requires that the range is within the string slice",
            (
                start: usize = self.start,
                end: usize = self.end,
                len: usize = slice.len()
            ) => end >= start && end <= len,
        );

        // SAFETY: see comments for `get_unchecked`.
        unsafe {
            let new_len = unchecked_sub(self.end, self.start);
            slice.as_mut_ptr().add(self.start).cast_slice(new_len) as *mut str
        }
    }
    #[inline]
    fn index(self, slice: &str) -> &Self::Output {
        let (start, end) = (self.start, self.end);
        match self.get(slice) {
            Some(s) => s,
            None => super::slice_error_fail(slice, start, end),
        }
    }
    #[inline]
    fn index_mut(self, slice: &mut str) -> &mut Self::Output {
        // cannot reuse `get` as above, because of NLL trouble
        if check_range(slice, self) {
            // SAFETY: just checked that `self` is in bounds,
            // and we are passing in a safe reference, so the return value will also be one.
            unsafe { &mut *self.get_unchecked_mut(slice) }
        } else {
            super::slice_error_fail(slice, self.start, self.end)
        }
    }
}

/// Implements substring slicing for arbitrary bounds.
///
/// Returns a slice of the given string bounded by the byte indices
/// provided by each bound.
///
/// This operation is *O*(1).
///
/// # Panics
///
/// Panics if `begin` or `end` (if it exists and once adjusted for
/// inclusion/exclusion) does not point to the starting byte offset of
/// a character (as defined by `is_char_boundary`), if `begin > end`, or if
/// `end > len`.
#[stable(feature = "slice_index_str_with_ops_bound_pair", since = "1.73.0")]
unsafe impl SliceIndex<str> for (ops::Bound<usize>, ops::Bound<usize>) {
    type Output = str;

    #[inline]
    fn get(self, slice: &str) -> Option<&str> {
        crate::slice::index::try_into_slice_range(slice.len(), self).ok()?.get(slice)
    }

    #[inline]
    fn get_mut(self, slice: &mut str) -> Option<&mut str> {
        crate::slice::index::try_into_slice_range(slice.len(), self).ok()?.get_mut(slice)
    }

    #[inline]
    #[cfg_attr(kani, requires(
        kani_spec::valid_str_raw_ptr(slice)
            && kani_spec::bound_pair_range(&self, (slice as *const [u8]).len()).is_some()
    ))]
    #[cfg_attr(kani, ensures(|result| {
        let (s, e) = old(kani_spec::bound_pair_range(&self, (slice as *const [u8]).len())).unwrap();
        (*result).cast::<u8>() == old(slice.cast::<u8>()).wrapping_add(s)
            && (*result as *const [u8]).len() == e - s
    }))]
    unsafe fn get_unchecked(self, slice: *const str) -> *const str {
        let len = (slice as *const [u8]).len();
        // SAFETY: the caller has to uphold the safety contract for `get_unchecked`.
        unsafe { crate::slice::index::into_range_unchecked(len, self).get_unchecked(slice) }
    }

    #[inline]
    #[cfg_attr(kani, requires(
        kani_spec::valid_str_raw_ptr_mut(slice)
            && kani_spec::bound_pair_range(&self, (slice as *const [u8]).len()).is_some()
    ))]
    #[cfg_attr(kani, ensures(|result| {
        let (s, e) = old(kani_spec::bound_pair_range(&self, (slice as *const [u8]).len())).unwrap();
        (*result).cast::<u8>() == old(slice.cast::<u8>()).wrapping_add(s)
            && (*result as *const [u8]).len() == e - s
    }))]
    unsafe fn get_unchecked_mut(self, slice: *mut str) -> *mut str {
        let len = (slice as *mut [u8]).len();
        // SAFETY: the caller has to uphold the safety contract for `get_unchecked_mut`.
        unsafe { crate::slice::index::into_range_unchecked(len, self).get_unchecked_mut(slice) }
    }

    #[inline]
    fn index(self, slice: &str) -> &str {
        crate::slice::index::into_slice_range(slice.len(), self).index(slice)
    }

    #[inline]
    fn index_mut(self, slice: &mut str) -> &mut str {
        crate::slice::index::into_slice_range(slice.len(), self).index_mut(slice)
    }
}

/// Implements substring slicing with syntax `&self[.. end]` or `&mut
/// self[.. end]`.
///
/// Returns a slice of the given string from the byte range \[0, `end`).
/// Equivalent to `&self[0 .. end]` or `&mut self[0 .. end]`.
///
/// This operation is *O*(1).
///
/// Prior to 1.20.0, these indexing operations were still supported by
/// direct implementation of `Index` and `IndexMut`.
///
/// # Panics
///
/// Panics if `end` does not point to the starting byte offset of a
/// character (as defined by `is_char_boundary`), or if `end > len`.
#[stable(feature = "str_checked_slicing", since = "1.20.0")]
#[rustc_const_unstable(feature = "const_index", issue = "143775")]
const unsafe impl SliceIndex<str> for ops::RangeTo<usize> {
    type Output = str;
    #[inline]
    fn get(self, slice: &str) -> Option<&Self::Output> {
        if slice.is_char_boundary(self.end) {
            // SAFETY: just checked that `end` is on a char boundary,
            // and we are passing in a safe reference, so the return value will also be one.
            Some(unsafe { &*self.get_unchecked(slice) })
        } else {
            None
        }
    }
    #[inline]
    fn get_mut(self, slice: &mut str) -> Option<&mut Self::Output> {
        if slice.is_char_boundary(self.end) {
            // SAFETY: just checked that `end` is on a char boundary,
            // and we are passing in a safe reference, so the return value will also be one.
            Some(unsafe { &mut *self.get_unchecked_mut(slice) })
        } else {
            None
        }
    }
    #[inline]
    #[cfg_attr(kani, requires(
        kani_spec::valid_str_raw_ptr(slice) && self.end <= (slice as *const [u8]).len()
    ))]
    #[cfg_attr(kani, ensures(|result|
        (*result).cast::<u8>() == old(slice.cast::<u8>())
            && (*result as *const [u8]).len() == old(self.end)
    ))]
    unsafe fn get_unchecked(self, slice: *const str) -> *const Self::Output {
        // SAFETY: the caller has to uphold the safety contract for `get_unchecked`.
        unsafe { (0..self.end).get_unchecked(slice) }
    }
    #[inline]
    #[cfg_attr(kani, requires(
        kani_spec::valid_str_raw_ptr_mut(slice) && self.end <= (slice as *const [u8]).len()
    ))]
    #[cfg_attr(kani, ensures(|result|
        (*result).cast::<u8>() == old(slice.cast::<u8>())
            && (*result as *const [u8]).len() == old(self.end)
    ))]
    unsafe fn get_unchecked_mut(self, slice: *mut str) -> *mut Self::Output {
        // SAFETY: the caller has to uphold the safety contract for `get_unchecked_mut`.
        unsafe { (0..self.end).get_unchecked_mut(slice) }
    }
    #[inline]
    fn index(self, slice: &str) -> &Self::Output {
        let end = self.end;
        match self.get(slice) {
            Some(s) => s,
            None => super::slice_error_fail(slice, 0, end),
        }
    }
    #[inline]
    fn index_mut(self, slice: &mut str) -> &mut Self::Output {
        if slice.is_char_boundary(self.end) {
            // SAFETY: just checked that `end` is on a char boundary,
            // and we are passing in a safe reference, so the return value will also be one.
            unsafe { &mut *self.get_unchecked_mut(slice) }
        } else {
            super::slice_error_fail(slice, 0, self.end)
        }
    }
}

/// Implements substring slicing with syntax `&self[begin ..]` or `&mut
/// self[begin ..]`.
///
/// Returns a slice of the given string from the byte range \[`begin`, `len`).
/// Equivalent to `&self[begin .. len]` or `&mut self[begin .. len]`.
///
/// This operation is *O*(1).
///
/// Prior to 1.20.0, these indexing operations were still supported by
/// direct implementation of `Index` and `IndexMut`.
///
/// # Panics
///
/// Panics if `begin` does not point to the starting byte offset of
/// a character (as defined by `is_char_boundary`), or if `begin > len`.
#[stable(feature = "str_checked_slicing", since = "1.20.0")]
#[rustc_const_unstable(feature = "const_index", issue = "143775")]
const unsafe impl SliceIndex<str> for ops::RangeFrom<usize> {
    type Output = str;
    #[inline]
    fn get(self, slice: &str) -> Option<&Self::Output> {
        if slice.is_char_boundary(self.start) {
            // SAFETY: just checked that `start` is on a char boundary,
            // and we are passing in a safe reference, so the return value will also be one.
            Some(unsafe { &*self.get_unchecked(slice) })
        } else {
            None
        }
    }
    #[inline]
    fn get_mut(self, slice: &mut str) -> Option<&mut Self::Output> {
        if slice.is_char_boundary(self.start) {
            // SAFETY: just checked that `start` is on a char boundary,
            // and we are passing in a safe reference, so the return value will also be one.
            Some(unsafe { &mut *self.get_unchecked_mut(slice) })
        } else {
            None
        }
    }
    #[inline]
    #[cfg_attr(kani, requires(
        kani_spec::valid_str_raw_ptr(slice) && self.start <= (slice as *const [u8]).len()
    ))]
    #[cfg_attr(kani, ensures(|result|
        (*result).cast::<u8>() == old(slice.cast::<u8>()).wrapping_add(old(self.start))
            && (*result as *const [u8]).len() == old((slice as *const [u8]).len()) - old(self.start)
    ))]
    unsafe fn get_unchecked(self, slice: *const str) -> *const Self::Output {
        let len = (slice as *const [u8]).len();
        // SAFETY: the caller has to uphold the safety contract for `get_unchecked`.
        unsafe { (self.start..len).get_unchecked(slice) }
    }
    #[inline]
    #[cfg_attr(kani, requires(
        kani_spec::valid_str_raw_ptr_mut(slice) && self.start <= (slice as *const [u8]).len()
    ))]
    #[cfg_attr(kani, ensures(|result|
        (*result).cast::<u8>() == old(slice.cast::<u8>()).wrapping_add(old(self.start))
            && (*result as *const [u8]).len() == old((slice as *const [u8]).len()) - old(self.start)
    ))]
    unsafe fn get_unchecked_mut(self, slice: *mut str) -> *mut Self::Output {
        let len = (slice as *mut [u8]).len();
        // SAFETY: the caller has to uphold the safety contract for `get_unchecked_mut`.
        unsafe { (self.start..len).get_unchecked_mut(slice) }
    }
    #[inline]
    fn index(self, slice: &str) -> &Self::Output {
        let (start, end) = (self.start, slice.len());
        match self.get(slice) {
            Some(s) => s,
            None => super::slice_error_fail(slice, start, end),
        }
    }
    #[inline]
    fn index_mut(self, slice: &mut str) -> &mut Self::Output {
        if slice.is_char_boundary(self.start) {
            // SAFETY: just checked that `start` is on a char boundary,
            // and we are passing in a safe reference, so the return value will also be one.
            unsafe { &mut *self.get_unchecked_mut(slice) }
        } else {
            super::slice_error_fail(slice, self.start, slice.len())
        }
    }
}

#[stable(feature = "new_range_from_api", since = "1.96.0")]
#[rustc_const_unstable(feature = "const_index", issue = "143775")]
const unsafe impl SliceIndex<str> for range::RangeFrom<usize> {
    type Output = str;
    #[inline]
    fn get(self, slice: &str) -> Option<&Self::Output> {
        if slice.is_char_boundary(self.start) {
            // SAFETY: just checked that `start` is on a char boundary,
            // and we are passing in a safe reference, so the return value will also be one.
            Some(unsafe { &*self.get_unchecked(slice) })
        } else {
            None
        }
    }
    #[inline]
    fn get_mut(self, slice: &mut str) -> Option<&mut Self::Output> {
        if slice.is_char_boundary(self.start) {
            // SAFETY: just checked that `start` is on a char boundary,
            // and we are passing in a safe reference, so the return value will also be one.
            Some(unsafe { &mut *self.get_unchecked_mut(slice) })
        } else {
            None
        }
    }
    #[inline]
    #[cfg_attr(kani, requires(
        kani_spec::valid_str_raw_ptr(slice) && self.start <= (slice as *const [u8]).len()
    ))]
    #[cfg_attr(kani, ensures(|result|
        (*result).cast::<u8>() == old(slice.cast::<u8>()).wrapping_add(old(self.start))
            && (*result as *const [u8]).len() == old((slice as *const [u8]).len()) - old(self.start)
    ))]
    unsafe fn get_unchecked(self, slice: *const str) -> *const Self::Output {
        let len = (slice as *const [u8]).len();
        // SAFETY: the caller has to uphold the safety contract for `get_unchecked`.
        unsafe { (self.start..len).get_unchecked(slice) }
    }
    #[inline]
    #[cfg_attr(kani, requires(
        kani_spec::valid_str_raw_ptr_mut(slice) && self.start <= (slice as *const [u8]).len()
    ))]
    #[cfg_attr(kani, ensures(|result|
        (*result).cast::<u8>() == old(slice.cast::<u8>()).wrapping_add(old(self.start))
            && (*result as *const [u8]).len() == old((slice as *const [u8]).len()) - old(self.start)
    ))]
    unsafe fn get_unchecked_mut(self, slice: *mut str) -> *mut Self::Output {
        let len = (slice as *mut [u8]).len();
        // SAFETY: the caller has to uphold the safety contract for `get_unchecked_mut`.
        unsafe { (self.start..len).get_unchecked_mut(slice) }
    }
    #[inline]
    fn index(self, slice: &str) -> &Self::Output {
        let (start, end) = (self.start, slice.len());
        match self.get(slice) {
            Some(s) => s,
            None => super::slice_error_fail(slice, start, end),
        }
    }
    #[inline]
    fn index_mut(self, slice: &mut str) -> &mut Self::Output {
        if slice.is_char_boundary(self.start) {
            // SAFETY: just checked that `start` is on a char boundary,
            // and we are passing in a safe reference, so the return value will also be one.
            unsafe { &mut *self.get_unchecked_mut(slice) }
        } else {
            super::slice_error_fail(slice, self.start, slice.len())
        }
    }
}

/// Implements substring slicing with syntax `&self[begin ..= end]` or `&mut
/// self[begin ..= end]`.
///
/// Returns a slice of the given string from the byte range
/// [`begin`, `end`]. Equivalent to `&self [begin .. end + 1]` or `&mut
/// self[begin .. end + 1]`, except if `end` has the maximum value for
/// `usize`.
///
/// This operation is *O*(1).
///
/// # Panics
///
/// Panics if `begin` does not point to the starting byte offset of
/// a character (as defined by `is_char_boundary`), if `end` does not point
/// to the ending byte offset of a character (`end + 1` is either a starting
/// byte offset or equal to `len`), if `begin > end`, or if `end >= len`.
#[stable(feature = "inclusive_range", since = "1.26.0")]
#[rustc_const_unstable(feature = "const_index", issue = "143775")]
const unsafe impl SliceIndex<str> for ops::RangeInclusive<usize> {
    type Output = str;
    #[inline]
    fn get(self, slice: &str) -> Option<&Self::Output> {
        if *self.end() >= slice.len() { None } else { self.into_slice_range().get(slice) }
    }
    #[inline]
    fn get_mut(self, slice: &mut str) -> Option<&mut Self::Output> {
        if *self.end() >= slice.len() { None } else { self.into_slice_range().get_mut(slice) }
    }
    #[inline]
    #[cfg_attr(kani, requires(
        kani_spec::valid_str_raw_ptr(slice)
            && self.end < (slice as *const [u8]).len()
            && (self.exhausted || self.start <= self.end + 1)
    ))]
    #[cfg_attr(kani, ensures(|result| {
        let e = old(self.end) + 1;
        let s = if old(self.exhausted) { e } else { old(self.start) };
        (*result).cast::<u8>() == old(slice.cast::<u8>()).wrapping_add(s)
            && (*result as *const [u8]).len() == e - s
    }))]
    unsafe fn get_unchecked(self, slice: *const str) -> *const Self::Output {
        // SAFETY: the caller must uphold the safety contract for `get_unchecked`.
        unsafe { self.into_slice_range().get_unchecked(slice) }
    }
    #[inline]
    #[cfg_attr(kani, requires(
        kani_spec::valid_str_raw_ptr_mut(slice)
            && self.end < (slice as *const [u8]).len()
            && (self.exhausted || self.start <= self.end + 1)
    ))]
    #[cfg_attr(kani, ensures(|result| {
        let e = old(self.end) + 1;
        let s = if old(self.exhausted) { e } else { old(self.start) };
        (*result).cast::<u8>() == old(slice.cast::<u8>()).wrapping_add(s)
            && (*result as *const [u8]).len() == e - s
    }))]
    unsafe fn get_unchecked_mut(self, slice: *mut str) -> *mut Self::Output {
        // SAFETY: the caller must uphold the safety contract for `get_unchecked_mut`.
        unsafe { self.into_slice_range().get_unchecked_mut(slice) }
    }
    #[inline]
    fn index(self, slice: &str) -> &Self::Output {
        let Self { mut start, mut end, exhausted } = self;
        let len = slice.len();
        if end < len {
            end = end + 1;
            start = if exhausted { end } else { start };
            if start <= end && slice.is_char_boundary(start) && slice.is_char_boundary(end) {
                // SAFETY: just checked that `start` and `end` are on a char boundary,
                // and we are passing in a safe reference, so the return value will also be one.
                // We also checked char boundaries, so this is valid UTF-8.
                unsafe { return &*(start..end).get_unchecked(slice) }
            }
        }

        super::slice_error_fail(slice, start, end)
    }
    #[inline]
    fn index_mut(self, slice: &mut str) -> &mut Self::Output {
        let Self { mut start, mut end, exhausted } = self;
        let len = slice.len();
        if end < len {
            end = end + 1;
            start = if exhausted { end } else { start };
            if start <= end && slice.is_char_boundary(start) && slice.is_char_boundary(end) {
                // SAFETY: just checked that `start` and `end` are on a char boundary,
                // and we are passing in a safe reference, so the return value will also be one.
                // We also checked char boundaries, so this is valid UTF-8.
                unsafe { return &mut *(start..end).get_unchecked_mut(slice) }
            }
        }

        super::slice_error_fail(slice, start, end)
    }
}

#[stable(feature = "new_range_inclusive_api", since = "1.95.0")]
#[rustc_const_unstable(feature = "const_index", issue = "143775")]
const unsafe impl SliceIndex<str> for range::RangeInclusive<usize> {
    type Output = str;
    #[inline]
    fn get(self, slice: &str) -> Option<&Self::Output> {
        ops::RangeInclusive::from(self).get(slice)
    }
    #[inline]
    fn get_mut(self, slice: &mut str) -> Option<&mut Self::Output> {
        ops::RangeInclusive::from(self).get_mut(slice)
    }
    #[inline]
    #[cfg_attr(kani, requires(
        kani_spec::valid_str_raw_ptr(slice)
            && self.last < (slice as *const [u8]).len()
            && self.start <= self.last + 1
    ))]
    #[cfg_attr(kani, ensures(|result| {
        let e = old(self.last) + 1;
        let s = old(self.start);
        (*result).cast::<u8>() == old(slice.cast::<u8>()).wrapping_add(s)
            && (*result as *const [u8]).len() == e - s
    }))]
    unsafe fn get_unchecked(self, slice: *const str) -> *const Self::Output {
        // SAFETY: the caller must uphold the safety contract for `get_unchecked`.
        unsafe { ops::RangeInclusive::from(self).get_unchecked(slice) }
    }
    #[inline]
    #[cfg_attr(kani, requires(
        kani_spec::valid_str_raw_ptr_mut(slice)
            && self.last < (slice as *const [u8]).len()
            && self.start <= self.last + 1
    ))]
    #[cfg_attr(kani, ensures(|result| {
        let e = old(self.last) + 1;
        let s = old(self.start);
        (*result).cast::<u8>() == old(slice.cast::<u8>()).wrapping_add(s)
            && (*result as *const [u8]).len() == e - s
    }))]
    unsafe fn get_unchecked_mut(self, slice: *mut str) -> *mut Self::Output {
        // SAFETY: the caller must uphold the safety contract for `get_unchecked_mut`.
        unsafe { ops::RangeInclusive::from(self).get_unchecked_mut(slice) }
    }
    #[inline]
    fn index(self, slice: &str) -> &Self::Output {
        ops::RangeInclusive::from(self).index(slice)
    }
    #[inline]
    fn index_mut(self, slice: &mut str) -> &mut Self::Output {
        ops::RangeInclusive::from(self).index_mut(slice)
    }
}

/// Implements substring slicing with syntax `&self[..= end]` or `&mut
/// self[..= end]`.
///
/// Returns a slice of the given string from the byte range \[0, `end`\].
/// Equivalent to `&self [0 .. end + 1]`, except if `end` has the maximum
/// value for `usize`.
///
/// This operation is *O*(1).
///
/// # Panics
///
/// Panics if `end` does not point to the ending byte offset of a character
/// (`end + 1` is either a starting byte offset as defined by
/// `is_char_boundary`, or equal to `len`), or if `end >= len`.
#[stable(feature = "inclusive_range", since = "1.26.0")]
#[rustc_const_unstable(feature = "const_index", issue = "143775")]
const unsafe impl SliceIndex<str> for ops::RangeToInclusive<usize> {
    type Output = str;
    #[inline]
    fn get(self, slice: &str) -> Option<&Self::Output> {
        (0..=self.end).get(slice)
    }
    #[inline]
    fn get_mut(self, slice: &mut str) -> Option<&mut Self::Output> {
        (0..=self.end).get_mut(slice)
    }
    #[inline]
    #[cfg_attr(kani, requires(
        kani_spec::valid_str_raw_ptr(slice) && self.end < (slice as *const [u8]).len()
    ))]
    #[cfg_attr(kani, ensures(|result|
        (*result).cast::<u8>() == old(slice.cast::<u8>())
            && (*result as *const [u8]).len() == old(self.end) + 1
    ))]
    unsafe fn get_unchecked(self, slice: *const str) -> *const Self::Output {
        // SAFETY: the caller must uphold the safety contract for `get_unchecked`.
        unsafe { (0..=self.end).get_unchecked(slice) }
    }
    #[inline]
    #[cfg_attr(kani, requires(
        kani_spec::valid_str_raw_ptr_mut(slice) && self.end < (slice as *const [u8]).len()
    ))]
    #[cfg_attr(kani, ensures(|result|
        (*result).cast::<u8>() == old(slice.cast::<u8>())
            && (*result as *const [u8]).len() == old(self.end) + 1
    ))]
    unsafe fn get_unchecked_mut(self, slice: *mut str) -> *mut Self::Output {
        // SAFETY: the caller must uphold the safety contract for `get_unchecked_mut`.
        unsafe { (0..=self.end).get_unchecked_mut(slice) }
    }
    #[inline]
    fn index(self, slice: &str) -> &Self::Output {
        (0..=self.end).index(slice)
    }
    #[inline]
    fn index_mut(self, slice: &mut str) -> &mut Self::Output {
        (0..=self.end).index_mut(slice)
    }
}

/// Implements substring slicing with syntax `&self[..= last]` or `&mut
/// self[..= last]`.
///
/// Returns a slice of the given string from the byte range \[0, `last`\].
/// Equivalent to `&self [0 .. last + 1]`, except if `last` has the maximum
/// value for `usize`.
///
/// This operation is *O*(1).
///
/// # Panics
///
/// Panics if `last` does not point to the ending byte offset of a character
/// (`last + 1` is either a starting byte offset as defined by
/// `is_char_boundary`, or equal to `len`), or if `last >= len`.
#[stable(feature = "new_range_to_inclusive_api", since = "1.96.0")]
#[rustc_const_unstable(feature = "const_index", issue = "143775")]
const unsafe impl SliceIndex<str> for range::RangeToInclusive<usize> {
    type Output = str;
    #[inline]
    fn get(self, slice: &str) -> Option<&Self::Output> {
        (0..=self.last).get(slice)
    }
    #[inline]
    fn get_mut(self, slice: &mut str) -> Option<&mut Self::Output> {
        (0..=self.last).get_mut(slice)
    }
    #[inline]
    #[cfg_attr(kani, requires(
        kani_spec::valid_str_raw_ptr(slice) && self.last < (slice as *const [u8]).len()
    ))]
    #[cfg_attr(kani, ensures(|result|
        (*result).cast::<u8>() == old(slice.cast::<u8>())
            && (*result as *const [u8]).len() == old(self.last) + 1
    ))]
    unsafe fn get_unchecked(self, slice: *const str) -> *const Self::Output {
        // SAFETY: the caller must uphold the safety contract for `get_unchecked`.
        unsafe { (0..=self.last).get_unchecked(slice) }
    }
    #[inline]
    #[cfg_attr(kani, requires(
        kani_spec::valid_str_raw_ptr_mut(slice) && self.last < (slice as *const [u8]).len()
    ))]
    #[cfg_attr(kani, ensures(|result|
        (*result).cast::<u8>() == old(slice.cast::<u8>())
            && (*result as *const [u8]).len() == old(self.last) + 1
    ))]
    unsafe fn get_unchecked_mut(self, slice: *mut str) -> *mut Self::Output {
        // SAFETY: the caller must uphold the safety contract for `get_unchecked_mut`.
        unsafe { (0..=self.last).get_unchecked_mut(slice) }
    }
    #[inline]
    fn index(self, slice: &str) -> &Self::Output {
        (0..=self.last).index(slice)
    }
    #[inline]
    fn index_mut(self, slice: &mut str) -> &mut Self::Output {
        (0..=self.last).index_mut(slice)
    }
}

/// Parse a value from a string
///
/// `FromStr`'s [`from_str`] method is often used implicitly, through
/// [`str`]'s [`parse`] method. See [`parse`]'s documentation for examples.
///
/// [`from_str`]: FromStr::from_str
/// [`parse`]: str::parse
///
/// `FromStr` does not have a lifetime parameter, and so you can only parse types
/// that do not contain a lifetime parameter themselves. In other words, you can
/// parse an `i32` with `FromStr`, but not a `&i32`. You can parse a struct that
/// contains an `i32`, but not one that contains an `&i32`.
///
/// # Input format and round-tripping
///
/// The input format expected by a type's `FromStr` implementation depends on the type. Check the
/// type's documentation for the input formats it knows how to parse. Note that the input format of
/// a type's `FromStr` implementation might not necessarily accept the output format of its
/// `Display` implementation, and even if it does, the `Display` implementation may not be lossless
/// so the round-trip may lose information.
///
/// However, if a type has a lossless `Display` implementation whose output is meant to be
/// conveniently machine-parseable and not just meant for human consumption, then the type may wish
/// to accept the same format in `FromStr`, and document that usage. Having both `Display` and
/// `FromStr` implementations where the result of `Display` cannot be parsed with `FromStr` may
/// surprise users.
///
/// # Examples
///
/// Basic implementation of `FromStr` on an example `Point` type:
///
/// ```
/// use std::str::FromStr;
///
/// #[derive(Debug, PartialEq)]
/// struct Point {
///     x: i32,
///     y: i32
/// }
///
/// #[derive(Debug, PartialEq, Eq)]
/// struct ParsePointError;
///
/// impl FromStr for Point {
///     type Err = ParsePointError;
///
///     fn from_str(s: &str) -> Result<Self, Self::Err> {
///         let (x, y) = s
///             .strip_prefix('(')
///             .and_then(|s| s.strip_suffix(')'))
///             .and_then(|s| s.split_once(','))
///             .ok_or(ParsePointError)?;
///
///         let x_fromstr = x.parse::<i32>().map_err(|_| ParsePointError)?;
///         let y_fromstr = y.parse::<i32>().map_err(|_| ParsePointError)?;
///
///         Ok(Point { x: x_fromstr, y: y_fromstr })
///     }
/// }
///
/// let expected = Ok(Point { x: 1, y: 2 });
/// // Explicit call
/// assert_eq!(Point::from_str("(1,2)"), expected);
/// // Implicit calls, through parse
/// assert_eq!("(1,2)".parse(), expected);
/// assert_eq!("(1,2)".parse::<Point>(), expected);
/// // Invalid input string
/// assert!(Point::from_str("(1 2)").is_err());
/// ```
#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_const_unstable(feature = "const_convert", issue = "143773")]
pub const trait FromStr: Sized {
    /// The associated error which can be returned from parsing.
    #[stable(feature = "rust1", since = "1.0.0")]
    type Err;

    /// Parses a string `s` to return a value of this type.
    ///
    /// If parsing succeeds, return the value inside [`Ok`], otherwise
    /// when the string is ill-formatted return an error specific to the
    /// inside [`Err`]. The error type is specific to the implementation of the trait.
    ///
    /// # Examples
    ///
    /// Basic usage with [`i32`], a type that implements `FromStr`:
    ///
    /// ```
    /// use std::str::FromStr;
    ///
    /// let s = "5";
    /// let x = i32::from_str(s).unwrap();
    ///
    /// assert_eq!(5, x);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_diagnostic_item = "from_str_method"]
    fn from_str(s: &str) -> Result<Self, Self::Err>;
}

#[stable(feature = "rust1", since = "1.0.0")]
impl FromStr for bool {
    type Err = ParseBoolError;

    /// Parse a `bool` from a string.
    ///
    /// The only accepted values are `"true"` and `"false"`. Any other input
    /// will return an error.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::str::FromStr;
    ///
    /// assert_eq!(FromStr::from_str("true"), Ok(true));
    /// assert_eq!(FromStr::from_str("false"), Ok(false));
    /// assert!(<bool as FromStr>::from_str("not even a boolean").is_err());
    /// ```
    ///
    /// Note, in many cases, the `.parse()` method on `str` is more proper.
    ///
    /// ```
    /// assert_eq!("true".parse(), Ok(true));
    /// assert_eq!("false".parse(), Ok(false));
    /// assert!("not even a boolean".parse::<bool>().is_err());
    /// ```
    #[inline]
    fn from_str(s: &str) -> Result<bool, ParseBoolError> {
        match s {
            "true" => Ok(true),
            "false" => Ok(false),
            _ => Err(ParseBoolError),
        }
    }
}

#[cfg(kani)]
pub(crate) mod kani_spec {
    use crate::{kani, ops, range, slice};

    /// Maximum single-object byte length modeled by CBMC under `--object-bits 12`
    /// on 64-bit pointers: 12 object-ID bits leave 52 signed offset bits, so the
    /// largest positive offset / object size is `2^51 - 1`.
    pub(crate) const CBMC_MAX_STR_LEN: usize = (1usize << 51) - 1;

    unsafe extern "C" {
        /// Linked to Kani's built-in allocation model in `kani_lib.c`
        /// (`RUST_ALLOC_FNS` in `foreign_function.rs`), which delegates to
        /// CBMC's `malloc(size)` for symbolic `size > 0`.
        fn __rust_alloc(size: usize, align: usize) -> *mut u8;
    }

    #[inline]
    pub(crate) fn is_cont(b: u8) -> bool {
        b >= 0x80 && b < 0xC0
    }

    #[inline]
    pub(crate) fn is_boundary_byte(b: u8) -> bool {
        !is_cont(b)
    }

    #[inline]
    pub(crate) fn is_boundary_spec(bytes: &[u8], i: usize) -> bool {
        if i == 0 || i == bytes.len() {
            true
        } else if i < bytes.len() {
            is_boundary_byte(bytes[i])
        } else {
            false
        }
    }

    /// Raw `*const str` validity per `SliceIndex<T>::get_unchecked` `# Safety`:
    /// non-null; if non-empty, `len <= isize::MAX` and allocated for `len` bytes.
    /// Empty slices permit dangling non-null aligned pointers (align of `u8` is 1).
    /// Does NOT erase slice length metadata (unlike `*const ()`, per #783) and
    /// does NOT require byte initialization or UTF-8 validity.
    #[inline]
    pub(crate) fn valid_str_raw_ptr(slice: *const str) -> bool {
        let bytes = slice as *const [u8];
        let len = bytes.len();
        !(bytes.cast::<u8>()).is_null() && (len == 0 || kani::mem::is_inbounds(bytes))
    }

    #[inline]
    pub(crate) fn valid_str_raw_ptr_mut(slice: *mut str) -> bool {
        valid_str_raw_ptr(slice as *const str)
    }

    /// Direct, overflow-free byte-range specification for `(Bound<usize>, Bound<usize>)`.
    /// Does not call `try_into_slice_range` or `into_range_unchecked`.
    #[inline]
    pub(crate) fn bound_pair_range(
        bounds: &(ops::Bound<usize>, ops::Bound<usize>),
        len: usize,
    ) -> Option<(usize, usize)> {
        let end = match bounds.1 {
            ops::Bound::Included(e) if e < len => e + 1,
            ops::Bound::Excluded(e) if e <= len => e,
            ops::Bound::Unbounded => len,
            _ => return None,
        };
        let start = match bounds.0 {
            ops::Bound::Included(s) if s <= end => s,
            ops::Bound::Excluded(s) if s < end => s + 1,
            ops::Bound::Unbounded => 0,
            _ => return None,
        };
        Some((start, end))
    }

    /// Sealed specification helper for generic `str::get_unchecked{,_mut}` contracts.
    /// Uses `#![feature(min_specialization)]` (already enabled in `core`) so the
    /// public signature of `str::get_unchecked{,_mut}` is unchanged.
    /// Each of the 11 impls states the byte range directly from its own fields.
    pub(crate) trait KaniStrIndexSpec {
        fn kani_byte_range(&self, len: usize) -> Option<(usize, usize)>;
    }

    impl<T> KaniStrIndexSpec for T {
        default fn kani_byte_range(&self, _len: usize) -> Option<(usize, usize)> {
            panic!("SliceIndex<str> is pub impl(crate); only the 11 core::str::traits impls exist")
        }
    }

    impl KaniStrIndexSpec for ops::RangeFull {
        #[inline]
        fn kani_byte_range(&self, len: usize) -> Option<(usize, usize)> {
            Some((0, len))
        }
    }

    impl KaniStrIndexSpec for ops::Range<usize> {
        #[inline]
        fn kani_byte_range(&self, len: usize) -> Option<(usize, usize)> {
            if self.start <= self.end && self.end <= len {
                Some((self.start, self.end))
            } else {
                None
            }
        }
    }

    impl KaniStrIndexSpec for range::Range<usize> {
        #[inline]
        fn kani_byte_range(&self, len: usize) -> Option<(usize, usize)> {
            if self.start <= self.end && self.end <= len {
                Some((self.start, self.end))
            } else {
                None
            }
        }
    }

    impl KaniStrIndexSpec for (ops::Bound<usize>, ops::Bound<usize>) {
        #[inline]
        fn kani_byte_range(&self, len: usize) -> Option<(usize, usize)> {
            bound_pair_range(self, len)
        }
    }

    impl KaniStrIndexSpec for ops::RangeTo<usize> {
        #[inline]
        fn kani_byte_range(&self, len: usize) -> Option<(usize, usize)> {
            if self.end <= len { Some((0, self.end)) } else { None }
        }
    }

    impl KaniStrIndexSpec for ops::RangeFrom<usize> {
        #[inline]
        fn kani_byte_range(&self, len: usize) -> Option<(usize, usize)> {
            if self.start <= len { Some((self.start, len)) } else { None }
        }
    }

    impl KaniStrIndexSpec for range::RangeFrom<usize> {
        #[inline]
        fn kani_byte_range(&self, len: usize) -> Option<(usize, usize)> {
            if self.start <= len { Some((self.start, len)) } else { None }
        }
    }

    impl KaniStrIndexSpec for ops::RangeInclusive<usize> {
        #[inline]
        fn kani_byte_range(&self, len: usize) -> Option<(usize, usize)> {
            if self.end < len {
                let end = self.end + 1;
                let start = if self.exhausted { end } else { self.start };
                if start <= end { Some((start, end)) } else { None }
            } else {
                None
            }
        }
    }

    impl KaniStrIndexSpec for range::RangeInclusive<usize> {
        #[inline]
        fn kani_byte_range(&self, len: usize) -> Option<(usize, usize)> {
            if self.last < len {
                let end = self.last + 1;
                if self.start <= end { Some((self.start, end)) } else { None }
            } else {
                None
            }
        }
    }

    impl KaniStrIndexSpec for ops::RangeToInclusive<usize> {
        #[inline]
        fn kani_byte_range(&self, len: usize) -> Option<(usize, usize)> {
            if self.end < len { Some((0, self.end + 1)) } else { None }
        }
    }

    impl KaniStrIndexSpec for range::RangeToInclusive<usize> {
        #[inline]
        fn kani_byte_range(&self, len: usize) -> Option<(usize, usize)> {
            if self.last < len { Some((0, self.last + 1)) } else { None }
        }
    }

    #[inline]
    pub(crate) fn kani_str_slice_range<I>(index: &I, len: usize) -> Option<(usize, usize)> {
        <I as KaniStrIndexSpec>::kani_byte_range(index, len)
    }

    /// Exact precondition of `core::str::slice_error_fail_rt(s, begin, end)`.
    #[inline]
    pub(crate) fn slice_error_fail_precond(s: &str, begin: usize, end: usize) -> bool {
        let len = s.len();
        begin > len
            || end >= len
            || begin > end
            || !s.is_char_boundary(begin)
            || !s.is_char_boundary(end)
    }

    /// Allocate an unbounded byte buffer of symbolic length `len <= CBMC_MAX_STR_LEN`.
    /// When `len == 0`, returns an arbitrary non-null dangling pointer (`addr != 0`).
    /// When `len > 0`, allocates via Kani's `__rust_alloc(len, 1)` (CBMC `malloc(len)`).
    pub(crate) fn any_raw_bytes_ptr(len: usize) -> *mut u8 {
        kani::assume(len <= CBMC_MAX_STR_LEN);
        if len == 0 {
            let addr: usize = kani::any_where(|&a| a != 0);
            crate::ptr::without_provenance_mut(addr)
        } else {
            let ptr = unsafe { __rust_alloc(len, 1) };
            kani::assume(!ptr.is_null());
            ptr
        }
    }

    pub(crate) unsafe fn any_str_mut(len: usize) -> &'static mut str {
        let ptr = any_raw_bytes_ptr(len);
        if len > 0 {
            // Every non-empty valid UTF-8 `str` begins on a char boundary (`!is_cont(bytes[0])`).
            let b0: u8 = kani::any_where(|&b| is_boundary_byte(b));
            unsafe { ptr.write(b0) };
        }
        unsafe {
            let bytes = slice::from_raw_parts_mut(ptr, len);
            super::super::from_utf8_unchecked_mut(bytes)
        }
    }

    /// RFC-3629 validity predicate for a single UTF-8 sequence starting at `p` of width `w`.
    #[inline]
    pub(crate) fn assume_valid_utf8_seq(ptr: *mut u8, len: usize, p: usize, w: usize) {
        unsafe {
            match w {
                1 => {
                    let b0: u8 = kani::any_where(|&b| b < 0x80);
                    ptr.add(p).write(b0);
                }
                2 => {
                    let b0: u8 = kani::any_where(|&b| (0xC2..=0xDF).contains(&b));
                    let b1: u8 = kani::any_where(|&b| is_cont(b));
                    ptr.add(p).write(b0);
                    ptr.add(p + 1).write(b1);
                }
                3 => {
                    let b0: u8 = kani::any_where(|&b| (0xE0..=0xEF).contains(&b));
                    let b1: u8 = kani::any_where(|&b| match b0 {
                        0xE0 => (0xA0..=0xBF).contains(&b),
                        0xED => (0x80..=0x9F).contains(&b),
                        _ => is_cont(b),
                    });
                    let b2: u8 = kani::any_where(|&b| is_cont(b));
                    ptr.add(p).write(b0);
                    ptr.add(p + 1).write(b1);
                    ptr.add(p + 2).write(b2);
                }
                4 => {
                    let b0: u8 = kani::any_where(|&b| (0xF0..=0xF4).contains(&b));
                    let b1: u8 = kani::any_where(|&b| match b0 {
                        0xF0 => (0x90..=0xBF).contains(&b),
                        0xF4 => (0x80..=0x8F).contains(&b),
                        _ => is_cont(b),
                    });
                    let b2: u8 = kani::any_where(|&b| is_cont(b));
                    let b3: u8 = kani::any_where(|&b| is_cont(b));
                    ptr.add(p).write(b0);
                    ptr.add(p + 1).write(b1);
                    ptr.add(p + 2).write(b2);
                    ptr.add(p + 3).write(b3);
                }
                _ => unreachable!(),
            }
            let _ = len;
        }
    }

    /// Build an unbounded `&mut str` of length `len <= CBMC_MAX_STR_LEN` whose bytes
    /// satisfy the exact local RFC-3629 UTF-8 properties guaranteed by every valid UTF-8
    /// string at `pos` (plus byte 0 being a char boundary).
    /// Returns `(s, p, w)` where `[p, p + w)` is the valid code point containing `pos`
    /// (or `(0, 0)` when `pos >= len`).
    pub(crate) unsafe fn any_str_with_one_utf8_window(
        len: usize,
        pos: usize,
    ) -> (&'static mut str, usize, usize) {
        let ptr = any_raw_bytes_ptr(len);
        if len == 0 {
            return (
                unsafe { super::super::from_utf8_unchecked_mut(slice::from_raw_parts_mut(ptr, 0)) },
                0,
                0,
            );
        }
        if pos >= len {
            let b0: u8 = kani::any_where(|&b| is_boundary_byte(b));
            unsafe { ptr.write(b0) };
            return (
                unsafe {
                    super::super::from_utf8_unchecked_mut(slice::from_raw_parts_mut(ptr, len))
                },
                0,
                0,
            );
        }

        let lead_off: usize = kani::any_where(|&o| o <= 3 && o <= pos);
        let p = pos - lead_off;
        let w: usize = kani::any_where(|&w| (1..=4).contains(&w) && lead_off < w && w <= len - p);
        assume_valid_utf8_seq(ptr, len, p, w);
        if p + w < len {
            let nb: u8 = kani::any_where(|&b| is_boundary_byte(b));
            unsafe { ptr.add(p + w).write(nb) };
        }
        if p > 0 {
            let b0: u8 = kani::any_where(|&b| is_boundary_byte(b));
            unsafe { ptr.write(b0) };
        }
        (
            unsafe { super::super::from_utf8_unchecked_mut(slice::from_raw_parts_mut(ptr, len)) },
            p,
            w,
        )
    }

    /// Initialize any interior byte `0 < idx < len` with an unconstrained symbolic `u8`.
    /// Byte 0 is already initialized to an arbitrary non-continuation byte by `any_str_mut`.
    #[inline]
    pub(crate) fn init_any_byte(s: &mut str, idx: usize) {
        if idx > 0 && idx < s.len() {
            let b: u8 = kani::any();
            unsafe { s.as_mut_ptr().add(idx).write(b) };
        }
    }

    /// Exact `slice_error_fail` argument computation check for `ops::RangeInclusive`.
    #[inline]
    pub(crate) fn range_inclusive_fail_args(
        start: usize,
        end: usize,
        exhausted: bool,
        len: usize,
    ) -> (usize, usize) {
        if end < len {
            let e = end + 1;
            let s = if exhausted { e } else { start };
            (s, e)
        } else {
            (start, end)
        }
    }
}

#[cfg(kani)]
mod verify_pr757 {
    use super::kani_spec::{
        any_raw_bytes_ptr, any_str_mut, init_any_byte, is_boundary_spec, kani_str_slice_range,
        range_inclusive_fail_args, slice_error_fail_precond,
    };
    use super::*;
    use crate::kani;

    // Helper: arbitrary raw pointer `*const str` / `*mut str` with unbounded length.
    // Includes `len == 0` with arbitrary dangling non-null address.
    fn any_raw_str_ptr(len: usize) -> *mut str {
        let ptr = any_raw_bytes_ptr(len);
        crate::ptr::slice_from_raw_parts_mut(ptr, len) as *mut str
    }

    fn any_bound() -> ops::Bound<usize> {
        match kani::any::<u8>() % 3 {
            0 => ops::Bound::Unbounded,
            1 => ops::Bound::Included(kani::any()),
            _ => ops::Bound::Excluded(kani::any()),
        }
    }

    fn any_ops_range_inclusive() -> ops::RangeInclusive<usize> {
        let start: usize = kani::any();
        let end: usize = kani::any();
        let exhausted: bool = kani::any();
        ops::RangeInclusive { start, end, exhausted }
    }

    fn any_new_range_inclusive() -> range::RangeInclusive<usize> {
        range::RangeInclusive { start: kani::any(), last: kani::any() }
    }

    fn cover_len_shapes(len: usize) {
        kani::cover(len == 0, "empty string (len == 0)");
        kani::cover(len > 0 && len <= 16, "short non-empty string");
        kani::cover(len > (1usize << 40), "huge string near CBMC 2^51 - 1 limit");
    }

    // ------------------------------------------------------------------------
    // 22 SliceIndex<str> unsafe contract proofs (no char-boundary requirement)
    // ------------------------------------------------------------------------

    #[kani::proof_for_contract(<ops::RangeFull as SliceIndex<str>>::get_unchecked)]
    fn check_range_full_get_unchecked() {
        let len: usize = kani::any();
        let slice = any_raw_str_ptr(len) as *const str;
        let res = unsafe { SliceIndex::get_unchecked(.., slice) };
        cover_len_shapes(len);
        kani::cover((res as *const [u8]).len() == len, "full length returned");
    }

    #[kani::proof_for_contract(<ops::RangeFull as SliceIndex<str>>::get_unchecked_mut)]
    fn check_range_full_get_unchecked_mut() {
        let len: usize = kani::any();
        let slice = any_raw_str_ptr(len);
        let res = unsafe { SliceIndex::get_unchecked_mut(.., slice) };
        cover_len_shapes(len);
        kani::cover((res as *const [u8]).len() == len, "full length returned");
    }

    #[kani::proof_for_contract(<ops::Range<usize> as SliceIndex<str>>::get_unchecked)]
    fn check_ops_range_get_unchecked() {
        let len: usize = kani::any();
        let slice = any_raw_str_ptr(len) as *const str;
        let idx = ops::Range { start: kani::any(), end: kani::any() };
        let start = idx.start;
        let end = idx.end;
        let _ = unsafe { SliceIndex::get_unchecked(idx, slice) };
        cover_len_shapes(len);
        kani::cover(start == end, "empty subslice");
        kani::cover(start < end, "non-empty subslice");
        kani::cover(start == 0 && end == len && len > 0, "whole non-empty string");
    }

    #[kani::proof_for_contract(<ops::Range<usize> as SliceIndex<str>>::get_unchecked_mut)]
    fn check_ops_range_get_unchecked_mut() {
        let len: usize = kani::any();
        let slice = any_raw_str_ptr(len);
        let idx = ops::Range { start: kani::any(), end: kani::any() };
        let start = idx.start;
        let end = idx.end;
        let _ = unsafe { SliceIndex::get_unchecked_mut(idx, slice) };
        cover_len_shapes(len);
        kani::cover(start == end, "empty subslice");
        kani::cover(start < end, "non-empty subslice");
    }

    #[kani::proof_for_contract(<range::Range<usize> as SliceIndex<str>>::get_unchecked)]
    fn check_new_range_get_unchecked() {
        let len: usize = kani::any();
        let slice = any_raw_str_ptr(len) as *const str;
        let idx = range::Range { start: kani::any(), end: kani::any() };
        let _ = unsafe { SliceIndex::get_unchecked(idx, slice) };
        cover_len_shapes(len);
        kani::cover(idx.start == idx.end, "empty subslice");
        kani::cover(idx.start < idx.end, "non-empty subslice");
    }

    #[kani::proof_for_contract(<range::Range<usize> as SliceIndex<str>>::get_unchecked_mut)]
    fn check_new_range_get_unchecked_mut() {
        let len: usize = kani::any();
        let slice = any_raw_str_ptr(len);
        let idx = range::Range { start: kani::any(), end: kani::any() };
        let _ = unsafe { SliceIndex::get_unchecked_mut(idx, slice) };
        cover_len_shapes(len);
        kani::cover(idx.start == idx.end, "empty subslice");
        kani::cover(idx.start < idx.end, "non-empty subslice");
    }

    #[kani::proof_for_contract(<(ops::Bound<usize>, ops::Bound<usize>) as SliceIndex<str>>::get_unchecked)]
    fn check_bound_pair_get_unchecked() {
        let len: usize = kani::any();
        let slice = any_raw_str_ptr(len) as *const str;
        let idx = (any_bound(), any_bound());
        let _ = unsafe { SliceIndex::get_unchecked(idx, slice) };
        cover_len_shapes(len);
        kani::cover(
            matches!(idx, (ops::Bound::Unbounded, ops::Bound::Unbounded)),
            "Unbounded..Unbounded",
        );
        kani::cover(
            matches!(idx, (ops::Bound::Included(_), ops::Bound::Included(_))),
            "Included..Included",
        );
        kani::cover(
            matches!(idx, (ops::Bound::Excluded(_), ops::Bound::Excluded(_))),
            "Excluded..Excluded",
        );
        kani::cover(
            matches!(idx, (ops::Bound::Excluded(_), ops::Bound::Included(_))),
            "Excluded..Included",
        );
    }

    #[kani::proof_for_contract(<(ops::Bound<usize>, ops::Bound<usize>) as SliceIndex<str>>::get_unchecked_mut)]
    fn check_bound_pair_get_unchecked_mut() {
        let len: usize = kani::any();
        let slice = any_raw_str_ptr(len);
        let idx = (any_bound(), any_bound());
        let _ = unsafe { SliceIndex::get_unchecked_mut(idx, slice) };
        cover_len_shapes(len);
        kani::cover(
            matches!(idx, (ops::Bound::Excluded(_), ops::Bound::Included(_))),
            "Excluded..Included",
        );
        kani::cover(
            matches!(idx, (ops::Bound::Included(_), ops::Bound::Excluded(_))),
            "Included..Excluded",
        );
    }

    #[kani::proof_for_contract(<ops::RangeTo<usize> as SliceIndex<str>>::get_unchecked)]
    fn check_range_to_get_unchecked() {
        let len: usize = kani::any();
        let slice = any_raw_str_ptr(len) as *const str;
        let idx = ops::RangeTo { end: kani::any() };
        let _ = unsafe { SliceIndex::get_unchecked(idx, slice) };
        cover_len_shapes(len);
        kani::cover(idx.end == 0, "end == 0");
        kani::cover(idx.end == len && len > 0, "end == len");
    }

    #[kani::proof_for_contract(<ops::RangeTo<usize> as SliceIndex<str>>::get_unchecked_mut)]
    fn check_range_to_get_unchecked_mut() {
        let len: usize = kani::any();
        let slice = any_raw_str_ptr(len);
        let idx = ops::RangeTo { end: kani::any() };
        let _ = unsafe { SliceIndex::get_unchecked_mut(idx, slice) };
        cover_len_shapes(len);
        kani::cover(idx.end == 0, "end == 0");
        kani::cover(idx.end == len && len > 0, "end == len");
    }

    #[kani::proof_for_contract(<ops::RangeFrom<usize> as SliceIndex<str>>::get_unchecked)]
    fn check_ops_range_from_get_unchecked() {
        let len: usize = kani::any();
        let slice = any_raw_str_ptr(len) as *const str;
        let idx = ops::RangeFrom { start: kani::any() };
        let start = idx.start;
        let _ = unsafe { SliceIndex::get_unchecked(idx, slice) };
        cover_len_shapes(len);
        kani::cover(start == 0, "start == 0");
        kani::cover(start == len, "start == len");
    }

    #[kani::proof_for_contract(<ops::RangeFrom<usize> as SliceIndex<str>>::get_unchecked_mut)]
    fn check_ops_range_from_get_unchecked_mut() {
        let len: usize = kani::any();
        let slice = any_raw_str_ptr(len);
        let idx = ops::RangeFrom { start: kani::any() };
        let start = idx.start;
        let _ = unsafe { SliceIndex::get_unchecked_mut(idx, slice) };
        cover_len_shapes(len);
        kani::cover(start == len, "start == len");
    }

    #[kani::proof_for_contract(<range::RangeFrom<usize> as SliceIndex<str>>::get_unchecked)]
    fn check_new_range_from_get_unchecked() {
        let len: usize = kani::any();
        let slice = any_raw_str_ptr(len) as *const str;
        let idx = range::RangeFrom { start: kani::any() };
        let _ = unsafe { SliceIndex::get_unchecked(idx, slice) };
        cover_len_shapes(len);
        kani::cover(idx.start == len, "start == len");
    }

    #[kani::proof_for_contract(<range::RangeFrom<usize> as SliceIndex<str>>::get_unchecked_mut)]
    fn check_new_range_from_get_unchecked_mut() {
        let len: usize = kani::any();
        let slice = any_raw_str_ptr(len);
        let idx = range::RangeFrom { start: kani::any() };
        let _ = unsafe { SliceIndex::get_unchecked_mut(idx, slice) };
        cover_len_shapes(len);
        kani::cover(idx.start == len, "start == len");
    }

    #[kani::proof_for_contract(<ops::RangeInclusive<usize> as SliceIndex<str>>::get_unchecked)]
    fn check_ops_range_inclusive_get_unchecked() {
        let len: usize = kani::any();
        let slice = any_raw_str_ptr(len) as *const str;
        let idx = any_ops_range_inclusive();
        let (start, end, exh) = (idx.start, idx.end, idx.exhausted);
        let _ = unsafe { SliceIndex::get_unchecked(idx, slice) };
        kani::cover(len > 0 && !exh && start <= end, "non-exhausted non-empty");
        kani::cover(len > 0 && !exh && start == end + 1, "non-exhausted empty start == end + 1");
        kani::cover(len > 0 && exh && start == usize::MAX, "exhausted with start == usize::MAX");
        kani::cover(len > (1usize << 40), "huge string near 2^51 - 1");
    }

    #[kani::proof_for_contract(<ops::RangeInclusive<usize> as SliceIndex<str>>::get_unchecked_mut)]
    fn check_ops_range_inclusive_get_unchecked_mut() {
        let len: usize = kani::any();
        let slice = any_raw_str_ptr(len);
        let idx = any_ops_range_inclusive();
        let (start, end, exh) = (idx.start, idx.end, idx.exhausted);
        let _ = unsafe { SliceIndex::get_unchecked_mut(idx, slice) };
        kani::cover(len > 0 && !exh && start <= end, "non-exhausted non-empty");
        kani::cover(len > 0 && !exh && start == end + 1, "non-exhausted empty");
        kani::cover(len > 0 && exh && start == usize::MAX, "exhausted with start == usize::MAX");
    }

    #[kani::proof_for_contract(<range::RangeInclusive<usize> as SliceIndex<str>>::get_unchecked)]
    fn check_new_range_inclusive_get_unchecked() {
        let len: usize = kani::any();
        let slice = any_raw_str_ptr(len) as *const str;
        let idx = any_new_range_inclusive();
        let _ = unsafe { SliceIndex::get_unchecked(idx, slice) };
        kani::cover(len > 0 && idx.start <= idx.last, "non-empty");
        kani::cover(len > 0 && idx.start == idx.last + 1, "empty start == last + 1");
        kani::cover(len > (1usize << 40), "huge string near 2^51 - 1");
    }

    #[kani::proof_for_contract(<range::RangeInclusive<usize> as SliceIndex<str>>::get_unchecked_mut)]
    fn check_new_range_inclusive_get_unchecked_mut() {
        let len: usize = kani::any();
        let slice = any_raw_str_ptr(len);
        let idx = any_new_range_inclusive();
        let _ = unsafe { SliceIndex::get_unchecked_mut(idx, slice) };
        kani::cover(len > 0 && idx.start <= idx.last, "non-empty");
        kani::cover(len > 0 && idx.start == idx.last + 1, "empty start == last + 1");
    }

    #[kani::proof_for_contract(<ops::RangeToInclusive<usize> as SliceIndex<str>>::get_unchecked)]
    fn check_ops_range_to_inclusive_get_unchecked() {
        let len: usize = kani::any();
        let slice = any_raw_str_ptr(len) as *const str;
        let idx = ops::RangeToInclusive { end: kani::any() };
        let end = idx.end;
        let _ = unsafe { SliceIndex::get_unchecked(idx, slice) };
        kani::cover(len > 0 && end == 0, "single byte");
        kani::cover(len > 0 && end == len - 1, "full string");
        kani::cover(len > (1usize << 40), "huge string near 2^51 - 1");
    }

    #[kani::proof_for_contract(<ops::RangeToInclusive<usize> as SliceIndex<str>>::get_unchecked_mut)]
    fn check_ops_range_to_inclusive_get_unchecked_mut() {
        let len: usize = kani::any();
        let slice = any_raw_str_ptr(len);
        let idx = ops::RangeToInclusive { end: kani::any() };
        let end = idx.end;
        let _ = unsafe { SliceIndex::get_unchecked_mut(idx, slice) };
        kani::cover(len > 0 && end == len - 1, "full string");
    }

    #[kani::proof_for_contract(<range::RangeToInclusive<usize> as SliceIndex<str>>::get_unchecked)]
    fn check_new_range_to_inclusive_get_unchecked() {
        let len: usize = kani::any();
        let slice = any_raw_str_ptr(len) as *const str;
        let idx = range::RangeToInclusive { last: kani::any() };
        let _ = unsafe { SliceIndex::get_unchecked(idx, slice) };
        kani::cover(len > 0 && idx.last == 0, "single byte");
        kani::cover(len > 0 && idx.last == len - 1, "full string");
    }

    #[kani::proof_for_contract(<range::RangeToInclusive<usize> as SliceIndex<str>>::get_unchecked_mut)]
    fn check_new_range_to_inclusive_get_unchecked_mut() {
        let len: usize = kani::any();
        let slice = any_raw_str_ptr(len);
        let idx = range::RangeToInclusive { last: kani::any() };
        let _ = unsafe { SliceIndex::get_unchecked_mut(idx, slice) };
        kani::cover(len > 0 && idx.last == len - 1, "full string");
    }

    // ------------------------------------------------------------------------
    // check_range
    // ------------------------------------------------------------------------

    #[kani::proof]
    fn check_check_range() {
        let len: usize = kani::any();
        let s = unsafe { any_str_mut(len) };
        let start: usize = kani::any();
        let end: usize = kani::any();
        init_any_byte(s, start);
        init_any_byte(s, end);
        let ok = check_range(s, range::Range { start, end });
        let bytes = s.as_bytes();
        let exp = start <= end
            && end <= len
            && is_boundary_spec(bytes, start)
            && is_boundary_spec(bytes, end);
        assert_eq!(ok, exp);
        kani::cover(ok, "check_range true");
        kani::cover(!ok, "check_range false");
        kani::cover(len > 0 && start == 0 && end == 0, "start == end == 0 on non-empty");
        kani::cover(start == len && end == len, "start == end == len");
        kani::cover(start > end, "start > end");
        kani::cover(end == usize::MAX, "end == usize::MAX");
    }

    // ------------------------------------------------------------------------
    // Helper macro for SliceIndex<str> get / get_mut / index / index_mut
    // ------------------------------------------------------------------------

    macro_rules! verify_slice_index_safe {
        ($mod_name:ident, $mk_idx:expr, $has_none:expr, $can_be_empty:expr) => {
            mod $mod_name {
                use super::*;

                fn setup() -> (
                    &'static mut str,
                    impl SliceIndex<str, Output = str> + Clone,
                    Option<(usize, usize)>,
                    bool,
                ) {
                    let len: usize = kani::any();
                    let s = unsafe { any_str_mut(len) };
                    let idx = $mk_idx;
                    let exp_range = kani_str_slice_range(&idx, len);
                    if let Some((a, b)) = exp_range {
                        init_any_byte(s, a);
                        init_any_byte(s, b);
                    }
                    let exp_ok = exp_range.is_some_and(|(a, b)| {
                        let bytes = s.as_bytes();
                        is_boundary_spec(bytes, a) && is_boundary_spec(bytes, b)
                    });
                    (s, idx, exp_range, exp_ok)
                }

                #[kani::proof]
                fn check_get() {
                    let (s, idx, exp_range, exp_ok) = setup();
                    let base = s.as_ptr();
                    let res = SliceIndex::get(idx, &*s);
                    assert_eq!(res.is_some(), exp_ok);
                    if let Some(sub) = res {
                        let (a, b) = exp_range.unwrap();
                        assert_eq!(sub.as_ptr(), base.wrapping_add(a));
                        assert_eq!(sub.len(), b - a);
                    }
                    kani::cover(res.is_some(), "get returns Some");
                    if $has_none {
                        kani::cover(res.is_none(), "get returns None");
                    }
                }

                #[kani::proof]
                fn check_get_mut() {
                    let (s, idx, exp_range, exp_ok) = setup();
                    let base = s.as_ptr();
                    let res = SliceIndex::get_mut(idx, s);
                    let is_some = res.is_some();
                    assert_eq!(is_some, exp_ok);
                    if let Some(sub) = res {
                        let (a, b) = exp_range.unwrap();
                        assert_eq!(sub.as_ptr(), base.wrapping_add(a));
                        assert_eq!(sub.len(), b - a);
                    }
                    kani::cover(is_some, "get_mut returns Some");
                    if $has_none {
                        kani::cover(!is_some, "get_mut returns None");
                    }
                }

                #[kani::proof]
                fn check_index_ok() {
                    let (s, idx, exp_range, exp_ok) = setup();
                    kani::assume(exp_ok);
                    let base = s.as_ptr();
                    let (a, b) = exp_range.unwrap();
                    let sub = SliceIndex::index(idx, &*s);
                    assert_eq!(sub.as_ptr(), base.wrapping_add(a));
                    assert_eq!(sub.len(), b - a);
                    if $can_be_empty {
                        kani::cover(b == a, "empty ok slice");
                        kani::cover(b > a, "non-empty ok slice");
                    } else {
                        kani::cover(b - a == 1, "single-byte ok slice");
                        kani::cover(b - a > 1, "multi-byte ok slice");
                    }
                }

                #[kani::proof]
                fn check_index_mut_ok() {
                    let (s, idx, exp_range, exp_ok) = setup();
                    kani::assume(exp_ok);
                    let base = s.as_ptr();
                    let (a, b) = exp_range.unwrap();
                    let sub = SliceIndex::index_mut(idx, s);
                    assert_eq!(sub.as_ptr(), base.wrapping_add(a));
                    assert_eq!(sub.len(), b - a);
                    if $can_be_empty {
                        kani::cover(b == a, "empty ok slice");
                        kani::cover(b > a, "non-empty ok slice");
                    } else {
                        kani::cover(b - a == 1, "single-byte ok slice");
                        kani::cover(b - a > 1, "multi-byte ok slice");
                    }
                }

                #[kani::proof]
                fn check_ops_index_and_mut() {
                    let (s, idx, exp_range, exp_ok) = setup();
                    kani::assume(exp_ok);
                    let base = s.as_ptr();
                    let (a, b) = exp_range.unwrap();
                    let r1 = <str as ops::Index<_>>::index(&*s, idx.clone());
                    assert_eq!(r1.as_ptr(), base.wrapping_add(a));
                    assert_eq!(r1.len(), b - a);
                    let r2 = <str as ops::IndexMut<_>>::index_mut(s, idx);
                    assert_eq!(r2.as_ptr(), base.wrapping_add(a));
                    assert_eq!(r2.len(), b - a);
                    if $can_be_empty {
                        kani::cover(b == a, "empty ok slice");
                        kani::cover(b > a, "non-empty ok slice");
                    } else {
                        kani::cover(b - a == 1, "single-byte ok slice");
                        kani::cover(b - a > 1, "multi-byte ok slice");
                    }
                }
            }
        };
    }

    macro_rules! verify_slice_index_panic {
        ($mod_name:ident, $mk_idx:expr) => {
            mod $mod_name {
                use super::*;

                fn setup_invalid() -> (&'static mut str, impl SliceIndex<str, Output = str>) {
                    let len: usize = kani::any();
                    let s = unsafe { any_str_mut(len) };
                    let idx = $mk_idx;
                    let exp_range = kani_str_slice_range(&idx, len);
                    if let Some((a, b)) = exp_range {
                        init_any_byte(s, a);
                        init_any_byte(s, b);
                    }
                    let exp_ok = exp_range.is_some_and(|(a, b)| {
                        let bytes = s.as_bytes();
                        is_boundary_spec(bytes, a) && is_boundary_spec(bytes, b)
                    });
                    kani::assume(!exp_ok);
                    (s, idx)
                }

                #[kani::proof]
                #[kani::should_panic]
                fn check_index_panics() {
                    let (s, idx) = setup_invalid();
                    let _ = SliceIndex::index(idx, &*s);
                    kani::assert(false, "expected panic for all invalid inputs");
                }

                #[kani::proof]
                #[kani::should_panic]
                fn check_index_mut_panics() {
                    let (s, idx) = setup_invalid();
                    let _ = SliceIndex::index_mut(idx, s);
                    kani::assert(false, "expected panic for all invalid inputs");
                }
            }
        };
    }

    verify_slice_index_safe!(safe_range_full, .., false, true);
    verify_slice_index_safe!(
        safe_ops_range,
        ops::Range { start: kani::any(), end: kani::any() },
        true,
        true
    );
    verify_slice_index_safe!(
        safe_new_range,
        range::Range { start: kani::any(), end: kani::any() },
        true,
        true
    );
    verify_slice_index_safe!(safe_bound_pair, (any_bound(), any_bound()), true, true);
    verify_slice_index_safe!(safe_range_to, ops::RangeTo { end: kani::any() }, true, true);
    verify_slice_index_safe!(
        safe_ops_range_from,
        ops::RangeFrom { start: kani::any() },
        true,
        true
    );
    verify_slice_index_safe!(
        safe_new_range_from,
        range::RangeFrom { start: kani::any() },
        true,
        true
    );
    verify_slice_index_safe!(safe_ops_range_inclusive, any_ops_range_inclusive(), true, true);
    verify_slice_index_safe!(safe_new_range_inclusive, any_new_range_inclusive(), true, true);
    verify_slice_index_safe!(
        safe_ops_range_to_inclusive,
        ops::RangeToInclusive { end: kani::any() },
        true,
        false
    );
    verify_slice_index_safe!(
        safe_new_range_to_inclusive,
        range::RangeToInclusive { last: kani::any() },
        true,
        false
    );

    verify_slice_index_panic!(panic_ops_range, ops::Range { start: kani::any(), end: kani::any() });
    verify_slice_index_panic!(
        panic_new_range,
        range::Range { start: kani::any(), end: kani::any() }
    );
    verify_slice_index_panic!(panic_bound_pair, (any_bound(), any_bound()));
    verify_slice_index_panic!(panic_range_to, ops::RangeTo { end: kani::any() });
    verify_slice_index_panic!(panic_ops_range_from, ops::RangeFrom { start: kani::any() });
    verify_slice_index_panic!(panic_new_range_from, range::RangeFrom { start: kani::any() });
    verify_slice_index_panic!(panic_ops_range_inclusive, any_ops_range_inclusive());
    verify_slice_index_panic!(panic_new_range_inclusive, any_new_range_inclusive());
    verify_slice_index_panic!(
        panic_ops_range_to_inclusive,
        ops::RangeToInclusive { end: kani::any() }
    );
    verify_slice_index_panic!(
        panic_new_range_to_inclusive,
        range::RangeToInclusive { last: kani::any() }
    );

    // Checked precondition proof for ALL 12 `slice_error_fail` call sites in
    // `core::str::traits` (lines 337, 348, 459, 469, 530, 540, 586, 596, 654, 671)
    // and `core::str::mod` (lines 863, 908). Non-panicking!
    #[kani::proof]
    fn check_slice_error_fail_call_sites() {
        let len: usize = kani::any();
        let s = unsafe { any_str_mut(len) };
        let site: u8 = kani::any_where(|&k| k < 12);
        match site {
            // traits.rs:337, 348 (range::Range::index / index_mut; also ops::Range and Ok path of (Bound, Bound))
            0 | 1 => {
                let r = range::Range { start: kani::any(), end: kani::any() };
                init_any_byte(s, r.start);
                init_any_byte(s, r.end);
                kani::assume(!check_range(s, r));
                assert!(slice_error_fail_precond(s, r.start, r.end));
                kani::cover(true, "range::Range call site reached");
            }
            // traits.rs:459, 469 (ops::RangeTo::index / index_mut)
            2 | 3 => {
                let end: usize = kani::any();
                init_any_byte(s, end);
                kani::assume(!s.is_char_boundary(end));
                assert!(slice_error_fail_precond(s, 0, end));
                kani::cover(true, "ops::RangeTo call site reached");
            }
            // traits.rs:530, 540, 586, 596 (ops/range::RangeFrom::index / index_mut)
            4 | 5 | 6 | 7 => {
                let start: usize = kani::any();
                init_any_byte(s, start);
                kani::assume(!s.is_char_boundary(start));
                assert!(slice_error_fail_precond(s, start, len));
                kani::cover(true, "RangeFrom call site reached");
            }
            // traits.rs:654, 671 (ops::RangeInclusive::index / index_mut; also range::RangeInclusive and *RangeToInclusive)
            8 | 9 => {
                let idx = any_ops_range_inclusive();
                let (a, b) = range_inclusive_fail_args(idx.start, idx.end, idx.exhausted, len);
                init_any_byte(s, a);
                init_any_byte(s, b);
                let ok = idx.end < len && a <= b && s.is_char_boundary(a) && s.is_char_boundary(b);
                kani::assume(!ok);
                assert!(slice_error_fail_precond(s, a, b));
                kani::cover(idx.end >= len, "RangeInclusive end >= len");
                kani::cover(
                    idx.end < len && idx.exhausted,
                    "RangeInclusive exhausted non-boundary",
                );
                kani::cover(idx.end < len && !idx.exhausted && a > b, "RangeInclusive backwards");
                kani::cover(idx.end == usize::MAX, "RangeInclusive end == usize::MAX");
            }
            // str/mod.rs:863, 908 (str::split_at / split_at_mut)
            _ => {
                let mid: usize = kani::any();
                init_any_byte(s, mid);
                kani::assume(!s.is_char_boundary(mid));
                assert!(slice_error_fail_precond(s, 0, mid));
                kani::cover(true, "split_at call site reached");
            }
        }
    }
}
