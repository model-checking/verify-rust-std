//! The string Pattern API.
//!
//! The Pattern API provides a generic mechanism for using different pattern
//! types when searching through a string.
//!
//! For more details, see the traits [`Pattern`], [`Searcher`],
//! [`ReverseSearcher`], and [`DoubleEndedSearcher`].
//!
//! Although this API is unstable, it is exposed via stable APIs on the
//! [`str`] type.
//!
//! # Examples
//!
//! [`Pattern`] is [implemented][pattern-impls] in the stable API for
//! [`&str`][`str`], [`char`], slices of [`char`], and functions and closures
//! implementing `FnMut(char) -> bool`.
//!
//! ```
//! let s = "Can you find a needle in a haystack?";
//!
//! // &str pattern
//! assert_eq!(s.find("you"), Some(4));
//! // char pattern
//! assert_eq!(s.find('n'), Some(2));
//! // array of chars pattern
//! assert_eq!(s.find(&['a', 'e', 'i', 'o', 'u']), Some(1));
//! // slice of chars pattern
//! assert_eq!(s.find(&['a', 'e', 'i', 'o', 'u'][..]), Some(1));
//! // closure pattern
//! assert_eq!(s.find(|c: char| c.is_ascii_punctuation()), Some(35));
//! ```
//!
//! [pattern-impls]: Pattern#implementors

#![unstable(
    feature = "pattern",
    reason = "API not fully fleshed out and ready to be stabilized",
    issue = "27721"
)]

// Must match the `cfg` on `small_slice_eq`, the only user of these attributes.
#[cfg(any(
    all(target_arch = "x86_64", any(kani, target_feature = "sse2")),
    all(target_arch = "loongarch64", target_feature = "lsx"),
    all(target_arch = "aarch64", target_feature = "neon")
))]
use safety::{loop_invariant, requires};

use crate::cmp::Ordering;
use crate::convert::TryInto as _;
#[cfg(kani)]
use crate::kani;
use crate::slice::memchr;
use crate::{cmp, fmt};

// Pattern

/// A string pattern.
///
/// A `Pattern` expresses that the implementing type
/// can be used as a string pattern for searching in a [`&str`][str].
///
/// For example, both `'a'` and `"aa"` are patterns that
/// would match at index `1` in the string `"baaaab"`.
///
/// The trait itself acts as a builder for an associated
/// [`Searcher`] type, which does the actual work of finding
/// occurrences of the pattern in a string.
///
/// Depending on the type of the pattern, the behavior of methods like
/// [`str::find`] and [`str::contains`] can change. The table below describes
/// some of those behaviors.
///
/// | Pattern type             | Match condition                           |
/// |--------------------------|-------------------------------------------|
/// | `&str`                   | is substring                              |
/// | `char`                   | is contained in string                    |
/// | `&[char]`                | any char in slice is contained in string  |
/// | `F: FnMut(char) -> bool` | `F` returns `true` for a char in string   |
/// | `&&str`                  | is substring                              |
/// | `&String`                | is substring                              |
///
/// # Safety
///
/// Implementers must uphold the guarantees documented on `into_searcher`.
///
/// # Examples
///
/// ```
/// // &str
/// assert_eq!("abaaa".find("ba"), Some(1));
/// assert_eq!("abaaa".find("bac"), None);
///
/// // char
/// assert_eq!("abaaa".find('a'), Some(0));
/// assert_eq!("abaaa".find('b'), Some(1));
/// assert_eq!("abaaa".find('c'), None);
///
/// // &[char; N]
/// assert_eq!("ab".find(&['b', 'a']), Some(0));
/// assert_eq!("abaaa".find(&['a', 'z']), Some(0));
/// assert_eq!("abaaa".find(&['c', 'd']), None);
///
/// // &[char]
/// assert_eq!("ab".find(&['b', 'a'][..]), Some(0));
/// assert_eq!("abaaa".find(&['a', 'z'][..]), Some(0));
/// assert_eq!("abaaa".find(&['c', 'd'][..]), None);
///
/// // FnMut(char) -> bool
/// assert_eq!("abcdef_z".find(|ch| ch > 'd' && ch < 'y'), Some(4));
/// assert_eq!("abcddd_z".find(|ch| ch > 'd' && ch < 'y'), None);
/// ```
pub unsafe trait Pattern: Sized {
    /// Associated searcher for this pattern
    type Searcher<'a>: Searcher<'a>;

    /// Constructs the associated searcher from
    /// `self` and the `haystack` to search in.
    ///
    /// # Guarantees
    ///
    /// - The returned searcher must search the provided `haystack`.
    ///   In particular, [`Searcher::haystack()`] must return the
    ///   same string slice passed to this method.
    fn into_searcher(self, haystack: &str) -> Self::Searcher<'_>;

    /// Checks whether the pattern matches anywhere in the haystack
    #[inline]
    fn is_contained_in(self, haystack: &str) -> bool {
        self.into_searcher(haystack).next_match().is_some()
    }

    /// Checks whether the pattern matches at the front of the haystack
    #[inline]
    fn is_prefix_of(self, haystack: &str) -> bool {
        matches!(self.into_searcher(haystack).next(), SearchStep::Match(0, _))
    }

    /// Checks whether the pattern matches at the back of the haystack
    #[inline]
    fn is_suffix_of<'a>(self, haystack: &'a str) -> bool
    where
        Self::Searcher<'a>: ReverseSearcher<'a>,
    {
        matches!(self.into_searcher(haystack).next_back(), SearchStep::Match(_, j) if haystack.len() == j)
    }

    /// Removes the pattern from the front of haystack, if it matches.
    #[inline]
    fn strip_prefix_of(self, haystack: &str) -> Option<&str> {
        if let SearchStep::Match(start, len) = self.into_searcher(haystack).next() {
            debug_assert_eq!(
                start, 0,
                "The first search step from Searcher \
                 must include the first character"
            );
            // SAFETY: `Searcher` is known to return valid indices.
            unsafe { Some(haystack.get_unchecked(len..)) }
        } else {
            None
        }
    }

    /// Removes the pattern from the back of haystack, if it matches.
    #[inline]
    fn strip_suffix_of<'a>(self, haystack: &'a str) -> Option<&'a str>
    where
        Self::Searcher<'a>: ReverseSearcher<'a>,
    {
        if let SearchStep::Match(start, end) = self.into_searcher(haystack).next_back() {
            debug_assert_eq!(
                end,
                haystack.len(),
                "The first search step from ReverseSearcher \
                 must include the last character"
            );
            // SAFETY: `Searcher` is known to return valid indices.
            unsafe { Some(haystack.get_unchecked(..start)) }
        } else {
            None
        }
    }

    /// Returns the pattern as UTF-8 if possible.
    fn as_utf8_pattern(&self) -> Option<Utf8Pattern<'_>> {
        None
    }
}
/// Result of calling [`Pattern::as_utf8_pattern()`].
/// Can be used for inspecting the contents of a [`Pattern`] in cases
/// where the underlying representation can be represented as UTF-8.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum Utf8Pattern<'a> {
    /// Type returned by String and str types.
    /// This stores `str` rather than bytes so callers cannot describe
    /// non-UTF-8 string patterns through this API.
    StringPattern(&'a str),
    /// Type returned by char types.
    CharPattern(char),
}

// Searcher

/// Result of calling [`Searcher::next()`] or [`ReverseSearcher::next_back()`].
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum SearchStep {
    /// Expresses that a match of the pattern has been found at
    /// `haystack[a..b]`.
    Match(usize, usize),
    /// Expresses that `haystack[a..b]` has been rejected as a possible match
    /// of the pattern.
    ///
    /// Note that there might be more than one `Reject` between two `Match`es,
    /// there is no requirement for them to be combined into one.
    Reject(usize, usize),
    /// Expresses that every byte of the haystack has been visited, ending
    /// the iteration.
    Done,
}

/// A searcher for a string pattern.
///
/// This trait provides methods for searching for non-overlapping
/// matches of a pattern starting from the front (left) of a string.
///
/// It will be implemented by associated `Searcher`
/// types of the [`Pattern`] trait.
///
/// # Safety
///
/// Implementers must ensure that all trait functions abide by the
/// guarantees documented in the `# Guarantees` sections. The provided
/// methods automatically satisfy their guarantees.
pub unsafe trait Searcher<'a> {
    /// Getter for the underlying string to be searched in
    ///
    /// # Guarantees
    ///
    /// Will always return the same [`&str`][str].
    fn haystack(&self) -> &'a str;

    /// Performs the next search step starting from the front.
    ///
    /// - Returns [`Match(a, b)`][SearchStep::Match] if `haystack[a..b]` matches
    ///   the pattern.
    /// - Returns [`Reject(a, b)`][SearchStep::Reject] if `haystack[a..b]` can
    ///   not match the pattern, even partially.
    /// - Returns [`Done`][SearchStep::Done] if every byte of the haystack has
    ///   been visited.
    ///
    /// # Guarantees
    ///
    /// - The stream of [`Match`][SearchStep::Match] and
    ///  [`Reject`][SearchStep::Reject] values up to a [`Done`][SearchStep::Done]
    ///  will contain index ranges that are adjacent, non-overlapping,
    ///  covering the whole haystack, and lying on utf8 boundaries. This enables
    ///  consumers of this trait to slice the haystack without additional runtime checks.
    ///
    /// A [`Match`][SearchStep::Match] result needs to contain the whole matched
    /// pattern, however [`Reject`][SearchStep::Reject] results may be split up
    /// into arbitrary many adjacent fragments. Both ranges may have zero length.
    ///
    /// As an example, the pattern `"aaa"` and the haystack `"cbaaaaab"`
    /// might produce the stream
    /// `[Reject(0, 1), Reject(1, 2), Match(2, 5), Reject(5, 8)]`
    fn next(&mut self) -> SearchStep;

    /// Finds the next [`Match`][SearchStep::Match] result. See [`next()`][Searcher::next].
    ///
    /// # Guarantees
    ///
    /// - Every returned `Some((a, b))` must satisfy `a <= b <= self.haystack().len()`,
    ///   and both endpoints must lie on UTF-8 character boundaries.
    /// - Matched ranges must be returned in forward order, without revisiting
    ///   previously consumed portions of the haystack.
    ///
    /// Unlike [`next()`][Searcher::next], there is no guarantee that the returned ranges
    /// of this and [`next_reject`][Searcher::next_reject] will not overlap. This will return
    /// `(start_match, end_match)`, where start_match is the index of where
    /// the match begins, and end_match is the index after the end of the match.
    #[inline]
    fn next_match(&mut self) -> Option<(usize, usize)> {
        #[cfg_attr(kani, kani::loop_invariant(
            SearcherLoopSpec::kani_loop_invariant(
                self, |s| s.haystack(),
                on_entry(SearcherLoopSpec::kani_loop_entry(self, |s| s.haystack())),
                (on_entry(SearcherLoopSpec::kani_capture_ptr(self)),
                 on_entry(SearcherLoopSpec::kani_capture_meta(self))),
                (on_entry(SearcherLoopSpec::kani_indices_ptr(self)),
                 on_entry(SearcherLoopSpec::kani_eq_storage_ptr(self))),
                false
            )
        ))]
        loop {
            match self.next() {
                SearchStep::Match(a, b) => return Some((a, b)),
                SearchStep::Done => return None,
                _ => continue,
            }
        }
    }

    /// Finds the next [`Reject`][SearchStep::Reject] result. See [`next()`][Searcher::next]
    /// and [`next_match()`][Searcher::next_match].
    ///
    /// # Guarantees
    ///
    /// - Every returned `Some((a, b))` must satisfy `a <= b <= self.haystack().len()`,
    ///   and both endpoints must lie on UTF-8 character boundaries.
    /// - Matched ranges must be returned in forward order, without revisiting
    ///   previously consumed portions of the haystack.
    ///
    /// Unlike [`next()`][Searcher::next], there is no guarantee that the returned ranges
    /// of this and [`next_match`][Searcher::next_match] will overlap.
    #[inline]
    fn next_reject(&mut self) -> Option<(usize, usize)> {
        #[cfg_attr(kani, kani::loop_invariant(
            SearcherLoopSpec::kani_loop_invariant(
                self, |s| s.haystack(),
                on_entry(SearcherLoopSpec::kani_loop_entry(self, |s| s.haystack())),
                (on_entry(SearcherLoopSpec::kani_capture_ptr(self)),
                 on_entry(SearcherLoopSpec::kani_capture_meta(self))),
                (on_entry(SearcherLoopSpec::kani_indices_ptr(self)),
                 on_entry(SearcherLoopSpec::kani_eq_storage_ptr(self))),
                false
            )
        ))]
        loop {
            match self.next() {
                SearchStep::Reject(a, b) => return Some((a, b)),
                SearchStep::Done => return None,
                _ => continue,
            }
        }
    }
}

/// A reverse searcher for a string pattern.
///
/// This trait provides methods for searching for non-overlapping
/// matches of a pattern starting from the back (right) of a string.
///
/// It will be implemented by associated [`Searcher`]
/// types of the [`Pattern`] trait if the pattern supports searching
/// for it from the back.
///
/// The index ranges returned by this trait are not required
/// to exactly match those of the forward search in reverse.
///
/// # Safety
///
/// Implementers must ensure that all trait functions abide by the
/// guarantees documented in the `# Guarantees` sections. The provided
/// methods automatically satisfy their guarantees.
pub unsafe trait ReverseSearcher<'a>: Searcher<'a> {
    /// Performs the next search step starting from the back.
    ///
    /// - Returns [`Match(a, b)`][SearchStep::Match] if `haystack[a..b]`
    ///   matches the pattern.
    /// - Returns [`Reject(a, b)`][SearchStep::Reject] if `haystack[a..b]`
    ///   can not match the pattern, even partially.
    /// - Returns [`Done`][SearchStep::Done] if every byte of the haystack
    ///   has been visited
    ///
    /// # Guarantees
    ///
    /// - The stream of [`Match`][SearchStep::Match] and
    ///   [`Reject`][SearchStep::Reject] values up to a [`Done`][SearchStep::Done]
    ///   will contain index ranges that are adjacent, non-overlapping,
    ///   covering the whole haystack, and lying on utf8 boundaries.
    ///
    /// A [`Match`][SearchStep::Match] result needs to contain the whole matched
    /// pattern, however [`Reject`][SearchStep::Reject] results may be split up
    /// into arbitrary many adjacent fragments. Both ranges may have zero length.
    ///
    /// As an example, the pattern `"aaa"` and the haystack `"cbaaaaab"`
    /// might produce the stream
    /// `[Reject(7, 8), Match(4, 7), Reject(1, 4), Reject(0, 1)]`.
    fn next_back(&mut self) -> SearchStep;

    /// Finds the next [`Match`][SearchStep::Match] result. See [`next_back()`][ReverseSearcher::next_back].
    ///
    /// # Guarantees
    ///
    /// - Every returned `Some((a, b))` must satisfy `a <= b <= self.haystack().len()`,
    ///   and both endpoints must lie on UTF-8 character boundaries.
    /// - Matched ranges must be returned in forward order, without revisiting
    ///   previously consumed portions of the haystack.
    #[inline]
    fn next_match_back(&mut self) -> Option<(usize, usize)> {
        #[cfg_attr(kani, kani::loop_invariant(
            SearcherLoopSpec::kani_loop_invariant(
                self, |s| s.haystack(),
                on_entry(SearcherLoopSpec::kani_loop_entry(self, |s| s.haystack())),
                (on_entry(SearcherLoopSpec::kani_capture_ptr(self)),
                 on_entry(SearcherLoopSpec::kani_capture_meta(self))),
                (on_entry(SearcherLoopSpec::kani_indices_ptr(self)),
                 on_entry(SearcherLoopSpec::kani_eq_storage_ptr(self))),
                true
            )
        ))]
        loop {
            match self.next_back() {
                SearchStep::Match(a, b) => return Some((a, b)),
                SearchStep::Done => return None,
                _ => continue,
            }
        }
    }

    /// Finds the next [`Reject`][SearchStep::Reject] result. See [`next_back()`][ReverseSearcher::next_back].
    ///
    /// # Guarantees
    ///
    /// - Every returned `Some((a, b))` must satisfy `a <= b <= self.haystack().len()`,
    ///   and both endpoints must lie on UTF-8 character boundaries.
    /// - Matched ranges must be returned in forward order, without revisiting
    ///   previously consumed portions of the haystack.
    #[inline]
    fn next_reject_back(&mut self) -> Option<(usize, usize)> {
        #[cfg_attr(kani, kani::loop_invariant(
            SearcherLoopSpec::kani_loop_invariant(
                self, |s| s.haystack(),
                on_entry(SearcherLoopSpec::kani_loop_entry(self, |s| s.haystack())),
                (on_entry(SearcherLoopSpec::kani_capture_ptr(self)),
                 on_entry(SearcherLoopSpec::kani_capture_meta(self))),
                (on_entry(SearcherLoopSpec::kani_indices_ptr(self)),
                 on_entry(SearcherLoopSpec::kani_eq_storage_ptr(self))),
                true
            )
        ))]
        loop {
            match self.next_back() {
                SearchStep::Reject(a, b) => return Some((a, b)),
                SearchStep::Done => return None,
                _ => continue,
            }
        }
    }
}

/// A marker trait to express that a [`ReverseSearcher`]
/// can be used for a [`DoubleEndedIterator`] implementation.
///
/// For this, the impl of [`Searcher`] and [`ReverseSearcher`] need
/// to follow these conditions:
///
/// - All results of `next()` need to be identical
///   to the results of `next_back()` in reverse order.
/// - `next()` and `next_back()` need to behave as
///   the two ends of a range of values, that is they
///   can not "walk past each other".
///
/// # Examples
///
/// `char::Searcher` is a `DoubleEndedSearcher` because searching for a
/// [`char`] only requires looking at one at a time, which behaves the same
/// from both ends.
///
/// `(&str)::Searcher` is not a `DoubleEndedSearcher` because
/// the pattern `"aa"` in the haystack `"aaa"` matches as either
/// `"[aa]a"` or `"a[aa]"`, depending on which side it is searched.
pub trait DoubleEndedSearcher<'a>: ReverseSearcher<'a> {}

/////////////////////////////////////////////////////////////////////////////
// Impl for char
/////////////////////////////////////////////////////////////////////////////

/// Associated type for `<char as Pattern>::Searcher<'a>`.
#[derive(Clone, Debug)]
pub struct CharSearcher<'a> {
    haystack: &'a str,
    // safety invariant: `finger`/`finger_back` must be a valid utf8 byte index of `haystack`
    // This invariant can be broken *within* next_match and next_match_back, however
    // they must exit with fingers on valid code point boundaries.
    /// `finger` is the current byte index of the forward search.
    /// Imagine that it exists before the byte at its index, i.e.
    /// `haystack[finger]` is the first byte of the slice we must inspect during
    /// forward searching
    finger: usize,
    /// `finger_back` is the current byte index of the reverse search.
    /// Imagine that it exists after the byte at its index, i.e.
    /// haystack[finger_back - 1] is the last byte of the slice we must inspect during
    /// forward searching (and thus the first byte to be inspected when calling next_back()).
    finger_back: usize,
    /// The character being searched for
    needle: char,

    // safety invariant: `utf8_size` must be less than 5
    /// The number of bytes `needle` takes up when encoded in utf8.
    utf8_size: u8,
    /// A utf8 encoded copy of the `needle`
    utf8_encoded: [u8; 4],
}

impl CharSearcher<'_> {
    fn utf8_size(&self) -> usize {
        self.utf8_size.into()
    }
}

#[cfg(kani)]
impl kani::Arbitrary for SearchStep {
    fn any() -> Self {
        match kani::any::<u8>() % 3 {
            0 => Self::Match(kani::any(), kani::any()),
            1 => Self::Reject(kani::any(), kani::any()),
            _ => Self::Done,
        }
    }
}

#[cfg(kani)]
#[derive(Clone, Copy)]
struct SearcherLoopEntry {
    base: *const u8,
    len: usize,
    left: usize,
    right: usize,
    needle: Option<(char, u8, [u8; 4])>,
}

#[cfg(kani)]
trait SearcherLoopSpec {
    fn kani_loop_entry<'a>(&self, haystack: impl FnOnce(&Self) -> &'a str) -> SearcherLoopEntry;
    fn kani_capture_ptr(&self) -> usize;
    fn kani_capture_meta(&self) -> usize;
    fn kani_indices_ptr(&self) -> *const u8;
    fn kani_eq_storage_ptr(&self) -> *const u8;
    fn kani_loop_invariant<'a>(
        &self,
        haystack: impl FnOnce(&Self) -> &'a str,
        entry: SearcherLoopEntry,
        capture: (usize, usize),
        storage: (*const u8, *const u8),
        reverse: bool,
    ) -> bool;
}

#[cfg(kani)]
impl<S: ?Sized> SearcherLoopSpec for S {
    default fn kani_loop_entry<'a>(
        &self,
        haystack: impl FnOnce(&Self) -> &'a str,
    ) -> SearcherLoopEntry {
        let haystack = haystack(self);
        SearcherLoopEntry {
            base: haystack.as_ptr(),
            len: haystack.len(),
            left: 0,
            right: haystack.len(),
            needle: None,
        }
    }

    default fn kani_capture_ptr(&self) -> usize {
        0
    }

    default fn kani_capture_meta(&self) -> usize {
        0
    }

    default fn kani_indices_ptr(&self) -> *const u8 {
        const { crate::ptr::null() }
    }

    default fn kani_eq_storage_ptr(&self) -> *const u8 {
        const { crate::ptr::null() }
    }

    default fn kani_loop_invariant<'a>(
        &self,
        haystack: impl FnOnce(&Self) -> &'a str,
        entry: SearcherLoopEntry,
        _: (usize, usize),
        _: (*const u8, *const u8),
        _: bool,
    ) -> bool {
        let raw = haystack(self) as *const str;
        raw as *const u8 == entry.base && crate::intrinsics::ptr_metadata(raw) == entry.len
    }
}

#[cfg(kani)]
fn kani_valid_window(haystack: &str, left: usize, right: usize) -> bool {
    left <= right && haystack.is_char_boundary(left) && haystack.is_char_boundary(right)
}

#[cfg(kani)]
fn kani_loop_window(
    haystack: &str,
    left: usize,
    right: usize,
    entry: SearcherLoopEntry,
    reverse: bool,
    boundaries: bool,
) -> bool {
    // Use raw pointer intrinsics here. DFCC instruments the ordinary pointer
    // methods called by the loop body with an additional write-set argument.
    let raw = haystack as *const str;
    raw as *const u8 == entry.base
        && crate::intrinsics::ptr_metadata(raw) == entry.len
        && entry.left <= left
        && right <= entry.right
        && (if reverse { left == entry.left } else { right == entry.right })
        && left <= right
        && right <= entry.len
        && (!boundaries
            || ((left == 0 || left == entry.len
                // SAFETY: The preceding bounds and endpoint checks place left inside entry.
                || unsafe { (*crate::intrinsics::arith_offset(entry.base, left as isize) as i8) >= -0x40 })
                && (right == 0 || right == entry.len
                    // SAFETY: The preceding bounds and endpoint checks place right inside entry.
                    || unsafe { (*crate::intrinsics::arith_offset(entry.base, right as isize) as i8) >= -0x40 })))
}

#[cfg(kani)]
impl SearcherLoopSpec for CharSearcher<'_> {
    fn kani_loop_entry<'a>(&self, _: impl FnOnce(&Self) -> &'a str) -> SearcherLoopEntry {
        self.kani_snapshot()
    }

    fn kani_indices_ptr(&self) -> *const u8 {
        &raw const self.finger as *const u8
    }

    fn kani_eq_storage_ptr(&self) -> *const u8 {
        &raw const self.finger_back as *const u8
    }

    fn kani_loop_invariant<'a>(
        &self,
        _: impl FnOnce(&Self) -> &'a str,
        entry: SearcherLoopEntry,
        _: (usize, usize),
        _: (*const u8, *const u8),
        reverse: bool,
    ) -> bool {
        self.kani_match_loop_invariant(entry, reverse, true)
    }
}

#[cfg(kani)]
impl CharSearcher<'_> {
    fn kani_match_loop_invariant(
        &self,
        entry: SearcherLoopEntry,
        reverse: bool,
        boundaries: bool,
    ) -> bool {
        let Some((needle, width, bytes)) = entry.needle else { return false };
        kani_loop_window(self.haystack, self.finger, self.finger_back, entry, reverse, boundaries)
            && self.needle == needle
            && self.utf8_size == width
            && self.utf8_encoded[0] == bytes[0]
            && self.utf8_encoded[1] == bytes[1]
            && self.utf8_encoded[2] == bytes[2]
            && self.utf8_encoded[3] == bytes[3]
    }
}

#[cfg(kani)]
// Entry reads use a separate instance from invariant reads because DFCC
// instruments ordinary code with an extra write-set argument.
trait CharEqLoopSpec<const AT_ENTRY: bool> {
    fn kani_eq_capture(&self) -> (*const u8, usize);
}

#[cfg(kani)]
impl<T, const AT_ENTRY: bool> CharEqLoopSpec<AT_ENTRY> for T {
    default fn kani_eq_capture(&self) -> (*const u8, usize) {
        (const { crate::ptr::null() }, 0)
    }
}

#[cfg(kani)]
impl<const N: usize, const AT_ENTRY: bool> CharEqLoopSpec<AT_ENTRY> for &[char; N] {
    fn kani_eq_capture(&self) -> (*const u8, usize) {
        (*self as *const [char; N] as *const u8, 0)
    }
}

#[cfg(kani)]
impl<const AT_ENTRY: bool> CharEqLoopSpec<AT_ENTRY> for &[char] {
    fn kani_eq_capture(&self) -> (*const u8, usize) {
        let raw = *self as *const [char];
        (raw as *const u8, crate::intrinsics::ptr_metadata(raw))
    }
}

#[cfg(kani)]
impl<C: MultiCharEq> MultiCharEqSearcher<'_, C> {
    fn kani_eq_storage<const AT_ENTRY: bool>(&self) -> *const u8 {
        // DFCC infers write targets from these pointer snapshots. When the
        // classifier is small, use the iterator storage for field projections.
        if const { size_of::<C>() >= size_of::<super::CharIndices<'_>>() } {
            &raw const self.char_eq as *const u8
        } else {
            &raw const self.char_indices as *const u8
        }
    }
}

#[cfg(kani)]
impl<C: MultiCharEq> SearcherLoopSpec for MultiCharEqSearcher<'_, C> {
    fn kani_loop_entry<'a>(&self, _: impl FnOnce(&Self) -> &'a str) -> SearcherLoopEntry {
        let base = self.haystack.as_ptr();
        let (_, end) = self.char_indices.iter.iter.kani_ptrs_normal();
        SearcherLoopEntry {
            base,
            len: self.haystack.len(),
            left: self.char_indices.front_offset,
            right: end.addr() - base.addr(),
            needle: None,
        }
    }

    fn kani_capture_ptr(&self) -> usize {
        CharEqLoopSpec::<true>::kani_eq_capture(&self.char_eq).0.addr()
    }

    fn kani_capture_meta(&self) -> usize {
        CharEqLoopSpec::<true>::kani_eq_capture(&self.char_eq).1
    }

    fn kani_indices_ptr(&self) -> *const u8 {
        &raw const self.char_indices as *const u8
    }

    fn kani_eq_storage_ptr(&self) -> *const u8 {
        self.kani_eq_storage::<true>()
    }

    fn kani_loop_invariant<'a>(
        &self,
        _: impl FnOnce(&Self) -> &'a str,
        entry: SearcherLoopEntry,
        capture: (usize, usize),
        storage: (*const u8, *const u8),
        reverse: bool,
    ) -> bool {
        let base = self.haystack as *const str as *const u8;
        let (ptr, end) = self.char_indices.iter.iter.kani_ptrs_loop_inv();
        let left = self.char_indices.front_offset;
        // SAFETY: At runtime a thin pointer and usize have the same size, and
        // every address is a valid usize. Use the same conversion as ptr::addr.
        let end_addr = unsafe { crate::intrinsics::transmute::<*const u8, usize>(end) };
        // SAFETY: This thin pointer is also the same size as usize.
        let base_addr = unsafe { crate::intrinsics::transmute::<*const u8, usize>(base) };
        let right = crate::intrinsics::wrapping_sub(end_addr, base_addr);
        let (capture_ptr, capture_meta) = CharEqLoopSpec::<false>::kani_eq_capture(&self.char_eq);
        // SAFETY: This thin pointer is also the same size as usize, even when null.
        let capture_addr = unsafe { crate::intrinsics::transmute::<*const u8, usize>(capture_ptr) };
        kani_loop_window(self.haystack, left, right, entry, reverse, true)
            // SAFETY: The window check bounds left by the live haystack, including its end.
            && ptr == unsafe { crate::intrinsics::arith_offset(base, left as isize) }
            // SAFETY: The window check also bounds right by the live haystack.
            && end == unsafe { crate::intrinsics::arith_offset(base, right as isize) }
            && (&raw const self.char_indices as *const u8) == storage.0
            && self.kani_eq_storage::<false>() == storage.1
            && capture_addr == capture.0
            && capture_meta == capture.1
    }
}

#[cfg(kani)]
impl CharSearcher<'_> {
    fn kani_snapshot(&self) -> SearcherLoopEntry {
        SearcherLoopEntry {
            base: self.haystack.as_ptr(),
            len: self.haystack.len(),
            left: self.finger,
            right: self.finger_back,
            needle: Some((self.needle, self.utf8_size, self.utf8_encoded)),
        }
    }

    fn kani_same_input(&self, entry: SearcherLoopEntry) -> bool {
        let Some((needle, width, bytes)) = entry.needle else { return false };
        self.haystack.as_ptr() == entry.base
            && self.haystack.len() == entry.len
            && self.needle == needle
            && self.utf8_size == width
            && self.utf8_encoded[0] == bytes[0]
            && self.utf8_encoded[1] == bytes[1]
            && self.utf8_encoded[2] == bytes[2]
            && self.utf8_encoded[3] == bytes[3]
    }

    fn kani_encoding_valid(&self) -> bool {
        let mut expected = [0; 4];
        let bytes = self.needle.encode_utf8(&mut expected).as_bytes();
        self.utf8_size() == bytes.len()
            && (self.utf8_size() < 1 || self.utf8_encoded[0] == bytes[0])
            && (self.utf8_size() < 2 || self.utf8_encoded[1] == bytes[1])
            && (self.utf8_size() < 3 || self.utf8_encoded[2] == bytes[2])
            && (self.utf8_size() < 4 || self.utf8_encoded[3] == bytes[3])
    }

    fn kani_is_valid(&self) -> bool {
        self.kani_offsets_valid() && self.kani_encoding_valid()
    }

    fn kani_offsets_valid(&self) -> bool {
        self.haystack.len() <= isize::MAX as usize
            && kani_valid_window(self.haystack, self.finger, self.finger_back)
    }

    fn kani_local_utf8(&self, reverse: bool) -> bool {
        let Some(bytes) = self.haystack.as_bytes().get(self.finger..self.finger_back) else {
            return false;
        };
        if reverse {
            super::iter::kani_utf8_back(bytes)
        } else {
            super::iter::kani_utf8_front(bytes)
        }
    }

    fn kani_valid_step(
        &self,
        result: &SearchStep,
        left: usize,
        right: usize,
        reverse: bool,
    ) -> bool {
        if !kani_valid_window(self.haystack, self.finger, self.finger_back)
            || (reverse && self.finger != left)
            || (!reverse && self.finger_back != right)
        {
            return false;
        }
        match *result {
            SearchStep::Done => left == right && self.finger == left && self.finger_back == right,
            SearchStep::Match(a, b) | SearchStep::Reject(a, b) => {
                left <= a
                    && a < b
                    && b <= right
                    && b - a <= 4
                    && if reverse {
                        a == self.finger_back && b == right
                    } else {
                        a == left && b == self.finger
                    }
            }
        }
    }
}

unsafe impl<'a> Searcher<'a> for CharSearcher<'a> {
    #[inline]
    fn haystack(&self) -> &'a str {
        self.haystack
    }
    #[inline]
    #[cfg_attr(kani, kani::requires(self.kani_is_valid()))]
    #[cfg_attr(kani, kani::requires(self.kani_local_utf8(false)))]
    #[cfg_attr(kani, kani::modifies(&self.finger))]
    #[cfg_attr(kani, kani::ensures(|result|
        self.kani_same_input(old(self.kani_snapshot()))
            && self.kani_valid_step(result, old(self.finger), old(self.finger_back), false)
    ))]
    fn next(&mut self) -> SearchStep {
        let old_finger = self.finger;
        // SAFETY: 1-4 guarantee safety of `get_unchecked`
        // 1. `self.finger` and `self.finger_back` are kept on unicode boundaries
        //    (this is invariant)
        // 2. `self.finger >= 0` since it starts at 0 and only increases
        // 3. `self.finger < self.finger_back` because otherwise the char `iter`
        //    would return `SearchStep::Done`
        // 4. `self.finger` comes before the end of the haystack because `self.finger_back`
        //    starts at the end and only decreases
        let slice = unsafe { self.haystack.get_unchecked(old_finger..self.finger_back) };
        let mut iter = slice.chars();
        let old_len = iter.iter.len();
        if let Some(ch) = iter.next() {
            // add byte offset of current character
            // without re-encoding as utf-8
            self.finger += old_len - iter.iter.len();
            if ch == self.needle {
                SearchStep::Match(old_finger, self.finger)
            } else {
                SearchStep::Reject(old_finger, self.finger)
            }
        } else {
            SearchStep::Done
        }
    }
    #[inline]
    fn next_match(&mut self) -> Option<(usize, usize)> {
        #[cfg_attr(kani, kani::loop_invariant(
            self.kani_match_loop_invariant(
                on_entry(SearcherLoopSpec::kani_loop_entry(self, |s| s.haystack())),
                false,
                false,
            )
        ))]
        loop {
            // get the haystack after the last character found
            let bytes = self.haystack.as_bytes().get(self.finger..self.finger_back)?;
            // the last byte of the utf8 encoded needle
            // SAFETY: we have an invariant that `utf8_size < 5`
            let last_byte = unsafe { *self.utf8_encoded.get_unchecked(self.utf8_size() - 1) };
            if let Some(index) = memchr::memchr(last_byte, bytes) {
                // The new finger is the index of the byte we found,
                // plus one, since we memchr'd for the last byte of the character.
                //
                // Note that this doesn't always give us a finger on a UTF8 boundary.
                // If we *didn't* find our character
                // we may have indexed to the non-last byte of a 3-byte or 4-byte character.
                // We can't just skip to the next valid starting byte because a character like
                // ꁁ (U+A041 YI SYLLABLE PA), utf-8 `EA 81 81` will have us always find
                // the second byte when searching for the third.
                //
                // However, this is totally okay. While we have the invariant that
                // self.finger is on a UTF8 boundary, this invariant is not relied upon
                // within this method (it is relied upon in CharSearcher::next()).
                //
                // We only exit this method when we reach the end of the string, or if we
                // find something. When we find something the `finger` will be set
                // to a UTF8 boundary.
                self.finger += index + 1;
                if self.finger >= self.utf8_size() {
                    let found_char = self.finger - self.utf8_size();
                    if let Some(slice) = self.haystack.as_bytes().get(found_char..self.finger) {
                        if slice == &self.utf8_encoded[0..self.utf8_size()] {
                            return Some((found_char, self.finger));
                        }
                    }
                }
            } else {
                // found nothing, exit
                self.finger = self.finger_back;
                return None;
            }
        }
    }

    // let next_reject use the default implementation from the Searcher trait
}

unsafe impl<'a> ReverseSearcher<'a> for CharSearcher<'a> {
    #[inline]
    #[cfg_attr(kani, kani::requires(self.kani_is_valid()))]
    #[cfg_attr(kani, kani::requires(self.kani_local_utf8(true)))]
    #[cfg_attr(kani, kani::modifies(&self.finger_back))]
    #[cfg_attr(kani, kani::ensures(|result|
        self.kani_same_input(old(self.kani_snapshot()))
            && self.kani_valid_step(result, old(self.finger), old(self.finger_back), true)
    ))]
    fn next_back(&mut self) -> SearchStep {
        let old_finger = self.finger_back;
        // SAFETY: see the comment for next() above
        let slice = unsafe { self.haystack.get_unchecked(self.finger..old_finger) };
        let mut iter = slice.chars();
        let old_len = iter.iter.len();
        if let Some(ch) = iter.next_back() {
            // subtract byte offset of current character
            // without re-encoding as utf-8
            self.finger_back -= old_len - iter.iter.len();
            if ch == self.needle {
                SearchStep::Match(self.finger_back, old_finger)
            } else {
                SearchStep::Reject(self.finger_back, old_finger)
            }
        } else {
            SearchStep::Done
        }
    }
    #[inline]
    fn next_match_back(&mut self) -> Option<(usize, usize)> {
        let haystack = self.haystack.as_bytes();
        #[cfg_attr(kani, kani::loop_invariant(
            self.kani_match_loop_invariant(
                on_entry(SearcherLoopSpec::kani_loop_entry(self, |s| s.haystack())),
                true,
                false,
            )
        ))]
        loop {
            // get the haystack up to but not including the last character searched
            let bytes = haystack.get(self.finger..self.finger_back)?;
            // the last byte of the utf8 encoded needle
            // SAFETY: we have an invariant that `utf8_size < 5`
            let last_byte = unsafe { *self.utf8_encoded.get_unchecked(self.utf8_size() - 1) };
            if let Some(index) = memchr::memrchr(last_byte, bytes) {
                // we searched a slice that was offset by self.finger,
                // add self.finger to recoup the original index
                let index = self.finger + index;
                // memrchr will return the index of the byte we wish to
                // find. In case of an ASCII character, this is indeed
                // were we wish our new finger to be ("after" the found
                // char in the paradigm of reverse iteration). For
                // multibyte chars we need to skip down by the number of more
                // bytes they have than ASCII
                let shift = self.utf8_size() - 1;
                if index >= shift {
                    let found_char = index - shift;
                    if let Some(slice) = haystack.get(found_char..(found_char + self.utf8_size())) {
                        if slice == &self.utf8_encoded[0..self.utf8_size()] {
                            // move finger to before the character found (i.e., at its start index)
                            self.finger_back = found_char;
                            return Some((self.finger_back, self.finger_back + self.utf8_size()));
                        }
                    }
                }
                // We can't use finger_back = index - size + 1 here. If we found the last char
                // of a different-sized character (or the middle byte of a different character)
                // we need to bump the finger_back down to `index`. This similarly makes
                // `finger_back` have the potential to no longer be on a boundary,
                // but this is OK since we only exit this function on a boundary
                // or when the haystack has been searched completely.
                //
                // Unlike next_match this does not
                // have the problem of repeated bytes in utf-8 because
                // we're searching for the last byte, and we can only have
                // found the last byte when searching in reverse.
                self.finger_back = index;
            } else {
                self.finger_back = self.finger;
                // found nothing, exit
                return None;
            }
        }
    }

    // let next_reject_back use the default implementation from the Searcher trait
}

impl<'a> DoubleEndedSearcher<'a> for CharSearcher<'a> {}

/// Searches for chars that are equal to a given [`char`].
///
/// # Examples
///
/// ```
/// assert_eq!("Hello world".find('o'), Some(4));
/// ```
unsafe impl Pattern for char {
    type Searcher<'a> = CharSearcher<'a>;

    #[inline]
    fn into_searcher<'a>(self, haystack: &'a str) -> Self::Searcher<'a> {
        let mut utf8_encoded = [0; char::MAX_LEN_UTF8];
        let utf8_size = self
            .encode_utf8(&mut utf8_encoded)
            .len()
            .try_into()
            .expect("char len should be less than 255");

        CharSearcher {
            haystack,
            finger: 0,
            finger_back: haystack.len(),
            needle: self,
            utf8_size,
            utf8_encoded,
        }
    }

    #[inline]
    fn is_contained_in(self, haystack: &str) -> bool {
        if (self as u32) < 128 {
            haystack.as_bytes().contains(&(self as u8))
        } else {
            let mut buffer = [0u8; 4];
            self.encode_utf8(&mut buffer).is_contained_in(haystack)
        }
    }

    #[inline]
    fn is_prefix_of(self, haystack: &str) -> bool {
        self.encode_utf8(&mut [0u8; 4]).is_prefix_of(haystack)
    }

    #[inline]
    fn strip_prefix_of(self, haystack: &str) -> Option<&str> {
        self.encode_utf8(&mut [0u8; 4]).strip_prefix_of(haystack)
    }

    #[inline]
    fn is_suffix_of<'a>(self, haystack: &'a str) -> bool
    where
        Self::Searcher<'a>: ReverseSearcher<'a>,
    {
        self.encode_utf8(&mut [0u8; 4]).is_suffix_of(haystack)
    }

    #[inline]
    fn strip_suffix_of<'a>(self, haystack: &'a str) -> Option<&'a str>
    where
        Self::Searcher<'a>: ReverseSearcher<'a>,
    {
        self.encode_utf8(&mut [0u8; 4]).strip_suffix_of(haystack)
    }

    #[inline]
    fn as_utf8_pattern(&self) -> Option<Utf8Pattern<'_>> {
        Some(Utf8Pattern::CharPattern(*self))
    }
}

/////////////////////////////////////////////////////////////////////////////
// Impl for a MultiCharEq wrapper
/////////////////////////////////////////////////////////////////////////////

#[doc(hidden)]
trait MultiCharEq {
    fn matches(&mut self, c: char) -> bool;
}

impl<F> MultiCharEq for F
where
    F: FnMut(char) -> bool,
{
    #[inline]
    fn matches(&mut self, c: char) -> bool {
        (*self)(c)
    }
}

impl<const N: usize> MultiCharEq for [char; N] {
    #[inline]
    fn matches(&mut self, c: char) -> bool {
        self.contains(&c)
    }
}

impl<const N: usize> MultiCharEq for &[char; N] {
    #[inline]
    fn matches(&mut self, c: char) -> bool {
        self.contains(&c)
    }
}

impl MultiCharEq for &[char] {
    #[inline]
    fn matches(&mut self, c: char) -> bool {
        self.contains(&c)
    }
}

struct MultiCharEqPattern<C: MultiCharEq>(C);

#[derive(Clone, Debug)]
struct MultiCharEqSearcher<'a, C: MultiCharEq> {
    char_eq: C,
    haystack: &'a str,
    char_indices: super::CharIndices<'a>,
}

unsafe impl<C: MultiCharEq> Pattern for MultiCharEqPattern<C> {
    type Searcher<'a> = MultiCharEqSearcher<'a, C>;

    #[inline]
    fn into_searcher(self, haystack: &str) -> MultiCharEqSearcher<'_, C> {
        MultiCharEqSearcher { haystack, char_eq: self.0, char_indices: haystack.char_indices() }
    }
}

unsafe impl<'a, C: MultiCharEq> Searcher<'a> for MultiCharEqSearcher<'a, C> {
    #[inline]
    fn haystack(&self) -> &'a str {
        self.haystack
    }

    #[inline]
    fn next(&mut self) -> SearchStep {
        let s = &mut self.char_indices;
        // Compare lengths of the internal byte slice iterator
        // to find length of current char
        let pre_len = s.iter.iter.len();
        if let Some((i, c)) = s.next() {
            let len = s.iter.iter.len();
            let char_len = pre_len - len;
            if self.char_eq.matches(c) {
                return SearchStep::Match(i, i + char_len);
            } else {
                return SearchStep::Reject(i, i + char_len);
            }
        }
        SearchStep::Done
    }
}

unsafe impl<'a, C: MultiCharEq> ReverseSearcher<'a> for MultiCharEqSearcher<'a, C> {
    #[inline]
    fn next_back(&mut self) -> SearchStep {
        let s = &mut self.char_indices;
        // Compare lengths of the internal byte slice iterator
        // to find length of current char
        let pre_len = s.iter.iter.len();
        if let Some((i, c)) = s.next_back() {
            let len = s.iter.iter.len();
            let char_len = pre_len - len;
            if self.char_eq.matches(c) {
                return SearchStep::Match(i, i + char_len);
            } else {
                return SearchStep::Reject(i, i + char_len);
            }
        }
        SearchStep::Done
    }
}

impl<'a, C: MultiCharEq> DoubleEndedSearcher<'a> for MultiCharEqSearcher<'a, C> {}

/////////////////////////////////////////////////////////////////////////////

macro_rules! pattern_methods {
    ($a:lifetime, $t:ty, $pmap:expr, $smap:expr) => {
        type Searcher<$a> = $t;

        #[inline]
        fn into_searcher<$a>(self, haystack: &$a str) -> $t {
            ($smap)(($pmap)(self).into_searcher(haystack))
        }

        #[inline]
        fn is_contained_in<$a>(self, haystack: &$a str) -> bool {
            ($pmap)(self).is_contained_in(haystack)
        }

        #[inline]
        fn is_prefix_of<$a>(self, haystack: &$a str) -> bool {
            ($pmap)(self).is_prefix_of(haystack)
        }

        #[inline]
        fn strip_prefix_of<$a>(self, haystack: &$a str) -> Option<&$a str> {
            ($pmap)(self).strip_prefix_of(haystack)
        }

        #[inline]
        fn is_suffix_of<$a>(self, haystack: &$a str) -> bool
        where
            $t: ReverseSearcher<$a>,
        {
            ($pmap)(self).is_suffix_of(haystack)
        }

        #[inline]
        fn strip_suffix_of<$a>(self, haystack: &$a str) -> Option<&$a str>
        where
            $t: ReverseSearcher<$a>,
        {
            ($pmap)(self).strip_suffix_of(haystack)
        }
    };
}

macro_rules! searcher_methods {
    (forward) => {
        #[inline]
        fn haystack(&self) -> &'a str {
            self.0.haystack()
        }
        #[inline]
        fn next(&mut self) -> SearchStep {
            self.0.next()
        }
        #[inline]
        fn next_match(&mut self) -> Option<(usize, usize)> {
            self.0.next_match()
        }
        #[inline]
        fn next_reject(&mut self) -> Option<(usize, usize)> {
            self.0.next_reject()
        }
    };
    (reverse) => {
        #[inline]
        fn next_back(&mut self) -> SearchStep {
            self.0.next_back()
        }
        #[inline]
        fn next_match_back(&mut self) -> Option<(usize, usize)> {
            self.0.next_match_back()
        }
        #[inline]
        fn next_reject_back(&mut self) -> Option<(usize, usize)> {
            self.0.next_reject_back()
        }
    };
}

/// Associated type for `<[char; N] as Pattern>::Searcher<'a>`.
#[derive(Clone, Debug)]
pub struct CharArraySearcher<'a, const N: usize>(
    <MultiCharEqPattern<[char; N]> as Pattern>::Searcher<'a>,
);

/// Associated type for `<&[char; N] as Pattern>::Searcher<'a>`.
#[derive(Clone, Debug)]
pub struct CharArrayRefSearcher<'a, 'b, const N: usize>(
    <MultiCharEqPattern<&'b [char; N]> as Pattern>::Searcher<'a>,
);

/// Searches for chars that are equal to any of the [`char`]s in the array.
///
/// # Examples
///
/// ```
/// assert_eq!("Hello world".find(['o', 'l']), Some(2));
/// assert_eq!("Hello world".find(['h', 'w']), Some(6));
/// ```
unsafe impl<const N: usize> Pattern for [char; N] {
    pattern_methods!('a, CharArraySearcher<'a, N>, MultiCharEqPattern, CharArraySearcher);
}

unsafe impl<'a, const N: usize> Searcher<'a> for CharArraySearcher<'a, N> {
    searcher_methods!(forward);
}

unsafe impl<'a, const N: usize> ReverseSearcher<'a> for CharArraySearcher<'a, N> {
    searcher_methods!(reverse);
}

impl<'a, const N: usize> DoubleEndedSearcher<'a> for CharArraySearcher<'a, N> {}

/// Searches for chars that are equal to any of the [`char`]s in the array.
///
/// # Examples
///
/// ```
/// assert_eq!("Hello world".find(&['o', 'l']), Some(2));
/// assert_eq!("Hello world".find(&['h', 'w']), Some(6));
/// ```
unsafe impl<'b, const N: usize> Pattern for &'b [char; N] {
    pattern_methods!('a, CharArrayRefSearcher<'a, 'b, N>, MultiCharEqPattern, CharArrayRefSearcher);
}

unsafe impl<'a, 'b, const N: usize> Searcher<'a> for CharArrayRefSearcher<'a, 'b, N> {
    searcher_methods!(forward);
}

unsafe impl<'a, 'b, const N: usize> ReverseSearcher<'a> for CharArrayRefSearcher<'a, 'b, N> {
    searcher_methods!(reverse);
}

impl<'a, 'b, const N: usize> DoubleEndedSearcher<'a> for CharArrayRefSearcher<'a, 'b, N> {}

/////////////////////////////////////////////////////////////////////////////
// Impl for &[char]
/////////////////////////////////////////////////////////////////////////////

// Todo: Change / Remove due to ambiguity in meaning.

/// Associated type for `<&[char] as Pattern>::Searcher<'a>`.
#[derive(Clone, Debug)]
pub struct CharSliceSearcher<'a, 'b>(<MultiCharEqPattern<&'b [char]> as Pattern>::Searcher<'a>);

unsafe impl<'a, 'b> Searcher<'a> for CharSliceSearcher<'a, 'b> {
    searcher_methods!(forward);
}

unsafe impl<'a, 'b> ReverseSearcher<'a> for CharSliceSearcher<'a, 'b> {
    searcher_methods!(reverse);
}

impl<'a, 'b> DoubleEndedSearcher<'a> for CharSliceSearcher<'a, 'b> {}

/// Searches for chars that are equal to any of the [`char`]s in the slice.
///
/// # Examples
///
/// ```
/// assert_eq!("Hello world".find(&['o', 'l'][..]), Some(2));
/// assert_eq!("Hello world".find(&['h', 'w'][..]), Some(6));
/// ```
unsafe impl<'b> Pattern for &'b [char] {
    pattern_methods!('a, CharSliceSearcher<'a, 'b>, MultiCharEqPattern, CharSliceSearcher);
}

/////////////////////////////////////////////////////////////////////////////
// Impl for F: FnMut(char) -> bool
/////////////////////////////////////////////////////////////////////////////

/// Associated type for `<F as Pattern>::Searcher<'a>`.
#[derive(Clone)]
pub struct CharPredicateSearcher<'a, F>(<MultiCharEqPattern<F> as Pattern>::Searcher<'a>)
where
    F: FnMut(char) -> bool;

impl<F> fmt::Debug for CharPredicateSearcher<'_, F>
where
    F: FnMut(char) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CharPredicateSearcher")
            .field("haystack", &self.0.haystack)
            .field("char_indices", &self.0.char_indices)
            .finish()
    }
}
unsafe impl<'a, F> Searcher<'a> for CharPredicateSearcher<'a, F>
where
    F: FnMut(char) -> bool,
{
    searcher_methods!(forward);
}

unsafe impl<'a, F> ReverseSearcher<'a> for CharPredicateSearcher<'a, F>
where
    F: FnMut(char) -> bool,
{
    searcher_methods!(reverse);
}

impl<'a, F> DoubleEndedSearcher<'a> for CharPredicateSearcher<'a, F> where F: FnMut(char) -> bool {}

/// Searches for [`char`]s that match the given predicate.
///
/// # Examples
///
/// ```
/// assert_eq!("Hello world".find(char::is_uppercase), Some(0));
/// assert_eq!("Hello world".find(|c| "aeiou".contains(c)), Some(1));
/// ```
unsafe impl<F> Pattern for F
where
    F: FnMut(char) -> bool,
{
    pattern_methods!('a, CharPredicateSearcher<'a, F>, MultiCharEqPattern, CharPredicateSearcher);
}

/////////////////////////////////////////////////////////////////////////////
// Impl for &&str
/////////////////////////////////////////////////////////////////////////////

/// Delegates to the `&str` impl.
unsafe impl<'b, 'c> Pattern for &'c &'b str {
    pattern_methods!('a, StrSearcher<'a, 'b>, |&s| s, |s| s);
}

/////////////////////////////////////////////////////////////////////////////
// Impl for &str
/////////////////////////////////////////////////////////////////////////////

/// Non-allocating substring search.
///
/// Will handle the pattern `""` as returning empty matches at each character
/// boundary.
///
/// # Examples
///
/// ```
/// assert_eq!("Hello world".find("world"), Some(6));
/// ```
unsafe impl<'b> Pattern for &'b str {
    type Searcher<'a> = StrSearcher<'a, 'b>;

    #[inline]
    fn into_searcher(self, haystack: &str) -> StrSearcher<'_, 'b> {
        StrSearcher::new(haystack, self)
    }

    /// Checks whether the pattern matches at the front of the haystack.
    #[inline]
    fn is_prefix_of(self, haystack: &str) -> bool {
        haystack.as_bytes().starts_with(self.as_bytes())
    }

    /// Checks whether the pattern matches anywhere in the haystack
    #[inline]
    fn is_contained_in(self, haystack: &str) -> bool {
        if self.is_empty() {
            return true;
        }

        match self.len().cmp(&haystack.len()) {
            Ordering::Less => {
                if self.len() == 1 {
                    return haystack.as_bytes().contains(&self.as_bytes()[0]);
                }

                #[cfg(any(
                    all(target_arch = "x86_64", target_feature = "sse2"),
                    all(target_arch = "loongarch64", target_feature = "lsx"),
                    all(target_arch = "aarch64", target_feature = "neon")
                ))]
                if self.len() <= 32 {
                    if let Some(result) = simd_contains(self, haystack) {
                        return result;
                    }
                }

                self.into_searcher(haystack).next_match().is_some()
            }
            _ => self == haystack,
        }
    }

    /// Removes the pattern from the front of haystack, if it matches.
    #[inline]
    fn strip_prefix_of(self, haystack: &str) -> Option<&str> {
        if self.is_prefix_of(haystack) {
            // SAFETY: prefix was just verified to exist.
            unsafe { Some(haystack.get_unchecked(self.len()..)) }
        } else {
            None
        }
    }

    /// Checks whether the pattern matches at the back of the haystack.
    #[inline]
    fn is_suffix_of<'a>(self, haystack: &'a str) -> bool
    where
        Self::Searcher<'a>: ReverseSearcher<'a>,
    {
        haystack.as_bytes().ends_with(self.as_bytes())
    }

    /// Removes the pattern from the back of haystack, if it matches.
    #[inline]
    fn strip_suffix_of<'a>(self, haystack: &'a str) -> Option<&'a str>
    where
        Self::Searcher<'a>: ReverseSearcher<'a>,
    {
        if self.is_suffix_of(haystack) {
            let i = haystack.len() - self.len();
            // SAFETY: suffix was just verified to exist.
            unsafe { Some(haystack.get_unchecked(..i)) }
        } else {
            None
        }
    }

    #[inline]
    fn as_utf8_pattern(&self) -> Option<Utf8Pattern<'_>> {
        Some(Utf8Pattern::StringPattern(self))
    }
}

/////////////////////////////////////////////////////////////////////////////
// Two Way substring searcher
/////////////////////////////////////////////////////////////////////////////

#[derive(Clone, Debug)]
/// Associated type for `<&str as Pattern>::Searcher<'a>`.
pub struct StrSearcher<'a, 'b> {
    haystack: &'a str,
    needle: &'b str,

    searcher: StrSearcherImpl,
}

#[derive(Clone, Debug)]
enum StrSearcherImpl {
    Empty(EmptyNeedle),
    Byte(ByteNeedle),
    TwoWay(TwoWaySearcher),
}

#[derive(Clone, Debug)]
struct EmptyNeedle {
    position: usize,
    end: usize,
    is_match_fw: bool,
    is_match_bw: bool,
    // Needed in case of an empty haystack, see #85462
    is_finished: bool,
}

/// Fast searcher for a single-byte needle using `memchr`/`memrchr`.
#[derive(Clone, Debug)]
struct ByteNeedle {
    b: u8,
    /// Forward cursor: `haystack[..position]` has already been reported.
    position: usize,
    /// Backward cursor: `haystack[end..]` has already been reported.
    end: usize,
}

impl<'a, 'b> StrSearcher<'a, 'b> {
    fn new(haystack: &'a str, needle: &'b str) -> StrSearcher<'a, 'b> {
        if needle.is_empty() {
            StrSearcher {
                haystack,
                needle,
                searcher: StrSearcherImpl::Empty(EmptyNeedle {
                    position: 0,
                    end: haystack.len(),
                    is_match_fw: true,
                    is_match_bw: true,
                    is_finished: false,
                }),
            }
        } else if let &[b] = needle.as_bytes() {
            StrSearcher {
                haystack,
                needle,
                searcher: StrSearcherImpl::Byte(ByteNeedle { b, position: 0, end: haystack.len() }),
            }
        } else {
            StrSearcher {
                haystack,
                needle,
                searcher: StrSearcherImpl::TwoWay(TwoWaySearcher::new(
                    needle.as_bytes(),
                    haystack.len(),
                )),
            }
        }
    }
}

unsafe impl<'a, 'b> Searcher<'a> for StrSearcher<'a, 'b> {
    #[inline]
    fn haystack(&self) -> &'a str {
        self.haystack
    }

    #[inline]
    fn next(&mut self) -> SearchStep {
        match self.searcher {
            StrSearcherImpl::Empty(ref mut searcher) => {
                if searcher.is_finished {
                    return SearchStep::Done;
                }
                // empty needle rejects every char and matches every empty string between them
                let is_match = searcher.is_match_fw;
                searcher.is_match_fw = !searcher.is_match_fw;
                let pos = searcher.position;
                match self.haystack[pos..].chars().next() {
                    _ if is_match => SearchStep::Match(pos, pos),
                    None => {
                        searcher.is_finished = true;
                        SearchStep::Done
                    }
                    Some(ch) => {
                        searcher.position += ch.len_utf8();
                        SearchStep::Reject(pos, searcher.position)
                    }
                }
            }
            StrSearcherImpl::Byte(ref mut searcher) => {
                let bytes = self.haystack.as_bytes();
                let pos = searcher.position;
                if pos >= bytes.len() {
                    return SearchStep::Done;
                }
                if bytes[pos] == searcher.b {
                    searcher.position = pos + 1;
                    SearchStep::Match(pos, pos + 1)
                } else {
                    // `pos` is always on a char boundary, so this rejects
                    // exactly the char starting at `pos`.
                    let end = self.haystack.ceil_char_boundary(pos + 1);
                    searcher.position = end;
                    SearchStep::Reject(pos, end)
                }
            }
            StrSearcherImpl::TwoWay(ref mut searcher) => {
                // TwoWaySearcher produces valid *Match* indices that split at char boundaries
                // as long as it does correct matching and that haystack and needle are
                // valid UTF-8
                // *Rejects* from the algorithm can fall on any indices, but we will walk them
                // manually to the next character boundary, so that they are utf-8 safe.
                if searcher.position == self.haystack.len() {
                    return SearchStep::Done;
                }
                let is_long = searcher.memory == usize::MAX;
                match searcher.next::<RejectAndMatch>(
                    self.haystack.as_bytes(),
                    self.needle.as_bytes(),
                    is_long,
                ) {
                    SearchStep::Reject(a, b) => {
                        // skip to next char boundary
                        let b = self.haystack.ceil_char_boundary(b);
                        searcher.position = cmp::max(b, searcher.position);
                        SearchStep::Reject(a, b)
                    }
                    otherwise => otherwise,
                }
            }
        }
    }

    #[inline]
    fn next_match(&mut self) -> Option<(usize, usize)> {
        match self.searcher {
            StrSearcherImpl::Empty(..) => loop {
                match self.next() {
                    SearchStep::Match(a, b) => return Some((a, b)),
                    SearchStep::Done => return None,
                    SearchStep::Reject(..) => {}
                }
            },
            StrSearcherImpl::Byte(ref mut searcher) => {
                let bytes = self.haystack.as_bytes();
                if searcher.position >= bytes.len() {
                    return None;
                }
                match memchr::memchr(searcher.b, &bytes[searcher.position..]) {
                    Some(i) => {
                        let pos = searcher.position + i;
                        searcher.position = pos + 1;
                        Some((pos, pos + 1))
                    }
                    None => {
                        searcher.position = bytes.len();
                        None
                    }
                }
            }
            StrSearcherImpl::TwoWay(ref mut searcher) => {
                let is_long = searcher.memory == usize::MAX;
                // write out `true` and `false` cases to encourage the compiler
                // to specialize the two cases separately.
                if is_long {
                    searcher.next::<MatchOnly>(
                        self.haystack.as_bytes(),
                        self.needle.as_bytes(),
                        true,
                    )
                } else {
                    searcher.next::<MatchOnly>(
                        self.haystack.as_bytes(),
                        self.needle.as_bytes(),
                        false,
                    )
                }
            }
        }
    }
}

unsafe impl<'a, 'b> ReverseSearcher<'a> for StrSearcher<'a, 'b> {
    #[inline]
    fn next_back(&mut self) -> SearchStep {
        match self.searcher {
            StrSearcherImpl::Empty(ref mut searcher) => {
                if searcher.is_finished {
                    return SearchStep::Done;
                }
                let is_match = searcher.is_match_bw;
                searcher.is_match_bw = !searcher.is_match_bw;
                let end = searcher.end;
                match self.haystack[..end].chars().next_back() {
                    _ if is_match => SearchStep::Match(end, end),
                    None => {
                        searcher.is_finished = true;
                        SearchStep::Done
                    }
                    Some(ch) => {
                        searcher.end -= ch.len_utf8();
                        SearchStep::Reject(searcher.end, end)
                    }
                }
            }
            StrSearcherImpl::Byte(ref mut searcher) => {
                let end = searcher.end;
                if end == 0 {
                    return SearchStep::Done;
                }
                let bytes = self.haystack.as_bytes();
                if bytes[end - 1] == searcher.b {
                    searcher.end = end - 1;
                    SearchStep::Match(end - 1, end)
                } else {
                    let start = self.haystack.floor_char_boundary(end - 1);
                    searcher.end = start;
                    SearchStep::Reject(start, end)
                }
            }
            StrSearcherImpl::TwoWay(ref mut searcher) => {
                if searcher.end == 0 {
                    return SearchStep::Done;
                }
                let is_long = searcher.memory == usize::MAX;
                match searcher.next_back::<RejectAndMatch>(
                    self.haystack.as_bytes(),
                    self.needle.as_bytes(),
                    is_long,
                ) {
                    SearchStep::Reject(a, b) => {
                        // skip to previous char boundary
                        let a = self.haystack.floor_char_boundary(a);
                        searcher.end = cmp::min(a, searcher.end);
                        SearchStep::Reject(a, b)
                    }
                    otherwise => otherwise,
                }
            }
        }
    }

    #[inline]
    fn next_match_back(&mut self) -> Option<(usize, usize)> {
        match self.searcher {
            StrSearcherImpl::Empty(..) => loop {
                match self.next_back() {
                    SearchStep::Match(a, b) => return Some((a, b)),
                    SearchStep::Done => return None,
                    SearchStep::Reject(..) => {}
                }
            },
            StrSearcherImpl::Byte(ref mut searcher) => {
                if searcher.end == 0 {
                    return None;
                }
                let bytes = self.haystack.as_bytes();
                match memchr::memrchr(searcher.b, &bytes[..searcher.end]) {
                    Some(i) => {
                        searcher.end = i;
                        Some((i, i + 1))
                    }
                    None => {
                        searcher.end = 0;
                        None
                    }
                }
            }
            StrSearcherImpl::TwoWay(ref mut searcher) => {
                let is_long = searcher.memory == usize::MAX;
                // write out `true` and `false`, like `next_match`
                if is_long {
                    searcher.next_back::<MatchOnly>(
                        self.haystack.as_bytes(),
                        self.needle.as_bytes(),
                        true,
                    )
                } else {
                    searcher.next_back::<MatchOnly>(
                        self.haystack.as_bytes(),
                        self.needle.as_bytes(),
                        false,
                    )
                }
            }
        }
    }
}

/// The internal state of the two-way substring search algorithm.
#[derive(Clone, Debug)]
struct TwoWaySearcher {
    // constants
    /// critical factorization index
    crit_pos: usize,
    /// critical factorization index for reversed needle
    crit_pos_back: usize,
    period: usize,
    /// `byteset` is an extension (not part of the two way algorithm);
    /// it's a 64-bit "fingerprint" where each set bit `j` corresponds
    /// to a (byte & 63) == j present in the needle.
    byteset: u64,

    // variables
    position: usize,
    end: usize,
    /// index into needle before which we have already matched
    memory: usize,
    /// index into needle after which we have already matched
    memory_back: usize,
}

/*
    This is the Two-Way search algorithm, which was introduced in the paper:
    Crochemore, M., Perrin, D., 1991, Two-way string-matching, Journal of the ACM 38(3):651-675.

    Here's some background information.

    A *word* is a string of symbols. The *length* of a word should be a familiar
    notion, and here we denote it for any word x by |x|.
    (We also allow for the possibility of the *empty word*, a word of length zero).

    If x is any non-empty word, then an integer p with 0 < p <= |x| is said to be a
    *period* for x iff for all i with 0 <= i <= |x| - p - 1, we have x[i] == x[i+p].
    For example, both 1 and 2 are periods for the string "aa". As another example,
    the only period of the string "abcd" is 4.

    We denote by period(x) the *smallest* period of x (provided that x is non-empty).
    This is always well-defined since every non-empty word x has at least one period,
    |x|. We sometimes call this *the period* of x.

    If u, v and x are words such that x = uv, where uv is the concatenation of u and
    v, then we say that (u, v) is a *factorization* of x.

    Let (u, v) be a factorization for a word x. Then if w is a non-empty word such
    that both of the following hold

      - either w is a suffix of u or u is a suffix of w
      - either w is a prefix of v or v is a prefix of w

    then w is said to be a *repetition* for the factorization (u, v).

    Just to unpack this, there are four possibilities here. Let w = "abc". Then we
    might have:

      - w is a suffix of u and w is a prefix of v. ex: ("lolabc", "abcde")
      - w is a suffix of u and v is a prefix of w. ex: ("lolabc", "ab")
      - u is a suffix of w and w is a prefix of v. ex: ("bc", "abchi")
      - u is a suffix of w and v is a prefix of w. ex: ("bc", "a")

    Note that the word vu is a repetition for any factorization (u,v) of x = uv,
    so every factorization has at least one repetition.

    If x is a string and (u, v) is a factorization for x, then a *local period* for
    (u, v) is an integer r such that there is some word w such that |w| = r and w is
    a repetition for (u, v).

    We denote by local_period(u, v) the smallest local period of (u, v). We sometimes
    call this *the local period* of (u, v). Provided that x = uv is non-empty, this
    is well-defined (because each non-empty word has at least one factorization, as
    noted above).

    It can be proven that the following is an equivalent definition of a local period
    for a factorization (u, v): any positive integer r such that x[i] == x[i+r] for
    all i such that |u| - r <= i <= |u| - 1 and such that both x[i] and x[i+r] are
    defined. (i.e., i > 0 and i + r < |x|).

    Using the above reformulation, it is easy to prove that

        1 <= local_period(u, v) <= period(uv)

    A factorization (u, v) of x such that local_period(u,v) = period(x) is called a
    *critical factorization*.

    The algorithm hinges on the following theorem, which is stated without proof:

    **Critical Factorization Theorem** Any word x has at least one critical
    factorization (u, v) such that |u| < period(x).

    The purpose of maximal_suffix is to find such a critical factorization.

    If the period is short, compute another factorization x = u' v' to use
    for reverse search, chosen instead so that |v'| < period(x).

*/
impl TwoWaySearcher {
    fn new(needle: &[u8], end: usize) -> TwoWaySearcher {
        let (crit_pos_false, period_false) = TwoWaySearcher::maximal_suffix(needle, false);
        let (crit_pos_true, period_true) = TwoWaySearcher::maximal_suffix(needle, true);

        let (crit_pos, period) = if crit_pos_false > crit_pos_true {
            (crit_pos_false, period_false)
        } else {
            (crit_pos_true, period_true)
        };

        // A particularly readable explanation of what's going on here can be found
        // in Crochemore and Rytter's book "Text Algorithms", ch 13. Specifically
        // see the code for "Algorithm CP" on p. 323.
        //
        // What's going on is we have some critical factorization (u, v) of the
        // needle, and we want to determine whether u is a suffix of
        // &v[..period]. If it is, we use "Algorithm CP1". Otherwise we use
        // "Algorithm CP2", which is optimized for when the period of the needle
        // is large.
        if needle[..crit_pos] == needle[period..period + crit_pos] {
            // short period case -- the period is exact
            // compute a separate critical factorization for the reversed needle
            // x = u' v' where |v'| < period(x).
            //
            // This is sped up by the period being known already.
            // Note that a case like x = "acba" may be factored exactly forwards
            // (crit_pos = 1, period = 3) while being factored with approximate
            // period in reverse (crit_pos = 2, period = 2). We use the given
            // reverse factorization but keep the exact period.
            let crit_pos_back = needle.len()
                - cmp::max(
                    TwoWaySearcher::reverse_maximal_suffix(needle, period, false),
                    TwoWaySearcher::reverse_maximal_suffix(needle, period, true),
                );

            TwoWaySearcher {
                crit_pos,
                crit_pos_back,
                period,
                byteset: Self::byteset_create(&needle[..period]),

                position: 0,
                end,
                memory: 0,
                memory_back: needle.len(),
            }
        } else {
            // long period case -- we have an approximation to the actual period,
            // and don't use memorization.
            //
            // Approximate the period by lower bound max(|u|, |v|) + 1.
            // The critical factorization is efficient to use for both forward and
            // reverse search.

            TwoWaySearcher {
                crit_pos,
                crit_pos_back: crit_pos,
                period: cmp::max(crit_pos, needle.len() - crit_pos) + 1,
                byteset: Self::byteset_create(needle),

                position: 0,
                end,
                memory: usize::MAX, // Dummy value to signify that the period is long
                memory_back: usize::MAX,
            }
        }
    }

    #[inline]
    fn byteset_create(bytes: &[u8]) -> u64 {
        bytes.iter().fold(0, |a, &b| (1 << (b & 0x3f)) | a)
    }

    #[inline]
    fn byteset_contains(&self, byte: u8) -> bool {
        (self.byteset >> ((byte & 0x3f) as usize)) & 1 != 0
    }

    // One of the main ideas of Two-Way is that we factorize the needle into
    // two halves, (u, v), and begin trying to find v in the haystack by scanning
    // left to right. If v matches, we try to match u by scanning right to left.
    // How far we can jump when we encounter a mismatch is all based on the fact
    // that (u, v) is a critical factorization for the needle.
    #[inline]
    fn next<S>(&mut self, haystack: &[u8], needle: &[u8], long_period: bool) -> S::Output
    where
        S: TwoWayStrategy,
    {
        // `next()` uses `self.position` as its cursor
        let old_pos = self.position;
        let needle_last = needle.len() - 1;
        'search: loop {
            // Check that we have room to search in
            // position + needle_last can not overflow if we assume slices
            // are bounded by isize's range.
            let tail_byte = match haystack.get(self.position + needle_last) {
                Some(&b) => b,
                None => {
                    self.position = haystack.len();
                    return S::rejecting(old_pos, self.position);
                }
            };

            if S::use_early_reject() && old_pos != self.position {
                return S::rejecting(old_pos, self.position);
            }

            // Quickly skip by large portions unrelated to our substring
            if !self.byteset_contains(tail_byte) {
                self.position += needle.len();
                if !long_period {
                    self.memory = 0;
                }
                continue 'search;
            }

            // See if the right part of the needle matches
            let start =
                if long_period { self.crit_pos } else { cmp::max(self.crit_pos, self.memory) };
            for i in start..needle.len() {
                // SAFETY: on every iteration of `'search`, the `haystack.get(self.position + needle_last)`
                // check returned `Some`, so `self.position + needle_last < haystack.len()`.
                // Since `i < needle.len()` implies `i <= needle_last`, we have
                // `self.position + i < haystack.len()`.
                // Every path that mutates `self.position` below either returns or re-enters `'search`,
                // which re-runs the check before reaching the loop again.
                if needle[i] != unsafe { *haystack.get_unchecked(self.position + i) } {
                    self.position += i - self.crit_pos + 1;
                    if !long_period {
                        self.memory = 0;
                    }
                    continue 'search;
                }
            }

            // See if the left part of the needle matches
            let start = if long_period { 0 } else { self.memory };
            for i in (start..self.crit_pos).rev() {
                // SAFETY: on every iteration of `'search`, the `haystack.get(self.position + needle_last)`
                // check returned `Some`, so `self.position + needle_last < haystack.len()`.
                // Since `i < self.crit_pos <= needle.len()`, we have `i <= needle_last`, and thus
                // `self.position + i <= self.position + needle_last < haystack.len()`.
                // Every path that mutates `self.position` below either returns or re-enters `'search`,
                // which re-runs the check before reaching the loop again.
                if needle[i] != unsafe { *haystack.get_unchecked(self.position + i) } {
                    self.position += self.period;
                    if !long_period {
                        self.memory = needle.len() - self.period;
                    }
                    continue 'search;
                }
            }

            // We have found a match!
            let match_pos = self.position;

            // Note: add self.period instead of needle.len() to have overlapping matches
            self.position += needle.len();
            if !long_period {
                self.memory = 0; // set to needle.len() - self.period for overlapping matches
            }

            return S::matching(match_pos, match_pos + needle.len());
        }
    }

    // Follows the ideas in `next()`.
    //
    // The definitions are symmetrical, with period(x) = period(reverse(x))
    // and local_period(u, v) = local_period(reverse(v), reverse(u)), so if (u, v)
    // is a critical factorization, so is (reverse(v), reverse(u)).
    //
    // For the reverse case we have computed a critical factorization x = u' v'
    // (field `crit_pos_back`). We need |u| < period(x) for the forward case and
    // thus |v'| < period(x) for the reverse.
    //
    // To search in reverse through the haystack, we search forward through
    // a reversed haystack with a reversed needle, matching first u' and then v'.
    #[inline]
    fn next_back<S>(&mut self, haystack: &[u8], needle: &[u8], long_period: bool) -> S::Output
    where
        S: TwoWayStrategy,
    {
        // `next_back()` uses `self.end` as its cursor -- so that `next()` and `next_back()`
        // are independent.
        let old_end = self.end;
        'search: loop {
            // Check that we have room to search in
            // end - needle.len() will wrap around when there is no more room,
            // but due to slice length limits it can never wrap all the way back
            // into the length of haystack.
            let front_byte = match haystack.get(self.end.wrapping_sub(needle.len())) {
                Some(&b) => b,
                None => {
                    self.end = 0;
                    return S::rejecting(0, old_end);
                }
            };

            if S::use_early_reject() && old_end != self.end {
                return S::rejecting(self.end, old_end);
            }

            // Quickly skip by large portions unrelated to our substring
            if !self.byteset_contains(front_byte) {
                self.end -= needle.len();
                if !long_period {
                    self.memory_back = needle.len();
                }
                continue 'search;
            }

            // See if the left part of the needle matches
            let crit = if long_period {
                self.crit_pos_back
            } else {
                cmp::min(self.crit_pos_back, self.memory_back)
            };
            for i in (0..crit).rev() {
                // SAFETY: On every iteration of `'search`, `haystack.get(self.end.wrapping_sub(needle.len()))`
                //   returned `Some`, so `self.end >= needle.len()` and `self.end - needle.len() < haystack.len()`.
                //   Since `self.end <= haystack.len()` and `i < needle.len()`, we have
                //   `self.end - needle.len() + i < self.end <= haystack.len()`, so
                //   `haystack.get_unchecked(self.end - needle.len() + i)` is safe.
                // - The path that mutates `self.end` either re-enters `'search`, which re-runs the checks
                //   before reaching this loop again, or returns on match, so the invariant holds.
                if needle[i] != unsafe { *haystack.get_unchecked(self.end - needle.len() + i) } {
                    self.end -= self.crit_pos_back - i;
                    if !long_period {
                        self.memory_back = needle.len();
                    }
                    continue 'search;
                }
            }

            // See if the right part of the needle matches
            let needle_end = if long_period { needle.len() } else { self.memory_back };
            for i in self.crit_pos_back..needle_end {
                // SAFETY: The same `self.end - needle.len() + i < haystack.len()` argument as the
                // left-part loop applies: the `haystack.get(self.end.wrapping_sub(needle.len()))`
                // check at the top of `'search` established the bound for this iteration, and
                // every mutation of `self.end` is followed by `continue 'search` (which re-runs
                // the check) or a `return` (which exits before any further unsafe access).
                if needle[i] != unsafe { *haystack.get_unchecked(self.end - needle.len() + i) } {
                    self.end -= self.period;
                    if !long_period {
                        self.memory_back = self.period;
                    }
                    continue 'search;
                }
            }

            // We have found a match!
            let match_pos = self.end - needle.len();
            // Note: sub self.period instead of needle.len() to have overlapping matches
            self.end -= needle.len();
            if !long_period {
                self.memory_back = needle.len();
            }

            return S::matching(match_pos, match_pos + needle.len());
        }
    }

    // Compute the maximal suffix of `arr`.
    //
    // The maximal suffix is a possible critical factorization (u, v) of `arr`.
    //
    // Returns (`i`, `p`) where `i` is the starting index of v and `p` is the
    // period of v.
    //
    // `order_greater` determines if lexical order is `<` or `>`. Both
    // orders must be computed -- the ordering with the largest `i` gives
    // a critical factorization.
    //
    // For long period cases, the resulting period is not exact (it is too short).
    #[inline]
    fn maximal_suffix(arr: &[u8], order_greater: bool) -> (usize, usize) {
        let mut left = 0; // Corresponds to i in the paper
        let mut right = 1; // Corresponds to j in the paper
        let mut offset = 0; // Corresponds to k in the paper, but starting at 0
        // to match 0-based indexing.
        let mut period = 1; // Corresponds to p in the paper

        while let Some(&a) = arr.get(right + offset) {
            // `left` will be inbounds when `right` is.
            let b = arr[left + offset];
            if (a < b && !order_greater) || (a > b && order_greater) {
                // Suffix is smaller, period is entire prefix so far.
                right += offset + 1;
                offset = 0;
                period = right - left;
            } else if a == b {
                // Advance through repetition of the current period.
                if offset + 1 == period {
                    right += offset + 1;
                    offset = 0;
                } else {
                    offset += 1;
                }
            } else {
                // Suffix is larger, start over from current location.
                left = right;
                right += 1;
                offset = 0;
                period = 1;
            }
        }
        (left, period)
    }

    // Compute the maximal suffix of the reverse of `arr`.
    //
    // The maximal suffix is a possible critical factorization (u', v') of `arr`.
    //
    // Returns `i` where `i` is the starting index of v', from the back;
    // returns immediately when a period of `known_period` is reached.
    //
    // `order_greater` determines if lexical order is `<` or `>`. Both
    // orders must be computed -- the ordering with the largest `i` gives
    // a critical factorization.
    //
    // For long period cases, the resulting period is not exact (it is too short).
    fn reverse_maximal_suffix(arr: &[u8], known_period: usize, order_greater: bool) -> usize {
        let mut left = 0; // Corresponds to i in the paper
        let mut right = 1; // Corresponds to j in the paper
        let mut offset = 0; // Corresponds to k in the paper, but starting at 0
        // to match 0-based indexing.
        let mut period = 1; // Corresponds to p in the paper
        let n = arr.len();

        while right + offset < n {
            let a = arr[n - (1 + right + offset)];
            let b = arr[n - (1 + left + offset)];
            if (a < b && !order_greater) || (a > b && order_greater) {
                // Suffix is smaller, period is entire prefix so far.
                right += offset + 1;
                offset = 0;
                period = right - left;
            } else if a == b {
                // Advance through repetition of the current period.
                if offset + 1 == period {
                    right += offset + 1;
                    offset = 0;
                } else {
                    offset += 1;
                }
            } else {
                // Suffix is larger, start over from current location.
                left = right;
                right += 1;
                offset = 0;
                period = 1;
            }
            if period == known_period {
                break;
            }
        }
        debug_assert!(period <= known_period);
        left
    }
}

// TwoWayStrategy allows the algorithm to either skip non-matches as quickly
// as possible, or to work in a mode where it emits Rejects relatively quickly.
trait TwoWayStrategy {
    type Output;
    fn use_early_reject() -> bool;
    fn rejecting(a: usize, b: usize) -> Self::Output;
    fn matching(a: usize, b: usize) -> Self::Output;
}

/// Skip to match intervals as quickly as possible
enum MatchOnly {}

impl TwoWayStrategy for MatchOnly {
    type Output = Option<(usize, usize)>;

    #[inline]
    fn use_early_reject() -> bool {
        false
    }
    #[inline]
    fn rejecting(_a: usize, _b: usize) -> Self::Output {
        None
    }
    #[inline]
    fn matching(a: usize, b: usize) -> Self::Output {
        Some((a, b))
    }
}

/// Emit Rejects regularly
enum RejectAndMatch {}

impl TwoWayStrategy for RejectAndMatch {
    type Output = SearchStep;

    #[inline]
    fn use_early_reject() -> bool {
        true
    }
    #[inline]
    fn rejecting(a: usize, b: usize) -> Self::Output {
        SearchStep::Reject(a, b)
    }
    #[inline]
    fn matching(a: usize, b: usize) -> Self::Output {
        SearchStep::Match(a, b)
    }
}

/// SIMD search for short needles based on
/// Wojciech Muła's "SIMD-friendly algorithms for substring searching"[0]
///
/// It skips ahead by the vector width on each iteration (rather than the needle length as two-way
/// does) by probing the first and last byte of the needle for the whole vector width
/// and only doing full needle comparisons when the vectorized probe indicated potential matches.
///
/// Since the x86_64 baseline only offers SSE2 we only use u8x16 here.
/// If we ever ship std with for x86-64-v3 or adapt this for other platforms then wider vectors
/// should be evaluated.
///
/// Similarly, on LoongArch the 128-bit LSX vector extension is the baseline,
/// so we also use `u8x16` there. Wider vector widths may be considered
/// for future LoongArch extensions (e.g., LASX).
///
/// For haystacks smaller than vector-size + needle length it falls back to
/// a naive O(n*m) search so this implementation should not be called on larger needles.
///
/// [0]: http://0x80.pl/articles/simd-strfind.html#sse-avx2
#[cfg(any(
    all(target_arch = "x86_64", target_feature = "sse2"),
    all(target_arch = "loongarch64", target_feature = "lsx"),
    all(target_arch = "aarch64", target_feature = "neon")
))]
#[inline]
fn simd_contains(needle: &str, haystack: &str) -> Option<bool> {
    let needle = needle.as_bytes();
    let haystack = haystack.as_bytes();

    debug_assert!(needle.len() > 1);

    use crate::ops::BitAnd;
    use crate::simd::cmp::SimdPartialEq;
    use crate::simd::{mask8x16 as Mask, u8x16 as Block};

    let first_probe = needle[0];
    let last_byte_offset = needle.len() - 1;

    // the offset used for the 2nd vector
    let second_probe_offset = if needle.len() == 2 {
        // never bail out on len=2 needles because the probes will fully cover them and have
        // no degenerate cases.
        1
    } else {
        // try a few bytes in case first and last byte of the needle are the same
        let Some(second_probe_offset) =
            (needle.len().saturating_sub(4)..needle.len()).rfind(|&idx| needle[idx] != first_probe)
        else {
            // fall back to other search methods if we can't find any different bytes
            // since we could otherwise hit some degenerate cases
            return None;
        };
        second_probe_offset
    };

    // do a naive search if the haystack is too small to fit
    if haystack.len() < Block::LEN + last_byte_offset {
        return Some(haystack.windows(needle.len()).any(|c| c == needle));
    }

    let first_probe: Block = Block::splat(first_probe);
    let second_probe: Block = Block::splat(needle[second_probe_offset]);
    // first byte are already checked by the outer loop. to verify a match only the
    // remainder has to be compared.
    let trimmed_needle = &needle[1..];

    // this #[cold] is load-bearing, benchmark before removing it...
    let check_mask = #[cold]
    |idx, mask: u16, skip: bool| -> bool {
        if skip {
            return false;
        }

        // and so is this. optimizations are weird.
        let mut mask = mask;

        while mask != 0 {
            let trailing = mask.trailing_zeros();
            let offset = idx + trailing as usize + 1;
            // SAFETY: mask is between 0 and 15 trailing zeroes, we skip one additional byte that was already compared
            // and then take trimmed_needle.len() bytes. This is within the bounds defined by the outer loop
            unsafe {
                let sub = haystack.get_unchecked(offset..).get_unchecked(..trimmed_needle.len());
                if small_slice_eq(sub, trimmed_needle) {
                    return true;
                }
            }
            mask &= !(1 << trailing);
        }
        false
    };

    let test_chunk = |idx| -> u16 {
        // SAFETY: this requires at least LANES bytes being readable at idx
        // that is ensured by the loop ranges (see comments below)
        let a: Block = unsafe { haystack.as_ptr().add(idx).cast::<Block>().read_unaligned() };
        // SAFETY: this requires LANES + block_offset bytes being readable at idx
        let b: Block = unsafe {
            haystack.as_ptr().add(idx).add(second_probe_offset).cast::<Block>().read_unaligned()
        };
        let eq_first: Mask = a.simd_eq(first_probe);
        let eq_last: Mask = b.simd_eq(second_probe);
        let both = eq_first.bitand(eq_last);
        both.to_bitmask() as u16
    };

    let mut i = 0;
    let mut result = false;
    // The loop condition must ensure that there's enough headroom to read LANE bytes,
    // and not only at the current index but also at the index shifted by block_offset
    const UNROLL: usize = 4;
    while i + last_byte_offset + UNROLL * Block::LEN < haystack.len() && !result {
        let mut masks = [0u16; UNROLL];
        for j in 0..UNROLL {
            masks[j] = test_chunk(i + j * Block::LEN);
        }
        for j in 0..UNROLL {
            let mask = masks[j];
            if mask != 0 {
                result |= check_mask(i + j * Block::LEN, mask, result);
            }
        }
        i += UNROLL * Block::LEN;
    }
    while i + last_byte_offset + Block::LEN < haystack.len() && !result {
        let mask = test_chunk(i);
        if mask != 0 {
            result |= check_mask(i, mask, result);
        }
        i += Block::LEN;
    }

    // Process the tail that didn't fit into LANES-sized steps.
    // This simply repeats the same procedure but as right-aligned chunk instead
    // of a left-aligned one. The last byte must be exactly flush with the string end so
    // we don't miss a single byte or read out of bounds.
    let i = haystack.len() - last_byte_offset - Block::LEN;
    let mask = test_chunk(i);
    if mask != 0 {
        result |= check_mask(i, mask, result);
    }

    Some(result)
}

/// Compares short slices for equality.
///
/// It avoids a call to libc's memcmp which is faster on long slices
/// due to SIMD optimizations but it incurs a function call overhead.
///
/// # Safety
///
/// Both slices must have the same length.
#[cfg(any(
    all(target_arch = "x86_64", any(kani, target_feature = "sse2")),
    all(target_arch = "loongarch64", target_feature = "lsx"),
    all(target_arch = "aarch64", target_feature = "neon")
))]
#[inline]
#[requires(x.len() == y.len())]
unsafe fn small_slice_eq(x: &[u8], y: &[u8]) -> bool {
    debug_assert_eq!(x.len(), y.len());
    // This function is adapted from
    // https://github.com/BurntSushi/memchr/blob/8037d11b4357b0f07be2bb66dc2659d9cf28ad32/src/memmem/util.rs#L32

    // If we don't have enough bytes to do 4-byte at a time loads, then
    // fall back to the naive slow version.
    //
    // Potential alternative: We could do a copy_nonoverlapping combined with a mask instead
    // of a loop. Benchmark it.
    if x.len() < 4 {
        for (&b1, &b2) in x.iter().zip(y) {
            if b1 != b2 {
                return false;
            }
        }
        return true;
    }
    // When we have 4 or more bytes to compare, then proceed in chunks of 4 at
    // a time using unaligned loads.
    //
    // Also, why do 4 byte loads instead of, say, 8 byte loads? The reason is
    // that this particular version of memcmp is likely to be called with tiny
    // needles. That means that if we do 8 byte loads, then a higher proportion
    // of memcmp calls will use the slower variant above. With that said, this
    // is a hypothesis and is only loosely supported by benchmarks. There's
    // likely some improvement that could be made here. The main thing here
    // though is to optimize for latency, not throughput.

    // SAFETY: Via the conditional above, we know that both `px` and `py`
    // have the same length, so `px < pxend` implies that `py < pyend`.
    // Thus, dereferencing both `px` and `py` in the loop below is safe.
    //
    // Moreover, we set `pxend` and `pyend` to be 4 bytes before the actual
    // end of `px` and `py`. Thus, the final dereference outside of the
    // loop is guaranteed to be valid. (The final comparison will overlap with
    // the last comparison done in the loop for lengths that aren't multiples
    // of four.)
    //
    // Finally, we needn't worry about alignment here, since we do unaligned
    // loads.
    unsafe {
        let (mut px, mut py) = (x.as_ptr(), y.as_ptr());
        let (pxend, pyend) = (px.add(x.len() - 4), py.add(y.len() - 4));
        #[loop_invariant(crate::ub_checks::same_allocation(on_entry(px), px)
        && crate::ub_checks::same_allocation(on_entry(py), py)
        && px.addr() >= on_entry(px).addr()
        && py.addr() >= on_entry(py).addr()
        && px.addr() - on_entry(px).addr() == py.addr() - on_entry(py).addr())]
        while px < pxend {
            let vx = (px as *const u32).read_unaligned();
            let vy = (py as *const u32).read_unaligned();
            if vx != vy {
                return false;
            }
            px = px.add(4);
            py = py.add(4);
        }
        let vx = (pxend as *const u32).read_unaligned();
        let vy = (pyend as *const u32).read_unaligned();
        vx == vy
    }
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
pub mod verify {
    use super::*;
    use crate::str::Chars;
    pub(crate) use crate::str::iter::kani_any_bytes;
    use crate::str::iter::{
        KANI_MAX_BYTES, kani_any_bytes_with_empty_witness, kani_bind_forward_backing,
        kani_chars_next, kani_chars_next_back, kani_chars_next_with_backing, kani_malloc,
        kani_utf8_back, kani_utf8_front, kani_utf8_width,
    };

    /// Cuts off dead panic-formatting calls in the CStr, integer format and NonZero proofs,
    /// keeping the search loop out of their unwind and DFCC instrumentation.
    pub(crate) fn unreachable_char_next_match<'a>(
        _: &mut CharSearcher<'a>,
    ) -> Option<(usize, usize)>
    where
        'a: 'a, // The early-bound lifetime matches the trait impl for #[kani::stub].
    {
        unreachable!()
    }

    #[cfg(all(kani, target_arch = "x86_64"))] // only called on x86
    #[kani::proof]
    #[kani::unwind(4)]
    pub fn check_small_slice_eq() {
        // TODO: ARR_SIZE can be `std::usize::MAX` with cbmc argument
        // `--arrays-uf-always`
        const ARR_SIZE: usize = 1000;
        let x: [u8; ARR_SIZE] = kani::any();
        let y: [u8; ARR_SIZE] = kani::any();
        let xs = kani::slice::any_slice_of_array(&x);
        let ys = kani::slice::any_slice_of_array(&y);
        kani::assume(xs.len() == ys.len());
        unsafe {
            small_slice_eq(xs, ys);
        }
    }

    #[cfg(all(kani, target_arch = "x86_64"))] // only called on x86
    #[kani::proof]
    #[kani::unwind(4)]
    pub fn check_small_slice_eq_empty() {
        let ptr_x = kani::any_where::<usize, _>(|val| *val != 0) as *const u8;
        let ptr_y = kani::any_where::<usize, _>(|val| *val != 0) as *const u8;
        kani::assume(ptr_x.is_aligned());
        kani::assume(ptr_y.is_aligned());
        assert_eq!(
            unsafe {
                small_slice_eq(
                    crate::slice::from_raw_parts(ptr_x, 0),
                    crate::slice::from_raw_parts(ptr_y, 0),
                )
            },
            true
        );
    }

    fn encoded_pair(buf: &mut [u8; 8]) -> (&str, usize) {
        let first = kani::any::<char>().encode_utf8(buf).len();
        let second =
            if kani::any() { kani::any::<char>().encode_utf8(&mut buf[first..]).len() } else { 0 };
        (
            // SAFETY: encode_utf8 wrote each complete code point in this prefix.
            unsafe { crate::str::from_utf8_unchecked(&buf[..first + second]) },
            first,
        )
    }

    fn symbolic_haystack() -> &'static str {
        // SAFETY: In the Kani model this represents a valid str with abstract bytes.
        // Each harness supplies the UTF-8 constraints required by the operations it models.
        unsafe { crate::str::from_utf8_unchecked(kani_any_bytes()) }
    }

    #[kani::proof]
    fn check_symbolic_haystack_input() {
        let (bytes, dangling) = kani_any_bytes_with_empty_witness();
        // SAFETY: The Kani model abstracts the UTF-8 bytes. This proof uses the
        // representation and byte view, whose checks hold for every valid UTF-8 input.
        let haystack = unsafe { crate::str::from_utf8_unchecked(bytes) };
        assert!(haystack.len() == bytes.len() && haystack.as_ptr() == bytes.as_ptr());
        assert!(bytes.len() <= KANI_MAX_BYTES);
        assert!(!bytes.as_ptr().is_null());
        let i: usize = kani::any();
        if i < bytes.len() {
            assert!(crate::ub_checks::same_allocation(
                bytes.as_ptr(),
                bytes.as_ptr().wrapping_add(bytes.len())
            ));
            let _byte = bytes[i];
        }
        kani::cover(
            bytes.is_empty() && !dangling && bytes.as_ptr() == "".as_ptr(),
            "empty input with the empty string pointer",
        );
        kani::cover(
            bytes.is_empty()
                && dangling
                && bytes.as_ptr() == crate::ptr::NonNull::<u8>::dangling().as_ptr(),
            "empty input with the dangling slice pointer",
        );
        kani::cover(bytes.len() == KANI_MAX_BYTES, "maximum representable allocation");
    }

    #[kani::proof]
    #[kani::stub(
        <[u8] as crate::cmp::PartialEq<[u8]>>::eq,
        crate::slice::cmp::kani_eq_short_slice_model
    )]
    fn check_local_utf8_predicates_complete() {
        let haystack = symbolic_haystack();
        let bytes = haystack.as_bytes();
        if bytes.is_empty() {
            assert!(kani_utf8_front(bytes) && kani_utf8_back(bytes));
            kani::cover(bytes.is_empty(), "empty input");
            return;
        }

        // Place the one- or two-scalar witness anywhere in the symbolic
        // allocation. The decoders can inspect beyond the witness when
        // their active slice includes surrounding bytes.
        let mut buf = [0; 8];
        let (pair, split) = encoded_pair(&mut buf);
        kani::assume(pair.len() <= bytes.len());
        let start = kani::any_where(|&i| i <= bytes.len() - pair.len());
        let middle = start + split;
        let end = start + pair.len();
        kani::assume(bytes[start..middle] == pair.as_bytes()[..split]);
        kani::assume(bytes[middle..end] == pair.as_bytes()[split..]);
        kani::assume(haystack.is_char_boundary(end));
        let i = kani::any_where(|&i| start <= i && i <= end);
        let edge = i == start || i == middle || i == end;
        let prefix = if i == start { &bytes[start..i] } else { &bytes[..i] };
        let suffix = if i == end { &bytes[i..end] } else { &bytes[i..] };
        assert!(haystack.is_char_boundary(i) == edge);
        assert!(kani_utf8_front(suffix) == edge);
        assert!(kani_utf8_back(prefix) == edge);
        kani::cover(i == 0, "start of UTF-8 string");
        kani::cover(i == middle && middle < end, "boundary between scalars");
        kani::cover(i == haystack.len(), "end of UTF-8 string");
        kani::cover(!edge, "inside a multibyte scalar");
        kani::cover(i > u32::MAX as usize && i < end, "witness at a full-width offset");
    }

    #[kani::proof]
    fn check_full_width_cursor_arithmetic() {
        let len: usize = kani::any_where(|&n| n <= isize::MAX as usize);
        let left: usize = kani::any_where(|&left| left <= len);
        let right: usize = kani::any_where(|&right| left <= right && right <= len);
        let width: usize = kani::any_where(|&w| (1..=4).contains(&w));
        let remaining = right - left;
        assert!(left + remaining == right);
        if remaining != 0 {
            let hit: usize = kani::any_where(|&index| index < remaining);
            assert!(left <= left + hit && left + hit < right);
            assert!(left < left + hit + 1 && left + hit + 1 <= right);
        }
        if width <= remaining {
            assert!(left < left + width && left + width <= right);
            assert!(left <= right - width && right - width < right);
            assert!(left + (remaining - width) == right - width);
        }
        kani::cover(len == 0, "empty window");
        kani::cover(
            len == isize::MAX as usize && right == len && remaining >= width,
            "full-width window with room for a scalar",
        );
        kani::cover(left == right && right != 0, "exhausted interior window");
    }

    fn kani_byte_result(text: &[u8], x: u8, result: Option<usize>) -> bool {
        result.is_none_or(|i| i < text.len() && text[i] == x)
    }

    // Challenge 20 Assumption 1 supplies the slice methods' safety and correctness.
    // This model over-approximates both byte searches with any matching index or None.
    fn kani_memchr_model(x: u8, text: &[u8]) -> Option<usize> {
        let result = kani::any();
        kani::assume(kani_byte_result(text, x, result));
        result
    }

    // Mirrors memchr_naive's byte scan. The model allows any matching byte or None.
    fn kani_scan_forward(x: u8, text: &[u8]) -> Option<usize> {
        let mut i = 0;
        #[kani::loop_invariant(i <= text.len())]
        while i < text.len() {
            if text[i] == x {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    // Under Challenge 20 Assumption 1, this unbounded mirror checks the forward
    // model's result relation and reachability without annotating slice/memchr.rs.
    #[kani::proof]
    fn check_memchr_model_refines_naive() {
        let text = kani_any_bytes();
        let x = kani::any();
        let result = kani_scan_forward(x, text);
        assert!(kani_byte_result(text, x, result));
        kani::cover(text.is_empty() && result.is_none(), "empty forward scan");
        kani::cover(result.is_some_and(|i| i > u32::MAX as usize), "full-width match index");
        kani::cover(text.len() > u32::MAX as usize && result.is_none(), "full-width scan to end");
    }

    fn kani_scan_reverse(x: u8, text: &[u8]) -> Option<usize> {
        let mut i = text.len();
        #[kani::loop_invariant(i <= text.len())]
        while i != 0 {
            i -= 1;
            if text[i] == x {
                return Some(i);
            }
        }
        None
    }

    // Under Challenge 20 Assumption 1, this unbounded mirror checks the reverse
    // model's result relation and covers the tail and prefix around the word scan.
    #[kani::proof]
    fn check_memrchr_model_refines_aligned() {
        let text = kani_any_bytes();
        let x = kani::any();
        // The tail begins after the aligned words. Whatever the word scan
        // finds, it can only move the end of the remaining prefix left.
        let tail_start: usize = kani::any_where(|&i| i <= text.len());
        let prefix_end: usize = kani::any_where(|&i| i <= tail_start);
        let tail = kani_scan_reverse(x, &text[tail_start..]);
        let result = match tail {
            Some(i) => Some(tail_start + i),
            None => kani_scan_reverse(x, &text[..prefix_end]),
        };
        assert!(kani_byte_result(text, x, result));
        kani::cover(text.is_empty() && result.is_none(), "empty reverse scan");
        kani::cover(
            tail.is_some() && result.is_some_and(|i| i > u32::MAX as usize),
            "tail match at a full-width index",
        );
        kani::cover(
            tail.is_none() && result.is_some() && prefix_end < tail_start,
            "prefix match after moving past aligned words",
        );
        kani::cover(
            text.len() > u32::MAX as usize && result.is_none(),
            "full-width reverse scan without a match",
        );
    }

    // char uses 32-bit scalar values. Scanning raw u32 values covers every
    // initialized char buffer without placing a global validity constraint on it.
    fn kani_contains_scan(data: &[u32], needle: u32, witness: usize) -> bool {
        let bulk = data.len() / 16 * 16;
        let mut i = 0;
        #[kani::loop_invariant(
            i <= bulk && i % 16 == 0 && !(witness < i && data[witness] == needle)
        )]
        while i < bulk {
            let mut lane = 0;
            #[kani::loop_invariant(
                lane <= 16 && !(witness < i + lane && data[witness] == needle)
            )]
            while lane < 16 {
                if data[i + lane] == needle {
                    return true;
                }
                lane += 1;
            }
            i += 16;
        }
        #[kani::loop_invariant(
            bulk <= i && i <= data.len() && !(witness < i && data[witness] == needle)
        )]
        while i < data.len() {
            if data[i] == needle {
                return true;
            }
            i += 1;
        }
        false
    }

    // Under Challenge 20 Assumption 1, this unbounded mirror checks scan safety
    // and reachability of the nonempty block and tail paths. Local invariants
    // keep the scan contracts out of slice/{memchr,cmp}.rs and the CStr/ESBMC paths.
    #[kani::proof]
    fn check_char_slice_contains_model_safety() {
        const { assert!(size_of::<char>() == size_of::<u32>()) };
        let len: usize = kani::any_where(|&n| n <= KANI_MAX_BYTES / size_of::<char>());
        let data = if len == 0 {
            &[]
        } else {
            // SAFETY: Kani's malloc provides suitably aligned symbolic u32 storage.
            // The element count bounds the byte size to KANI_MAX_BYTES.
            unsafe {
                crate::slice::from_raw_parts(kani_malloc(len * size_of::<char>()).cast(), len)
            }
        };
        let needle = kani::any::<char>() as u32;
        let witness: usize = kani::any();
        let result = kani_contains_scan(data, needle, witness);
        assert!(result || witness >= len || data[witness] != needle);
        kani::cover(len == 0 && !result, "empty char slice");
        kani::cover(len >= 16 && len % 16 == 0 && result, "matching char in a complete block");
        kani::cover((1..16).contains(&len) && result, "matching char in the scalar tail");
        kani::cover(len > u32::MAX as usize && !result, "full-width scan to end");
    }

    fn window(haystack: &str) -> (usize, usize) {
        let len = haystack.len();
        let left: usize = kani::any_where(|&i| i <= len && haystack.is_char_boundary(i));
        let right: usize =
            kani::any_where(|&i| left <= i && i <= len && haystack.is_char_boundary(i));
        (left, right)
    }

    fn char_searcher(haystack: &str) -> CharSearcher<'_> {
        let mut searcher = kani::any::<char>().into_searcher(haystack);
        (searcher.finger, searcher.finger_back) = window(haystack);
        searcher
    }

    fn probe(haystack: &str) -> (usize, Option<u8>) {
        let probe_idx = kani::any();
        (probe_idx, haystack.as_bytes().get(probe_idx).copied())
    }

    fn check_input(actual: &str, haystack: &str, (probe_idx, byte): (usize, Option<u8>)) {
        assert!(crate::ptr::eq(actual, haystack));
        assert!(actual.as_bytes().get(probe_idx).copied() == byte);
    }

    fn set_multi_window<C: MultiCharEq>(
        searcher: &mut MultiCharEqSearcher<'_, C>,
        (left, right): (usize, usize),
    ) {
        // The window supplies the UTF-8 endpoints. Slice the symbolic
        // allocation as bytes to keep the construction local to them.
        let bytes = &searcher.haystack.as_bytes()[left..right];
        searcher.char_indices =
            crate::str::CharIndices { front_offset: left, iter: Chars { iter: bytes.iter() } };
    }

    fn check_multi_window<C: MultiCharEq>(searcher: &MultiCharEqSearcher<'_, C>) -> (usize, usize) {
        let base = searcher.haystack.as_ptr();
        let left = searcher.char_indices.front_offset;
        let (ptr, end) = searcher.char_indices.iter.iter.kani_ptrs_normal();
        let right = end.addr().checked_sub(base.addr()).unwrap();
        assert!(kani_valid_window(searcher.haystack, left, right));
        assert!(ptr == base.wrapping_add(left));
        assert!(end == base.wrapping_add(right));
        (left, right)
    }

    fn check_default_range(
        haystack: &str,
        (left, right): (usize, usize),
        (front, back): (usize, usize),
        range: Option<(usize, usize)>,
        reverse: bool,
    ) {
        assert!(kani_valid_window(haystack, front, back));
        assert!(left <= front && back <= right);
        assert!(if reverse { front == left } else { back == right });
        if let Some((a, b)) = range {
            assert!(left <= a && a < b && b <= right && b - a <= 4);
            assert!(kani_valid_window(haystack, a, b));
            assert!(if reverse { a == back } else { b == front });
        } else {
            assert!(front == back);
        }
        kani::cover(range.is_none(), "search is exhausted");
        kani::cover(
            range.is_some_and(|(a, b)| if reverse { b == right } else { a == left }),
            "search returns the first scalar it visits",
        );
        kani::cover(
            range.is_some_and(|(a, b)| if reverse { b < right } else { a > left }),
            "search skips at least one scalar",
        );
        kani::cover(haystack.len() > u32::MAX as usize && range.is_some(), "full-width input");
    }

    fn check_multi_step<C: MultiCharEq>(
        searcher: &MultiCharEqSearcher<'_, C>,
        (left, right): (usize, usize),
        step: SearchStep,
        reverse: bool,
    ) {
        let (front, back) = check_multi_window(searcher);
        assert!(if reverse { front == left } else { back == right });
        match step {
            SearchStep::Done => assert!(left == right && (front, back) == (left, right)),
            SearchStep::Match(a, b) | SearchStep::Reject(a, b) => {
                assert!(left <= a && a < b && b <= right && b - a <= 4);
                assert!(if reverse { a == back && b == right } else { a == left && b == front });
                assert!(kani_valid_window(searcher.haystack, a, b));
            }
        }
        kani::cover(matches!(step, SearchStep::Done), "empty window");
        kani::cover(matches!(step, SearchStep::Match(..)), "classifier matches");
        kani::cover(matches!(step, SearchStep::Reject(..)), "classifier rejects");
        kani::cover(
            searcher.haystack.len() > u32::MAX as usize && !matches!(step, SearchStep::Done),
            "full-width input",
        );
    }

    fn check_step(
        searcher: &CharSearcher<'_>,
        result: SearchStep,
        left: usize,
        right: usize,
        reverse: bool,
    ) {
        assert!(searcher.kani_is_valid());
        assert!(searcher.kani_valid_step(&result, left, right, reverse));
        kani::cover(matches!(result, SearchStep::Done), "exhausted searcher");
        kani::cover(matches!(result, SearchStep::Match(..)), "needle found");
        kani::cover(matches!(result, SearchStep::Reject(..)), "nonmatching scalar");
        kani::cover(
            searcher.haystack.len() > u32::MAX as usize && !matches!(result, SearchStep::Done),
            "full-width input",
        );
    }

    #[kani::proof_for_contract(<CharSearcher as Searcher>::next)]
    fn check_char_searcher_next() {
        let haystack = symbolic_haystack();
        let mut searcher = char_searcher(haystack);
        let (left, right) = (searcher.finger, searcher.finger_back);
        let byte = probe(haystack);
        let result = searcher.next();
        check_input(searcher.haystack(), haystack, byte);
        check_step(&searcher, result, left, right, false);
    }

    #[kani::proof_for_contract(<CharSearcher as ReverseSearcher>::next_back)]
    fn check_char_searcher_next_back() {
        let haystack = symbolic_haystack();
        let mut searcher = char_searcher(haystack);
        let (left, right) = (searcher.finger, searcher.finger_back);
        let byte = probe(haystack);
        let result = searcher.next_back();
        check_input(searcher.haystack(), haystack, byte);
        check_step(&searcher, result, left, right, true);
    }

    #[kani::proof]
    fn check_char_searcher_into_searcher() {
        let (bytes, dangling) = kani_any_bytes_with_empty_witness();
        // SAFETY: The Kani model abstracts the UTF-8 bytes. This proof uses the
        // representation and byte view, whose checks hold for every valid UTF-8 input.
        let haystack = unsafe { crate::str::from_utf8_unchecked(bytes) };
        let byte = probe(haystack);
        let needle: char = kani::any();
        let searcher = needle.into_searcher(haystack);
        check_input(searcher.haystack(), haystack, byte);
        assert!(searcher.kani_is_valid());
        assert!(searcher.finger == 0 && searcher.finger_back == haystack.len());
        assert!(searcher.needle == needle);
        kani::cover(haystack.is_empty() && dangling, "empty input with a dangling pointer");
        kani::cover(haystack.is_empty() && !dangling, "static empty input");
        kani::cover(needle.len_utf8() == 4, "four-byte needle");
        kani::cover(haystack.len() > u32::MAX as usize, "full-width input");
    }

    #[kani::proof]
    fn check_char_searcher_clone() {
        let haystack = symbolic_haystack();
        let searcher = char_searcher(haystack);
        let entry = searcher.kani_snapshot();
        let byte = probe(haystack);
        let cloned = searcher.clone();
        check_input(searcher.haystack(), haystack, byte);
        check_input(cloned.haystack(), haystack, byte);
        assert!(searcher.kani_is_valid() && cloned.kani_is_valid());
        assert!(searcher.kani_same_input(entry) && cloned.kani_same_input(entry));
        assert!((searcher.finger, searcher.finger_back) == (entry.left, entry.right));
        assert!((cloned.finger, cloned.finger_back) == (entry.left, entry.right));
        kani::cover(entry.left == entry.right, "exhausted window");
        kani::cover(
            0 < entry.left && entry.left < entry.right && entry.right < entry.len,
            "window reached by consuming from both ends",
        );
        kani::cover(entry.len > u32::MAX as usize, "full-width input");
    }

    // At a continuation byte, valid UTF-8 has a leading byte at most three
    // bytes earlier, and the bytes strictly between it and q are continuations.
    fn right_witness(haystack: &str, q: usize) -> bool {
        if q >= haystack.len() || haystack.is_char_boundary(q) {
            return true;
        }
        let bytes = haystack.as_bytes();
        (q >= 1 && kani_utf8_width(bytes[q - 1]) > 1)
            || (q >= 2 && (bytes[q - 1] as i8) < -0x40 && kani_utf8_width(bytes[q - 2]) > 2)
            || (q >= 3
                && (bytes[q - 1] as i8) < -0x40
                && (bytes[q - 2] as i8) < -0x40
                && kani_utf8_width(bytes[q - 3]) > 3)
    }

    fn check_match(
        haystack: &str,
        searcher: &CharSearcher<'_>,
        range: Option<(usize, usize)>,
        entry: SearcherLoopEntry,
        q: usize,
        reverse: bool,
    ) {
        assert!(searcher.kani_same_input(entry));
        assert!(searcher.kani_encoding_valid());
        assert!(entry.left <= searcher.finger && searcher.finger <= searcher.finger_back);
        assert!(searcher.finger_back <= entry.right);
        assert!(if reverse {
            searcher.finger == entry.left
        } else {
            searcher.finger_back == entry.right
        });
        if let Some((a, b)) = range {
            let width = searcher.utf8_size();
            assert!(entry.left <= a && a < b && b <= entry.right);
            assert!(b - a == width);
            let bytes = haystack.as_bytes();
            assert!(bytes[a] == searcher.utf8_encoded[0]);
            assert!(width < 2 || bytes[a + 1] == searcher.utf8_encoded[1]);
            assert!(width < 3 || bytes[a + 2] == searcher.utf8_encoded[2]);
            assert!(width < 4 || bytes[a + 3] == searcher.utf8_encoded[3]);
            assert!(haystack.is_char_boundary(a));
            assert!(if reverse { searcher.finger_back == a } else { searcher.finger == b });
            if q == b {
                assert!(haystack.is_char_boundary(b));
                assert!(kani_valid_window(haystack, searcher.finger, searcher.finger_back));
            }
        } else {
            assert!(searcher.finger == searcher.finger_back);
            assert!(kani_valid_window(haystack, searcher.finger, searcher.finger_back));
        }
        kani::cover(
            range.is_some() && q == range.unwrap().1,
            "witness at a returned right boundary",
        );
        kani::cover(range.is_some_and(|(a, b)| b - a == 4), "four-byte match");
        kani::cover(
            range.is_some_and(|(_, b)| q == b && b < haystack.len()),
            "witness at a right boundary inside the haystack",
        );
        kani::cover(
            range.is_some_and(|(a, b)| q == b && b - a == 4 && a > 0 && b < haystack.len()),
            "four-byte match with an interior right-boundary witness",
        );
        kani::cover(range.is_none(), "no matching bytes");
        kani::cover(haystack.len() > u32::MAX as usize && range.is_some(), "full-width input");
    }

    #[kani::proof]
    #[kani::stub(memchr::memchr, kani_memchr_model)]
    #[kani::stub(
        <[u8] as crate::cmp::PartialEq<[u8]>>::eq,
        crate::slice::cmp::kani_eq_short_slice_model
    )]
    fn check_char_searcher_next_match() {
        let haystack = symbolic_haystack();
        let mut searcher = char_searcher(haystack);
        let entry = searcher.kani_snapshot();
        let byte = probe(haystack);
        let q: usize = kani::any();
        kani::assume(right_witness(haystack, q));
        let range = searcher.next_match();
        check_input(searcher.haystack(), haystack, byte);
        check_match(haystack, &searcher, range, entry, q, false);
    }

    #[kani::proof]
    #[kani::stub(memchr::memrchr, kani_memchr_model)]
    #[kani::stub_verified(<[u8] as crate::cmp::PartialEq<[u8]>>::eq)]
    fn check_char_searcher_next_match_back() {
        let haystack = symbolic_haystack();
        let mut searcher = char_searcher(haystack);
        let entry = searcher.kani_snapshot();
        let byte = probe(haystack);
        let q: usize = kani::any();
        kani::assume(right_witness(haystack, q));
        let range = searcher.next_match_back();
        check_input(searcher.haystack(), haystack, byte);
        check_match(haystack, &searcher, range, entry, q, true);
    }

    /// Directly verifies real unstubbed `memchr::memchr`, `memchr::memrchr` (including
    /// `memrchr_aligned`'s word-aligned loop across `0..=24` bytes), and `<[u8] as PartialEq>::eq`
    /// against `kani_byte_result` and shared-trailing-byte UTF-8 candidates (`"©é"`, `"é©"`, `"ꁁ"`).
    #[kani::proof]
    #[kani::unwind(26)]
    fn check_memchr_and_memrchr_unstubbed() {
        const MAX_SIZE: usize = 24;
        let x: u8 = kani::any();
        let buf: [u8; MAX_SIZE] = kani::any();
        let text = kani::slice::any_slice_of_array(&buf);

        let fwd = memchr::memchr(x, text);
        let rev = memchr::memrchr(x, text);
        assert!(kani_byte_result(text, x, fwd));
        assert!(kani_byte_result(text, x, rev));
        assert!(fwd.is_some() == rev.is_some());
        if let (Some(first), Some(last)) = (fwd, rev) {
            assert!(first <= last);
        }

        // "©" (C2 A9) and "é" (C3 A9) share trailing byte 0xA9; "ꁁ" (EA 81 81) repeats 0x81.
        let fwd_pair = "©é".as_bytes();
        assert!(memchr::memchr(0xa9, fwd_pair) == Some(1));
        assert!(&fwd_pair[0..2] != "é".as_bytes() && &fwd_pair[2..4] == "é".as_bytes());
        let rev_pair = "é©".as_bytes();
        assert!(memchr::memrchr(0xa9, rev_pair) == Some(3));
        assert!(&rev_pair[2..4] != "é".as_bytes() && &rev_pair[0..2] == "é".as_bytes());
        assert!(memchr::memchr(0x81, "ꁁ".as_bytes()) == Some(1));
        assert!(memchr::memrchr(0x81, "ꁁ".as_bytes()) == Some(2));

        kani::cover(text.len() >= 16 && rev.is_some(), "unstubbed aligned reverse word scan match");
        kani::cover(
            fwd.is_some() && fwd != rev,
            "unstubbed forward and reverse hits at distinct indices",
        );
        kani::cover(!text.is_empty() && fwd.is_none(), "unstubbed nonempty miss");
    }

    /// Executes all 6 character searcher types end-to-end with zero stubs across concrete
    /// multibyte strings (`"©é"`, `"é©"`, `"a😀b"`, `"ꁁ"`) and symbolic 0..=2-scalar UTF-8 inputs,
    /// exercising real UTF-8 decoding, real 17-element `<[char]>::contains`, and wrapper delegation.
    #[kani::proof]
    #[kani::unwind(18)]
    fn check_all_searchers_steps_unstubbed() {
        let mut buf = [0; 8];
        let haystack = if kani::any() { "" } else { encoded_pair(&mut buf).0 };
        let pat: [char; 2] = [kani::any(), kani::any()];
        let needle = pat[0];
        let slice_len: usize = kani::any_where(|&n| n <= pat.len());
        let pat_slice = &pat[..slice_len];

        let mut char_s = needle.into_searcher(haystack);
        let c_fwd = char_s.next();
        assert!(char_s.kani_is_valid() && crate::ptr::eq(char_s.haystack(), haystack));
        let c_rev = char_s.next_back();
        assert!(char_s.kani_is_valid() && crate::ptr::eq(char_s.haystack(), haystack));

        let mut multi_s = MultiCharEqPattern(pat).into_searcher(haystack);
        let _ = (multi_s.next(), multi_s.next_back());
        assert!(crate::ptr::eq(multi_s.haystack(), haystack));
        let _ = check_multi_window(&multi_s);

        let mut arr_s = pat.into_searcher(haystack);
        let a_fwd = arr_s.next();
        let a_rev = arr_s.next_back();
        assert!(crate::ptr::eq(arr_s.haystack(), haystack));
        let _ = check_multi_window(&arr_s.0);

        let mut ref_s = (&pat).into_searcher(haystack);
        assert!(ref_s.next() == a_fwd && ref_s.next_back() == a_rev);
        assert!(crate::ptr::eq(ref_s.haystack(), haystack));
        let _ = check_multi_window(&ref_s.0);

        let mut slice_s = pat_slice.into_searcher(haystack);
        let _ = (slice_s.next(), slice_s.next_back());
        assert!(crate::ptr::eq(slice_s.haystack(), haystack));
        let _ = check_multi_window(&slice_s.0);

        let mut calls = 0u32;
        let mut pred_s = (|ch: char| {
            calls += 1;
            ch == needle
        })
        .into_searcher(haystack);
        assert!(pred_s.next() == c_fwd && pred_s.next_back() == c_rev);
        assert!(crate::ptr::eq(pred_s.haystack(), haystack));
        let _ = check_multi_window(&pred_s.0);

        // Concrete multibyte checks ("©é", "é©", "a😀b", "ꁁ").
        assert!('é'.into_searcher("©é").next() == SearchStep::Reject(0, 2));
        assert!('é'.into_searcher("é©").next_back() == SearchStep::Reject(2, 4));
        let mut emoji_s = ['😀'; 17].into_searcher("a😀b");
        assert!(emoji_s.next() == SearchStep::Reject(0, 1));
        assert!(emoji_s.next() == SearchStep::Match(1, 5));
        assert!(emoji_s.next_back() == SearchStep::Reject(5, 6));
        assert!(emoji_s.next() == SearchStep::Done);
        assert!((&['ꁁ']).into_searcher("ꁁ").next() == SearchStep::Match(0, 3));

        kani::cover(
            matches!(a_fwd, SearchStep::Match(a, b) if b - a == 4),
            "unstubbed char array matches a four-byte scalar",
        );
        kani::cover(
            matches!(c_fwd, SearchStep::Reject(..)) && matches!(c_rev, SearchStep::Match(..)),
            "unstubbed two-scalar forward reject then reverse match",
        );
        kani::cover(matches!(c_fwd, SearchStep::Done), "unstubbed empty haystack");
    }

    #[kani::proof]
    #[kani::stub(<Chars as crate::iter::Iterator>::next, kani_chars_next_with_backing)]
    fn check_char_searcher_next_reject() {
        let haystack = symbolic_haystack();
        // SAFETY: The proof is single-threaded and its stub only reads subslices of this backing.
        unsafe { kani_bind_forward_backing(haystack.as_bytes()) };
        let mut searcher = char_searcher(haystack);
        let entry = (searcher.finger, searcher.finger_back);
        let byte = probe(haystack);
        let range = searcher.next_reject();
        check_input(searcher.haystack(), haystack, byte);
        assert!(searcher.kani_is_valid());
        check_default_range(haystack, entry, (searcher.finger, searcher.finger_back), range, false);
    }

    #[kani::proof]
    #[kani::stub(<Chars as crate::iter::DoubleEndedIterator>::next_back, kani_chars_next_back)]
    fn check_char_searcher_next_reject_back() {
        let haystack = symbolic_haystack();
        let mut searcher = char_searcher(haystack);
        let entry = (searcher.finger, searcher.finger_back);
        let byte = probe(haystack);
        let range = searcher.next_reject_back();
        check_input(searcher.haystack(), haystack, byte);
        assert!(searcher.kani_is_valid());
        check_default_range(haystack, entry, (searcher.finger, searcher.finger_back), range, true);
    }

    #[kani::proof]
    #[kani::stub(<Chars as crate::iter::Iterator>::next, kani_chars_next)]
    #[kani::stub(<Chars as crate::iter::DoubleEndedIterator>::next_back, kani_chars_next_back)]
    fn check_char_searcher_alternating_steps() {
        let haystack = symbolic_haystack();
        let mut searcher = char_searcher(haystack);
        let (left, right) = (searcher.finger, searcher.finger_back);
        let byte = probe(haystack);
        let reverse = kani::any();
        let first = if reverse { searcher.next_back() } else { searcher.next() };
        check_input(searcher.haystack(), haystack, byte);
        assert!(searcher.kani_is_valid() && searcher.kani_valid_step(&first, left, right, reverse));

        let (left, right) = (searcher.finger, searcher.finger_back);
        let second = if reverse { searcher.next() } else { searcher.next_back() };
        check_input(searcher.haystack(), haystack, byte);
        assert!(
            searcher.kani_is_valid() && searcher.kani_valid_step(&second, left, right, !reverse)
        );

        let two_steps = !matches!(second, SearchStep::Done);
        kani::cover(!reverse && two_steps, "forward then reverse progress");
        kani::cover(reverse && two_steps, "reverse then forward progress");
        kani::cover(!matches!(first, SearchStep::Done) && !two_steps, "first step exhausts window");
        kani::cover(haystack.len() > u32::MAX as usize && two_steps, "full-width input");
    }

    #[derive(Clone)]
    struct SymbolicMultiCharEq;

    impl MultiCharEq for SymbolicMultiCharEq {
        fn matches(&mut self, _: char) -> bool {
            kani::any()
        }
    }

    struct CallPointCheckEq {
        // Kani's value checks support these fields directly. They cannot express the
        // niche of Option<char> when inspecting a write to the enclosing searcher.
        called: bool,
        called_with: char,
    }

    impl MultiCharEq for CallPointCheckEq {
        fn matches(&mut self, ch: char) -> bool {
            assert!(!self.called);
            self.called = true;
            self.called_with = ch;
            kani::any()
        }
    }

    #[kani::proof]
    fn check_multi_char_eq_into_searcher() {
        let input = CharSetInput::new();
        let searcher = MultiCharEqPattern(SymbolicMultiCharEq).into_searcher(input.haystack);
        verify_multi_init_and_clone(&input, searcher, |_| {});
        input.cover_clone_windows();
    }

    // MultiCharEqSearcher::next and next_back finish updating char_indices before calling
    // char_eq.matches(c), while the haystack remains immutably borrowed. The CharIndices
    // contracts run with the real UTF-8 decoders in str::iter::verify's
    // check_char_indices_next_contract and check_char_indices_next_back_contract.
    // Its check_chars_next_refines_model and check_chars_next_back_refines_model
    // proofs establish refinement of the Chars stubs.
    // Stubbing only the Chars field executes the real CharIndices offset arithmetic and avoids
    // the verified stub's raw [usize; 3] havoc over NonNull<u8> under -Z valid-value-checks.
    fn check_call_point<const REVERSE: bool>() {
        let haystack = symbolic_haystack();
        let byte = probe(haystack);
        let (left, right) = window(haystack);
        if left < right {
            let bytes = &haystack.as_bytes()[left..right];
            kani::assume(if REVERSE { kani_utf8_back(bytes) } else { kani_utf8_front(bytes) });
        }
        let classifier = CallPointCheckEq { called: false, called_with: '\0' };
        let mut searcher = MultiCharEqPattern(classifier).into_searcher(haystack);
        set_multi_window(&mut searcher, (left, right));

        let step = if REVERSE { searcher.next_back() } else { searcher.next() };
        check_input(searcher.haystack(), haystack, byte);
        // The range endpoints and the recorded scalar's width fix the
        // final iterator state to the one established before classification.
        check_multi_step(&searcher, (left, right), step, REVERSE);
        let CallPointCheckEq { called, called_with } = searcher.char_eq;
        assert!(called == (left < right));
        if let SearchStep::Match(a, b) | SearchStep::Reject(a, b) = step {
            assert!(called && b - a == called_with.len_utf8());
        }
        kani::cover(called && called_with.len_utf8() > 1, "predicate receives a multibyte scalar");
    }

    #[kani::proof]
    #[kani::stub(<Chars as crate::iter::Iterator>::next, kani_chars_next)]
    fn check_multi_char_eq_next() {
        check_call_point::<false>();
    }

    #[kani::proof]
    #[kani::stub(<Chars as crate::iter::DoubleEndedIterator>::next_back, kani_chars_next_back)]
    fn check_multi_char_eq_next_back() {
        check_call_point::<true>();
    }

    // Challenge 20 Assumption 1 supplies the slice method's safety and correctness.
    // This model over-approximates nonempty membership. The separate
    // str::iter::verify::check_chars_next{,_back}_refines_model proofs
    // exercise the real validations::next_code_point{,_reverse} decoders.
    fn kani_char_slice_contains_model(slice: &[char], needle: &char) -> bool {
        assert!(slice.len() <= KANI_MAX_BYTES / size_of::<char>());
        // Keep the reads in MIR even though the Boolean over-approximates membership.
        let _ = crate::hint::black_box(*needle);
        if slice.is_empty() {
            return false;
        }
        let _ = crate::hint::black_box(slice[0]);
        let _ = crate::hint::black_box(slice[slice.len() - 1]);
        kani::any()
    }

    // Kani matches stubs against the generic definition of [T]::contains.
    fn kani_char_slice_contains_stub<T: PartialEq>(slice: &[T], needle: &T) -> bool {
        const {
            assert!(crate::intrinsics::reflection::type_id_eq(
                crate::mem::type_info::of::<T>(),
                crate::mem::type_info::of::<char>(),
            ));
        };
        // SAFETY: The compile-time assertion establishes that T is char.
        let slice = unsafe { &*(slice as *const [T] as *const [char]) };
        // SAFETY: The same type assertion applies to the element reference.
        let needle = unsafe { &*(needle as *const T as *const char) };
        kani_char_slice_contains_model(slice, needle)
    }

    fn symbolic_char_slice() -> (&'static [char], usize, bool) {
        const { assert!(size_of::<char>() == size_of::<u32>()) };
        let len: usize = kani::any_where(|&n| n <= KANI_MAX_BYTES / size_of::<char>());
        let pat_probe: usize = kani::any();
        if len == 0 {
            let dangling = kani::any();
            let slice = if dangling {
                // SAFETY: The pointer is non-null and aligned for an empty slice.
                unsafe { crate::slice::from_raw_parts(crate::ptr::NonNull::dangling().as_ptr(), 0) }
            } else {
                &[][..]
            };
            return (slice, pat_probe, dangling);
        }

        let data = kani_malloc(len * size_of::<char>()).cast::<u32>();
        // SAFETY: Kani's malloc provides aligned storage for len u32 values. The
        // proof models an initialized char slice and constrains every position it reads
        // to a valid scalar before creating the slice.
        unsafe {
            kani::assume(char::from_u32(*data).is_some());
            kani::assume(char::from_u32(*data.add(len - 1)).is_some());
            if pat_probe < len {
                kani::assume(char::from_u32(*data.add(pat_probe)).is_some());
            }
            (crate::slice::from_raw_parts(data.cast(), len), pat_probe, false)
        }
    }

    struct CharSetInput {
        haystack: &'static str,
        entry: (usize, usize),
        byte: (usize, Option<u8>),
    }

    impl CharSetInput {
        fn new() -> Self {
            let haystack = symbolic_haystack();
            Self { haystack, entry: window(haystack), byte: probe(haystack) }
        }

        fn check_haystack(&self, actual: &str) {
            check_input(actual, self.haystack, self.byte);
        }

        fn cover_clone_windows(&self) {
            kani::cover(self.haystack.is_empty(), "empty haystack");
            kani::cover(
                self.entry.0 < self.entry.1,
                "clone changes a nonempty window independently",
            );
            kani::cover(
                0 < self.entry.0
                    && self.entry.0 < self.entry.1
                    && self.entry.1 < self.haystack.len(),
                "window reached by consuming from both ends",
            );
            kani::cover(self.haystack.len() > u32::MAX as usize, "full-width haystack");
        }
    }

    trait MultiCharBacked<'a>: Searcher<'a> + ReverseSearcher<'a> + Clone {
        type Classifier: MultiCharEq;

        fn kani_inner(&self) -> &MultiCharEqSearcher<'a, Self::Classifier>;
        fn kani_inner_mut(&mut self) -> &mut MultiCharEqSearcher<'a, Self::Classifier>;
    }

    impl<'a, C: MultiCharEq + Clone> MultiCharBacked<'a> for MultiCharEqSearcher<'a, C> {
        type Classifier = C;

        fn kani_inner(&self) -> &MultiCharEqSearcher<'a, C> {
            self
        }

        fn kani_inner_mut(&mut self) -> &mut MultiCharEqSearcher<'a, C> {
            self
        }
    }

    macro_rules! impl_multi_char_backed {
        ([$($generics:tt)*] $searcher:ty, $classifier:ty) => {
            impl<$($generics)*> MultiCharBacked<'a> for $searcher {
                type Classifier = $classifier;

                fn kani_inner(&self) -> &MultiCharEqSearcher<'a, Self::Classifier> {
                    &self.0
                }

                fn kani_inner_mut(&mut self) -> &mut MultiCharEqSearcher<'a, Self::Classifier> {
                    &mut self.0
                }
            }
        };
    }

    impl_multi_char_backed!(['a, const N: usize] CharArraySearcher<'a, N>, [char; N]);
    impl_multi_char_backed!(['a, 'b, const N: usize] CharArrayRefSearcher<'a, 'b, N>, &'b [char; N]);
    impl_multi_char_backed!(['a, 'b] CharSliceSearcher<'a, 'b>, &'b [char]);
    impl_multi_char_backed!(['a, F: FnMut(char) -> bool + Clone] CharPredicateSearcher<'a, F>, F);

    fn verify_multi_init_and_clone<S: MultiCharBacked<'static>>(
        input: &CharSetInput,
        mut searcher: S,
        check_pattern: impl Fn(&S::Classifier),
    ) {
        input.check_haystack(searcher.haystack());
        assert!(check_multi_window(searcher.kani_inner()) == (0, input.haystack.len()));
        check_pattern(&searcher.kani_inner().char_eq);

        set_multi_window(searcher.kani_inner_mut(), input.entry);
        let mut cloned = searcher.clone();
        input.check_haystack(cloned.haystack());
        assert!(check_multi_window(cloned.kani_inner()) == input.entry);
        let exhausted = (input.entry.1, input.entry.1);
        set_multi_window(cloned.kani_inner_mut(), exhausted);
        assert!(check_multi_window(cloned.kani_inner()) == exhausted);
        assert!(check_multi_window(searcher.kani_inner()) == input.entry);
        input.check_haystack(searcher.haystack());
        check_pattern(&searcher.kani_inner().char_eq);
        check_pattern(&cloned.kani_inner().char_eq);
    }

    fn verify_multi_step<const REVERSE: bool, S: MultiCharBacked<'static>>(
        input: &CharSetInput,
        searcher: &mut S,
    ) {
        set_multi_window(searcher.kani_inner_mut(), input.entry);
        let result = if REVERSE { searcher.next_back() } else { searcher.next() };
        input.check_haystack(searcher.haystack());
        check_multi_step(searcher.kani_inner(), input.entry, result, REVERSE);
    }

    fn check_multi_default_result(
        input: &CharSetInput,
        searcher: &impl MultiCharBacked<'static>,
        range: Option<(usize, usize)>,
        reverse: bool,
    ) {
        input.check_haystack(searcher.haystack());
        check_default_range(
            input.haystack,
            input.entry,
            check_multi_window(searcher.kani_inner()),
            range,
            reverse,
        );
    }

    fn verify_multi_default<
        const REVERSE: bool,
        const REJECT: bool,
        S: MultiCharBacked<'static>,
    >(
        input: &CharSetInput,
        searcher: &mut S,
    ) {
        set_multi_window(searcher.kani_inner_mut(), input.entry);
        let range = match (REVERSE, REJECT) {
            (false, false) => searcher.next_match(),
            (true, false) => searcher.next_match_back(),
            (false, true) => searcher.next_reject(),
            (true, true) => searcher.next_reject_back(),
        };
        check_multi_default_result(input, searcher, range, REVERSE);
    }

    fn verify_multi_empty_match<const REVERSE: bool, S: MultiCharBacked<'static>>(
        input: &CharSetInput,
        searcher: &mut S,
    ) {
        input.check_haystack(searcher.haystack());
        assert!(check_multi_window(searcher.kani_inner()) == (0, input.haystack.len()));
        set_multi_window(searcher.kani_inner_mut(), input.entry);
        let range = if REVERSE { searcher.next_match_back() } else { searcher.next_match() };
        input.check_haystack(searcher.haystack());
        assert!(range.is_none());
        let (left, right) = input.entry;
        let exhausted = if REVERSE { left } else { right };
        assert!(check_multi_window(searcher.kani_inner()) == (exhausted, exhausted));
        kani::cover(left == right, "initially exhausted window");
        kani::cover(left < right, "empty pattern exhausts a nonempty window");
        kani::cover(right - left > u32::MAX as usize, "empty pattern exhausts a full-width window");
    }

    macro_rules! generate_multi_char_method_harnesses {
        (
            $(#[$next_attr:meta])* $next:ident, $(#[$next_back_attr:meta])* $next_back:ident,
            $(#[$next_match_attr:meta])* $next_match:ident,
            $(#[$next_match_back_attr:meta])* $next_match_back:ident,
            $(#[$next_reject_attr:meta])* $next_reject:ident,
            $(#[$next_reject_back_attr:meta])* $next_reject_back:ident;
            $($setup:tt)*
        ) => {
            generate_multi_char_method_harnesses!(
                @forward $(#[$next_attr])* $next verify_multi_step [] $($setup)*
            );
            generate_multi_char_method_harnesses!(
                @reverse $(#[$next_back_attr])* $next_back verify_multi_step [] $($setup)*
            );
            generate_multi_char_method_harnesses! {
                @default_loops
                $(#[$next_match_attr])* $next_match,
                $(#[$next_match_back_attr])* $next_match_back,
                $(#[$next_reject_attr])* $next_reject,
                $(#[$next_reject_back_attr])* $next_reject_back;
                $($setup)*
            }
        };
        (
            @default_loops
            $(#[$next_match_attr:meta])* $next_match:ident,
            $(#[$next_match_back_attr:meta])* $next_match_back:ident,
            $(#[$next_reject_attr:meta])* $next_reject:ident,
            $(#[$next_reject_back_attr:meta])* $next_reject_back:ident;
            $($setup:tt)*
        ) => {
            generate_multi_char_method_harnesses!(
                @forward $(#[$next_match_attr])* $next_match verify_multi_default [false] $($setup)*
            );
            generate_multi_char_method_harnesses!(
                @reverse $(#[$next_match_back_attr])* $next_match_back verify_multi_default [false] $($setup)*
            );
            generate_multi_char_method_harnesses!(
                @forward $(#[$next_reject_attr])* $next_reject verify_multi_default [true] $($setup)*
            );
            generate_multi_char_method_harnesses!(
                @reverse $(#[$next_reject_back_attr])* $next_reject_back verify_multi_default [true] $($setup)*
            );
        };
        (@forward $(#[$extra:meta])* $name:ident $verify:ident [$($flag:literal),*] $($setup:tt)*) => {
            generate_multi_char_method_harnesses! {
                @harness $(#[$extra])* $name $verify [false $(, $flag)*]
                #[kani::stub(<Chars as crate::iter::Iterator>::next, kani_chars_next)]
                $($setup)*
            }
        };
        (@reverse $(#[$extra:meta])* $name:ident $verify:ident [$($flag:literal),*] $($setup:tt)*) => {
            generate_multi_char_method_harnesses! {
                @harness $(#[$extra])* $name $verify [true $(, $flag)*]
                #[kani::stub(<Chars as crate::iter::DoubleEndedIterator>::next_back, kani_chars_next_back)]
                $($setup)*
            }
        };
        (
            @harness $(#[$extra:meta])* $name:ident $verify:ident [$($flag:literal),+]
            #[$direction_stub:meta] [$(#[$stub:meta])*] |$input:ident, $searcher:ident| {
                $($setup:tt)*
            } $(then $post:block)?
        ) => {
            #[kani::proof]
            $(#[$extra])*
            #[$direction_stub]
            $(#[$stub])*
            fn $name() {
                let $input = CharSetInput::new();
                $($setup)*
                $verify::<$($flag,)+ _>(&$input, &mut $searcher);
                $($post)?
            }
        };
    }

    macro_rules! generate_empty_char_set_harnesses {
        ($forward:ident, $reverse:ident; |$pattern:ident| $value:expr) => {
            generate_multi_char_method_harnesses! {
                @forward $forward verify_multi_empty_match []
                [#[kani::stub(<[char]>::contains, kani_char_slice_contains_stub)]]
                |input, searcher| {
                    let $pattern: [char; 0] = [];
                    let mut searcher = ($value).into_searcher(input.haystack);
                }
            }
            generate_multi_char_method_harnesses! {
                @reverse $reverse verify_multi_empty_match []
                [#[kani::stub(<[char]>::contains, kani_char_slice_contains_stub)]]
                |input, searcher| {
                    let $pattern: [char; 0] = [];
                    let mut searcher = ($value).into_searcher(input.haystack);
                }
            }
        };
    }

    generate_multi_char_method_harnesses! {
        @default_loops
        check_multi_char_eq_next_match, check_multi_char_eq_next_match_back,
        check_multi_char_eq_next_reject, check_multi_char_eq_next_reject_back;
        [] |input, searcher| {
            let mut searcher = MultiCharEqPattern(SymbolicMultiCharEq).into_searcher(input.haystack);
        }
    }

    fn symbolic_char_array() -> [char; 17] {
        crate::array::from_fn(|_| kani::any::<char>())
    }

    fn check_char_slice_pattern(
        actual: &[char],
        pat: &[char],
        pat_probe: usize,
        value: Option<char>,
    ) {
        assert!(crate::ptr::eq(actual, pat));
        assert!(actual.get(pat_probe).copied() == value);
    }

    #[kani::proof]
    fn check_char_array_into_searcher() {
        let input = CharSetInput::new();
        let pat = symbolic_char_array();
        let pat_probe: usize = kani::any_where(|&i| i < pat.len());
        let searcher = pat.into_searcher(input.haystack);
        verify_multi_init_and_clone(&input, searcher, |actual| {
            assert!(actual[pat_probe] == pat[pat_probe]);
        });
        input.cover_clone_windows();
    }

    generate_multi_char_method_harnesses! {
        check_char_array_next, check_char_array_next_back,
        check_char_array_next_match, check_char_array_next_match_back,
        check_char_array_next_reject, check_char_array_next_reject_back;
        [#[kani::stub(<[char]>::contains, kani_char_slice_contains_stub)]]
        |input, searcher| {
            let mut searcher = symbolic_char_array().into_searcher(input.haystack);
        }
    }

    #[kani::proof]
    #[kani::stub(<Chars as crate::iter::Iterator>::next, kani_chars_next)]
    #[kani::stub(<[char]>::contains, kani_char_slice_contains_stub)]
    fn check_char_array_small_into_searcher_and_next_match() {
        const { assert!(size_of::<[char; 3]>() < size_of::<crate::str::CharIndices<'_>>()) };
        let input = CharSetInput::new();
        let pat: [char; 3] = kani::any();
        let pat_probe: usize = kani::any_where(|&i| i < pat.len());
        let mut searcher = pat.into_searcher(input.haystack);
        input.check_haystack(searcher.haystack());
        assert!(check_multi_window(&searcher.0) == (0, input.haystack.len()));
        set_multi_window(&mut searcher.0, input.entry);
        let mut cloned = searcher.clone();
        input.check_haystack(cloned.haystack());
        assert!(check_multi_window(&cloned.0) == input.entry);

        let result = cloned.next_match();
        check_multi_default_result(&input, &cloned, result, false);
        assert!(check_multi_window(&searcher.0) == input.entry);
        assert!(searcher.0.char_eq[pat_probe] == pat[pat_probe]);
        assert!(cloned.0.char_eq[pat_probe] == pat[pat_probe]);
    }

    #[kani::proof]
    #[kani::stub(<Chars as crate::iter::DoubleEndedIterator>::next_back, kani_chars_next_back)]
    #[kani::stub(<[char]>::contains, kani_char_slice_contains_stub)]
    fn check_char_array_small_next_reject_back() {
        let input = CharSetInput::new();
        let pat: [char; 3] = kani::any();
        let pat_probe: usize = kani::any_where(|&i| i < pat.len());
        let mut searcher = pat.into_searcher(input.haystack);
        verify_multi_default::<true, true, _>(&input, &mut searcher);
        assert!(searcher.0.char_eq[pat_probe] == pat[pat_probe]);
    }

    generate_empty_char_set_harnesses! {
        check_char_array_empty_into_searcher_and_next_match, check_char_array_empty_next_match_back;
        |pat| pat
    }

    #[kani::proof]
    fn check_char_array_ref_into_searcher() {
        let input = CharSetInput::new();
        let pat = symbolic_char_array();
        let pat_probe: usize = kani::any_where(|&i| i < pat.len());
        let value = pat[pat_probe];
        let double_ref = kani::any();
        // Method lookup dereferences &&[char; 17] to the &[char; 17] Pattern impl.
        let searcher = if double_ref {
            (&&pat).into_searcher(input.haystack)
        } else {
            (&pat).into_searcher(input.haystack)
        };
        verify_multi_init_and_clone(&input, searcher, |actual| {
            assert!(crate::ptr::eq(*actual, &pat));
        });
        assert!(pat[pat_probe] == value);
        kani::cover(!double_ref && input.haystack.is_empty(), "array reference and empty haystack");
        kani::cover(
            double_ref && input.entry.0 < input.entry.1,
            "double reference and independent clone",
        );
        kani::cover(
            0 < input.entry.0
                && input.entry.0 < input.entry.1
                && input.entry.1 < input.haystack.len(),
            "window reached by consuming from both ends",
        );
        kani::cover(input.haystack.len() > u32::MAX as usize, "full-width haystack");
    }

    generate_multi_char_method_harnesses! {
        check_char_array_ref_next, check_char_array_ref_next_back,
        check_char_array_ref_next_match, check_char_array_ref_next_match_back,
        check_char_array_ref_next_reject,
        // MiniSat verifies this reverse default-loop harness well within the 600 s budget.
        #[kani::solver(minisat)]
        check_char_array_ref_next_reject_back;
        [#[kani::stub(<[char]>::contains, kani_char_slice_contains_stub)]]
        |input, searcher| {
            let pat = symbolic_char_array();
            let pat_probe: usize = kani::any_where(|&i| i < pat.len());
            let value = pat[pat_probe];
            let mut searcher = (&pat).into_searcher(input.haystack);
        } then {
            assert!(crate::ptr::eq(searcher.0.char_eq, &pat));
            assert!(pat[pat_probe] == value);
        }
    }

    generate_empty_char_set_harnesses! {
        check_char_array_ref_empty_into_searcher_and_next_match,
        check_char_array_ref_empty_next_match_back;
        |pat| &pat
    }

    #[kani::proof]
    fn check_char_slice_into_searcher() {
        let input = CharSetInput::new();
        let (pat, pat_probe, dangling) = symbolic_char_slice();
        let value = pat.get(pat_probe).copied();
        let searcher = pat.into_searcher(input.haystack);
        verify_multi_init_and_clone(&input, searcher, |actual| {
            check_char_slice_pattern(actual, pat, pat_probe, value);
        });
        kani::cover(pat.is_empty() && !dangling, "empty slice literal");
        kani::cover(pat.is_empty() && dangling, "empty slice with a dangling pointer");
        kani::cover(
            pat.len() > 16 && input.entry.0 < input.entry.1,
            "nonempty clone window and multi-block pattern",
        );
        kani::cover(pat.len() > u32::MAX as usize / 4, "full-width pattern allocation");
        kani::cover(
            pat.len() == KANI_MAX_BYTES / size_of::<char>()
                && input.haystack.len() == KANI_MAX_BYTES,
            "maximum pattern and haystack allocations together",
        );
    }

    generate_multi_char_method_harnesses! {
        check_char_slice_next, check_char_slice_next_back,
        check_char_slice_next_match, check_char_slice_next_match_back,
        check_char_slice_next_reject, check_char_slice_next_reject_back;
        [#[kani::stub(<[char]>::contains, kani_char_slice_contains_stub)]]
        |input, searcher| {
            let (pat, pat_probe, _) = symbolic_char_slice();
            let value = pat.get(pat_probe).copied();
            let mut searcher = pat.into_searcher(input.haystack);
        } then {
            check_char_slice_pattern(searcher.0.char_eq, pat, pat_probe, value);
        }
    }

    #[kani::proof]
    fn check_char_searcher_invariant_rejects_invalid_states() {
        let bytes = *b"\xc3\xa9x";
        let other_bytes = bytes;
        // SAFETY: Both arrays contain the fixed UTF-8 encoding of "éx".
        let (haystack, other) = unsafe {
            (crate::str::from_utf8_unchecked(&bytes), crate::str::from_utf8_unchecked(&other_bytes))
        };
        let initial = 'é'.into_searcher(haystack);
        assert!(initial.kani_is_valid());

        let crossed = CharSearcher { finger: haystack.len(), finger_back: 0, ..initial.clone() };
        assert!(!crossed.kani_is_valid());

        let outside = CharSearcher { finger_back: haystack.len() + 1, ..initial.clone() };
        assert!(!outside.kani_is_valid());

        let continuation = CharSearcher { finger: 1, ..initial.clone() };
        assert!(!continuation.kani_is_valid());
        assert!(!kani_valid_window(haystack, continuation.finger, continuation.finger_back));

        let bad_width = CharSearcher { utf8_size: 1, ..initial.clone() };
        assert!(!bad_width.kani_encoding_valid());
        assert!(!bad_width.kani_is_valid());
        let bad_bytes = CharSearcher { utf8_encoded: [0; 4], ..initial };
        assert!(!bad_bytes.kani_encoding_valid());
        assert!(!bad_bytes.kani_is_valid());

        assert!(haystack.len() == 3 && other.len() == 3);
        assert!(other.as_bytes()[0] == haystack.as_bytes()[0]);
        assert!(other.as_bytes()[1] == haystack.as_bytes()[1]);
        assert!(other.as_bytes()[2] == haystack.as_bytes()[2]);
        assert!(!crate::ptr::eq(other, haystack));
        kani::cover(true, "all malformed states and the separate allocation are checked");
    }

    #[kani::proof]
    fn check_char_predicate_mut_capture_into_searcher() {
        let haystack = symbolic_haystack();
        let (entry, byte) = (window(haystack), probe(haystack));
        let initial = kani::any::<u64>();
        let needle = kani::any::<char>();
        let mut counter = initial;
        let mut searcher = (|ch| {
            counter = counter.wrapping_add(1);
            ch == needle
        })
        .into_searcher(haystack);
        check_input(searcher.haystack(), haystack, byte);
        assert!(check_multi_window(&searcher.0) == (0, haystack.len()));
        set_multi_window(&mut searcher.0, entry);
        assert!(check_multi_window(&searcher.0) == entry);
        drop(searcher);
        assert!(counter == initial);
        kani::cover(haystack.is_empty(), "empty input");
        kani::cover(!haystack.is_empty(), "nonempty input");
        kani::cover(haystack.len() > u32::MAX as usize, "full-width input");
    }

    fn check_external_capture_step<const REVERSE: bool>() {
        let haystack = symbolic_haystack();
        let (entry, byte) = (window(haystack), probe(haystack));
        let needle = kani::any::<char>();
        let initial = kani::any::<u64>();
        let mut counter = initial;
        let mut searcher = (|ch| {
            counter = counter.wrapping_add(1);
            ch == needle
        })
        .into_searcher(haystack);
        set_multi_window(&mut searcher.0, entry);
        let step = if REVERSE { searcher.next_back() } else { searcher.next() };
        check_input(searcher.haystack(), haystack, byte);
        check_multi_step(&searcher.0, entry, step, REVERSE);
        drop(searcher);
        let called = entry.0 < entry.1;
        assert!(counter == initial.wrapping_add(called as u64));
        kani::cover(called && counter == 0, "external counter wraps after a predicate call");
    }

    #[kani::proof]
    #[kani::stub(<Chars as crate::iter::Iterator>::next, kani_chars_next)]
    fn check_char_predicate_mut_capture_next() {
        check_external_capture_step::<false>();
    }

    #[kani::proof]
    #[kani::stub(<Chars as crate::iter::DoubleEndedIterator>::next_back, kani_chars_next_back)]
    fn check_char_predicate_mut_capture_next_back() {
        check_external_capture_step::<true>();
    }

    fn stateful_predicate(initial: u64) -> impl FnMut(char) -> bool + Clone {
        let mut state =
            (initial, [initial.rotate_left(1), initial.rotate_left(13), initial.rotate_left(31)]);
        move |ch: char| {
            state.0 = state.0.wrapping_add(1);
            let (calls, salts) = state;
            let salt = salts[(ch.len_utf8() - 1) % salts.len()];
            ((calls ^ salt) % 2 == 0) ^ kani::any::<bool>()
        }
    }

    fn is_a(ch: char) -> bool {
        ch == 'a'
    }

    #[kani::proof]
    fn check_char_predicate_into_searcher() {
        let input = CharSetInput::new();
        let searcher = stateful_predicate(kani::any()).into_searcher(input.haystack);
        verify_multi_init_and_clone(&input, searcher, |_| {});
        input.cover_clone_windows();
    }

    generate_multi_char_method_harnesses! {
        check_char_predicate_next, check_char_predicate_next_back,
        check_char_predicate_next_match, check_char_predicate_next_match_back,
        check_char_predicate_next_reject, check_char_predicate_next_reject_back;
        [] |input, searcher| {
            let mut searcher = stateful_predicate(kani::any()).into_searcher(input.haystack);
        }
    }

    #[kani::proof]
    #[kani::stub(<Chars as crate::iter::Iterator>::next, kani_chars_next)]
    fn check_char_predicate_fn_item_next_match() {
        let input = CharSetInput::new();
        let mut searcher = is_a.into_searcher(input.haystack);
        input.check_haystack(searcher.haystack());
        assert!(check_multi_window(&searcher.0) == (0, input.haystack.len()));
        set_multi_window(&mut searcher.0, input.entry);
        let mut cloned = searcher.clone();
        input.check_haystack(cloned.haystack());
        assert!(check_multi_window(&cloned.0) == input.entry);
        verify_multi_default::<false, false, _>(&input, &mut cloned);
        assert!(check_multi_window(&searcher.0) == input.entry);
    }

    #[kani::proof]
    #[kani::stub(<Chars as crate::iter::DoubleEndedIterator>::next_back, kani_chars_next_back)]
    fn check_char_predicate_fn_item_next_reject_back() {
        let input = CharSetInput::new();
        let mut searcher = is_a.into_searcher(input.haystack);
        verify_multi_default::<true, true, _>(&input, &mut searcher);
    }
}
