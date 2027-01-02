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
#![cfg_attr(flux, flux::defs {
    use crate::flux_info::{two_way_period, utf8_len};

    // Challenge 21 invariant C combines Flux's valid_searcher with Kani's public_valid.
    // Flux checks bounds and arithmetic across 0..=isize::MAX without trusted annotations.
    // The sort of [u8] is its length (int), and the tuple in Option<(usize, usize)> has sort unit.
    fn valid_searcher(h: str, needle: str, state: StrSearcherImpl) -> bool {
        0 <= utf8_len(h) && utf8_len(h) <= isize::MAX &&
        0 <= utf8_len(needle) && utf8_len(needle) <= isize::MAX &&
        0 <= state.f && state.f <= utf8_len(h) && 0 <= state.e && state.e <= utf8_len(h) &&
        (if state.kind == 0 {
            utf8_len(needle) == 0 && (state.finished => state.f == utf8_len(h) || state.e == 0)
        } else {
            if state.kind == 1 { utf8_len(needle) == 1 && 0 <= state.byte && state.byte < 128 }
            else {
                state.kind == 2 && two_way_period(utf8_len(needle), state.c, state.d, state.p,
                                                 state.r, state.t, state.r == usize::MAX)
            }
        })
    }

    local qualifier SameText(a: str, b: str) { a == b }
})]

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
#[cfg_attr(flux, flux::refined_by(kind: int, start: int, end: int))]
pub enum SearchStep {
    /// Expresses that a match of the pattern has been found at
    /// `haystack[a..b]`.
    #[cfg_attr(flux, flux::variant((usize[@a], usize[@b]) -> SearchStep[1, a, b]))]
    Match(usize, usize),
    /// Expresses that `haystack[a..b]` has been rejected as a possible match
    /// of the pattern.
    ///
    /// Note that there might be more than one `Reject` between two `Match`es,
    /// there is no requirement for them to be combined into one.
    #[cfg_attr(flux, flux::variant((usize[@a], usize[@b]) -> SearchStep[2, a, b]))]
    Reject(usize, usize),
    /// Expresses that every byte of the haystack has been visited, ending
    /// the iteration.
    #[cfg_attr(flux, flux::variant(SearchStep[0, 0, 0]))]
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
#[cfg_attr(flux, flux::assoc(
    fn tracks_cursors() -> bool { false }
    fn haystack_of(s: Self) -> str { "" }
    fn valid(s: Self) -> bool { true }
    fn fw_cursor(s: Self) -> int { 0 }
))]
pub unsafe trait Searcher<'a> {
    /// Getter for the underlying string to be searched in
    ///
    /// # Guarantees
    ///
    /// Will always return the same [`&str`][str].
    #[cfg_attr(flux, flux::sig(fn(&Self[@s]) -> &str{h:
        <Self as Searcher>::tracks_cursors() => h == <Self as Searcher>::haystack_of(s)
    }))]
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
    #[cfg_attr(flux, flux::sig(fn(self: &mut Self[@before]) -> SearchStep{step:
        <Self as Searcher>::tracks_cursors() && step.kind != 0 =>
            0 <= step.start && step.start == <Self as Searcher>::fw_cursor(before) &&
            step.start <= step.end && step.end == <Self as Searcher>::fw_cursor(after) &&
            step.end <= crate::flux_info::utf8_len(<Self as Searcher>::haystack_of(before))
    } requires <Self as Searcher>::valid(before)
      ensures self: Self[#after], <Self as Searcher>::valid(after) &&
        <Self as Searcher>::haystack_of(after) == <Self as Searcher>::haystack_of(before) &&
        <Self as Searcher>::fw_cursor(before) <= <Self as Searcher>::fw_cursor(after)
    ))]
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
    #[cfg_attr(flux, flux::sig(fn(self: &mut Self[@before]) -> Option<(usize, usize)>
        requires <Self as Searcher>::valid(before)
        ensures self: Self[#after], <Self as Searcher>::valid(after) &&
            <Self as Searcher>::haystack_of(after) == <Self as Searcher>::haystack_of(before)
    ))]
    fn next_match(&mut self) -> Option<(usize, usize)> {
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
    #[cfg_attr(flux, flux::opts(check_overflow = "strict", scrape_quals = true))]
    #[cfg_attr(flux, flux::sig(fn(self: &mut Self[@before]) -> Option<(
        usize{a: <Self as Searcher>::tracks_cursors() =>
            <Self as Searcher>::fw_cursor(before) <= a && a <= <Self as Searcher>::fw_cursor(after)},
        usize{b: <Self as Searcher>::tracks_cursors() => b == <Self as Searcher>::fw_cursor(after) &&
            b <= crate::flux_info::utf8_len(<Self as Searcher>::haystack_of(before))}
    )> requires <Self as Searcher>::valid(before)
       ensures self: Self[#after], <Self as Searcher>::valid(after) &&
            <Self as Searcher>::haystack_of(after) == <Self as Searcher>::haystack_of(before) &&
            <Self as Searcher>::fw_cursor(before) <= <Self as Searcher>::fw_cursor(after)
    ))]
    fn next_reject(&mut self) -> Option<(usize, usize)> {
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
#[cfg_attr(flux, flux::assoc(fn bw_cursor(s: Self) -> int { 0 }))]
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
    #[cfg_attr(flux, flux::sig(fn(self: &mut Self[@before]) -> SearchStep{step:
        <Self as Searcher>::tracks_cursors() && step.kind != 0 =>
            0 <= step.start && step.start == <Self as ReverseSearcher>::bw_cursor(after) &&
            step.start <= step.end && step.end == <Self as ReverseSearcher>::bw_cursor(before) &&
            step.end <= crate::flux_info::utf8_len(<Self as Searcher>::haystack_of(before))
    } requires <Self as Searcher>::valid(before)
      ensures self: Self[#after], <Self as Searcher>::valid(after) &&
        <Self as Searcher>::haystack_of(after) == <Self as Searcher>::haystack_of(before) &&
        <Self as ReverseSearcher>::bw_cursor(after) <= <Self as ReverseSearcher>::bw_cursor(before)
    ))]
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
    #[cfg_attr(flux, flux::sig(fn(self: &mut Self[@before]) -> Option<(usize, usize)>
        requires <Self as Searcher>::valid(before)
        ensures self: Self[#after], <Self as Searcher>::valid(after) &&
            <Self as Searcher>::haystack_of(after) == <Self as Searcher>::haystack_of(before)
    ))]
    fn next_match_back(&mut self) -> Option<(usize, usize)> {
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
    #[cfg_attr(flux, flux::opts(check_overflow = "strict", scrape_quals = true))]
    #[cfg_attr(flux, flux::sig(fn(self: &mut Self[@before]) -> Option<(
        usize{a: <Self as Searcher>::tracks_cursors() => a == <Self as ReverseSearcher>::bw_cursor(after)},
        usize{b: <Self as Searcher>::tracks_cursors() =>
            <Self as ReverseSearcher>::bw_cursor(after) <= b && b <= <Self as ReverseSearcher>::bw_cursor(before) &&
            b <= crate::flux_info::utf8_len(<Self as Searcher>::haystack_of(before))}
    )> requires <Self as Searcher>::valid(before)
       ensures self: Self[#after], <Self as Searcher>::valid(after) &&
            <Self as Searcher>::haystack_of(after) == <Self as Searcher>::haystack_of(before) &&
            <Self as ReverseSearcher>::bw_cursor(after) <= <Self as ReverseSearcher>::bw_cursor(before)
    ))]
    fn next_reject_back(&mut self) -> Option<(usize, usize)> {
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

unsafe impl<'a> Searcher<'a> for CharSearcher<'a> {
    #[inline]
    fn haystack(&self) -> &'a str {
        self.haystack
    }
    #[inline]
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
#[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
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
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    #[cfg_attr(flux, flux::sig(fn(&str[@needle], &str[@h]) -> StrSearcher{out:
        out.h == h && out.needle == needle && valid_searcher(h, needle, out.state)
    }))]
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
#[cfg_attr(flux, flux::refined_by(h: str, needle: str, state: StrSearcherImpl))]
#[cfg_attr(flux, flux::invariant(valid_searcher(h, needle, state)))]
pub struct StrSearcher<'a, 'b> {
    #[cfg_attr(flux, flux::field(&str[h]))]
    haystack: &'a str,
    #[cfg_attr(flux, flux::field(&str[needle]))]
    needle: &'b str,

    #[cfg_attr(flux, flux::field(StrSearcherImpl[state]))]
    searcher: StrSearcherImpl,
}

#[derive(Clone, Debug)]
#[cfg_attr(flux, flux::refined_by(kind: int, f: int, e: int, finished: bool, byte: int,
                                c: int, d: int, p: int, r: int, t: int))]
enum StrSearcherImpl {
    #[cfg_attr(flux, flux::variant((EmptyNeedle[@s]) -> StrSearcherImpl[0, s.f, s.e, s.finished, 0, 0, 0, 0, 0, 0]))]
    Empty(EmptyNeedle),
    #[cfg_attr(flux, flux::variant((ByteNeedle[@s]) -> StrSearcherImpl[1, s.f, s.e, false, s.byte, 0, 0, 0, 0, 0]))]
    Byte(ByteNeedle),
    #[cfg_attr(flux, flux::variant((TwoWaySearcher[@s]) -> StrSearcherImpl[2, s.f, s.e, false, 0, s.c, s.d, s.p, s.r, s.t]))]
    TwoWay(TwoWaySearcher),
}

#[derive(Clone, Debug)]
#[cfg_attr(flux, flux::refined_by(f: int, e: int, finished: bool))]
struct EmptyNeedle {
    #[cfg_attr(flux, flux::field(usize[f]))]
    position: usize,
    #[cfg_attr(flux, flux::field(usize[e]))]
    end: usize,
    is_match_fw: bool,
    is_match_bw: bool,
    // Needed in case of an empty haystack, see #85462
    #[cfg_attr(flux, flux::field(bool[finished]))]
    is_finished: bool,
}

/// Fast searcher for a single-byte needle using `memchr`/`memrchr`.
#[derive(Clone, Debug)]
#[cfg_attr(flux, flux::refined_by(byte: int, f: int, e: int))]
struct ByteNeedle {
    #[cfg_attr(flux, flux::field(u8[byte]))]
    b: u8,
    /// Forward cursor: `haystack[..position]` has already been reported.
    #[cfg_attr(flux, flux::field(usize[f]))]
    position: usize,
    /// Backward cursor: `haystack[end..]` has already been reported.
    #[cfg_attr(flux, flux::field(usize[e]))]
    end: usize,
}

impl<'a, 'b> StrSearcher<'a, 'b> {
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    #[cfg_attr(flux, flux::sig(fn(&str[@h], &str[@needle]) -> StrSearcher{out:
        out.h == h && out.needle == needle && valid_searcher(h, needle, out.state)
    }))]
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

#[cfg_attr(flux, flux::opts(check_overflow = "strict", scrape_quals = true))]
#[cfg_attr(flux, flux::assoc(
    fn tracks_cursors() -> bool { true }
    fn haystack_of(s: Self) -> str { s.h }
    fn valid(s: Self) -> bool { valid_searcher(s.h, s.needle, s.state) }
    fn fw_cursor(s: Self) -> int { s.state.f }
))]
unsafe impl<'a, 'b> Searcher<'a> for StrSearcher<'a, 'b> {
    #[inline]
    #[cfg_attr(flux, flux::sig(fn(&Self[@s]) -> &str[s.h]))]
    #[cfg_attr(kani, kani::modifies())]
    #[cfg_attr(kani, kani::ensures(|&res| crate::ptr::eq(res, self.haystack)))]
    fn haystack(&self) -> &'a str {
        self.haystack
    }

    #[inline]
    #[cfg_attr(flux, flux::sig(fn(self: &mut Self[@s]) -> SearchStep{step:
        (step.kind != 0 => 0 <= step.start && step.start == s.state.f && step.start <= step.end &&
            step.end == out.state.f && step.end <= utf8_len(s.h)) &&
        (step.kind == 0 => (out.state.kind == 0 && out.state.finished) || out.state.f == utf8_len(s.h))
    } ensures self: Self[#out], out.h == s.h && out.needle == s.needle &&
        valid_searcher(out.h, out.needle, out.state) && s.state.f <= out.state.f
    ))]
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
    #[cfg_attr(flux, flux::qualifiers(SameText))]
    #[cfg_attr(flux, flux::sig(fn(self: &mut Self[@s]) -> Option<(
        usize{a: s.state.kind != 2 => s.state.f <= a && a <= out.state.f},
        usize{b: s.state.kind != 2 => b == out.state.f && b <= utf8_len(s.h)}
    )>{opt:
        (!opt.is_some => (out.state.kind == 0 && out.state.finished) || out.state.f == utf8_len(s.h)) &&
        (opt.is_some && s.state.kind == 2 => s.state.f + utf8_len(s.needle) <= out.state.f &&
            out.state.f <= utf8_len(s.h))
    }
        ensures self: Self[#out], out.h == s.h && out.needle == s.needle &&
            valid_searcher(out.h, out.needle, out.state) && s.state.f <= out.state.f
    ))]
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

#[cfg_attr(flux, flux::opts(check_overflow = "strict", scrape_quals = true))]
#[cfg_attr(flux, flux::assoc(fn bw_cursor(s: Self) -> int { s.state.e }))]
unsafe impl<'a, 'b> ReverseSearcher<'a> for StrSearcher<'a, 'b> {
    #[inline]
    #[cfg_attr(flux, flux::sig(fn(self: &mut Self[@s]) -> SearchStep{step:
        (step.kind != 0 => 0 <= step.start && step.start == out.state.e &&
            step.start <= step.end && step.end == s.state.e && step.end <= utf8_len(s.h)) &&
        (step.kind == 0 => (out.state.kind == 0 && out.state.finished) || out.state.e == 0)
    } ensures self: Self[#out], out.h == s.h && out.needle == s.needle &&
        valid_searcher(out.h, out.needle, out.state) && out.state.e <= s.state.e
    ))]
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
    #[cfg_attr(flux, flux::qualifiers(SameText))]
    #[cfg_attr(flux, flux::sig(fn(self: &mut Self[@s]) -> Option<(
        usize{a: s.state.kind != 2 => a == out.state.e},
        usize{b: s.state.kind != 2 => out.state.e <= b && b <= s.state.e}
    )>{opt:
        (!opt.is_some => (out.state.kind == 0 && out.state.finished) || out.state.e == 0) &&
        (opt.is_some && s.state.kind == 2 => out.state.e + utf8_len(s.needle) <= s.state.e)
    }
        ensures self: Self[#out], out.h == s.h && out.needle == s.needle &&
            valid_searcher(out.h, out.needle, out.state) && out.state.e <= s.state.e
    ))]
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
#[cfg_attr(flux, flux::refined_by(c: int, d: int, p: int, f: int, e: int, r: int, t: int))]
struct TwoWaySearcher {
    // constants
    /// critical factorization index
    #[cfg_attr(flux, flux::field(usize[c]))]
    crit_pos: usize,
    /// critical factorization index for reversed needle
    #[cfg_attr(flux, flux::field(usize[d]))]
    crit_pos_back: usize,
    #[cfg_attr(flux, flux::field(usize[p]))]
    period: usize,
    /// `byteset` is an extension (not part of the two way algorithm);
    /// it's a 64-bit "fingerprint" where each set bit `j` corresponds
    /// to a (byte & 63) == j present in the needle.
    byteset: u64,

    // variables
    #[cfg_attr(flux, flux::field(usize[f]))]
    position: usize,
    #[cfg_attr(flux, flux::field(usize[e]))]
    end: usize,
    /// index into needle before which we have already matched
    #[cfg_attr(flux, flux::field(usize[r]))]
    memory: usize,
    /// index into needle after which we have already matched
    #[cfg_attr(flux, flux::field(usize[t]))]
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
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    #[cfg_attr(flux, flux::sig(fn(&[u8][@m], usize[@n]) -> Self{out:
        out.f == 0 && out.e == n &&
        crate::flux_info::two_way_period(m, out.c, out.d, out.p, out.r, out.t, out.r == usize::MAX)
    } requires 2 <= m))]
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
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    fn byteset_create(bytes: &[u8]) -> u64 {
        bytes.iter().fold(0, |a, &b| (1 << (b & 0x3f)) | a)
    }

    #[inline]
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    #[cfg_attr(kani, kani::modifies())]
    #[cfg_attr(kani, kani::ensures(|&res| ((byte & 0x3f) as usize) < 64
        && res == ((self.byteset & (1u64 << ((byte & 0x3f) as usize))) != 0)
    ))]
    fn byteset_contains(&self, byte: u8) -> bool {
        (self.byteset >> ((byte & 0x3f) as usize)) & 1 != 0
    }

    // One of the main ideas of Two-Way is that we factorize the needle into
    // two halves, (u, v), and begin trying to find v in the haystack by scanning
    // left to right. If v matches, we try to match u by scanning right to left.
    // How far we can jump when we encounter a mismatch is all based on the fact
    // that (u, v) is a critical factorization for the needle.
    #[inline]
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    #[cfg_attr(flux, flux::qualifiers(crate::flux_info::ForwardCache))]
    #[cfg_attr(flux, flux::sig(fn(self: &mut Self[@s], &[u8][@n], &[u8][@m], bool[@long]) -> S::Output{step:
        (<S as TwoWayStrategy>::has_endpoints() =>
            ((<S as TwoWayStrategy>::kind(step) == 1 &&
                s.f <= <S as TwoWayStrategy>::start(step) &&
                <S as TwoWayStrategy>::start(step) + m == <S as TwoWayStrategy>::end(step)) ||
             (<S as TwoWayStrategy>::kind(step) == 2 && <S as TwoWayStrategy>::start(step) == s.f)) &&
            <S as TwoWayStrategy>::end(step) == out.f &&
            (<S as TwoWayStrategy>::early_reject() => <S as TwoWayStrategy>::start(step) == s.f)) &&
        (<S as TwoWayStrategy>::is_match_only() && !<S as TwoWayStrategy>::early_reject() =>
            (if <S as TwoWayStrategy>::matched(step) { s.f + m <= out.f && out.f <= n } else { out.f == n }))
    }
        requires s.f <= n && s.e <= n && n <= isize::MAX,
                 crate::flux_info::two_way_period(m, s.c, s.d, s.p, s.r, s.t, long)
        ensures self: Self[#out], out.c == s.c && out.d == s.d && out.p == s.p &&
            s.f <= out.f && out.f <= n && out.e == s.e && out.t == s.t &&
            crate::flux_info::two_way_period(m, out.c, out.d, out.p, out.r, out.t, long)
    ))]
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
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    #[cfg_attr(flux, flux::qualifiers(crate::flux_info::BackwardCache))]
    #[cfg_attr(flux, flux::sig(fn(self: &mut Self[@s], &[u8][@n], &[u8][@m], bool[@long]) -> S::Output{step:
        (<S as TwoWayStrategy>::has_endpoints() =>
            ((<S as TwoWayStrategy>::kind(step) == 1 &&
                <S as TwoWayStrategy>::start(step) + m == <S as TwoWayStrategy>::end(step)) ||
             (<S as TwoWayStrategy>::kind(step) == 2 && <S as TwoWayStrategy>::end(step) == s.e)) &&
            <S as TwoWayStrategy>::start(step) == out.e && <S as TwoWayStrategy>::end(step) <= s.e &&
            (<S as TwoWayStrategy>::early_reject() => <S as TwoWayStrategy>::end(step) == s.e)) &&
        (<S as TwoWayStrategy>::is_match_only() && !<S as TwoWayStrategy>::early_reject() =>
            (if <S as TwoWayStrategy>::matched(step) { out.e + m <= s.e } else { out.e == 0 }))
    }
        requires s.f <= n && s.e <= n && n <= isize::MAX,
                 crate::flux_info::two_way_period(m, s.c, s.d, s.p, s.r, s.t, long)
        ensures self: Self[#out], out.c == s.c && out.d == s.d && out.p == s.p &&
            out.f == s.f && 0 <= out.e && out.e <= s.e && out.r == s.r &&
            crate::flux_info::two_way_period(m, out.c, out.d, out.p, out.r, out.t, long)
    ))]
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
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    #[cfg_attr(flux, flux::qualifiers(crate::flux_info::SuffixPeriodFits))]
    #[cfg_attr(flux, flux::sig(fn(&[u8][@n], bool) -> (usize[#left], usize{p: 0 < p && left + p <= n})
        requires 1 <= n
    ))]
    fn maximal_suffix(arr: &[u8], order_greater: bool) -> (usize, usize) {
        let mut left = 0; // Corresponds to i in the paper
        let mut right = 1; // Corresponds to j in the paper
        let mut offset = 0; // Corresponds to k in the paper, but starting at 0
        // to match 0-based indexing.
        let mut period = 1; // Corresponds to p in the paper

        #[cfg_attr(kani, kani::loop_invariant({
            let small_trace = on_entry(verify::small_suffix_trace(arr, order_greater, false));
            let n = on_entry(arr.len());
            left < right && offset < period && period <= right - left
                && right <= n && offset <= n - right
                && (n > verify::SMALL_NEEDLE_MAX
                    || small_trace.0[left + right + offset - 1]
                        == verify::encode_suffix_state!(left, right, offset, period))
        }))]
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
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    #[cfg_attr(flux, flux::qualifiers(crate::flux_info::SuffixPeriodFits))]
    #[cfg_attr(flux, flux::sig(fn(&[u8][@n], usize, bool) -> usize{left: left < n}
        requires 1 <= n
    ))]
    fn reverse_maximal_suffix(arr: &[u8], known_period: usize, order_greater: bool) -> usize {
        let mut left = 0; // Corresponds to i in the paper
        let mut right = 1; // Corresponds to j in the paper
        let mut offset = 0; // Corresponds to k in the paper, but starting at 0
        // to match 0-based indexing.
        let mut period = 1; // Corresponds to p in the paper
        let n = arr.len();

        #[cfg_attr(kani, kani::loop_invariant({
            let small_trace = on_entry(verify::small_suffix_trace(arr, order_greater, true));
            left < right && offset < period && period <= right - left
                && right <= n && offset <= n - right
                && (n > verify::SMALL_NEEDLE_MAX
                    || small_trace.0[left + right + offset - 1]
                        == verify::encode_suffix_state!(left, right, offset, period))
        }))]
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
#[cfg_attr(flux, flux::assoc(
    fn has_endpoints() -> bool { false }
    fn is_match_only() -> bool { false }
    fn early_reject() -> bool { false }
    fn matched(step: Self::Output) -> bool { false }
    fn kind(step: Self::Output) -> int { 0 }
    fn start(step: Self::Output) -> int { 0 }
    fn end(step: Self::Output) -> int { 0 }
))]
trait TwoWayStrategy {
    type Output;
    #[cfg_attr(flux, flux::sig(fn() -> bool[<Self as TwoWayStrategy>::early_reject()]))]
    fn use_early_reject() -> bool;
    #[cfg_attr(flux, flux::sig(fn(usize[@a], b: usize{a <= b && b <= isize::MAX}) -> Self::Output{step:
        (<Self as TwoWayStrategy>::has_endpoints() =>
            <Self as TwoWayStrategy>::kind(step) == 2 &&
            <Self as TwoWayStrategy>::start(step) == a && <Self as TwoWayStrategy>::end(step) == b) &&
        (<Self as TwoWayStrategy>::is_match_only() => !<Self as TwoWayStrategy>::matched(step))
    }))]
    fn rejecting(a: usize, b: usize) -> Self::Output;
    #[cfg_attr(flux, flux::sig(fn(usize[@a], b: usize{a + 2 <= b && b <= isize::MAX}) -> Self::Output{step:
        (<Self as TwoWayStrategy>::has_endpoints() =>
            <Self as TwoWayStrategy>::kind(step) == 1 &&
            <Self as TwoWayStrategy>::start(step) == a && <Self as TwoWayStrategy>::end(step) == b) &&
        (<Self as TwoWayStrategy>::is_match_only() => <Self as TwoWayStrategy>::matched(step))
    }))]
    fn matching(a: usize, b: usize) -> Self::Output;
}

/// Skip to match intervals as quickly as possible
enum MatchOnly {}

#[cfg_attr(flux, flux::assoc(
    fn is_match_only() -> bool { true }
    fn matched(step: Option) -> bool { step.is_some }
))]
impl TwoWayStrategy for MatchOnly {
    type Output = Option<(usize, usize)>;

    #[inline]
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    #[cfg_attr(flux, flux::sig(fn() -> bool[false]))]
    fn use_early_reject() -> bool {
        false
    }
    #[inline]
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    #[cfg_attr(flux, flux::sig(fn(usize[@a], b: usize{a <= b && b <= isize::MAX}) -> Self::Output[false]))]
    fn rejecting(_a: usize, _b: usize) -> Self::Output {
        None
    }
    #[inline]
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    #[cfg_attr(flux, flux::sig(fn(usize[@a], b: usize{a + 2 <= b && b <= isize::MAX}) -> Self::Output[true]))]
    fn matching(a: usize, b: usize) -> Self::Output {
        Some((a, b))
    }
}

/// Emit Rejects regularly
enum RejectAndMatch {}

#[cfg_attr(flux, flux::assoc(
    fn has_endpoints() -> bool { true }
    fn early_reject() -> bool { true }
    fn kind(step: SearchStep) -> int { step.kind }
    fn start(step: SearchStep) -> int { step.start }
    fn end(step: SearchStep) -> int { step.end }
))]
impl TwoWayStrategy for RejectAndMatch {
    type Output = SearchStep;

    #[inline]
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    #[cfg_attr(flux, flux::sig(fn() -> bool[true]))]
    fn use_early_reject() -> bool {
        true
    }
    #[inline]
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    #[cfg_attr(flux, flux::sig(fn(usize[@a], b: usize{a <= b && b <= isize::MAX}) -> Self::Output[2, a, b]))]
    fn rejecting(a: usize, b: usize) -> Self::Output {
        SearchStep::Reject(a, b)
    }
    #[inline]
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    #[cfg_attr(flux, flux::sig(fn(usize[@a], b: usize{a + 2 <= b && b <= isize::MAX}) -> Self::Output[1, a, b]))]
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

// Challenge 21 splits invariant C across Stock Flux and Stock Kani:
// - Flux proves 0..=isize::MAX memory safety, strict overflow-freedom, cursor
//   monotonicity, step adjacency, and Done/None exhaustion across all 17 functions.
// - Kani proves 0..=isize::MAX loop-free UTF-8 match-edge, short-period cache, and
//   MatchOnly endpoint-bridge theorems, 0..=2^51 - 1 pointer identity (#753) and
//   Empty/Byte/char-boundary contracts, and dual-window Two-Way / next_match steps.
#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
pub mod verify {
    use super::*;
    use crate::{ptr, str};

    pub(super) const SMALL_NEEDLE_MAX: usize = 8;
    const SMALL_SUFFIX_STATES: usize = 2 * SMALL_NEEDLE_MAX - 1;
    const _: () = assert!(SMALL_SUFFIX_STATES < 16);

    macro_rules! encode_suffix_state {
        ($left:expr, $right:expr, $offset:expr, $period:expr) => {
            // Each constructor fixture field fits in four bits.
            ($left as u16)
                | (($right as u16) << 4)
                | (($offset as u16) << 8)
                | (($period as u16) << 12)
        };
    }
    pub(super) use encode_suffix_state;

    #[derive(Clone, Copy)]
    pub(super) struct SmallSuffixTrace(pub(super) [u16; SMALL_SUFFIX_STATES]);

    impl SmallSuffixTrace {
        fn record(
            &mut self,
            state: &mut (u8, u8, u8, u8),
            arr: &[u8],
            order_greater: bool,
            reverse: bool,
        ) -> bool {
            let (left, right, offset, period) = *state;
            let index = right + offset;
            let len = arr.len() as u8;
            self.0[usize::from(left + index - 1)] =
                encode_suffix_state!(left, right, offset, period);
            if index == len {
                return false;
            }
            let other = left + offset;
            let (a, b) = if reverse { (len - index - 1, len - other - 1) } else { (index, other) };
            let (a, b) = (arr[usize::from(a)], arr[usize::from(b)]);
            *state = if (a < b && !order_greater) || (a > b && order_greater) {
                (left, index + 1, 0, index + 1 - left)
            } else if a != b {
                (right, right + 1, 0, 1)
            } else if offset + 1 == period {
                (left, index + 1, 0, period)
            } else {
                (left, right, offset + 1, period)
            };
            true
        }
    }

    pub(super) fn small_suffix_trace(
        arr: &[u8],
        order_greater: bool,
        reverse: bool,
    ) -> SmallSuffixTrace {
        let mut trace = SmallSuffixTrace([0; SMALL_SUFFIX_STATES]);
        if arr.is_empty() || arr.len() > SMALL_NEEDLE_MAX {
            return trace;
        }
        // left + right + offset increases even when a restart resets offset.
        // Unroll statically so callers with tight unwind bounds do not truncate
        // 15-step suffix traces, while checking the step count at compile time.
        let mut state = (0, 1, 0, 1);
        macro_rules! record_steps {
            ($($step:literal),+ $(,)?) => {{
                const COUNT: usize = [$($step),+].len();
                const _: () = assert!(COUNT == SMALL_SUFFIX_STATES);
                $(
                    let _ = $step;
                    if !trace.record(&mut state, arr, order_greater, reverse) {
                        return trace;
                    }
                )+
            }};
        }
        record_steps!(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14);
        trace
    }

    // CBMC's 64-bit pointers reserve 12 bits for the object identifier.
    const MAX_MODEL_LEN: usize = (1 << 51) - 1;

    unsafe extern "C" {
        fn malloc(size: usize) -> *mut u8;
        fn free(ptr: *mut u8);
    }

    fn symbolic_scalar() -> ([u8; 4], usize) {
        let bytes: [u8; 4] = kani::any();
        let [lead, second, third, fourth] = bytes;
        let continuation = |byte| (0x80..=0xbf).contains(&byte);
        // RFC 3629 excludes overlong encodings, surrogates, and values above U+10FFFF.
        let width = match lead {
            0x00..=0x7f => 1,
            0xc2..=0xdf => {
                kani::assume(continuation(second));
                2
            }
            0xe0..=0xef => {
                kani::assume(continuation(second) && continuation(third));
                kani::assume(lead != 0xe0 || second >= 0xa0);
                kani::assume(lead != 0xed || second <= 0x9f);
                3
            }
            _ => {
                kani::assume((0xf0..=0xf4).contains(&lead));
                kani::assume(continuation(second) && continuation(third) && continuation(fourth));
                kani::assume(lead != 0xf0 || second >= 0x90);
                kani::assume(lead != 0xf4 || second <= 0x8f);
                4
            }
        };
        (bytes, width)
    }

    struct Utf8Buffer {
        ptr: *mut u8,
        len: usize,
        written: usize,
    }

    impl Utf8Buffer {
        fn new(len: usize, ascii: u8) -> Self {
            assert!(len <= MAX_MODEL_LEN && ascii < 0x80);
            let ptr = if len == 0 {
                ptr::NonNull::<u8>::dangling().as_ptr()
            } else {
                // SAFETY: malloc supplies storage for len consecutive bytes on success.
                let ptr = unsafe { malloc(len) };
                kani::assume(!ptr.is_null());
                // SAFETY: the allocation is fresh and every byte is initialized as ASCII.
                unsafe { ptr::write_bytes(ptr, ascii, len) };
                ptr
            };
            Self { ptr, len, written: 0 }
        }

        fn symbolic() -> Self {
            let (len, ascii): (usize, u8) = kani::any();
            Self::new(len & MAX_MODEL_LEN, ascii & 0x7f)
        }

        fn insert(&mut self, start: usize, (bytes, width): ([u8; 4], usize)) {
            assert!(self.written <= start && start <= self.len && width <= self.len - start);
            // SAFETY: the destination lies in the allocation beyond all previous
            // insertions, and each store is guarded by the scalar's encoded width.
            unsafe {
                let dst = self.ptr.add(start);
                dst.write(bytes[0]);
                if width >= 2 {
                    dst.add(1).write(bytes[1]);
                }
                if width >= 3 {
                    dst.add(2).write(bytes[2]);
                }
                if width == 4 {
                    dst.add(3).write(bytes[3]);
                }
            }
            self.written = start + width;
        }

        fn insert_symbolic(&mut self) -> Option<(usize, usize)> {
            if kani::any() {
                let start = kani::any::<usize>() & MAX_MODEL_LEN;
                let scalar = symbolic_scalar();
                kani::assume(self.written <= start && start <= self.len);
                kani::assume(scalar.1 <= self.len - start);
                self.insert(start, scalar);
                Some((start, self.written))
            } else {
                None
            }
        }

        fn as_str(&self) -> &str {
            // SAFETY: all bytes are initialized. Insertion replaces disjoint ASCII
            // ranges with whole scalars, so the entire allocation remains UTF-8.
            unsafe { str::from_utf8_unchecked(crate::slice::from_raw_parts(self.ptr, self.len)) }
        }
    }

    impl Drop for Utf8Buffer {
        fn drop(&mut self) {
            if self.len != 0 {
                // SAFETY: this buffer uniquely owns the original malloc pointer.
                unsafe { free(self.ptr) };
            }
        }
    }

    fn model_utf8() -> Utf8Buffer {
        // The length and scalar offset are symbolic. The rest of the buffer is ASCII.
        let mut buffer = Utf8Buffer::symbolic();
        let _ = buffer.insert_symbolic();
        buffer
    }

    #[kani::proof]
    fn check_str_searcher_utf8_match_edges() {
        let (n, m, pos): (usize, usize, usize) = kani::any();
        kani::assume(n <= isize::MAX as usize && pos <= n && 0 < m && m <= n - pos);

        let (first, last, h_first, h_last): (char, char, char, char) = kani::any();
        let (mut first_bytes, mut last_bytes) = ([0; 4], [0; 4]);
        let (mut h_first_bytes, mut h_last_bytes) = ([0; 4], [0; 4]);
        let first = first.encode_utf8(&mut first_bytes);
        let last = last.encode_utf8(&mut last_bytes);
        let h_first = h_first.encode_utf8(&mut h_first_bytes);
        let h_last = h_last.encode_utf8(&mut h_last_bytes);
        kani::assume(first.len() <= m && last.len() <= m);
        let tail = last.as_bytes();
        let q = m - tail.len();
        let (h_first_offset, h_last_offset): (usize, usize) = kani::any();
        kani::assume(h_first_offset < h_first.len() && h_last_offset < h_last.len());
        kani::assume(first.as_bytes()[0] == h_first.as_bytes()[h_first_offset]);
        kani::assume(tail[0] == h_last.as_bytes()[h_last_offset]);

        assert!(h_first.is_char_boundary(h_first_offset));
        assert!(h_last.is_char_boundary(h_last_offset));
        assert_eq!(h_last.len(), m - q);
        assert_eq!(pos + q + h_last.len(), pos + m);
        assert!(pos + m <= n && h_last.is_char_boundary(h_last.len()));
        if m == 1 {
            assert!(first.as_bytes()[0] < 0x80 && h_first.len() == 1);
            assert!(h_first.is_char_boundary(1));
        }
        kani::cover(m - q == 4, "match ends in a four-byte scalar");
        kani::cover(pos > 1 << 40, "match at a large index");
        kani::cover(pos + m == n, "match ends at the haystack end");
    }

    #[kani::proof]
    #[kani::stub_verified(str::ceil_char_boundary)]
    fn check_str_searcher_short_period_cache_fwd() {
        let (n, m, p, pos): (usize, usize, usize, usize) = kani::any();
        kani::assume(n <= isize::MAX as usize && pos <= n && 0 < p && p < m && m <= n - pos);

        let (first, last, at_period, h_at_period): (char, char, char, char) = kani::any();
        let (mut first_bytes, mut last_bytes, mut at_period_bytes, mut h_bytes) =
            ([0; 4], [0; 4], [0; 4], [0; 4]);
        let first = first.encode_utf8(&mut first_bytes);
        let last = last.encode_utf8(&mut last_bytes);
        let at_period = at_period.encode_utf8(&mut at_period_bytes);
        let h_at_period = h_at_period.encode_utf8(&mut h_bytes);
        let (needle_offset, haystack_offset): (usize, usize) = kani::any();
        kani::assume(needle_offset < at_period.len() && haystack_offset < h_at_period.len());
        kani::assume(first.len() <= m && last.len() <= m);
        let tail = last.as_bytes();
        let q = m - tail.len();

        // These are the only two byte equalities needed from Period(N, p).
        kani::assume(first.as_bytes()[0] == at_period.as_bytes()[needle_offset]);
        kani::assume(q >= m - p || tail[p] == tail[0]);
        kani::assume(
            at_period.as_bytes()[needle_offset] == h_at_period.as_bytes()[haystack_offset],
        );

        assert!(at_period.is_char_boundary(needle_offset) && q >= m - p);
        assert!(pos + p < n);
        if h_at_period.is_char_boundary(haystack_offset) {
            assert_eq!(h_at_period.ceil_char_boundary(haystack_offset), haystack_offset);
        } else {
            panic!("the matched lead byte must lie on a character boundary");
        }
        kani::cover(last.len() == 4 && q == m - p, "period starts the last four-byte scalar");
        kani::cover(pos > 1 << 40 && m < n - pos, "active cache at a large index");
    }

    #[kani::proof]
    fn check_str_searcher_short_period_cache_back() {
        let (n, m, p, end): (usize, usize, usize, usize) = kani::any();
        kani::assume(n <= isize::MAX as usize && m <= isize::MAX as usize && end <= n);
        if end < m {
            assert!(end.wrapping_sub(m) >= n);
            kani::cover(end == 0 && m > 1 << 40, "large subtraction wraps outside the haystack");
            return;
        }

        kani::assume(0 < p && p < m);
        let (scalar, shifted, h_scalar): (char, char, char) = kani::any();
        let (mut bytes, mut shifted_bytes, mut h_bytes) = ([0; 4], [0; 4], [0; 4]);
        let scalar = scalar.encode_utf8(&mut bytes);
        let shifted = shifted.encode_utf8(&mut shifted_bytes);
        let h_scalar = h_scalar.encode_utf8(&mut h_bytes);
        let (offset, h_offset): (usize, usize) = kani::any();
        kani::assume(offset < scalar.len() && offset <= m - p && h_offset < h_scalar.len());
        if offset != 0 {
            // The scalar starting at m - p - offset has its lead byte repeated
            // at m - offset by Period(N, p). Its shifted copy must fit in N.
            kani::assume(scalar.as_bytes()[0] == shifted.as_bytes()[0]);
            kani::assume(shifted.len() <= offset);
        }
        kani::assume(scalar.as_bytes()[offset] == h_scalar.as_bytes()[h_offset]);
        assert!(scalar.is_char_boundary(offset));
        assert!(h_scalar.is_char_boundary(h_offset) && end - p < n);
        assert_eq!(h_scalar.floor_char_boundary(h_offset), h_offset);
        kani::cover(end > 1 << 40 && p == 1, "active reverse cache at a large index");
        kani::cover(scalar.len() == 4, "reverse cache lands on a four-byte scalar");
    }

    fn candidate_state(h: &str, needle: &str, long: bool) -> TwoWaySearcher {
        let m = needle.len();
        kani::assume(m >= 2);
        let c = usize::from(kani::any::<u8>() & 7);
        let (c, d, p, memory, memory_back) = if long {
            kani::assume(c > 0 && c < m);
            (c, c, cmp::max(c, m - c) + 1, usize::MAX, usize::MAX)
        } else {
            let p = usize::from(kani::any::<u8>() & 7);
            kani::assume(1 <= p && p <= m);
            let d = usize::from(kani::any::<u8>() & 7);
            kani::assume(m - p < d && d <= m);
            let memory = if kani::any() { 0 } else { m - p };
            let memory_back = if kani::any() { m } else { p };
            (c, d, p, memory, memory_back)
        };
        let position = kani::any::<usize>() & MAX_MODEL_LEN;
        let end = kani::any::<usize>() & MAX_MODEL_LEN;
        kani::assume(position <= h.len() && end <= h.len());
        TwoWaySearcher {
            crit_pos: c,
            crit_pos_back: d,
            period: p,
            byteset: kani::any(),
            position,
            end,
            memory,
            memory_back,
        }
    }

    /// State invariant for byte-level steps, including UTF-8 boundaries for live caches.
    /// The match-edge and short-period cache theorems cover `0..=isize::MAX` with
    /// loop-free byte and arithmetic checks. Forward cache repair also checks a
    /// `ceil_char_boundary` scan bounded by three UTF-8 continuation bytes.
    fn raw_valid(s: &TwoWaySearcher, h: &str, needle: &str, long: bool) -> bool {
        let (n, m) = (h.len(), needle.len());
        let (c, d, p) = (s.crit_pos, s.crit_pos_back, s.period);
        if m < 2 || s.position > n || s.end > n || c >= m || d > m {
            return false;
        }
        if long {
            c > 0
                && d == c
                && p == cmp::max(c, m - c) + 1
                && s.memory == usize::MAX
                && s.memory_back == usize::MAX
        } else {
            c < p
                && p <= m - c
                && m - d < p
                && needle.is_char_boundary(p)
                && needle.is_char_boundary(m - p)
                && (s.memory == 0 || s.memory == m - p)
                && (s.memory_back == p || s.memory_back == m)
                && (s.memory == 0 || m > n - s.position || h.is_char_boundary(s.position))
                && (s.memory_back == m || m > s.end || h.is_char_boundary(s.end))
        }
    }

    fn boundary_range(h: &str, a: usize, b: usize) -> bool {
        a <= b && b <= h.len() && h.is_char_boundary(a) && h.is_char_boundary(b)
    }

    fn forward_result(
        step: &SearchStep,
        s: &TwoWaySearcher,
        h: &str,
        m: usize,
        pos: usize,
    ) -> bool {
        match *step {
            SearchStep::Match(a, b) => {
                a == pos && b == s.position && boundary_range(h, a, b) && b - a == m
            }
            SearchStep::Reject(a, b) => a == pos && a <= b && b == s.position && b <= h.len(),
            SearchStep::Done => false,
        }
    }

    fn reverse_result(
        step: &SearchStep,
        s: &TwoWaySearcher,
        h: &str,
        m: usize,
        end: usize,
    ) -> bool {
        match *step {
            SearchStep::Match(a, b) => {
                a == s.end && b == end && boundary_range(h, a, b) && b - a == m
            }
            SearchStep::Reject(a, b) => a == s.end && a <= b && b == end && b <= h.len(),
            SearchStep::Done => false,
        }
    }

    fn append_scalar(bytes: &mut [u8], used: &mut usize) {
        let (scalar, width) = symbolic_scalar();
        kani::assume(width <= bytes.len() - *used);
        bytes[*used] = scalar[0];
        if width >= 2 {
            bytes[*used + 1] = scalar[1];
        }
        if width >= 3 {
            bytes[*used + 2] = scalar[2];
        }
        if width == 4 {
            bytes[*used + 3] = scalar[3];
        }
        *used += width;
    }

    fn small_needle_bytes(bytes: &mut [u8]) -> &str {
        let count = kani::any_where(|count: &u8| *count <= 4);
        let mut used = 0;
        if count > 0 {
            append_scalar(bytes, &mut used);
        }
        if count > 1 {
            append_scalar(bytes, &mut used);
        }
        if count > 2 {
            append_scalar(bytes, &mut used);
        }
        if count > 3 {
            append_scalar(bytes, &mut used);
        }
        // SAFETY: the used prefix consists of complete UTF-8 scalars.
        unsafe { str::from_utf8_unchecked(&bytes[..used]) }
    }

    /// Kani's part of Challenge 21 invariant C adds UTF-8 cursor boundaries.
    /// Harnesses also check `ptr::eq` separately for #753. The match-edge and cache
    /// theorems support the step checks because Kani 0.68.0 lacks outer and nested
    /// loop contracts for `TwoWaySearcher::{next, next_back}`.
    fn public_valid(s: &StrSearcher<'_, '_>) -> bool {
        let (h, needle) = (s.haystack, s.needle);
        let (pos, end) = match &s.searcher {
            StrSearcherImpl::Empty(s) => {
                if !needle.is_empty() || (s.is_finished && s.position != h.len() && s.end != 0) {
                    return false;
                }
                (s.position, s.end)
            }
            StrSearcherImpl::Byte(s) => {
                if needle.len() != 1 || s.b >= 0x80 || s.b != needle.as_bytes()[0] {
                    return false;
                }
                (s.position, s.end)
            }
            StrSearcherImpl::TwoWay(s) => {
                if !raw_valid(s, h, needle, s.memory == usize::MAX) {
                    return false;
                }
                (s.position, s.end)
            }
        };
        h.is_char_boundary(pos) && h.is_char_boundary(end)
    }

    #[kani::proof_for_contract(<StrSearcher as Searcher>::haystack)]
    fn check_str_searcher_haystack() {
        let haystack = model_utf8();
        let needle = model_utf8();
        let (position, end) = kani::any();
        let searcher = match kani::any::<u8>() {
            0 => StrSearcherImpl::Empty(EmptyNeedle {
                position,
                end,
                is_match_fw: kani::any(),
                is_match_bw: kani::any(),
                is_finished: kani::any(),
            }),
            1 => StrSearcherImpl::Byte(ByteNeedle { b: kani::any(), position, end }),
            _ => StrSearcherImpl::TwoWay(TwoWaySearcher {
                crit_pos: kani::any(),
                crit_pos_back: kani::any(),
                period: kani::any(),
                byteset: kani::any(),
                position,
                end,
                memory: kani::any(),
                memory_back: kani::any(),
            }),
        };
        let searcher =
            StrSearcher { haystack: haystack.as_str(), needle: needle.as_str(), searcher };
        let result = <StrSearcher as Searcher>::haystack(&searcher);
        kani::cover(result.is_empty(), "empty haystack");
        kani::cover(result.len() > 1 << 30, "haystack larger than one GiB");
        kani::cover(matches!(searcher.searcher, StrSearcherImpl::Empty(_)), "empty variant");
        kani::cover(matches!(searcher.searcher, StrSearcherImpl::Byte(_)), "byte variant");
        kani::cover(matches!(searcher.searcher, StrSearcherImpl::TwoWay(_)), "two-way variant");
    }

    #[kani::proof]
    // Only the needle is read by memcmp and fold, with at most eight bytes.
    #[kani::unwind(9)]
    fn check_str_searcher_into_searcher() {
        let len = kani::any::<usize>() & MAX_MODEL_LEN;
        let ascii = kani::any::<u8>() & 0x7f;
        let (mut h, mut other) = (Utf8Buffer::new(len, ascii), Utf8Buffer::new(len, ascii));
        if len > 0 && kani::any() {
            let offset = kani::any::<usize>() & MAX_MODEL_LEN;
            let scalar = symbolic_scalar();
            kani::assume(offset <= len && scalar.1 <= len - offset);
            h.insert(offset, scalar);
            other.insert(offset, scalar);
        }
        let (h, other) = (h.as_str(), other.as_str());
        let (start, end): (usize, usize) = kani::any();
        kani::assume(start <= end && h.is_char_boundary(start) && h.is_char_boundary(end));
        let (haystack, same_contents) = (&h[start..end], &other[start..end]);

        let mut bytes = [0; SMALL_NEEDLE_MAX];
        let needle = small_needle_bytes(&mut bytes);
        // This impl delegates to <&str as Pattern>::into_searcher and then
        // StrSearcher::new. A single call exercises the entire chain.
        let searcher = <&&str as Pattern>::into_searcher(&needle, haystack);
        assert!(public_valid(&searcher));
        assert!(ptr::eq(searcher.haystack(), haystack));
        assert!(ptr::eq(searcher.needle, needle));
        assert!(len == 0 || !ptr::eq(searcher.haystack(), same_contents));
        match &searcher.searcher {
            StrSearcherImpl::Empty(s) => assert!(s.position == 0 && s.end == haystack.len()),
            StrSearcherImpl::Byte(s) => assert!(s.position == 0 && s.end == haystack.len()),
            StrSearcherImpl::TwoWay(s) => {
                let (m, c, d, p) = (needle.len(), s.crit_pos, s.crit_pos_back, s.period);
                let long = s.memory == usize::MAX;
                assert!(s.position == 0 && s.end == haystack.len() && c < m && d <= m);
                if long {
                    assert!(c > 0 && d == c && p == cmp::max(c, m - c) + 1);
                    assert_eq!(s.memory_back, usize::MAX);
                } else {
                    assert!(c < p && p <= m - c && m - d < p);
                    assert!(needle.is_char_boundary(p) && needle.is_char_boundary(m - p));
                    assert!(s.memory == 0 && s.memory_back == m);
                }
                kani::cover(!long && !needle.is_char_boundary(1), "multibyte short period");
                kani::cover(long && !needle.is_char_boundary(1), "multibyte long period");
                kani::cover(!long && m == 4 && c != d, "four-byte asymmetric factorization");
            }
        }
        kani::cover(len == 0, "zero-length root haystack");
        kani::cover(haystack.len() > 1 << 30, "large haystack");
        kani::cover(start > 0 && start == end, "empty interior slices at distinct pointers");
        kani::cover(start > 0 && end < len && start < end, "proper interior subslice");
        kani::cover(matches!(searcher.searcher, StrSearcherImpl::Empty(_)), "empty needle");
        kani::cover(matches!(searcher.searcher, StrSearcherImpl::Byte(_)), "byte needle");
        kani::cover(
            matches!(&searcher.searcher, StrSearcherImpl::TwoWay(s) if s.memory != usize::MAX),
            "short period",
        );
        kani::cover(
            matches!(&searcher.searcher, StrSearcherImpl::TwoWay(s) if s.memory == usize::MAX),
            "long period",
        );
    }

    fn range_step(range: Option<(usize, usize)>, matching: bool) -> SearchStep {
        match range {
            Some((a, b)) if matching => SearchStep::Match(a, b),
            Some((a, b)) => SearchStep::Reject(a, b),
            None => SearchStep::Done,
        }
    }

    fn assert_public_state(searcher: &StrSearcher<'_, '_>, old_haystack: &str, old_needle: &str) {
        assert!(public_valid(searcher));
        assert!(ptr::eq(searcher.haystack(), old_haystack));
        assert!(ptr::eq(searcher.needle, old_needle));
    }

    fn assert_public_step(
        searcher: &StrSearcher<'_, '_>,
        old_haystack: &str,
        old_needle: &str,
        step: SearchStep,
    ) {
        assert_public_state(searcher, old_haystack, old_needle);
        if let SearchStep::Match(a, b) | SearchStep::Reject(a, b) = step {
            assert!(boundary_range(searcher.haystack(), a, b));
        }
    }

    #[kani::proof]
    #[kani::stub_verified(str::ceil_char_boundary)]
    fn check_str_searcher_byte_steps() {
        let h = model_utf8();
        let h = h.as_str();
        let (position, end) = kani::any();
        let needle_byte = kani::any_where(|b: &u8| *b < 0x80);
        let bytes = [needle_byte];
        // SAFETY: a single ASCII byte is a complete UTF-8 string.
        let needle = unsafe { str::from_utf8_unchecked(&bytes) };
        let mut searcher = StrSearcher {
            haystack: h,
            needle,
            searcher: StrSearcherImpl::Byte(ByteNeedle { b: needle_byte, position, end }),
        };
        kani::assume(public_valid(&searcher));
        let (old_haystack, old_needle) = (searcher.haystack(), searcher.needle);
        let forward = kani::any();
        let step = if forward { searcher.next() } else { searcher.next_back() };
        let StrSearcherImpl::Byte(state) = &searcher.searcher else { unreachable!() };
        assert_eq!(state.b, needle_byte);
        if forward {
            assert!(state.end == end && position <= state.position);
        } else {
            assert!(state.position == position && state.end <= end);
        }
        assert_public_step(&searcher, old_haystack, old_needle, step);
        match step {
            SearchStep::Match(a, b) | SearchStep::Reject(a, b) => {
                assert!(if forward {
                    a == position && b == state.position
                } else {
                    a == state.end && b == end
                });
            }
            SearchStep::Done => {
                assert_eq!(
                    if forward { state.position } else { state.end },
                    if forward { h.len() } else { 0 }
                );
            }
        }
        let hit = kani::any::<usize>() & MAX_MODEL_LEN;
        if hit < h.len() && h.as_bytes()[hit] == needle_byte {
            assert!(boundary_range(h, hit, hit + 1));
        }
        kani::cover(matches!(step, SearchStep::Match(..)), "single-byte match");
    }

    fn empty_haystack() -> (Utf8Buffer, (usize, usize)) {
        let mut buffer = Utf8Buffer::symbolic();
        let span = if kani::any() {
            let scalar: char = kani::any();
            let mut bytes = [0; 4];
            let width = scalar.encode_utf8(&mut bytes).len();
            let start = kani::any::<usize>() & MAX_MODEL_LEN;
            kani::assume(start <= buffer.len && width <= buffer.len - start);
            buffer.insert(start, (bytes, width));
            (start, buffer.written)
        } else {
            (0, 0)
        };
        (buffer, span)
    }

    fn empty_searcher(
        buffer: &Utf8Buffer,
        (scalar_start, scalar_end): (usize, usize),
    ) -> StrSearcher<'_, 'static> {
        let h = buffer.as_str();
        // Only the interior of the inserted scalar contains continuation bytes.
        let boundary =
            |cursor: usize| cursor <= h.len() && (cursor <= scalar_start || scalar_end <= cursor);
        let position = kani::any::<usize>() & MAX_MODEL_LEN;
        let end = kani::any::<usize>() & MAX_MODEL_LEN;
        kani::assume(boundary(position) && boundary(end));
        StrSearcher {
            haystack: h,
            needle: "",
            searcher: StrSearcherImpl::Empty(EmptyNeedle {
                position,
                end,
                is_match_fw: kani::any(),
                is_match_bw: kani::any(),
                is_finished: (position == h.len() || end == 0) && kani::any(),
            }),
        }
    }

    macro_rules! empty_steps_harness {
        ($(#[$attr:meta])* fn $name:ident($forward:literal, $next:ident, $next_match:ident,
            $next_reject:ident, $cursor:ident, $other:ident, $toggle:ident, $other_toggle:ident)) => {
            #[kani::proof]
            // The empty-needle toggle allows at most two iterations.
            #[kani::unwind(3)]
            $(#[$attr])*
            fn $name() {
                let (buffer, span) = empty_haystack();
                let mut searcher = empty_searcher(&buffer, span);
                let StrSearcherImpl::Empty(state) = &searcher.searcher else { unreachable!() };
                let (old, other, other_toggle) = (state.$cursor, state.$other, state.$other_toggle);
                let starts_with_match = state.$toggle && !state.is_finished;
                let (haystack, needle) = (searcher.haystack(), searcher.needle);
                let op: u8 = kani::any();
                let step = match op {
                    0 => searcher.$next(),
                    1 => range_step(searcher.$next_match(), true),
                    _ => range_step(searcher.$next_reject(), false),
                };
                let StrSearcherImpl::Empty(state) = &searcher.searcher else { unreachable!() };
                assert!(state.$other == other && state.$other_toggle == other_toggle);
                assert_public_step(&searcher, haystack, needle, step);
                let new = state.$cursor;
                assert!(if $forward { old <= new } else { new <= old });
                match step {
                    SearchStep::Match(a, b) | SearchStep::Reject(a, b) => {
                        assert!(if $forward {
                            old <= a && a <= b && b == new && (op != 0 || a == old)
                        } else {
                            new == a && a <= b && b <= old && (op != 0 || b == old)
                        });
                        assert!(!matches!(step, SearchStep::Match(..)) || a == b);
                    }
                    SearchStep::Done => {
                        assert!(state.is_finished || new == if $forward { haystack.len() } else { 0 });
                    }
                }
                kani::cover(
                    starts_with_match && op > 1 && matches!(step, SearchStep::Reject(..)),
                    "default reject skips an empty match",
                );
                kani::cover(
                    (if $forward { old > other } else { other > old }) && haystack.len() > 1 << 30,
                    "large haystack with crossed cursors",
                );
            }
        };
    }

    empty_steps_harness!(
        #[kani::solver(minisat)]
        fn check_str_searcher_empty_fwd(
            true, next, next_match, next_reject, position, end, is_match_fw, is_match_bw
        )
    );
    empty_steps_harness!(
        fn check_str_searcher_empty_back(
            false, next_back, next_match_back, next_reject_back, end, position, is_match_bw, is_match_fw
        )
    );

    fn twoway_haystack() -> Utf8Buffer {
        let mut buffer = model_utf8();
        let _ = buffer.insert_symbolic();
        buffer
    }

    fn public_twoway_haystack() -> (Utf8Buffer, [(usize, usize); 2]) {
        let mut buffer = Utf8Buffer::symbolic();
        let first = buffer.insert_symbolic().unwrap_or((0, 0));
        // A second scalar can immediately follow the first or sit further ahead.
        let second = if first.1 != 0 && kani::any() {
            let start = kani::any::<usize>() & MAX_MODEL_LEN;
            let scalar = symbolic_scalar();
            kani::assume(first.1 <= start && start <= buffer.len);
            kani::assume(scalar.1 <= buffer.len - start);
            buffer.insert(start, scalar);
            (start, buffer.written)
        } else {
            (0, 0)
        };
        (buffer, [first, second])
    }

    fn twoway_needle(bytes: &mut [u8; 4]) -> &str {
        let needle = small_needle_bytes(bytes);
        kani::assume(needle.len() >= 2);
        needle
    }

    fn check_public_twoway_step(
        haystack: &str,
        needle: &str,
        state: TwoWaySearcher,
        forward: bool,
    ) -> SearchStep {
        kani::assume(raw_valid(&state, haystack, needle, state.memory == usize::MAX));
        let old = state.clone();
        let mut searcher =
            StrSearcher { haystack, needle, searcher: StrSearcherImpl::TwoWay(state) };
        let (old_haystack, old_needle) = (searcher.haystack(), searcher.needle);
        let step = if forward { searcher.next() } else { searcher.next_back() };
        assert_public_step(&searcher, old_haystack, old_needle, step);
        let StrSearcherImpl::TwoWay(ref state) = searcher.searcher else { unreachable!() };
        assert_twoway_unchanged(state, &old, forward);
        assert!(if forward { old.position <= state.position } else { state.end <= old.end });
        match step {
            SearchStep::Match(a, b) | SearchStep::Reject(a, b) => {
                assert!(if forward {
                    a == old.position && b == state.position
                } else {
                    a == state.end && b == old.end
                });
                if matches!(step, SearchStep::Match(..)) {
                    assert_eq!(b - a, needle.len());
                }
            }
            SearchStep::Done => {
                assert_eq!(
                    if forward { state.position } else { state.end },
                    if forward { old_haystack.len() } else { 0 },
                );
            }
        }
        step
    }

    fn public_twoway_state(
        haystack: &str,
        needle: &str,
        [(a, b), (c, d)]: [(usize, usize); 2],
    ) -> TwoWaySearcher {
        let state = candidate_state(haystack, needle, kani::any());
        // Outside the interiors of the two inserts, every byte is a character boundary.
        let boundary = |i| (i <= a || b <= i) && (i <= c || d <= i);
        kani::assume(boundary(state.position) && boundary(state.end));
        state
    }

    macro_rules! public_twoway_harness {
        ($(#[$attr:meta])* fn $name:ident($forward:literal)) => {
            #[kani::proof]
            #[kani::unwind(5)]
            $(#[$attr])*
            fn $name() {
                let (buffer, spans) = public_twoway_haystack();
                let haystack = buffer.as_str();
                let mut bytes = [0; 4];
                let needle = twoway_needle(&mut bytes);
                let state = public_twoway_state(haystack, needle, spans);
                let (start, end) = spans[0];
                let m = needle.len();
                let at_scalar_edge = if $forward { state.position == start } else { state.end == end };
                let room = if $forward { haystack.len() - start } else { end };
                // A byteset miss shifts by m. With room for a second candidate,
                // early reject stops at that shift, inside the inserted scalar.
                let splits_scalar = at_scalar_edge && m < end - start && 2 * m <= room
                    && !state.byteset_contains(haystack.as_bytes()[
                        if $forward { start + m - 1 } else { end - m }
                    ]);
                let step = check_public_twoway_step(haystack, needle, state, $forward);
                kani::cover(
                    splits_scalar && step == SearchStep::Reject(start, end),
                    "public reject repairs a shift into a multibyte scalar",
                );
                kani::cover(
                    haystack.len() > 1 << 30
                        && matches!(step, SearchStep::Match(a, _) if a > 1 << 30),
                    "large haystack match",
                );
            }
        };
    }

    public_twoway_harness!(
        #[kani::stub_verified(str::ceil_char_boundary)]
        #[kani::solver(minisat)]
        fn check_str_searcher_public_twoway_fwd(true)
    );
    public_twoway_harness!(fn check_str_searcher_public_twoway_back(false));

    macro_rules! next_match_harness {
        ($(#[$attr:meta])* fn $name:ident($forward:literal, $next_match:ident)) => {
            #[kani::proof]
            // A four-byte haystack window needs at most four Byte or TwoWay MatchOnly steps.
            #[kani::unwind(5)]
            $(#[$attr])*
            fn $name() {
                let mut h_bytes = [0; 4];
                let haystack = small_needle_bytes(&mut h_bytes);
                let mut n_bytes = [0; 4];
                let needle = small_needle_bytes(&mut n_bytes);
                kani::assume(!needle.is_empty());
                let (mut searcher, old_cursor, old_other) = if needle.len() == 1 {
                    let b = needle.as_bytes()[0];
                    let position = usize::from(kani::any::<u8>() & 7);
                    let end = usize::from(kani::any::<u8>() & 7);
                    kani::assume(position <= haystack.len() && end <= haystack.len());
                    (
                        StrSearcher {
                            haystack,
                            needle,
                            searcher: StrSearcherImpl::Byte(ByteNeedle { b, position, end }),
                        },
                        if $forward { position } else { end },
                        if $forward { end } else { position },
                    )
                } else {
                    let state = candidate_state(haystack, needle, kani::any());
                    let old_cursor = if $forward { state.position } else { state.end };
                    let old_other = if $forward { state.end } else { state.position };
                    (
                        StrSearcher {
                            haystack,
                            needle,
                            searcher: StrSearcherImpl::TwoWay(state),
                        },
                        old_cursor,
                        old_other,
                    )
                };
                kani::assume(public_valid(&searcher));
                let (old_haystack, old_needle) = (searcher.haystack(), searcher.needle);
                let out = searcher.$next_match();
                assert_public_state(&searcher, old_haystack, old_needle);
                let (new_cursor, new_other, is_twoway) = match &searcher.searcher {
                    StrSearcherImpl::Byte(s) => {
                        if $forward { (s.position, s.end, false) } else { (s.end, s.position, false) }
                    }
                    StrSearcherImpl::TwoWay(s) => {
                        if $forward { (s.position, s.end, true) } else { (s.end, s.position, true) }
                    }
                    StrSearcherImpl::Empty(_) => unreachable!(),
                };
                assert_eq!(new_other, old_other);
                assert!(if $forward { old_cursor <= new_cursor } else { new_cursor <= old_cursor });
                match out {
                    Some((a, b)) => {
                        assert!(boundary_range(old_haystack, a, b));
                        assert!(if $forward {
                            old_cursor <= a && b == new_cursor
                        } else {
                            new_cursor == a && b <= old_cursor
                        });
                        assert_eq!(b - a, old_needle.len());
                    }
                    None => {
                        assert_eq!(new_cursor, if $forward { old_haystack.len() } else { 0 });
                    }
                }
                kani::cover(!is_twoway && out.is_some(), "single-byte next_match hit");
                kani::cover(
                    is_twoway && !old_needle.is_char_boundary(1) && out.is_some(),
                    "multibyte TwoWay MatchOnly hit",
                );
                kani::cover(is_twoway && out.is_none(), "TwoWay MatchOnly exhaustion");
            }
        };
    }

    next_match_harness!(
        fn check_str_searcher_next_match_fwd(true, next_match)
    );
    next_match_harness!(
        fn check_str_searcher_next_match_back(false, next_match_back)
    );

    fn two_byte_utf8_needle(bytes: &mut [u8; 2]) -> &str {
        if kani::any() {
            let (b0, b1): (u8, u8) = kani::any();
            kani::assume(b0 < 0x80 && b1 < 0x80);
            *bytes = [b0, b1];
        } else {
            let (lead, cont): (u8, u8) = kani::any();
            kani::assume((0xc2..=0xdf).contains(&lead) && (0x80..=0xbf).contains(&cont));
            *bytes = [lead, cont];
        }
        // SAFETY: either two ASCII bytes or a complete two-byte UTF-8 scalar (U+0080..=U+07FF).
        unsafe { str::from_utf8_unchecked(bytes) }
    }

    /// Executes real `StrSearcher::{next_match, next_match_back}` (`TwoWay` `MatchOnly`)
    /// on an unbounded `0..=2^51 - 1` `Utf8Buffer` haystack (`<= 2`-byte terminal window
    /// plus arbitrary-offset reverse hit) across all valid two-byte UTF-8 needles,
    /// complementing `check_str_searcher_next_match_{fwd,back}` and the 0-unwind bridge.
    #[kani::proof]
    #[kani::unwind(3)]
    fn check_str_searcher_twoway_next_match_large() {
        let mut n_bytes = [0; 2];
        let needle = two_byte_utf8_needle(&mut n_bytes);
        let (buf, (a0, b0)) = empty_haystack();
        let haystack = buf.as_str();
        let boundary = |i: usize| i <= haystack.len() && (i <= a0 || b0 <= i);
        let forward: bool = kani::any();
        let mut state = candidate_state(haystack, needle, kani::any());
        let rem = usize::from(kani::any::<u8>() & 3);
        kani::assume(rem <= 2 && rem <= haystack.len());
        if forward {
            state.position = haystack.len() - rem;
        } else if kani::any() {
            state.end = rem;
        } else {
            let (hb, nb) = (haystack.as_bytes(), needle.as_bytes());
            kani::assume(
                2 <= state.end
                    && state.byteset_contains(nb[0])
                    && hb[state.end - 2] == nb[0]
                    && hb[state.end - 1] == nb[1],
            );
        }
        kani::assume(boundary(state.position) && boundary(state.end));
        let old_cursor = if forward { state.position } else { state.end };
        let old_other = if forward { state.end } else { state.position };
        let mut searcher =
            StrSearcher { haystack, needle, searcher: StrSearcherImpl::TwoWay(state) };
        kani::assume(public_valid(&searcher));
        let (old_haystack, old_needle) = (searcher.haystack(), searcher.needle);
        let out = if forward { searcher.next_match() } else { searcher.next_match_back() };
        assert_public_state(&searcher, old_haystack, old_needle);
        let StrSearcherImpl::TwoWay(ref s) = searcher.searcher else { unreachable!() };
        let new_cursor = if forward { s.position } else { s.end };
        let new_other = if forward { s.end } else { s.position };
        assert_eq!(new_other, old_other);
        assert!(if forward { old_cursor <= new_cursor } else { new_cursor <= old_cursor });
        match out {
            Some((a, b)) => {
                assert!(boundary_range(old_haystack, a, b));
                assert!(if forward {
                    old_cursor <= a && b == new_cursor
                } else {
                    new_cursor == a && b <= old_cursor
                });
                assert_eq!(b - a, old_needle.len());
            }
            None => {
                assert_eq!(new_cursor, if forward { old_haystack.len() } else { 0 });
            }
        }
        kani::cover(
            forward
                && !old_needle.is_char_boundary(1)
                && old_haystack.len() > 1 << 30
                && matches!(out, Some((a, _)) if a > 1 << 30),
            "large haystack forward multibyte TwoWay MatchOnly hit",
        );
        kani::cover(
            !forward
                && !old_needle.is_char_boundary(1)
                && old_haystack.len() > 1 << 30
                && matches!(out, Some((a, _)) if a > 1 << 30),
            "large haystack reverse multibyte TwoWay MatchOnly hit",
        );
        kani::cover(
            forward
                && old_haystack.len() > 1 << 30
                && old_cursor + 2 == old_haystack.len()
                && out.is_none(),
            "large haystack forward TwoWay MatchOnly mismatch exhaustion",
        );
        kani::cover(
            !forward && old_haystack.len() > 1 << 30 && old_cursor == 2 && out.is_none(),
            "large haystack reverse TwoWay MatchOnly mismatch exhaustion",
        );
    }

    fn assert_twoway_unchanged(s: &TwoWaySearcher, old: &TwoWaySearcher, forward: bool) {
        assert!(s.crit_pos == old.crit_pos && s.crit_pos_back == old.crit_pos_back);
        assert!(s.period == old.period && s.byteset == old.byteset);
        if forward {
            assert!(s.end == old.end && s.memory_back == old.memory_back);
        } else {
            assert!(s.position == old.position && s.memory == old.memory);
        }
    }

    macro_rules! twoway_scan_harness {
        ($name:ident, $forward:literal, $next:ident, $result:ident, $cursor:ident) => {
            #[kani::proof]
            #[kani::unwind(5)]
            fn $name() {
                let buffer = twoway_haystack();
                let h = buffer.as_str();
                let mut bytes = [0; 4];
                let needle = twoway_needle(&mut bytes);
                let long: bool = kani::any();
                let mut s = candidate_state(h, needle, long);
                kani::assume(raw_valid(&s, h, needle, long));
                let old = s.clone();
                let (m, p) = (needle.len(), s.period);
                let step = s.$next::<RejectAndMatch>(h.as_bytes(), needle.as_bytes(), long);
                assert!(raw_valid(&s, h, needle, long));
                assert_twoway_unchanged(&s, &old, $forward);
                assert!($result(&step, &s, h, m, old.$cursor));
                let hit = matches!(step, SearchStep::Match(..));
                let multibyte = !needle.is_char_boundary(1)
                    || (m > 2 && !needle.is_char_boundary(2))
                    || (m > 3 && !needle.is_char_boundary(3));
                let cached = if $forward { old.memory > 0 } else { old.memory_back < m };
                kani::cover(long && multibyte && hit, "long-period multibyte match");
                kani::cover(!long && 2 * p == m && hit, "symmetric short-period match");
                kani::cover(!long && 2 * p < m && cached && hit, "cached short-period match with 2p < m");
                kani::cover(!long && 2 * p > m && p < m && multibyte && hit, "asymmetric multibyte match with 2p > m");
                kani::cover(
                    matches!(step, SearchStep::Reject(a, b)
                        if !h.is_char_boundary(if $forward { b } else { a })),
                    "raw reject splits a multibyte scalar",
                );
                kani::cover(
                    h.len() > 1 << 30 && hit,
                    "large haystack match",
                );
                kani::cover(
                    matches!(step, SearchStep::Reject(..)) && s.$cursor == if $forward { h.len() } else { 0 },
                    "scan reaches the end of the haystack",
                );
            }
        };
    }

    twoway_scan_harness!(check_str_searcher_twoway_scan_fwd, true, next, forward_result, position);
    twoway_scan_harness!(
        check_str_searcher_twoway_scan_back,
        false,
        next_back,
        reverse_result,
        end
    );

    #[kani::proof]
    fn check_str_searcher_maximal_suffix() {
        let buffer = model_utf8();
        let arr = buffer.as_str().as_bytes();
        kani::assume(!arr.is_empty());
        let order = kani::any();
        let (left, period) = TwoWaySearcher::maximal_suffix(arr, order);
        assert!(left < arr.len() && 1 <= period && period <= arr.len() - left);
        kani::cover(order && left == 0, "greater order with zero left factor");
        kani::cover(!order && left > 0, "lesser order with a positive left factor");
        kani::cover(period > 1, "nontrivial period");
        kani::cover(arr.len() > 1 << 30, "large symbolic input");
    }

    #[kani::proof]
    fn check_str_searcher_reverse_maximal_suffix() {
        let buffer = model_utf8();
        let arr = buffer.as_str().as_bytes();
        kani::assume(!arr.is_empty());
        // The full length bounds every period, independently of lexical order.
        let left = TwoWaySearcher::reverse_maximal_suffix(arr, arr.len(), kani::any());
        assert!(left < arr.len());

        let small: [u8; 4] = kani::any();
        let small_len = usize::from(kani::any::<u8>() & 3) + 1;
        let small = &small[..small_len];
        let (c0, p0) = TwoWaySearcher::maximal_suffix(small, false);
        let (c1, p1) = TwoWaySearcher::maximal_suffix(small, true);
        let (crit, period) = if c0 > c1 { (c0, p0) } else { (c1, p1) };
        let short_period = (crit == 0 || small[0] == small[period])
            && (crit <= 1 || small[1] == small[period + 1])
            && (crit <= 2 || small[2] == small[period + 2]);
        if short_period {
            let rev_left = TwoWaySearcher::reverse_maximal_suffix(small, period, kani::any());
            assert!(rev_left < small.len() && rev_left < period);
            kani::cover(period < small.len(), "symbolic short known_period");
        }

        // With two equal bytes at the end, the first iteration retains period 1.
        // The third byte makes hitting known_period distinct from exhausting the slice.
        let early = TwoWaySearcher::reverse_maximal_suffix(b"aaa", 1, false);
        assert!(early < 3);
        kani::cover(early == 0, "known period reached before the third byte");
        let full = TwoWaySearcher::reverse_maximal_suffix(b"aa", 2, false);
        assert!(full < 2);
        kani::cover(full == 0, "scan reaches the end with period one");
        kani::cover(arr.len() > 1 << 30, "large reverse scan");
    }

    #[kani::proof]
    fn check_str_searcher_byteset_fold_step() {
        let (acc, byte): (u64, u8) = kani::any();
        let singleton = TwoWaySearcher::byteset_create(&[byte]);
        let bit = 1u64 << (byte % 64);
        assert_eq!(TwoWaySearcher::byteset_create(&[]), 0);
        assert_eq!(singleton, bit);
        let updated = acc | singleton;
        assert_eq!(updated & acc, acc);
        assert_ne!(updated & bit, 0);
        kani::cover(acc & bit == 0, "insert an absent bit");
        kani::cover(acc & bit != 0, "retain a present bit");
        kani::cover(byte >= 192, "fold a byte from the fourth group");
    }

    #[kani::proof_for_contract(TwoWaySearcher::byteset_contains)]
    fn check_str_searcher_byteset_contains() {
        let (bits, byte): (u64, u8) = kani::any();
        let searcher = TwoWaySearcher {
            crit_pos: 0,
            crit_pos_back: 0,
            period: 0,
            byteset: bits,
            position: 0,
            end: 0,
            memory: 0,
            memory_back: 0,
        };
        let index = byte % 64;
        assert!(index < 64);
        let hit = searcher.byteset_contains(byte);
        assert_eq!(hit, bits & (1u64 << index) != 0);
        kani::cover(byte < 64 && hit, "hit in the first byte group");
        kani::cover(byte >= 192 && hit, "hit in the fourth byte group");
        kani::cover(!hit, "miss an absent bit");
    }

    #[kani::proof_for_contract(str::floor_char_boundary)]
    fn check_str_searcher_floor_char_boundary() {
        let buffer = twoway_haystack();
        let s = buffer.as_str();
        let i = kani::any();
        let j = cmp::min(i, s.len());
        let floor = s.floor_char_boundary(i);
        kani::cover(j - floor == 3, "floor moves back three bytes");
        kani::cover(
            floor > 0 && !s.is_char_boundary(floor - 1),
            "floor lands after a preceding multibyte scalar",
        );
        kani::cover(s.len() > 1 << 30, "symbolic slice larger than one GiB");
        kani::cover(i == usize::MAX, "clamping a maximal index");
    }

    #[kani::proof_for_contract(str::ceil_char_boundary)]
    // A UTF-8 scalar has at most three continuation bytes.
    #[kani::unwind(4)]
    fn check_str_searcher_ceil_char_boundary() {
        let buffer = twoway_haystack();
        let s = buffer.as_str();
        let i = kani::any();
        let ceil = s.ceil_char_boundary(i);
        let j = cmp::min(i, s.len());
        kani::cover(ceil - j == 3, "ceil moves forward three bytes");
        kani::cover(
            ceil > j && ceil < s.len() && s.as_bytes()[ceil] >= 0xc2,
            "ceil stops at a following multibyte scalar",
        );
        kani::cover(s.len() > 1 << 30, "symbolic slice larger than one GiB");
        kani::cover(i == usize::MAX, "clamping a maximal index");
    }

    #[kani::modifies()]
    #[kani::ensures(|out| !out.0 && out.1.is_none() && out.2 == Some((a, b)))]
    fn strategy_match_only(
        a: usize,
        b: usize,
    ) -> (bool, Option<(usize, usize)>, Option<(usize, usize)>) {
        (MatchOnly::use_early_reject(), MatchOnly::rejecting(a, b), MatchOnly::matching(a, b))
    }

    #[kani::proof_for_contract(strategy_match_only)]
    fn check_str_searcher_strategy_match_only() {
        let (a, b) = kani::any();
        let (_, reject, hit) = strategy_match_only(a, b);
        kani::cover(a == b && hit == Some((a, b)), "match returns an empty range");
        kani::cover(a < b && hit == Some((a, b)), "match returns both distinct endpoints");
        kani::cover(a < b && reject.is_none(), "reject is suppressed");
    }

    /// Compositional 0-unwind bridge across 0..=isize::MAX connecting Flux's
    /// `TwoWaySearcher::{next, next_back}::<MatchOnly>` call-site invariants,
    /// `MatchOnly` contract (`strategy_match_only`), and UTF-8 match-edge byte
    /// equalities to `StrSearcher::{next_match, next_match_back}` tuple endpoints.
    #[kani::proof]
    #[kani::stub_verified(strategy_match_only)]
    fn check_str_searcher_twoway_next_match_bridge() {
        let (n, m, old_pos, new_pos, old_end, new_end, match_pos): (
            usize,
            usize,
            usize,
            usize,
            usize,
            usize,
            usize,
        ) = kani::any();
        let (forward, found_match): (bool, bool) = kani::any();
        kani::assume(n <= isize::MAX as usize && 2 <= m && old_pos <= n && old_end <= n);

        let (early, out) = if found_match {
            if forward {
                kani::assume(
                    new_end == old_end && m <= n && old_pos <= match_pos && match_pos <= n - m,
                );
                kani::assume(new_pos == match_pos + m);
            } else {
                kani::assume(new_pos == old_pos && m <= old_end && match_pos <= old_end - m);
                kani::assume(new_end == match_pos);
            }
            let (early, _, matched) = strategy_match_only(match_pos, match_pos + m);
            (early, matched)
        } else {
            if forward {
                kani::assume(new_end == old_end && old_pos <= new_pos && new_pos == n);
            } else {
                kani::assume(new_pos == old_pos && new_end == 0);
            }
            let (arg_a, arg_b) = if forward { (old_pos, new_pos) } else { (0, old_end) };
            let (early, rejected, _) = strategy_match_only(arg_a, arg_b);
            (early, rejected)
        };
        assert!(!early);

        match out {
            Some((a, b)) => {
                assert!(a + 2 <= b && b - a == m && b <= n);
                if forward {
                    assert!(old_pos <= a && a < new_pos && b == new_pos && new_end == old_end);
                } else {
                    assert!(a == new_end && new_end < b && b <= old_end && new_pos == old_pos);
                }

                let (first, last, h_first, h_last): (char, char, char, char) = kani::any();
                let (mut first_bytes, mut last_bytes) = ([0; 4], [0; 4]);
                let (mut h_first_bytes, mut h_last_bytes) = ([0; 4], [0; 4]);
                let first = first.encode_utf8(&mut first_bytes);
                let last = last.encode_utf8(&mut last_bytes);
                let h_first = h_first.encode_utf8(&mut h_first_bytes);
                let h_last = h_last.encode_utf8(&mut h_last_bytes);
                kani::assume(first.len() <= m && last.len() <= m);
                let q = m - last.len();
                let (h_first_offset, h_last_offset): (usize, usize) = kani::any();
                kani::assume(h_first_offset < h_first.len() && h_last_offset < h_last.len());
                kani::assume(first.as_bytes()[0] == h_first.as_bytes()[h_first_offset]);
                kani::assume(last.as_bytes()[0] == h_last.as_bytes()[h_last_offset]);

                assert!(h_first.is_char_boundary(h_first_offset));
                assert!(h_last.is_char_boundary(h_last_offset));
                assert_eq!(a + q + h_last.len(), b);
                assert!(h_last.is_char_boundary(h_last.len()));
            }
            None => {
                assert!(if forward {
                    new_pos == n && new_end == old_end
                } else {
                    new_end == 0 && new_pos == old_pos
                });
            }
        }

        kani::cover(
            forward && matches!(out, Some((a, b)) if a > 1 << 40 && b - a > 1 << 20),
            "unbounded forward TwoWay next_match range",
        );
        kani::cover(
            !forward && matches!(out, Some((a, b)) if a > 1 << 40 && b - a > 1 << 20),
            "unbounded reverse TwoWay next_match_back range",
        );
        kani::cover(
            forward && out.is_none() && n > 1 << 40,
            "unbounded forward TwoWay next_match exhaustion",
        );
        kani::cover(
            !forward && out.is_none() && old_end > 1 << 40,
            "unbounded reverse TwoWay next_match_back exhaustion",
        );
    }

    #[kani::modifies()]
    #[kani::ensures(|out| out.0
        && matches!(out.1, SearchStep::Reject(x, y) if x == a && y == b)
        && matches!(out.2, SearchStep::Match(x, y) if x == a && y == b)
    )]
    fn strategy_reject_and_match(a: usize, b: usize) -> (bool, SearchStep, SearchStep) {
        (
            RejectAndMatch::use_early_reject(),
            RejectAndMatch::rejecting(a, b),
            RejectAndMatch::matching(a, b),
        )
    }

    #[kani::proof_for_contract(strategy_reject_and_match)]
    fn check_str_searcher_strategy_reject_and_match() {
        let (a, b) = kani::any();
        let (early, reject, hit) = strategy_reject_and_match(a, b);
        kani::cover(early && a < b && matches!(reject, SearchStep::Reject(..)), "early reject");
        kani::cover(a == b && matches!(hit, SearchStep::Match(..)), "match returns an empty range");
        kani::cover(
            a < b && matches!(hit, SearchStep::Match(..)),
            "match returns distinct endpoints",
        );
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
}
