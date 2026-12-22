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
    #[cfg_attr(flux, flux::spec(
        fn(self: Self, haystack: &str[@h]) -> Self::Searcher{s: <Self::Searcher as Searcher>::inv(s) && <Self::Searcher as Searcher>::haystack_of(s) == h && <Self::Searcher as Searcher>::front(s) == 0 && <Self::Searcher as Searcher>::back(s) == str_len(h)}
    ))]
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
#[cfg_attr(flux, flux::refined_by(tag: int, a: int, b: int))]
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
// Flux contract (Challenge 20). `inv` is the part of the type invariant C that is not already an invariant of the
// struct. `front` and `back` are the cursors: the range of every step contains the cursor that the step moved.
// `exhausted` holds after `Done`: for the char searchers, the cursors met, so every byte has been visited.
#[cfg_attr(flux, flux::assoc(fn haystack_of(s: Self) -> str))]
#[cfg_attr(flux, flux::assoc(fn front(s: Self) -> int))]
#[cfg_attr(flux, flux::assoc(fn back(s: Self) -> int))]
#[cfg_attr(flux, flux::assoc(fn inv(s: Self) -> bool))]
#[cfg_attr(flux, flux::assoc(fn exhausted(s: Self) -> bool))]
pub unsafe trait Searcher<'a> {
    /// Getter for the underlying string to be searched in
    ///
    /// # Guarantees
    ///
    /// Will always return the same [`&str`][str].
    #[cfg_attr(flux, flux::spec(fn(&Self[@s]) -> &str[<Self as Searcher>::haystack_of(s)]))]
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
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@old]) -> SearchStep{r: step_ok(<Self as Searcher>::haystack_of(old), <Self as Searcher>::front(old), <Self as Searcher>::front(new), <Self as Searcher>::exhausted(new), r)}
        requires <Self as Searcher>::inv(old)
        ensures self: Self[#new], <Self as Searcher>::inv(new) && <Self as Searcher>::haystack_of(new) == <Self as Searcher>::haystack_of(old)
            && <Self as Searcher>::front(old) <= <Self as Searcher>::front(new) && <Self as Searcher>::back(new) == <Self as Searcher>::back(old)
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
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@old]) -> Option<(usize{a: between(<Self as Searcher>::haystack_of(old), <Self as Searcher>::front(old), <Self as Searcher>::front(new), a)}, usize{b: at(<Self as Searcher>::haystack_of(old), <Self as Searcher>::front(new), b)})>{o: o || <Self as Searcher>::exhausted(new)}
        requires <Self as Searcher>::inv(old)
        ensures self: Self[#new], <Self as Searcher>::inv(new) && <Self as Searcher>::haystack_of(new) == <Self as Searcher>::haystack_of(old)
            && <Self as Searcher>::front(old) <= <Self as Searcher>::front(new) && <Self as Searcher>::back(new) == <Self as Searcher>::back(old)
    ))]
    #[cfg_attr(flux, flux::opts(scrape_quals = true))]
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
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@old]) -> Option<(usize{a: between(<Self as Searcher>::haystack_of(old), <Self as Searcher>::front(old), <Self as Searcher>::front(new), a)}, usize{b: at(<Self as Searcher>::haystack_of(old), <Self as Searcher>::front(new), b)})>{o: o || <Self as Searcher>::exhausted(new)}
        requires <Self as Searcher>::inv(old)
        ensures self: Self[#new], <Self as Searcher>::inv(new) && <Self as Searcher>::haystack_of(new) == <Self as Searcher>::haystack_of(old)
            && <Self as Searcher>::front(old) <= <Self as Searcher>::front(new) && <Self as Searcher>::back(new) == <Self as Searcher>::back(old)
    ))]
    #[cfg_attr(flux, flux::opts(scrape_quals = true))]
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
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@old]) -> SearchStep{r: step_ok(<Self as Searcher>::haystack_of(old), <Self as Searcher>::back(new), <Self as Searcher>::back(old), <Self as Searcher>::exhausted(new), r)}
        requires <Self as Searcher>::inv(old)
        ensures self: Self[#new], <Self as Searcher>::inv(new) && <Self as Searcher>::haystack_of(new) == <Self as Searcher>::haystack_of(old)
            && <Self as Searcher>::back(new) <= <Self as Searcher>::back(old) && <Self as Searcher>::front(new) == <Self as Searcher>::front(old)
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
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@old]) -> Option<(usize{a: at(<Self as Searcher>::haystack_of(old), <Self as Searcher>::back(new), a)}, usize{b: between(<Self as Searcher>::haystack_of(old), <Self as Searcher>::back(new), <Self as Searcher>::back(old), b)})>{o: o || <Self as Searcher>::exhausted(new)}
        requires <Self as Searcher>::inv(old)
        ensures self: Self[#new], <Self as Searcher>::inv(new) && <Self as Searcher>::haystack_of(new) == <Self as Searcher>::haystack_of(old)
            && <Self as Searcher>::back(new) <= <Self as Searcher>::back(old) && <Self as Searcher>::front(new) == <Self as Searcher>::front(old)
    ))]
    #[cfg_attr(flux, flux::opts(scrape_quals = true))]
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
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@old]) -> Option<(usize{a: at(<Self as Searcher>::haystack_of(old), <Self as Searcher>::back(new), a)}, usize{b: between(<Self as Searcher>::haystack_of(old), <Self as Searcher>::back(new), <Self as Searcher>::back(old), b)})>{o: o || <Self as Searcher>::exhausted(new)}
        requires <Self as Searcher>::inv(old)
        ensures self: Self[#new], <Self as Searcher>::inv(new) && <Self as Searcher>::haystack_of(new) == <Self as Searcher>::haystack_of(old)
            && <Self as Searcher>::back(new) <= <Self as Searcher>::back(old) && <Self as Searcher>::front(new) == <Self as Searcher>::front(old)
    ))]
    #[cfg_attr(flux, flux::opts(scrape_quals = true))]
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
// Representation invariant C:
// - `finger <= finger_back <= haystack.len()`, and both are on char boundaries of `haystack`,
// - `utf8_size == needle.len_utf8()`, and `utf8_encoded[..utf8_size]` is the encoding of `needle`.
//
// Flux does not track the contents of an array, so it cannot state the second part. For Flux this type is opaque: code that
// it checks cannot build a value or touch a field. Every value comes from the functions that this type implements, whose
// contracts Flux trusts, and the Kani harnesses in `verify::char_searcher` prove those contracts together with all of C:
// each function establishes C, or keeps it when it starts from any state that satisfies it.
#[cfg_attr(flux, flux::opaque)]
#[cfg_attr(flux, flux::refined_by(h: str, finger: int, finger_back: int))]
#[cfg_attr(flux, flux::invariant(
    0 <= finger && finger <= finger_back && finger_back <= str_len(h) && str_len(h) <= isize::MAX
))]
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
    #[cfg_attr(
        flux,
        flux::trusted(
            reason = "reads a field of an opaque type; it has no contract, only the functions below call it"
        )
    )]
    fn utf8_size(&self) -> usize {
        self.utf8_size.into()
    }
}

#[cfg_attr(flux, flux::assoc(fn haystack_of(s: CharSearcher) -> str { s.h }))]
#[cfg_attr(flux, flux::assoc(fn front(s: CharSearcher) -> int { s.finger }))]
#[cfg_attr(flux, flux::assoc(fn back(s: CharSearcher) -> int { s.finger_back }))]
#[cfg_attr(flux, flux::assoc(fn exhausted(s: CharSearcher) -> bool { s.finger == s.finger_back }))]
#[cfg_attr(flux, flux::assoc(fn inv(s: CharSearcher) -> bool { str_is_char_boundary(s.h, s.finger) && str_is_char_boundary(s.h, s.finger_back) }))]
unsafe impl<'a> Searcher<'a> for CharSearcher<'a> {
    #[inline]
    #[cfg_attr(flux, flux::spec(fn(&Self[@s]) -> &str[<Self as Searcher>::haystack_of(s)]))]
    #[cfg_attr(
        flux,
        flux::trusted(
            reason = "`CharSearcher` is opaque; the Kani harness `verify::char_searcher::check_haystack` proves this contract and the representation invariant"
        )
    )]
    fn haystack(&self) -> &'a str {
        self.haystack
    }
    #[inline]
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@old]) -> SearchStep{r: step_ok(<Self as Searcher>::haystack_of(old), <Self as Searcher>::front(old), <Self as Searcher>::front(new), <Self as Searcher>::exhausted(new), r)}
        requires <Self as Searcher>::inv(old)
        ensures self: Self[#new], <Self as Searcher>::inv(new) && <Self as Searcher>::haystack_of(new) == <Self as Searcher>::haystack_of(old)
            && <Self as Searcher>::front(old) <= <Self as Searcher>::front(new) && <Self as Searcher>::back(new) == <Self as Searcher>::back(old)
    ))]
    #[cfg_attr(
        flux,
        flux::trusted(
            reason = "`CharSearcher` is opaque; the Kani harness `verify::char_searcher::check_next` proves this contract and the representation invariant"
        )
    )]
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
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@old]) -> Option<(usize{a: between(<Self as Searcher>::haystack_of(old), <Self as Searcher>::front(old), <Self as Searcher>::front(new), a)}, usize{b: at(<Self as Searcher>::haystack_of(old), <Self as Searcher>::front(new), b)})>{o: o || <Self as Searcher>::exhausted(new)}
        requires <Self as Searcher>::inv(old)
        ensures self: Self[#new], <Self as Searcher>::inv(new) && <Self as Searcher>::haystack_of(new) == <Self as Searcher>::haystack_of(old)
            && <Self as Searcher>::front(old) <= <Self as Searcher>::front(new) && <Self as Searcher>::back(new) == <Self as Searcher>::back(old)
    ))]
    #[cfg_attr(
        flux,
        flux::trusted(
            reason = "`CharSearcher` is opaque; the Kani harness `verify::char_searcher::check_next_match` proves this contract and the representation invariant"
        )
    )]
    fn next_match(&mut self) -> Option<(usize, usize)> {
        #[safety::loop_invariant(on_entry(self.finger) <= self.finger && self.finger <= self.finger_back)]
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
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@old]) -> SearchStep{r: step_ok(<Self as Searcher>::haystack_of(old), <Self as Searcher>::back(new), <Self as Searcher>::back(old), <Self as Searcher>::exhausted(new), r)}
        requires <Self as Searcher>::inv(old)
        ensures self: Self[#new], <Self as Searcher>::inv(new) && <Self as Searcher>::haystack_of(new) == <Self as Searcher>::haystack_of(old)
            && <Self as Searcher>::back(new) <= <Self as Searcher>::back(old) && <Self as Searcher>::front(new) == <Self as Searcher>::front(old)
    ))]
    #[cfg_attr(
        flux,
        flux::trusted(
            reason = "`CharSearcher` is opaque; the Kani harness `verify::char_searcher::check_next_back` proves this contract and the representation invariant"
        )
    )]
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
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@old]) -> Option<(usize{a: at(<Self as Searcher>::haystack_of(old), <Self as Searcher>::back(new), a)}, usize{b: between(<Self as Searcher>::haystack_of(old), <Self as Searcher>::back(new), <Self as Searcher>::back(old), b)})>{o: o || <Self as Searcher>::exhausted(new)}
        requires <Self as Searcher>::inv(old)
        ensures self: Self[#new], <Self as Searcher>::inv(new) && <Self as Searcher>::haystack_of(new) == <Self as Searcher>::haystack_of(old)
            && <Self as Searcher>::back(new) <= <Self as Searcher>::back(old) && <Self as Searcher>::front(new) == <Self as Searcher>::front(old)
    ))]
    #[cfg_attr(
        flux,
        flux::trusted(
            reason = "`CharSearcher` is opaque; the Kani harness `verify::char_searcher::check_next_match_back` proves this contract and the representation invariant"
        )
    )]
    fn next_match_back(&mut self) -> Option<(usize, usize)> {
        let haystack = self.haystack.as_bytes();
        #[safety::loop_invariant(self.finger <= self.finger_back && self.finger_back <= on_entry(self.finger_back))]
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
    #[cfg_attr(flux, flux::spec(
        fn(self: Self, haystack: &str[@h]) -> Self::Searcher{s: <Self::Searcher as Searcher>::inv(s) && <Self::Searcher as Searcher>::haystack_of(s) == h && <Self::Searcher as Searcher>::front(s) == 0 && <Self::Searcher as Searcher>::back(s) == str_len(h)}
    ))]
    #[cfg_attr(
        flux,
        flux::trusted(
            reason = "`CharSearcher` is opaque; the Kani harness `verify::char_searcher::check_into_searcher` proves this contract and the representation invariant"
        )
    )]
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
    // Neither the trait method nor this one has a spec, so nothing is assumed about the result.
    #[cfg_attr(
        flux,
        flux::trusted_impl(
            reason = "Flux cannot relate the default signatures at the unsized type `&[char]`"
        )
    )]
    fn matches(&mut self, c: char) -> bool {
        self.contains(&c)
    }
}

struct MultiCharEqPattern<C: MultiCharEq>(C);

#[derive(Clone, Debug)]
// Type invariant C: `char_indices` is the window `[front, front + rem)` of the haystack, and both ends are boundaries.
#[cfg_attr(flux, flux::refined_by(h: str, front: int, rem: int))]
#[cfg_attr(flux, flux::invariant(
    0 <= rem && str_is_char_boundary(h, front) && str_is_char_boundary(h, front + rem)
))]
struct MultiCharEqSearcher<'a, C: MultiCharEq> {
    char_eq: C,
    #[cfg_attr(flux, flux::field(&str[h]))]
    haystack: &'a str,
    #[cfg_attr(flux, flux::field(super::CharIndices[front, str_base(h), str_off(h) + front, rem]))]
    char_indices: super::CharIndices<'a>,
}

unsafe impl<C: MultiCharEq> Pattern for MultiCharEqPattern<C> {
    type Searcher<'a> = MultiCharEqSearcher<'a, C>;

    #[inline]
    #[cfg_attr(flux, flux::spec(fn(self: Self, haystack: &str[@h]) -> MultiCharEqSearcher<C>{s: s.h == h && s.front == 0 && s.rem == str_len(h)}))]
    fn into_searcher(self, haystack: &str) -> MultiCharEqSearcher<'_, C> {
        MultiCharEqSearcher { haystack, char_eq: self.0, char_indices: haystack.char_indices() }
    }
}

#[cfg_attr(flux, flux::assoc(fn haystack_of(s: MultiCharEqSearcher) -> str { s.h }))]
#[cfg_attr(flux, flux::assoc(fn front(s: MultiCharEqSearcher) -> int { s.front }))]
#[cfg_attr(flux, flux::assoc(fn back(s: MultiCharEqSearcher) -> int { s.front + s.rem }))]
#[cfg_attr(flux, flux::assoc(fn exhausted(s: MultiCharEqSearcher) -> bool { s.rem == 0 }))]
#[cfg_attr(flux, flux::assoc(fn inv(s: MultiCharEqSearcher) -> bool { true }))]
unsafe impl<'a, C: MultiCharEq> Searcher<'a> for MultiCharEqSearcher<'a, C> {
    #[inline]
    #[cfg_attr(flux, flux::spec(fn(&Self[@s]) -> &str[<Self as Searcher>::haystack_of(s)]))]
    fn haystack(&self) -> &'a str {
        self.haystack
    }

    #[inline]
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@old]) -> SearchStep{r: step_ok(<Self as Searcher>::haystack_of(old), <Self as Searcher>::front(old), <Self as Searcher>::front(new), <Self as Searcher>::exhausted(new), r)}
        requires <Self as Searcher>::inv(old)
        ensures self: Self[#new], <Self as Searcher>::inv(new) && <Self as Searcher>::haystack_of(new) == <Self as Searcher>::haystack_of(old)
            && <Self as Searcher>::front(old) <= <Self as Searcher>::front(new) && <Self as Searcher>::back(new) == <Self as Searcher>::back(old)
    ))]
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
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@old]) -> SearchStep{r: step_ok(<Self as Searcher>::haystack_of(old), <Self as Searcher>::back(new), <Self as Searcher>::back(old), <Self as Searcher>::exhausted(new), r)}
        requires <Self as Searcher>::inv(old)
        ensures self: Self[#new], <Self as Searcher>::inv(new) && <Self as Searcher>::haystack_of(new) == <Self as Searcher>::haystack_of(old)
            && <Self as Searcher>::back(new) <= <Self as Searcher>::back(old) && <Self as Searcher>::front(new) == <Self as Searcher>::front(old)
    ))]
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
        #[cfg_attr(flux, flux::spec(
            fn(self: Self, haystack: &str[@h]) -> Self::Searcher{s: <Self::Searcher as Searcher>::inv(s) && <Self::Searcher as Searcher>::haystack_of(s) == h && <Self::Searcher as Searcher>::front(s) == 0 && <Self::Searcher as Searcher>::back(s) == str_len(h)}
        ))]
        fn into_searcher<$a>(self, haystack: &$a str) -> Self::Searcher<$a> {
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
        #[cfg_attr(flux, flux::spec(fn(&Self[@s]) -> &str[<Self as Searcher>::haystack_of(s)]))]
        fn haystack(&self) -> &'a str {
            self.0.haystack()
        }
        #[inline]
        #[cfg_attr(flux, flux::spec(
            fn(self: &mut Self[@old]) -> SearchStep{r: step_ok(<Self as Searcher>::haystack_of(old), <Self as Searcher>::front(old), <Self as Searcher>::front(new), <Self as Searcher>::exhausted(new), r)}
            requires <Self as Searcher>::inv(old)
            ensures self: Self[#new], <Self as Searcher>::inv(new) && <Self as Searcher>::haystack_of(new) == <Self as Searcher>::haystack_of(old)
                && <Self as Searcher>::front(old) <= <Self as Searcher>::front(new) && <Self as Searcher>::back(new) == <Self as Searcher>::back(old)
        ))]
        fn next(&mut self) -> SearchStep {
            self.0.next()
        }
        #[inline]
        #[cfg_attr(flux, flux::spec(
            fn(self: &mut Self[@old]) -> Option<(usize{a: between(<Self as Searcher>::haystack_of(old), <Self as Searcher>::front(old), <Self as Searcher>::front(new), a)}, usize{b: at(<Self as Searcher>::haystack_of(old), <Self as Searcher>::front(new), b)})>{o: o || <Self as Searcher>::exhausted(new)}
            requires <Self as Searcher>::inv(old)
            ensures self: Self[#new], <Self as Searcher>::inv(new) && <Self as Searcher>::haystack_of(new) == <Self as Searcher>::haystack_of(old)
                && <Self as Searcher>::front(old) <= <Self as Searcher>::front(new) && <Self as Searcher>::back(new) == <Self as Searcher>::back(old)
        ))]
        fn next_match(&mut self) -> Option<(usize, usize)> {
            self.0.next_match()
        }
        #[inline]
        #[cfg_attr(flux, flux::spec(
            fn(self: &mut Self[@old]) -> Option<(usize{a: between(<Self as Searcher>::haystack_of(old), <Self as Searcher>::front(old), <Self as Searcher>::front(new), a)}, usize{b: at(<Self as Searcher>::haystack_of(old), <Self as Searcher>::front(new), b)})>{o: o || <Self as Searcher>::exhausted(new)}
            requires <Self as Searcher>::inv(old)
            ensures self: Self[#new], <Self as Searcher>::inv(new) && <Self as Searcher>::haystack_of(new) == <Self as Searcher>::haystack_of(old)
                && <Self as Searcher>::front(old) <= <Self as Searcher>::front(new) && <Self as Searcher>::back(new) == <Self as Searcher>::back(old)
        ))]
        fn next_reject(&mut self) -> Option<(usize, usize)> {
            self.0.next_reject()
        }
    };
    (reverse) => {
        #[inline]
        #[cfg_attr(flux, flux::spec(
            fn(self: &mut Self[@old]) -> SearchStep{r: step_ok(<Self as Searcher>::haystack_of(old), <Self as Searcher>::back(new), <Self as Searcher>::back(old), <Self as Searcher>::exhausted(new), r)}
            requires <Self as Searcher>::inv(old)
            ensures self: Self[#new], <Self as Searcher>::inv(new) && <Self as Searcher>::haystack_of(new) == <Self as Searcher>::haystack_of(old)
                && <Self as Searcher>::back(new) <= <Self as Searcher>::back(old) && <Self as Searcher>::front(new) == <Self as Searcher>::front(old)
        ))]
        fn next_back(&mut self) -> SearchStep {
            self.0.next_back()
        }
        #[inline]
        #[cfg_attr(flux, flux::spec(
            fn(self: &mut Self[@old]) -> Option<(usize{a: at(<Self as Searcher>::haystack_of(old), <Self as Searcher>::back(new), a)}, usize{b: between(<Self as Searcher>::haystack_of(old), <Self as Searcher>::back(new), <Self as Searcher>::back(old), b)})>{o: o || <Self as Searcher>::exhausted(new)}
            requires <Self as Searcher>::inv(old)
            ensures self: Self[#new], <Self as Searcher>::inv(new) && <Self as Searcher>::haystack_of(new) == <Self as Searcher>::haystack_of(old)
                && <Self as Searcher>::back(new) <= <Self as Searcher>::back(old) && <Self as Searcher>::front(new) == <Self as Searcher>::front(old)
        ))]
        fn next_match_back(&mut self) -> Option<(usize, usize)> {
            self.0.next_match_back()
        }
        #[inline]
        #[cfg_attr(flux, flux::spec(
            fn(self: &mut Self[@old]) -> Option<(usize{a: at(<Self as Searcher>::haystack_of(old), <Self as Searcher>::back(new), a)}, usize{b: between(<Self as Searcher>::haystack_of(old), <Self as Searcher>::back(new), <Self as Searcher>::back(old), b)})>{o: o || <Self as Searcher>::exhausted(new)}
            requires <Self as Searcher>::inv(old)
            ensures self: Self[#new], <Self as Searcher>::inv(new) && <Self as Searcher>::haystack_of(new) == <Self as Searcher>::haystack_of(old)
                && <Self as Searcher>::back(new) <= <Self as Searcher>::back(old) && <Self as Searcher>::front(new) == <Self as Searcher>::front(old)
        ))]
        fn next_reject_back(&mut self) -> Option<(usize, usize)> {
            self.0.next_reject_back()
        }
    };
}

// Flux does not normalize a projection in the type of a field when it folds the struct, so under `cfg(flux)` the
// field of the four wrappers below is written as the type the projection stands for (rustc checks they are the same:
// `into_searcher` builds the wrapper from a value of the projection type).

/// Associated type for `<[char; N] as Pattern>::Searcher<'a>`.
#[derive(Clone, Debug)]
#[cfg_attr(flux, flux::refined_by(s: MultiCharEqSearcher))]
pub struct CharArraySearcher<'a, const N: usize>(
    #[cfg(not(flux))] <MultiCharEqPattern<[char; N]> as Pattern>::Searcher<'a>,
    #[cfg(flux)]
    #[flux::field(MultiCharEqSearcher<[char; N]>[s])]
    MultiCharEqSearcher<'a, [char; N]>,
);

/// Associated type for `<&[char; N] as Pattern>::Searcher<'a>`.
#[derive(Clone, Debug)]
#[cfg_attr(flux, flux::refined_by(s: MultiCharEqSearcher))]
pub struct CharArrayRefSearcher<'a, 'b, const N: usize>(
    #[cfg(not(flux))] <MultiCharEqPattern<&'b [char; N]> as Pattern>::Searcher<'a>,
    #[cfg(flux)]
    #[flux::field(MultiCharEqSearcher<&[char; N]>[s])]
    MultiCharEqSearcher<'a, &'b [char; N]>,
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

#[cfg_attr(flux, flux::assoc(fn haystack_of(s: CharArraySearcher) -> str { s.s.h }))]
#[cfg_attr(flux, flux::assoc(fn front(s: CharArraySearcher) -> int { s.s.front }))]
#[cfg_attr(flux, flux::assoc(fn back(s: CharArraySearcher) -> int { s.s.front + s.s.rem }))]
#[cfg_attr(flux, flux::assoc(fn exhausted(s: CharArraySearcher) -> bool { s.s.rem == 0 }))]
#[cfg_attr(flux, flux::assoc(fn inv(s: CharArraySearcher) -> bool { true }))]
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

#[cfg_attr(flux, flux::assoc(fn haystack_of(s: CharArrayRefSearcher) -> str { s.s.h }))]
#[cfg_attr(flux, flux::assoc(fn front(s: CharArrayRefSearcher) -> int { s.s.front }))]
#[cfg_attr(flux, flux::assoc(fn back(s: CharArrayRefSearcher) -> int { s.s.front + s.s.rem }))]
#[cfg_attr(flux, flux::assoc(fn exhausted(s: CharArrayRefSearcher) -> bool { s.s.rem == 0 }))]
#[cfg_attr(flux, flux::assoc(fn inv(s: CharArrayRefSearcher) -> bool { true }))]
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
#[cfg_attr(flux, flux::refined_by(s: MultiCharEqSearcher))]
pub struct CharSliceSearcher<'a, 'b>(
    #[cfg(not(flux))] <MultiCharEqPattern<&'b [char]> as Pattern>::Searcher<'a>,
    #[cfg(flux)]
    #[flux::field(MultiCharEqSearcher<&[char]>[s])]
    MultiCharEqSearcher<'a, &'b [char]>,
);

#[cfg_attr(flux, flux::assoc(fn haystack_of(s: CharSliceSearcher) -> str { s.s.h }))]
#[cfg_attr(flux, flux::assoc(fn front(s: CharSliceSearcher) -> int { s.s.front }))]
#[cfg_attr(flux, flux::assoc(fn back(s: CharSliceSearcher) -> int { s.s.front + s.s.rem }))]
#[cfg_attr(flux, flux::assoc(fn exhausted(s: CharSliceSearcher) -> bool { s.s.rem == 0 }))]
#[cfg_attr(flux, flux::assoc(fn inv(s: CharSliceSearcher) -> bool { true }))]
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
#[cfg_attr(flux, flux::refined_by(s: MultiCharEqSearcher))]
pub struct CharPredicateSearcher<'a, F>(
    #[cfg(not(flux))] <MultiCharEqPattern<F> as Pattern>::Searcher<'a>,
    #[cfg(flux)]
    #[flux::field(MultiCharEqSearcher<F>[s])]
    MultiCharEqSearcher<'a, F>,
)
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
#[cfg_attr(flux, flux::assoc(fn haystack_of(s: CharPredicateSearcher) -> str { s.s.h }))]
#[cfg_attr(flux, flux::assoc(fn front(s: CharPredicateSearcher) -> int { s.s.front }))]
#[cfg_attr(flux, flux::assoc(fn back(s: CharPredicateSearcher) -> int { s.s.front + s.s.rem }))]
#[cfg_attr(flux, flux::assoc(fn exhausted(s: CharPredicateSearcher) -> bool { s.s.rem == 0 }))]
#[cfg_attr(flux, flux::assoc(fn inv(s: CharPredicateSearcher) -> bool { true }))]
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
    #[cfg(not(flux))]
    pattern_methods!('a, StrSearcher<'a, 'b>, |&s| s, |s| s);
    // Flux infers no relation between the argument and the result of the closure `|s| s`
    #[cfg(flux)]
    pattern_methods!('a, StrSearcher<'a, 'b>, |&s| s, crate::convert::identity);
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
    #[cfg_attr(flux, flux::spec(fn(self: Self, haystack: &str[@h]) -> StrSearcher{s: s.h == h && s.front == 0 && s.back == str_len(h)}))]
    fn into_searcher(self, haystack: &str) -> StrSearcher<'_, 'b> {
        StrSearcher::new(haystack, self)
    }

    /// Checks whether the pattern matches at the front of the haystack.
    #[inline]
    #[cfg_attr(flux, flux::spec(fn(self: &str[@n], haystack: &str[@h]) -> bool{r: r => str_is_char_boundary(h, str_len(n))}))]
    #[cfg_attr(
        flux,
        flux::trusted(
            reason = "Challenge 20, assumptions 1 and 3: `starts_with` compares bytes, and a valid UTF-8 prefix of a valid UTF-8 string ends on a boundary"
        )
    )]
    fn is_prefix_of(self, haystack: &str) -> bool {
        haystack.as_bytes().starts_with(self.as_bytes())
    }

    /// Checks whether the pattern matches anywhere in the haystack
    #[inline]
    #[cfg_attr(flux, flux::trusted(reason = "Challenge 21 (substring search), out of scope"))]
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
    #[cfg_attr(flux, flux::spec(fn(self: &str[@n], haystack: &str[@h]) -> bool{r: r => str_is_char_boundary(h, str_len(h) - str_len(n))}))]
    #[cfg_attr(
        flux,
        flux::trusted(
            reason = "Challenge 20, assumptions 1 and 3: `ends_with` compares bytes, and a valid UTF-8 suffix of a valid UTF-8 string starts on a boundary"
        )
    )]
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
// Substring search is Challenge 21: the type is opaque here and its methods are trusted to satisfy the trait contract.
#[cfg_attr(flux, flux::opaque)]
#[cfg_attr(flux, flux::refined_by(h: str, front: int, back: int))]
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

#[cfg_attr(flux, flux::trusted(reason = "Challenge 21 (substring search), out of scope"))]
impl<'a, 'b> StrSearcher<'a, 'b> {
    #[cfg_attr(flux, flux::spec(fn(haystack: &str[@h], needle: &str) -> StrSearcher{s: s.h == h && s.front == 0 && s.back == str_len(h)}))]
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

#[cfg_attr(flux, flux::assoc(fn haystack_of(s: StrSearcher) -> str { s.h }))]
#[cfg_attr(flux, flux::assoc(fn front(s: StrSearcher) -> int { s.front }))]
#[cfg_attr(flux, flux::assoc(fn back(s: StrSearcher) -> int { s.back }))]
// Nothing is claimed: the two cursors of a `StrSearcher` are independent, and `Done` depends on more state.
#[cfg_attr(flux, flux::assoc(fn exhausted(s: StrSearcher) -> bool { true }))]
#[cfg_attr(flux, flux::assoc(fn inv(s: StrSearcher) -> bool { true }))]
#[cfg_attr(flux, flux::trusted(reason = "Challenge 21 (substring search), out of scope"))]
unsafe impl<'a, 'b> Searcher<'a> for StrSearcher<'a, 'b> {
    #[inline]
    #[cfg_attr(flux, flux::spec(fn(&Self[@s]) -> &str[<Self as Searcher>::haystack_of(s)]))]
    fn haystack(&self) -> &'a str {
        self.haystack
    }

    #[inline]
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@old]) -> SearchStep{r: step_ok(<Self as Searcher>::haystack_of(old), <Self as Searcher>::front(old), <Self as Searcher>::front(new), <Self as Searcher>::exhausted(new), r)}
        requires <Self as Searcher>::inv(old)
        ensures self: Self[#new], <Self as Searcher>::inv(new) && <Self as Searcher>::haystack_of(new) == <Self as Searcher>::haystack_of(old)
            && <Self as Searcher>::front(old) <= <Self as Searcher>::front(new) && <Self as Searcher>::back(new) == <Self as Searcher>::back(old)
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
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@old]) -> Option<(usize{a: between(<Self as Searcher>::haystack_of(old), <Self as Searcher>::front(old), <Self as Searcher>::front(new), a)}, usize{b: at(<Self as Searcher>::haystack_of(old), <Self as Searcher>::front(new), b)})>{o: o || <Self as Searcher>::exhausted(new)}
        requires <Self as Searcher>::inv(old)
        ensures self: Self[#new], <Self as Searcher>::inv(new) && <Self as Searcher>::haystack_of(new) == <Self as Searcher>::haystack_of(old)
            && <Self as Searcher>::front(old) <= <Self as Searcher>::front(new) && <Self as Searcher>::back(new) == <Self as Searcher>::back(old)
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

#[cfg_attr(flux, flux::trusted(reason = "Challenge 21 (substring search), out of scope"))]
unsafe impl<'a, 'b> ReverseSearcher<'a> for StrSearcher<'a, 'b> {
    #[inline]
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@old]) -> SearchStep{r: step_ok(<Self as Searcher>::haystack_of(old), <Self as Searcher>::back(new), <Self as Searcher>::back(old), <Self as Searcher>::exhausted(new), r)}
        requires <Self as Searcher>::inv(old)
        ensures self: Self[#new], <Self as Searcher>::inv(new) && <Self as Searcher>::haystack_of(new) == <Self as Searcher>::haystack_of(old)
            && <Self as Searcher>::back(new) <= <Self as Searcher>::back(old) && <Self as Searcher>::front(new) == <Self as Searcher>::front(old)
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
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@old]) -> Option<(usize{a: at(<Self as Searcher>::haystack_of(old), <Self as Searcher>::back(new), a)}, usize{b: between(<Self as Searcher>::haystack_of(old), <Self as Searcher>::back(new), <Self as Searcher>::back(old), b)})>{o: o || <Self as Searcher>::exhausted(new)}
        requires <Self as Searcher>::inv(old)
        ensures self: Self[#new], <Self as Searcher>::inv(new) && <Self as Searcher>::haystack_of(new) == <Self as Searcher>::haystack_of(old)
            && <Self as Searcher>::back(new) <= <Self as Searcher>::back(old) && <Self as Searcher>::front(new) == <Self as Searcher>::front(old)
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
#[cfg_attr(flux, flux::trusted(reason = "Challenge 21 (substring search), out of scope"))]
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
#[cfg_attr(flux, flux::trusted(reason = "Challenge 21 (substring search), out of scope"))]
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
#[cfg_attr(flux, flux::trusted(reason = "Challenge 21 (substring search), out of scope"))]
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

    /// Stands for `CharSearcher::next_match` in contract harnesses of other modules that link it only through the formatting
    /// of panic messages. It has a loop contract, so Kani would apply loop contracts to the whole harness, and CBMC 6.11 then
    /// rejects the loops that have none. If it ever ran, the harness would fail.
    // `'a: 'a` makes the lifetime early bound, like the one of the impl.
    pub(crate) fn never_runs<'a>(_: &mut CharSearcher<'a>) -> Option<(usize, usize)>
    where
        'a: 'a,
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

    /// Challenge 20: `CharSearcher`, for a haystack of symbolic length (up to `MAX_LEN` bytes) and no unwinding bound over it.
    ///
    /// Flux trusts the contracts of all the functions that `CharSearcher` implements. They are proved here, together with the
    /// representation invariant C (see the type). `into_searcher` creates C. Every other function starts from an arbitrary
    /// state that satisfies C, and must keep C, satisfy every clause of its `flux::spec`, and leave the needle and its cached
    /// encoding as they were. The default methods of the traits reach a `CharSearcher` only through these functions, so C
    /// holds in every reachable state.
    ///
    /// The contracts of `Chars::next`, `Chars::next_back`, `str::as_bytes`, `str::chars` and `str::get_unchecked`, which Flux
    /// trusts for the other searchers, are proved here too.
    ///
    /// That the haystack is valid UTF-8 (assumption 3 of the challenge) is assumed only at one position per harness, through
    /// `utf8_at`: the code point next to the cursor for the four steps, and the code point at the start of the match, after
    /// the call, for `next_match` and `next_match_back`.
    ///
    /// `next`, `next_back`, `into_searcher` and `clone` run the real code to the bottom, including the decoder. Two slice
    /// functions are replaced in `next_match` and `next_match_back` (assumption 1): `memchr`/`memrchr` and the comparison
    /// of the bytes of two slices. `check_memchr_model` and `check_bytes_equal_model` compare the models with the real code.
    /// (Under `cfg(kani)`, `memchr` always runs its simple loop. `check_memchr_aligned_equiv_naive` in `slice::memchr`
    /// compares that loop with the one for long slices.)
    ///
    /// Loop contracts prove partial correctness: what holds if the two loops end, not that they end.
    ///
    /// The symbolic haystack, the model of `memchr`, the invariant with the cached encoding and the assumption at the start of
    /// a match follow PR #740 by hung1962003.
    mod char_searcher {
        use super::super::*;

        /// The longest object that CBMC can address with the `--object-bits 12` of `scripts/run-kani.sh`: 52 bits of signed
        /// offset are left. A limit of the tool, not of the proof: nothing here depends on its value.
        const MAX_LEN: usize = (1 << 51) - 1;

        unsafe extern "C" {
            /// Not an allocator: CBMC replaces it with its own model, a new object of `size` bytes with arbitrary values. (The
            /// `malloc` of C would return uninitialized memory. `core` has no allocator.)
            fn malloc(size: usize) -> *mut u8;
        }

        /// A string of any length up to `MAX_LEN` and any contents, valid UTF-8 or not: see `utf8_at`.
        fn any_haystack() -> &'static str {
            let len: usize = kani::any();
            kani::assume(len <= MAX_LEN);
            if len == 0 {
                return "";
            }
            // SAFETY: the object has `len` bytes, and in the model of CBMC all of them have a value. They are arbitrary on
            // purpose, so the `str` may not be valid UTF-8. That is not immediate undefined behavior, but functions of `str`
            // may rely on validity. The ones that the harnesses reach before they assume `utf8_at` do not: they use the length,
            // the address, or the value of single bytes. So the proofs cover every valid string, and more.
            unsafe {
                let ptr = malloc(len);
                kani::assume(!ptr.is_null());
                crate::str::from_utf8_unchecked(crate::slice::from_raw_parts(ptr, len))
            }
        }

        fn is_cont(byte: u8) -> bool {
            byte & 0b1100_0000 == 0b1000_0000
        }

        /// The width of the well-formed code point (Unicode, table 3-7) at the start of `w` that is followed by the start of
        /// another one. 0 if there is none.
        fn code_point_width(w: [u8; 5]) -> usize {
            let width = match (w[0], w[1]) {
                (0x00..=0x7F, _) => 1,
                (0xC2..=0xDF, 0x80..=0xBF) => 2,
                (0xE0, 0xA0..=0xBF)
                | (0xE1..=0xEC | 0xEE..=0xEF, 0x80..=0xBF)
                | (0xED, 0x80..=0x9F)
                    if is_cont(w[2]) =>
                {
                    3
                }
                (0xF0, 0x90..=0xBF) | (0xF1..=0xF3, 0x80..=0xBF) | (0xF4, 0x80..=0x8F)
                    if is_cont(w[2]) && is_cont(w[3]) =>
                {
                    4
                }
                _ => return 0,
            };
            if is_cont(w[width]) { 0 } else { width }
        }

        /// What valid UTF-8 says about position `i`: it is the end, or its byte belongs to a code point. Every position of
        /// every valid string satisfies it (`check_utf8_at_holds_for_valid_utf8`).
        fn utf8_at(h: &str, i: usize) -> bool {
            let h = h.as_bytes();
            if i >= h.len() {
                return true;
            }
            // the bytes around `i`, each one read once: no code point starts before the string, and one can end at its end
            let at = |k: usize| {
                if i + k < 3 {
                    0xFF
                } else if i + k - 3 < h.len() {
                    h[i + k - 3]
                } else {
                    0
                }
            };
            let [a, b, c, d, e, f, g, z] = [at(0), at(1), at(2), at(3), at(4), at(5), at(6), at(7)];
            code_point_width([d, e, f, g, z]) > 0
                || code_point_width([c, d, e, f, g]) > 1
                || code_point_width([b, c, d, e, f]) > 2
                || code_point_width([a, b, c, d, e]) > 3
        }

        /// The bytes `h[i..i + 4]`, with zeros after the end of `h`.
        fn four_bytes_at(h: &str, i: usize) -> [u8; 4] {
            let h = h.as_bytes();
            let at = |k: usize| if i + k < h.len() { h[i + k] } else { 0 };
            [at(0), at(1), at(2), at(3)]
        }

        /// Whether `bytes` starts with the UTF-8 encoding of `c`, by the definition of the encoding.
        fn is_encoding(c: char, bytes: [u8; 4]) -> bool {
            let code = c as u32;
            let cont = |shift: u32| (0x80 | (code >> shift & 0x3F)) as u8;
            let [b0, b1, b2, b3] = bytes;
            match c.len_utf8() {
                1 => b0 as u32 == code,
                2 => b0 as u32 == 0xC0 | code >> 6 && b1 == cont(0),
                3 => b0 as u32 == 0xE0 | code >> 12 && b1 == cont(6) && b2 == cont(0),
                _ => {
                    code <= char::MAX as u32
                        && b0 as u32 == 0xF0 | code >> 18
                        && b1 == cont(12)
                        && b2 == cont(6)
                        && b3 == cont(0)
                }
            }
        }

        /// The type invariant C.
        fn invariant(s: &CharSearcher<'_>) -> bool {
            s.finger <= s.finger_back
                && s.finger_back <= s.haystack.len()
                && s.haystack.is_char_boundary(s.finger)
                && s.haystack.is_char_boundary(s.finger_back)
                && s.utf8_size as usize == s.needle.len_utf8()
                && is_encoding(s.needle, s.utf8_encoded)
        }

        /// Two copies of an arbitrary searcher that satisfies C: one to call a method on, and one to compare with.
        fn any_searcher() -> (CharSearcher<'static>, CharSearcher<'static>) {
            let haystack = any_haystack();
            let (finger, finger_back): (usize, usize) = (kani::any(), kani::any());
            let (needle, utf8_size): (char, u8) = (kani::any(), kani::any());
            let utf8_encoded: [u8; 4] = kani::any();
            let new =
                || CharSearcher { haystack, finger, finger_back, needle, utf8_size, utf8_encoded };
            kani::assume(invariant(&new()));
            (new(), new())
        }

        /// C holds, and only the cursors may differ from `old`.
        fn check_invariant_and_frame(s: &CharSearcher<'_>, old: &CharSearcher<'_>) {
            assert!(invariant(s));
            assert!(crate::ptr::eq(s.haystack, old.haystack));
            assert!(s.needle == old.needle && s.utf8_size == old.utf8_size);
            let ([a0, a1, a2, a3], [b0, b1, b2, b3]) = (s.utf8_encoded, old.utf8_encoded);
            assert!(a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3);
        }

        /// Whether the bytes `a..b` of the haystack are the cached encoding of the needle.
        fn is_needle(s: &CharSearcher<'_>, a: usize, b: usize) -> bool {
            let size = s.utf8_size as usize;
            let ([h0, h1, h2, h3], [n0, n1, n2, n3]) =
                (four_bytes_at(s.haystack, a), s.utf8_encoded);
            b - a == size
                && h0 == n0
                && (size < 2 || h1 == n1)
                && (size < 3 || h2 == n2)
                && (size < 4 || h3 == n3)
        }

        /// The contract of `next_match`.
        fn check_forward(
            s: &CharSearcher<'_>,
            old: &CharSearcher<'_>,
            range: Option<(usize, usize)>,
        ) {
            check_invariant_and_frame(s, old);
            assert!(old.finger <= s.finger && s.finger_back == old.finger_back);
            match range {
                Some((a, b)) => {
                    assert!(old.finger <= a && a <= b && b == s.finger);
                    assert!(s.haystack.is_char_boundary(a) && s.haystack.is_char_boundary(b));
                }
                None => assert!(s.finger == s.finger_back),
            }
        }

        /// The contract of `next_match_back`.
        fn check_backward(
            s: &CharSearcher<'_>,
            old: &CharSearcher<'_>,
            range: Option<(usize, usize)>,
        ) {
            check_invariant_and_frame(s, old);
            assert!(s.finger_back <= old.finger_back && s.finger == old.finger);
            match range {
                Some((a, b)) => {
                    assert!(s.finger_back == a && a <= b && b <= old.finger_back);
                    assert!(s.haystack.is_char_boundary(a) && s.haystack.is_char_boundary(b));
                }
                None => assert!(s.finger == s.finger_back),
            }
        }

        #[kani::proof]
        fn check_into_searcher() {
            let haystack = any_haystack();
            let needle: char = kani::any();
            let s = needle.into_searcher(haystack);
            assert!(invariant(&s));
            assert!(crate::ptr::eq(s.haystack, haystack) && s.needle == needle);
            assert!(s.finger == 0 && s.finger_back == haystack.len());
            kani::cover(
                needle.len_utf8() == 4 && haystack.len() == MAX_LEN,
                "the longest haystack",
            );
        }

        #[kani::proof]
        fn check_haystack() {
            let (s, old) = any_searcher();
            assert!(crate::ptr::eq(s.haystack(), old.haystack));
        }

        #[kani::proof]
        fn check_clone() {
            let (s, old) = any_searcher();
            let t = s.clone();
            check_invariant_and_frame(&t, &old);
            assert!(t.finger == old.finger && t.finger_back == old.finger_back);
        }

        #[kani::proof]
        fn check_next() {
            let (mut s, old) = any_searcher();
            kani::assume(utf8_at(old.haystack, old.finger));
            let step = s.next();
            match step {
                SearchStep::Match(a, b) | SearchStep::Reject(a, b) => {
                    assert!(a == old.finger && a < b);
                    assert!(matches!(step, SearchStep::Match(..)) == is_needle(&old, a, b));
                    check_forward(&s, &old, Some((a, b)));
                }
                SearchStep::Done => {
                    assert!(s.finger == old.finger);
                    check_forward(&s, &old, None);
                }
            }
            kani::cover(matches!(step, SearchStep::Match(a, b) if b - a == 4), "a match");
            kani::cover(matches!(step, SearchStep::Reject(a, _) if a > 4096), "a reject, far away");
            kani::cover(matches!(step, SearchStep::Done), "done");
        }

        #[kani::proof]
        fn check_next_back() {
            let (mut s, old) = any_searcher();
            kani::assume(old.finger_back == 0 || utf8_at(old.haystack, old.finger_back - 1));
            let step = s.next_back();
            match step {
                SearchStep::Match(a, b) | SearchStep::Reject(a, b) => {
                    assert!(b == old.finger_back && a < b);
                    assert!(matches!(step, SearchStep::Match(..)) == is_needle(&old, a, b));
                    check_backward(&s, &old, Some((a, b)));
                }
                SearchStep::Done => {
                    assert!(s.finger_back == old.finger_back);
                    check_backward(&s, &old, None);
                }
            }
            kani::cover(matches!(step, SearchStep::Match(a, b) if b - a == 4), "a match");
            kani::cover(matches!(step, SearchStep::Reject(a, _) if a > 4096), "a reject, far away");
            kani::cover(matches!(step, SearchStep::Done), "done");
        }

        /// An arbitrary part of a haystack between two char boundaries, and the index in the haystack where it starts.
        fn any_part(h: &'static str) -> (&'static str, usize) {
            let (start, end): (usize, usize) = (kani::any(), kani::any());
            kani::assume(start <= end && end <= h.len());
            kani::assume(h.is_char_boundary(start) && h.is_char_boundary(end));
            // SAFETY: the range is in bounds and on char boundaries
            (unsafe { h.get_unchecked(start..end) }, start)
        }

        /// The contracts of `str::as_bytes`, `str::chars` and `str::get_unchecked` (for the two types of range that the checked
        /// code uses), which Flux trusts: the result is the whole string, or that window of it.
        #[kani::proof]
        fn check_str_views() {
            let h = any_haystack();
            // `str::len` calls `as_bytes`, so compare with the length in the reference itself
            assert!(h.as_bytes().len() == crate::ptr::metadata(h));
            assert!(h.as_bytes().as_ptr() == crate::ptr::from_ref(h) as *const u8);
            let (part, _) = any_part(h);
            let whole = |ptr: *const u8, len: usize| ptr == part.as_ptr() && len == part.len();
            let (bytes, chars) = (part.as_bytes(), part.chars());
            assert!(whole(bytes.as_ptr(), bytes.len()));
            assert!(whole(chars.iter.as_slice().as_ptr(), chars.iter.len()));
            let mid: usize = kani::any();
            kani::assume(part.is_char_boundary(mid));
            // SAFETY: `mid` is on a char boundary
            let (head, tail) = unsafe { (part.get_unchecked(..mid), part.get_unchecked(mid..)) };
            assert!(head.len() == mid && head.as_ptr() == part.as_ptr());
            assert!(tail.len() == part.len() - mid);
            assert!(tail.as_ptr() == part.as_ptr().wrapping_add(mid));
            kani::cover(0 < mid && mid < part.len(), "a cut inside the string");
        }

        /// The contract of `Chars::next`, which Flux trusts. Here the decoder and `from_u32_unchecked` are the real ones.
        #[kani::proof]
        fn check_chars_next() {
            let h = any_haystack();
            let (part, start) = any_part(h);
            kani::assume(utf8_at(h, start));
            let mut chars = part.chars();
            let c = chars.next();
            let rest = chars.as_str();
            assert!(c.is_some() == !part.is_empty());
            let width = c.map_or(0, char::len_utf8);
            assert!(width <= part.len() && part.is_char_boundary(width));
            assert!(rest.len() == part.len() - width);
            assert!(rest.as_ptr() == part.as_ptr().wrapping_add(width));
            assert!(c.is_none_or(|c| is_encoding(c, four_bytes_at(part, 0))));
            kani::cover(width == 4 && !rest.is_empty(), "4 bytes and more after them");
            kani::cover(c.is_none(), "an empty string");
        }

        /// The contract of `Chars::next_back`, which Flux trusts.
        #[kani::proof]
        fn check_chars_next_back() {
            let h = any_haystack();
            let (part, start) = any_part(h);
            let end = start + part.len();
            kani::assume(end == 0 || utf8_at(h, end - 1));
            let mut chars = part.chars();
            let c = chars.next_back();
            let rest = chars.as_str();
            assert!(c.is_some() == !part.is_empty());
            let width = c.map_or(0, char::len_utf8);
            assert!(width <= part.len() && part.is_char_boundary(part.len() - width));
            assert!(rest.len() == part.len() - width && rest.as_ptr() == part.as_ptr());
            assert!(c.is_none_or(|c| is_encoding(c, four_bytes_at(part, rest.len()))));
            kani::cover(width == 4 && !rest.is_empty(), "4 bytes and more before them");
            kani::cover(c.is_none(), "an empty string");
        }

        /// Model of `memchr` and `memrchr`: any index of `x`, or `None`. The real functions return the first and the last
        /// one, and `None` only if there is none, so the model allows more results.
        fn any_index_of(x: u8, text: &[u8]) -> Option<usize> {
            if kani::any() {
                return None;
            }
            let i: usize = kani::any();
            kani::assume(i < text.len() && text[i] == x);
            Some(i)
        }

        /// Model of the comparison of two slices of the same length, for up to 4 bytes, without a loop.
        ///
        /// # Safety
        ///
        /// `lhs` and `rhs` are readable for `len` elements.
        unsafe fn bytes_equal<A, B>(lhs: *const A, rhs: *const B, len: usize) -> bool {
            assert!(size_of::<A>() == 1 && size_of::<B>() == 1 && len <= 4);
            let (lhs, rhs) = (lhs as *const u8, rhs as *const u8);
            // SAFETY: `i < len`
            let same = |i: usize| i >= len || unsafe { *lhs.add(i) == *rhs.add(i) };
            same(0) && same(1) && same(2) && same(3)
        }

        // EA 81 81: the byte that the search looks for appears twice. `memchr` stops first at the wrong one.
        const REPEATED_LAST_BYTE: char = '\u{A041}';

        #[kani::proof]
        #[kani::stub(crate::slice::memchr::memchr, any_index_of)]
        #[kani::stub(<u8 as crate::slice::cmp::SlicePartialEq<u8>>::equal_same_length, bytes_equal)]
        fn check_next_match() {
            let (mut s, old) = any_searcher();
            let range = s.next_match();
            if let Some((a, b)) = range {
                kani::assume(utf8_at(old.haystack, a));
                assert!(is_needle(&old, a, b));
            }
            check_forward(&s, &old, range);
            kani::cover(range.is_some_and(|(a, _)| a > old.finger + 4096), "a match, far away");
            kani::cover(range.is_some() && s.needle == REPEATED_LAST_BYTE, "a match of U+A041");
            kani::cover(range.is_none() && old.finger < old.finger_back, "no match");
        }

        #[kani::proof]
        #[kani::stub(crate::slice::memchr::memrchr, any_index_of)]
        #[kani::stub(<u8 as crate::slice::cmp::SlicePartialEq<u8>>::equal_same_length, bytes_equal)]
        fn check_next_match_back() {
            let (mut s, old) = any_searcher();
            let range = s.next_match_back();
            if let Some((a, b)) = range {
                kani::assume(utf8_at(old.haystack, a));
                assert!(is_needle(&old, a, b));
            }
            check_backward(&s, &old, range);
            kani::cover(
                range.is_some_and(|(_, b)| b + 4096 < old.finger_back),
                "a match, far away",
            );
            // the last byte of the range is the one that the search looks for, and it does not end a match
            kani::cover(
                range.is_some_and(|(a, b)| {
                    let h = old.haystack.as_bytes();
                    b + 1 < old.finger_back
                        && b - a == 3
                        && h[old.finger_back - 1] == h[b - 1]
                        && h[old.finger_back - 2] != h[b - 2]
                }),
                "a match before a false candidate",
            );
            kani::cover(range.is_none() && old.finger < old.finger_back, "no match");
        }

        /// The assumption `utf8_at` excludes no valid string. It looks at the code point that contains the position and at
        /// the first byte after it, so two code points and the end of the string cover every case.
        #[kani::proof]
        fn check_utf8_at_holds_for_valid_utf8() {
            let (c, d): (char, char) = (kani::any(), kani::any());
            let mut bytes = [0u8; 8];
            let n = c.encode_utf8(&mut bytes).len();
            let end = if kani::any() { n } else { n + d.encode_utf8(&mut bytes[n..]).len() };
            // SAFETY: the bytes are the encodings of one or two chars
            let s = unsafe { crate::str::from_utf8_unchecked(&bytes[..end]) };
            let i: usize = kani::any();
            assert!(utf8_at(s, i));
            let [b0, b1, b2, b3, b4, ..] = bytes;
            assert!(code_point_width([b0, b1, b2, b3, b4]) == n);
            kani::cover(end == 8 && i == 7, "the last byte of two code points of 4 bytes");
        }

        #[kani::proof]
        #[kani::unwind(18)]
        fn check_memchr_model() {
            let text: [u8; 16] = kani::any();
            let text = kani::slice::any_slice_of_array(&text);
            let x: u8 = kani::any();
            for found in [memchr::memchr(x, text), memchr::memrchr(x, text)] {
                assert!(found.is_none_or(|i| i < text.len() && text[i] == x));
            }
        }

        #[kani::proof]
        #[kani::unwind(6)]
        fn check_bytes_equal_model() {
            let (a, b): ([u8; 4], [u8; 4]) = (kani::any(), kani::any());
            let len: usize = kani::any();
            kani::assume(len <= 4);
            // SAFETY: both arrays have at least `len` bytes
            let model = unsafe { bytes_equal(a.as_ptr(), b.as_ptr(), len) };
            assert!((a[..len] == b[..len]) == model);
            kani::cover(model && len == 4, "equal");
            kani::cover(!model, "different");
        }
    }
}

#[cfg(flux)]
#[flux::defs {
    use crate::flux_info::{str_base, str_is_char_boundary, str_len, str_off};

    // `x` is a char boundary, equal to the cursor `p` or between the cursors `lo` and `hi`.
    fn at(h: str, p: int, x: int) -> bool { str_is_char_boundary(h, x) && x == p }
    fn between(h: str, lo: int, hi: int, x: int) -> bool { str_is_char_boundary(h, x) && lo <= x && x <= hi }
    // One step covers exactly what the cursor moved over, so consecutive steps are adjacent and do not overlap. `Done`
    // does not move the cursor, and is returned only if nothing is left (`done`).
    fn step_ok(h: str, lo: int, hi: int, done: bool, r: SearchStep) -> bool {
        if r.tag == 0 { lo == hi && done } else { at(h, lo, r.a) && at(h, hi, r.b) }
    }
}]
const _: () = ();
