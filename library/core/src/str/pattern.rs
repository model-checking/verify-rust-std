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

#[cfg(flux)]
#[allow(unused_imports)]
use crate::clone;
use crate::cmp::Ordering;
use crate::convert::TryInto as _;
#[cfg(kani)]
use crate::kani;
use crate::slice::memchr;
use crate::{cmp, fmt};

#[cfg(flux)]
#[flux::defs {
    use crate::flux_info::{
        char_len_utf8, is_char_boundary, max, min, str_slice_from, str_slice_to, valid_str_range,
    };

    fn valid_step(h: str, step: SearchStep) -> bool {
        step.kind == 2 || valid_str_range(h, step.start, step.end)
    }

    fn twoway_inv(tw: TwoWaySearcher, n_len: int, h_len: int) -> bool {
        2 <= n_len && n_len <= isize::MAX
            && 0 <= h_len && h_len <= isize::MAX
            && 0 <= tw.crit_pos && tw.crit_pos < n_len
            && 1 <= tw.crit_pos_back && tw.crit_pos_back <= n_len
            && 1 <= tw.period && tw.period <= n_len
            && 0 <= tw.pos && tw.pos <= h_len
            && 0 <= tw.end && tw.end <= h_len
            && (tw.memory == usize::MAX => tw.memory_back == usize::MAX)
            && (tw.memory != usize::MAX => (
                0 <= tw.memory && tw.memory < n_len
                && 0 <= tw.memory_back && tw.memory_back <= n_len
            ))
    }

    local qualifier SumLe(x: int, y: int, z: int) { x + y <= z }
    local qualifier TwLongMem(m: int, lp: bool) { lp => m == usize::MAX }
    local qualifier TwShortMem(m: int, n: int, lp: bool) { !lp => m < n }
    local qualifier TwShortMemBack(m: int, n: int, lp: bool) { !lp => m <= n }
}]
#[cfg_attr(flux, flux::specs {
    impl clone::Clone for EmptyNeedle {
        fn clone(&Self[@x]) -> Self[x];
    }
    impl clone::Clone for ByteNeedle {
        fn clone(&Self[@x]) -> Self[x];
    }
    impl clone::Clone for TwoWaySearcher {
        fn clone(&Self[@x]) -> Self[x];
    }
    impl clone::Clone for StrSearcherImpl {
        fn clone(&Self[@x]) -> Self[x];
    }
})]
const _: () = {};

// Narrow, irreducible UTF-8 byte-content ghost lemmas for Flux (which tracks slice
// lengths, not byte values). Every lemma here is 1-to-1 discharged by stock Kani
// harnesses in `verify::check_utf8_*` and cross-referenced in `ch21_str_searcher.mw`.
#[cfg(flux)]
#[flux::trusted(
    reason = "UTF-8 &str endpoints & isize::MAX length bound (discharged by Kani check_utf8_endpoints)"
)]
#[flux::spec(fn(&str[@s]) ensures str_len(s) <= isize::MAX && is_char_boundary(s, 0) && is_char_boundary(s, str_len(s)))]
#[inline(always)]
fn flux_utf8_endpoints(_s: &str) {}

#[cfg(flux)]
#[flux::trusted(
    reason = "1-byte valid UTF-8 &str is ASCII < 128 (discharged by Kani check_utf8_single_byte_ascii)"
)]
#[flux::spec(fn({&str[@n] | str_len(n) == 1}, b: u8[@v]) ensures v < 128)]
#[inline(always)]
fn flux_utf8_single_byte_ascii(_needle: &str, _b: u8) {}

#[cfg(flux)]
#[flux::trusted(
    reason = "char boundary in &h[pos..] lifts to pos + off in h (discharged by Kani check_utf8_slice_from_boundary)"
)]
#[flux::spec(fn(
    &str[@h],
    pos: usize{pos <= str_len(h) && is_char_boundary(h, pos)},
    off: usize{off <= str_len(h) - pos && is_char_boundary(str_slice_from(h, pos), off)}
) ensures is_char_boundary(h, pos + off))]
#[inline(always)]
fn flux_utf8_slice_from_boundary(_h: &str, _pos: usize, _off: usize) {}

#[cfg(flux)]
#[flux::trusted(
    reason = "char boundary in &h[..end] lifts to off in h (discharged by Kani check_utf8_slice_to_boundary)"
)]
#[flux::spec(fn(
    &str[@h],
    end: usize{end <= str_len(h) && is_char_boundary(h, end)},
    off: usize{off <= end && is_char_boundary(str_slice_to(h, end), off)}
) ensures is_char_boundary(h, off))]
#[inline(always)]
fn flux_utf8_slice_to_boundary(_h: &str, _end: usize, _off: usize) {}

#[cfg(flux)]
#[flux::trusted(
    reason = "matching ASCII byte b < 128 at pos in valid UTF-8 &str lands on char boundaries pos and pos + 1 (discharged by Kani check_utf8_ascii_match_boundary)"
)]
#[flux::spec(fn(
    &str[@h],
    pos: usize{pos < str_len(h)},
    b: u8{b < 128}
) ensures is_char_boundary(h, pos) && is_char_boundary(h, pos + 1))]
#[inline(always)]
fn flux_utf8_ascii_match_boundary(_h: &str, _pos: usize, _b: u8) {}

#[cfg(flux)]
#[flux::trusted(
    reason = "Two-Way match UTF-8 boundary bridge: relies on (1) UTF-8 prefix-freeness (discharged unboundedly by Kani check_utf8_encode_prefix_free_unbounded + check_utf8_twoway_match_boundary) and (2) residual TCB assumption that TwoWaySearcher matches satisfy h[a..b] == n (not proved by Flux; boundedly checked by Kani check_twoway_short_period_memory_{forward,backward})"
)]
#[flux::spec(fn(
    &str[@h],
    &str[@n],
    a: usize,
    b: usize{a <= b && b <= str_len(h) && b - a == str_len(n)}
) ensures is_char_boundary(h, a) && is_char_boundary(h, b))]
#[inline(always)]
fn flux_utf8_twoway_match_boundary(_h: &str, _needle: &str, _a: usize, _b: usize) {}

#[cfg(flux)]
#[flux::trusted(
    reason = "Flux tuple Sort::unit() + Two-Way forward match bridge: TwoWaySearcher::next passes (pos - n_len, pos) to MatchOnly::matching (checked by Flux); MatchOnly::matching == Some((a, b)) (unbounded Kani check_match_only_strategy_exact); UTF-8 prefix-freeness (unbounded Kani check_utf8_encode_prefix_free_unbounded); residual TCB assumption that TwoWaySearcher matches satisfy h[a..b] == n (not proved by Flux; boundedly checked by Kani check_twoway_short_period_memory_forward + check_str_searcher_next_match_direct)"
)]
#[flux::spec(fn(
    Option<(usize, usize)>[@is_some],
    &str[@h],
    &str[@n],
    pos: usize{is_some => (str_len(n) <= pos && pos <= str_len(h))}
) -> Option<(
    usize{a: a == pos - str_len(n) && 0 <= a && a <= pos && a <= str_len(h) && is_char_boundary(h, a)},
    usize{b: b == pos && 0 <= b && b <= str_len(h) && is_char_boundary(h, b)}
)>[is_some] ensures is_some => is_char_boundary(h, pos))]
#[inline(always)]
fn flux_utf8_twoway_match_opt(
    res: Option<(usize, usize)>,
    _h: &str,
    _needle: &str,
    _pos: usize,
) -> Option<(usize, usize)> {
    res
}

#[cfg(flux)]
#[flux::trusted(
    reason = "Flux tuple Sort::unit() + Two-Way reverse match bridge: TwoWaySearcher::next_back passes (end, end + n_len) to MatchOnly::matching (checked by Flux); MatchOnly::matching == Some((a, b)) (unbounded Kani check_match_only_strategy_exact); UTF-8 prefix-freeness (unbounded Kani check_utf8_encode_prefix_free_unbounded); residual TCB assumption that TwoWaySearcher matches satisfy h[a..b] == n (not proved by Flux; boundedly checked by Kani check_twoway_short_period_memory_backward + check_str_searcher_next_match_back_direct)"
)]
#[flux::spec(fn(
    Option<(usize, usize)>[@is_some],
    &str[@h],
    &str[@n],
    end: usize{is_some => (end + str_len(n) <= str_len(h))}
) -> Option<(
    usize{a: a == end && 0 <= a && a <= str_len(h) && is_char_boundary(h, a)},
    usize{b: b == end + str_len(n) && end <= b && b <= str_len(h) && is_char_boundary(h, b)}
)>[is_some] ensures is_some => is_char_boundary(h, end))]
#[inline(always)]
fn flux_utf8_twoway_match_back_opt(
    res: Option<(usize, usize)>,
    _h: &str,
    _needle: &str,
    _end: usize,
) -> Option<(usize, usize)> {
    res
}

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
        fn(self: Self, haystack: &str[@h]) -> Self::Searcher{s: <Self::Searcher as Searcher>::haystack_of(s) == h}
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
#[cfg_attr(flux, flux::refined_by(kind: int, start: int, end: int))]
pub enum SearchStep {
    /// Expresses that a match of the pattern has been found at
    /// `haystack[a..b]`.
    #[cfg_attr(flux, flux::variant((usize[@a], usize[@b]) -> SearchStep[0, a, b]))]
    Match(usize, usize),
    /// Expresses that `haystack[a..b]` has been rejected as a possible match
    /// of the pattern.
    ///
    /// Note that there might be more than one `Reject` between two `Match`es,
    /// there is no requirement for them to be combined into one.
    #[cfg_attr(flux, flux::variant((usize[@a], usize[@b]) -> SearchStep[1, a, b]))]
    Reject(usize, usize),
    /// Expresses that every byte of the haystack has been visited, ending
    /// the iteration.
    #[cfg_attr(flux, flux::variant(SearchStep[2, 0, 0]))]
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
#[cfg_attr(flux, flux::assoc(fn haystack_of(self: Self) -> str))]
pub unsafe trait Searcher<'a> {
    /// Getter for the underlying string to be searched in
    ///
    /// # Guarantees
    ///
    /// Will always return the same [`&str`][str].
    #[cfg_attr(flux, flux::spec(fn(&Self[@s]) -> &str[Self::haystack_of(s)]))]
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
        fn(self: &mut Self[@s]) -> SearchStep{step: valid_step(Self::haystack_of(s), step)}
        ensures self: Self[s]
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
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@s]) -> Option<(
            usize{a: 0 <= a && a <= str_len(Self::haystack_of(s)) && is_char_boundary(Self::haystack_of(s), a)},
            usize{b: 0 <= b && b <= str_len(Self::haystack_of(s)) && is_char_boundary(Self::haystack_of(s), b)}
        )>
        ensures self: Self[s]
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
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@s]) -> Option<(
            usize{a: 0 <= a && a <= str_len(Self::haystack_of(s)) && is_char_boundary(Self::haystack_of(s), a)},
            usize{b: 0 <= b && b <= str_len(Self::haystack_of(s)) && is_char_boundary(Self::haystack_of(s), b)}
        )>
        ensures self: Self[s]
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
        fn(self: &mut Self[@s]) -> SearchStep{step: valid_step(Self::haystack_of(s), step)}
        ensures self: Self[s]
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
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@s]) -> Option<(
            usize{a: 0 <= a && a <= str_len(Self::haystack_of(s)) && is_char_boundary(Self::haystack_of(s), a)},
            usize{b: 0 <= b && b <= str_len(Self::haystack_of(s)) && is_char_boundary(Self::haystack_of(s), b)}
        )>
        ensures self: Self[s]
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
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@s]) -> Option<(
            usize{a: 0 <= a && a <= str_len(Self::haystack_of(s)) && is_char_boundary(Self::haystack_of(s), a)},
            usize{b: 0 <= b && b <= str_len(Self::haystack_of(s)) && is_char_boundary(Self::haystack_of(s), b)}
        )>
        ensures self: Self[s]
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
#[cfg_attr(flux, flux::refined_by(haystack: str))]
pub struct CharSearcher<'a> {
    #[cfg_attr(flux, flux::field(&str[haystack]))]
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

#[cfg_attr(flux, flux::assoc(fn haystack_of(self: Self) -> str { self.haystack }))]
unsafe impl<'a> Searcher<'a> for CharSearcher<'a> {
    #[inline]
    #[cfg_attr(flux, flux::spec(fn(&Self[@s]) -> &str[Self::haystack_of(s)]))]
    fn haystack(&self) -> &'a str {
        self.haystack
    }
    #[inline]
    #[cfg_attr(flux, flux::trusted(reason = "out of scope for Ch 21 (Challenge 20: CharSearcher)"))]
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@s]) -> SearchStep{step: valid_step(Self::haystack_of(s), step)}
        ensures self: Self[s]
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
    #[cfg_attr(flux, flux::trusted(reason = "out of scope for Ch 21 (Challenge 20: CharSearcher)"))]
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@s]) -> Option<(
            usize{a: 0 <= a && a <= str_len(Self::haystack_of(s)) && is_char_boundary(Self::haystack_of(s), a)},
            usize{b: 0 <= b && b <= str_len(Self::haystack_of(s)) && is_char_boundary(Self::haystack_of(s), b)}
        )>
        ensures self: Self[s]
    ))]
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
    #[cfg_attr(flux, flux::trusted(reason = "out of scope for Ch 21 (Challenge 20: CharSearcher)"))]
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@s]) -> SearchStep{step: valid_step(Self::haystack_of(s), step)}
        ensures self: Self[s]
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
    #[cfg_attr(flux, flux::trusted(reason = "out of scope for Ch 21 (Challenge 20: CharSearcher)"))]
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@s]) -> Option<(
            usize{a: 0 <= a && a <= str_len(Self::haystack_of(s)) && is_char_boundary(Self::haystack_of(s), a)},
            usize{b: 0 <= b && b <= str_len(Self::haystack_of(s)) && is_char_boundary(Self::haystack_of(s), b)}
        )>
        ensures self: Self[s]
    ))]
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
    #[cfg_attr(flux, flux::spec(fn(self: Self, haystack: &str[@h]) -> Self::Searcher{s: <Self::Searcher as Searcher>::haystack_of(s) == h}))]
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

#[cfg_attr(flux, flux::trusted_impl)]
impl MultiCharEq for &[char] {
    #[inline]
    #[cfg_attr(flux, flux::trusted(reason = "out of scope for Ch 21 (Challenge 20: MultiCharEq)"))]
    fn matches(&mut self, c: char) -> bool {
        self.contains(&c)
    }
}

struct MultiCharEqPattern<C: MultiCharEq>(C);

#[derive(Clone, Debug)]
#[cfg_attr(flux, flux::refined_by(haystack: str))]
struct MultiCharEqSearcher<'a, C: MultiCharEq> {
    char_eq: C,
    #[cfg_attr(flux, flux::field(&str[haystack]))]
    haystack: &'a str,
    char_indices: super::CharIndices<'a>,
}

unsafe impl<C: MultiCharEq> Pattern for MultiCharEqPattern<C> {
    type Searcher<'a> = MultiCharEqSearcher<'a, C>;

    #[inline]
    #[cfg_attr(flux, flux::spec(fn(self: Self, haystack: &str[@h]) -> MultiCharEqSearcher<C>[h]))]
    fn into_searcher(self, haystack: &str) -> MultiCharEqSearcher<'_, C> {
        MultiCharEqSearcher { haystack, char_eq: self.0, char_indices: haystack.char_indices() }
    }
}

#[cfg_attr(flux, flux::assoc(fn haystack_of(self: Self) -> str { self.haystack }))]
unsafe impl<'a, C: MultiCharEq> Searcher<'a> for MultiCharEqSearcher<'a, C> {
    #[inline]
    #[cfg_attr(flux, flux::spec(fn(&Self[@s]) -> &str[Self::haystack_of(s)]))]
    fn haystack(&self) -> &'a str {
        self.haystack
    }

    #[inline]
    #[cfg_attr(
        flux,
        flux::trusted(reason = "out of scope for Ch 21 (Challenge 20: MultiCharEqSearcher)")
    )]
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@s]) -> SearchStep{step: valid_step(Self::haystack_of(s), step)}
        ensures self: Self[s]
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
    #[cfg_attr(
        flux,
        flux::trusted(reason = "out of scope for Ch 21 (Challenge 20: MultiCharEqSearcher)")
    )]
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut Self[@s]) -> SearchStep{step: valid_step(Self::haystack_of(s), step)}
        ensures self: Self[s]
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
    (@into_searcher $a:lifetime, $t:ty, $flux_t:ty, $pmap:expr, $smap:expr) => {
        #[inline]
        #[cfg_attr(flux, flux::spec(
            fn(self: Self, haystack: &str[@h]) -> $flux_t{s: <Self::Searcher as Searcher>::haystack_of(s) == h}
        ))]
        fn into_searcher<$a>(self, haystack: &$a str) -> $t {
            ($smap)(($pmap)(self).into_searcher(haystack))
        }
    };
    ($a:lifetime, StrSearcher < $la:lifetime, $lb:lifetime >, $pmap:expr, $smap:expr) => {
        type Searcher<$a> = StrSearcher<$la, $lb>;
        #[inline]
        #[cfg_attr(flux, flux::trusted(reason = "trivial &&str identity-closure |s| s delegation to Flux-verified <&str as Pattern>::into_searcher (discharged by Kani check_ref_ref_str_into_searcher)"))]
        #[cfg_attr(flux, flux::spec(
            fn(self: Self, haystack: &str[@h]) -> StrSearcher{s: <Self::Searcher as Searcher>::haystack_of(s) == h}
        ))]
        fn into_searcher<$a>(self, haystack: &$a str) -> StrSearcher<$la, $lb> {
            ($smap)(($pmap)(self).into_searcher(haystack))
        }
        pattern_methods!(@rest $a, StrSearcher<$la, $lb>, $pmap, $smap);
    };
    ($a:lifetime, $name:ident < $la:lifetime, $lb:lifetime >, $pmap:expr, $smap:expr) => {
        type Searcher<$a> = $name<$la, $lb>;
        pattern_methods!(@into_searcher $a, $name<$la, $lb>, $name, $pmap, $smap);
        pattern_methods!(@rest $a, $name<$la, $lb>, $pmap, $smap);
    };
    ($a:lifetime, $name:ident < $la:lifetime, $lb:lifetime, $g:ident >, $pmap:expr, $smap:expr) => {
        type Searcher<$a> = $name<$la, $lb, $g>;
        pattern_methods!(@into_searcher $a, $name<$la, $lb, $g>, $name<$g>, $pmap, $smap);
        pattern_methods!(@rest $a, $name<$la, $lb, $g>, $pmap, $smap);
    };
    ($a:lifetime, $name:ident < $la:lifetime, $g:ident >, $pmap:expr, $smap:expr) => {
        type Searcher<$a> = $name<$la, $g>;
        pattern_methods!(@into_searcher $a, $name<$la, $g>, $name<$g>, $pmap, $smap);
        pattern_methods!(@rest $a, $name<$la, $g>, $pmap, $smap);
    };
    (@rest $a:lifetime, $t:ty, $pmap:expr, $smap:expr) => {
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
        #[cfg_attr(flux, flux::trusted(reason = "out of scope for Ch 21 (Challenge 20 wrapper delegate)"))]
        #[cfg_attr(flux, flux::spec(fn(&Self[@s]) -> &str[Self::haystack_of(s)]))]
        fn haystack(&self) -> &'a str {
            self.0.haystack()
        }
        #[inline]
        #[cfg_attr(flux, flux::trusted(reason = "out of scope for Ch 21 (Challenge 20 wrapper delegate)"))]
        #[cfg_attr(flux, flux::spec(
            fn(self: &mut Self[@s]) -> SearchStep{step: valid_step(Self::haystack_of(s), step)}
            ensures self: Self[s]
        ))]
        fn next(&mut self) -> SearchStep {
            self.0.next()
        }
        #[inline]
        #[cfg_attr(flux, flux::trusted(reason = "out of scope for Ch 21 (Challenge 20 wrapper delegate)"))]
        #[cfg_attr(flux, flux::spec(
            fn(self: &mut Self[@s]) -> Option<(
                usize{a: 0 <= a && a <= str_len(Self::haystack_of(s)) && is_char_boundary(Self::haystack_of(s), a)},
                usize{b: 0 <= b && b <= str_len(Self::haystack_of(s)) && is_char_boundary(Self::haystack_of(s), b)}
            )>
            ensures self: Self[s]
        ))]
        fn next_match(&mut self) -> Option<(usize, usize)> {
            self.0.next_match()
        }
        #[inline]
        #[cfg_attr(flux, flux::trusted(reason = "out of scope for Ch 21 (Challenge 20 wrapper delegate)"))]
        #[cfg_attr(flux, flux::spec(
            fn(self: &mut Self[@s]) -> Option<(
                usize{a: 0 <= a && a <= str_len(Self::haystack_of(s)) && is_char_boundary(Self::haystack_of(s), a)},
                usize{b: 0 <= b && b <= str_len(Self::haystack_of(s)) && is_char_boundary(Self::haystack_of(s), b)}
            )>
            ensures self: Self[s]
        ))]
        fn next_reject(&mut self) -> Option<(usize, usize)> {
            self.0.next_reject()
        }
    };
    (reverse) => {
        #[inline]
        #[cfg_attr(flux, flux::trusted(reason = "out of scope for Ch 21 (Challenge 20 wrapper delegate)"))]
        #[cfg_attr(flux, flux::spec(
            fn(self: &mut Self[@s]) -> SearchStep{step: valid_step(Self::haystack_of(s), step)}
            ensures self: Self[s]
        ))]
        fn next_back(&mut self) -> SearchStep {
            self.0.next_back()
        }
        #[inline]
        #[cfg_attr(flux, flux::trusted(reason = "out of scope for Ch 21 (Challenge 20 wrapper delegate)"))]
        #[cfg_attr(flux, flux::spec(
            fn(self: &mut Self[@s]) -> Option<(
                usize{a: 0 <= a && a <= str_len(Self::haystack_of(s)) && is_char_boundary(Self::haystack_of(s), a)},
                usize{b: 0 <= b && b <= str_len(Self::haystack_of(s)) && is_char_boundary(Self::haystack_of(s), b)}
            )>
            ensures self: Self[s]
        ))]
        fn next_match_back(&mut self) -> Option<(usize, usize)> {
            self.0.next_match_back()
        }
        #[inline]
        #[cfg_attr(flux, flux::trusted(reason = "out of scope for Ch 21 (Challenge 20 wrapper delegate)"))]
        #[cfg_attr(flux, flux::spec(
            fn(self: &mut Self[@s]) -> Option<(
                usize{a: 0 <= a && a <= str_len(Self::haystack_of(s)) && is_char_boundary(Self::haystack_of(s), a)},
                usize{b: 0 <= b && b <= str_len(Self::haystack_of(s)) && is_char_boundary(Self::haystack_of(s), b)}
            )>
            ensures self: Self[s]
        ))]
        fn next_reject_back(&mut self) -> Option<(usize, usize)> {
            self.0.next_reject_back()
        }
    };
}

/// Associated type for `<[char; N] as Pattern>::Searcher<'a>`.
#[derive(Clone, Debug)]
#[cfg_attr(flux, flux::refined_by(inner: MultiCharEqSearcher))]
pub struct CharArraySearcher<'a, const N: usize>(
    #[cfg_attr(flux, flux::field(<MultiCharEqPattern<[char; N]> as Pattern>::Searcher[inner]))]
    <MultiCharEqPattern<[char; N]> as Pattern>::Searcher<'a>,
);

/// Associated type for `<&[char; N] as Pattern>::Searcher<'a>`.
#[derive(Clone, Debug)]
#[cfg_attr(flux, flux::refined_by(inner: MultiCharEqSearcher))]
pub struct CharArrayRefSearcher<'a, 'b, const N: usize>(
    #[cfg_attr(flux, flux::field(<MultiCharEqPattern<&[char; N]> as Pattern>::Searcher[inner]))]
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

#[cfg_attr(flux, flux::assoc(fn haystack_of(self: Self) -> str { self.inner.haystack }))]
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

#[cfg_attr(flux, flux::assoc(fn haystack_of(self: Self) -> str { self.inner.haystack }))]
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
#[cfg_attr(flux, flux::refined_by(inner: MultiCharEqSearcher))]
pub struct CharSliceSearcher<'a, 'b>(
    #[cfg_attr(flux, flux::field(<MultiCharEqPattern<&[char]> as Pattern>::Searcher[inner]))]
    <MultiCharEqPattern<&'b [char]> as Pattern>::Searcher<'a>,
);

#[cfg_attr(flux, flux::assoc(fn haystack_of(self: Self) -> str { self.inner.haystack }))]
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
#[cfg_attr(flux, flux::refined_by(inner: MultiCharEqSearcher))]
pub struct CharPredicateSearcher<'a, F>(
    #[cfg_attr(flux, flux::field(<MultiCharEqPattern<F> as Pattern>::Searcher[inner]))]
    <MultiCharEqPattern<F> as Pattern>::Searcher<'a>,
)
where
    F: FnMut(char) -> bool;

impl<F> fmt::Debug for CharPredicateSearcher<'_, F>
where
    F: FnMut(char) -> bool,
{
    #[cfg_attr(flux, flux::trusted(reason = "out of scope for Ch 21 (Challenge 20 Debug impl)"))]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CharPredicateSearcher")
            .field("haystack", &self.0.haystack)
            .field("char_indices", &self.0.char_indices)
            .finish()
    }
}
#[cfg_attr(flux, flux::assoc(fn haystack_of(self: Self) -> str { self.inner.haystack }))]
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
    #[cfg_attr(flux, flux::spec(
        fn(self: &str[@n], haystack: &str[@h]) -> StrSearcher[h, n]
    ))]
    fn into_searcher(self, haystack: &str) -> StrSearcher<'_, 'b> {
        StrSearcher::new(haystack, self)
    }

    /// Checks whether the pattern matches at the front of the haystack.
    #[inline]
    #[cfg_attr(
        flux,
        flux::trusted(
            reason = "byte-prefix equality on valid UTF-8 &str implies char boundary at needle.len() (discharged by Kani check_utf8_twoway_match_boundary)"
        )
    )]
    #[cfg_attr(flux, flux::spec(fn(self: &str[@n], haystack: &str[@h]) -> bool{r: r => (str_len(n) <= str_len(h) && is_char_boundary(h, str_len(n)))}))]
    fn is_prefix_of(self, haystack: &str) -> bool {
        haystack.as_bytes().starts_with(self.as_bytes())
    }

    /// Checks whether the pattern matches anywhere in the haystack
    #[inline]
    #[cfg_attr(
        flux,
        flux::trusted(reason = "out of scope for Ch 21 (calls simd_contains shortcut)")
    )]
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
    #[cfg_attr(
        flux,
        flux::trusted(
            reason = "byte-suffix equality on valid UTF-8 &str implies char boundary at haystack.len() - needle.len() (discharged by Kani check_utf8_twoway_match_boundary)"
        )
    )]
    #[cfg_attr(flux, flux::spec(fn(self: &str[@n], haystack: &str[@h]) -> bool{r: r => (str_len(n) <= str_len(h) && is_char_boundary(h, str_len(h) - str_len(n)))}))]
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
#[cfg_attr(flux, flux::refined_by(haystack: str, needle: str))]
#[cfg_attr(flux, flux::invariant(
    str_len(haystack) <= isize::MAX
    && str_len(needle) <= isize::MAX
    && is_char_boundary(haystack, 0)
    && is_char_boundary(haystack, str_len(haystack))
))]
pub struct StrSearcher<'a, 'b> {
    #[cfg_attr(flux, flux::field(&str[haystack]))]
    haystack: &'a str,
    #[cfg_attr(flux, flux::field(&str[needle]))]
    needle: &'b str,

    #[cfg_attr(flux, flux::field(StrSearcherImpl{s:
        0 <= s.pos && s.pos <= str_len(haystack)
        && 0 <= s.end && s.end <= str_len(haystack)
        && is_char_boundary(haystack, s.pos)
        && is_char_boundary(haystack, s.end)
        && (s.tag == 0 => str_len(needle) == 0)
        && (s.tag == 1 => str_len(needle) == 1)
        && (s.tag == 2 => (
            2 <= str_len(needle)
            && 0 <= s.crit_pos && s.crit_pos < str_len(needle)
            && 1 <= s.crit_pos_back && s.crit_pos_back <= str_len(needle)
            && 1 <= s.period && s.period <= str_len(needle)
            && (s.memory == usize::MAX => s.memory_back == usize::MAX)
            && (s.memory != usize::MAX => (
                0 <= s.memory && s.memory < str_len(needle)
                && 0 <= s.memory_back && s.memory_back <= str_len(needle)
            ))
        ))
    }))]
    searcher: StrSearcherImpl,
}

#[derive(Clone, Debug)]
#[cfg_attr(flux, flux::refined_by(
    tag: int,
    pos: int,
    end: int,
    crit_pos: int,
    crit_pos_back: int,
    period: int,
    memory: int,
    memory_back: int,
))]
enum StrSearcherImpl {
    #[cfg_attr(flux, flux::variant((EmptyNeedle[@e]) -> StrSearcherImpl[0, e.pos, e.end, 0, 1, 1, 0, 0]))]
    Empty(EmptyNeedle),
    #[cfg_attr(flux, flux::variant((ByteNeedle[@b]) -> StrSearcherImpl[1, b.pos, b.end, 0, 1, 1, 0, 0]))]
    Byte(ByteNeedle),
    #[cfg_attr(flux, flux::variant((TwoWaySearcher[@t]) -> StrSearcherImpl[2, t.pos, t.end, t.crit_pos, t.crit_pos_back, t.period, t.memory, t.memory_back]))]
    TwoWay(TwoWaySearcher),
}

#[derive(Clone, Debug)]
#[cfg_attr(flux, flux::refined_by(pos: int, end: int))]
struct EmptyNeedle {
    #[cfg_attr(flux, flux::field(usize[pos]))]
    position: usize,
    #[cfg_attr(flux, flux::field(usize[end]))]
    end: usize,
    is_match_fw: bool,
    is_match_bw: bool,
    // Needed in case of an empty haystack, see #85462
    is_finished: bool,
}

/// Fast searcher for a single-byte needle using `memchr`/`memrchr`.
#[derive(Clone, Debug)]
#[cfg_attr(flux, flux::refined_by(b: int, pos: int, end: int))]
#[cfg_attr(flux, flux::invariant(0 <= b && b < 128))]
struct ByteNeedle {
    #[cfg_attr(flux, flux::field(u8[b]))]
    b: u8,
    /// Forward cursor: `haystack[..position]` has already been reported.
    #[cfg_attr(flux, flux::field(usize[pos]))]
    position: usize,
    /// Backward cursor: `haystack[end..]` has already been reported.
    #[cfg_attr(flux, flux::field(usize[end]))]
    end: usize,
}

impl<'a, 'b> StrSearcher<'a, 'b> {
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    #[cfg_attr(flux, flux::spec(
        fn(haystack: &str[@h], needle: &str[@n]) -> StrSearcher[h, n]
    ))]
    fn new(haystack: &'a str, needle: &'b str) -> StrSearcher<'a, 'b> {
        #[cfg(flux)]
        flux_utf8_endpoints(haystack);
        #[cfg(flux)]
        flux_utf8_endpoints(needle);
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
            #[cfg(flux)]
            flux_utf8_single_byte_ascii(needle, b);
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

#[cfg_attr(flux, flux::assoc(fn haystack_of(self: Self) -> str { self.haystack }))]
unsafe impl<'a, 'b> Searcher<'a> for StrSearcher<'a, 'b> {
    #[inline]
    #[cfg_attr(flux, flux::spec(fn(&Self[@s]) -> &str[s.haystack]))]
    fn haystack(&self) -> &'a str {
        self.haystack
    }

    #[inline]
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut StrSearcher[@s]) -> SearchStep{step: valid_step(s.haystack, step)}
        ensures self: StrSearcher[s]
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
                        #[cfg(flux)]
                        flux_utf8_slice_from_boundary(self.haystack, pos, ch.len_utf8());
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
                    #[cfg(flux)]
                    flux_utf8_ascii_match_boundary(self.haystack, pos, searcher.b);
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
                    otherwise => {
                        #[cfg(flux)]
                        match otherwise {
                            SearchStep::Match(a, b) => {
                                flux_utf8_twoway_match_boundary(self.haystack, self.needle, a, b);
                                return otherwise;
                            }
                            SearchStep::Reject(a, b) => {
                                // Unreachable at runtime (handled by `SearchStep::Reject` above);
                                // mirrored under `#[cfg(flux)]` because Flux does not negate
                                // earlier enum discriminants on a wildcard `otherwise =>` arm.
                                let b = self.haystack.ceil_char_boundary(b);
                                searcher.position = cmp::max(b, searcher.position);
                                return SearchStep::Reject(a, b);
                            }
                            SearchStep::Done => {}
                        }
                        otherwise
                    }
                }
            }
        }
    }

    #[inline]
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut StrSearcher[@s]) -> Option<(
            usize{a: 0 <= a && a <= str_len(s.haystack) && is_char_boundary(s.haystack, a)},
            usize{b: 0 <= b && b <= str_len(s.haystack) && is_char_boundary(s.haystack, b)}
        )>
        ensures self: StrSearcher[s]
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
                        #[cfg(flux)]
                        flux_utf8_ascii_match_boundary(self.haystack, pos, searcher.b);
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
                let res = if is_long {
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
                };
                #[cfg(flux)]
                let res =
                    flux_utf8_twoway_match_opt(res, self.haystack, self.needle, searcher.position);
                res
            }
        }
    }
}

unsafe impl<'a, 'b> ReverseSearcher<'a> for StrSearcher<'a, 'b> {
    #[inline]
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut StrSearcher[@s]) -> SearchStep{step: valid_step(s.haystack, step)}
        ensures self: StrSearcher[s]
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
                        #[cfg(flux)]
                        flux_utf8_slice_to_boundary(self.haystack, end, end - ch.len_utf8());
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
                    #[cfg(flux)]
                    flux_utf8_ascii_match_boundary(self.haystack, end - 1, searcher.b);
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
                    otherwise => {
                        #[cfg(flux)]
                        match otherwise {
                            SearchStep::Match(a, b) => {
                                flux_utf8_twoway_match_boundary(self.haystack, self.needle, a, b);
                                return otherwise;
                            }
                            SearchStep::Reject(a, b) => {
                                // Unreachable at runtime (handled by `SearchStep::Reject` above);
                                // mirrored under `#[cfg(flux)]` because Flux does not negate
                                // earlier enum discriminants on a wildcard `otherwise =>` arm.
                                let a = self.haystack.floor_char_boundary(a);
                                searcher.end = cmp::min(a, searcher.end);
                                return SearchStep::Reject(a, b);
                            }
                            SearchStep::Done => {}
                        }
                        otherwise
                    }
                }
            }
        }
    }

    #[inline]
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut StrSearcher[@s]) -> Option<(
            usize{a: 0 <= a && a <= str_len(s.haystack) && is_char_boundary(s.haystack, a)},
            usize{b: 0 <= b && b <= str_len(s.haystack) && is_char_boundary(s.haystack, b)}
        )>
        ensures self: StrSearcher[s]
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
                        #[cfg(flux)]
                        flux_utf8_ascii_match_boundary(self.haystack, i, searcher.b);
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
                let res = if is_long {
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
                };
                #[cfg(flux)]
                let res =
                    flux_utf8_twoway_match_back_opt(res, self.haystack, self.needle, searcher.end);
                res
            }
        }
    }
}

/// The internal state of the two-way substring search algorithm.
#[derive(Clone, Debug)]
#[cfg_attr(flux, flux::refined_by(
    crit_pos: int,
    crit_pos_back: int,
    period: int,
    pos: int,
    end: int,
    memory: int,
    memory_back: int,
))]
struct TwoWaySearcher {
    // constants
    /// critical factorization index
    #[cfg_attr(flux, flux::field(usize[crit_pos]))]
    crit_pos: usize,
    /// critical factorization index for reversed needle
    #[cfg_attr(flux, flux::field(usize[crit_pos_back]))]
    crit_pos_back: usize,
    #[cfg_attr(flux, flux::field(usize[period]))]
    period: usize,
    /// `byteset` is an extension (not part of the two way algorithm);
    /// it's a 64-bit "fingerprint" where each set bit `j` corresponds
    /// to a (byte & 63) == j present in the needle.
    byteset: u64,

    // variables
    #[cfg_attr(flux, flux::field(usize[pos]))]
    position: usize,
    #[cfg_attr(flux, flux::field(usize[end]))]
    end: usize,
    /// index into needle before which we have already matched
    #[cfg_attr(flux, flux::field(usize[memory]))]
    memory: usize,
    /// index into needle after which we have already matched
    #[cfg_attr(flux, flux::field(usize[memory_back]))]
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
    #[cfg_attr(flux, flux::spec(
        fn({&[u8][@n] | 2 <= n && n <= isize::MAX}, end: usize{end <= isize::MAX})
        -> TwoWaySearcher{tw: twoway_inv(tw, n, end) && tw.pos == 0 && tw.end == end}
    ))]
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
    #[cfg_attr(flux, flux::qualifiers(TwLongMem, TwShortMem))]
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut TwoWaySearcher[@tw], &[u8][@h_len], &[u8][@n_len], long_period: bool[@lp])
        -> S::Output[#out]
        requires twoway_inv(tw, n_len, h_len) && (lp <=> (tw.memory == usize::MAX))
        ensures self: TwoWaySearcher[#tw2],
                twoway_inv(tw2, n_len, h_len),
                tw2.crit_pos == tw.crit_pos,
                tw2.crit_pos_back == tw.crit_pos_back,
                tw2.period == tw.period,
                tw2.end == tw.end,
                tw2.memory_back == tw.memory_back,
                tw.pos <= tw2.pos,
                (tw2.memory == usize::MAX) <=> lp,
                (S::is_reject(out, tw.pos, tw2.pos) && (!S::early_reject() => tw2.pos == h_len))
                || (S::is_match(out, tw2.pos - n_len, tw2.pos) && tw.pos + n_len <= tw2.pos && tw2.pos <= h_len)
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
    #[cfg_attr(flux, flux::qualifiers(TwLongMem, TwShortMemBack))]
    #[cfg_attr(flux, flux::spec(
        fn(self: &mut TwoWaySearcher[@tw], &[u8][@h_len], &[u8][@n_len], long_period: bool[@lp])
        -> S::Output[#out]
        requires twoway_inv(tw, n_len, h_len) && (lp <=> (tw.memory == usize::MAX))
        ensures self: TwoWaySearcher[#tw2],
                twoway_inv(tw2, n_len, h_len),
                tw2.crit_pos == tw.crit_pos,
                tw2.crit_pos_back == tw.crit_pos_back,
                tw2.period == tw.period,
                tw2.pos == tw.pos,
                tw2.memory == tw.memory,
                tw2.end <= tw.end,
                (tw2.memory == usize::MAX) <=> lp,
                (S::is_reject(out, tw2.end, tw.end) && (!S::early_reject() => tw2.end == 0))
                || (S::is_match(out, tw2.end, tw2.end + n_len) && tw2.end + n_len <= tw.end)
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
    #[cfg_attr(flux, flux::qualifiers(SumLe))]
    #[cfg_attr(flux, flux::spec(
        fn({&[u8][@n] | 1 <= n && n <= isize::MAX}, order_greater: bool)
        -> {left: int, period: int. (usize[left], usize[period]) | 1 <= period && left + period <= n}
    ))]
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
    #[cfg_attr(flux, flux::opts(check_overflow = "strict"))]
    #[cfg_attr(flux, flux::spec(
        fn({&[u8][@n] | 1 <= n && n <= isize::MAX}, known_period: usize{1 <= known_period && known_period <= n}, order_greater: bool)
        -> usize{left: left < n}
    ))]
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
#[cfg_attr(flux, flux::assoc(fn early_reject() -> bool))]
#[cfg_attr(flux, flux::assoc(fn is_reject(out: Self::Output, a: int, b: int) -> bool))]
#[cfg_attr(flux, flux::assoc(fn is_match(out: Self::Output, a: int, b: int) -> bool))]
trait TwoWayStrategy {
    type Output;
    #[cfg_attr(flux, flux::spec(fn() -> bool[Self::early_reject()]))]
    fn use_early_reject() -> bool;
    #[cfg_attr(flux, flux::spec(fn(a: usize, b: usize{a <= b}) -> Self::Output{out: Self::is_reject(out, a, b)}))]
    fn rejecting(a: usize, b: usize) -> Self::Output;
    #[cfg_attr(flux, flux::spec(fn(a: usize, b: usize{a <= b}) -> Self::Output{out: Self::is_match(out, a, b)}))]
    fn matching(a: usize, b: usize) -> Self::Output;
}

/// Skip to match intervals as quickly as possible
enum MatchOnly {}

#[cfg_attr(flux, flux::assoc(fn early_reject() -> bool { false }))]
#[cfg_attr(flux, flux::assoc(fn is_reject(out: Option, a: int, b: int) -> bool { !out.is_some }))]
#[cfg_attr(flux, flux::assoc(fn is_match(out: Option, a: int, b: int) -> bool { out.is_some }))]
impl TwoWayStrategy for MatchOnly {
    type Output = Option<(usize, usize)>;

    #[inline]
    #[cfg_attr(flux, flux::spec(fn() -> bool[false]))]
    fn use_early_reject() -> bool {
        false
    }
    #[inline]
    #[cfg_attr(flux, flux::spec(fn(a: usize, b: usize{a <= b}) -> Self::Output{out: !out.is_some}))]
    fn rejecting(_a: usize, _b: usize) -> Self::Output {
        None
    }
    #[inline]
    #[cfg_attr(flux, flux::spec(fn(a: usize, b: usize{a <= b}) -> Self::Output{out: out.is_some}))]
    fn matching(a: usize, b: usize) -> Self::Output {
        Some((a, b))
    }
}

/// Emit Rejects regularly
enum RejectAndMatch {}

#[cfg_attr(flux, flux::assoc(fn early_reject() -> bool { true }))]
#[cfg_attr(flux, flux::assoc(fn is_reject(out: SearchStep, a: int, b: int) -> bool { out.kind == 1 && out.start == a && out.end == b }))]
#[cfg_attr(flux, flux::assoc(fn is_match(out: SearchStep, a: int, b: int) -> bool { out.kind == 0 && out.start == a && out.end == b }))]
impl TwoWayStrategy for RejectAndMatch {
    type Output = SearchStep;

    #[inline]
    #[cfg_attr(flux, flux::spec(fn() -> bool[true]))]
    fn use_early_reject() -> bool {
        true
    }
    #[inline]
    #[cfg_attr(flux, flux::spec(fn(a: usize, b: usize{a <= b}) -> Self::Output{out: out.kind == 1 && out.start == a && out.end == b}))]
    fn rejecting(a: usize, b: usize) -> Self::Output {
        SearchStep::Reject(a, b)
    }
    #[inline]
    #[cfg_attr(flux, flux::spec(fn(a: usize, b: usize{a <= b}) -> Self::Output{out: out.kind == 0 && out.start == a && out.end == b}))]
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
#[cfg_attr(
    flux,
    flux::trusted(reason = "out of scope for Ch 21 (SIMD shortcut outside StrSearcher)")
)]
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
#[cfg_attr(
    flux,
    flux::trusted(
        reason = "out of scope for Ch 21 (raw-ptr helper for simd_contains, already Kani-verified)"
    )
)]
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

    /// Construct an arbitrary valid UTF-8 `&str` of `0..=MAX_CHARS` Unicode scalar values
    /// (up to `MAX_BYTES` UTF-8 bytes) by encoding symbolic `char`s via `char::encode_utf8`.
    ///
    /// Note: we intentionally construct `&str` via `char::encode_utf8` rather than
    /// `str::from_utf8` because `str::validations::run_utf8_validation` carries a weak
    /// upstream `#[safety::loop_invariant(index <= len + ascii_block_size)]` that, under
    /// Kani's CI flag `-Z loop-contracts`, over-approximates arbitrary invalid byte slices
    /// as `Ok(())`.
    fn fill_valid_utf8<const MAX_CHARS: usize, const MAX_BYTES: usize>(
        buf: &mut [u8; MAX_BYTES],
    ) -> &str {
        let count: usize = kani::any_where(|&k| k <= MAX_CHARS);
        let mut len = 0usize;
        let mut i = 0usize;
        while i < count {
            let c: char = kani::any();
            let mut tmp = [0u8; 4];
            let encoded = c.encode_utf8(&mut tmp).as_bytes();
            let w = encoded.len();
            if len + w > MAX_BYTES {
                break;
            }
            let mut j = 0usize;
            while j < w {
                buf[len + j] = encoded[j];
                j += 1;
            }
            len += w;
            i += 1;
        }
        // SAFETY: `buf[..len]` is the exact concatenation of `char::encode_utf8` outputs.
        unsafe { crate::str::from_utf8_unchecked(&buf[..len]) }
    }

    /// Discharges `flux_utf8_endpoints`: valid UTF-8 `&str` has length `<= isize::MAX`
    /// and valid char boundaries at `0` and `s.len()`.
    #[kani::proof]
    #[kani::unwind(6)]
    pub fn check_utf8_endpoints() {
        let mut buf = [0u8; 12];
        let s = fill_valid_utf8::<3, 12>(&mut buf);
        assert!(s.len() <= isize::MAX as usize);
        assert!(s.is_char_boundary(0));
        assert!(s.is_char_boundary(s.len()));
        kani::cover(s.len() == 0, "empty str reaches endpoints check");
        kani::cover(s.len() >= 4 && !s.is_ascii(), "non-ASCII >=4B str reaches endpoints check");
    }

    /// Discharges `flux_utf8_single_byte_ascii`: exhaustively over ALL 1,112,064 Unicode
    /// scalar values (`char`) and all 256 leading bytes `u8`, a 1-byte UTF-8 character has
    /// `b < 128` (ASCII), and `utf8_char_width(b) == 1 <=> b < 128`.
    #[kani::proof]
    pub fn check_utf8_single_byte_ascii() {
        let c: char = kani::any();
        let mut tmp = [0u8; 4];
        let s = c.encode_utf8(&mut tmp);
        if s.len() == 1 {
            assert!(s.as_bytes()[0] < 128);
            kani::cover(s.as_bytes()[0] == 0, "NUL is 1-byte ASCII");
            kani::cover(s.as_bytes()[0] == 0x7f, "0x7f is 1-byte ASCII");
        } else {
            assert!(s.as_bytes()[0] >= 128);
            kani::cover(s.len() == 2, "2-byte UTF-8 char has lead byte >= 128");
            kani::cover(s.len() == 4, "4-byte UTF-8 char has lead byte >= 128");
        }

        let b: u8 = kani::any();
        let w = crate::str::validations::utf8_char_width(b);
        assert_eq!(w == 1, b < 128);
        kani::cover(b == 0x80 && w == 0, "continuation byte 0x80 has width 0");
    }

    /// Discharges `flux_utf8_slice_from_boundary` and `EmptyNeedle::next` char stepping:
    /// every char boundary `off` in `&h[pos..]` lifts to a char boundary `pos + off` in `h`.
    #[kani::proof]
    #[kani::unwind(6)]
    pub fn check_utf8_slice_from_boundary() {
        let mut buf = [0u8; 12];
        let h = fill_valid_utf8::<3, 12>(&mut buf);
        let pos: usize = kani::any_where(|&p| p <= h.len());
        if !h.is_char_boundary(pos) {
            return;
        }
        let sub = &h[pos..];
        let off: usize = kani::any_where(|&o| o <= sub.len());
        if sub.is_char_boundary(off) {
            assert!(pos + off <= h.len());
            assert!(h.is_char_boundary(pos + off));
            kani::cover(
                pos > 0 && off > 0 && pos + off < h.len() && !h.is_ascii(),
                "interior multibyte slice_from boundary lifts",
            );
        }
        if let Some(ch) = sub.chars().next() {
            let w = ch.len_utf8();
            assert!(1 <= w && w <= sub.len());
            assert!(sub.is_char_boundary(w));
            assert!(h.is_char_boundary(pos + w));
            kani::cover(pos > 0 && w >= 2, "EmptyNeedle forward multibyte char step");
        }
    }

    /// Discharges `flux_utf8_slice_to_boundary` and `EmptyNeedle::next_back` char stepping:
    /// every char boundary `off` in `&h[..end]` lifts to a char boundary `off` in `h`.
    #[kani::proof]
    #[kani::unwind(6)]
    pub fn check_utf8_slice_to_boundary() {
        let mut buf = [0u8; 12];
        let h = fill_valid_utf8::<3, 12>(&mut buf);
        let end: usize = kani::any_where(|&e| e <= h.len());
        if !h.is_char_boundary(end) {
            return;
        }
        let sub = &h[..end];
        let off: usize = kani::any_where(|&o| o <= sub.len());
        if sub.is_char_boundary(off) {
            assert!(h.is_char_boundary(off));
            kani::cover(
                end < h.len() && off > 0 && off < end && !h.is_ascii(),
                "interior multibyte slice_to boundary lifts",
            );
        }
        if let Some(ch) = sub.chars().next_back() {
            let w = ch.len_utf8();
            assert!(1 <= w && w <= end);
            assert!(sub.is_char_boundary(end - w));
            assert!(h.is_char_boundary(end - w));
            kani::cover(end < h.len() && w >= 2, "EmptyNeedle backward multibyte char step");
        }
    }

    /// Discharges `flux_utf8_ascii_match_boundary`:
    /// matching an ASCII byte `b < 128` at `pos` inside valid UTF-8 `&str` guarantees
    /// both `pos` and `pos + 1` are UTF-8 char boundaries.
    #[kani::proof]
    #[kani::unwind(6)]
    pub fn check_utf8_ascii_match_boundary() {
        let mut buf = [0u8; 12];
        let h = fill_valid_utf8::<3, 12>(&mut buf);
        if h.is_empty() {
            return;
        }
        let pos: usize = kani::any_where(|&p| p < h.len());
        let b: u8 = kani::any_where(|&v| v < 128);
        if h.as_bytes()[pos] != b {
            return;
        }
        assert!(h.is_char_boundary(pos));
        assert!(h.is_char_boundary(pos + 1));
        kani::cover(
            pos > 0 && pos + 1 < h.len() && !h.is_ascii(),
            "ASCII byte matched between multibyte UTF-8 chars",
        );
    }

    /// Discharges `flux_utf8_twoway_match_boundary`, `<&str as Pattern>::is_prefix_of`,
    /// and `<&str as Pattern>::is_suffix_of`:
    /// byte-equal match of valid UTF-8 `needle` at `haystack[a..b]` guarantees both
    /// `a` and `b` are UTF-8 char boundaries in `haystack`.
    #[kani::proof]
    #[kani::unwind(10)]
    pub fn check_utf8_twoway_match_boundary() {
        let mut h_buf = [0u8; 12];
        let h = fill_valid_utf8::<3, 12>(&mut h_buf);
        if h.is_empty() {
            return;
        }
        let mut n_buf = [0u8; 8];
        let n = fill_valid_utf8::<2, 8>(&mut n_buf);
        if n.is_empty() || n.len() > h.len() {
            return;
        }
        let a: usize = kani::any_where(|&i| i <= h.len() - n.len());
        let b = a + n.len();
        if h.as_bytes()[a..b] != *n.as_bytes() {
            return;
        }
        assert!(h.is_char_boundary(a));
        assert!(h.is_char_boundary(b));
        if a == 0 {
            assert!(n.is_prefix_of(h));
            assert!(h.is_char_boundary(n.len()));
            kani::cover(b < h.len() && !n.is_ascii(), "proper non-ASCII prefix match");
        }
        if b == h.len() {
            assert!(n.is_suffix_of(h));
            assert!(h.is_char_boundary(h.len() - n.len()));
            kani::cover(a > 0 && !n.is_ascii(), "proper non-ASCII suffix match");
        }
        kani::cover(
            a > 0 && b < h.len() && n.len() >= 2 && !n.is_ascii(),
            "interior multibyte TwoWay needle match",
        );
    }

    /// Unbounded UTF-8 self-synchronization and prefix-freeness proof across ALL pairs of
    /// Unicode scalar values `(c1, c2): (char, char)` (all 1,112,064^2 pairs):
    /// 1. Every encoded `char` begins with a char-boundary byte (`b[0].is_utf8_char_boundary()`),
    ///    and every continuation byte `1 <= j < k` satisfies `!b[j].is_utf8_char_boundary()` and
    ///    `b[j] >= 128` — proving `h.is_char_boundary(a)` and ASCII match boundary preservation
    ///    for arbitrary-length UTF-8 strings.
    /// 2. Prefix-freeness: if `encode(c1)` and `encode(c2)` agree on their shared prefix
    ///    `..min(k1, k2)`, then `k1 == k2` and `c1 == c2` — proving that the final character of
    ///    any arbitrary-length valid UTF-8 `needle` matching at `h[a..b]` ends strictly on a char
    ///    boundary (`h.is_char_boundary(b)`).
    #[kani::proof]
    #[kani::unwind(6)]
    pub fn check_utf8_encode_prefix_free_unbounded() {
        let c1: char = kani::any();
        let mut b1 = [0u8; 4];
        let s1 = c1.encode_utf8(&mut b1).as_bytes();
        let k1 = s1.len();
        assert!(1 <= k1 && k1 <= 4);
        assert!(s1[0].is_utf8_char_boundary());
        assert_eq!(s1[0] < 128, k1 == 1);
        let mut j = 1usize;
        while j < k1 {
            assert!(!s1[j].is_utf8_char_boundary());
            assert!(s1[j] >= 128);
            j += 1;
        }

        let c2: char = kani::any();
        let mut b2 = [0u8; 4];
        let s2 = c2.encode_utf8(&mut b2).as_bytes();
        let k2 = s2.len();
        let m = if k1 < k2 { k1 } else { k2 };
        let mut eq = true;
        let mut i = 0usize;
        while i < m {
            if s1[i] != s2[i] {
                eq = false;
            }
            i += 1;
        }
        if eq {
            assert_eq!(k1, k2);
            assert_eq!(c1, c2);
        }

        kani::cover(k1 == 1 && k2 == 2, "1-byte vs 2-byte char");
        kani::cover(k1 == 3 && k2 == 4, "3-byte vs 4-byte char");
        kani::cover(eq && k1 == 4, "equal 4-byte UTF-8 chars");
    }

    /// Unbounded discharge of `MatchOnly` and `RejectAndMatch` `TwoWayStrategy` impls
    /// (closes the Flux `Tuple` `Sort::unit()` bridge in `flux_utf8_twoway_match_opt` /
    /// `flux_utf8_twoway_match_back_opt` for all `a, b: usize`).
    #[kani::proof]
    pub fn check_match_only_strategy_exact() {
        let a: usize = kani::any();
        let b: usize = kani::any();
        assert!(!MatchOnly::use_early_reject());
        assert_eq!(MatchOnly::rejecting(a, b), None);
        assert_eq!(MatchOnly::matching(a, b), Some((a, b)));

        assert!(RejectAndMatch::use_early_reject());
        assert_eq!(RejectAndMatch::rejecting(a, b), SearchStep::Reject(a, b));
        assert_eq!(RejectAndMatch::matching(a, b), SearchStep::Match(a, b));

        kani::cover(a < b && b > 1_000_000, "large distinct usize interval");
        kani::cover(a == b, "empty usize interval");
    }

    /// Verifies `TwoWaySearcher::byteset_create` and `byteset_contains` have zero shift
    /// overflow and zero false negatives (companion to Marrow `c21_byteset_shift_and_mask_bounds`).
    #[kani::proof]
    #[kani::unwind(10)]
    pub fn check_byteset_no_shift_overflow_and_soundness() {
        let buf: [u8; 8] = kani::any();
        let len: usize = kani::any_where(|&l| 1 <= l && l <= buf.len());
        let needle = &buf[..len];
        let set = TwoWaySearcher::byteset_create(needle);
        let tw = TwoWaySearcher {
            crit_pos: 0,
            crit_pos_back: 1,
            period: 1,
            byteset: set,
            position: 0,
            end: 0,
            memory: 0,
            memory_back: 0,
        };
        let idx: usize = kani::any_where(|&i| i < needle.len());
        assert!(tw.byteset_contains(needle[idx]));
        let probe: u8 = kani::any();
        let hit = tw.byteset_contains(probe);
        kani::cover(hit, "byteset probe hits");
        kani::cover(!hit, "byteset probe misses");
    }

    /// Discharges our Flux specs on `str::ceil_char_boundary` and `str::floor_char_boundary`
    /// (including the `unsafe { assert_unchecked(...) }` guards in `floor_char_boundary`)
    /// for unbounded `index: usize`.
    #[kani::proof]
    #[kani::unwind(6)]
    pub fn check_str_ceil_floor_char_boundary() {
        let mut buf = [0u8; 8];
        let s = fill_valid_utf8::<2, 8>(&mut buf);
        let index: usize = kani::any();
        let ceil = s.ceil_char_boundary(index);
        assert!(ceil <= s.len());
        if index <= s.len() {
            assert!(index <= ceil);
        } else {
            assert_eq!(ceil, s.len());
        }
        assert!(s.is_char_boundary(ceil));

        let floor = s.floor_char_boundary(index);
        assert!(floor <= s.len());
        assert!(floor <= index);
        if index >= s.len() {
            assert_eq!(floor, s.len());
        }
        assert!(s.is_char_boundary(floor));

        kani::cover(
            index > 0
                && index < s.len()
                && !s.is_char_boundary(index)
                && ceil > index
                && floor < index,
            "interior continuation byte rounded up and down",
        );
        kani::cover(index > s.len(), "out-of-range index clamps to len");
    }

    /// Discharges `<&&str as Pattern>::into_searcher` delegation to `<&str as Pattern>::into_searcher`.
    #[kani::proof]
    #[kani::unwind(5)]
    pub fn check_ref_ref_str_into_searcher() {
        let mut h_buf = [0u8; 3];
        let h = fill_valid_utf8::<3, 3>(&mut h_buf);
        let mut n_buf = [0u8; 2];
        let n = fill_valid_utf8::<2, 2>(&mut n_buf);
        let r: &&str = &n;
        let s1 = r.into_searcher(h);
        let s2 = n.into_searcher(h);
        assert_eq!(s1.haystack().as_ptr(), h.as_ptr());
        assert_eq!(s1.haystack().len(), h.len());
        assert_eq!(s1.needle.as_ptr(), s2.needle.as_ptr());
        assert_eq!(s1.needle.len(), s2.needle.len());
        match (&s1.searcher, &s2.searcher) {
            (StrSearcherImpl::Empty(e1), StrSearcherImpl::Empty(e2)) => {
                assert_eq!(e1.position, e2.position);
                assert_eq!(e1.end, e2.end);
                assert_eq!(e1.is_match_fw, e2.is_match_fw);
                assert_eq!(e1.is_match_bw, e2.is_match_bw);
                assert_eq!(e1.is_finished, e2.is_finished);
            }
            (StrSearcherImpl::Byte(b1), StrSearcherImpl::Byte(b2)) => {
                assert_eq!(b1.b, b2.b);
                assert_eq!(b1.position, b2.position);
                assert_eq!(b1.end, b2.end);
            }
            (StrSearcherImpl::TwoWay(t1), StrSearcherImpl::TwoWay(t2)) => {
                assert_eq!(t1.crit_pos, t2.crit_pos);
                assert_eq!(t1.crit_pos_back, t2.crit_pos_back);
                assert_eq!(t1.period, t2.period);
                assert_eq!(t1.byteset, t2.byteset);
                assert_eq!(t1.position, t2.position);
                assert_eq!(t1.end, t2.end);
                assert_eq!(t1.memory, t2.memory);
                assert_eq!(t1.memory_back, t2.memory_back);
            }
            _ => unreachable!(),
        }
        kani::cover(n.len() == 0, "&&str Empty arm");
        kani::cover(n.len() == 1, "&&str Byte arm");
        kani::cover(n.len() == 2, "&&str TwoWay arm");
    }

    /// End-to-end bounded check of `TwoWaySearcher::next::<MatchOnly>` and
    /// `TwoWaySearcher::next_back::<MatchOnly>` across both short-period and long-period
    /// modes on valid UTF-8 strings, verifying tuple ordering (`a <= b`), UTF-8 char
    /// boundaries, and exact substring matching `&h[a..b] == n`.
    #[kani::proof]
    #[kani::unwind(5)]
    pub fn check_twoway_match_only_utf8_ordering() {
        let mut h_buf = [0u8; 3];
        let h = fill_valid_utf8::<3, 3>(&mut h_buf);
        let mut n_buf = [0u8; 2];
        let n = fill_valid_utf8::<2, 2>(&mut n_buf);
        if n.len() != 2 {
            return;
        }
        let mut tw = TwoWaySearcher::new(n.as_bytes(), h.len());
        let is_long = tw.memory == usize::MAX;
        if kani::any() {
            if let Some((a, b)) = tw.next::<MatchOnly>(h.as_bytes(), n.as_bytes(), is_long) {
                assert!(a <= b && b <= h.len());
                assert!(h.is_char_boundary(a) && h.is_char_boundary(b));
                assert_eq!(&h[a..b], n);
                kani::cover(!is_long, "TwoWay::next::<MatchOnly> short-period match");
                kani::cover(
                    is_long && a > 0,
                    "TwoWay::next::<MatchOnly> long-period interior match",
                );
                kani::cover(
                    !n.is_ascii() && a > 0,
                    "TwoWay::next::<MatchOnly> non-ASCII interior match",
                );
            }
        } else if let Some((a, b)) = tw.next_back::<MatchOnly>(h.as_bytes(), n.as_bytes(), is_long)
        {
            assert!(a <= b && b <= h.len());
            assert!(h.is_char_boundary(a) && h.is_char_boundary(b));
            assert_eq!(&h[a..b], n);
            kani::cover(!is_long, "TwoWay::next_back::<MatchOnly> short-period match");
            kani::cover(
                is_long && a > 0,
                "TwoWay::next_back::<MatchOnly> long-period interior match",
            );
        }
    }

    /// Validate one UTF-8 character starting at `v[*i]` per RFC 3629, advancing `*i`.
    #[inline]
    fn step_utf8_char(v: &[u8], i: &mut usize) -> bool {
        if *i >= v.len() {
            return true;
        }
        let first = v[*i];
        if first < 128 {
            *i += 1;
            return true;
        }
        let w = crate::str::validations::utf8_char_width(first);
        if *i + w > v.len() {
            return false;
        }
        match w {
            2 => {
                if (v[*i + 1] as i8) >= -64 {
                    return false;
                }
            }
            3 => {
                match (first, v[*i + 1]) {
                    (0xE0, 0xA0..=0xBF)
                    | (0xE1..=0xEC, 0x80..=0xBF)
                    | (0xED, 0x80..=0x9F)
                    | (0xEE..=0xEF, 0x80..=0xBF) => {}
                    _ => return false,
                }
                if (v[*i + 2] as i8) >= -64 {
                    return false;
                }
            }
            4 => {
                match (first, v[*i + 1]) {
                    (0xF0, 0x90..=0xBF) | (0xF1..=0xF3, 0x80..=0xBF) | (0xF4, 0x80..=0x8F) => {}
                    _ => return false,
                }
                if (v[*i + 2] as i8) >= -64 || (v[*i + 3] as i8) >= -64 {
                    return false;
                }
            }
            _ => return false,
        }
        *i += w;
        true
    }

    /// Loop-free RFC 3629 UTF-8 validator for byte slices of length `<= 5`.
    /// Avoids `run_utf8_validation`'s weak upstream `#[safety::loop_invariant]` under
    /// `-Z loop-contracts` and avoids extra CBMC unwind depth.
    fn is_valid_utf8_small(v: &[u8]) -> bool {
        let mut i = 0usize;
        step_utf8_char(v, &mut i)
            && step_utf8_char(v, &mut i)
            && step_utf8_char(v, &mut i)
            && step_utf8_char(v, &mut i)
            && step_utf8_char(v, &mut i)
            && i == v.len()
    }

    /// Direct Kani verification of `StrSearcher::next_match` across all 3 arms
    /// (`Empty`, `Byte`, `TwoWay`), asserting `a <= b <= h.len()`, char boundaries,
    /// and `&h[a..b] == n` (directly rejects swapped-tuple mutations on `Byte` arm).
    #[kani::proof]
    #[kani::unwind(3)]
    pub fn check_str_searcher_next_match_direct() {
        let h_arr: [u8; 2] = kani::any();
        let h_len: usize = kani::any_where(|&l| l <= 2);
        if !is_valid_utf8_small(&h_arr[..h_len]) {
            return;
        }
        // SAFETY: `is_valid_utf8_small` validated RFC 3629 UTF-8.
        let h = unsafe { crate::str::from_utf8_unchecked(&h_arr[..h_len]) };
        let n_arr: [u8; 2] = kani::any();
        let n_len: usize = kani::any_where(|&l| l <= 2);
        if !is_valid_utf8_small(&n_arr[..n_len]) {
            return;
        }
        // SAFETY: `is_valid_utf8_small` validated RFC 3629 UTF-8.
        let n = unsafe { crate::str::from_utf8_unchecked(&n_arr[..n_len]) };

        let mut s = StrSearcher::new(h, n);
        if let Some((a, b)) = s.next_match() {
            assert!(a <= b && b <= h.len());
            assert!(h.is_char_boundary(a) && h.is_char_boundary(b));
            assert_eq!(&h[a..b], n);
            kani::cover(n.is_empty() && !h.is_ascii(), "StrSearcher::next_match Empty non-ASCII");
            kani::cover(
                n.len() == 1 && a == 1 && b == 2,
                "StrSearcher::next_match Byte offset match",
            );
            kani::cover(n.len() == 2 && !n.is_ascii(), "StrSearcher::next_match TwoWay non-ASCII");
        }
    }

    /// Direct Kani verification of `StrSearcher::next_match_back` across all 3 arms
    /// (`Empty`, `Byte`, `TwoWay`), asserting `a <= b <= h.len()`, char boundaries,
    /// and `&h[a..b] == n` (directly rejects swapped-tuple mutations on `Byte` arm).
    #[kani::proof]
    #[kani::unwind(3)]
    pub fn check_str_searcher_next_match_back_direct() {
        let h_arr: [u8; 2] = kani::any();
        let h_len: usize = kani::any_where(|&l| l <= 2);
        if !is_valid_utf8_small(&h_arr[..h_len]) {
            return;
        }
        // SAFETY: `is_valid_utf8_small` validated RFC 3629 UTF-8.
        let h = unsafe { crate::str::from_utf8_unchecked(&h_arr[..h_len]) };
        let n_arr: [u8; 2] = kani::any();
        let n_len: usize = kani::any_where(|&l| l <= 2);
        if !is_valid_utf8_small(&n_arr[..n_len]) {
            return;
        }
        // SAFETY: `is_valid_utf8_small` validated RFC 3629 UTF-8.
        let n = unsafe { crate::str::from_utf8_unchecked(&n_arr[..n_len]) };

        let mut s = StrSearcher::new(h, n);
        if let Some((a, b)) = s.next_match_back() {
            assert!(a <= b && b <= h.len());
            assert!(h.is_char_boundary(a) && h.is_char_boundary(b));
            assert_eq!(&h[a..b], n);
            kani::cover(
                n.is_empty() && !h.is_ascii(),
                "StrSearcher::next_match_back Empty non-ASCII",
            );
            kani::cover(
                n.len() == 1 && a == 0 && b == 1 && h.len() == 2,
                "StrSearcher::next_match_back Byte prefix match",
            );
            kani::cover(
                n.len() == 2 && !n.is_ascii(),
                "StrSearcher::next_match_back TwoWay non-ASCII",
            );
        }
    }

    /// Direct Kani verification of `Searcher::next_reject` across all 3 `StrSearcher` arms
    /// (`Empty`, `Byte`, `TwoWay`), asserting `a <= b <= h.len()` and UTF-8 char boundaries.
    #[kani::proof]
    #[kani::unwind(3)]
    pub fn check_str_searcher_next_reject_direct() {
        let h_arr: [u8; 2] = kani::any();
        let h_len: usize = kani::any_where(|&l| l <= 2);
        if !is_valid_utf8_small(&h_arr[..h_len]) {
            return;
        }
        // SAFETY: `is_valid_utf8_small` validated RFC 3629 UTF-8.
        let h = unsafe { crate::str::from_utf8_unchecked(&h_arr[..h_len]) };
        let n_arr: [u8; 2] = kani::any();
        let n_len: usize = kani::any_where(|&l| l <= 2);
        if !is_valid_utf8_small(&n_arr[..n_len]) {
            return;
        }
        // SAFETY: `is_valid_utf8_small` validated RFC 3629 UTF-8.
        let n = unsafe { crate::str::from_utf8_unchecked(&n_arr[..n_len]) };

        let mut s = StrSearcher::new(h, n);
        if let Some((a, b)) = s.next_reject() {
            assert!(a <= b && b <= h.len());
            assert!(h.is_char_boundary(a) && h.is_char_boundary(b));
            kani::cover(n.is_empty() && !h.is_ascii(), "StrSearcher::next_reject Empty non-ASCII");
            kani::cover(n.len() == 1 && !h.is_ascii(), "StrSearcher::next_reject Byte non-ASCII");
            kani::cover(n.len() == 2 && !h.is_ascii(), "StrSearcher::next_reject TwoWay non-ASCII");
        }
    }

    /// Direct Kani verification of `ReverseSearcher::next_reject_back` across all 3
    /// `StrSearcher` arms (`Empty`, `Byte`, `TwoWay`), asserting `a <= b <= h.len()`
    /// and UTF-8 char boundaries.
    #[kani::proof]
    #[kani::unwind(3)]
    pub fn check_str_searcher_next_reject_back_direct() {
        let h_arr: [u8; 2] = kani::any();
        let h_len: usize = kani::any_where(|&l| l <= 2);
        if !is_valid_utf8_small(&h_arr[..h_len]) {
            return;
        }
        // SAFETY: `is_valid_utf8_small` validated RFC 3629 UTF-8.
        let h = unsafe { crate::str::from_utf8_unchecked(&h_arr[..h_len]) };
        let n_arr: [u8; 2] = kani::any();
        let n_len: usize = kani::any_where(|&l| l <= 2);
        if !is_valid_utf8_small(&n_arr[..n_len]) {
            return;
        }
        // SAFETY: `is_valid_utf8_small` validated RFC 3629 UTF-8.
        let n = unsafe { crate::str::from_utf8_unchecked(&n_arr[..n_len]) };

        let mut s = StrSearcher::new(h, n);
        if let Some((a, b)) = s.next_reject_back() {
            assert!(a <= b && b <= h.len());
            assert!(h.is_char_boundary(a) && h.is_char_boundary(b));
            kani::cover(
                n.is_empty() && !h.is_ascii(),
                "StrSearcher::next_reject_back Empty non-ASCII",
            );
            kani::cover(
                n.len() == 1 && !h.is_ascii(),
                "StrSearcher::next_reject_back Byte non-ASCII",
            );
            kani::cover(
                n.len() == 2 && !h.is_ascii(),
                "StrSearcher::next_reject_back TwoWay non-ASCII",
            );
        }
    }

    /// Direct Kani verification of forward `TwoWay` short-period `memory > 0` reuse across
    /// both `RejectAndMatch` (`StrSearcher::next`, 2 consecutive steps) and `MatchOnly`
    /// (`TwoWaySearcher::next::<MatchOnly>`) on `3`-byte valid UTF-8 needles in `<= 5`-byte
    /// valid UTF-8 haystacks (`"aba"` in `"bbaca"` / `"bbaba"` etc.). Directly rejects
    /// short-period `memory` corruption (Probe E3a) and verifies `&h[a..b] == n` & char boundaries.
    #[kani::proof]
    #[kani::unwind(4)]
    pub fn check_twoway_short_period_memory_forward() {
        let h_arr: [u8; 5] = kani::any();
        let h_len: usize = kani::any_where(|&l| 3 <= l && l <= 5);
        if !is_valid_utf8_small(&h_arr[..h_len]) {
            return;
        }
        // SAFETY: `is_valid_utf8_small` validated RFC 3629 UTF-8.
        let h = unsafe { crate::str::from_utf8_unchecked(&h_arr[..h_len]) };
        let n_arr: [u8; 3] = kani::any();
        if !is_valid_utf8_small(&n_arr) {
            return;
        }
        // SAFETY: `is_valid_utf8_small` validated RFC 3629 UTF-8.
        let n = unsafe { crate::str::from_utf8_unchecked(&n_arr) };

        if kani::any() {
            let mut s = StrSearcher::new(h, n);
            match s.next() {
                SearchStep::Match(a, b) => {
                    assert!(a <= b && b <= h.len());
                    assert!(h.is_char_boundary(a) && h.is_char_boundary(b));
                    assert_eq!(&h[a..b], n);
                }
                SearchStep::Reject(a, b) => {
                    assert!(a <= b && b <= h.len());
                    assert!(h.is_char_boundary(a) && h.is_char_boundary(b));
                }
                SearchStep::Done => {}
            }
            let hit_mem = matches!(
                s.searcher,
                StrSearcherImpl::TwoWay(ref tw) if tw.memory > 0 && tw.memory != usize::MAX
            );
            kani::cover(hit_mem, "StrSearcher::next short-period memory > 0 reached");
            match s.next() {
                SearchStep::Match(a, b) => {
                    assert!(a <= b && b <= h.len());
                    assert!(h.is_char_boundary(a) && h.is_char_boundary(b));
                    assert_eq!(&h[a..b], n);
                    kani::cover(
                        hit_mem,
                        "StrSearcher::next match after short-period memory > 0 reuse",
                    );
                }
                SearchStep::Reject(a, b) => {
                    assert!(a <= b && b <= h.len());
                    assert!(h.is_char_boundary(a) && h.is_char_boundary(b));
                }
                SearchStep::Done => {}
            }
        } else {
            let mut tw = TwoWaySearcher::new(n.as_bytes(), h.len());
            let is_long = tw.memory == usize::MAX;
            if let Some((a, b)) = tw.next::<MatchOnly>(h.as_bytes(), n.as_bytes(), is_long) {
                assert!(a <= b && b <= h.len());
                assert!(h.is_char_boundary(a) && h.is_char_boundary(b));
                assert_eq!(&h[a..b], n);
                kani::cover(
                    !is_long && a >= 2,
                    "TwoWay::next::<MatchOnly> short-period 3B match after shift",
                );
                kani::cover(
                    is_long && a > 0,
                    "TwoWay::next::<MatchOnly> long-period 3B interior match",
                );
                kani::cover(
                    !n.is_ascii() && a > 0,
                    "TwoWay::next::<MatchOnly> non-ASCII 3B interior match",
                );
            }
        }
    }

    /// Direct Kani verification of reverse `TwoWay` short-period `memory_back < n.len()` reuse
    /// across both `RejectAndMatch` (`StrSearcher::next_back`, 2 consecutive steps) and
    /// `MatchOnly` (`TwoWaySearcher::next_back::<MatchOnly>`) on `3`-byte valid UTF-8 needles
    /// in `<= 5`-byte valid UTF-8 haystacks.
    #[kani::proof]
    #[kani::unwind(4)]
    pub fn check_twoway_short_period_memory_backward() {
        let h_arr: [u8; 5] = kani::any();
        let h_len: usize = kani::any_where(|&l| 3 <= l && l <= 5);
        if !is_valid_utf8_small(&h_arr[..h_len]) {
            return;
        }
        // SAFETY: `is_valid_utf8_small` validated RFC 3629 UTF-8.
        let h = unsafe { crate::str::from_utf8_unchecked(&h_arr[..h_len]) };
        let n_arr: [u8; 3] = kani::any();
        if !is_valid_utf8_small(&n_arr) {
            return;
        }
        // SAFETY: `is_valid_utf8_small` validated RFC 3629 UTF-8.
        let n = unsafe { crate::str::from_utf8_unchecked(&n_arr) };

        if kani::any() {
            let mut s = StrSearcher::new(h, n);
            match s.next_back() {
                SearchStep::Match(a, b) => {
                    assert!(a <= b && b <= h.len());
                    assert!(h.is_char_boundary(a) && h.is_char_boundary(b));
                    assert_eq!(&h[a..b], n);
                }
                SearchStep::Reject(a, b) => {
                    assert!(a <= b && b <= h.len());
                    assert!(h.is_char_boundary(a) && h.is_char_boundary(b));
                }
                SearchStep::Done => {}
            }
            let hit_mem_back = matches!(
                s.searcher,
                StrSearcherImpl::TwoWay(ref tw) if tw.memory_back < n.len() && tw.memory_back != usize::MAX
            );
            kani::cover(
                hit_mem_back,
                "StrSearcher::next_back short-period memory_back < n.len() reached",
            );
            match s.next_back() {
                SearchStep::Match(a, b) => {
                    assert!(a <= b && b <= h.len());
                    assert!(h.is_char_boundary(a) && h.is_char_boundary(b));
                    assert_eq!(&h[a..b], n);
                    kani::cover(
                        hit_mem_back,
                        "StrSearcher::next_back match after short-period memory_back reuse",
                    );
                }
                SearchStep::Reject(a, b) => {
                    assert!(a <= b && b <= h.len());
                    assert!(h.is_char_boundary(a) && h.is_char_boundary(b));
                }
                SearchStep::Done => {}
            }
        } else {
            let mut tw = TwoWaySearcher::new(n.as_bytes(), h.len());
            let is_long = tw.memory == usize::MAX;
            if let Some((a, b)) = tw.next_back::<MatchOnly>(h.as_bytes(), n.as_bytes(), is_long) {
                assert!(a <= b && b <= h.len());
                assert!(h.is_char_boundary(a) && h.is_char_boundary(b));
                assert_eq!(&h[a..b], n);
                kani::cover(
                    !is_long && b <= h.len() - 2,
                    "TwoWay::next_back::<MatchOnly> short-period 3B match after shift",
                );
                kani::cover(
                    is_long && a > 0,
                    "TwoWay::next_back::<MatchOnly> long-period 3B interior match",
                );
                kani::cover(
                    !n.is_ascii() && a > 0,
                    "TwoWay::next_back::<MatchOnly> non-ASCII 3B interior match",
                );
            }
        }
    }
}
