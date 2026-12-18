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
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    /*@
    ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <str::pattern::SearchStep>.own(t, result) &*&
        (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& (<Self>.may_panic)(s1) == (<Self>.may_panic)(s0) &*&
        [_](<Self>.hay)(s0)(?hb) &*& step_ok(result, hb) == true;
    @*/
    // After a panic the searcher is whole and can be used again: it still satisfies its invariant, the haystack is the same one, and the
    // caller has all its permissions back. And a panic is possible only for a searcher for which `may_panic` holds.
    /*@
    on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*&
        (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& (<Self>.may_panic)(s1) == (<Self>.may_panic)(s0) &*& [_](<Self>.may_panic)(s0)();
    @*/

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
    fn next_match(&mut self) -> Option<(usize, usize)>
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    /*@
    ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <std::option::Option<(usize, usize)>>.own(t, result) &*&
        (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& (<Self>.may_panic)(s1) == (<Self>.may_panic)(s0) &*& [_](<Self>.hay)(s0)(?hb) &*&
        match result {
            Option::None => true,
            Option::Some(p) => p.0 <= p.1 &*& p.1 <= length(hb) &*& is_char_boundary(hb, p.0) == true &*& is_char_boundary(hb, p.1) == true
        };
    @*/
    /*@
    on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*&
        (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& (<Self>.may_panic)(s1) == (<Self>.may_panic)(s0) &*& [_](<Self>.may_panic)(s0)();
    @*/
    {
        //@ close SearchStep_own(t, SearchStep::Done);
        loop {
            //@ inv thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s &*& <Self>.own(t, s) &*& SearchStep_own(t, ?prev) &*& (<Self>.hay)(s) == (<Self>.hay)(s0) &*& (<Self>.may_panic)(s) == (<Self>.may_panic)(s0);
            //@ leak SearchStep_own(t, prev);
            match self.next() {
                SearchStep::Match(a, b) => return Some((a, b))/*@ { leak SearchStep_own(t, _); close_tuple_2_usize_own(t, std_tuple_2_::<usize, usize> { 0: a, 1: b }); close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: a, 1: b })); } @*/,
                SearchStep::Done => return None/*@ { leak SearchStep_own(t, _); close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::None); } @*/,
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
    fn next_reject(&mut self) -> Option<(usize, usize)>
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    /*@
    ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <std::option::Option<(usize, usize)>>.own(t, result) &*&
        (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& (<Self>.may_panic)(s1) == (<Self>.may_panic)(s0) &*& [_](<Self>.hay)(s0)(?hb) &*&
        match result {
            Option::None => true,
            Option::Some(p) => p.0 <= p.1 &*& p.1 <= length(hb) &*& is_char_boundary(hb, p.0) == true &*& is_char_boundary(hb, p.1) == true
        };
    @*/
    /*@
    on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*&
        (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& (<Self>.may_panic)(s1) == (<Self>.may_panic)(s0) &*& [_](<Self>.may_panic)(s0)();
    @*/
    {
        //@ close SearchStep_own(t, SearchStep::Done);
        loop {
            //@ inv thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s &*& <Self>.own(t, s) &*& SearchStep_own(t, ?prev) &*& (<Self>.hay)(s) == (<Self>.hay)(s0) &*& (<Self>.may_panic)(s) == (<Self>.may_panic)(s0);
            //@ leak SearchStep_own(t, prev);
            match self.next() {
                SearchStep::Reject(a, b) => return Some((a, b))/*@ { leak SearchStep_own(t, _); close_tuple_2_usize_own(t, std_tuple_2_::<usize, usize> { 0: a, 1: b }); close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: a, 1: b })); } @*/,
                SearchStep::Done => return None/*@ { leak SearchStep_own(t, _); close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::None); } @*/,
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
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    /*@
    ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <str::pattern::SearchStep>.own(t, result) &*&
        (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& (<Self>.may_panic)(s1) == (<Self>.may_panic)(s0) &*&
        [_](<Self>.hay)(s0)(?hb) &*& step_ok(result, hb) == true;
    @*/
    // After a panic the searcher is whole and can be used again: it still satisfies its invariant, the haystack is the same one, and the
    // caller has all its permissions back. And a panic is possible only for a searcher for which `may_panic` holds.
    /*@
    on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*&
        (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& (<Self>.may_panic)(s1) == (<Self>.may_panic)(s0) &*& [_](<Self>.may_panic)(s0)();
    @*/

    /// Finds the next [`Match`][SearchStep::Match] result. See [`next_back()`][ReverseSearcher::next_back].
    ///
    /// # Guarantees
    ///
    /// - Every returned `Some((a, b))` must satisfy `a <= b <= self.haystack().len()`,
    ///   and both endpoints must lie on UTF-8 character boundaries.
    /// - Matched ranges must be returned in forward order, without revisiting
    ///   previously consumed portions of the haystack.
    #[inline]
    fn next_match_back(&mut self) -> Option<(usize, usize)>
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    /*@
    ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <std::option::Option<(usize, usize)>>.own(t, result) &*&
        (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& (<Self>.may_panic)(s1) == (<Self>.may_panic)(s0) &*& [_](<Self>.hay)(s0)(?hb) &*&
        match result {
            Option::None => true,
            Option::Some(p) => p.0 <= p.1 &*& p.1 <= length(hb) &*& is_char_boundary(hb, p.0) == true &*& is_char_boundary(hb, p.1) == true
        };
    @*/
    /*@
    on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*&
        (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& (<Self>.may_panic)(s1) == (<Self>.may_panic)(s0) &*& [_](<Self>.may_panic)(s0)();
    @*/
    {
        //@ close SearchStep_own(t, SearchStep::Done);
        loop {
            //@ inv thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s &*& <Self>.own(t, s) &*& SearchStep_own(t, ?prev) &*& (<Self>.hay)(s) == (<Self>.hay)(s0) &*& (<Self>.may_panic)(s) == (<Self>.may_panic)(s0);
            //@ leak SearchStep_own(t, prev);
            match self.next_back() {
                SearchStep::Match(a, b) => return Some((a, b))/*@ { leak SearchStep_own(t, _); close_tuple_2_usize_own(t, std_tuple_2_::<usize, usize> { 0: a, 1: b }); close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: a, 1: b })); } @*/,
                SearchStep::Done => return None/*@ { leak SearchStep_own(t, _); close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::None); } @*/,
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
    fn next_reject_back(&mut self) -> Option<(usize, usize)>
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    /*@
    ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <std::option::Option<(usize, usize)>>.own(t, result) &*&
        (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& (<Self>.may_panic)(s1) == (<Self>.may_panic)(s0) &*& [_](<Self>.hay)(s0)(?hb) &*&
        match result {
            Option::None => true,
            Option::Some(p) => p.0 <= p.1 &*& p.1 <= length(hb) &*& is_char_boundary(hb, p.0) == true &*& is_char_boundary(hb, p.1) == true
        };
    @*/
    /*@
    on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*&
        (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& (<Self>.may_panic)(s1) == (<Self>.may_panic)(s0) &*& [_](<Self>.may_panic)(s0)();
    @*/
    {
        //@ close SearchStep_own(t, SearchStep::Done);
        loop {
            //@ inv thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s &*& <Self>.own(t, s) &*& SearchStep_own(t, ?prev) &*& (<Self>.hay)(s) == (<Self>.hay)(s0) &*& (<Self>.may_panic)(s) == (<Self>.may_panic)(s0);
            //@ leak SearchStep_own(t, prev);
            match self.next_back() {
                SearchStep::Reject(a, b) => return Some((a, b))/*@ { leak SearchStep_own(t, _); close_tuple_2_usize_own(t, std_tuple_2_::<usize, usize> { 0: a, 1: b }); close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: a, 1: b })); } @*/,
                SearchStep::Done => return None/*@ { leak SearchStep_own(t, _); close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::None); } @*/,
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
        let old_len = iter.as_str().len();
        if let Some(ch) = iter.next() {
            // add byte offset of current character
            // without re-encoding as utf-8
            self.finger += old_len - iter.as_str().len();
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
        let old_len = iter.as_str().len();
        if let Some(ch) = iter.next_back() {
            // subtract byte offset of current character
            // without re-encoding as utf-8
            self.finger_back -= old_len - iter.as_str().len();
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
        let pre_len = s.as_str().len();
        if let Some((i, c)) = s.next() {
            let len = s.as_str().len();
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
        let pre_len = s.as_str().len();
        if let Some((i, c)) = s.next_back() {
            let len = s.as_str().len();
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
    fn into_searcher(self, haystack: &str) -> StrSearcher<'_, 'b>
    /*@
    req thread_token(?t) &*& [_]str_bytes('_, haystack, ?hb) &*& [_]str_bytes('b, self, ?nb) &*&
        [?f]bytes(self as *u8, self.len(), nb);
    @*/
    /*@
    ens thread_token(t) &*& [f]bytes(self as *u8, self.len(), nb) &*&
        result.haystack == haystack &*& result.needle == self &*& searcher_ok(result.searcher, hb, nb) == true;
    @*/
    // As for `StrSearcher::new`.
    /*@
    on_unwind_ens thread_token(t) &*& 2 <= self.len() &*&
        [?h]std::slice::elems_or_empty::<u8>(self as *u8, self.len(), nb) &*&
        if h == f/3 {
            [f*2/3]bytes(self as *u8, self.len(), nb)
        } else {
            h == f*2/3 &*& [f/3](self as *u8)[..?k] |-> ?b1 &*& 0 <= k &*& k <= self.len() &*&
            [f/3](self as *u8 + k)[..self.len() - k] |-> ?b2 &*& nb == append(b1, b2)
        };
    @*/
    /*@
    safety_proof {
        assert [?qa]lifetime_token('_) &*& [?qb]lifetime_token('b);
        str_share_to_bytes('_, _t, haystack, qa);
        str_share_to_bytes('b, _t, self, qb);
        assert [_]str_bytes('_, haystack, ?hb0) &*& [_]str_bytes('b, self, ?nb0);
        let qp = open_str_bytes('b, self, nb0, qb);
        let outcome = call();
        match outcome {
            returning(r) => {
                close_str_bytes('b, self, nb0);
                close <StrSearcher<'_, 'b>>.own(_t, r);
            }
            unwinding => {
                needle_back(self as *u8, self.len(), qp, nb0);
                close_str_bytes('b, self, nb0);
            }
        }
    }
    @*/
    {
        StrSearcher::new/*@::<'_, 'b>@*/(haystack, self)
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

/*@

// =============================================================================================
// Challenge 21, ghost declarations for StrSearcher and TwoWaySearcher. README.md in the proof directory
// says what is proved and what is assumed. Trusted steps in this file:
// - A3: the rule upcast_refl in upcast_rule.rsspec (used by StrSearcherImpl_upcast_id);
// - T1: the body of TwoWaySearcher::byteset_create;
// - T2: open_frac_borrow_for_init_ref_lemma and close_frac_borrow_for_init_ref_lemma (VeriFast's library), used in
//   init_ref_TwoWaySearcher;
// - T3: frac_borrow_sep (VeriFast's library), used in share_to_bytes_any.
// =============================================================================================

// The bytes of a byte slice, as a chunk that also exists for an empty slice (for which no
// `pointer_within_limits` fact is available, so `l[..0] |-> nil` cannot be produced from nothing).
pred bytes(l: *u8, n: usize; bs: list<u8>) = if n <= 0 { bs == nil } else { l[..n] |-> bs };

pred_ctor bytes_any(l: *u8, n: usize)(;) = l[..n] |-> ?vs;

// `<u8>.share` has RustBelt's definition for simple types: a fractured borrow of the full borrow
// content.
lem u8_share_to_frac_borrow(k: lifetime_t, t: thread_id_t, l: *u8)
    req [_](<u8>.share)(k, t, l);
    ens [_]frac_borrow(k, u8_full_borrow_content(t, l));
{ open u8_share(k, t, l); }

lem share_to_bytes_any(k: lifetime_t, t: thread_id_t, l: *u8, n: usize)
    req [_]array_share::<u8>(k, t, l, n) &*& 1 <= n;
    ens [_]frac_borrow(k, bytes_any(l, n));
{
    open array_share::<u8>(k, t, l, n);
    u8_share_to_frac_borrow(k, t, l);
    if n == 1 {
        produce_lem_ptr_chunk implies_frac(u8_full_borrow_content(t, l), bytes_any(l, 1))() {
            open [?f]u8_full_borrow_content(t, l)();
            points_to_limits(l);
            close [f]bytes_any(l, 1)();
        } {
            produce_lem_ptr_chunk implies_frac(bytes_any(l, 1), u8_full_borrow_content(t, l))() {
                open [?f]bytes_any(l, 1)();
                close [f]u8_full_borrow_content(t, l)();
            } {
                frac_borrow_implies(k, u8_full_borrow_content(t, l), bytes_any(l, 1));
            }
        }
    } else {
        share_to_bytes_any(k, t, l + 1, n - 1);
        frac_borrow_sep(k, u8_full_borrow_content(t, l), bytes_any(l + 1, n - 1));
        produce_lem_ptr_chunk implies_frac(sep_(u8_full_borrow_content(t, l), bytes_any(l + 1, n - 1)), bytes_any(l, n))() {
            open [?f]sep_(u8_full_borrow_content(t, l), bytes_any(l + 1, n - 1))();
            open [f]u8_full_borrow_content(t, l)();
            points_to_limits(l);
            open [f]bytes_any(l + 1, n - 1)();
            close [f]bytes_any(l, n)();
        } {
            produce_lem_ptr_chunk implies_frac(bytes_any(l, n), sep_(u8_full_borrow_content(t, l), bytes_any(l + 1, n - 1)))() {
                open [?f]bytes_any(l, n)();
                close [f]u8_full_borrow_content(t, l)();
                close [f]bytes_any(l + 1, n - 1)();
                close [f]sep_(u8_full_borrow_content(t, l), bytes_any(l + 1, n - 1))();
            } {
                frac_borrow_implies(k, sep_(u8_full_borrow_content(t, l), bytes_any(l + 1, n - 1)), bytes_any(l, n));
            }
        }
    }
}

// A pair of integers owns nothing (from the prelude's close_tuple_2_own).
lem close_tuple_2_usize_own(t: thread_id_t, v: (usize, usize))
    req true;
    ens <(usize, usize)>.own(t, v);
{
    close usize_own(t, v.0);
    close usize_own(t, v.1);
    close_tuple_2_own::<usize, usize>(t, v);
}

pred bytes_close_token(k: lifetime_t, l: *u8, n: usize, qp: real, q: real) =
    if n <= 0 { [q]lifetime_token(k) &*& qp == 1 } else { close_frac_borrow_token(qp, bytes_any(l, n), q, k) };

// Read access to the bytes behind a shared `&[u8]` (generated-spec ownership), for safety proofs.
lem open_u8_slice_share(k: lifetime_t, t: thread_id_t, l: *u8, n: usize, q: real) -> real
    nonghost_callers_only
    req [_]array_share::<u8>(k, t, l, n) &*& [q]lifetime_token(k);
    ens [result]bytes(l, n, ?vs) &*& bytes_close_token(k, l, n, result, q);
{
    if n <= 0 {
        close bytes(l, n, nil);
        close bytes_close_token(k, l, n, 1, q);
        return 1;
    } else {
        share_to_bytes_any(k, t, l, n);
        let qp = open_frac_borrow(k, bytes_any(l, n), q);
        open [qp]bytes_any(l, n)();
        assert [qp]l[..n] |-> ?vs;
        close [qp]bytes(l, n, vs);
        close bytes_close_token(k, l, n, qp, q);
        return qp;
    }
}

lem close_u8_slice_share(k: lifetime_t, l: *u8, n: usize)
    nonghost_callers_only
    req [?qp]bytes(l, n, ?vs) &*& bytes_close_token(k, l, n, qp, ?q);
    ens [q]lifetime_token(k);
{
    open bytes_close_token(k, l, n, qp, q);
    if n <= 0 {
        open bytes(l, n, vs);
    } else {
        open [qp]bytes(l, n, vs);
        close [qp]bytes_any(l, n)();
        close_frac_borrow(qp, bytes_any(l, n));
    }
}

// For byteset_create: a part q of the n bytes at l is lent to lifetime k, one byte at a time, as a share of each byte for k
// (u8_share, which is what slice::Iter and fold need). The bytes come back when k has ended (array_unlend).
pred array_lent(k: lifetime_t, t: thread_id_t, l: *u8, n: usize, q: real) =
    pointer_within_limits(l) == true &*& 0 < q &*&
    if n == 0 { true } else {
        borrow_end_token(k, scaledp(q, u8_full_borrow_content(t, l))) &*& array_lent(k, t, l + 1, n - 1, q)
    };

lem array_lend(k: lifetime_t, t: thread_id_t, l: *u8, n: usize, q: real)
    nonghost_callers_only
    req [q]array::<u8>(l, n, ?vs) &*& 0 < q;
    ens array_share::<u8>(k, t, l, n) &*& array_lent(k, t, l, n, q);
{
    open [q]array::<u8>(l, n, vs);
    if n == 0 {
        close array_share::<u8>(k, t, l, n);
    } else {
        array_lend(k, t, l + 1, n - 1, q);
        leak array_share::<u8>(k, t, l + 1, n - 1);
        close [q]u8_full_borrow_content(t, l)();
        close scaledp(q, u8_full_borrow_content(t, l))();
        borrow(k, scaledp(q, u8_full_borrow_content(t, l)));
        full_borrow_into_frac(k, scaledp(q, u8_full_borrow_content(t, l)));
        frac_borrow_implies_scaled(k, q, u8_full_borrow_content(t, l));
        close u8_share(k, t, l);
        leak u8_share(k, t, l);
        close array_share::<u8>(k, t, l, n);
    }
    close array_lent(k, t, l, n, q);
}

lem array_unlend(k: lifetime_t, t: thread_id_t, l: *u8, n: usize, q: real)
    nonghost_callers_only
    req array_lent(k, t, l, n, q) &*& [_]lifetime_dead_token(k);
    ens [q]array::<u8>(l, n, ?vs);
{
    open array_lent(k, t, l, n, q);
    if n == 0 {
        close [q]array::<u8>(l, n, nil);
    } else {
        borrow_end(k, scaledp(q, u8_full_borrow_content(t, l)));
        open scaledp(q, u8_full_borrow_content(t, l))();
        open [q]u8_full_borrow_content(t, l)();
        array_unlend(k, t, l + 1, n - 1, q);
        close [q]array::<u8>(l, n, _);
    }
}

// ---------------------------------------------------------------------------------------------
// The invariant C, TwoWaySearcher part (constants and mode). n = |needle|, nb = needle bytes.
// The facts marked OWED are what match soundness (hence boundary safety of Match) needs; `new`
// establishes them (see tw_short_owed).
// ---------------------------------------------------------------------------------------------

fix usize_max_() -> i32 { 18446744073709551615 }

// Puts the needle's bytes together again after a panic in `TwoWaySearcher::new` (see its on_unwind_ens). Below, p is the needle.
lem needle_back(p: *u8, n: usize, f: real, nb: list<u8>)
    req 0 < f &*& if n <= 0 { nb == nil } else {
            [?h]std::slice::elems_or_empty::<u8>(p, n, nb) &*&
            if h == f/3 {
                [f*2/3]bytes(p, n, nb)
            } else {
                h == f*2/3 &*& [f/3]p[..?k] |-> ?b1 &*& 0 <= k &*& k <= n &*& [f/3](p + k)[..n - k] |-> ?b2 &*& nb == append(b1, b2)
            }
        };
    ens [f]bytes(p, n, nb);
{
    if n <= 0 {
        close [f]bytes(p, n, nil);
    } else {
        open [?h]std::slice::elems_or_empty::<u8>(p, n, nb);
        close [h]bytes(p, n, nb);
        if h != f/3 {
            array_join(p);
            close [f/3]bytes(p, n, nb);
        }
    }
}

// `p` is a period of `xs` (std's definition: x[i] == x[i+p] wherever both exist).
fix is_period(xs: list<u8>, p: i32) -> bool { take(length(xs) - p, xs) == drop(p, xs) }

// array_split / array_join with the chunk length given, so that the chunk is chosen
// unambiguously when several chunks start at the same address.
lem array_split_n(p: *u8, count: i32, offset: i32)
    req [?f]p[..count] |-> ?vs &*& 0 <= offset &*& offset <= count;
    ens [f]p[..offset] |-> take(offset, vs) &*& [f](p + offset)[..count - offset] |-> drop(offset, vs);
{
    array_split(p, offset);
}

lem array_join_n(p: *u8, c1: i32, c2: i32)
    req [?f]p[..c1] |-> ?vs1 &*& [f](p + c1)[..c2] |-> ?vs2;
    ens [f]p[..c1 + c2] |-> append(vs1, vs2);
{
    array_join(p);
}

// For `*s.get_unchecked(i)` and `s.get(i)`: the call needs the whole array, and `*` needs the element. So one half of the
// permission stays the whole array, and the other half is taken apart at i.
pred elem_rest(p: *u8, n: i32, i: i32, f: real, vs: list<u8>) =
    [f]p[..i] |-> take(i, vs) &*& [f](p + i + 1)[..n - i - 1] |-> drop(i + 1, vs) &*& length(vs) == n;

lem array_open_elem(p: *u8, n: i32, i: i32)
    req [?f]p[..n] |-> ?vs &*& 0 < f &*& 0 <= i &*& i < n;
    ens [f/2]p[..n] |-> vs &*& [f/2](*(p + i) |-> nth(i, vs)) &*& elem_rest(p, n, i, f/2, vs);
{
    array_split_n(p, n, i);
    drop_n_plus_one(i, vs);
    open [f]array::<u8>(p + i, n - i, drop(i, vs));
    close elem_rest(p, n, i, f/2, vs);
    close [f/2]array::<u8>(p + i, n - i, cons(nth(i, vs), drop(i + 1, vs)));
    array_join_n(p, i, n - i);
    append_take_drop_n(vs, i);
}

lem array_close_elem(p: *u8, n: i32, i: i32)
    req [?h]p[..n] |-> ?vs &*& [h](*(p + i) |-> ?v) &*& elem_rest(p, n, i, h, vs) &*& v == nth(i, vs) &*& 0 <= i &*& i < n;
    ens [2*h]p[..n] |-> vs;
{
    open elem_rest(p, n, i, h, vs);
    close [h]array::<u8>(p + i, n - i, cons(nth(i, vs), drop(i + 1, vs)));
    array_join_n(p, i, n - i);
    drop_n_plus_one(i, vs);
    append_take_drop_n(vs, i);
    merge_fractions array::<u8>(p, n, _);
}

// =============================================================================================
// The OWED part of C: the critical-factorization facts that `new` establishes.
// The proof goes in small steps:
// list algebra, the order, named range predicates, the six-part in-order
// state, Classify, the arm facts, and the short lemma. No axioms.
// =============================================================================================

// ---------------------------------------------------------------------------------------------
// List algebra
// ---------------------------------------------------------------------------------------------

lem drop_drop_(xs: list<u8>, a: i32, b: i32)
    req 0 <= a &*& 0 <= b;
    ens drop(b, drop(a, xs)) == drop(a + b, xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => { if a == 0 {} else { drop_drop_(xs0, a - 1, b); } }
    }
}

lem take_take_(xs: list<u8>, m: i32, k: i32)
    req 0 <= m &*& m <= k;
    ens take(m, take(k, xs)) == take(m, xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => { if m == 0 {} else { take_take_(xs0, m - 1, k - 1); } }
    }
}

lem drop_take_(xs: list<u8>, j: i32, k: i32)
    req 0 <= j &*& j <= k;
    ens drop(j, take(k, xs)) == take(k - j, drop(j, xs));
{
    match xs {
        nil => {}
        cons(x, xs0) => { if j == 0 {} else { drop_take_(xs0, j - 1, k - 1); } }
    }
}

lem take_split_(xs: list<u8>, a: i32, b: i32)
    req 0 <= a &*& 0 <= b;
    ens take(a + b, xs) == append(take(a, xs), take(b, drop(a, xs)));
{
    match xs {
        nil => {}
        cons(x, xs0) => { if a == 0 {} else { take_split_(xs0, a - 1, b); } }
    }
}

lem take_snoc_(xs: list<u8>, k: i32)
    req 0 <= k &*& k < length(xs);
    ens take(k + 1, xs) == append(take(k, xs), cons(nth(k, xs), nil));
{
    match xs {
        nil => {}
        cons(x, xs0) => { if k == 0 {} else { take_snoc_(xs0, k - 1); } }
    }
}

lem take_full_(xs: list<u8>, k: i32)
    req k == length(xs);
    ens take(k, xs) == xs;
{
    match xs {
        nil => {}
        cons(x, xs0) => { take_full_(xs0, k - 1); }
    }
}

lem length_reverse_(xs: list<u8>)
    req true;
    ens length(reverse(xs)) == length(xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => { length_reverse_(xs0); }
    }
}

lem drop_append_l_(xs: list<u8>, ys: list<u8>, k: i32)
    req 0 <= k &*& k <= length(xs);
    ens drop(k, append(xs, ys)) == append(drop(k, xs), ys);
{
    match xs {
        nil => {}
        cons(x, xs0) => { if k == 0 {} else { drop_append_l_(xs0, ys, k - 1); } }
    }
}

lem nth_reverse_(xs: list<u8>, i: i32)
    req 0 <= i &*& i < length(xs);
    ens nth(i, reverse(xs)) == nth(length(xs) - 1 - i, xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            length_reverse_(xs0);
            if i < length(xs0) {
                nth_append(reverse(xs0), cons(x, nil), i);
                nth_reverse_(xs0, i);
            } else {
                nth_append_r(reverse(xs0), cons(x, nil), 0);
            }
        }
    }
}

lem drop_reverse_(xs: list<u8>, k: i32)
    req 0 <= k &*& k <= length(xs);
    ens drop(k, reverse(xs)) == reverse(take(length(xs) - k, xs));
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            length_reverse_(xs0);
            if k <= length(xs0) {
                drop_append_l_(reverse(xs0), cons(x, nil), k);
                drop_reverse_(xs0, k);
            } else {
                length_reverse_(xs);
            }
        }
    }
}

lem take_reverse_(xs: list<u8>, k: i32)
    req 0 <= k &*& k <= length(xs);
    ens take(k, reverse(xs)) == reverse(drop(length(xs) - k, xs));
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            length_reverse_(xs0);
            if k <= length(xs0) {
                take_append_l(k, reverse(xs0), cons(x, nil));
                take_reverse_(xs0, k);
            } else {
                length_reverse_(xs);
                take_full_(reverse(xs), k);
            }
        }
    }
}

// Two equal windows of T agree at each place.
lem eq_nth_(T: list<u8>, a: i32, b: i32, m: i32, i: i32)
    req take(m, drop(a, T)) == take(m, drop(b, T)) &*& 0 <= a &*& 0 <= b &*& 0 <= i &*& i < m &*&
        a + m <= length(T) &*& b + m <= length(T);
    ens nth(a + i, T) == nth(b + i, T);
{
    nth_take(i, m, drop(a, T));
    nth_take(i, m, drop(b, T));
    nth_drop(i, a, T);
    nth_drop(i, b, T);
}

// Two equal windows grow by one equal place.
lem snoc_eq_(T: list<u8>, a: i32, b: i32, m: i32)
    req take(m, drop(a, T)) == take(m, drop(b, T)) &*& nth(a + m, T) == nth(b + m, T) &*&
        0 <= a &*& 0 <= b &*& 0 <= m &*& a + m < length(T) &*& b + m < length(T);
    ens take(m + 1, drop(a, T)) == take(m + 1, drop(b, T));
{
    take_snoc_(drop(a, T), m);
    take_snoc_(drop(b, T), m);
    nth_drop(m, a, T);
    nth_drop(m, b, T);
}

// ---------------------------------------------------------------------------------------------
// The order. byte_lt(o, x, y): x is below y in the order that order_greater = o selects.
// lex_lt: xs is strictly below ys, a proper prefix counting as below (the maximal-suffix order).
// lex_lt_s: xs is below ys at a real difference inside xs (the strict form).
// ---------------------------------------------------------------------------------------------

fix byte_lt(o: bool, x: u8, y: u8) -> bool { if o { y < x } else { x < y } }

fix lex_lt(o: bool, xs: list<u8>, ys: list<u8>) -> bool {
    match ys {
        nil => false,
        cons(y, ys0) => match xs {
            nil => true,
            cons(x, xs0) => if x == y { lex_lt(o, xs0, ys0) } else { byte_lt(o, x, y) }
        }
    }
}

fix lex_lt_s(o: bool, xs: list<u8>, ys: list<u8>) -> bool {
    match xs {
        nil => false,
        cons(x, xs0) => match ys {
            nil => false,
            cons(y, ys0) => if x == y { lex_lt_s(o, xs0, ys0) } else { byte_lt(o, x, y) }
        }
    }
}

lem lex_at(xs: list<u8>, ys: list<u8>, d: i32, o: bool)
    req 0 <= d &*& d < length(xs) &*& d < length(ys) &*& take(d, xs) == take(d, ys) &*&
        byte_lt(o, nth(d, xs), nth(d, ys)) == true;
    ens lex_lt(o, xs, ys) == true;
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            match ys {
                nil => {}
                cons(y, ys0) => { if d == 0 {} else { lex_at(xs0, ys0, d - 1, o); } }
            }
        }
    }
}

lem lex_s_at(xs: list<u8>, ys: list<u8>, d: i32, o: bool)
    req 0 <= d &*& d < length(xs) &*& d < length(ys) &*& take(d, xs) == take(d, ys) &*&
        byte_lt(o, nth(d, xs), nth(d, ys)) == true;
    ens lex_lt_s(o, xs, ys) == true;
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            match ys {
                nil => {}
                cons(y, ys0) => { if d == 0 {} else { lex_s_at(xs0, ys0, d - 1, o); } }
            }
        }
    }
}

lem lex_s_take_at(xs: list<u8>, ys: list<u8>, d: i32, e: i32, o: bool)
    req 0 <= d &*& d < e &*& e <= length(xs) &*& d < length(ys) &*& take(d, xs) == take(d, ys) &*&
        byte_lt(o, nth(d, xs), nth(d, ys)) == true;
    ens lex_lt_s(o, take(e, xs), ys) == true;
{
    take_take_(xs, d, e);
    lex_s_at(take(e, xs), ys, d, o);
}

// The first difference of a strict loss.
lem lex_s_wit(xs: list<u8>, ys: list<u8>, o: bool) -> i32
    req lex_lt_s(o, xs, ys) == true;
    ens 0 <= result &*& result < length(xs) &*& result < length(ys) &*& take(result, xs) == take(result, ys) &*&
        byte_lt(o, nth(result, xs), nth(result, ys)) == true;
{
    match xs {
        nil => { return 0; }
        cons(x, xs0) => {
            match ys {
                nil => { return 0; }
                cons(y, ys0) => {
                    if x == y {
                        let d0 = lex_s_wit(xs0, ys0, o);
                        return d0 + 1;
                    } else {
                        return 0;
                    }
                }
            }
        }
    }
}

// "loses" is transitive.
lem lex_trans(xs: list<u8>, ys: list<u8>, zs: list<u8>, o: bool)
    req lex_lt(o, xs, ys) == true &*& lex_lt(o, ys, zs) == true;
    ens lex_lt(o, xs, zs) == true;
{
    match xs {
        nil => {
            match ys { nil => {} cons(y, ys0) => { match zs { nil => {} cons(z, zs0) => {} } } }
        }
        cons(x, xs0) => {
            match ys {
                nil => {}
                cons(y, ys0) => {
                    match zs {
                        nil => {}
                        cons(z, zs0) => {
                            if x == y && y == z { lex_trans(xs0, ys0, zs0, o); }
                        }
                    }
                }
            }
        }
    }
}

// xs never loses to a prefix ys of itself.
lem lex_not_prefix(ys: list<u8>, xs: list<u8>, o: bool)
    req take(length(ys), xs) == ys;
    ens lex_lt(o, xs, ys) == false;
{
    match ys {
        nil => {}
        cons(y, ys0) => {
            match xs {
                nil => {}
                cons(x, xs0) => { lex_not_prefix(ys0, xs0, o); }
            }
        }
    }
}

// The strict form, read up to e, gives the plain order.
lem lex_s_take_lex(xs: list<u8>, ys: list<u8>, e: i32, o: bool)
    req lex_lt_s(o, take(e, xs), ys) == true &*& 0 <= e &*& e <= length(xs);
    ens lex_lt(o, xs, ys) == true;
{
    let d = lex_s_wit(take(e, xs), ys, o);
    take_take_(xs, d, e);
    lex_at(xs, ys, d, o);
}

// The strict form, read up to e, still holds read up to a later e2.
lem lex_s_take_mono(xs: list<u8>, ys: list<u8>, e: i32, e2: i32, o: bool)
    req lex_lt_s(o, take(e, xs), ys) == true &*& 0 <= e &*& e <= e2 &*& e2 <= length(xs);
    ens lex_lt_s(o, take(e2, xs), ys) == true;
{
    let d = lex_s_wit(take(e, xs), ys, o);
    take_take_(xs, d, e);
    lex_s_take_at(xs, ys, d, e2, o);
}

// ---------------------------------------------------------------------------------------------
// Named range predicates: p(q) for every q in (hi - length(f), hi]. f is fuel: only its length counts.
// ---------------------------------------------------------------------------------------------

fix all_in(p: fix(i32, bool), hi: i32, f: list<u8>) -> bool {
    match f {
        nil => true,
        cons(h, f0) => p(hi) && all_in(p, hi - 1, f0)
    }
}

lem all_in_at(f: list<u8>, p: fix(i32, bool), hi: i32, q: i32)
    req all_in(p, hi, f) == true &*& hi - length(f) < q &*& q <= hi;
    ens p(q) == true;
{
    match f {
        nil => {}
        cons(h, f0) => { if q == hi {} else { all_in_at(f0, p, hi - 1, q); } }
    }
}

// The suffix at q loses to the suffix at a.
fix loses_to(o: bool, T: list<u8>, a: i32, q: i32) -> bool { lex_lt(o, drop(q, T), drop(a, T)) }

// The suffix at q loses to the suffix at a at a difference read before e.
fix strict_to(o: bool, T: list<u8>, a: i32, e: i32, q: i32) -> bool {
    lex_lt_s(o, take(e - q, drop(q, T)), drop(a, T))
}

// ---------------------------------------------------------------------------------------------
// The scan's in-order state (six parts) for maximal_suffix's
// (left, right, offset, period) = (L, R, K, P) over T in the order o. E = R + K is the next place read.
// ---------------------------------------------------------------------------------------------

fix ino(o: bool, T: list<u8>, L: i32, R: i32, K: i32, P: i32) -> bool {
    // 1. the cheap bounds
    0 <= L && L < R && 0 <= K && K < P && P <= R - L && R + K <= length(T) &&
    // 2. period P on the part read, T[L .. R+K)
    take(R + K - L - P, drop(L + P, T)) == take(R + K - L - P, drop(L, T)) &&
    // 3. the partial block after R matches the start
    take(K, drop(R, T)) == take(K, drop(L, T)) &&
    // 4. the last whole block equals the first
    take(P, drop(R - P, T)) == take(P, drop(L, T)) &&
    // 5. the first block, strict: every place in (L, L+P) loses to L at a difference inside it
    all_in((strict_to)(o, T, L, L + P), L + P - 1, take(P - 1, T)) &&
    // 6. every place before L loses to L
    all_in((loses_to)(o, T, L), L - 1, take(L, T))
}

// Classification of a place q in (L, E] against L (derived when needed, not carried): q loses to L
// at a difference read before E, or q ties L up to E and the code at L+K is not above the next one.
fix cls(o: bool, T: list<u8>, L: i32, K: i32, E: i32, q: i32) -> bool {
    lex_lt_s(o, take(E - q, drop(q, T)), drop(L, T)) ||
    take(E - q, drop(q, T)) == take(E - q, drop(L, T)) && !byte_lt(o, nth(L + E - q, T), nth(L + K, T))
}

// Classify, first block: a place inside (L, L+P) loses to L before E.
lem cls_first(T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32, q: i32)
    req ino(o, T, L, R, K, P) == true &*& L < q &*& q < L + P;
    ens cls(o, T, L, K, R + K, q) == true;
{
    all_in_at(take(P - 1, T), (strict_to)(o, T, L, L + P), L + P - 1, q);
    lex_s_take_mono(drop(q, T), drop(L, T), L + P - q, R + K - q, o);
}

// Classify, one period on: L+P ties L up to E, and T[E-P] = T[L+K].
lem cls_period(T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32)
    req ino(o, T, L, R, K, P) == true;
    ens cls(o, T, L, K, R + K, L + P) == true;
{
    eq_nth_(T, R - P, L, P, K);
}

// Classify, shift: q is classified as q - P is (the step-P recursion).
lem cls_shift(T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32, q: i32)
    req ino(o, T, L, R, K, P) == true &*& L + P < q &*& q <= R + K &*& cls(o, T, L, K, R + K, q - P) == true;
    ens cls(o, T, L, K, R + K, q) == true;
{
    let E = R + K;
    let e = E - q;
    let M = E - L - P;
    let j = q - L - P;
    // The window at q equals the window at q - P, for e places (period P on the part read).
    drop_take_(drop(L + P, T), j, M);
    drop_drop_(T, L + P, j);
    drop_take_(drop(L, T), j, M);
    drop_drop_(T, L, j);
    assert take(e, drop(q, T)) == take(e, drop(q - P, T));
    // T[E-P] = T[L+K] (the last whole block equals the first).
    eq_nth_(T, R - P, L, P, K);
    if lex_lt_s(o, take(E - (q - P), drop(q - P, T)), drop(L, T)) {
        assert length(drop(q - P, T)) == length(T) - (q - P);
        assert R + K <= length(T);
        length_take(e + P, drop(q - P, T));
        let d = lex_s_wit(take(e + P, drop(q - P, T)), drop(L, T), o);
        take_take_(drop(q - P, T), d, e + P);
        if d < e {
            take_take_(drop(q, T), d, e);
            take_take_(drop(q - P, T), d, e);
            nth_take(d, e, drop(q, T));
            nth_take(d, e, drop(q - P, T));
            nth_take(d, e + P, drop(q - P, T));
            lex_s_take_at(drop(q, T), drop(L, T), d, e, o);
        } else {
            take_take_(drop(q - P, T), e, d);
            take_take_(drop(L, T), e, d);
            nth_take(e, e + P, drop(q - P, T));
            nth_drop(e, q - P, T);
            nth_drop(e, L, T);
            if d == e {} else {
                eq_nth_(T, q - P, L, d, e);
            }
        }
    } else {
        take_take_(drop(q - P, T), e, e + P);
        take_take_(drop(L, T), e, e + P);
        eq_nth_(T, q - P, L, e + P, e);
    }
}

// Classify, by strong induction on the place: every q in (L, hi] is classified.
lem cls_upto(f: list<u8>, T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32, hi: i32)
    req ino(o, T, L, R, K, P) == true &*& length(f) == hi - L &*& L <= hi &*& hi <= R + K;
    ens all_in((cls)(o, T, L, K, R + K), hi, f) == true;
{
    match f {
        nil => {}
        cons(h, f0) => {
            cls_upto(f0, T, o, L, R, K, P, hi - 1);
            if hi < L + P {
                cls_first(T, o, L, R, K, P, hi);
            } else if hi == L + P {
                cls_period(T, o, L, R, K, P);
            } else {
                all_in_at(f0, (cls)(o, T, L, K, R + K), hi - 1, hi - P);
                cls_shift(T, o, L, R, K, P, hi);
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// The arms of the scan keep the in-order state (arms 2 to 5); the start is in order.
// ---------------------------------------------------------------------------------------------

lem ino_start(T: list<u8>, o: bool)
    req 1 <= length(T);
    ens ino(o, T, 0, 1, 0, 1) == true;
{}

// Arm 4: equal codes, inside the period.
lem ino_arm4(T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32)
    req ino(o, T, L, R, K, P) == true &*& R + K < length(T) &*& nth(R + K, T) == nth(L + K, T) &*& K + 1 < P;
    ens ino(o, T, L, R, K + 1, P) == true;
{
    eq_nth_(T, R - P, L, P, K);
    snoc_eq_(T, L + P, L, R + K - L - P);
    snoc_eq_(T, R, L, K);
}

// Arm 3: equal codes, a whole period done.
lem ino_arm3(T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32)
    req ino(o, T, L, R, K, P) == true &*& R + K < length(T) &*& nth(R + K, T) == nth(L + K, T) &*& K + 1 == P;
    ens ino(o, T, L, R + P, 0, P) == true;
{
    eq_nth_(T, R - P, L, P, K);
    snoc_eq_(T, L + P, L, R + K - L - P);
    snoc_eq_(T, R, L, K);
}

// Arm 2, per place: from its class, q loses to L before E + 1.
lem arm2_strict(f: list<u8>, T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32, hi: i32)
    req ino(o, T, L, R, K, P) == true &*& R + K < length(T) &*& byte_lt(o, nth(R + K, T), nth(L + K, T)) == true &*&
        all_in((cls)(o, T, L, K, R + K), R + K, take(R + K - L, T)) == true &*&
        length(f) == hi - L &*& L <= hi &*& hi <= R + K;
    ens all_in((strict_to)(o, T, L, R + K + 1), hi, f) == true;
{
    match f {
        nil => {}
        cons(h, f0) => {
            arm2_strict(f0, T, o, L, R, K, P, hi - 1);
            all_in_at(take(R + K - L, T), (cls)(o, T, L, K, R + K), R + K, hi);
            if lex_lt_s(o, take(R + K - hi, drop(hi, T)), drop(L, T)) {
                lex_s_take_mono(drop(hi, T), drop(L, T), R + K - hi, R + K + 1 - hi, o);
            } else {
                nth_drop(R + K - hi, hi, T);
                nth_drop(R + K - hi, L, T);
                lex_s_take_at(drop(hi, T), drop(L, T), R + K - hi, R + K + 1 - hi, o);
            }
        }
    }
}

// Arm 2: the read code is below; the whole prefix read becomes the new period.
lem ino_arm2(T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32)
    req ino(o, T, L, R, K, P) == true &*& R + K < length(T) &*& byte_lt(o, nth(R + K, T), nth(L + K, T)) == true;
    ens ino(o, T, L, R + K + 1, 0, R + K + 1 - L) == true;
{
    cls_upto(take(R + K - L, T), T, o, L, R, K, P, R + K);
    arm2_strict(take(R + K - L, T), T, o, L, R, K, P, R + K);
}

// Arm 5 helper: L loses to R (they agree for K places, then R's code is above).
lem arm5_LR(T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32)
    req ino(o, T, L, R, K, P) == true &*& R + K < length(T) &*& byte_lt(o, nth(L + K, T), nth(R + K, T)) == true;
    ens lex_lt(o, drop(L, T), drop(R, T)) == true;
{
    nth_drop(K, L, T);
    nth_drop(K, R, T);
    lex_at(drop(L, T), drop(R, T), K, o);
}

// Arm 5, per place: every q in [0, hi] loses to R.
lem arm5_lose(f: list<u8>, T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32, hi: i32)
    req ino(o, T, L, R, K, P) == true &*& R + K < length(T) &*& byte_lt(o, nth(L + K, T), nth(R + K, T)) == true &*&
        all_in((cls)(o, T, L, K, R + K), R + K, take(R + K - L, T)) == true &*&
        length(f) == hi + 1 &*& -1 <= hi &*& hi < R;
    ens all_in((loses_to)(o, T, R), hi, f) == true;
{
    match f {
        nil => {}
        cons(h, f0) => {
            arm5_lose(f0, T, o, L, R, K, P, hi - 1);
            arm5_LR(T, o, L, R, K, P);
            if hi < L {
                all_in_at(take(L, T), (loses_to)(o, T, L), L - 1, hi);
                lex_trans(drop(hi, T), drop(L, T), drop(R, T), o);
            } else if hi == L {
            } else {
                all_in_at(take(R + K - L, T), (cls)(o, T, L, K, R + K), R + K, hi);
                if lex_lt_s(o, take(R + K - hi, drop(hi, T)), drop(L, T)) {
                    lex_s_take_lex(drop(hi, T), drop(L, T), R + K - hi, o);
                    lex_trans(drop(hi, T), drop(L, T), drop(R, T), o);
                } else {
                    take_take_(drop(hi, T), K, R + K - hi);
                    take_take_(drop(L, T), K, R + K - hi);
                    eq_nth_(T, hi, L, R + K - hi, K);
                    nth_drop(K, hi, T);
                    nth_drop(K, R, T);
                    lex_at(drop(hi, T), drop(R, T), K, o);
                }
            }
        }
    }
}

// Arm 5: the read code is above; start over at R.
lem ino_arm5(T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32)
    req ino(o, T, L, R, K, P) == true &*& R + K < length(T) &*& byte_lt(o, nth(L + K, T), nth(R + K, T)) == true;
    ens ino(o, T, R, R + 1, 0, 1) == true;
{
    cls_upto(take(R + K - L, T), T, o, L, R, K, P, R + K);
    arm5_lose(take(R, T), T, o, L, R, K, P, R - 1);
}

// The stop: all read; the suffix at L has period P and beats every earlier place.
lem ino_stop(T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32)
    req ino(o, T, L, R, K, P) == true &*& length(T) <= R + K;
    ens is_period(drop(L, T), P) == true &*& all_in((loses_to)(o, T, L), L - 1, take(L, T)) == true;
{
    drop_drop_(T, L, P);
    take_full_(drop(L + P, T), R + K - L - P);
}

// ---------------------------------------------------------------------------------------------
// From the scan's facts to OWED.
// ---------------------------------------------------------------------------------------------

// The short lemma: if T has period p and the suffix at l beats every earlier suffix, then l < p.
// (Else the suffix at l is a prefix of the suffix at l - p, so it cannot beat it.)
lem short_lemma(T: list<u8>, o: bool, l: i32, p: i32)
    req is_period(T, p) == true &*& 1 <= p &*& p <= length(T) &*& 0 <= l &*& l <= length(T) &*&
        all_in((loses_to)(o, T, l), l - 1, take(l, T)) == true;
    ens l < p;
{
    if p <= l {
        all_in_at(take(l, T), (loses_to)(o, T, l), l - 1, l - p);
        drop_take_(T, l - p, length(T) - p);
        drop_drop_(T, p, l - p);
        lex_not_prefix(drop(l, T), drop(l - p, T), o);
    }
}

// The scan's period P is the least one: no period p of T is below it. (Below P, the place L+p would lose to L at a difference inside the
// first block, but period p makes the two windows equal.) So the `debug_assert!` in `reverse_maximal_suffix` holds.
lem period_least(T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32, p: i32)
    req ino(o, T, L, R, K, P) == true &*& is_period(T, p) == true &*& 1 <= p &*& p <= length(T);
    ens P <= p;
{
    if p < P {
        length_take(P - 1, T);
        all_in_at(take(P - 1, T), (strict_to)(o, T, L, L + P), L + P - 1, L + p);
        length_drop(L + p, T);
        let d = lex_s_wit(take(P - p, drop(L + p, T)), drop(L, T), o);
        length_take(P - p, drop(L + p, T));
        nth_take(d, P - p, drop(L + p, T));
        nth_drop(d, L + p, T);
        nth_drop(d, L, T);
        nth_take(L + d, length(T) - p, T);
        nth_drop(L + d, p, T);
    }
}

// new's `==` check plus the period of the suffix give the period of the whole needle.
lem period_glue(T: list<u8>, c: i32, p: i32)
    req 0 <= c &*& 1 <= p &*& c + p <= length(T) &*& is_period(drop(c, T), p) == true &*&
        take(c, T) == take(c, drop(p, T));
    ens is_period(T, p) == true;
{
    take_split_(T, c, length(T) - p - c);
    drop_drop_(T, p, c);
    drop_drop_(T, c, p);
    append_take_drop_n(drop(p, T), c);
}

lem period_reverse(T: list<u8>, p: i32)
    req is_period(T, p) == true &*& 0 <= p &*& p <= length(T);
    ens is_period(reverse(T), p) == true;
{
    length_reverse_(T);
    take_reverse_(T, length(T) - p);
    drop_reverse_(T, p);
}

// ---------------------------------------------------------------------------------------------
// The invariant C on StrSearcher: its type invariant, as the struct's `own` predicate.
// ---------------------------------------------------------------------------------------------

// The bytes of a shared `&str`, named (str_share hides them under `exists`), with their length.
pred str_bytes(k: lifetime_t, l: *str, bs: list<u8>) =
    [_]frac_borrow(k, mk_array(l as *u8, l.len(), bs)) &*& is_valid_utf8(bs) == true &*& length(bs) == l.len();

lem str_share_to_bytes(k: lifetime_t, t: thread_id_t, l: *str, q: real)
    nonghost_callers_only
    req [_]str_share(k, t, l) &*& [q]lifetime_token(k);
    ens [_]str_bytes(k, l, ?bs) &*& [q]lifetime_token(k);
{
    open str_share(k, t, l);
    assert [_]exists::<list<u8>>(?bs);
    let qp = open_frac_borrow(k, mk_array(l as *u8, l.len(), bs), q);
    open [qp]mk_array::<u8>(l as *u8, l.len(), bs)();
    close [qp]mk_array::<u8>(l as *u8, l.len(), bs)();
    close_frac_borrow(qp, mk_array(l as *u8, l.len(), bs));
    close str_bytes(k, l, bs);
    leak str_bytes(k, l, bs);
}

pred str_bytes_token(k: lifetime_t, l: *str, bs: list<u8>, qp: real, q: real) =
    close_frac_borrow_token(qp, mk_array(l as *u8, l.len(), bs), q, k) &*&
    if l.len() <= 0 { [qp](l as *u8)[..l.len()] |-> bs } else { true };

lem open_str_bytes(k: lifetime_t, l: *str, bs: list<u8>, q: real) -> real
    nonghost_callers_only
    req [_]str_bytes(k, l, bs) &*& [q]lifetime_token(k);
    ens [result]bytes(l as *u8, l.len(), bs) &*& str_bytes_token(k, l, bs, result, q);
{
    open str_bytes(k, l, bs);
    let qp = open_frac_borrow(k, mk_array(l as *u8, l.len(), bs), q);
    open [qp]mk_array::<u8>(l as *u8, l.len(), bs)();
    match bs { nil => {} cons(b0, bs0) => {} }
    close [qp]bytes(l as *u8, l.len(), bs);
    close str_bytes_token(k, l, bs, qp, q);
    return qp;
}

lem close_str_bytes(k: lifetime_t, l: *str, bs: list<u8>)
    nonghost_callers_only
    req [?qp]bytes(l as *u8, l.len(), bs) &*& str_bytes_token(k, l, bs, qp, ?q);
    ens [q]lifetime_token(k);
{
    open str_bytes_token(k, l, bs, qp, q);
    open [qp]bytes(l as *u8, l.len(), bs);
    close [qp]mk_array::<u8>(l as *u8, l.len(), bs)();
    close_frac_borrow(qp, mk_array(l as *u8, l.len(), bs));
}

// The bytes of a shared `&str` as a plain array chunk (also when empty), and back.
lem open_str_arr(k: lifetime_t, l: *str, bs: list<u8>, q: real) -> real
    nonghost_callers_only
    req [_]str_bytes(k, l, bs) &*& [q]lifetime_token(k);
    ens [result](l as *u8)[..l.len()] |-> bs &*& close_frac_borrow_token(result, mk_array(l as *u8, l.len(), bs), q, k) &*&
        is_valid_utf8(bs) == true &*& length(bs) == l.len();
{
    open str_bytes(k, l, bs);
    let qp = open_frac_borrow(k, mk_array(l as *u8, l.len(), bs), q);
    open [qp]mk_array::<u8>(l as *u8, l.len(), bs)();
    return qp;
}

lem close_str_arr(k: lifetime_t, l: *str, bs: list<u8>)
    nonghost_callers_only
    req [?qp](l as *u8)[..l.len()] |-> bs &*& close_frac_borrow_token(qp, mk_array(l as *u8, l.len(), bs), ?q, k);
    ens [q]lifetime_token(k);
{
    close [qp]mk_array::<u8>(l as *u8, l.len(), bs)();
    close_frac_borrow(qp, mk_array(l as *u8, l.len(), bs));
}

lem str_bytes_facts(k: lifetime_t, l: *str, bs: list<u8>)
    req [_]str_bytes(k, l, bs);
    ens [_]str_bytes(k, l, bs) &*& is_valid_utf8(bs) == true &*& length(bs) == l.len();
{
    open [?q]str_bytes(k, l, bs);
    close [q]str_bytes(k, l, bs);
}

// A valid UTF-8 string of one byte is that byte, and it is ASCII.
lem utf8_single_byte(nb: list<u8>)
    req is_valid_utf8(nb) == true &*& length(nb) == 1;
    ens nb == cons(nth(0, nb), nil) &*& nth(0, nb) <= 0x7F;
{
    match nb {
        nil => {}
        cons(b0, rest) => { match rest { nil => {} cons(b1, rest1) => {} } }
    }
}

lem str_bytes_mono(k: lifetime_t, k1: lifetime_t, l: *str, bs: list<u8>)
    req [_]str_bytes(k, l, bs) &*& lifetime_inclusion(k1, k) == true;
    ens [_]str_bytes(k1, l, bs);
{
    open str_bytes(k, l, bs);
    frac_borrow_mono(k, k1, mk_array(l as *u8, l.len(), bs));
    close str_bytes(k1, l, bs);
    leak str_bytes(k1, l, bs);
}

// The promise of `Searcher` and `ReverseSearcher` is stated with `<Self>.hay(s)`, the predicate
// "these are the bytes of s's haystack".
type_pred_decl <Self>.hay : fix(Self, pred(list<u8>));

// `[_](<Self>.may_panic)(s)()`: a search step of the searcher s may panic. Each implementation says when that is; the steps do not change it.
type_pred_decl <Self>.may_panic : fix(Self, pred());

pred_ctor Hay(k: lifetime_t, h: *str)(hb: list<u8>) = [_]str_bytes(k, h, hb);

// Safety property 2 for one search step: both
// ends are char boundaries of the haystack, in order.
fix step_ok(r: SearchStep, hb: list<u8>) -> bool {
    match r {
        SearchStep::Match(a, b) => 0 <= a && a <= b && b <= length(hb) && is_char_boundary(hb, a) && is_char_boundary(hb, b),
        SearchStep::Reject(a, b) => 0 <= a && a <= b && b <= length(hb) && is_char_boundary(hb, a) && is_char_boundary(hb, b),
        SearchStep::Done => true
    }
}

// A pair of integers owns nothing, so neither does an optional one.
lem close_match_own(t: thread_id_t, r: std::option::Option<(usize, usize)>)
    req true;
    ens <std::option::Option<(usize, usize)>>.own(t, r);
{
    match r {
        Option::None => {}
        Option::Some(p) => { close_tuple_2_usize_own(t, p); }
    }
    close <std::option::Option<(usize, usize)>>.own(t, r);
}

// The ghost declarations that name this module's types (C itself) follow `struct TwoWaySearcher`
// below: inside a module, VeriFast resolves a local type in ghost code only after its declaration.

@*/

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
    fn new(haystack: &'a str, needle: &'b str) -> StrSearcher<'a, 'b>
    /*@
    req thread_token(?t) &*& [_]str_bytes('a, haystack, ?hb) &*& [_]str_bytes('b, needle, ?nb) &*&
        [?f]bytes(needle as *u8, needle.len(), nb);
    @*/
    /*@
    ens thread_token(t) &*& [f]bytes(needle as *u8, needle.len(), nb) &*&
        result.haystack == haystack &*& result.needle == needle &*& searcher_ok(result.searcher, hb, nb) == true;
    @*/
    // Only for a needle of two or more bytes can a panic not be excluded (see `TwoWaySearcher::new`, whose clause this repeats).
    // Then no searcher was made, and the caller has the needle's bytes back (`needle_back`).
    /*@
    on_unwind_ens thread_token(t) &*& 2 <= needle.len() &*&
        [?h]std::slice::elems_or_empty::<u8>(needle as *u8, needle.len(), nb) &*&
        if h == f/3 {
            [f*2/3]bytes(needle as *u8, needle.len(), nb)
        } else {
            h == f*2/3 &*& [f/3](needle as *u8)[..?k] |-> ?b1 &*& 0 <= k &*& k <= needle.len() &*&
            [f/3](needle as *u8 + k)[..needle.len() - k] |-> ?b2 &*& nb == append(b1, b2)
        };
    @*/
    /*@
    safety_proof {
        assert [?qa]lifetime_token('a) &*& [?qb]lifetime_token('b);
        str_share_to_bytes('a, _t, haystack, qa);
        str_share_to_bytes('b, _t, needle, qb);
        assert [_]str_bytes('a, haystack, ?hb0) &*& [_]str_bytes('b, needle, ?nb0);
        let qp = open_str_bytes('b, needle, nb0, qb);
        let outcome = call();
        match outcome {
            returning(r) => {
                close_str_bytes('b, needle, nb0);
                // C established: the generated spec's `<StrSearcher<'a, 'b>>.own(_t, result)`.
                close <StrSearcher<'a, 'b>>.own(_t, r);
            }
            unwinding => {
                needle_back(needle as *u8, needle.len(), qp, nb0);
                close_str_bytes('b, needle, nb0);
            }
        }
    }
    @*/
    {
        //@ let n = needle.len();
        //@ str_bytes_facts('b, needle, nb);
        //@ if 0 < n { open [f]bytes(needle as *u8, n, nb); }
        if needle.is_empty() {
            /*@
            if 0 < n { close [f]bytes(needle as *u8, n, nb); }
            @*/
            //@ str_bytes_facts('a, haystack, hb);
            //@ str_bytes_facts('b, needle, nb);
            //@ match nb { nil => {} cons(b0, nb0) => {} }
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
            //@ close [f]bytes(needle as *u8, n, nb);
            //@ str_bytes_facts('a, haystack, hb);
            //@ str_bytes_facts('b, needle, nb);
            //@ utf8_single_byte(nb);
            StrSearcher {
                haystack,
                needle,
                searcher: StrSearcherImpl::Byte(ByteNeedle { b, position: 0, end: haystack.len() }),
            }
        } else {
            //@ close [f]bytes(needle as *u8, n, nb);
            //@ str_bytes_facts('a, haystack, hb);
            //@ str_bytes_facts('b, needle, nb);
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
    fn next(&mut self) -> SearchStep
    /*@
    req thread_token(currentThread) &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*&
        <StrSearcher<'a, 'b>>.own(currentThread, s0);
    @*/
    /*@
    ens thread_token(currentThread) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*&
        <StrSearcher<'a, 'b>>.own(currentThread, s1) &*& <SearchStep>.own(currentThread, result) &*&
        s1.haystack == s0.haystack &*& s1.needle == s0.needle &*&
        [_]Hay('a, s0.haystack)(?hb) &*& step_ok(result, hb) == true;
    @*/
    //@ on_unwind_ens false;
    {
        //@ let t = currentThread;
        // 'b, the needle's lifetime, is alive during the call: VeriFast includes the function's own lifetime in it.
        //@ let qb = lifetime_token_trade(func_lft, 1/2, 'b);
        //@ open <StrSearcher<'a, 'b>>.own(t, s0);
        //@ assert [_]str_bytes('a, s0.haystack, ?hb) &*& [_]str_bytes('b, s0.needle, ?nb);
        //@ str_bytes_facts('a, s0.haystack, hb);
        //@ str_bytes_facts('b, s0.needle, nb);
        //@ open_points_to(self);
        //@ open_enum_variant(&(*self).searcher);
        match self.searcher {
            StrSearcherImpl::Empty(ref mut searcher) => {
                //@ open_points_to(searcher);
                if searcher.is_finished {
                    //@ close_points_to(searcher);
                    //@ close_enum_variant(&(*self).searcher);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?s1;
                    //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                    //@ close SearchStep_own(t, SearchStep::Done);
                    return SearchStep::Done;
                }
                // empty needle rejects every char and matches every empty string between them
                let is_match = searcher.is_match_fw;
                searcher.is_match_fw = !searcher.is_match_fw;
                let pos = searcher.position;
                //@ let qp = open_str_arr('a, s0.haystack, hb, qa);
                //@ utf8_drop_boundary(hb, pos);
                //@ length_drop(pos, hb);
                match self.haystack[pos..].chars().next() {
                    _ if is_match => SearchStep::Match(pos, pos),
                    None => {
                        searcher.is_finished = true;
                        SearchStep::Done
                    }
                    Some(ch) => {
                        //@ drop_n_plus_one(pos, hb);
                        //@ utf8_next_char_boundary(hb, pos);
                        searcher.position += ch.len_utf8();
                        SearchStep::Reject(pos, searcher.position)
                    }
                }
                //@ { array_join_n(s0.haystack as *u8, pos, s0.haystack.len() - pos); append_take_drop_n(hb, pos); }
                //@ close_str_arr('a, s0.haystack, hb);
                //@ assert (*searcher).is_finished |-> ?fin &*& (*searcher).position |-> ?pos1;
                //@ close_points_to(searcher);
                //@ close_enum_variant(&(*self).searcher);
                //@ close_points_to(self);
                //@ assert *self |-> ?s1;
                //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                //@ if is_match { close SearchStep_own(t, SearchStep::Match(pos, pos)); } else if fin { close SearchStep_own(t, SearchStep::Done); } else { close SearchStep_own(t, SearchStep::Reject(pos, pos1)); }
            }
            StrSearcherImpl::Byte(ref mut searcher) => {
                let bytes = self.haystack.as_bytes();
                //@ open_points_to(searcher_1);
                let pos = searcher.position;
                if pos >= bytes.len() {
                    //@ close_points_to(searcher_1);
                    //@ close_enum_variant(&(*self).searcher);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?s1;
                    //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                    //@ close SearchStep_own(t, SearchStep::Done);
                    return SearchStep::Done;
                }
                //@ let qp = open_str_arr('a, s0.haystack, hb, qa);
                //@ close [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                //@ bytes_open_at(s0.haystack as *u8, s0.haystack.len(), pos_1);
                if bytes[pos] == searcher.b {
                    //@ bytes_close_at(s0.haystack as *u8, s0.haystack.len(), pos_1, hb);
                    //@ open [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                    //@ utf8_ascii_next_boundary(hb, pos_1);
                    //@ close_str_arr('a, s0.haystack, hb);
                    searcher.position = pos + 1;
                    //@ close_points_to(searcher_1);
                    //@ close_enum_variant(&(*self).searcher);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?s1;
                    //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                    //@ close SearchStep_own(t, SearchStep::Match(pos_1, pos_1 + 1));
                    SearchStep::Match(pos, pos + 1)
                } else {
                    //@ bytes_close_at(s0.haystack as *u8, s0.haystack.len(), pos_1, hb);
                    //@ open [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                    // `pos` is always on a char boundary, so this rejects
                    // exactly the char starting at `pos`.
                    let end = self.haystack.ceil_char_boundary(pos + 1);
                    //@ close_str_arr('a, s0.haystack, hb);
                    searcher.position = end;
                    //@ close_points_to(searcher_1);
                    //@ close_enum_variant(&(*self).searcher);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?s1;
                    //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                    //@ close SearchStep_own(t, SearchStep::Reject(pos_1, end));
                    SearchStep::Reject(pos, end)
                }
            }
            StrSearcherImpl::TwoWay(ref mut searcher) => {
                //@ open_points_to(searcher_2);
                // TwoWaySearcher produces valid *Match* indices that split at char boundaries
                // as long as it does correct matching and that haystack and needle are
                // valid UTF-8
                // *Rejects* from the algorithm can fall on any indices, but we will walk them
                // manually to the next character boundary, so that they are utf-8 safe.
                if searcher.position == self.haystack.len() {
                    //@ close_points_to(searcher_2);
                    //@ close_enum_variant(&(*self).searcher);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?s1;
                    //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                    //@ close SearchStep_own(t, SearchStep::Done);
                    return SearchStep::Done;
                }
                let is_long = searcher.memory == usize::MAX;
                //@ match s0.searcher { StrSearcherImpl::TwoWay(tw0) => { two_way_ok_fwd(tw0, hb, nb); } StrSearcherImpl::Empty(e0) => {} StrSearcherImpl::Byte(b0) => {} }
                //@ let qp = open_str_arr('a, s0.haystack, hb, qa);
                //@ let qn = open_str_arr('b, s0.needle, nb, qb);
                //@ close [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                //@ close [qn]bytes(s0.needle as *u8, s0.needle.len(), nb);
                // Proof addition: `TwoWaySearcher::next` is `unsafe fn` in the
                // verified copy; this method carries its contract (C). Only lines are added here.
                unsafe {
                match searcher.next::<RejectAndMatch>(
                    self.haystack.as_bytes(),
                    self.needle.as_bytes(),
                    is_long,
                ) {
                    SearchStep::Reject(a, b) => {
                        //@ open [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                        //@ assert (*searcher_2).memory |-> ?m1 &*& [_](<SearchStep>.tw_view)(?r0, ?v0);
                        //@ open [_]step_view(r0, v0);
                        //@ if !is_long && 0 < m1 && b + s0.needle.len() <= s0.haystack.len() { tw_prefix_boundary(hb, nb, b, m1); }
                        // skip to next char boundary
                        let b = self.haystack.ceil_char_boundary(b);
                        searcher.position = cmp::max(b, searcher.position);
                        //@ close [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                        //@ leak SearchStep_own(t, _);
                        //@ close SearchStep_own(t, SearchStep::Reject(a, b_1));
                        SearchStep::Reject(a, b)
                    }
                    otherwise => otherwise,
                }
                }
                //@ { assert [_](<SearchStep>.tw_view)(?r, ?v); match v { tw_match(ma, mb) => { open [_]step_view(r, v); utf8_match_boundaries(hb, nb, ma); } tw_reject(ra, rb) => { open [_]step_view(r, v); } } open [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb); open [qn]bytes(s0.needle as *u8, s0.needle.len(), nb); close_str_arr('a, s0.haystack, hb); close_str_arr('b, s0.needle, nb); close_points_to(searcher_2); close_enum_variant(&(*self).searcher); close_points_to(self); assert *self |-> ?s1; { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); } }
            }
        }
    }

    #[inline]
    fn next_match(&mut self) -> Option<(usize, usize)>
    /*@
    req thread_token(currentThread) &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*&
        <StrSearcher<'a, 'b>>.own(currentThread, s0);
    @*/
    /*@
    ens thread_token(currentThread) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*&
        <StrSearcher<'a, 'b>>.own(currentThread, s1) &*& <std::option::Option<(usize, usize)>>.own(currentThread, result) &*&
        s1.haystack == s0.haystack &*& s1.needle == s0.needle &*&
        [_]Hay('a, s0.haystack)(?hb) &*&
        match result {
            Option::None => true,
            Option::Some(p) => p.0 <= p.1 &*& p.1 <= length(hb) &*& is_char_boundary(hb, p.0) == true &*& is_char_boundary(hb, p.1) == true
        };
    @*/
    //@ on_unwind_ens false;
    {
        //@ let t = currentThread;
        // 'b, the needle's lifetime, is alive during the call: VeriFast includes the function's own lifetime in it.
        //@ let qb = lifetime_token_trade(func_lft, 1/2, 'b);
        //@ open_points_to(self);
        // There is no ghost position between `=>` and `loop` in the Empty arm, so the enum is split here only for
        // the arms that borrow a variant's field; the Empty arm enters its loop with the enum whole and C closed.
        //@ match s0.searcher { StrSearcherImpl::Empty(e0) => {} StrSearcherImpl::Byte(b0) => { open_enum_variant(&(*self).searcher); } StrSearcherImpl::TwoWay(tw0) => { open_enum_variant(&(*self).searcher); } }
        match self.searcher {
            StrSearcherImpl::Empty(..) => loop {
                /*@
                inv thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b) &*& close_lifetime_trade_token(qb, 'b, 1/2, func_lft) &*&
                    (*self).haystack |-> s0.haystack &*& (*self).needle |-> s0.needle &*& (*self).searcher |-> ?si &*&
                    struct_StrSearcher_padding(self) &*&
                    <StrSearcher<'a, 'b>>.own(t, StrSearcher::<'a, 'b> { haystack: s0.haystack, needle: s0.needle, searcher: si });
                @*/
                //@ close_points_to(self);
                match self.next() {
                    SearchStep::Match(a, b) => return Some((a, b))/*@ { lifetime_token_trade_back(qb, 'b); leak SearchStep_own(t, _); close_match_own(t, std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: a, 1: b })); } @*/,
                    SearchStep::Done => return None/*@ { lifetime_token_trade_back(qb, 'b); leak SearchStep_own(t, _); close_match_own(t, std::option::Option::None); } @*/,
                    SearchStep::Reject(..) => {}
                }
                //@ leak SearchStep_own(t, _);
                //@ open_points_to(self);
            },
            StrSearcherImpl::Byte(ref mut searcher) => {
                //@ open <StrSearcher<'a, 'b>>.own(t, s0);
                //@ assert [_]str_bytes('a, s0.haystack, ?hb) &*& [_]str_bytes('b, s0.needle, ?nb);
                //@ str_bytes_facts('a, s0.haystack, hb);
                //@ str_bytes_facts('b, s0.needle, nb);
                let bytes = self.haystack.as_bytes();
                //@ open_points_to(searcher);
                if searcher.position >= bytes.len() {
                    //@ close_points_to(searcher);
                    //@ close_enum_variant(&(*self).searcher);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?s1;
                    //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                    //@ close_match_own(t, std::option::Option::None);
                    return None;
                }
                //@ assert (*searcher).position |-> ?p0;
                //@ let qp = open_str_arr('a, s0.haystack, hb, qa);
                match memchr::memchr(searcher.b, &bytes[searcher.position..]) {
                    Some(i) => {
                        //@ produce_limits(i);
                        //@ nth_drop(i, p0, hb);
                        //@ utf8_ascii_next_boundary(hb, p0 + i);
                        //@ { array_join_n(s0.haystack as *u8, p0, s0.haystack.len() - p0); append_take_drop_n(hb, p0); }
                        //@ close_str_arr('a, s0.haystack, hb);
                        let pos = searcher.position + i;
                        searcher.position = pos + 1;
                        //@ close_points_to(searcher);
                        //@ close_enum_variant(&(*self).searcher);
                        //@ close_points_to(self);
                        //@ assert *self |-> ?s1;
                        //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                        //@ close_match_own(t, std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: pos, 1: pos + 1 }));
                        Some((pos, pos + 1))
                    }
                    None => {
                        //@ { array_join_n(s0.haystack as *u8, p0, s0.haystack.len() - p0); append_take_drop_n(hb, p0); }
                        //@ close_str_arr('a, s0.haystack, hb);
                        searcher.position = bytes.len();
                        //@ close_points_to(searcher);
                        //@ close_enum_variant(&(*self).searcher);
                        //@ close_points_to(self);
                        //@ assert *self |-> ?s1;
                        //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                        //@ close_match_own(t, std::option::Option::None);
                        None
                    }
                }
            }
            StrSearcherImpl::TwoWay(ref mut searcher) => {
                //@ open <StrSearcher<'a, 'b>>.own(t, s0);
                //@ assert [_]str_bytes('a, s0.haystack, ?hb) &*& [_]str_bytes('b, s0.needle, ?nb);
                //@ str_bytes_facts('a, s0.haystack, hb);
                //@ str_bytes_facts('b, s0.needle, nb);
                //@ open_points_to(searcher_1);
                let is_long = searcher.memory == usize::MAX;
                //@ match s0.searcher { StrSearcherImpl::TwoWay(tw0) => { two_way_ok_fwd(tw0, hb, nb); } StrSearcherImpl::Empty(e0) => {} StrSearcherImpl::Byte(b0) => {} }
                //@ let qp = open_str_arr('a, s0.haystack, hb, qa);
                //@ let qn = open_str_arr('b, s0.needle, nb, qb);
                //@ close [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                //@ close [qn]bytes(s0.needle as *u8, s0.needle.len(), nb);
                // write out `true` and `false` cases to encourage the compiler
                // to specialize the two cases separately.
                // Proof addition: see `next` above. Only lines are added here.
                unsafe {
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
                //@ { assert [_](<std::option::Option<(usize, usize)>>.tw_view)(?r, ?v); open [_]opt_view(r, v); match v { tw_match(ma, mb) => { utf8_match_boundaries(hb, nb, ma); } tw_reject(ra, rb) => { if rb != s0.haystack.len() { open [_]mo_early(true); } } } open [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb); open [qn]bytes(s0.needle as *u8, s0.needle.len(), nb); close_str_arr('a, s0.haystack, hb); close_str_arr('b, s0.needle, nb); close_points_to(searcher_1); close_enum_variant(&(*self).searcher); close_points_to(self); assert *self |-> ?s1; { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); } }
            }
        }
    }
}

unsafe impl<'a, 'b> ReverseSearcher<'a> for StrSearcher<'a, 'b> {
    #[inline]
    fn next_back(&mut self) -> SearchStep
    /*@
    req thread_token(currentThread) &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*&
        <StrSearcher<'a, 'b>>.own(currentThread, s0);
    @*/
    /*@
    ens thread_token(currentThread) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*&
        <StrSearcher<'a, 'b>>.own(currentThread, s1) &*& <SearchStep>.own(currentThread, result) &*&
        s1.haystack == s0.haystack &*& s1.needle == s0.needle &*&
        [_]Hay('a, s0.haystack)(?hb) &*& step_ok(result, hb) == true;
    @*/
    //@ on_unwind_ens false;
    {
        //@ let t = currentThread;
        // 'b, the needle's lifetime, is alive during the call: VeriFast includes the function's own lifetime in it.
        //@ let qb = lifetime_token_trade(func_lft, 1/2, 'b);
        //@ open <StrSearcher<'a, 'b>>.own(t, s0);
        //@ assert [_]str_bytes('a, s0.haystack, ?hb) &*& [_]str_bytes('b, s0.needle, ?nb);
        //@ str_bytes_facts('a, s0.haystack, hb);
        //@ str_bytes_facts('b, s0.needle, nb);
        //@ open_points_to(self);
        //@ open_enum_variant(&(*self).searcher);
        match self.searcher {
            StrSearcherImpl::Empty(ref mut searcher) => {
                //@ open_points_to(searcher);
                if searcher.is_finished {
                    //@ close_points_to(searcher);
                    //@ close_enum_variant(&(*self).searcher);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?s1;
                    //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                    //@ close SearchStep_own(t, SearchStep::Done);
                    return SearchStep::Done;
                }
                let is_match = searcher.is_match_bw;
                searcher.is_match_bw = !searcher.is_match_bw;
                let end = searcher.end;
                //@ let qp = open_str_arr('a, s0.haystack, hb, qa);
                //@ utf8_take_boundary(hb, end);
                match self.haystack[..end].chars().next_back() {
                    _ if is_match => SearchStep::Match(end, end),
                    None => {
                        searcher.is_finished = true;
                        SearchStep::Done
                    }
                    Some(ch) => {
                        searcher.end -= ch.len_utf8();
                        //@ take_take_u8(end - char_len_utf8(ch), end, hb);
                        //@ utf8_valid_prefix_boundary(hb, end - char_len_utf8(ch));
                        SearchStep::Reject(searcher.end, end)
                    }
                }
                //@ { array_join_n(s0.haystack as *u8, end, s0.haystack.len() - end); append_take_drop_n(hb, end); close_str_arr('a, s0.haystack, hb); assert (*searcher).is_finished |-> ?fin &*& (*searcher).end |-> ?end1; close_points_to(searcher); close_enum_variant(&(*self).searcher); close_points_to(self); assert *self |-> ?s1; { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); } if is_match { close SearchStep_own(t, SearchStep::Match(end, end)); } else if fin { close SearchStep_own(t, SearchStep::Done); } else { close SearchStep_own(t, SearchStep::Reject(end1, end)); } }
            }
            StrSearcherImpl::Byte(ref mut searcher) => {
                //@ open_points_to(searcher_1);
                let end = searcher.end;
                if end == 0 {
                    //@ close_points_to(searcher_1);
                    //@ close_enum_variant(&(*self).searcher);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?s1;
                    //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                    //@ close SearchStep_own(t, SearchStep::Done);
                    return SearchStep::Done;
                }
                let bytes = self.haystack.as_bytes();
                //@ let qp = open_str_arr('a, s0.haystack, hb, qa);
                //@ close [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                //@ bytes_open_at(s0.haystack as *u8, s0.haystack.len(), end_1 - 1);
                if bytes[end - 1] == searcher.b {
                    //@ bytes_close_at(s0.haystack as *u8, s0.haystack.len(), end_1 - 1, hb);
                    //@ open [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                    //@ close_str_arr('a, s0.haystack, hb);
                    searcher.end = end - 1;
                    //@ close_points_to(searcher_1);
                    //@ close_enum_variant(&(*self).searcher);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?s1;
                    //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                    //@ close SearchStep_own(t, SearchStep::Match(end_1 - 1, end_1));
                    SearchStep::Match(end - 1, end)
                } else {
                    //@ bytes_close_at(s0.haystack as *u8, s0.haystack.len(), end_1 - 1, hb);
                    //@ open [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                    let start = self.haystack.floor_char_boundary(end - 1);
                    //@ close_str_arr('a, s0.haystack, hb);
                    searcher.end = start;
                    //@ close_points_to(searcher_1);
                    //@ close_enum_variant(&(*self).searcher);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?s1;
                    //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                    //@ close SearchStep_own(t, SearchStep::Reject(start, end_1));
                    SearchStep::Reject(start, end)
                }
            }
            StrSearcherImpl::TwoWay(ref mut searcher) => {
                //@ open_points_to(searcher_2);
                if searcher.end == 0 {
                    //@ close_points_to(searcher_2);
                    //@ close_enum_variant(&(*self).searcher);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?s1;
                    //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                    //@ close SearchStep_own(t, SearchStep::Done);
                    return SearchStep::Done;
                }
                let is_long = searcher.memory == usize::MAX;
                //@ match s0.searcher { StrSearcherImpl::TwoWay(tw0) => { two_way_ok_bwd(tw0, hb, nb); } StrSearcherImpl::Empty(e0) => {} StrSearcherImpl::Byte(b0) => {} }
                //@ assert (*searcher_2).end |-> ?e0;
                //@ let qp = open_str_arr('a, s0.haystack, hb, qa);
                //@ let qn = open_str_arr('b, s0.needle, nb, qb);
                //@ close [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                //@ close [qn]bytes(s0.needle as *u8, s0.needle.len(), nb);
                // Proof addition: `TwoWaySearcher::next_back` is `unsafe fn` in the
                // verified copy; this method carries its contract (C). Only lines are added here.
                unsafe {
                match searcher.next_back::<RejectAndMatch>(
                    self.haystack.as_bytes(),
                    self.needle.as_bytes(),
                    is_long,
                ) {
                    SearchStep::Reject(a, b) => {
                        //@ open [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                        //@ assert (*searcher_2).memory_back |-> ?mb1 &*& (*searcher_2).period |-> ?per &*& [_](<SearchStep>.tw_view)(?r0, ?v0);
                        //@ open [_]step_view(r0, v0);
                        //@ if !is_long && mb1 != s0.needle.len() && a != e0 && a != 0 { tw_back_reject_boundary(hb, nb, a, per); }
                        // skip to previous char boundary
                        let a = self.haystack.floor_char_boundary(a);
                        searcher.end = cmp::min(a, searcher.end);
                        //@ close [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                        //@ leak SearchStep_own(t, _);
                        //@ close SearchStep_own(t, SearchStep::Reject(a_1, b));
                        SearchStep::Reject(a, b)
                    }
                    otherwise => otherwise,
                }
                }
                //@ { assert [_](<SearchStep>.tw_view)(?r, ?v); match v { tw_match(ma, mb) => { open [_]step_view(r, v); utf8_match_boundaries(hb, nb, ma); } tw_reject(ra, rb) => { open [_]step_view(r, v); } } open [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb); open [qn]bytes(s0.needle as *u8, s0.needle.len(), nb); close_str_arr('a, s0.haystack, hb); close_str_arr('b, s0.needle, nb); close_points_to(searcher_2); close_enum_variant(&(*self).searcher); close_points_to(self); assert *self |-> ?s1; { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); } }
            }
        }
    }

    #[inline]
    fn next_match_back(&mut self) -> Option<(usize, usize)>
    /*@
    req thread_token(currentThread) &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*&
        <StrSearcher<'a, 'b>>.own(currentThread, s0);
    @*/
    /*@
    ens thread_token(currentThread) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*&
        <StrSearcher<'a, 'b>>.own(currentThread, s1) &*& <std::option::Option<(usize, usize)>>.own(currentThread, result) &*&
        s1.haystack == s0.haystack &*& s1.needle == s0.needle &*&
        [_]Hay('a, s0.haystack)(?hb) &*&
        match result {
            Option::None => true,
            Option::Some(p) => p.0 <= p.1 &*& p.1 <= length(hb) &*& is_char_boundary(hb, p.0) == true &*& is_char_boundary(hb, p.1) == true
        };
    @*/
    //@ on_unwind_ens false;
    {
        //@ let t = currentThread;
        // 'b, the needle's lifetime, is alive during the call: VeriFast includes the function's own lifetime in it.
        //@ let qb = lifetime_token_trade(func_lft, 1/2, 'b);
        //@ open_points_to(self);
        // The Empty arm enters its loop with the enum whole and C closed (see `next_match`).
        //@ match s0.searcher { StrSearcherImpl::Empty(e0) => {} StrSearcherImpl::Byte(b0) => { open_enum_variant(&(*self).searcher); } StrSearcherImpl::TwoWay(tw0) => { open_enum_variant(&(*self).searcher); } }
        match self.searcher {
            StrSearcherImpl::Empty(..) => loop {
                /*@
                inv thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b) &*& close_lifetime_trade_token(qb, 'b, 1/2, func_lft) &*&
                    (*self).haystack |-> s0.haystack &*& (*self).needle |-> s0.needle &*& (*self).searcher |-> ?si &*&
                    struct_StrSearcher_padding(self) &*&
                    <StrSearcher<'a, 'b>>.own(t, StrSearcher::<'a, 'b> { haystack: s0.haystack, needle: s0.needle, searcher: si });
                @*/
                //@ close_points_to(self);
                match self.next_back() {
                    SearchStep::Match(a, b) => return Some((a, b))/*@ { lifetime_token_trade_back(qb, 'b); leak SearchStep_own(t, _); close_match_own(t, std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: a, 1: b })); } @*/,
                    SearchStep::Done => return None/*@ { lifetime_token_trade_back(qb, 'b); leak SearchStep_own(t, _); close_match_own(t, std::option::Option::None); } @*/,
                    SearchStep::Reject(..) => {}
                }
                //@ leak SearchStep_own(t, _);
                //@ open_points_to(self);
            },
            StrSearcherImpl::Byte(ref mut searcher) => {
                //@ open <StrSearcher<'a, 'b>>.own(t, s0);
                //@ assert [_]str_bytes('a, s0.haystack, ?hb) &*& [_]str_bytes('b, s0.needle, ?nb);
                //@ str_bytes_facts('a, s0.haystack, hb);
                //@ str_bytes_facts('b, s0.needle, nb);
                //@ open_points_to(searcher);
                if searcher.end == 0 {
                    //@ close_points_to(searcher);
                    //@ close_enum_variant(&(*self).searcher);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?s1;
                    //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                    //@ close_match_own(t, std::option::Option::None);
                    return None;
                }
                let bytes = self.haystack.as_bytes();
                //@ assert (*searcher).end |-> ?e0;
                //@ let qp = open_str_arr('a, s0.haystack, hb, qa);
                match memchr::memrchr(searcher.b, &bytes[..searcher.end]) {
                    Some(i) => {
                        //@ produce_limits(i);
                        //@ nth_take(i, e0, hb);
                        //@ utf8_ascii_next_boundary(hb, i);
                        //@ { array_join_n(s0.haystack as *u8, e0, s0.haystack.len() - e0); append_take_drop_n(hb, e0); }
                        //@ close_str_arr('a, s0.haystack, hb);
                        searcher.end = i;
                        //@ close_points_to(searcher);
                        //@ close_enum_variant(&(*self).searcher);
                        //@ close_points_to(self);
                        //@ assert *self |-> ?s1;
                        //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                        //@ close_match_own(t, std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: i, 1: i + 1 }));
                        Some((i, i + 1))
                    }
                    None => {
                        //@ { array_join_n(s0.haystack as *u8, e0, s0.haystack.len() - e0); append_take_drop_n(hb, e0); }
                        //@ close_str_arr('a, s0.haystack, hb);
                        searcher.end = 0;
                        //@ close_points_to(searcher);
                        //@ close_enum_variant(&(*self).searcher);
                        //@ close_points_to(self);
                        //@ assert *self |-> ?s1;
                        //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                        //@ close_match_own(t, std::option::Option::None);
                        None
                    }
                }
            }
            StrSearcherImpl::TwoWay(ref mut searcher) => {
                //@ open <StrSearcher<'a, 'b>>.own(t, s0);
                //@ assert [_]str_bytes('a, s0.haystack, ?hb) &*& [_]str_bytes('b, s0.needle, ?nb);
                //@ str_bytes_facts('a, s0.haystack, hb);
                //@ str_bytes_facts('b, s0.needle, nb);
                //@ open_points_to(searcher_1);
                let is_long = searcher.memory == usize::MAX;
                //@ match s0.searcher { StrSearcherImpl::TwoWay(tw0) => { two_way_ok_bwd(tw0, hb, nb); } StrSearcherImpl::Empty(e0) => {} StrSearcherImpl::Byte(b0) => {} }
                //@ let qp = open_str_arr('a, s0.haystack, hb, qa);
                //@ let qn = open_str_arr('b, s0.needle, nb, qb);
                //@ close [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                //@ close [qn]bytes(s0.needle as *u8, s0.needle.len(), nb);
                // write out `true` and `false`, like `next_match`
                // Proof addition: see `next_back`. Only lines are added here.
                unsafe {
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
                //@ { assert [_](<std::option::Option<(usize, usize)>>.tw_view)(?r, ?v); open [_]opt_view(r, v); match v { tw_match(ma, mb) => { utf8_match_boundaries(hb, nb, ma); } tw_reject(ra, rb) => { if ra != 0 { open [_]mo_early(true); } } } open [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb); open [qn]bytes(s0.needle as *u8, s0.needle.len(), nb); close_str_arr('a, s0.haystack, hb); close_str_arr('b, s0.needle, nb); close_points_to(searcher_1); close_enum_variant(&(*self).searcher); close_points_to(self); assert *self |-> ?s1; { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); } }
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

/*@

// ---------------------------------------------------------------------------------------------
// The invariant C. TwoWaySearcher part (constants and mode); n = |needle|, nb = needle bytes.
// The facts marked OWED are what match soundness (hence boundary safety of Match) needs; `new`
// establishes them (see tw_short_owed).
// ---------------------------------------------------------------------------------------------

// TwoWaySearcher is private and holds only integers; the invariant C is carried by StrSearcher's own.
pred <TwoWaySearcher>.own(t, tw) = true;

// Shared TwoWaySearcher: read access to all fields, as for a simple type (RustBelt).
// Needed for `self.byteset_contains(..)`'s `&self`; without a definition the share is opaque.
// The struct is frozen while shared (no interior mutability), so the share is a fractured borrow of
// the whole struct's points-to at one value. It does not depend on the thread.
pred <TwoWaySearcher>.share(k, t, l) = [_]exists::<TwoWaySearcher>(?tw) &*& [_]frac_borrow(k, mk_points_to(l, tw));

lem TwoWaySearcher_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *TwoWaySearcher)
    req lifetime_inclusion(k1, k) == true &*& [_]TwoWaySearcher_share(k, t, l);
    ens [_]TwoWaySearcher_share(k1, t, l);
{
    open TwoWaySearcher_share(k, t, l);
    assert [_]exists::<TwoWaySearcher>(?tw);
    frac_borrow_mono(k, k1, mk_points_to(l, tw));
    close TwoWaySearcher_share(k1, t, l);
    leak TwoWaySearcher_share(k1, t, l);
}

lem TwoWaySearcher_sync(k: lifetime_t, t: thread_id_t, t1: thread_id_t, l: *TwoWaySearcher)
    req [_]TwoWaySearcher_share(k, t, l);
    ens [_]TwoWaySearcher_share(k, t1, l);
{
    open TwoWaySearcher_share(k, t, l);
    close TwoWaySearcher_share(k, t1, l);
    leak TwoWaySearcher_share(k, t1, l);
}

lem TwoWaySearcher_share_full(k: lifetime_t, t: thread_id_t, l: *TwoWaySearcher)
    req atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, TwoWaySearcher_full_borrow_content(t, l));
    ens atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]TwoWaySearcher_share(k, t, l);
{
    open_full_borrow_strong_m_(k, TwoWaySearcher_full_borrow_content(t, l));
    open TwoWaySearcher_full_borrow_content(t, l)();
    assert *l |-> ?tw;
    open TwoWaySearcher_own(t, tw);
    close mk_points_to::<TwoWaySearcher>(l, tw)();
    produce_lem_ptr_chunk restore_full_borrow_(True, mk_points_to(l, tw), TwoWaySearcher_full_borrow_content(t, l))() {
        open mk_points_to::<TwoWaySearcher>(l, tw)();
        close TwoWaySearcher_own(t, tw);
        close TwoWaySearcher_full_borrow_content(t, l)();
    } {
        close True();
        close_full_borrow_strong_m_();
    }
    full_borrow_into_frac_m(k, mk_points_to(l, tw));
    close exists::<TwoWaySearcher>(tw);
    leak exists::<TwoWaySearcher>(tw);
    close TwoWaySearcher_share(k, t, l);
    leak TwoWaySearcher_share(k, t, l);
}

// Proof obligation for `&*self` reborrows of a shared TwoWaySearcher (read-only: no interior mutability).
lem init_ref_TwoWaySearcher(p: *TwoWaySearcher)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]TwoWaySearcher_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]TwoWaySearcher_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open TwoWaySearcher_share(k, t, x);
    assert [_]exists::<TwoWaySearcher>(?tw);
    open_frac_borrow_for_init_ref_lemma(mk_points_to(x, tw), q);
    open [?fr]mk_points_to::<TwoWaySearcher>(x, tw)();
    init_ref_readonly(p, 1/2);
    close [fr/2]mk_points_to::<TwoWaySearcher>(p, tw)();
    {
        pred Ctx() = ref_readonly_end_token(p, x, fr/2) &*& [fr/2](*x |-> tw);
        close Ctx();
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<TwoWaySearcher>(Ctx, fr, mk_points_to(p, tw), p, mk_points_to(x, tw))() {
            open Ctx();
            open [fr/2]mk_points_to::<TwoWaySearcher>(p, tw)();
            end_ref_readonly(p);
            close [fr]mk_points_to::<TwoWaySearcher>(x, tw)();
        } {
            close_frac_borrow_for_init_ref_lemma::<TwoWaySearcher>();
        }
    }
    close TwoWaySearcher_share(k, t, p);
    leak TwoWaySearcher_share(k, t, p);
}

fix tw_consts_ok(tw: TwoWaySearcher, n: i32) -> bool {
    1 <= tw.period && tw.period <= n &&
    0 <= tw.crit_pos && tw.crit_pos < n &&
    0 <= tw.crit_pos_back && tw.crit_pos_back <= n &&
    if tw.memory == usize_max_() {
        tw.memory_back == usize_max_() &&
        1 <= tw.crit_pos && tw.crit_pos_back == tw.crit_pos &&
        tw.period == (if tw.crit_pos < n - tw.crit_pos { n - tw.crit_pos } else { tw.crit_pos }) + 1
    } else {
        0 <= tw.memory && tw.memory <= n - tw.period &&
        0 <= tw.memory_back && tw.memory_back <= n
    }
}

// OWED (short period): the needle has period `period`, and both factorizations are critical
// enough for the remembered-prefix / remembered-suffix shifts.
fix tw_short_owed(tw: TwoWaySearcher, nb: list<u8>) -> bool {
    tw.memory == usize_max_() ||
    is_period(nb, tw.period) && tw.crit_pos < tw.period && length(nb) - tw.crit_pos_back < tw.period
}

// ---------------------------------------------------------------------------------------------
// The invariant C on StrSearcher: its type invariant, as the struct's `own` predicate.
// h = |haystack|, hb = haystack bytes.
// ---------------------------------------------------------------------------------------------

fix empty_ok(e: EmptyNeedle, hb: list<u8>) -> bool {
    e.position <= length(hb) && e.end <= length(hb) &&
    is_char_boundary(hb, e.position) && is_char_boundary(hb, e.end)
}

fix byte_ok(bn: ByteNeedle, hb: list<u8>, nb: list<u8>) -> bool {
    nb == cons(bn.b, nil) && bn.b <= 0x7F &&
    bn.position <= length(hb) && bn.end <= length(hb) &&
    is_char_boundary(hb, bn.position) && is_char_boundary(hb, bn.end)
}

// Remembered prefix (forward) and suffix (backward), short period only.
// The middle disjuncts say "the window no longer fits": `next`'s exhausted path sets
// `position = h` and keeps `memory`; `next_back`'s sets `end = 0` and keeps `memory_back`. From such a
// state the first `haystack.get` of every later call returns None again (it reads index
// `position + n - 1`, resp. `end.wrapping_sub(n)`), so `memory`/`memory_back` is never read again.
fix tw_remembered(tw: TwoWaySearcher, hb: list<u8>, nb: list<u8>) -> bool {
    tw.memory == usize_max_() ||
    (tw.memory == 0 ||
     length(hb) < tw.position + length(nb) ||
     tw.position + tw.memory <= length(hb) && take(tw.memory, drop(tw.position, hb)) == take(tw.memory, nb)) &&
    (tw.memory_back == length(nb) ||
     tw.end < length(nb) ||
     length(nb) <= tw.end &&
     drop(tw.end - length(nb) + tw.memory_back, take(tw.end, hb)) == drop(tw.memory_back, nb))
}

fix two_way_ok(tw: TwoWaySearcher, hb: list<u8>, nb: list<u8>) -> bool {
    2 <= length(nb) && tw_consts_ok(tw, length(nb)) &&
    tw.position <= length(hb) && tw.end <= length(hb) &&
    is_char_boundary(hb, tw.position) && is_char_boundary(hb, tw.end) &&
    tw_remembered(tw, hb, nb) &&
    tw_short_owed(tw, nb)
}

fix searcher_ok(si: StrSearcherImpl, hb: list<u8>, nb: list<u8>) -> bool {
    match si {
        StrSearcherImpl::Empty(e) => nb == nil && empty_ok(e, hb),
        StrSearcherImpl::Byte(bn) => byte_ok(bn, hb, nb),
        StrSearcherImpl::TwoWay(tw) => two_way_ok(tw, hb, nb)
    }
}

// C, as StrSearcher's type invariant, in full.
pred<'a, 'b> <StrSearcher<'a, 'b>>.own(t, s) =
    [_]str_bytes('a, s.haystack, ?hb) &*& [_]str_bytes('b, s.needle, ?nb) &*&
    searcher_ok(s.searcher, hb, nb) == true;

fix StrSearcher_hay<'a, 'b>(s: StrSearcher<'a, 'b>) -> pred(list<u8>) { Hay('a, s.haystack) }
type_pred_def for<'a, 'b> <StrSearcher<'a, 'b>>.hay = StrSearcher_hay::<'a, 'b>;

// A search step of a StrSearcher never panics: the proposition that has to hold for it to panic is false.
pred never_holds() = false;
fix StrSearcher_may_panic<'a, 'b>(s: StrSearcher<'a, 'b>) -> pred() { never_holds }
type_pred_def for<'a, 'b> <StrSearcher<'a, 'b>>.may_panic = StrSearcher_may_panic::<'a, 'b>;

// The variants' payloads hold only integers and booleans; C is carried by StrSearcher's own.
pred <EmptyNeedle>.own(t, e) = true;
pred <ByteNeedle>.own(t, bn) = true;

lem close_StrSearcherImpl_own(t: thread_id_t, si: StrSearcherImpl)
    req true;
    ens <StrSearcherImpl>.own(t, si);
{
    match si {
        StrSearcherImpl::Empty(e) => { close EmptyNeedle_own(t, e); }
        StrSearcherImpl::Byte(bn) => { close ByteNeedle_own(t, bn); }
        StrSearcherImpl::TwoWay(tw) => { close TwoWaySearcher_own(t, tw); }
    }
    close <StrSearcherImpl>.own(t, si);
}

lem StrSearcher_drop<'a, 'b>()
    req StrSearcher_own::<'a, 'b>(?_t, ?_v);
    ens <StrSearcherImpl>.own(_t, _v.searcher);
{
    open <StrSearcher<'a, 'b>>.own(_t, _v);
    close_StrSearcherImpl_own(_t, _v.searcher);
}

// Proved from the trusted rule upcast_refl (README.md, A3; upcast_rule.rsspec): the upcast of a type to itself is the
// identity. VeriFast leaves `upcast` uninterpreted; this is the only fact the variance obligation
// below needs besides what is proved here.
lem StrSearcherImpl_upcast_id(s: StrSearcherImpl)
    req true;
    ens upcast::<StrSearcherImpl, StrSearcherImpl>(s) == s;
{ upcast_rule::upcast_refl::<StrSearcherImpl>(s); }

// The variance obligation as VeriFast generates it. It keeps the `&str`
// field values, so it is proved, using StrSearcherImpl_upcast_id for the enum field.
lem StrSearcher_own_mono<'a0, 'a1, 'b0, 'b1>()
    req StrSearcher_own::<'a0, 'b0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& lifetime_inclusion('b1, 'b0) == true;
    ens StrSearcher_own::<'a1, 'b1>(t, StrSearcher::<'a1, 'b1> { haystack: v.haystack, needle: v.needle, searcher: upcast(v.searcher) });
{
    open <StrSearcher<'a0, 'b0>>.own(t, v);
    assert [_]str_bytes('a0, v.haystack, ?hb) &*& [_]str_bytes('b0, v.needle, ?nb);
    str_bytes_mono('a0, 'a1, v.haystack, hb);
    str_bytes_mono('b0, 'b1, v.needle, nb);
    StrSearcherImpl_upcast_id(v.searcher);
    close <StrSearcher<'a1, 'b1>>.own(t, StrSearcher::<'a1, 'b1> { haystack: v.haystack, needle: v.needle, searcher: upcast(v.searcher) });
}

lem StrSearcher_own_mono_fields<'a0, 'a1, 'b0, 'b1>()
    req StrSearcher_own::<'a0, 'b0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& lifetime_inclusion('b1, 'b0) == true;
    ens StrSearcher_own::<'a1, 'b1>(t, StrSearcher::<'a1, 'b1> { haystack: v.haystack, needle: v.needle, searcher: v.searcher });
{
    open <StrSearcher<'a0, 'b0>>.own(t, v);
    assert [_]str_bytes('a0, v.haystack, ?hb) &*& [_]str_bytes('b0, v.needle, ?nb);
    str_bytes_mono('a0, 'a1, v.haystack, hb);
    str_bytes_mono('b0, 'b1, v.needle, nb);
    close <StrSearcher<'a1, 'b1>>.own(t, StrSearcher::<'a1, 'b1> { haystack: v.haystack, needle: v.needle, searcher: v.searcher });
}

@*/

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

/*@

// ---------------------------------------------------------------------------------------------
// TwoWaySearcher::next. The forward state that `next` keeps: C's TwoWay part
// restricted to what `next` reads and writes, without the char-boundary facts (StrSearcher's
// methods restore those: a Reject's end is walked to a boundary, a Match lands on one).
// c = crit_pos, per = period, p = position, m = memory, lp = long_period (StrSearcher passes
// `memory == usize::MAX`). In the short case it uses C's OWED facts as hypotheses.
// ---------------------------------------------------------------------------------------------

fix tw_fwd_ok(c: i32, per: i32, p: i32, m: i32, lp: bool, hb: list<u8>, nb: list<u8>) -> bool {
    1 <= length(nb) && 0 <= c && c < length(nb) && 1 <= per && per <= length(nb) &&
    0 <= p && p <= length(hb) &&
    if lp { m == usize_max_() } else {
        0 <= m && m <= length(nb) - per &&
        is_period(nb, per) && c < per &&
        (m == 0 || length(hb) < p + length(nb) || p + m <= length(hb) && take(m, drop(p, hb)) == take(m, nb))
    }
}

// C's forward part gives `next`'s precondition, in both cases.
lem two_way_ok_fwd(tw: TwoWaySearcher, hb: list<u8>, nb: list<u8>)
    req two_way_ok(tw, hb, nb) == true;
    ens tw_fwd_ok(tw.crit_pos, tw.period, tw.position, tw.memory, tw.memory == usize_max_(), hb, nb) == true;
{
}

// `next`'s exhausted (None) path keeps C. The get at `position + n - 1` failed, so
// `h < position + n`; `next` sets position := h (tw2) and leaves everything else.
lem tw_remembered_next_none(tw: TwoWaySearcher, tw2: TwoWaySearcher, hb: list<u8>, nb: list<u8>)
    req tw_remembered(tw, hb, nb) == true &*& 1 <= length(nb) &*& length(hb) < tw.position + length(nb) &*&
        tw2.position == length(hb) &*& tw2.memory == tw.memory &*&
        tw2.end == tw.end &*& tw2.memory_back == tw.memory_back;
    ens tw_remembered(tw2, hb, nb) == true;
{
}

// `next_back`'s right-part mismatch sets end -= period, memory_back := period and
// re-enters 'search. When the shifted window starts before the haystack (end - period < n), n <= end is
// false at that re-entry, and memory_back == n holds only if period == n; the
// next get then fails and the None path below keeps (end = 0, memory_back = period). This is where
// the backward disjunct `end < n` is needed.
lem tw_remembered_next_back_shift_out(tw: TwoWaySearcher, tw2: TwoWaySearcher, hb: list<u8>, nb: list<u8>)
    req tw_remembered(tw, hb, nb) == true &*& tw.memory != usize_max_() &*&
        1 <= tw.period &*& tw.period <= length(nb) &*& length(nb) <= tw.end &*&
        tw2.end == tw.end - tw.period &*& tw2.end < length(nb) &*& tw2.memory_back == tw.period &*&
        tw2.position == tw.position &*& tw2.memory == tw.memory;
    ens tw_remembered(tw2, hb, nb) == true;
{
}

// `next_back`'s exhausted path keeps C. The get at `end.wrapping_sub(n)` failed, so
// `end < n` (end <= h); `next_back` sets end := 0 (tw2) and leaves everything else.
// (A pre-state with memory_back == period is reachable: it comes
// from the shift above.)
lem tw_remembered_next_back_none(tw: TwoWaySearcher, tw2: TwoWaySearcher, hb: list<u8>, nb: list<u8>)
    req tw_remembered(tw, hb, nb) == true &*& 1 <= length(nb) &*& tw.end < length(nb) &*&
        tw2.end == 0 &*& tw2.memory_back == tw.memory_back &*&
        tw2.position == tw.position &*& tw2.memory == tw.memory;
    ens tw_remembered(tw2, hb, nb) == true;
{
}

// The middle disjuncts do not weaken what `next`/`next_back` read. Once the get succeeds
// (`position + n <= h`, resp. `n <= end`), C gives the remembered prefix/suffix.
lem tw_remembered_live(tw: TwoWaySearcher, hb: list<u8>, nb: list<u8>)
    req tw_remembered(tw, hb, nb) == true &*& tw.memory != usize_max_();
    ens
        (if tw.position + length(nb) <= length(hb) {
            tw.memory == 0 ||
            tw.position + tw.memory <= length(hb) && take(tw.memory, drop(tw.position, hb)) == take(tw.memory, nb)
        } else { true }) == true &*&
        (if length(nb) <= tw.end {
            tw.memory_back == length(nb) ||
            drop(tw.end - length(nb) + tw.memory_back, take(tw.end, hb)) == drop(tw.memory_back, nb)
        } else { true }) == true;
{
}

// Where `next`'s right-part scan starts.
fix tw_right_start(c: i32, m: i32, lp: bool) -> i32 { if lp { c } else if c < m { m } else { c } }

// xs[a..b]
fix seg(xs: list<u8>, a: i32, b: i32) -> list<u8> { take(b - a, drop(a, xs)) }

lem bytes_length(l: *u8, n: usize)
    req [?f]bytes(l, n, ?bs) &*& 0 <= n;
    ens [f]bytes(l, n, bs) &*& length(bs) == n;
{
    open bytes(l, n, bs);
    close [f]bytes(l, n, bs);
}

// Read access to byte i of a `bytes` chunk, and back.
lem bytes_open_at(l: *u8, n: usize, i: i32)
    req [?f]bytes(l, n, ?bs) &*& 0 <= i &*& i < n;
    ens [f]l[..i] |-> take(i, bs) &*& [f](*(l + i) |-> nth(i, bs)) &*& [f](l + i + 1)[..n - i - 1] |-> drop(i + 1, bs) &*& length(bs) == n;
{
    open bytes(l, n, bs);
    array_split_n(l, n, i);
    drop_n_plus_one(i, bs);
    open array::<u8>(l + i, n - i, drop(i, bs));
}

lem bytes_close_at(l: *u8, n: usize, i: i32, bs: list<u8>)
    req [?f]l[..i] |-> take(i, bs) &*& [f](*(l + i) |-> nth(i, bs)) &*& [f](l + i + 1)[..n - i - 1] |-> drop(i + 1, bs) &*&
        0 <= i &*& i < n &*& length(bs) == n;
    ens [f]bytes(l, n, bs);
{
    close [f]array::<u8>(l + i, n - i, cons(nth(i, bs), drop(i + 1, bs)));
    array_join_n(l, i, n - i);
    drop_n_plus_one(i, bs);
    append_take_drop_n(bs, i);
    close [f]bytes(l, n, bs);
}

// The same for `get` and `get_unchecked`, which also need the whole slice (see array_open_elem).
lem bytes_open_elem(l: *u8, n: usize, i: i32)
    req [?f]bytes(l, n, ?bs) &*& 0 < f &*& 0 <= i &*& i < n;
    ens [f/2]l[..n] |-> bs &*& [f/2](*(l + i) |-> nth(i, bs)) &*& elem_rest(l, n, i, f/2, bs) &*& length(bs) == n;
{
    open bytes(l, n, bs);
    array_open_elem(l, n, i);
}

lem bytes_close_elem(l: *u8, n: usize, i: i32, bs: list<u8>)
    req [?h]l[..n] |-> bs &*& [h](*(l + i) |-> nth(i, bs)) &*& elem_rest(l, n, i, h, bs) &*& 0 <= i &*& i < n;
    ens [2*h]bytes(l, n, bs);
{
    array_close_elem(l, n, i);
    close [2*h]bytes(l, n, bs);
}

// `bytes` is elems_or_empty for u8.
lem bytes_to_elems(l: *u8, n: usize)
    req [?f]bytes(l, n, ?bs);
    ens [f]std::slice::elems_or_empty::<u8>(l, n, bs);
{
    open bytes(l, n, bs);
    close [f]std::slice::elems_or_empty::<u8>(l, n, bs);
}

lem elems_to_bytes(l: *u8, n: usize)
    req [?f]std::slice::elems_or_empty::<u8>(l, n, ?bs);
    ens [f]bytes(l, n, bs);
{
    open std::slice::elems_or_empty::<u8>(l, n, bs);
    close [f]bytes(l, n, bs);
}

lem drop_drop_u8(i: i32, j: i32, xs: list<u8>)
    req 0 <= i &*& 0 <= j;
    ens drop(i, drop(j, xs)) == drop(i + j, xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => { if j != 0 { drop_drop_u8(i, j - 1, xs0); } }
    }
}

lem take_take_u8(i: i32, j: i32, xs: list<u8>)
    req 0 <= i &*& i <= j;
    ens take(i, take(j, xs)) == take(i, xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => { if i != 0 { take_take_u8(i - 1, j - 1, xs0); } }
    }
}

lem drop_take_u8(i: i32, j: i32, xs: list<u8>)
    req 0 <= i &*& i <= j;
    ens drop(i, take(j, xs)) == take(j - i, drop(i, xs));
{
    match xs {
        nil => {}
        cons(x, xs0) => { if i != 0 { drop_take_u8(i - 1, j - 1, xs0); } }
    }
}

lem take_split_u8(i: i32, j: i32, xs: list<u8>)
    req 0 <= i &*& 0 <= j;
    ens take(i + j, xs) == append(take(i, xs), take(j, drop(i, xs)));
{
    match xs {
        nil => {}
        cons(x, xs0) => { if i != 0 { take_split_u8(i - 1, j, xs0); } }
    }
}

lem seg_split(xs: list<u8>, a: i32, b: i32, d: i32)
    req 0 <= a &*& a <= b &*& b <= d;
    ens seg(xs, a, d) == append(seg(xs, a, b), seg(xs, b, d));
{
    take_split_u8(b - a, d - b, drop(a, xs));
    drop_drop_u8(b - a, a, xs);
}

lem seg_sub(xs: list<u8>, a: i32, b: i32, a1: i32, b1: i32)
    req 0 <= a &*& a <= a1 &*& a1 <= b1 &*& b1 <= b;
    ens seg(xs, a1, b1) == take(b1 - a1, drop(a1 - a, seg(xs, a, b)));
{
    drop_take_u8(a1 - a, b - a, drop(a, xs));
    drop_drop_u8(a1 - a, a, xs);
    take_take_u8(b1 - a1, b - a1, drop(a1, xs));
}

lem seg_one(xs: list<u8>, a: i32)
    req 0 <= a &*& a < length(xs);
    ens seg(xs, a, a + 1) == cons(nth(a, xs), nil);
{
    drop_n_plus_one(a, xs);
}

lem seg_eq_sub(w: list<u8>, nb: list<u8>, a: i32, b: i32, a1: i32, b1: i32)
    req seg(w, a, b) == seg(nb, a, b) &*& 0 <= a &*& a <= a1 &*& a1 <= b1 &*& b1 <= b;
    ens seg(w, a1, b1) == seg(nb, a1, b1);
{
    seg_sub(w, a, b, a1, b1);
    seg_sub(nb, a, b, a1, b1);
}

lem seg_eq_join(w: list<u8>, nb: list<u8>, a: i32, b: i32, d: i32)
    req seg(w, a, b) == seg(nb, a, b) &*& seg(w, b, d) == seg(nb, b, d) &*& 0 <= a &*& a <= b &*& b <= d;
    ens seg(w, a, d) == seg(nb, a, d);
{
    seg_split(w, a, b, d);
    seg_split(nb, a, b, d);
}

lem seg_eq_snoc(w: list<u8>, nb: list<u8>, a: i32, i: i32)
    req seg(w, a, i) == seg(nb, a, i) &*& 0 <= a &*& a <= i &*& i < length(w) &*& i < length(nb) &*& nth(i, w) == nth(i, nb);
    ens seg(w, a, i + 1) == seg(nb, a, i + 1);
{
    seg_one(w, i);
    seg_one(nb, i);
    seg_eq_join(w, nb, a, i, i + 1);
}

lem seg_eq_cons(w: list<u8>, nb: list<u8>, i: i32, e: i32)
    req seg(w, i + 1, e) == seg(nb, i + 1, e) &*& 0 <= i &*& i < e &*& i < length(w) &*& i < length(nb) &*& nth(i, w) == nth(i, nb);
    ens seg(w, i, e) == seg(nb, i, e);
{
    seg_one(w, i);
    seg_one(nb, i);
    seg_eq_join(w, nb, i, i + 1, e);
}

// The window of the haystack at p: hb[p..p+n].
lem window_nth(hb: list<u8>, p: i32, n: i32, j: i32)
    req 0 <= p &*& p + n <= length(hb) &*& 0 <= j &*& j < n;
    ens nth(j, take(n, drop(p, hb))) == nth(p + j, hb) &*& length(take(n, drop(p, hb))) == n;
{
    nth_drop(j, p, hb);
    assert length(drop(p, hb)) == length(hb) - p;
    nth_take(j, n, drop(p, hb));
    length_take(n, drop(p, hb));
}

// The remembered prefix, seen in the window.
lem window_memory(hb: list<u8>, nb: list<u8>, p: i32, m: i32)
    req 0 <= p &*& 0 <= m &*& m <= length(nb) &*& p + length(nb) <= length(hb) &*&
        take(m, drop(p, hb)) == take(m, nb);
    ens seg(take(length(nb), drop(p, hb)), 0, m) == seg(nb, 0, m);
{
    take_take_u8(m, length(nb), drop(p, hb));
}

// A full window match.
lem window_full(hb: list<u8>, nb: list<u8>, p: i32)
    req 0 <= p &*& p + length(nb) <= length(hb) &*&
        seg(take(length(nb), drop(p, hb)), 0, length(nb)) == seg(nb, 0, length(nb));
    ens take(length(nb), drop(p, hb)) == nb;
{
    let w = take(length(nb), drop(p, hb));
    length_drop(p, hb);
    length_take(length(nb), drop(p, hb));
    take_length(w);
    take_length(nb);
}

// The shift after a left-part mismatch at i < period: the remembered prefix of length n - period at
// p + period is sound. This is where C's OWED facts (period is a period of nb; crit_pos < period) are used.
lem window_shift(hb: list<u8>, nb: list<u8>, p: i32, per: i32, i: i32)
    req 0 <= p &*& p + length(nb) <= length(hb) &*& 0 <= i &*& i < per &*& per <= length(nb) &*&
        is_period(nb, per) == true &*&
        seg(take(length(nb), drop(p, hb)), i + 1, length(nb)) == seg(nb, i + 1, length(nb));
    ens take(length(nb) - per, drop(p + per, hb)) == take(length(nb) - per, nb);
{
    let n = length(nb);
    let w = take(n, drop(p, hb));
    seg_eq_sub(w, nb, i + 1, n, per, n);
    seg_sub(drop(p, hb), 0, n, per, n);
    drop_drop_u8(per, p, hb);
    length_drop(p, hb);
    length_take(n, drop(p, hb));
    length_drop(per, nb);
    take_length(drop(per, nb));
}

// ---------------------------------------------------------------------------------------------
// TwoWaySearcher::next_back. The backward state that `next_back` keeps: C's TwoWay
// part restricted to what `next_back` reads and writes (the mirror of tw_fwd_ok).
// cb = crit_pos_back, per = period, e = end, mb = memory_back, lp = long_period. The window is
// hb[e-n..e]; the remembered suffix is nb[mb..n]. In the short case it uses C's OWED facts
// (is_period(nb, per), n - cb < per) as hypotheses.
// ---------------------------------------------------------------------------------------------

fix tw_bwd_ok(cb: i32, per: i32, e: i32, mb: i32, lp: bool, hb: list<u8>, nb: list<u8>) -> bool {
    1 <= length(nb) && 0 <= cb && cb <= length(nb) && 1 <= per && per <= length(nb) &&
    0 <= e && e <= length(hb) &&
    if lp { mb == usize_max_() } else {
        0 <= mb && mb <= length(nb) &&
        is_period(nb, per) && length(nb) - cb < per &&
        (mb == length(nb) || e < length(nb) ||
         length(nb) <= e && drop(e - length(nb) + mb, take(e, hb)) == drop(mb, nb))
    }
}

// C's backward part gives `next_back`'s precondition, in both cases.
lem two_way_ok_bwd(tw: TwoWaySearcher, hb: list<u8>, nb: list<u8>)
    req two_way_ok(tw, hb, nb) == true;
    ens tw_bwd_ok(tw.crit_pos_back, tw.period, tw.end, tw.memory_back, tw.memory == usize_max_(), hb, nb) == true;
{
}

// The remembered suffix, seen in the window hb[e-n..e].
lem window_memory_back(hb: list<u8>, nb: list<u8>, e: i32, mb: i32)
    req 1 <= length(nb) &*& length(nb) <= e &*& e <= length(hb) &*& 0 <= mb &*& mb <= length(nb) &*&
        drop(e - length(nb) + mb, take(e, hb)) == drop(mb, nb);
    ens seg(take(length(nb), drop(e - length(nb), hb)), mb, length(nb)) == seg(nb, mb, length(nb));
{
    let n = length(nb);
    let q = e - n;
    drop_take_u8(q + mb, e, hb);
    drop_take_u8(mb, n, drop(q, hb));
    drop_drop_u8(mb, q, hb);
    take_take_u8(n - mb, n - mb, drop(q + mb, hb));
    length_drop(mb, nb);
    take_length(drop(mb, nb));
}

// The shift after a right-part mismatch (short period): the remembered suffix nb[per..n] of the window
// at e - per is sound. The left part nb[0..cb] matched, n - cb < per, and per is a period of nb.
lem window_shift_back(hb: list<u8>, nb: list<u8>, e: i32, per: i32, cb: i32)
    req 1 <= per &*& per <= length(nb) &*& length(nb) <= e - per &*& e <= length(hb) &*&
        0 <= cb &*& cb <= length(nb) &*& length(nb) - cb < per &*& is_period(nb, per) == true &*&
        seg(take(length(nb), drop(e - length(nb), hb)), 0, cb) == seg(nb, 0, cb);
    ens drop(e - per - length(nb) + per, take(e - per, hb)) == drop(per, nb) &*&
        // The byte at the new end is the needle's byte n - per (in the left part, since n - cb < per).
        nth(e - per, hb) == nth(length(nb) - per, nb);
{
    let n = length(nb);
    let q = e - n;
    let w = take(n, drop(q, hb));
    seg_eq_sub(w, nb, 0, cb, 0, n - per);
    drop_take_u8(q, e - per, hb);
    take_take_u8(n - per, n, drop(q, hb));
    let k = n - per;
    window_nth(hb, q, n, k);
    assert seg(w, 0, cb) == take(cb, w);
    assert seg(nb, 0, cb) == take(cb, nb);
    nth_take(k, cb, w);
    nth_take(k, cb, nb);
}

@*/

impl TwoWaySearcher {
    fn new(needle: &[u8], end: usize) -> TwoWaySearcher
    // The thread token is for byteset_create (its `fold`).
    //@ req thread_token(?t) &*& [?f]bytes(needle as *u8, needle.len(), ?nb);
    /*@
    ens thread_token(t) &*& [f]bytes(needle as *u8, needle.len(), nb) &*&
        needle.len() <= 0 ||
        // tw_consts_ok(result, needle.len()), inlined (the fixpoint cannot be declared here)
        1 <= result.period && result.period <= needle.len() &&
        0 <= result.crit_pos && result.crit_pos < needle.len() &&
        0 <= result.crit_pos_back && result.crit_pos_back <= needle.len() &&
        (if result.memory == usize_max_() {
            result.memory_back == usize_max_() &&
            1 <= result.crit_pos && result.crit_pos_back == result.crit_pos &&
            result.period == (if result.crit_pos < needle.len() - result.crit_pos { needle.len() - result.crit_pos } else { result.crit_pos }) + 1
        } else {
            0 <= result.memory && result.memory <= needle.len() - result.period &&
            0 <= result.memory_back && result.memory_back <= needle.len()
        }) &&
        result.position == 0 && result.end == end &&
        (result.memory == usize_max_() || result.memory == 0 && result.memory_back == needle.len()) &&
        // tw_short_owed(result, nb), inlined: the OWED part of C (short period).
        (result.memory == usize_max_() ||
         is_period(nb, result.period) && result.crit_pos < result.period &&
         needle.len() - result.crit_pos_back < result.period);
    @*/
    // If a call in the body panics, the caller gets the needle's bytes back, in the pieces in which that call left them
    // (no ghost code runs on the way out). `needle_back` puts them together again.
    /*@
    on_unwind_ens thread_token(t) &*&
        if needle.len() <= 0 { nb == nil } else {
            [?h]std::slice::elems_or_empty::<u8>(needle as *u8, needle.len(), nb) &*&
            if h == f/3 {
                [f*2/3]bytes(needle as *u8, needle.len(), nb)
            } else {
                h == f*2/3 &*& [f/3](needle as *u8)[..?k] |-> ?b1 &*& 0 <= k &*& k <= needle.len() &*&
                [f/3](needle as *u8 + k)[..needle.len() - k] |-> ?b2 &*& nb == append(b1, b2)
            }
        };
    @*/
    /*@
    safety_proof {
        assert [?q]lifetime_token(?k);
        open slice_share::<u8>()(k, _t, needle);
        let qp = open_u8_slice_share(k, _t, needle as *u8, needle.len(), q);
        assert [qp]bytes(needle as *u8, needle.len(), ?nb0);
        let outcome = call();
        match outcome {
            returning(r) => {
                close_u8_slice_share(k, needle as *u8, needle.len());
                close TwoWaySearcher_own(_t, r);
            }
            unwinding => {
                needle_back(needle as *u8, needle.len(), qp, nb0);
                close_u8_slice_share(k, needle as *u8, needle.len());
            }
        }
    }
    @*/
    {
        let (crit_pos_false, period_false) = TwoWaySearcher::maximal_suffix(needle, false);
        let (crit_pos_true, period_true) = TwoWaySearcher::maximal_suffix(needle, true);

        let (crit_pos, period) = if crit_pos_false > crit_pos_true {
            (crit_pos_false, period_false)
        } else {
            (crit_pos_true, period_true)
        };

        //@ let n = needle.len();
        /*@
        // Two overlapping read-only views for the `==` below. The first indexing takes the one that is closed as elems_or_empty, [f/3],
        // and cuts it at crit_pos. The second takes the other one, [f*2/3], and cuts it at period and period + crit_pos. The shares
        // differ so that the contract can tell, from what comes back, which of the two panicked.
        if 0 < n {
            open [f]bytes(needle as *u8, n, nb);
            close [f/3]std::slice::elems_or_empty::<u8>(needle as *u8, n, nb);
        } else {
            open [f]bytes(needle as *u8, n, nb);
            close [f]std::slice::elems_or_empty::<u8>(needle as *u8, n, nb);
        }
        @*/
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
            /*@
            if 0 < n {
                array_join_n(needle as *u8 + period, crit_pos, n - period - crit_pos);
                array_join_n(needle as *u8, period, n - period);
                array_join_n(needle as *u8, crit_pos, n - crit_pos);
                close [f/3]bytes(needle as *u8, n, nb);
                close [f*2/3]bytes(needle as *u8, n, nb);
            }
            @*/
            /*@
            // OWED: the `==` check glues the suffix's period onto the whole needle; the chosen
            // maximal suffix beats every earlier place, so crit_pos < period (the short lemma).
            if 0 < n {
                if crit_pos_false > crit_pos_true {
                    period_glue(nb, crit_pos, period);
                    short_lemma(nb, false, crit_pos, period);
                } else {
                    period_glue(nb, crit_pos, period);
                    short_lemma(nb, true, crit_pos, period);
                }
            }
            @*/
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

            //@ open [f]bytes(needle as *u8, n, nb);
            //@ close [f/3]std::slice::elems_or_empty::<u8>(needle as *u8, n, nb);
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
            /*@
            {
                open [f/3]bytes(needle as *u8, period, take(period, nb));
                array_join_n(needle as *u8, period, n - period);
                append_take_drop_n(nb, period);
                close [f/3]bytes(needle as *u8, n, nb);
                close [f*2/3]bytes(needle as *u8, n, nb);
            }
            @*/
        } else {
            /*@
            if 0 < n {
                array_join_n(needle as *u8 + period, crit_pos, n - period - crit_pos);
                array_join_n(needle as *u8, period, n - period);
                array_join_n(needle as *u8, crit_pos, n - crit_pos);
                close [f/3]bytes(needle as *u8, n, nb);
                close [f*2/3]bytes(needle as *u8, n, nb);
            }
            @*/
            // long period case -- we have an approximation to the actual period,
            // and don't use memorization.
            //
            // Approximate the period by lower bound max(|u|, |v|) + 1.
            // The critical factorization is efficient to use for both forward and
            // reverse search.

            //@ open [f/3]bytes(needle as *u8, n, nb);
            //@ close [f/3]std::slice::elems_or_empty::<u8>(needle as *u8, n, nb);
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
            /*@
            {
                open [f/3]std::slice::elems_or_empty::<u8>(needle as *u8, n, nb);
                close [f/3]bytes(needle as *u8, n, nb);
            }
            @*/
        }
    }

    #[inline]
    fn byteset_create(bytes: &[u8]) -> u64
    // The spec only frames the bytes; byteset contents are not used by C. `fold` needs the thread token. An empty slice's
    // pointer is not null (for its share, which `iter` needs; `bytes` says nothing about the pointer of an empty slice).
    //@ req thread_token(?t) &*& [?f]bytes(bytes as *u8, bytes.len(), ?all) &*& (0 < bytes.len() || bytes.len() == 0 && bytes as *u8 as usize != 0);
    //@ ens thread_token(t) &*& [f]bytes(bytes as *u8, bytes.len(), all);
    // If `fold` panicked (the closure cannot, but fold's contract does not say so), the bytes are back too (on_unwind below).
    //@ on_unwind_ens thread_token(t) &*& if bytes.len() <= 0 { all == nil } else { [f](bytes as *u8)[..bytes.len()] |-> all };
    /*@
    safety_proof {
        assert [?q]lifetime_token(?k);
        std::slice::slice_share_length_nonneg::<u8>(k, _t, bytes);
        open slice_share::<u8>()(k, _t, bytes);
        let qp = open_u8_slice_share(k, _t, bytes as *u8, bytes.len(), q);
        assert [qp]bytes(bytes as *u8, bytes.len(), ?all0);
        let outcome = call();
        match outcome { returning(r) => {} unwinding => { close [qp]bytes(bytes as *u8, bytes.len(), all0); } }
        close_u8_slice_share(k, bytes as *u8, bytes.len());
    }
    @*/
    {
        // Half of the bytes is lent to a new lifetime k, as a share of each byte for k; `iter` and `fold` are named at k
        // (let_lft, for this one expression); the iterator gets its ownership from the share (Iter::iter_own_from_share).
        // After `fold`, on both paths, k ends and the bytes come back.
        //@ let k = begin_lifetime();
        /*@
        if bytes.len() <= 0 {
            open [f]bytes(bytes as *u8, bytes.len(), all);
            close array_share::<u8>(k, t, bytes as *u8, 0);
        } else {
            open [f]bytes(bytes as *u8, bytes.len(), all);
            open [f/2]array::<u8>(bytes as *u8, bytes.len(), all);
            points_to_limits(bytes as *u8);
            close [f/2]array::<u8>(bytes as *u8, bytes.len(), all);
            array_inv::<u8>();
            array_lend(k, t, bytes as *u8, bytes.len(), f/2);
        }
        @*/
        //@ div_rem_nonneg_unique((bytes as *u8) as usize, 1, (bytes as *u8) as usize, 0);
        //@ close slice_share::<u8>()(k, t, bytes);
        //@ leak slice_share::<u8>()(k, t, bytes);
        //@ close_closure_own::<{closure 0}>(t);
        //@ close u64_own(t, 0);
        //@ let_lft 'k = k;
        bytes.iter/*@::<u8, 'k>@*/() /*@ |it| std::slice::iter_own_from_share::<'k, u8>(it); @*/
            .fold/*@::<'k, u8, u64, std_closure_<{closure 0}>>@*/(0, |a, &b| (1 << (b & 0x3f)) | a)
            /*@ on_unwind {
                end_lifetime(k);
                if 0 < bytes.len() { array_unlend(k, t, bytes as *u8, bytes.len(), f/2); }
            } @*/
        /*@
        {
            end_lifetime(k);
            if bytes.len() <= 0 {
                close [f]bytes(bytes as *u8, 0, nil);
            } else {
                array_unlend(k, t, bytes as *u8, bytes.len(), f/2);
                close [f]bytes(bytes as *u8, bytes.len(), all);
            }
        }
        @*/
    }

    #[inline]
    fn byteset_contains(&self, byte: u8) -> bool
    // Nothing is said about the result: C does not use the byteset's contents.
    //@ req [?f](*self).byteset |-> ?bs;
    //@ ens [f](*self).byteset |-> bs;
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        assert [?q]lifetime_token(?k);
        open TwoWaySearcher_share(k, _t, self);
        assert [_]exists::<TwoWaySearcher>(?tw);
        let fq = open_frac_borrow(k, mk_points_to(self, tw), q);
        open [fq]mk_points_to::<TwoWaySearcher>(self, tw)();
        open_points_to(self);
        let outcome = call();
        match outcome {
            unwinding => {}
            returning(r) => {
                close_points_to(self, fq);
                close [fq]mk_points_to::<TwoWaySearcher>(self, tw)();
                close_frac_borrow(fq, mk_points_to(self, tw));
                close bool_own(_t, r);
            }
        }
    }
    @*/
    {
        (self.byteset >> ((byte & 0x3f) as usize)) & 1 != 0
    }

    // One of the main ideas of Two-Way is that we factorize the needle into
    // two halves, (u, v), and begin trying to find v in the haystack by scanning
    // left to right. If v matches, we try to match u by scanning right to left.
    // How far we can jump when we encounter a mismatch is all based on the fact
    // that (u, v) is a critical factorization for the needle.
    #[inline]
    // `next` is overflow-free and in bounds only under C (`needle.len() - 1`,
    // `self.position + needle_last`, `needle.len() - self.period`), so it cannot meet the generated
    // safe-fn contract. It is private, and the refinement checker allows a private function to be
    // `unsafe` in the verified copy (refinement_checker.ml, "We allow private functions to have different
    // unsafety", verifast#730). So it is declared `unsafe fn` here with the explicit contract below, and
    // its callers (the StrSearcher Searcher methods) carry the obligation in `unsafe {}` blocks.
    unsafe fn next<S>(&mut self, haystack: &[u8], needle: &[u8], long_period: bool) -> S::Output
    where
        S: TwoWayStrategy,
    /*@
    req thread_token(currentThread) &*&
        (*self).crit_pos |-> ?c &*& (*self).crit_pos_back |-> ?cb &*& (*self).period |-> ?per &*&
        (*self).byteset |-> ?bset &*& (*self).position |-> ?p0 &*& (*self).end |-> ?e0 &*&
        (*self).memory |-> ?m0 &*& (*self).memory_back |-> ?mb0 &*& struct_TwoWaySearcher_padding(self) &*&
        [?fh]bytes(haystack as *u8, haystack.len(), ?hb) &*& [?fd]bytes(needle as *u8, needle.len(), ?nb) &*&
        tw_fwd_ok(c, per, p0, m0, long_period, hb, nb) == true &*&
        0 <= haystack.len() &*& haystack.len() <= isize::MAX &*& 0 <= needle.len() &*& needle.len() <= isize::MAX;
    @*/
    /*@
    ens thread_token(currentThread) &*&
        (*self).crit_pos |-> c &*& (*self).crit_pos_back |-> cb &*& (*self).period |-> per &*&
        (*self).byteset |-> bset &*& (*self).position |-> ?p1 &*& (*self).end |-> e0 &*&
        (*self).memory |-> ?m1 &*& (*self).memory_back |-> mb0 &*& struct_TwoWaySearcher_padding(self) &*&
        [fh]bytes(haystack as *u8, haystack.len(), hb) &*& [fd]bytes(needle as *u8, needle.len(), nb) &*&
        < <S as str::pattern::TwoWayStrategy>::Output>.own(currentThread, result) &*&
        tw_fwd_ok(c, per, p1, m1, long_period, hb, nb) == true &*& p0 <= p1 &*&
        // What was returned. A match ends at the new position; a reject is
        // (p0, p1) and, unless the window no longer fits (p1 == h), comes from an early-rejecting strategy.
        [_](< <S as str::pattern::TwoWayStrategy>::Output>.tw_view)(result, ?v) &*&
        match v {
            tw_match(a, b) => 0 <= a &*& b == a + needle.len() &*& b == p1 &*& take(needle.len(), drop(a, hb)) == nb,
            tw_reject(a, b) => a == p0 &*& b == p1 &*& if b == haystack.len() { true } else { [_](<S>.tw_early)(true) }
        };
    @*/
    //@ on_unwind_ens false;
    {
        //@ let h = haystack.len();
        //@ let n = needle.len();
        //@ bytes_length(haystack as *u8, h);
        //@ bytes_length(needle as *u8, n);
        // `next()` uses `self.position` as its cursor
        let old_pos = self.position;
        let needle_last = needle.len() - 1;
        'search: loop {
            /*@
            inv thread_token(currentThread) &*&
                (*self).crit_pos |-> c &*& (*self).crit_pos_back |-> cb &*& (*self).period |-> per &*&
                (*self).byteset |-> bset &*& (*self).position |-> ?p &*& (*self).end |-> e0 &*&
                (*self).memory |-> ?m &*& (*self).memory_back |-> mb0 &*& struct_TwoWaySearcher_padding(self) &*&
                [fh]bytes(haystack as *u8, h, hb) &*& [fd]bytes(needle as *u8, n, nb) &*&
                1 <= n &*& needle_last == n - 1 &*& old_pos == p0 &*&
                // The two `for` loops' iterators (rustc names them `iter` and `iter_1`).
                iter |-?-> _ &*& iter_1.iter |-?-> _ &*&
                tw_fwd_ok(c, per, p, m, long_period, hb, nb) == true &*& p0 <= p;
            @*/
            // Check that we have room to search in
            // position + needle_last can not overflow if we assume slices
            // are bounded by isize's range.
            //@ if p + needle_last < h { bytes_open_elem(haystack as *u8, h, p + needle_last); } else { bytes_to_elems(haystack as *u8, h); }
            let tail_byte = match haystack.get(self.position + needle_last) {
                Some(&b) => b,
                None => {
                    //@ elems_to_bytes(haystack as *u8, h);
                    self.position = haystack.len();
                    return S::rejecting(old_pos, self.position);
                }
            };
            //@ bytes_close_elem(haystack as *u8, h, p + needle_last, hb);

            if S::use_early_reject() && old_pos != self.position {
                return S::rejecting(old_pos, self.position);
            }

            // Ref-creation proof for the read-only `&*self` reborrow passed to `byteset_contains`.
            //@ close_points_to(self);
            //@ let self_ref = precreate_ref(self);
            //@ init_ref_readonly(self_ref, 1/2);
            //@ open_points_to(self_ref);
            // Quickly skip by large portions unrelated to our substring
            if !self.byteset_contains(tail_byte) {
                //@ close_points_to(self_ref, 1/2);
                //@ end_ref_readonly(self_ref);
                //@ open_points_to(self);
                self.position += needle.len();
                if !long_period {
                    self.memory = 0;
                }
                continue 'search;
            }
            //@ close_points_to(self_ref, 1/2);
            //@ end_ref_readonly(self_ref);
            //@ open_points_to(self);

            //@ let w = take(n, drop(p, hb));
            // See if the right part of the needle matches
            let start =
                if long_period { self.crit_pos } else { cmp::max(self.crit_pos, self.memory) };
            // Ghost exit flag: VeriFast re-produces the loop's `ens` at every exit but keeps the exit
            // values of the locals the loop assigns, so the flag tells the two exits apart afterwards.
            //@ let mism1 = false;
            for i in start..needle.len() {
                // A loop specification (VeriFast moves it to the loop head, before `Range::next`). An
                // invariant here would stay after the binding of `i` and leak the range temporaries
                // (VeriFast's own test loop_inv_binding.rs, `for_inv_leaks_temporaries`).
                // `ens` covers both exits: the loop ends (position unchanged, nb[start..n] matched) or a
                // mismatch re-enters 'search (position grows, so p2 != p).
                /*@
                req thread_token(currentThread) &*& iter |-> ?it1 &*&
                    (*self).crit_pos |-> c &*& (*self).crit_pos_back |-> cb &*& (*self).period |-> per &*&
                    (*self).byteset |-> bset &*& (*self).position |-> p &*& (*self).end |-> e0 &*&
                    (*self).memory |-> m &*& (*self).memory_back |-> mb0 &*& struct_TwoWaySearcher_padding(self) &*&
                    [fh]bytes(haystack as *u8, h, hb) &*& [fd]bytes(needle as *u8, n, nb) &*&
                    1 <= n &*& needle_last == n - 1 &*& old_pos == p0 &*& p + n <= h &*&
                    it1.end == n &*& start <= it1.start &*& it1.start <= n &*&
                    tw_fwd_ok(c, per, p, m, long_period, hb, nb) == true &*& p0 <= p &*&
                    seg(w, start, it1.start) == seg(nb, start, it1.start) &*& !mism1;
                ens thread_token(currentThread) &*& iter |-> _ &*&
                    (*self).crit_pos |-> c &*& (*self).crit_pos_back |-> cb &*& (*self).period |-> per &*&
                    (*self).byteset |-> bset &*& (*self).position |-> ?p2 &*& (*self).end |-> e0 &*&
                    (*self).memory |-> ?m2 &*& (*self).memory_back |-> mb0 &*& struct_TwoWaySearcher_padding(self) &*&
                    [fh]bytes(haystack as *u8, h, hb) &*& [fd]bytes(needle as *u8, n, nb) &*&
                    tw_fwd_ok(c, per, p2, m2, long_period, hb, nb) == true &*& p0 <= p2 &*&
                    if mism1 { true } else { p2 == p && m2 == m && seg(w, start, n) == seg(nb, start, n) };
                @*/
                // SAFETY: on every iteration of `'search`, the `haystack.get(self.position + needle_last)`
                // check returned `Some`, so `self.position + needle_last < haystack.len()`.
                // Since `i < needle.len()` implies `i <= needle_last`, we have
                // `self.position + i < haystack.len()`.
                // Every path that mutates `self.position` below either returns or re-enters `'search`,
                // which re-runs the check before reaching the loop again.
                //@ bytes_open_at(needle as *u8, n, i);
                //@ bytes_open_elem(haystack as *u8, h, p + i);
                if needle[i] != unsafe { *haystack.get_unchecked(self.position + i) } {
                    //@ bytes_close_at(needle as *u8, n, i, nb);
                    //@ bytes_close_elem(haystack as *u8, h, p + i, hb);
                    self.position += i - self.crit_pos + 1;
                    if !long_period {
                        self.memory = 0;
                    }
                    //@ mism1 = true;
                    continue 'search;
                }
                //@ bytes_close_at(needle as *u8, n, i, nb);
                //@ bytes_close_elem(haystack as *u8, h, p + i, hb);
                //@ window_nth(hb, p, n, i);
                //@ seg_eq_snoc(w, nb, start, i);
            }

            // See if the left part of the needle matches
            let start = if long_period { 0 } else { self.memory };
            //@ let mism2 = false;
            for i in (start..self.crit_pos).rev() {
                // A loop specification, as for the right part. `iter_1` is rustc's name for this
                // loop's iterator. If start > c the range is empty and the loop ends at once.
                /*@
                req thread_token(currentThread) &*& iter_1.iter |-> ?it2 &*&
                    (*self).crit_pos |-> c &*& (*self).crit_pos_back |-> cb &*& (*self).period |-> per &*&
                    (*self).byteset |-> bset &*& (*self).position |-> p &*& (*self).end |-> e0 &*&
                    (*self).memory |-> m &*& (*self).memory_back |-> mb0 &*& struct_TwoWaySearcher_padding(self) &*&
                    [fh]bytes(haystack as *u8, h, hb) &*& [fd]bytes(needle as *u8, n, nb) &*&
                    1 <= n &*& needle_last == n - 1 &*& old_pos == p0 &*& p + n <= h &*&
                    // `start_1` is the second `start` (the first is still in scope under its own name).
                    it2.start == start_1 &*& it2.end <= c &*& (if start_1 <= c { start_1 <= it2.end } else { it2.end == c }) &*&
                    tw_fwd_ok(c, per, p, m, long_period, hb, nb) == true &*& p0 <= p &*&
                    seg(w, it2.end, c) == seg(nb, it2.end, c) &*&
                    seg(w, tw_right_start(c, m, long_period), n) == seg(nb, tw_right_start(c, m, long_period), n) &*& !mism2;
                ens thread_token(currentThread) &*& iter_1.iter |-> _ &*&
                    (*self).crit_pos |-> c &*& (*self).crit_pos_back |-> cb &*& (*self).period |-> per &*&
                    (*self).byteset |-> bset &*& (*self).position |-> ?p3 &*& (*self).end |-> e0 &*&
                    (*self).memory |-> ?m3 &*& (*self).memory_back |-> mb0 &*& struct_TwoWaySearcher_padding(self) &*&
                    [fh]bytes(haystack as *u8, h, hb) &*& [fd]bytes(needle as *u8, n, nb) &*&
                    tw_fwd_ok(c, per, p3, m3, long_period, hb, nb) == true &*& p0 <= p3 &*&
                    if mism2 { true } else { p3 == p && m3 == m && (if start_1 <= c { seg(w, start_1, c) == seg(nb, start_1, c) } else { true }) };
                @*/
                // SAFETY: on every iteration of `'search`, the `haystack.get(self.position + needle_last)`
                // check returned `Some`, so `self.position + needle_last < haystack.len()`.
                // Since `i < self.crit_pos <= needle.len()`, we have `i <= needle_last`, and thus
                // `self.position + i <= self.position + needle_last < haystack.len()`.
                // Every path that mutates `self.position` below either returns or re-enters `'search`,
                // which re-runs the check before reaching the loop again.
                // (`i_1` is rustc's name for this loop's `i`.)
                /*@
                if i_1 < n {
                    bytes_open_at(needle as *u8, n, i_1);
                    bytes_open_elem(haystack as *u8, h, p + i_1);
                }
                @*/
                if needle[i] != unsafe { *haystack.get_unchecked(self.position + i) } {
                    //@ bytes_close_at(needle as *u8, n, i_1, nb);
                    //@ bytes_close_elem(haystack as *u8, h, p + i_1, hb);
                    /*@
                    if !long_period {
                        seg_eq_join(w, nb, i_1 + 1, c, n);
                        window_shift(hb, nb, p, per, i_1);
                    }
                    @*/
                    self.position += self.period;
                    if !long_period {
                        self.memory = needle.len() - self.period;
                    }
                    //@ mism2 = true;
                    continue 'search;
                }
                //@ bytes_close_at(needle as *u8, n, i_1, nb);
                //@ bytes_close_elem(haystack as *u8, h, p + i_1, hb);
                //@ window_nth(hb, p, n, i_1);
                //@ seg_eq_cons(w, nb, i_1, c);
            }

            /*@
            if long_period {
                seg_eq_join(w, nb, 0, c, n);
            } else {
                if m == 0 || h < p + n {
                } else {
                    window_memory(hb, nb, p, m);
                }
                if c < m {
                    seg_eq_join(w, nb, 0, m, n);
                } else {
                    seg_eq_join(w, nb, m, c, n);
                    if m != 0 { seg_eq_join(w, nb, 0, m, n); }
                }
            }
            @*/
            //@ window_full(hb, nb, p);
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
    // As for `next`, `next_back` is safe only under C (`self.end - needle.len() + i`,
    // `self.end -= self.crit_pos_back - i`, `self.end -= self.period`), so it is `unsafe fn` in the verified
    // copy with the explicit contract below; the refinement checker allows this for a private function.
    unsafe fn next_back<S>(&mut self, haystack: &[u8], needle: &[u8], long_period: bool) -> S::Output
    where
        S: TwoWayStrategy,
    /*@
    req thread_token(currentThread) &*&
        (*self).crit_pos |-> ?c &*& (*self).crit_pos_back |-> ?cb &*& (*self).period |-> ?per &*&
        (*self).byteset |-> ?bset &*& (*self).position |-> ?p0 &*& (*self).end |-> ?e0 &*&
        (*self).memory |-> ?m0 &*& (*self).memory_back |-> ?mb0 &*& struct_TwoWaySearcher_padding(self) &*&
        [?fh]bytes(haystack as *u8, haystack.len(), ?hb) &*& [?fd]bytes(needle as *u8, needle.len(), ?nb) &*&
        tw_bwd_ok(cb, per, e0, mb0, long_period, hb, nb) == true &*&
        0 <= haystack.len() &*& haystack.len() <= isize::MAX &*& 0 <= needle.len() &*& needle.len() <= isize::MAX;
    @*/
    /*@
    ens thread_token(currentThread) &*&
        (*self).crit_pos |-> c &*& (*self).crit_pos_back |-> cb &*& (*self).period |-> per &*&
        (*self).byteset |-> bset &*& (*self).position |-> p0 &*& (*self).end |-> ?e1 &*&
        (*self).memory |-> m0 &*& (*self).memory_back |-> ?mb1 &*& struct_TwoWaySearcher_padding(self) &*&
        [fh]bytes(haystack as *u8, haystack.len(), hb) &*& [fd]bytes(needle as *u8, needle.len(), nb) &*&
        < <S as str::pattern::TwoWayStrategy>::Output>.own(currentThread, result) &*&
        tw_bwd_ok(cb, per, e1, mb1, long_period, hb, nb) == true &*& e1 <= e0 &*&
        // What was returned (the mirror of `next`'s). A match starts at the new end;
        // a reject is (e1, e0) and, unless the window no longer fits (e1 == 0), comes from an
        // early-rejecting strategy.
        [_](< <S as str::pattern::TwoWayStrategy>::Output>.tw_view)(result, ?v) &*&
        match v {
            tw_match(a, b) => 0 <= a &*& b == a + needle.len() &*& a == e1 &*& b <= haystack.len() &*& take(needle.len(), drop(a, hb)) == nb,
            tw_reject(a, b) => a == e1 &*& b == e0 &*&
                (long_period || mb1 == needle.len() || a == e0 || a == 0 || nth(a, hb) == nth(needle.len() - per, nb)) == true &*&
                if a == 0 { true } else { [_](<S>.tw_early)(true) }
        };
    @*/
    //@ on_unwind_ens false;
    {
        //@ let h = haystack.len();
        //@ let n = needle.len();
        //@ bytes_length(haystack as *u8, h);
        //@ bytes_length(needle as *u8, n);
        // `next_back()` uses `self.end` as its cursor -- so that `next()` and `next_back()`
        // are independent.
        let old_end = self.end;
        'search: loop {
            /*@
            inv thread_token(currentThread) &*&
                (*self).crit_pos |-> c &*& (*self).crit_pos_back |-> cb &*& (*self).period |-> per &*&
                (*self).byteset |-> bset &*& (*self).position |-> p0 &*& (*self).end |-> ?e &*&
                (*self).memory |-> m0 &*& (*self).memory_back |-> ?mb &*& struct_TwoWaySearcher_padding(self) &*&
                [fh]bytes(haystack as *u8, h, hb) &*& [fd]bytes(needle as *u8, n, nb) &*&
                old_end == e0 &*&
                // The two `for` loops' iterators (rustc names them `iter` and `iter_1`).
                iter.iter |-?-> _ &*& iter_1 |-?-> _ &*&
                tw_bwd_ok(cb, per, e, mb, long_period, hb, nb) == true &*& e <= e0 &*&
                // After a right-part shift the byte at the end is the needle's byte n - per.
                (long_period || mb == n || e == e0 || e < n || nth(e, hb) == nth(n - per, nb)) == true;
            @*/
            // Check that we have room to search in
            // end - needle.len() will wrap around when there is no more room,
            // but due to slice length limits it can never wrap all the way back
            // into the length of haystack.
            //@ if n <= e { bytes_open_elem(haystack as *u8, h, e - n); } else { bytes_to_elems(haystack as *u8, h); }
            let front_byte = match haystack.get(self.end.wrapping_sub(needle.len())) {
                Some(&b) => b,
                None => {
                    //@ elems_to_bytes(haystack as *u8, h);
                    self.end = 0;
                    return S::rejecting(0, old_end);
                }
            };
            //@ bytes_close_elem(haystack as *u8, h, e - n, hb);

            if S::use_early_reject() && old_end != self.end {
                return S::rejecting(self.end, old_end);
            }

            // Ref-creation proof for the read-only `&*self` reborrow passed to `byteset_contains`.
            //@ close_points_to(self);
            //@ let self_ref = precreate_ref(self);
            //@ init_ref_readonly(self_ref, 1/2);
            //@ open_points_to(self_ref);
            // Quickly skip by large portions unrelated to our substring
            if !self.byteset_contains(front_byte) {
                //@ close_points_to(self_ref, 1/2);
                //@ end_ref_readonly(self_ref);
                //@ open_points_to(self);
                self.end -= needle.len();
                if !long_period {
                    self.memory_back = needle.len();
                }
                continue 'search;
            }
            //@ close_points_to(self_ref, 1/2);
            //@ end_ref_readonly(self_ref);
            //@ open_points_to(self);

            //@ let w = take(n, drop(e - n, hb));
            // See if the left part of the needle matches
            let crit = if long_period {
                self.crit_pos_back
            } else {
                cmp::min(self.crit_pos_back, self.memory_back)
            };
            // Ghost exit flag, as in `next`.
            //@ let misl = false;
            for i in (0..crit).rev() {
                // A loop specification (moved by VeriFast to the loop head), as in `next`.
                /*@
                req thread_token(currentThread) &*& iter.iter |-> ?it &*&
                    (*self).crit_pos |-> c &*& (*self).crit_pos_back |-> cb &*& (*self).period |-> per &*&
                    (*self).byteset |-> bset &*& (*self).position |-> p0 &*& (*self).end |-> e &*&
                    (*self).memory |-> m0 &*& (*self).memory_back |-> mb &*& struct_TwoWaySearcher_padding(self) &*&
                    [fh]bytes(haystack as *u8, h, hb) &*& [fd]bytes(needle as *u8, n, nb) &*&
                    old_end == e0 &*& n <= e &*& 0 <= crit &*& crit <= cb &*&
                    it.start == 0 &*& 0 <= it.end &*& it.end <= crit &*&
                    tw_bwd_ok(cb, per, e, mb, long_period, hb, nb) == true &*& e <= e0 &*&
                    seg(w, it.end, crit) == seg(nb, it.end, crit) &*& !misl;
                ens thread_token(currentThread) &*& iter.iter |-> _ &*&
                    (*self).crit_pos |-> c &*& (*self).crit_pos_back |-> cb &*& (*self).period |-> per &*&
                    (*self).byteset |-> bset &*& (*self).position |-> p0 &*& (*self).end |-> ?e2 &*&
                    (*self).memory |-> m0 &*& (*self).memory_back |-> ?mb2 &*& struct_TwoWaySearcher_padding(self) &*&
                    [fh]bytes(haystack as *u8, h, hb) &*& [fd]bytes(needle as *u8, n, nb) &*&
                    tw_bwd_ok(cb, per, e2, mb2, long_period, hb, nb) == true &*& e2 <= e0 &*&
                    if misl { (long_period || mb2 == n) == true } else { e2 == e && mb2 == mb && seg(w, 0, crit) == seg(nb, 0, crit) };
                @*/
                // SAFETY: On every iteration of `'search`, `haystack.get(self.end.wrapping_sub(needle.len()))`
                //   returned `Some`, so `self.end >= needle.len()` and `self.end - needle.len() < haystack.len()`.
                //   Since `self.end <= haystack.len()` and `i < needle.len()`, we have
                //   `self.end - needle.len() + i < self.end <= haystack.len()`, so
                //   `haystack.get_unchecked(self.end - needle.len() + i)` is safe.
                // - The path that mutates `self.end` either re-enters `'search`, which re-runs the checks
                //   before reaching this loop again, or returns on match, so the invariant holds.
                //@ bytes_open_at(needle as *u8, n, i);
                //@ bytes_open_elem(haystack as *u8, h, e - n + i);
                if needle[i] != unsafe { *haystack.get_unchecked(self.end - needle.len() + i) } {
                    //@ bytes_close_at(needle as *u8, n, i, nb);
                    //@ bytes_close_elem(haystack as *u8, h, e - n + i, hb);
                    self.end -= self.crit_pos_back - i;
                    if !long_period {
                        self.memory_back = needle.len();
                    }
                    //@ misl = true;
                    continue 'search;
                }
                //@ bytes_close_at(needle as *u8, n, i, nb);
                //@ bytes_close_elem(haystack as *u8, h, e - n + i, hb);
                //@ window_nth(hb, e - n, n, i);
                //@ seg_eq_cons(w, nb, i, crit);
            }

            // See if the right part of the needle matches
            let needle_end = if long_period { needle.len() } else { self.memory_back };
            //@ let misr = false;
            for i in self.crit_pos_back..needle_end {
                // A loop specification, as for the left part. `iter_1` is rustc's name for this loop's
                // iterator and `i_1` for its `i`.
                /*@
                req thread_token(currentThread) &*& iter_1 |-> ?itr &*&
                    (*self).crit_pos |-> c &*& (*self).crit_pos_back |-> cb &*& (*self).period |-> per &*&
                    (*self).byteset |-> bset &*& (*self).position |-> p0 &*& (*self).end |-> e &*&
                    (*self).memory |-> m0 &*& (*self).memory_back |-> mb &*& struct_TwoWaySearcher_padding(self) &*&
                    [fh]bytes(haystack as *u8, h, hb) &*& [fd]bytes(needle as *u8, n, nb) &*&
                    old_end == e0 &*& n <= e &*& 0 <= needle_end &*& needle_end <= n &*&
                    itr.end == needle_end &*& cb <= itr.start &*&
                    (if cb <= needle_end { itr.start <= needle_end } else { itr.start == cb }) &*&
                    tw_bwd_ok(cb, per, e, mb, long_period, hb, nb) == true &*& e <= e0 &*&
                    seg(w, 0, crit) == seg(nb, 0, crit) &*&
                    seg(w, cb, itr.start) == seg(nb, cb, itr.start) &*& !misr;
                ens thread_token(currentThread) &*& iter_1 |-> _ &*&
                    (*self).crit_pos |-> c &*& (*self).crit_pos_back |-> cb &*& (*self).period |-> per &*&
                    (*self).byteset |-> bset &*& (*self).position |-> p0 &*& (*self).end |-> ?e3 &*&
                    (*self).memory |-> m0 &*& (*self).memory_back |-> ?mb3 &*& struct_TwoWaySearcher_padding(self) &*&
                    [fh]bytes(haystack as *u8, h, hb) &*& [fd]bytes(needle as *u8, n, nb) &*&
                    tw_bwd_ok(cb, per, e3, mb3, long_period, hb, nb) == true &*& e3 <= e0 &*&
                    if misr { (long_period || mb3 == n || e3 < n || nth(e3, hb) == nth(n - per, nb)) == true } else {
                        e3 == e && mb3 == mb &&
                        (if cb <= needle_end { seg(w, cb, needle_end) == seg(nb, cb, needle_end) } else { true })
                    };
                @*/
                // SAFETY: The same `self.end - needle.len() + i < haystack.len()` argument as the
                // left-part loop applies: the `haystack.get(self.end.wrapping_sub(needle.len()))`
                // check at the top of `'search` established the bound for this iteration, and
                // every mutation of `self.end` is followed by `continue 'search` (which re-runs
                // the check) or a `return` (which exits before any further unsafe access).
                //@ bytes_open_at(needle as *u8, n, i_1);
                //@ bytes_open_elem(haystack as *u8, h, e - n + i_1);
                if needle[i] != unsafe { *haystack.get_unchecked(self.end - needle.len() + i) } {
                    //@ bytes_close_at(needle as *u8, n, i_1, nb);
                    //@ bytes_close_elem(haystack as *u8, h, e - n + i_1, hb);
                    //@ if !long_period && n <= e - per { window_shift_back(hb, nb, e, per, cb); }
                    self.end -= self.period;
                    if !long_period {
                        self.memory_back = self.period;
                    }
                    //@ misr = true;
                    continue 'search;
                }
                //@ bytes_close_at(needle as *u8, n, i_1, nb);
                //@ bytes_close_elem(haystack as *u8, h, e - n + i_1, hb);
                //@ window_nth(hb, e - n, n, i_1);
                //@ seg_eq_snoc(w, nb, cb, i_1);
            }

            /*@
            if long_period {
                seg_eq_join(w, nb, 0, cb, n);
            } else if cb <= mb {
                if mb < n {
                    window_memory_back(hb, nb, e, mb);
                    seg_eq_join(w, nb, cb, mb, n);
                }
                seg_eq_join(w, nb, 0, cb, n);
            } else {
                window_memory_back(hb, nb, e, mb);
                seg_eq_join(w, nb, 0, mb, n);
            }
            @*/
            //@ window_full(hb, nb, e - n);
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
    fn maximal_suffix(arr: &[u8], order_greater: bool) -> (usize, usize)
    //@ req [?f]bytes(arr as *u8, arr.len(), ?bs);
    /*@
    ens [f]bytes(arr as *u8, arr.len(), bs) &*& result.1 >= 1 &*& (arr.len() <= 0 || result.0 + result.1 <= arr.len()) &*&
        // OWED support: the suffix at result.0 has period result.1 and beats every earlier suffix.
        (arr.len() <= 0 || is_period(drop(result.0, bs), result.1) &&
            all_in((loses_to)(order_greater, bs, result.0), result.0 - 1, take(result.0, bs)));
    @*/
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        assert [?q]lifetime_token(?k);
        open slice_share::<u8>()(k, _t, arr);
        let qp = open_u8_slice_share(k, _t, arr as *u8, arr.len(), q);
        let outcome = call();
        match outcome {
            unwinding => {}
            returning(r) => {
                close_u8_slice_share(k, arr as *u8, arr.len());
                close_tuple_2_usize_own(_t, r);
            }
        }
    }
    @*/
    {
        let mut left = 0; // Corresponds to i in the paper
        let mut right = 1; // Corresponds to j in the paper
        let mut offset = 0; // Corresponds to k in the paper, but starting at 0
        // to match 0-based indexing.
        let mut period = 1; // Corresponds to p in the paper
        //@ let n = arr.len();
        //@ open [f]bytes(arr as *u8, n, bs);
        //@ if 0 < n { ino_start(bs, order_greater); }

        // Proof rewrite (checked by the refinement checker): std's
        // `while let Some(&a) = arr.get(right + offset) { .. }` is written as `loop` + `let .. else`,
        // so that the loop invariant can be placed at the loop head.
        loop {
            //@ inv (if n <= 0 { true } else { [f](arr as *u8)[..n] |-> bs }) &*& lifetime_token(func_lft) &*& n == arr.len() &*& 0 <= left &*& left < right &*& 0 <= offset &*& offset < period &*& period <= right - left &*& (n <= 0 && right == 1 && offset == 0 || right <= n) &*& (n <= 0 || ino(order_greater, bs, left, right, offset, period));
            //@ let i = right + offset;
            /*@
            if i < n {
                array_open_elem(arr as *u8, n, i);
            } else {
                close [f]std::slice::elems_or_empty::<u8>(arr as *u8, n, bs);
            }
            @*/
            let Some(&a) = arr.get(right + offset) else { /*@ open std::slice::elems_or_empty::<u8>(arr as *u8, n, bs); @*/ break };
            //@ array_close_elem(arr as *u8, n, i);
            // `left` will be inbounds when `right` is.
            let b = arr[left + offset];
            //@ drop_n_plus_one(i, bs);
            if (a < b && !order_greater) || (a > b && order_greater) {
                //@ ino_arm2(bs, order_greater, left, right, offset, period);
                // Suffix is smaller, period is entire prefix so far.
                right += offset + 1;
                offset = 0;
                period = right - left;
            } else if a == b {
                // Advance through repetition of the current period.
                if offset + 1 == period {
                    //@ ino_arm3(bs, order_greater, left, right, offset, period);
                    right += offset + 1;
                    offset = 0;
                } else {
                    //@ ino_arm4(bs, order_greater, left, right, offset, period);
                    offset += 1;
                }
            } else {
                //@ if order_greater { assert a < b; } else { assert b < a; }
                //@ ino_arm5(bs, order_greater, left, right, offset, period);
                // Suffix is larger, start over from current location.
                left = right;
                right += 1;
                offset = 0;
                period = 1;
            }
        }
        //@ if 0 < n { ino_stop(bs, order_greater, left, right, offset, period); }
        //@ close [f]bytes(arr as *u8, n, bs);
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
    fn reverse_maximal_suffix(arr: &[u8], known_period: usize, order_greater: bool) -> usize
    //@ req [?f]bytes(arr as *u8, arr.len(), ?bs);
    /*@
    ens [f]bytes(arr as *u8, arr.len(), bs) &*& (arr.len() <= 0 && result == 0 || result < arr.len()) &*&
        // OWED support: when the needle has period known_period, |v'| = result < known_period.
        (arr.len() <= 0 || known_period < 1 || arr.len() < known_period || !is_period(bs, known_period) ||
         result < known_period);
    @*/
    // Only the `debug_assert!` can panic, and only if known_period is 0, or is in range and not a period of the slice.
    // `TwoWaySearcher::new` never calls it like that.
    /*@
    on_unwind_ens [f]bytes(arr as *u8, arr.len(), bs) &*&
        known_period < 1 || 0 < arr.len() && known_period <= arr.len() && !is_period(bs, known_period);
    @*/
    /*@
    safety_proof {
        assert [?q]lifetime_token(?k);
        open slice_share::<u8>()(k, _t, arr);
        let qp = open_u8_slice_share(k, _t, arr as *u8, arr.len(), q);
        let outcome = call();
        close_u8_slice_share(k, arr as *u8, arr.len());
    }
    @*/
    {
        let mut left = 0; // Corresponds to i in the paper
        let mut right = 1; // Corresponds to j in the paper
        let mut offset = 0; // Corresponds to k in the paper, but starting at 0
        // to match 0-based indexing.
        let mut period = 1; // Corresponds to p in the paper
        let n = arr.len();
        //@ open [f]bytes(arr as *u8, n, bs);
        //@ length_reverse_(bs);
        //@ if 0 < n { ino_start(reverse(bs), order_greater); }

        while right + offset < n {
            //@ inv (if n <= 0 { true } else { [f](arr as *u8)[..n] |-> bs }) &*& lifetime_token(func_lft) &*& n == arr.len() &*& 0 <= n &*& 0 <= left &*& left < right &*& right <= n + 1 &*& (n == 0 || left < n) &*& 0 <= offset &*& 1 <= period &*& right + offset < n &*& length(reverse(bs)) == n &*& (n <= 0 || ino(order_greater, reverse(bs), left, right, offset, period));
            let a = arr[n - (1 + right + offset)];
            let b = arr[n - (1 + left + offset)];
            //@ nth_reverse_(bs, right + offset);
            //@ nth_reverse_(bs, left + offset);
            if (a < b && !order_greater) || (a > b && order_greater) {
                //@ ino_arm2(reverse(bs), order_greater, left, right, offset, period);
                // Suffix is smaller, period is entire prefix so far.
                right += offset + 1;
                offset = 0;
                period = right - left;
            } else if a == b {
                // Advance through repetition of the current period.
                if offset + 1 == period {
                    //@ ino_arm3(reverse(bs), order_greater, left, right, offset, period);
                    right += offset + 1;
                    offset = 0;
                } else {
                    //@ ino_arm4(reverse(bs), order_greater, left, right, offset, period);
                    offset += 1;
                }
            } else {
                //@ if order_greater { assert a < b; } else { assert b < a; }
                //@ ino_arm5(reverse(bs), order_greater, left, right, offset, period);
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
        //@ close [f]bytes(arr as *u8, n, bs);
        /*@
        if 0 < n && 1 <= known_period && known_period <= n && is_period(bs, known_period) {
            period_reverse(bs, known_period);
            period_least(reverse(bs), order_greater, left, right, offset, period, known_period);
        }
        @*/
        debug_assert!(period <= known_period);
        /*@
        if 0 < n && 1 <= known_period && known_period <= n && is_period(bs, known_period) {
            period_reverse(bs, known_period);
            short_lemma(reverse(bs), order_greater, left, known_period);
        }
        @*/
        left
    }
}

// TwoWayStrategy allows the algorithm to either skip non-matches as quickly
// as possible, or to work in a mode where it emits Rejects relatively quickly.
/*@
// What a strategy's functions return, per strategy, as crate-level type predicates.
// `<S>.tw_early` is indexed by the strategy, `<Output>.tw_view` by its Output type. Generic code cannot
// open, close or forge them; only the type_pred_defs below (after the two enums) give their meaning.
inductive tw_step = tw_match(usize, usize) | tw_reject(usize, usize);

type_pred_decl <Self>.tw_early : pred(bool);
type_pred_decl <Self>.tw_view : pred(Self, str::pattern::tw_step);
@*/
trait TwoWayStrategy {
    type Output;
    unsafe fn use_early_reject() -> bool;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& [_](<Self>.tw_early)(result);
    //@ on_unwind_ens false;
    unsafe fn rejecting(a: usize, b: usize) -> Self::Output;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& < <Self as str::pattern::TwoWayStrategy>::Output>.own(currentThread, result) &*& [_](< <Self as str::pattern::TwoWayStrategy>::Output>.tw_view)(result, str::pattern::tw_reject(a, b));
    //@ on_unwind_ens false;
    unsafe fn matching(a: usize, b: usize) -> Self::Output;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& < <Self as str::pattern::TwoWayStrategy>::Output>.own(currentThread, result) &*& [_](< <Self as str::pattern::TwoWayStrategy>::Output>.tw_view)(result, str::pattern::tw_match(a, b));
    //@ on_unwind_ens false;
}

/// Skip to match intervals as quickly as possible
enum MatchOnly {}

/*@
pred mo_early(er: bool) = er == false;
pred ram_early(er: bool) = er == true;
pred opt_view(r: std::option::Option<(usize, usize)>, v: tw_step) =
    match v { tw_match(a, b) => r == std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: a, 1: b }), tw_reject(a, b) => r == std::option::Option::None };
pred step_view(r: SearchStep, v: tw_step) =
    match v { tw_match(a, b) => r == SearchStep::Match(a, b), tw_reject(a, b) => r == SearchStep::Reject(a, b) };
type_pred_def <MatchOnly>.tw_early = mo_early;
type_pred_def <std::option::Option<(usize, usize)>>.tw_view = opt_view;
@*/

impl TwoWayStrategy for MatchOnly {
    type Output = Option<(usize, usize)>;

    #[inline]
    unsafe fn use_early_reject() -> bool
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& [_](<MatchOnly>.tw_early)(result);
    //@ on_unwind_ens false;
    {
        //@ close mo_early(false);
        //@ leak mo_early(false);
        false
    }
    #[inline]
    unsafe fn rejecting(_a: usize, _b: usize) -> Self::Output
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& <std::option::Option<(usize, usize)>>.own(currentThread, result) &*& [_](<std::option::Option<(usize, usize)>>.tw_view)(result, tw_reject(_a, _b));
    //@ on_unwind_ens false;
    {
        //@ close <std::option::Option<(usize, usize)>>.own(currentThread, std::option::Option::None);
        //@ close opt_view(std::option::Option::None, tw_reject(_a, _b));
        //@ leak opt_view(_, _);
        None
    }
    #[inline]
    unsafe fn matching(a: usize, b: usize) -> Self::Output
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& <std::option::Option<(usize, usize)>>.own(currentThread, result) &*& [_](<std::option::Option<(usize, usize)>>.tw_view)(result, tw_match(a, b));
    //@ on_unwind_ens false;
    {
        //@ close_tuple_2_usize_own(currentThread, std_tuple_2_::<usize, usize> { 0: a, 1: b });
        //@ close <std::option::Option<(usize, usize)>>.own(currentThread, std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: a, 1: b }));
        //@ close opt_view(std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: a, 1: b }), tw_match(a, b));
        //@ leak opt_view(_, _);
        Some((a, b))
    }
}

/// Emit Rejects regularly
enum RejectAndMatch {}

/*@
type_pred_def <RejectAndMatch>.tw_early = ram_early;
type_pred_def <SearchStep>.tw_view = step_view;
@*/

impl TwoWayStrategy for RejectAndMatch {
    type Output = SearchStep;

    #[inline]
    unsafe fn use_early_reject() -> bool
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& [_](<RejectAndMatch>.tw_early)(result);
    //@ on_unwind_ens false;
    {
        //@ close ram_early(true);
        //@ leak ram_early(true);
        true
    }
    #[inline]
    unsafe fn rejecting(a: usize, b: usize) -> Self::Output
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& <SearchStep>.own(currentThread, result) &*& [_](<SearchStep>.tw_view)(result, tw_reject(a, b));
    //@ on_unwind_ens false;
    {
        //@ close SearchStep_own(currentThread, SearchStep::Reject(a, b));
        //@ close step_view(SearchStep::Reject(a, b), tw_reject(a, b));
        //@ leak step_view(_, _);
        SearchStep::Reject(a, b)
    }
    #[inline]
    unsafe fn matching(a: usize, b: usize) -> Self::Output
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& <SearchStep>.own(currentThread, result) &*& [_](<SearchStep>.tw_view)(result, tw_match(a, b));
    //@ on_unwind_ens false;
    {
        //@ close SearchStep_own(currentThread, SearchStep::Match(a, b));
        //@ close step_view(SearchStep::Match(a, b), tw_match(a, b));
        //@ leak step_view(_, _);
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
