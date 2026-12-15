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

/* 
lem init_str_ref_readonly(p: *u8)
    req slice_ref_init_perm::<u8>(p, ?x, ?n) &*& [?f]array::<u8>(x, n, ?vs) &*& 0 <= n;
    ens str_ref_readonly_end_token(p, x, n, f/2) &*& [f/2]array::<u8>(x, n, vs) &*& [f/2]array::<u8>(p, n, vs) &*&
        slice_ref_initialized::<u8>(p, n);
{
    open slice_ref_init_perm::<u8>(p, x, n);
    open [f]array::<u8>(x, n, vs);
    assert pointer_within_limits(ref_origin(p)) == pointer_within_limits(p);
    assert pointer_within_limits(ref_origin(x)) == pointer_within_limits(x);
    if n > 0 {
        init_ref_readonly::<u8>(p, 1/2);
        init_str_ref_readonly(p + 1);
    }
    close [f/2]array::<u8>(x, n, vs);
    close [f/2]array::<u8>(p, n, vs);
    close slice_ref_initialized::<u8>(p, n);
    close str_ref_readonly_end_token(p, x, n, f/2);
}

lem end_str_ref_readonly(p: *u8)
    req str_ref_readonly_end_token(p, ?x, ?n, ?f) &*& [f]array::<u8>(p, n, ?vs) &*& slice_ref_initialized::<u8>(p, n) &*& 0 <= n;
    ens [f]array::<u8>(x, n, vs);
{
    open str_ref_readonly_end_token(p, x, n, f);
    open slice_ref_initialized::<u8>(p, n);
    open [f]array::<u8>(p, n, vs);
    assert pointer_within_limits(ref_origin(p)) == pointer_within_limits(p);
    assert pointer_within_limits(ref_origin(x)) == pointer_within_limits(x);
    if n > 0 {
        end_ref_readonly::<u8>(p);
        end_str_ref_readonly(p + 1);
    }
    close [f]array::<u8>(x, n, vs);
}
@*/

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
    //  req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    /* 
    ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <str::pattern::SearchStep>.own(t, result) &*&
        (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& [_](<Self>.hay)(s0)(?hb) &*& step_ok(result, hb) == true;
    @*/
    //  on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& (<Self>.hay)(s1) == (<Self>.hay)(s0);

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
    //  req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    /* 
    ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <std::option::Option<(usize, usize)>>.own(t, result) &*&
        (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& [_](<Self>.hay)(s0)(?hb) &*&
        match result {
            Option::None => true,
            Option::Some(p) => p.0 <= p.1 &*& p.1 <= length(hb) &*& is_char_boundary(hb, p.0) == true &*& is_char_boundary(hb, p.1) == true
        };
    @*/
    //  on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& (<Self>.hay)(s1) == (<Self>.hay)(s0);
    {
        //  close SearchStep_own(t, SearchStep::Done);
        loop {
            //  inv thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s &*& <Self>.own(t, s) &*& SearchStep_own(t, ?prev) &*& (<Self>.hay)(s) == (<Self>.hay)(s0);
            //  leak SearchStep_own(t, prev);
            match self.next() {
                SearchStep::Match(a, b) => return Some((a, b))/*  { leak SearchStep_own(t, _); close_tuple_2_usize_own(t, std_tuple_2_::<usize, usize> { 0: a, 1: b }); close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: a, 1: b })); } @*/,
                SearchStep::Done => return None/*  { leak SearchStep_own(t, _); close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::None); } @*/,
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
    //  req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    /* 
    ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <std::option::Option<(usize, usize)>>.own(t, result) &*&
        (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& [_](<Self>.hay)(s0)(?hb) &*&
        match result {
            Option::None => true,
            Option::Some(p) => p.0 <= p.1 &*& p.1 <= length(hb) &*& is_char_boundary(hb, p.0) == true &*& is_char_boundary(hb, p.1) == true
        };
    @*/
    //  on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& (<Self>.hay)(s1) == (<Self>.hay)(s0);
    {
        //  close SearchStep_own(t, SearchStep::Done);
        loop {
            //  inv thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s &*& <Self>.own(t, s) &*& SearchStep_own(t, ?prev) &*& (<Self>.hay)(s) == (<Self>.hay)(s0);
            //  leak SearchStep_own(t, prev);
            match self.next() {
                SearchStep::Reject(a, b) => return Some((a, b))/*  { leak SearchStep_own(t, _); close_tuple_2_usize_own(t, std_tuple_2_::<usize, usize> { 0: a, 1: b }); close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: a, 1: b })); } @*/,
                SearchStep::Done => return None/*  { leak SearchStep_own(t, _); close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::None); } @*/,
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
    //  req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    /* 
    ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <str::pattern::SearchStep>.own(t, result) &*&
        (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& [_](<Self>.hay)(s0)(?hb) &*& step_ok(result, hb) == true;
    @*/
    //  on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& (<Self>.hay)(s1) == (<Self>.hay)(s0);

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
    //  req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    /* 
    ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <std::option::Option<(usize, usize)>>.own(t, result) &*&
        (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& [_](<Self>.hay)(s0)(?hb) &*&
        match result {
            Option::None => true,
            Option::Some(p) => p.0 <= p.1 &*& p.1 <= length(hb) &*& is_char_boundary(hb, p.0) == true &*& is_char_boundary(hb, p.1) == true
        };
    @*/
    //  on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& (<Self>.hay)(s1) == (<Self>.hay)(s0);
    {
        //  close SearchStep_own(t, SearchStep::Done);
        loop {
            //  inv thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s &*& <Self>.own(t, s) &*& SearchStep_own(t, ?prev) &*& (<Self>.hay)(s) == (<Self>.hay)(s0);
            //  leak SearchStep_own(t, prev);
            match self.next_back() {
                SearchStep::Match(a, b) => return Some((a, b))/*  { leak SearchStep_own(t, _); close_tuple_2_usize_own(t, std_tuple_2_::<usize, usize> { 0: a, 1: b }); close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: a, 1: b })); } @*/,
                SearchStep::Done => return None/*  { leak SearchStep_own(t, _); close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::None); } @*/,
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
    //  req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    /* 
    ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <std::option::Option<(usize, usize)>>.own(t, result) &*&
        (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& [_](<Self>.hay)(s0)(?hb) &*&
        match result {
            Option::None => true,
            Option::Some(p) => p.0 <= p.1 &*& p.1 <= length(hb) &*& is_char_boundary(hb, p.0) == true &*& is_char_boundary(hb, p.1) == true
        };
    @*/
    //  on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& (<Self>.hay)(s1) == (<Self>.hay)(s0);
    {
        //  close SearchStep_own(t, SearchStep::Done);
        loop {
            //  inv thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s &*& <Self>.own(t, s) &*& SearchStep_own(t, ?prev) &*& (<Self>.hay)(s) == (<Self>.hay)(s0);
            //  leak SearchStep_own(t, prev);
            match self.next_back() {
                SearchStep::Reject(a, b) => return Some((a, b))/*  { leak SearchStep_own(t, _); close_tuple_2_usize_own(t, std_tuple_2_::<usize, usize> { 0: a, 1: b }); close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: a, 1: b })); } @*/,
                SearchStep::Done => return None/*  { leak SearchStep_own(t, _); close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::None); } @*/,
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
    fn utf8_size(&self) -> usize
    //@ req [?f](*self).utf8_size |-> ?n;
    //@ ens [f](*self).utf8_size |-> n &*& result == n;
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        assert [?q]lifetime_token(?k);
        let fq = char_share_read(k, _t, self, q);
        let r = call();
        match r {
            returning(value) => {
                char_share_unread(k, self);
                close usize_own(_t, value);
            }
            unwinding => {}
        }
    }
    @*/
    {
        self.utf8_size.into()
    }
}

/*@

// Preserve the explicitly supplied fraction when one adjacent piece is empty.
// This avoids choosing a larger merged empty-array fraction during inference.
lem join_bytes_exact(p: *u8, n: usize, m: usize, f: real)
    req [f]array::<u8>(p, n, ?xs) &*& [f]array::<u8>(p + n, m, ?ys);
    ens [f]array::<u8>(p, n + m, append(xs, ys));
{
    if n == 0 {
        open [f]array::<u8>(p, n, xs);
    } else if m == 0 {
        open [f]array::<u8>(p + n, m, ys);
        append_nil(xs);
    } else {
        array_join(p);
    }
}

// Challenge 20, invariant C on CharSearcher (its type invariant, as the struct's `own` predicate).
fix char_searcher_ok<'a>(s: CharSearcher<'a>, hb: list<u8>) -> bool {
    s.finger <= s.finger_back && s.finger_back <= length(hb) &&
    is_char_boundary(hb, s.finger) && is_char_boundary(hb, s.finger_back) &&
    1 <= s.utf8_size && s.utf8_size <= 4 &&
    s.utf8_size == char_len_utf8(s.needle) &&
    take(s.utf8_size, Array_elems(s.utf8_encoded)) == char_utf8(s.needle) &&
    is_valid_utf8(char_utf8(s.needle)) &&
    utf8_seq_len(head(char_utf8(s.needle))) == s.utf8_size
}

pred<'a> <CharSearcher<'a>>.own(t, s) =
    [_]str_bytes('a, s.haystack, ?hb) &*& char_searcher_ok(s, hb) == true;

// Shared CharSearcher: read access for utf8_size and haystack, with persistent
// original-haystack bytes. The share is a fractured borrow of its points-to.
pred<'a> <CharSearcher<'a>>.share(k, t, l) = [_]exists::<CharSearcher<'a>>(?s) &*& [_]frac_borrow(k, mk_points_to(l, s)) &*& [_]str_bytes('a, s.haystack, ?hb);

lem CharSearcher_share_mono<'a>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *CharSearcher<'a>)
    req lifetime_inclusion(k1, k) == true &*& [_]CharSearcher_share::<'a>(k, t, l);
    ens [_]CharSearcher_share::<'a>(k1, t, l);
{
    open CharSearcher_share::<'a>(k, t, l);
    assert [_]exists::<CharSearcher<'a>>(?s);
    frac_borrow_mono(k, k1, mk_points_to(l, s));
    close CharSearcher_share::<'a>(k1, t, l);
    leak CharSearcher_share::<'a>(k1, t, l);
}

lem CharSearcher_share_upcast<'a0, 'a1>(k: lifetime_t, t: thread_id_t, l: *CharSearcher<'a0>)
    req [_]CharSearcher_share::<'a0>(k, t, l) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<CharSearcher<'a0>, CharSearcher<'a1>>() == true;
    ens [_]CharSearcher_share::<'a1>(k, t, l as *CharSearcher<'a1>);
{
    open CharSearcher_share::<'a0>(k, t, l);
    assert [_]exists::<CharSearcher<'a0>>(?v);
    let l1 = l as *CharSearcher<'a1>;
    let v1 = upcast::<CharSearcher<'a0>, CharSearcher<'a1>>(v);
    CharSearcher_upcast::<'a0, 'a1>(v);
    assert [_]str_bytes('a0, v.haystack, ?hb);
    open str_bytes('a0, v.haystack, hb);
    frac_borrow_mono('a0, 'a1, mk_array(v.haystack as *u8, v.haystack.len(), hb));
    close str_bytes('a1, v.haystack, hb);
    leak str_bytes('a1, v.haystack, hb);
    produce_lem_ptr_chunk implies_frac(mk_points_to(l, v), mk_points_to(l1, v1))() {
        open [?f]mk_points_to::<CharSearcher<'a0>>(l, v)();
        points_to_upcast::<CharSearcher<'a0>, CharSearcher<'a1>>(l);
        close [f]mk_points_to::<CharSearcher<'a1>>(l1, v1)();
    } {
        produce_lem_ptr_chunk implies_frac(mk_points_to(l1, v1), mk_points_to(l, v))() {
            open [?f]mk_points_to::<CharSearcher<'a1>>(l1, v1)();
            points_to_downcast::<CharSearcher<'a0>, CharSearcher<'a1>>(l, v);
            close [f]mk_points_to::<CharSearcher<'a0>>(l, v)();
        } {
            frac_borrow_implies(k, mk_points_to(l, v), mk_points_to(l1, v1));
        }
    }
    close exists::<CharSearcher<'a1>>(v1);
    leak exists::<CharSearcher<'a1>>(v1);
    close CharSearcher_share::<'a1>(k, t, l1);
    leak CharSearcher_share::<'a1>(k, t, l1);
}

lem CharSearcher_sync<'a>(k: lifetime_t, t: thread_id_t, t1: thread_id_t, l: *CharSearcher<'a>)
    req [_]CharSearcher_share::<'a>(k, t, l);
    ens [_]CharSearcher_share::<'a>(k, t1, l);
{
    open CharSearcher_share::<'a>(k, t, l);
    close CharSearcher_share::<'a>(k, t1, l);
    leak CharSearcher_share::<'a>(k, t1, l);
}

lem CharSearcher_share_full<'a>(k: lifetime_t, t: thread_id_t, l: *CharSearcher<'a>)
    req atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, CharSearcher_full_borrow_content::<'a>(t, l));
    ens atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]CharSearcher_share::<'a>(k, t, l);
{
    open_full_borrow_strong_m_(k, CharSearcher_full_borrow_content::<'a>(t, l));
    open CharSearcher_full_borrow_content::<'a>(t, l)();
    assert *l |-> ?s;
    open CharSearcher_own::<'a>(t, s);
    close CharSearcher_own::<'a>(t, s);
    close mk_points_to::<CharSearcher<'a>>(l, s)();
    {
        pred Ctx() = CharSearcher_own::<'a>(t, s) &*& char_own(t, s.needle);
        close Ctx();
        produce_lem_ptr_chunk restore_full_borrow_(Ctx, mk_points_to(l, s), CharSearcher_full_borrow_content::<'a>(t, l))() {
            open Ctx();
            open mk_points_to::<CharSearcher<'a>>(l, s)();
            close CharSearcher_full_borrow_content::<'a>(t, l)();
        } {
            close_full_borrow_strong_m_();
        }
    }
    full_borrow_into_frac_m(k, mk_points_to(l, s));
    close exists::<CharSearcher<'a>>(s);
    leak exists::<CharSearcher<'a>>(s);
    close CharSearcher_share::<'a>(k, t, l);
    leak CharSearcher_share::<'a>(k, t, l);
}

// Read access through a shared CharSearcher (generic, so callers need not name the lifetime).
pred char_share_token<'a>(k: lifetime_t, l: *CharSearcher<'a>, s: CharSearcher<'a>, fq: real, q: real) =
    close_frac_borrow_token(fq, mk_points_to(l, s), q, k);

lem char_share_read<'a>(k: lifetime_t, t: thread_id_t, l: *CharSearcher<'a>, q: real) -> real
    nonghost_callers_only
    req [_]CharSearcher_share::<'a>(k, t, l) &*& [q]lifetime_token(k);
    ens [result](*l |-> ?s) &*& char_share_token::<'a>(k, l, s, result, q) &*& [_]str_bytes('a, s.haystack, ?hb);
{
    open CharSearcher_share::<'a>(k, t, l);
    assert [_]exists::<CharSearcher<'a>>(?s);
    let fq = open_frac_borrow(k, mk_points_to(l, s), q);
    open [fq]mk_points_to::<CharSearcher<'a>>(l, s)();
    close char_share_token::<'a>(k, l, s, fq, q);
    return fq;
}

lem char_share_unread<'a>(k: lifetime_t, l: *CharSearcher<'a>)
    nonghost_callers_only
    req [?fq](*l |-> ?s) &*& char_share_token::<'a>(k, l, s, fq, ?q);
    ens [q]lifetime_token(k);
{
    open char_share_token::<'a>(k, l, s, fq, q);
    close [fq]mk_points_to::<CharSearcher<'a>>(l, s)();
    close_frac_borrow(fq, mk_points_to(l, s));
}

lem init_ref_CharSearcher<'a>(p: *CharSearcher<'a>)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]CharSearcher_share::<'a>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]CharSearcher_share::<'a>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open CharSearcher_share::<'a>(k, t, x);
    assert [_]exists::<CharSearcher<'a>>(?s);
    open_frac_borrow_for_init_ref_lemma(mk_points_to(x, s), q);
    open [?fr]mk_points_to::<CharSearcher<'a>>(x, s)();
    init_ref_readonly(p, 1/2);
    close [fr/2]mk_points_to::<CharSearcher<'a>>(p, s)();
    {
        pred Ctx() = ref_readonly_end_token(p, x, fr/2) &*& [fr/2](*x |-> s);
        close Ctx();
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<CharSearcher<'a>>(Ctx, fr, mk_points_to(p, s), p, mk_points_to(x, s))() {
            open Ctx();
            open [fr/2]mk_points_to::<CharSearcher<'a>>(p, s)();
            end_ref_readonly(p);
            close [fr]mk_points_to::<CharSearcher<'a>>(x, s)();
        } {
            close_frac_borrow_for_init_ref_lemma::<CharSearcher<'a>>();
        }
    }
    close CharSearcher_share::<'a>(k, t, p);
    leak CharSearcher_share::<'a>(k, t, p);
}

// "The haystack of this searcher has the bytes hb", for a generic searcher: a function from the searcher to a predicate on
// hb. Searchers with the same haystack pointer give the same predicate, so `hay(s1) == hay(s0)` says it did not change.
type_pred_decl <Self>.hay : fix(Self, pred(list<u8>));

pred_ctor Hay(k: lifetime_t, h: *str)(hb: list<u8>) = [_]str_bytes(k, h, hb);

fix CharSearcher_hay<'a>(s: CharSearcher<'a>) -> pred(list<u8>) { Hay('a, s.haystack) }
type_pred_def for<'a> <CharSearcher<'a>>.hay = CharSearcher_hay::<'a>;

fix MultiCharEqSearcher_hay<'a, C>(s: MultiCharEqSearcher<'a, C>) -> pred(list<u8>) { Hay('a, s.haystack) }
type_pred_def for<'a, C> <MultiCharEqSearcher<'a, C>>.hay = MultiCharEqSearcher_hay::<'a, C>;

fix CharArraySearcher_hay<'a, N>(s: CharArraySearcher<'a, N>) -> pred(list<u8>) { Hay('a, (s.0).haystack) }
type_pred_def for<'a, N> <CharArraySearcher<'a, N>>.hay = CharArraySearcher_hay::<'a, N>;

fix CharArrayRefSearcher_hay<'a, 'b, N>(s: CharArrayRefSearcher<'a, 'b, N>) -> pred(list<u8>) { Hay('a, (s.0).haystack) }
type_pred_def for<'a, 'b, N> <CharArrayRefSearcher<'a, 'b, N>>.hay = CharArrayRefSearcher_hay::<'a, 'b, N>;

fix CharSliceSearcher_hay<'a, 'b>(s: CharSliceSearcher<'a, 'b>) -> pred(list<u8>) { Hay('a, (s.0).haystack) }
type_pred_def for<'a, 'b> <CharSliceSearcher<'a, 'b>>.hay = CharSliceSearcher_hay::<'a, 'b>;

fix CharPredicateSearcher_hay<'a, F>(s: CharPredicateSearcher<'a, F>) -> pred(list<u8>) { Hay('a, (s.0).haystack) }
type_pred_def for<'a, F> <CharPredicateSearcher<'a, F>>.hay = CharPredicateSearcher_hay::<'a, F>;

// Safety property 2 for one step: both ends are char boundaries of the haystack, in order.
fix step_ok(r: SearchStep, hb: list<u8>) -> bool {
    match r {
        SearchStep::Match(a, b) => 0 <= a && a <= b && b <= length(hb) && is_char_boundary(hb, a) && is_char_boundary(hb, b),
        SearchStep::Reject(a, b) => 0 <= a && a <= b && b <= length(hb) && is_char_boundary(hb, a) && is_char_boundary(hb, b),
        SearchStep::Done => true
    }
}

// ---------------------------------------------------------------------------------------------
// Challenge 20, UTF-8 lemmas.
// `c20_drop_drop` says the same as `drop_drop_u8`, which is declared
// later in this file (a lemma may only call earlier lemmas). The window `take(b - a, drop(a, hb))` is
// what `str::get_unchecked(a..b)` returns for fingers a <= b.
// ---------------------------------------------------------------------------------------------

lem c20_drop_drop(i: i32, j: i32, xs: list<u8>)
    req 0 <= i &*& 0 <= j;
    ens drop(i, drop(j, xs)) == drop(i + j, xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => { if j != 0 { c20_drop_drop(i, j - 1, xs0); } }
    }
}

// Valid UTF-8 does not start with a continuation byte.
lem utf8_valid_head(bs: list<u8>)
    req is_valid_utf8(bs) == true &*& bs != nil;
    ens !is_utf8_tail(head(bs));
{
    match bs {
        nil => {}
        cons(b0, r0) => { match r0 { nil => {} cons(b1, r1) => {} } }
    }
}

// The bytes after a char boundary of valid UTF-8 are valid UTF-8.
lem utf8_drop_boundary(bs: list<u8>, j: i32)
    req is_valid_utf8(bs) == true &*& 0 <= j &*& j <= length(bs) &*& is_char_boundary(bs, j) == true;
    ens is_valid_utf8(drop(j, bs)) == true;
{
    match bs {
        nil => {}
        cons(b0, r0) => {
            if j < 1 {
            } else if b0 <= 0x7F {
                utf8_drop_boundary(r0, j - 1);
            } else {
                match r0 {
                    nil => {}
                    cons(b1, r1) => {
                        if b0 <= 0xDF {
                            if 1 < j {
                                assert nth(j - 1, r0) == nth(j - 2, r1);
                                utf8_drop_boundary(r1, j - 2);
                            }
                        } else {
                            match r1 {
                                nil => {}
                                cons(b2, r2) => {
                                    if b0 <= 0xEF {
                                        if 2 < j {
                                            assert nth(j - 1, r0) == nth(j - 2, r1);
                                            assert nth(j - 2, r1) == nth(j - 3, r2);
                                            utf8_drop_boundary(r2, j - 3);
                                        } else if 1 < j {
                                        }
                                    } else {
                                        match r2 {
                                            nil => {}
                                            cons(b3, r3) => {
                                                if 3 < j {
                                                    assert nth(j - 1, r0) == nth(j - 2, r1);
                                                    assert nth(j - 2, r1) == nth(j - 3, r2);
                                                    assert nth(j - 3, r2) == nth(j - 4, r3);
                                                    utf8_drop_boundary(r3, j - 4);
                                                } else if 2 < j {
                                                } else if 1 < j {
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

// What follows a valid UTF-8 prefix of valid UTF-8 is valid UTF-8.
lem utf8_append_valid_suffix(xs: list<u8>, ys: list<u8>)
    req is_valid_utf8(append(xs, ys)) == true &*& is_valid_utf8(xs) == true;
    ens is_valid_utf8(ys) == true;
{
    match xs {
        nil => {}
        cons(b0, r0) => {
            if b0 <= 0x7F {
                utf8_append_valid_suffix(r0, ys);
            } else {
                match r0 {
                    nil => {}
                    cons(b1, r1) => {
                        if b0 <= 0xDF {
                            utf8_append_valid_suffix(r1, ys);
                        } else {
                            match r1 {
                                nil => {}
                                cons(b2, r2) => {
                                    if b0 <= 0xEF {
                                        utf8_append_valid_suffix(r2, ys);
                                    } else {
                                        match r2 {
                                            nil => {}
                                            cons(b3, r3) => { utf8_append_valid_suffix(r3, ys); }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

// Where the rest of the bytes is valid UTF-8, there is a char boundary.
lem utf8_valid_drop_boundary(bs: list<u8>, j: i32)
    req 0 <= j &*& j <= length(bs) &*& is_valid_utf8(drop(j, bs)) == true;
    ens is_char_boundary(bs, j) == true;
{
    if 0 < j && j < length(bs) {
        drop_n_plus_one(j, bs);
        utf8_valid_head(drop(j, bs));
    }
}

// The bytes before a char boundary of valid UTF-8 are valid UTF-8 (mirror of utf8_drop_boundary).
lem utf8_take_boundary(bs: list<u8>, j: i32)
    req is_valid_utf8(bs) == true &*& 0 <= j &*& j <= length(bs) &*& is_char_boundary(bs, j) == true;
    ens is_valid_utf8(take(j, bs)) == true;
{
    match bs {
        nil => {}
        cons(b0, r0) => {
            if j < 1 {
            } else if b0 <= 0x7F {
                utf8_take_boundary(r0, j - 1);
            } else {
                match r0 {
                    nil => {}
                    cons(b1, r1) => {
                        if b0 <= 0xDF {
                            if 1 < j {
                                assert nth(j - 1, r0) == nth(j - 2, r1);
                                utf8_take_boundary(r1, j - 2);
                            }
                        } else {
                            match r1 {
                                nil => {}
                                cons(b2, r2) => {
                                    if b0 <= 0xEF {
                                        if 2 < j {
                                            assert nth(j - 1, r0) == nth(j - 2, r1);
                                            assert nth(j - 2, r1) == nth(j - 3, r2);
                                            utf8_take_boundary(r2, j - 3);
                                        } else if 1 < j {
                                        }
                                    } else {
                                        match r2 {
                                            nil => {}
                                            cons(b3, r3) => {
                                                if 3 < j {
                                                    assert nth(j - 1, r0) == nth(j - 2, r1);
                                                    assert nth(j - 2, r1) == nth(j - 3, r2);
                                                    assert nth(j - 3, r2) == nth(j - 4, r3);
                                                    utf8_take_boundary(r3, j - 4);
                                                } else if 2 < j {
                                                } else if 1 < j {
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

// The window between two char boundaries of valid UTF-8 is valid UTF-8.
lem utf8_window_valid(hb: list<u8>, a: i32, b: i32)
    req is_valid_utf8(hb) == true &*& 0 <= a &*& a <= b &*& b <= length(hb) &*&
        is_char_boundary(hb, a) == true &*& is_char_boundary(hb, b) == true;
    ens is_valid_utf8(take(b - a, drop(a, hb))) == true;
{
    utf8_drop_boundary(hb, a);
    let d = drop(a, hb);
    if 0 < b - a && b - a < length(d) {
        nth_drop(b - a, a, hb);
    }
    utf8_take_boundary(d, b - a);
}

// A boundary of the window at offset k is a boundary of the haystack at a + k.
lem window_boundary_lift(hb: list<u8>, a: i32, b: i32, k: i32)
    req 0 <= a &*& a <= b &*& b <= length(hb) &*& 0 <= k &*& k <= b - a &*&
        is_char_boundary(hb, a) == true &*& is_char_boundary(hb, b) == true &*&
        is_char_boundary(take(b - a, drop(a, hb)), k) == true;
    ens is_char_boundary(hb, a + k) == true;
{
    if 0 < k && k < b - a {
        length_drop(a, hb);
        length_take(b - a, drop(a, hb));
        nth_take(k, b - a, drop(a, hb));
        nth_drop(k, a, hb);
    }
}

// The first char of non-empty valid UTF-8: its length (as `Chars::next` reads it) fits, and the rest is valid.
lem utf8_first_char(w: list<u8>)
    req is_valid_utf8(w) == true &*& w != nil;
    ens 1 <= utf8_seq_len(head(w)) &*& utf8_seq_len(head(w)) <= length(w) &*&
        is_valid_utf8(drop(utf8_seq_len(head(w)), w)) == true;
{
    match w {
        nil => {}
        cons(b0, r0) => {
            if b0 <= 0x7F {
            } else {
                match r0 {
                    nil => {}
                    cons(b1, r1) => {
                        if b0 <= 0xDF {
                        } else {
                            match r1 {
                                nil => {}
                                cons(b2, r2) => {
                                    if b0 <= 0xEF {
                                    } else {
                                        match r2 { nil => {} cons(b3, r3) => {} }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

// CharSearcher::next: the char `Chars::next` decodes from boundary `a` ends at a boundary `a + k <= b`.
lem char_next_boundary(hb: list<u8>, a: i32, b: i32)
    req is_valid_utf8(hb) == true &*& 0 <= a &*& a < b &*& b <= length(hb) &*&
        is_char_boundary(hb, a) == true &*& is_char_boundary(hb, b) == true;
    ens is_valid_utf8(take(b - a, drop(a, hb))) == true &*&
        a + utf8_seq_len(head(take(b - a, drop(a, hb)))) <= b &*&
        is_char_boundary(hb, a + utf8_seq_len(head(take(b - a, drop(a, hb))))) == true;
{
    utf8_window_valid(hb, a, b);
    let w = take(b - a, drop(a, hb));
    length_drop(a, hb);
    length_take(b - a, drop(a, hb));
    drop_n_plus_one(0, w);
    utf8_first_char(w);
    let k = utf8_seq_len(head(w));
    utf8_valid_drop_boundary(w, k);
    window_boundary_lift(hb, a, b, k);
}

// CharSearcher::next_back: if the window's first m bytes are valid UTF-8, then a + m is a boundary.
lem char_back_boundary(hb: list<u8>, a: i32, b: i32, m: i32)
    req is_valid_utf8(hb) == true &*& 0 <= a &*& a <= b &*& b <= length(hb) &*&
        is_char_boundary(hb, a) == true &*& is_char_boundary(hb, b) == true &*&
        0 <= m &*& m <= b - a &*& is_valid_utf8(take(m, take(b - a, drop(a, hb)))) == true;
    ens is_char_boundary(hb, a + m) == true;
{
    utf8_window_valid(hb, a, b);
    let w = take(b - a, drop(a, hb));
    length_drop(a, hb);
    length_take(b - a, drop(a, hb));
    append_take_drop_n(w, m);
    utf8_append_valid_suffix(take(m, w), drop(m, w));
    utf8_valid_drop_boundary(w, m);
    window_boundary_lift(hb, a, b, m);
}

// The three pieces `str::get_unchecked(a..b)` splits the haystack's bytes into join back up.
lem window_join(hb: list<u8>, a: i32, b: i32)
    req 0 <= a &*& a <= b &*& b <= length(hb);
    ens append(append(take(a, hb), take(b - a, drop(a, hb))), drop(b, hb)) == hb;
{
    append_assoc(take(a, hb), take(b - a, drop(a, hb)), drop(b, hb));
    c20_drop_drop(b - a, a, hb);
    length_drop(a, hb);
    append_take_drop_n(drop(a, hb), b - a);
    append_take_drop_n(hb, a);
}

// Two fractions of a CharSearcher's points-to with equal values join back into one chunk.
lem char_searcher_merge<'a>(p: *CharSearcher<'a>)
    req [?f1](*p |-> ?v1) &*& [?f2](*p |-> ?v2) &*& v1 == v2;
    ens [f1 + f2](*p |-> v1);
{
}

// An occurrence of a non-empty valid UTF-8 needle in a valid UTF-8 haystack starts and ends at char boundaries
// (both are used for the matches that `next_match` and `next_match_back` return).
lem utf8_match_boundaries(hb: list<u8>, nb: list<u8>, a: i32)
    req is_valid_utf8(hb) == true &*& is_valid_utf8(nb) == true &*& 1 <= length(nb) &*& 0 <= a &*&
        a + length(nb) <= length(hb) &*& take(length(nb), drop(a, hb)) == nb;
    ens is_char_boundary(hb, a) == true &*& is_char_boundary(hb, a + length(nb)) == true;
{
    let n = length(nb);
    let d = drop(a, hb);
    if 0 < a {
        drop_n_plus_one(a, hb);
        utf8_valid_head(nb);
    }
    utf8_drop_boundary(hb, a);
    append_take_drop_n(d, n);
    utf8_append_valid_suffix(nb, drop(n, d));
    c20_drop_drop(n, a, hb);
    utf8_valid_drop_boundary(hb, a + n);
}

// In one valid UTF-8 sequence (its length is what its first byte says), every byte after the first is a
// continuation byte.
lem utf8_seq_tails(nb: list<u8>, k: i32)
    req is_valid_utf8(nb) == true &*& nb != nil &*& length(nb) == utf8_seq_len(head(nb)) &*& 0 < k &*& k < length(nb);
    ens is_utf8_tail(nth(k, nb)) == true;
{
    match nb {
        nil => {}
        cons(b0, r0) => {
            match r0 {
                nil => {}
                cons(b1, r1) => {
                    if k <= 1 {
                    } else {
                        match r1 {
                            nil => {}
                            cons(b2, r2) => {
                                if k <= 2 {
                                } else {
                                    match r2 {
                                        nil => {}
                                        cons(b3, r3) => {}
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

// A char boundary of the haystack cannot lie strictly inside an occurrence of one UTF-8 sequence.
lem match_no_interior_boundary(hb: list<u8>, nb: list<u8>, a: i32, f: i32)
    req is_valid_utf8(nb) == true &*& nb != nil &*& length(nb) == utf8_seq_len(head(nb)) &*& 0 <= a &*&
        a < f &*& f < a + length(nb) &*& a + length(nb) <= length(hb) &*& take(length(nb), drop(a, hb)) == nb;
    ens is_char_boundary(hb, f) == false;
{
    utf8_seq_tails(nb, f - a);
    length_drop(a, hb);
    assert nth(f - a, nb) == nth(f - a, take(length(nb), drop(a, hb)));
    nth_take(f - a, length(nb), drop(a, hb));
    nth_drop(f - a, a, hb);
    assert nth(f - a, nb) == nth(f, hb);
}

@*/

// Body-checked adapter for the known in-bounds prefix used at the two sites.
// This helper adds no trusted declaration and uses the existing slice.get contract.
unsafe fn char_encoded_prefix__VeriFast_wrapper<'a>(bytes: &'a [u8; 4], end: usize) -> &'a [u8]
//@ req [?fr]ref_initialized(bytes) &*& [?f](bytes as *u8)[..4] |-> ?bs &*& end <= 4;
//@ ens [fr]ref_initialized(bytes) &*& [f](result as *u8)[..end] |-> take(end, bs) &*& [f](bytes as *u8 + end)[..4 - end] |-> drop(end, bs) &*& result as *u8 == bytes as *u8 &*& result.len() == end;
//@ on_unwind_ens false;
{
    //@ close [f]std::slice::elems_or_empty::<u8>(bytes as *u8, 4, bs);
    let whole: &[u8] = &*bytes;
    let result = match whole.get(0..end) {
        Some(value) => value,
        None => {
            //@ assert false;
            unsafe { core::hint::unreachable_unchecked() } //~allow_dead_code
        },
    };
    //@ open [f]std::slice::elems_or_empty::<u8>(bytes as *u8, 4, bs);
    //@ array_split_n(bytes as *u8, 4, end);
    result
}

// Concrete specialization of core::cmp's reference PartialEq forwarding body.
// The parameters and resources match the existing reference-equality contract.
unsafe fn byte_slice_reference_eq_forwarding(left: &&[u8], right: &&[u8]) -> bool
//@ req [?q1](*left) |-> ?s1 &*& [?q2](*right) |-> ?s2 &*& [?f1](s1 as *u8)[..s1.len()] |-> ?bs1 &*& [?f2](s2 as *u8)[..s2.len()] |-> ?bs2;
//@ ens [q1](*left) |-> s1 &*& [q2](*right) |-> s2 &*& [f1](s1 as *u8)[..s1.len()] |-> bs1 &*& [f2](s2 as *u8)[..s2.len()] |-> bs2 &*& result == (bs1 == bs2);
//@ on_unwind_ens false;
{
    core::cmp::PartialEq::eq(*left, *right)
}

unsafe impl<'a> Searcher<'a> for CharSearcher<'a> {
    #[inline]
    fn haystack(&self) -> &'a str
    //@ req [?f](*self |-> ?s) &*& [_]str_bytes('a, s.haystack, ?hb);
    //@ ens [f](*self |-> s) &*& result == s.haystack;
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        assert [?q]lifetime_token(?k);
        let fq = char_share_read(k, _t, self, q);
        assert [?fp](*self |-> ?s);
        assert [_]str_bytes('a, s.haystack, ?hb);
        let r = call();
        match r {
            returning(value) => {
                char_share_unread(k, self);
                open str_bytes('a, s.haystack, hb);
                close exists::<list<u8>>(hb);
                close str_share('a, _t, s.haystack);
                leak str_share('a, _t, s.haystack);
            }
            unwinding => {}
        }
    }
    @*/
    {
        self.haystack
    }
    #[inline]
    fn next(&mut self) -> SearchStep
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <CharSearcher<'a>>.own(t, s0);
    /*@
    ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <CharSearcher<'a>>.own(t, s1) &*&
        <SearchStep>.own(t, result) &*& s1.haystack == s0.haystack &*&
        s0.finger <= s1.finger &*& s1.finger <= s0.finger_back &*& s1.finger_back == s0.finger_back &*&
        [_]Hay('a, s0.haystack)(?hb) &*& step_ok(result, hb) == true &*&
        match result {
            SearchStep::Done => s1.finger == s1.finger_back,
            SearchStep::Match(a, b) => a == s0.finger &*& a < b &*& b <= s0.finger_back &*& b == s1.finger,
            SearchStep::Reject(a, b) => a == s0.finger &*& a < b &*& b <= s0.finger_back &*& b == s1.finger
        };
    @*/
    //@ on_unwind_ens false;
    {
        //@ open <CharSearcher<'a>>.own(t, s0);
        //@ assert [_]str_bytes('a, s0.haystack, ?hb);
        //@ str_bytes_facts('a, s0.haystack, hb);
        //@ let qp = open_str_pts('a, s0.haystack, hb, qa);
        let old_finger = self.finger;
        // SAFETY: 1-4 guarantee safety of `get_unchecked`
        // 1. `self.finger` and `self.finger_back` are kept on unicode boundaries
        //    (this is invariant)
        // 2. `self.finger >= 0` since it starts at 0 and only increases
        // 3. `self.finger < self.finger_back` because otherwise the char `iter`
        //    would return `SearchStep::Done`
        // 4. `self.finger` comes before the end of the haystack because `self.finger_back`
        //    starts at the end and only decreases
        //@ let fb = s0.finger_back;
        //@utf8_window_valid(hb, old_finger, fb);
        let slice = unsafe { self.haystack.get_unchecked(old_finger..self.finger_back) };
        let mut iter = slice.chars();
        //@ let r0 = precreate_ref(&iter);
        //@ init_ref_readonly(r0, 1/2);
        let old_len = iter.as_str().len();
        //@ end_ref_readonly(r0);
        if let Some(ch) = iter.next() {
            //@ char_next_boundary(hb, old_finger, fb);
            //@ utf8_first_char(take(fb - old_finger, drop(old_finger, hb)));
            //@ array_split_n(slice as *u8, fb - old_finger, char_len_utf8(ch));
            // add byte offset of current character
            // without re-encoding as utf-8
            //@ let r1 = precreate_ref(&iter);
            //@ init_ref_readonly(r1, 1/2);
            self.finger += old_len - iter.as_str().len();
            //@ end_ref_readonly(r1);
            //@ array_join_n(slice as *u8, char_len_utf8(ch), fb - old_finger - char_len_utf8(ch));
            //  end_str_ref_readonly(slice as *u8);
            //  merge_fractions array::<u8>(s0.haystack as *u8 + old_finger, fb - old_finger, _);
            //@window_join(hb, old_finger, fb);
            //@ array_join(s0.haystack as *u8);
            //@ array_join(s0.haystack as *u8);
            //@ close_str_pts('a, s0.haystack, hb);
            //@ close Hay('a, s0.haystack)(hb);
            //@ leak Hay('a, s0.haystack)(hb);
            //@ let f1 = old_finger + utf8_seq_len(head(take(fb - old_finger, drop(old_finger, hb))));
            //@ close <CharSearcher<'a>>.own(t, CharSearcher::<'a> { haystack: s0.haystack, finger: f1, finger_back: fb, needle: s0.needle, utf8_size: s0.utf8_size, utf8_encoded: s0.utf8_encoded });
            //@ if ch == s0.needle { close SearchStep_own(t, SearchStep::Match(old_finger, f1)); } else { close SearchStep_own(t, SearchStep::Reject(old_finger, f1)); }
            if ch == self.needle {
                SearchStep::Match(old_finger, self.finger)
            } else {
                SearchStep::Reject(old_finger, self.finger)
            }
        } else {
            //  end_str_ref_readonly(slice as *u8);
            //  merge_fractions array::<u8>(s0.haystack as *u8 + old_finger, fb - old_finger, _);
            //@window_join(hb, old_finger, fb);
            //@ array_join(s0.haystack as *u8);
            //@ array_join(s0.haystack as *u8);
            //@ close_str_pts('a, s0.haystack, hb);
            //@ close Hay('a, s0.haystack)(hb);
            //@ leak Hay('a, s0.haystack)(hb);
            //@ close <CharSearcher<'a>>.own(t, s0);
            //@ close SearchStep_own(t, SearchStep::Done);
            SearchStep::Done
        }
    }
    #[inline]
    fn next_match(&mut self) -> Option<(usize, usize)>
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <CharSearcher<'a>>.own(t, s0);
    /*@
    ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <CharSearcher<'a>>.own(t, s1) &*&
        <std::option::Option<(usize, usize)>>.own(t, result) &*& s1.haystack == s0.haystack &*&
        s0.finger <= s1.finger &*& s1.finger <= s0.finger_back &*& s1.finger_back == s0.finger_back &*&
        [_]Hay('a, s0.haystack)(?hb) &*&
        match result {
            Option::None => s1.finger == s1.finger_back,
            Option::Some(p) => s0.finger <= p.0 &*& p.0 < p.1 &*& p.1 <= s0.finger_back &*& s1.finger == p.1 &*&
                p.1 <= length(hb) &*& is_char_boundary(hb, p.0) == true &*& is_char_boundary(hb, p.1) == true
        };
    @*/
    //@ on_unwind_ens false;
    {
        //@ open <CharSearcher<'a>>.own(t, s0);
        //@ assert [_]str_bytes('a, s0.haystack, ?hb);
        //@ str_bytes_facts('a, s0.haystack, hb);
        //@ let qp = open_str_pts('a, s0.haystack, hb, qa);
        //@ let h = s0.haystack;
        //@ let fb = s0.finger_back;
        //@ let n = s0.utf8_size;
        //@ let nb = char_utf8(s0.needle);
        loop {
            /*@
            inv thread_token(t) &*& *self |-> ?s &*& s.haystack == h &*& s.finger_back == fb &*& s.needle == s0.needle &*&
                s.utf8_size == n &*& s.utf8_encoded == s0.utf8_encoded &*& s0.finger <= s.finger &*& s.finger <= fb &*&
                [qp](h as *u8)[..h.len()] |-> hb &*& str_pts_token('a, h, hb, qp, qa);
            @*/
            //@ let f = s.finger;
            // get the haystack after the last character found
            //@ if h.len() == 0 { match hb { nil => {} cons(b, bs) => {} } }
            //@ close [qp]std::slice::elems_or_empty::<u8>(h as *u8, h.len(), hb);
            let bytes = self.haystack.as_bytes().get(self.finger..self.finger_back)?; //~allow_dead_code
            //@ open [qp]std::slice::elems_or_empty::<u8>(h as *u8, h.len(), hb);
            //@ array_split(h as *u8, f);
            //@ array_split(h as *u8 + f, fb - f);
            //@ let sr = precreate_ref(self);
            //@ init_ref_readonly(sr, 1/2);
            //@ open_points_to(self);
            //@ array_to_Array(&(*self).utf8_encoded);
            //@ let er = precreate_ref(&(*self).utf8_encoded);
            //@ init_ref_readonly(er, 1/2);
            //@ Array_to_array(er);
            //@ assert [?farray]array::<u8>(er as *u8, 4, ?evsall);
            //@ close [farray/2]mk_array::<u8>(er as *u8, 4, evsall)();
            //@ array_split(er as *u8, n - 1);
            //@ open [?fe]array::<u8>(er as *u8 + (n - 1), ?ec, ?evs);
            //@ open [farray/2]mk_array::<u8>(er as *u8, 4, evsall)();
            // the last byte of the utf8 encoded needle
            // SAFETY: we have an invariant that `utf8_size < 5`
            let last_byte = unsafe { *self.utf8_encoded.get_unchecked(self.utf8_size() - 1) };
            //@ close [fe]array::<u8>(er as *u8 + (n - 1), ec, evs);
            //@ array_join_n(er as *u8, n - 1, 4 - (n - 1));
            //@ merge_fractions array::<u8>(er as *u8, 4, _);
            //@ array_to_Array(er);
            //@ end_ref_readonly(er);
            //@ Array_to_array(&(*self).utf8_encoded);
            //@ close_points_to(self, 1/2);
            //@ end_ref_readonly(sr);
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
                //@ produce_limits(index);
                //@ join_bytes_exact(h as *u8 + f, fb - f, h.len() - fb, qp);
                //@ join_bytes_exact(h as *u8, f, h.len() - f, qp);
                self.finger += index + 1;
                //@ let f1 = f + index + 1;
                //@ let sr2 = precreate_ref(self);
                //@ init_ref_readonly(sr2, 1/2);
                if self.finger >= self.utf8_size() {
                    //@ end_ref_readonly(sr2);
                    //@ let sr3 = precreate_ref(self);
                    //@ init_ref_readonly(sr3, 1/2);
                    let found_char = self.finger - self.utf8_size();
                    //@ end_ref_readonly(sr3);
                    //@ char_searcher_merge(self);
                    //@ let a = f1 - n;
                    //@ close [qp]std::slice::elems_or_empty::<u8>(h as *u8, h.len(), hb);
                    if let Some(slice) = self.haystack.as_bytes().get(found_char..self.finger) { //~allow_dead_code
                        //@ open [qp]std::slice::elems_or_empty::<u8>(h as *u8, h.len(), hb);
                        //@ array_split(h as *u8, a);
                        //@ array_split(h as *u8 + a, n);
                        //@ let sr4 = precreate_ref(self);
                        //@ init_ref_readonly(sr4, 1/2);
                        //@ open_points_to(self);
                        //@ array_to_Array(&(*self).utf8_encoded);
                        //@ let er2 = precreate_ref(&(*self).utf8_encoded);
                        //@ init_ref_readonly(er2, 1/2);
                        //@ Array_to_array(er2);
                        //@ assert [?fenc]array::<u8>(er2 as *u8, 4, ?encv);
                        if *slice == *unsafe { char_encoded_prefix__VeriFast_wrapper(&self.utf8_encoded, self.utf8_size()) } {
                            //@ join_bytes_exact(er2 as *u8, n, 4 - n, fenc);
                            //@ array_to_Array(er2);
                            //@ end_ref_readonly(er2);
                            //@ Array_to_array(&(*self).utf8_encoded);
                            //@ close_points_to(self, 1/2);
                            //@ end_ref_readonly(sr4);
                            //@ join_bytes_exact(h as *u8 + a, n, h.len() - a - n, qp);
                            //@ join_bytes_exact(h as *u8, a, h.len() - a, qp);
                            //@ assert take(n, drop(a, hb)) == nb;
                            //@ utf8_match_boundaries(hb, nb, a);
                            //@ if a < s0.finger { match_no_interior_boundary(hb, nb, a, s0.finger); }
                            //@ close_str_pts('a, h, hb);
                //@ close Hay('a, h)(hb);
                //@ leak Hay('a, h)(hb);
                            //@ close <CharSearcher<'a>>.own(t, CharSearcher::<'a> { haystack: h, finger: f1, finger_back: fb, needle: s0.needle, utf8_size: s0.utf8_size, utf8_encoded: s0.utf8_encoded });
                            //@ close_tuple_2_usize_own(t, std_tuple_2_::<usize, usize> { 0: a, 1: f1 });
                            //@ close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: a, 1: f1 }));
                            return Some((found_char, self.finger));
                        }
                        //@ join_bytes_exact(er2 as *u8, n, 4 - n, fenc);
                        //@ array_to_Array(er2);
                        //@ end_ref_readonly(er2);
                        //@ Array_to_array(&(*self).utf8_encoded);
                        //@ close_points_to(self, 1/2);
                        //@ end_ref_readonly(sr4);
                        //@ join_bytes_exact(h as *u8 + a, n, h.len() - a - n, qp);
                        //@ join_bytes_exact(h as *u8, a, h.len() - a, qp);
                    }
                }
                //@ if !(f1 >= n) { end_ref_readonly(sr2); char_searcher_merge(self); }
            } else {
                // found nothing, exit
                //@ join_bytes_exact(h as *u8 + f, fb - f, h.len() - fb, qp);
                //@ join_bytes_exact(h as *u8, f, h.len() - f, qp);
                self.finger = self.finger_back;
                //@ close_str_pts('a, h, hb);
                //@ close Hay('a, h)(hb);
                //@ leak Hay('a, h)(hb);
                //@ close <CharSearcher<'a>>.own(t, CharSearcher::<'a> { haystack: h, finger: fb, finger_back: fb, needle: s0.needle, utf8_size: s0.utf8_size, utf8_encoded: s0.utf8_encoded });
                //@ close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::None);
                return None;
            }
        }
    }

    // let next_reject use the default implementation from the Searcher trait
}

unsafe impl<'a> ReverseSearcher<'a> for CharSearcher<'a> {
    #[inline]
    fn next_back(&mut self) -> SearchStep
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <CharSearcher<'a>>.own(t, s0);
    /*@
    ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <CharSearcher<'a>>.own(t, s1) &*&
        <SearchStep>.own(t, result) &*& s1.haystack == s0.haystack &*&
        s1.finger == s0.finger &*& s1.finger_back <= s0.finger_back &*& s0.finger <= s1.finger_back &*&
        [_]Hay('a, s0.haystack)(?hb) &*& step_ok(result, hb) == true &*&
        match result {
            SearchStep::Done => s1.finger == s1.finger_back,
            SearchStep::Match(a, b) => s0.finger <= a &*& a < b &*& b == s0.finger_back &*& a == s1.finger_back,
            SearchStep::Reject(a, b) => s0.finger <= a &*& a < b &*& b == s0.finger_back &*& a == s1.finger_back
        };
    @*/
    //@ on_unwind_ens false;
    {
        //@ open <CharSearcher<'a>>.own(t, s0);
        //@ assert [_]str_bytes('a, s0.haystack, ?hb);
        //@ str_bytes_facts('a, s0.haystack, hb);
        //@ let qp = open_str_pts('a, s0.haystack, hb, qa);
        let old_finger = self.finger_back;
        //@ let f0 = s0.finger;
        //@ utf8_window_valid(hb, f0, old_finger);
        // SAFETY: see the comment for next() above
        let slice = unsafe { self.haystack.get_unchecked(self.finger..old_finger) };
        let mut iter = slice.chars();
        //@ let r0 = precreate_ref(&iter);
        //@ init_ref_readonly(r0, 1/2);
        let old_len = iter.as_str().len();
        //@ end_ref_readonly(r0);
        if let Some(ch) = iter.next_back() {
            //@ array_split_n(slice as *u8, old_finger - f0, old_finger - f0 - char_len_utf8(ch));
            // subtract byte offset of current character
            // without re-encoding as utf-8
            //@ let r1 = precreate_ref(&iter);
            //@ init_ref_readonly(r1, 1/2);
            //@ let m = old_finger - f0 - char_len_utf8(ch);
            //@ char_back_boundary(hb, f0, old_finger, m);
            self.finger_back -= old_len - iter.as_str().len();
            //@ end_ref_readonly(r1);
            //@ array_join_n(slice as *u8, old_finger - f0 - char_len_utf8(ch), char_len_utf8(ch));
            //  end_str_ref_readonly(slice as *u8);
            //  merge_fractions array::<u8>(s0.haystack as *u8 + f0, old_finger - f0, _);
            //@ window_join(hb, f0, old_finger);
            //@ array_join(s0.haystack as *u8);
            //@ array_join(s0.haystack as *u8);
            //@ close_str_pts('a, s0.haystack, hb);
            //@ close Hay('a, s0.haystack)(hb);
            //@ leak Hay('a, s0.haystack)(hb);
            //@ let b1 = f0 + m;
            //@ close <CharSearcher<'a>>.own(t, CharSearcher::<'a> { haystack: s0.haystack, finger: f0, finger_back: b1, needle: s0.needle, utf8_size: s0.utf8_size, utf8_encoded: s0.utf8_encoded });
            //@ if ch == s0.needle { close SearchStep_own(t, SearchStep::Match(b1, old_finger)); } else { close SearchStep_own(t, SearchStep::Reject(b1, old_finger)); }
            if ch == self.needle {
                SearchStep::Match(self.finger_back, old_finger)
            } else {
                SearchStep::Reject(self.finger_back, old_finger)
            }
        } else {
            //  end_str_ref_readonly(slice as *u8);
            //  merge_fractions array::<u8>(s0.haystack as *u8 + f0, old_finger - f0, _);
            //@ window_join(hb, f0, old_finger);
            //@ array_join(s0.haystack as *u8);
            //@ array_join(s0.haystack as *u8);
            //@ close_str_pts('a, s0.haystack, hb);
            //@ close Hay('a, s0.haystack)(hb);
            //@ leak Hay('a, s0.haystack)(hb);
            //@ close <CharSearcher<'a>>.own(t, s0);
            //@ close SearchStep_own(t, SearchStep::Done);
            SearchStep::Done
        }
    }
    #[inline]
    fn next_match_back(&mut self) -> Option<(usize, usize)>
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <CharSearcher<'a>>.own(t, s0);
    /*@
    ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <CharSearcher<'a>>.own(t, s1) &*&
        <std::option::Option<(usize, usize)>>.own(t, result) &*& s1.haystack == s0.haystack &*&
        s1.finger == s0.finger &*& s1.finger_back <= s0.finger_back &*& s0.finger <= s1.finger_back &*&
        [_]Hay('a, s0.haystack)(?hb) &*&
        match result {
            Option::None => s1.finger == s1.finger_back,
            Option::Some(p) => s0.finger <= p.0 &*& p.0 < p.1 &*& p.1 <= s0.finger_back &*& s1.finger_back == p.0 &*&
                p.1 <= length(hb) &*& is_char_boundary(hb, p.0) == true &*& is_char_boundary(hb, p.1) == true
        };
    @*/
    //@ on_unwind_ens false;
    {
        //@ open <CharSearcher<'a>>.own(t, s0);
        //@ assert [_]str_bytes('a, s0.haystack, ?hb);
        //@ str_bytes_facts('a, s0.haystack, hb);
        //@ let qp = open_str_pts('a, s0.haystack, hb, qa);
        //@ let h = s0.haystack;
        //@ let f0 = s0.finger;
        //@ let n = s0.utf8_size;
        //@ let nb = char_utf8(s0.needle);
        let haystack = self.haystack.as_bytes();
        loop {
            /*@
            inv thread_token(t) &*& *self |-> ?s &*& s.haystack == h &*& s.finger == f0 &*& s.needle == s0.needle &*&
                s.utf8_size == n &*& s.utf8_encoded == s0.utf8_encoded &*& f0 <= s.finger_back &*& s.finger_back <= s0.finger_back &*& s.finger_back <= length(hb) &*&
                [qp](h as *u8)[..h.len()] |-> hb &*& str_pts_token('a, h, hb, qp, qa);
            @*/
            //@ let fb = s.finger_back;
            // get the haystack up to but not including the last character searched
            //@ if h.len() == 0 { match hb { nil => {} cons(b, bs) => {} } }
            //@ close [qp]std::slice::elems_or_empty::<u8>(h as *u8, h.len(), hb);
            let bytes = haystack.get(self.finger..self.finger_back)?; //~allow_dead_code
            //@ open [qp]std::slice::elems_or_empty::<u8>(h as *u8, h.len(), hb);
            //@ array_split(h as *u8, f0);
            //@ array_split(h as *u8 + f0, fb - f0);
            //@ let sr = precreate_ref(self);
            //@ init_ref_readonly(sr, 1/2);
            //@ open_points_to(self);
            //@ array_to_Array(&(*self).utf8_encoded);
            //@ let er = precreate_ref(&(*self).utf8_encoded);
            //@ init_ref_readonly(er, 1/2);
            //@ Array_to_array(er);
            //@ assert [?farray]array::<u8>(er as *u8, 4, ?evsall);
            //@ close [farray/2]mk_array::<u8>(er as *u8, 4, evsall)();
            //@ array_split(er as *u8, n - 1);
            //@ open [?fe]array::<u8>(er as *u8 + (n - 1), ?ec, ?evs);
            //@ open [farray/2]mk_array::<u8>(er as *u8, 4, evsall)();
            // the last byte of the utf8 encoded needle
            // SAFETY: we have an invariant that `utf8_size < 5`
            let last_byte = unsafe { *self.utf8_encoded.get_unchecked(self.utf8_size() - 1) };
            //@ close [fe]array::<u8>(er as *u8 + (n - 1), ec, evs);
            //@ array_join_n(er as *u8, n - 1, 4 - (n - 1));
            //@ merge_fractions array::<u8>(er as *u8, 4, _);
            //@ array_to_Array(er);
            //@ end_ref_readonly(er);
            //@ Array_to_array(&(*self).utf8_encoded);
            //@ close_points_to(self, 1/2);
            //@ end_ref_readonly(sr);
            if let Some(index) = memchr::memrchr(last_byte, bytes) {
                //@ produce_limits(index);
                //@ join_bytes_exact(h as *u8 + f0, fb - f0, h.len() - fb, qp);
                //@ join_bytes_exact(h as *u8, f0, h.len() - f0, qp);
                //@ let ix = f0 + index;
                // we searched a slice that was offset by self.finger,
                // add self.finger to recoup the original index
                let index = self.finger + index;
                // memrchr will return the index of the byte we wish to
                // find. In case of an ASCII character, this is indeed
                // were we wish our new finger to be ("after" the found
                // char in the paradigm of reverse iteration). For
                // multibyte chars we need to skip down by the number of more
                // bytes they have than ASCII
                //@ let sr2 = precreate_ref(self);
                //@ init_ref_readonly(sr2, 1/2);
                let shift = self.utf8_size() - 1;
                //@ end_ref_readonly(sr2);
                if index >= shift {
                    let found_char = index - shift;
                    //@ let a = ix - (n - 1);
                    //@ let sr3 = precreate_ref(self);
                    //@ init_ref_readonly(sr3, 1/2);
                    //@ close [qp]std::slice::elems_or_empty::<u8>(h as *u8, h.len(), hb);
                    if let Some(slice) = haystack.get(found_char..(found_char + self.utf8_size())) { //~allow_dead_code
                        //@ open [qp]std::slice::elems_or_empty::<u8>(h as *u8, h.len(), hb);
                        //@ end_ref_readonly(sr3);
                        //@ array_split(h as *u8, a);
                        //@ array_split(h as *u8 + a, n);
                        //@ let sr4 = precreate_ref(self);
                        //@ init_ref_readonly(sr4, 1/2);
                        //@ open_points_to(self);
                        //@ array_to_Array(&(*self).utf8_encoded);
                        //@ let er2 = precreate_ref(&(*self).utf8_encoded);
                        //@ init_ref_readonly(er2, 1/2);
                        //@ Array_to_array(er2);
                        //@ assert [?fenc]array::<u8>(er2 as *u8, 4, ?encv);
                        if *slice == *unsafe { char_encoded_prefix__VeriFast_wrapper(&self.utf8_encoded, self.utf8_size()) } {
                            //@ join_bytes_exact(er2 as *u8, n, 4 - n, fenc);
                            //@ array_to_Array(er2);
                            //@ end_ref_readonly(er2);
                            //@ Array_to_array(&(*self).utf8_encoded);
                            //@ close_points_to(self, 1/2);
                            //@ end_ref_readonly(sr4);
                            //@ join_bytes_exact(h as *u8 + a, n, h.len() - a - n, qp);
                            //@ join_bytes_exact(h as *u8, a, h.len() - a, qp);
                            //@ assert take(n, drop(a, hb)) == nb;
                            //@ utf8_match_boundaries(hb, nb, a);
                            //@ if a < f0 { match_no_interior_boundary(hb, nb, a, f0); }
                            // move finger to before the character found (i.e., at its start index)
                            self.finger_back = found_char;
                            //@ close_str_pts('a, h, hb);
                //@ close Hay('a, h)(hb);
                //@ leak Hay('a, h)(hb);
                            //@ close <CharSearcher<'a>>.own(t, CharSearcher::<'a> { haystack: h, finger: f0, finger_back: a, needle: s0.needle, utf8_size: s0.utf8_size, utf8_encoded: s0.utf8_encoded });
                            //@ close_tuple_2_usize_own(t, std_tuple_2_::<usize, usize> { 0: a, 1: a + n });
                            //@ close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: a, 1: a + n }));
                            //@ let sr5 = precreate_ref(self);
                            //@ init_ref_readonly(sr5, 1/2);
                            return Some((self.finger_back, self.finger_back + self.utf8_size()))/*@ { end_ref_readonly(sr5); char_searcher_merge(self); } @*/;
                        }
                        //@ join_bytes_exact(er2 as *u8, n, 4 - n, fenc);
                        //@ array_to_Array(er2);
                        //@ end_ref_readonly(er2);
                        //@ Array_to_array(&(*self).utf8_encoded);
                        //@ close_points_to(self, 1/2);
                        //@ end_ref_readonly(sr4);
                        //@ join_bytes_exact(h as *u8 + a, n, h.len() - a - n, qp);
                        //@ join_bytes_exact(h as *u8, a, h.len() - a, qp);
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
                //@ join_bytes_exact(h as *u8 + f0, fb - f0, h.len() - fb, qp);
                //@ join_bytes_exact(h as *u8, f0, h.len() - f0, qp);
                self.finger_back = self.finger;
                //@ close_str_pts('a, h, hb);
                //@ close Hay('a, h)(hb);
                //@ leak Hay('a, h)(hb);
                //@ close <CharSearcher<'a>>.own(t, CharSearcher::<'a> { haystack: h, finger: f0, finger_back: f0, needle: s0.needle, utf8_size: s0.utf8_size, utf8_encoded: s0.utf8_encoded });
                //@ close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::None);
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
    fn into_searcher<'a>(self, haystack: &'a str) -> Self::Searcher<'a>
    //  req thread_token(?t) &*& [?q]lifetime_token('a) &*& char_own(t, self) &*& [_]str_share('a, t, haystack);
    //  ens thread_token(t) &*& [q]lifetime_token('a) &*& <CharSearcher<'a>>.own(t, result) &*& result.haystack == haystack;
    //  on_unwind_ens false;
    {
        //  open char_own(t, self);
        //  str_share_to_bytes('a, t, haystack, q);
        //  assert [_]str_bytes('a, haystack, ?hb);
        //  str_bytes_facts('a, haystack, hb);
        let mut utf8_encoded = [0; char::MAX_LEN_UTF8];
        let encoded = self.encode_utf8(&mut utf8_encoded);
        //  let encoded_ref = precreate_slice_ref::<u8>(encoded as *u8, encoded.len());
        //  div_rem_nonneg(encoded as *u8 as usize, 1);
        //  init_str_ref_readonly(encoded_ref);
        let utf8_size = encoded
            .len()
            .try_into()
            .expect("char len should be less than 255");
        //  end_str_ref_readonly(encoded_ref);
        //  merge_fractions array::<u8>(encoded as *u8, encoded.len(), _);
        //  let n = char_len_utf8(self);
        //  let ep = &utf8_encoded as *u8;
        //  assert [1](ep[..n] |-> ?enc0) &*& (ep + n)[..4 - n] |-> ?rest;
        //  array_join(ep);
        //  let up = &utf8_encoded;
        //  array_to_Array(up);
        //  assert *up |-> ?arr;
        //  assert Array_elems(arr) == append(enc0, rest);
        //  take_append(n, enc0, rest);
        //  close <CharSearcher<'a>>.own(t, CharSearcher::<'a> { haystack: haystack, finger: 0, finger_back: haystack.len(), needle: self, utf8_size: utf8_size, utf8_encoded: arr });
        //  Array_to_array(up);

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
    //  req thread_token(?t) &*& t == currentThread &*& *self |-> ?v0 &*& <Self>.own(t, v0) &*& char_own(t, c);
    //  ens thread_token(t) &*& *self |-> ?v1 &*& <Self>.own(t, v1);
    //  on_unwind_ens thread_token(t) &*& *self |-> ?v1 &*& <Self>.own(t, v1);
}

impl<F> MultiCharEq for F
where
    F: FnMut(char) -> bool,
{
    #[inline]
    fn matches(&mut self, c: char) -> bool
    //  req thread_token(?t) &*& t == currentThread &*& *self |-> ?v0 &*& <Self>.own(t, v0) &*& char_own(t, c);
    //  ens thread_token(t) &*& *self |-> ?v1 &*& <Self>.own(t, v1);
    //  on_unwind_ens thread_token(t) &*& *self |-> ?v1 &*& <Self>.own(t, v1);
    {
        //  close_tuple_1_own(t, std_tuple_1_::<char> { 0: c });
        (*self)(c)
    }
}

impl<const N: usize> MultiCharEq for [char; N] {
    #[inline]
    fn matches(&mut self, /* ~mut@*/ c: char) -> bool
    //  req thread_token(?tt) &*& tt == currentThread &*& *self |-> ?before &*& <Self>.own(tt, before) &*& char_own(tt, c);
    //  ens thread_token(tt) &*& *self |-> ?after &*& <Self>.own(tt, after);
    //  on_unwind_ens false;
    {
        //  let k = begin_lifetime();
        //  close Array_full_borrow_content::<char, N>(tt, self)();
        //  borrow(k, Array_full_borrow_content::<char, N>(tt, self));
        //  produce_type_interp::<[char; N]>();
        //  share_full_borrow::<[char; N]>(k, tt, self);
        //  let aref = precreate_ref(self);
        //  init_ref_share::<[char; N]>(k, tt, aref);
        //  let qi = open_frac_borrow(k, ref_initialized_(aref), 1/2);
        //  open [qi]ref_initialized_::<[char; N]>(aref)();
        //  open Array_share::<char, N>()(k, tt, aref);
        //  let sl = ptr_unsize_array::<char>(aref as pointer, int_of_const(typeid(N)));
        //  assert [?fs]array_share::<char>(k, tt, _, _);
        //  close [fs]slice_share::<char>()(k, tt, sl);
        //  leak [fs]slice_share::<char>()(k, tt, sl);
        //  let cref = precreate_ref(&c);
        //  init_ref_readonly(cref, 1/2);
        let result = self.contains(&c);
        //  end_ref_readonly(cref);
        //  close [qi]ref_initialized_::<[char; N]>(aref)();
        //  close_frac_borrow(qi, ref_initialized_(aref));
        //  end_lifetime(k);
        //  borrow_end(k, Array_full_borrow_content::<char, N>(tt, self));
        //  open Array_full_borrow_content::<char, N>(tt, self)();
        //  leak type_interp::<[char; N]>();
        //  open char_own(tt, c);
        return result;
    }
}

impl<'b, const N: usize> MultiCharEq for &'b [char; N] {
    #[inline]
    fn matches(&mut self, /* ~mut@*/ c: char) -> bool
    //  req thread_token(?tt) &*& tt == currentThread &*& *self |-> ?before &*& [_]Array_share::<char, N>()('b, tt, before) &*& char_own(tt, c);
    //  ens thread_token(tt) &*& *self |-> before &*& [_]Array_share::<char, N>()('b, tt, before);
    //  on_unwind_ens false;
    /* 
    safety_proof {
        assert *self |-> ?v;
        if !__verifast_generated_contract_check { open Shared_ref_own::<'b, [char; N]>()(currentThread, v); }
        let match_call_outcome = call();
        match match_call_outcome {
            returning(value) => { if !__verifast_generated_contract_check { close Shared_ref_own::<'b, [char; N]>()(currentThread, v); } }
            unwinding => {}
        }
    }
    @*/
    {
        //  let qread = lifetime_token_trade(func_lft, 1, 'b);
        //  open Array_share::<char, N>()('b, tt, before);
        //  let sl = ptr_unsize_array::<char>(before as pointer, int_of_const(typeid(N)));
        //  assert [?fs]array_share::<char>('b, tt, _, _);
        //  close [fs]slice_share::<char>()('b, tt, sl);
        //  leak [fs]slice_share::<char>()('b, tt, sl);
        //  let cref = precreate_ref(&c);
        //  init_ref_readonly(cref, 1/2);
        let result = self.contains/* ::<char, 'b, 'static>@*/(&c);
        //  end_ref_readonly(cref);
        //  lifetime_token_trade_back(qread, 'b);
        //  open char_own(tt, c);
        return result;
    }
}

impl<'b> MultiCharEq for &'b [char] {
    #[inline]
    fn matches(&mut self, /* ~mut@*/ c: char) -> bool
    //  req thread_token(?tt) &*& tt == currentThread &*& *self |-> ?before &*& [_]slice_share::<char>()('b, tt, before) &*& char_own(tt, c);
    //  ens thread_token(tt) &*& *self |-> before &*& [_]slice_share::<char>()('b, tt, before);
    //  on_unwind_ens false;
    /* 
    safety_proof {
        assert *self |-> ?v;
        if !__verifast_generated_contract_check { open Shared_ref_own::<'b, [char]>()(currentThread, v); }
        let match_call_outcome = call();
        match match_call_outcome {
            returning(value) => { if !__verifast_generated_contract_check { close Shared_ref_own::<'b, [char]>()(currentThread, v); } }
            unwinding => {}
        }
    }
    @*/
    {
        //  let qread = lifetime_token_trade(func_lft, 1, 'b);
        //  let cref = precreate_ref(&c);
        //  init_ref_readonly(cref, 1/2);
        let result = self.contains/* ::<char, 'b, 'static>@*/(&c);
        //  end_ref_readonly(cref);
        //  lifetime_token_trade_back(qread, 'b);
        //  open char_own(tt, c);
        return result;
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
    fn into_searcher(self, haystack: &str) -> MultiCharEqSearcher<'_, C>
    //  req thread_token(?t) &*& [?q]lifetime_token('_) &*& <C>.own(t, self.0) &*& [_]str_share('_, t, haystack);
    /* 
    ens thread_token(t) &*& [q]lifetime_token('_) &*& <MultiCharEqSearcher<'_, C>>.own(t, result) &*&
        result.haystack == haystack;
    @*/
    //  on_unwind_ens false;
    /* 
    safety_proof {
        open <MultiCharEqPattern<C>>.own(_t, self);
        call();
    }
    @*/
    {
        //  str_share_to_bytes('_, t, haystack, q);
        let result = MultiCharEqSearcher { haystack, char_eq: self.0, char_indices: haystack.char_indices/* ::<'_>@*/() };
        //  assert [_]str_bytes('_, haystack, ?hb);
        //  str_bytes_facts('_, haystack, hb);
        //  close <MultiCharEqSearcher<'_, C>>.own(t, result);
        result
    }
}

/*@

// C for MultiCharEqSearcher: the haystack is valid UTF-8 (str_bytes); `char_indices` has the window
// [offset, offset + as_str().len()) of the haystack left, both ends char boundaries; `char_eq` is owned.
pred<'a, C> <MultiCharEqSearcher<'a, C>>.own(t, s) =
    [_]str_bytes('a, s.haystack, ?hb) &*& <C>.own(t, s.char_eq) &*&
    s.char_indices.as_str() as *u8 == s.haystack as *u8 + s.char_indices.offset() &*&
    0 <= s.char_indices.as_str().len() &*&
    s.char_indices.offset() + s.char_indices.as_str().len() <= length(hb) &*&
    is_char_boundary(hb, s.char_indices.offset()) == true &*&
    is_char_boundary(hb, s.char_indices.offset() + s.char_indices.as_str().len()) == true;

// Shared access snapshots the outer record and retains persistent haystack bytes.
// Matcher ownership stays in the full-borrow restoration context; the getter neither
// shares the callback nor requires callback purity.
pred<'a, C> <MultiCharEqSearcher<'a, C>>.share(k, t, l) = [_]exists::<MultiCharEqSearcher<'a, C>>(?s) &*& [_]frac_borrow(k, mk_points_to(l, s)) &*& [_]str_bytes('a, s.haystack, ?hb);

lem MultiCharEqSearcher_share_mono<'a, C>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *MultiCharEqSearcher<'a, C>)
    req lifetime_inclusion(k1, k) == true &*& [_]MultiCharEqSearcher_share::<'a, C>(k, t, l);
    ens [_]MultiCharEqSearcher_share::<'a, C>(k1, t, l);
{
    open MultiCharEqSearcher_share::<'a, C>(k, t, l);
    assert [_]exists::<MultiCharEqSearcher<'a, C>>(?s);
    frac_borrow_mono(k, k1, mk_points_to(l, s));
    close MultiCharEqSearcher_share::<'a, C>(k1, t, l);
    leak MultiCharEqSearcher_share::<'a, C>(k1, t, l);
}

lem MultiCharEqSearcher_share_upcast<'a0, 'a1, C0, C1>(k: lifetime_t, t: thread_id_t, l: *MultiCharEqSearcher<'a0, C0>)
    req [_]MultiCharEqSearcher_share::<'a0, C0>(k, t, l) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<MultiCharEqSearcher<'a0, C0>, MultiCharEqSearcher<'a1, C1>>() == true;
    ens [_]MultiCharEqSearcher_share::<'a1, C1>(k, t, l as *MultiCharEqSearcher<'a1, C1>);
{
    open MultiCharEqSearcher_share::<'a0, C0>(k, t, l);
    assert [_]exists::<MultiCharEqSearcher<'a0, C0>>(?v);
    let l1 = l as *MultiCharEqSearcher<'a1, C1>;
    let v1 = upcast::<MultiCharEqSearcher<'a0, C0>, MultiCharEqSearcher<'a1, C1>>(v);
    MultiCharEqSearcher_upcast::<'a0, 'a1, C0, C1>(v);
    assert [_]str_bytes('a0, v.haystack, ?hb);
    open str_bytes('a0, v.haystack, hb);
    frac_borrow_mono('a0, 'a1, mk_array(v.haystack as *u8, v.haystack.len(), hb));
    close str_bytes('a1, v.haystack, hb);
    leak str_bytes('a1, v.haystack, hb);
    produce_lem_ptr_chunk implies_frac(mk_points_to(l, v), mk_points_to(l1, v1))() {
        open [?f]mk_points_to::<MultiCharEqSearcher<'a0, C0>>(l, v)();
        points_to_upcast::<MultiCharEqSearcher<'a0, C0>, MultiCharEqSearcher<'a1, C1>>(l);
        close [f]mk_points_to::<MultiCharEqSearcher<'a1, C1>>(l1, v1)();
    } {
        produce_lem_ptr_chunk implies_frac(mk_points_to(l1, v1), mk_points_to(l, v))() {
            open [?f]mk_points_to::<MultiCharEqSearcher<'a1, C1>>(l1, v1)();
            points_to_downcast::<MultiCharEqSearcher<'a0, C0>, MultiCharEqSearcher<'a1, C1>>(l, v);
            close [f]mk_points_to::<MultiCharEqSearcher<'a0, C0>>(l, v)();
        } {
            frac_borrow_implies(k, mk_points_to(l, v), mk_points_to(l1, v1));
        }
    }
    close exists::<MultiCharEqSearcher<'a1, C1>>(v1);
    leak exists::<MultiCharEqSearcher<'a1, C1>>(v1);
    close MultiCharEqSearcher_share::<'a1, C1>(k, t, l1);
    leak MultiCharEqSearcher_share::<'a1, C1>(k, t, l1);
}

lem MultiCharEqSearcher_sync<'a, C>(k: lifetime_t, t: thread_id_t, t1: thread_id_t, l: *MultiCharEqSearcher<'a, C>)
    req [_]MultiCharEqSearcher_share::<'a, C>(k, t, l);
    ens [_]MultiCharEqSearcher_share::<'a, C>(k, t1, l);
{
    open MultiCharEqSearcher_share::<'a, C>(k, t, l);
    close MultiCharEqSearcher_share::<'a, C>(k, t1, l);
    leak MultiCharEqSearcher_share::<'a, C>(k, t1, l);
}

lem MultiCharEqSearcher_share_full<'a, C>(k: lifetime_t, t: thread_id_t, l: *MultiCharEqSearcher<'a, C>)
    req atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, MultiCharEqSearcher_full_borrow_content::<'a, C>(t, l));
    ens atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]MultiCharEqSearcher_share::<'a, C>(k, t, l);
{
    open_full_borrow_strong_m_(k, MultiCharEqSearcher_full_borrow_content::<'a, C>(t, l));
    open MultiCharEqSearcher_full_borrow_content::<'a, C>(t, l)();
    assert *l |-> ?s;
    open MultiCharEqSearcher_own::<'a, C>(t, s);
    close MultiCharEqSearcher_own::<'a, C>(t, s);
    close mk_points_to::<MultiCharEqSearcher<'a, C>>(l, s)();
    {
        pred Ctx() = MultiCharEqSearcher_own::<'a, C>(t, s);
        close Ctx();
        produce_lem_ptr_chunk restore_full_borrow_(Ctx, mk_points_to(l, s), MultiCharEqSearcher_full_borrow_content::<'a, C>(t, l))() {
            open Ctx();
            open mk_points_to::<MultiCharEqSearcher<'a, C>>(l, s)();
            close MultiCharEqSearcher_full_borrow_content::<'a, C>(t, l)();
        } {
            close_full_borrow_strong_m_();
        }
    }
    full_borrow_into_frac_m(k, mk_points_to(l, s));
    close exists::<MultiCharEqSearcher<'a, C>>(s);
    leak exists::<MultiCharEqSearcher<'a, C>>(s);
    close MultiCharEqSearcher_share::<'a, C>(k, t, l);
    leak MultiCharEqSearcher_share::<'a, C>(k, t, l);
}

// Read access through a shared MultiCharEqSearcher (generic, so callers need not name the lifetime).
pred mce_share_token<'a, C>(k: lifetime_t, l: *MultiCharEqSearcher<'a, C>, s: MultiCharEqSearcher<'a, C>, fq: real, q: real) =
    close_frac_borrow_token(fq, mk_points_to(l, s), q, k);

lem mce_share_read<'a, C>(k: lifetime_t, t: thread_id_t, l: *MultiCharEqSearcher<'a, C>, q: real) -> real
    nonghost_callers_only
    req [_]MultiCharEqSearcher_share::<'a, C>(k, t, l) &*& [q]lifetime_token(k);
    ens [result](*l |-> ?s) &*& mce_share_token::<'a, C>(k, l, s, result, q) &*& [_]str_bytes('a, s.haystack, ?hb);
{
    open MultiCharEqSearcher_share::<'a, C>(k, t, l);
    assert [_]exists::<MultiCharEqSearcher<'a, C>>(?s);
    let fq = open_frac_borrow(k, mk_points_to(l, s), q);
    open [fq]mk_points_to::<MultiCharEqSearcher<'a, C>>(l, s)();
    close mce_share_token::<'a, C>(k, l, s, fq, q);
    return fq;
}

lem mce_share_unread<'a, C>(k: lifetime_t, l: *MultiCharEqSearcher<'a, C>)
    nonghost_callers_only
    req [?fq](*l |-> ?s) &*& mce_share_token::<'a, C>(k, l, s, fq, ?q);
    ens [q]lifetime_token(k);
{
    open mce_share_token::<'a, C>(k, l, s, fq, q);
    close [fq]mk_points_to::<MultiCharEqSearcher<'a, C>>(l, s)();
    close_frac_borrow(fq, mk_points_to(l, s));
}

lem init_ref_MultiCharEqSearcher<'a, C>(p: *MultiCharEqSearcher<'a, C>)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]MultiCharEqSearcher_share::<'a, C>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]MultiCharEqSearcher_share::<'a, C>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open MultiCharEqSearcher_share::<'a, C>(k, t, x);
    assert [_]exists::<MultiCharEqSearcher<'a, C>>(?s);
    open_frac_borrow_for_init_ref_lemma(mk_points_to(x, s), q);
    open [?fr]mk_points_to::<MultiCharEqSearcher<'a, C>>(x, s)();
    init_ref_readonly(p, 1/2);
    close [fr/2]mk_points_to::<MultiCharEqSearcher<'a, C>>(p, s)();
    {
        pred Ctx() = ref_readonly_end_token(p, x, fr/2) &*& [fr/2](*x |-> s);
        close Ctx();
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<MultiCharEqSearcher<'a, C>>(Ctx, fr, mk_points_to(p, s), p, mk_points_to(x, s))() {
            open Ctx();
            open [fr/2]mk_points_to::<MultiCharEqSearcher<'a, C>>(p, s)();
            end_ref_readonly(p);
            close [fr]mk_points_to::<MultiCharEqSearcher<'a, C>>(x, s)();
        } {
            close_frac_borrow_for_init_ref_lemma::<MultiCharEqSearcher<'a, C>>();
        }
    }
    close MultiCharEqSearcher_share::<'a, C>(k, t, p);
    leak MultiCharEqSearcher_share::<'a, C>(k, t, p);
}


lem MultiCharEqSearcher_drop<'a, C>()
    req MultiCharEqSearcher_own::<'a, C>(?_t, ?_v);
    ens <C>.own(_t, _v.char_eq);
{
    open <MultiCharEqSearcher<'a, C>>.own(_t, _v);
    leak [_]str_bytes(_, _, _);
}

// MultiCharEqSearcher_own_mono follows CharSearcher_own_mono below (it calls str_bytes_mono).

lem MultiCharEqSearcher_send<'a, C>(t1: thread_id_t)
    req type_interp::<C>() &*& is_Send(typeid(C)) == true &*& MultiCharEqSearcher_own::<'a, C>(?t0, ?v);
    ens type_interp::<C>() &*& MultiCharEqSearcher_own::<'a, C>(t1, v);
{
    open <MultiCharEqSearcher<'a, C>>.own(t0, v);
    Send::send::<C>(t0, t1, v.char_eq);
    close <MultiCharEqSearcher<'a, C>>.own(t1, v);
}

@*/

unsafe impl<'a, C: MultiCharEq> Searcher<'a> for MultiCharEqSearcher<'a, C> {
    #[inline]
    fn haystack(&self) -> &'a str
    //  req [?f](*self |-> ?s) &*& [_]str_bytes('a, s.haystack, ?hb);
    //  ens [f](*self |-> s) &*& result == s.haystack;
    //  on_unwind_ens false;
    /* 
    safety_proof {
        assert [?q]lifetime_token(?k);
        let fq = mce_share_read(k, _t, self, q);
        assert [?fp](*self |-> ?s);
        assert [_]str_bytes('a, s.haystack, ?hb);
        let r = call();
        match r {
            returning(value) => {
                mce_share_unread(k, self);
                open str_bytes('a, s.haystack, hb);
                close exists::<list<u8>>(hb);
                close str_share('a, _t, s.haystack);
                leak str_share('a, _t, s.haystack);
            }
            unwinding => {}
        }
    }
    @*/
    {
        self.haystack
    }
    #[inline]
    fn next(&mut self) -> SearchStep
    //  req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <MultiCharEqSearcher<'a, C>>.own(t, s0);
    /* 
    ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <MultiCharEqSearcher<'a, C>>.own(t, s1) &*&
        <SearchStep>.own(t, result) &*& s1.haystack == s0.haystack &*&
        [_]Hay('a, s0.haystack)(?hb) &*& step_ok(result, hb) == true;
    @*/
    /* 
    on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& struct_MultiCharEqSearcher_padding::<'a, C>(self) &*&
        (*self).haystack |-> s0.haystack &*& (*self).char_eq |-> ?eq1 &*& <C>.own(t, eq1) &*&
        (*self).char_indices |-> ?ci1 &*& [_]str_bytes('a, s0.haystack, ?hb) &*&
        ci1.as_str() as *u8 == s0.haystack as *u8 + ci1.offset() &*&
        0 <= ci1.as_str().len() &*& ci1.offset() + ci1.as_str().len() <= length(hb) &*&
        is_char_boundary(hb, ci1.offset()) == true &*&
        is_char_boundary(hb, ci1.offset() + ci1.as_str().len()) == true;
    @*/
    /* 
    safety_proof {
        let bridge_result = call();
        match bridge_result {
            returning(value) => {}
            unwinding => {
                close_points_to(self);
                assert *self |-> ?after;
                close <MultiCharEqSearcher<'a, C>>.own(currentThread, after);
            }
        }
    }
    @*/
    {
        //  open <MultiCharEqSearcher<'a, C>>.own(t, s0);
        //  assert [_]str_bytes('a, s0.haystack, ?hb);
        //  str_bytes_facts('a, s0.haystack, hb);
        //  let qp = open_str_pts('a, s0.haystack, hb, qa);
        //  let o = s0.char_indices.offset();
        //  let pl = s0.char_indices.as_str().len();
        //  array_split_n(s0.haystack as *u8, length(hb), o);
        //  array_split_n(s0.haystack as *u8 + o, length(hb) - o, pl);
        //  utf8_window_valid(hb, o, o + pl);
        //  open_points_to(self);
        let s = &mut self.char_indices;
        // Compare lengths of the internal byte slice iterator
        // to find length of current char
        //  let r0 = precreate_ref(s);
        //  init_ref_readonly(r0, 1/2);
        let pre_len = s.as_str().len();
        //  end_ref_readonly(r0);
        if let Some((i, c)) = s.next() {
            //  char_next_boundary(hb, o, o + pl);
            //  array_split_n(s0.haystack as *u8 + o, pl, char_len_utf8(c));
            //  let r1 = precreate_ref(s);
            //  init_ref_readonly(r1, 1/2);
            let len = s.as_str().len();
            //  end_ref_readonly(r1);
            //  array_join_n(s0.haystack as *u8 + o, char_len_utf8(c), pl - (char_len_utf8(c)));
            //  let k = utf8_seq_len(head(take(pl, drop(o, hb))));
            //  array_join_n(s0.haystack as *u8 + o, pl, length(hb) - o - pl);
            //  append_take_drop_n(drop(o, hb), pl);
            //  array_join_n(s0.haystack as *u8, o, length(hb) - o);
            //  append_take_drop_n(hb, o);
            //  close_str_pts('a, s0.haystack, hb);
            //  close Hay('a, s0.haystack)(hb);
            //  leak Hay('a, s0.haystack)(hb);
            let char_len = pre_len - len;
            //  close char_own(t, c);
            if self.char_eq.matches(c) {
                //  close_points_to(self);
                //  assert *self |-> ?s1;
                //  close <MultiCharEqSearcher<'a, C>>.own(t, s1);
                //  close SearchStep_own(t, SearchStep::Match(o, o + k));
                return SearchStep::Match(i, i + char_len);
            } else {
                //  close_points_to(self);
                //  assert *self |-> ?s1;
                //  close <MultiCharEqSearcher<'a, C>>.own(t, s1);
                //  close SearchStep_own(t, SearchStep::Reject(o, o + k));
                return SearchStep::Reject(i, i + char_len);
            }
        }
        //  array_join_n(s0.haystack as *u8 + o, pl, length(hb) - o - pl);
        //  append_take_drop_n(drop(o, hb), pl);
        //  array_join_n(s0.haystack as *u8, o, length(hb) - o);
        //  append_take_drop_n(hb, o);
        //  close_str_pts('a, s0.haystack, hb);
        //  close_points_to(self);
        //  assert *self |-> ?s1;
        //  close <MultiCharEqSearcher<'a, C>>.own(t, s1);
        //  close Hay('a, s0.haystack)(hb);
            //  leak Hay('a, s0.haystack)(hb);
        //  close SearchStep_own(t, SearchStep::Done);
        SearchStep::Done
    }
}

unsafe impl<'a, C: MultiCharEq> ReverseSearcher<'a> for MultiCharEqSearcher<'a, C> {
    #[inline]
    fn next_back(&mut self) -> SearchStep
    //  req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <MultiCharEqSearcher<'a, C>>.own(t, s0);
    /* 
    ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <MultiCharEqSearcher<'a, C>>.own(t, s1) &*&
        <SearchStep>.own(t, result) &*& s1.haystack == s0.haystack &*&
        [_]Hay('a, s0.haystack)(?hb) &*& step_ok(result, hb) == true;
    @*/
    /* 
    on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& struct_MultiCharEqSearcher_padding::<'a, C>(self) &*&
        (*self).haystack |-> s0.haystack &*& (*self).char_eq |-> ?eq1 &*& <C>.own(t, eq1) &*&
        (*self).char_indices |-> ?ci1 &*& [_]str_bytes('a, s0.haystack, ?hb) &*&
        ci1.as_str() as *u8 == s0.haystack as *u8 + ci1.offset() &*&
        0 <= ci1.as_str().len() &*& ci1.offset() + ci1.as_str().len() <= length(hb) &*&
        is_char_boundary(hb, ci1.offset()) == true &*&
        is_char_boundary(hb, ci1.offset() + ci1.as_str().len()) == true;
    @*/
    /* 
    safety_proof {
        let bridge_result = call();
        match bridge_result {
            returning(value) => {}
            unwinding => {
                close_points_to(self);
                assert *self |-> ?after;
                close <MultiCharEqSearcher<'a, C>>.own(currentThread, after);
            }
        }
    }
    @*/
    {
        //  open <MultiCharEqSearcher<'a, C>>.own(t, s0);
        //  assert [_]str_bytes('a, s0.haystack, ?hb);
        //  str_bytes_facts('a, s0.haystack, hb);
        //  let qp = open_str_pts('a, s0.haystack, hb, qa);
        //  let o = s0.char_indices.offset();
        //  let pl = s0.char_indices.as_str().len();
        //  array_split_n(s0.haystack as *u8, length(hb), o);
        //  array_split_n(s0.haystack as *u8 + o, length(hb) - o, pl);
        //  utf8_window_valid(hb, o, o + pl);
        //  open_points_to(self);
        let s = &mut self.char_indices;
        // Compare lengths of the internal byte slice iterator
        // to find length of current char
        //  let r0 = precreate_ref(s);
        //  init_ref_readonly(r0, 1/2);
        let pre_len = s.as_str().len();
        //  end_ref_readonly(r0);
        if let Some((i, c)) = s.next_back() {
            //  array_split_n(s0.haystack as *u8 + o, pl, pl - char_len_utf8(c));
            //  let r1 = precreate_ref(s);
            //  init_ref_readonly(r1, 1/2);
            let len = s.as_str().len();
            //  end_ref_readonly(r1);
            //  array_join_n(s0.haystack as *u8 + o, pl - char_len_utf8(c), pl - (pl - char_len_utf8(c)));
            //  char_back_boundary(hb, o, o + pl, len);
            //  array_join_n(s0.haystack as *u8 + o, pl, length(hb) - o - pl);
            //  append_take_drop_n(drop(o, hb), pl);
            //  array_join_n(s0.haystack as *u8, o, length(hb) - o);
            //  append_take_drop_n(hb, o);
            //  close_str_pts('a, s0.haystack, hb);
            //  close Hay('a, s0.haystack)(hb);
            //  leak Hay('a, s0.haystack)(hb);
            let char_len = pre_len - len;
            //  close char_own(t, c);
            if self.char_eq.matches(c) {
                //  close_points_to(self);
                //  assert *self |-> ?s1;
                //  close <MultiCharEqSearcher<'a, C>>.own(t, s1);
                //  close SearchStep_own(t, SearchStep::Match(o + len, o + pl));
                return SearchStep::Match(i, i + char_len);
            } else {
                //  close_points_to(self);
                //  assert *self |-> ?s1;
                //  close <MultiCharEqSearcher<'a, C>>.own(t, s1);
                //  close SearchStep_own(t, SearchStep::Reject(o + len, o + pl));
                return SearchStep::Reject(i, i + char_len);
            }
        }
        //  array_join_n(s0.haystack as *u8 + o, pl, length(hb) - o - pl);
        //  append_take_drop_n(drop(o, hb), pl);
        //  array_join_n(s0.haystack as *u8, o, length(hb) - o);
        //  append_take_drop_n(hb, o);
        //  close_str_pts('a, s0.haystack, hb);
        //  close_points_to(self);
        //  assert *self |-> ?s1;
        //  close <MultiCharEqSearcher<'a, C>>.own(t, s1);
        //  close Hay('a, s0.haystack)(hb);
            //  leak Hay('a, s0.haystack)(hb);
        //  close SearchStep_own(t, SearchStep::Done);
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
    (@rest, $a:lifetime, $t:ty, $pmap:expr, $smap:expr) => {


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

/*@
fix owned_pred<T>(v: T) -> pred(thread_id_t, T) { <T>.own }
lem close_mce_own<'a, C>(t: thread_id_t, s: MultiCharEqSearcher<'a, C>)
    req [_]str_bytes('a, s.haystack, ?hb) &*& <C>.own(t, s.char_eq) &*&
        s.char_indices.as_str() as *u8 == s.haystack as *u8 + s.char_indices.offset() &*&
        0 <= s.char_indices.as_str().len() &*& s.char_indices.offset() + s.char_indices.as_str().len() <= length(hb) &*&
        is_char_boundary(hb, s.char_indices.offset()) == true &*&
        is_char_boundary(hb, s.char_indices.offset() + s.char_indices.as_str().len()) == true;
    ens <MultiCharEqSearcher<'a, C>>.own(t, s);
{ close <MultiCharEqSearcher<'a, C>>.own(t, s); }
type_pred_decl <Self>.wrapper_padding: pred(*Self);
pred<'a, N> <CharArraySearcher<'a, N>>.wrapper_padding(p) = struct_CharArraySearcher_padding::<'a, N>(p) &*& 0 <= int_of_const(typeid(N)) &*& pointer_within_limits(&(*p).0.char_eq) == true &*& &(*p).0.char_eq as usize != 0 &*& (&(*p).0.char_eq as usize) % std::mem::align_of::<char>() == 0;
pred<'a, 'b, N> <CharArrayRefSearcher<'a, 'b, N>>.wrapper_padding(p) = struct_CharArrayRefSearcher_padding::<'a, 'b, N>(p);
pred<'a, 'b> <CharSliceSearcher<'a, 'b>>.wrapper_padding(p) = struct_CharSliceSearcher_padding::<'a, 'b>(p);
pred<'a, F> <CharPredicateSearcher<'a, F>>.wrapper_padding(p) = struct_CharPredicateSearcher_padding::<'a, F>(p);
@*/

// BEGIN C20 WRAPPER SHARING
/*@
// The whole wrapper record is readonly while shared. Matcher ownership is retained
// in the full-borrow restoration context, allowing arbitrary stateful callbacks.
pred readonly_wrapper_share<T>(k: lifetime_t, t: thread_id_t, l: *T) =
    [_]exists::<T>(?s) &*& [_]frac_borrow(k, mk_points_to(l, s)) &*& [_](<T>.hay)(s)(?hb);

pred wrapper_share_token<T>(k: lifetime_t, l: *T, s: T, fq: real, q: real) =
    close_frac_borrow_token(fq, mk_points_to(l, s), q, k);

lem wrapper_share_read<T>(k: lifetime_t, t: thread_id_t, l: *T, q: real) -> real
    nonghost_callers_only
    req [_]readonly_wrapper_share(k, t, l) &*& [q]lifetime_token(k);
    ens [result](*l |-> ?s) &*& wrapper_share_token(k, l, s, result, q) &*& [_](<T>.hay)(s)(?hb);
{
    open readonly_wrapper_share(k, t, l);
    assert [_]exists::<T>(?s);
    let fq = open_frac_borrow(k, mk_points_to(l, s), q);
    open [fq]mk_points_to::<T>(l, s)();
    close wrapper_share_token(k, l, s, fq, q);
    return fq;
}

lem wrapper_share_unread<T>(k: lifetime_t, l: *T)
    nonghost_callers_only
    req [?fq](*l |-> ?s) &*& wrapper_share_token(k, l, s, fq, ?q);
    ens [q]lifetime_token(k);
{
    open wrapper_share_token(k, l, s, fq, q);
    close [fq]mk_points_to::<T>(l, s)();
    close_frac_borrow(fq, mk_points_to(l, s));
}

pred<'a, N> <CharArraySearcher<'a, N>>.share(k, t, l) = [_]readonly_wrapper_share(k, t, l);

lem CharArraySearcher_share_mono<'a, N: ?Sized>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *CharArraySearcher<'a, N>)
    req lifetime_inclusion(k1, k) == true &*& [_]CharArraySearcher_share::<'a, N>(k, t, l);
    ens [_]CharArraySearcher_share::<'a, N>(k1, t, l);
{
    open CharArraySearcher_share::<'a, N>(k, t, l);
    open readonly_wrapper_share(k, t, l);
    assert [_]exists::<CharArraySearcher<'a, N>>(?s);
    frac_borrow_mono(k, k1, mk_points_to(l, s));
    close readonly_wrapper_share(k1, t, l);
    leak readonly_wrapper_share(k1, t, l);
    close CharArraySearcher_share::<'a, N>(k1, t, l);
    leak CharArraySearcher_share::<'a, N>(k1, t, l);
}

lem CharArraySearcher_sync<'a, N: ?Sized>(t1: thread_id_t)
    req [_]CharArraySearcher_share::<'a, N>(?k, ?t, ?l);
    ens [_]CharArraySearcher_share::<'a, N>(k, t1, l);
{
    open CharArraySearcher_share::<'a, N>(k, t, l);
    open readonly_wrapper_share(k, t, l);
    close readonly_wrapper_share(k, t1, l);
    leak readonly_wrapper_share(k, t1, l);
    close CharArraySearcher_share::<'a, N>(k, t1, l);
    leak CharArraySearcher_share::<'a, N>(k, t1, l);
}

lem CharArraySearcher_share_full<'a, N: ?Sized>(k: lifetime_t, t: thread_id_t, l: *CharArraySearcher<'a, N>)
    req atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, CharArraySearcher_full_borrow_content::<'a, N>(t, l));
    ens atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]CharArraySearcher_share::<'a, N>(k, t, l);
{
    open_full_borrow_strong_m_(k, CharArraySearcher_full_borrow_content::<'a, N>(t, l));
    open CharArraySearcher_full_borrow_content::<'a, N>(t, l)();
    assert (*l).0 |-> ?inner;
    open CharArraySearcher_own::<'a, N>(t, CharArraySearcher::<'a, N> { 0: inner });
    close CharArraySearcher_own::<'a, N>(t, CharArraySearcher::<'a, N> { 0: inner });
    open_points_to(&(*l).0);
    close_points_to(l);
    assert *l |-> ?s;
    open CharArraySearcher_own::<'a, N>(t, s);
    open MultiCharEqSearcher_own::<'a, [char; N]>(t, s.0);
    assert [_]str_bytes('a, (s.0).haystack, ?hb);
    close MultiCharEqSearcher_own::<'a, [char; N]>(t, s.0);
    close CharArraySearcher_own::<'a, N>(t, s);
    close Hay('a, (s.0).haystack)(hb);
    leak Hay('a, (s.0).haystack)(hb);
    close mk_points_to::<CharArraySearcher<'a, N>>(l, s)();
    {
        pred Ctx() = CharArraySearcher_own::<'a, N>(t, s);
        close Ctx();
        produce_lem_ptr_chunk restore_full_borrow_(Ctx, mk_points_to(l, s), CharArraySearcher_full_borrow_content::<'a, N>(t, l))() {
            open Ctx();
            open mk_points_to::<CharArraySearcher<'a, N>>(l, s)();
            open_points_to(l);
            close_points_to(&(*l).0);
            close CharArraySearcher_full_borrow_content::<'a, N>(t, l)();
        } {
            close_full_borrow_strong_m_();
        }
    }
    full_borrow_into_frac_m(k, mk_points_to(l, s));
    close exists::<CharArraySearcher<'a, N>>(s);
    leak exists::<CharArraySearcher<'a, N>>(s);
    close readonly_wrapper_share(k, t, l);
    leak readonly_wrapper_share(k, t, l);
    close CharArraySearcher_share::<'a, N>(k, t, l);
    leak CharArraySearcher_share::<'a, N>(k, t, l);
}

lem init_ref_CharArraySearcher<'a, N: ?Sized>(p: *CharArraySearcher<'a, N>)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]CharArraySearcher_share::<'a, N>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]CharArraySearcher_share::<'a, N>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open CharArraySearcher_share::<'a, N>(k, t, x);
    open readonly_wrapper_share(k, t, x);
    assert [_]exists::<CharArraySearcher<'a, N>>(?s);
    open_frac_borrow_for_init_ref_lemma(mk_points_to(x, s), q);
    open [?fr]mk_points_to::<CharArraySearcher<'a, N>>(x, s)();
    init_ref_readonly(p, 1/2);
    close [fr/2]mk_points_to::<CharArraySearcher<'a, N>>(p, s)();
    {
        pred Ctx() = ref_readonly_end_token(p, x, fr/2) &*& [fr/2](*x |-> s);
        close Ctx();
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<CharArraySearcher<'a, N>>(Ctx, fr, mk_points_to(p, s), p, mk_points_to(x, s))() {
            open Ctx();
            open [fr/2]mk_points_to::<CharArraySearcher<'a, N>>(p, s)();
            end_ref_readonly(p);
            close [fr]mk_points_to::<CharArraySearcher<'a, N>>(x, s)();
        } {
            close_frac_borrow_for_init_ref_lemma::<CharArraySearcher<'a, N>>();
        }
    }
    close readonly_wrapper_share(k, t, p);
    leak readonly_wrapper_share(k, t, p);
    close CharArraySearcher_share::<'a, N>(k, t, p);
    leak CharArraySearcher_share::<'a, N>(k, t, p);
}

pred<'a, 'b, N> <CharArrayRefSearcher<'a, 'b, N>>.share(k, t, l) = [_]readonly_wrapper_share(k, t, l);

lem CharArrayRefSearcher_share_mono<'a, 'b, N: ?Sized>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *CharArrayRefSearcher<'a, 'b, N>)
    req lifetime_inclusion(k1, k) == true &*& [_]CharArrayRefSearcher_share::<'a, 'b, N>(k, t, l);
    ens [_]CharArrayRefSearcher_share::<'a, 'b, N>(k1, t, l);
{
    open CharArrayRefSearcher_share::<'a, 'b, N>(k, t, l);
    open readonly_wrapper_share(k, t, l);
    assert [_]exists::<CharArrayRefSearcher<'a, 'b, N>>(?s);
    frac_borrow_mono(k, k1, mk_points_to(l, s));
    close readonly_wrapper_share(k1, t, l);
    leak readonly_wrapper_share(k1, t, l);
    close CharArrayRefSearcher_share::<'a, 'b, N>(k1, t, l);
    leak CharArrayRefSearcher_share::<'a, 'b, N>(k1, t, l);
}

lem CharArrayRefSearcher_sync<'a, 'b, N: ?Sized>(t1: thread_id_t)
    req [_]CharArrayRefSearcher_share::<'a, 'b, N>(?k, ?t, ?l);
    ens [_]CharArrayRefSearcher_share::<'a, 'b, N>(k, t1, l);
{
    open CharArrayRefSearcher_share::<'a, 'b, N>(k, t, l);
    open readonly_wrapper_share(k, t, l);
    close readonly_wrapper_share(k, t1, l);
    leak readonly_wrapper_share(k, t1, l);
    close CharArrayRefSearcher_share::<'a, 'b, N>(k, t1, l);
    leak CharArrayRefSearcher_share::<'a, 'b, N>(k, t1, l);
}

lem CharArrayRefSearcher_share_full<'a, 'b, N: ?Sized>(k: lifetime_t, t: thread_id_t, l: *CharArrayRefSearcher<'a, 'b, N>)
    req atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, CharArrayRefSearcher_full_borrow_content::<'a, 'b, N>(t, l));
    ens atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]CharArrayRefSearcher_share::<'a, 'b, N>(k, t, l);
{
    open_full_borrow_strong_m_(k, CharArrayRefSearcher_full_borrow_content::<'a, 'b, N>(t, l));
    open CharArrayRefSearcher_full_borrow_content::<'a, 'b, N>(t, l)();
    close_points_to(l);
    assert *l |-> ?s;
    open CharArrayRefSearcher_own::<'a, 'b, N>(t, s);
    open MultiCharEqSearcher_own::<'a, &'b [char; N]>(t, s.0);
    assert [_]str_bytes('a, (s.0).haystack, ?hb);
    close MultiCharEqSearcher_own::<'a, &'b [char; N]>(t, s.0);
    close CharArrayRefSearcher_own::<'a, 'b, N>(t, s);
    close Hay('a, (s.0).haystack)(hb);
    leak Hay('a, (s.0).haystack)(hb);
    close mk_points_to::<CharArrayRefSearcher<'a, 'b, N>>(l, s)();
    {
        pred Ctx() = CharArrayRefSearcher_own::<'a, 'b, N>(t, s);
        close Ctx();
        produce_lem_ptr_chunk restore_full_borrow_(Ctx, mk_points_to(l, s), CharArrayRefSearcher_full_borrow_content::<'a, 'b, N>(t, l))() {
            open Ctx();
            open mk_points_to::<CharArrayRefSearcher<'a, 'b, N>>(l, s)();
            open_points_to(l);
            close_points_to(&(*l).0);
            close CharArrayRefSearcher_full_borrow_content::<'a, 'b, N>(t, l)();
        } {
            close_full_borrow_strong_m_();
        }
    }
    full_borrow_into_frac_m(k, mk_points_to(l, s));
    close exists::<CharArrayRefSearcher<'a, 'b, N>>(s);
    leak exists::<CharArrayRefSearcher<'a, 'b, N>>(s);
    close readonly_wrapper_share(k, t, l);
    leak readonly_wrapper_share(k, t, l);
    close CharArrayRefSearcher_share::<'a, 'b, N>(k, t, l);
    leak CharArrayRefSearcher_share::<'a, 'b, N>(k, t, l);
}

lem init_ref_CharArrayRefSearcher<'a, 'b, N: ?Sized>(p: *CharArrayRefSearcher<'a, 'b, N>)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]CharArrayRefSearcher_share::<'a, 'b, N>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]CharArrayRefSearcher_share::<'a, 'b, N>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open CharArrayRefSearcher_share::<'a, 'b, N>(k, t, x);
    open readonly_wrapper_share(k, t, x);
    assert [_]exists::<CharArrayRefSearcher<'a, 'b, N>>(?s);
    open_frac_borrow_for_init_ref_lemma(mk_points_to(x, s), q);
    open [?fr]mk_points_to::<CharArrayRefSearcher<'a, 'b, N>>(x, s)();
    init_ref_readonly(p, 1/2);
    close [fr/2]mk_points_to::<CharArrayRefSearcher<'a, 'b, N>>(p, s)();
    {
        pred Ctx() = ref_readonly_end_token(p, x, fr/2) &*& [fr/2](*x |-> s);
        close Ctx();
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<CharArrayRefSearcher<'a, 'b, N>>(Ctx, fr, mk_points_to(p, s), p, mk_points_to(x, s))() {
            open Ctx();
            open [fr/2]mk_points_to::<CharArrayRefSearcher<'a, 'b, N>>(p, s)();
            end_ref_readonly(p);
            close [fr]mk_points_to::<CharArrayRefSearcher<'a, 'b, N>>(x, s)();
        } {
            close_frac_borrow_for_init_ref_lemma::<CharArrayRefSearcher<'a, 'b, N>>();
        }
    }
    close readonly_wrapper_share(k, t, p);
    leak readonly_wrapper_share(k, t, p);
    close CharArrayRefSearcher_share::<'a, 'b, N>(k, t, p);
    leak CharArrayRefSearcher_share::<'a, 'b, N>(k, t, p);
}

pred<'a, 'b> <CharSliceSearcher<'a, 'b>>.share(k, t, l) = [_]readonly_wrapper_share(k, t, l);

lem CharSliceSearcher_share_mono<'a, 'b>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *CharSliceSearcher<'a, 'b>)
    req lifetime_inclusion(k1, k) == true &*& [_]CharSliceSearcher_share::<'a, 'b>(k, t, l);
    ens [_]CharSliceSearcher_share::<'a, 'b>(k1, t, l);
{
    open CharSliceSearcher_share::<'a, 'b>(k, t, l);
    open readonly_wrapper_share(k, t, l);
    assert [_]exists::<CharSliceSearcher<'a, 'b>>(?s);
    frac_borrow_mono(k, k1, mk_points_to(l, s));
    close readonly_wrapper_share(k1, t, l);
    leak readonly_wrapper_share(k1, t, l);
    close CharSliceSearcher_share::<'a, 'b>(k1, t, l);
    leak CharSliceSearcher_share::<'a, 'b>(k1, t, l);
}

lem CharSliceSearcher_sync<'a, 'b>(t1: thread_id_t)
    req [_]CharSliceSearcher_share::<'a, 'b>(?k, ?t, ?l);
    ens [_]CharSliceSearcher_share::<'a, 'b>(k, t1, l);
{
    open CharSliceSearcher_share::<'a, 'b>(k, t, l);
    open readonly_wrapper_share(k, t, l);
    close readonly_wrapper_share(k, t1, l);
    leak readonly_wrapper_share(k, t1, l);
    close CharSliceSearcher_share::<'a, 'b>(k, t1, l);
    leak CharSliceSearcher_share::<'a, 'b>(k, t1, l);
}

lem CharSliceSearcher_share_full<'a, 'b>(k: lifetime_t, t: thread_id_t, l: *CharSliceSearcher<'a, 'b>)
    req atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, CharSliceSearcher_full_borrow_content::<'a, 'b>(t, l));
    ens atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]CharSliceSearcher_share::<'a, 'b>(k, t, l);
{
    open_full_borrow_strong_m_(k, CharSliceSearcher_full_borrow_content::<'a, 'b>(t, l));
    open CharSliceSearcher_full_borrow_content::<'a, 'b>(t, l)();
    close_points_to(l);
    assert *l |-> ?s;
    open CharSliceSearcher_own::<'a, 'b>(t, s);
    open MultiCharEqSearcher_own::<'a, &'b [char]>(t, s.0);
    assert [_]str_bytes('a, (s.0).haystack, ?hb);
    close MultiCharEqSearcher_own::<'a, &'b [char]>(t, s.0);
    close CharSliceSearcher_own::<'a, 'b>(t, s);
    close Hay('a, (s.0).haystack)(hb);
    leak Hay('a, (s.0).haystack)(hb);
    close mk_points_to::<CharSliceSearcher<'a, 'b>>(l, s)();
    {
        pred Ctx() = CharSliceSearcher_own::<'a, 'b>(t, s);
        close Ctx();
        produce_lem_ptr_chunk restore_full_borrow_(Ctx, mk_points_to(l, s), CharSliceSearcher_full_borrow_content::<'a, 'b>(t, l))() {
            open Ctx();
            open mk_points_to::<CharSliceSearcher<'a, 'b>>(l, s)();
            open_points_to(l);
            close_points_to(&(*l).0);
            close CharSliceSearcher_full_borrow_content::<'a, 'b>(t, l)();
        } {
            close_full_borrow_strong_m_();
        }
    }
    full_borrow_into_frac_m(k, mk_points_to(l, s));
    close exists::<CharSliceSearcher<'a, 'b>>(s);
    leak exists::<CharSliceSearcher<'a, 'b>>(s);
    close readonly_wrapper_share(k, t, l);
    leak readonly_wrapper_share(k, t, l);
    close CharSliceSearcher_share::<'a, 'b>(k, t, l);
    leak CharSliceSearcher_share::<'a, 'b>(k, t, l);
}

lem init_ref_CharSliceSearcher<'a, 'b>(p: *CharSliceSearcher<'a, 'b>)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]CharSliceSearcher_share::<'a, 'b>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]CharSliceSearcher_share::<'a, 'b>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open CharSliceSearcher_share::<'a, 'b>(k, t, x);
    open readonly_wrapper_share(k, t, x);
    assert [_]exists::<CharSliceSearcher<'a, 'b>>(?s);
    open_frac_borrow_for_init_ref_lemma(mk_points_to(x, s), q);
    open [?fr]mk_points_to::<CharSliceSearcher<'a, 'b>>(x, s)();
    init_ref_readonly(p, 1/2);
    close [fr/2]mk_points_to::<CharSliceSearcher<'a, 'b>>(p, s)();
    {
        pred Ctx() = ref_readonly_end_token(p, x, fr/2) &*& [fr/2](*x |-> s);
        close Ctx();
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<CharSliceSearcher<'a, 'b>>(Ctx, fr, mk_points_to(p, s), p, mk_points_to(x, s))() {
            open Ctx();
            open [fr/2]mk_points_to::<CharSliceSearcher<'a, 'b>>(p, s)();
            end_ref_readonly(p);
            close [fr]mk_points_to::<CharSliceSearcher<'a, 'b>>(x, s)();
        } {
            close_frac_borrow_for_init_ref_lemma::<CharSliceSearcher<'a, 'b>>();
        }
    }
    close readonly_wrapper_share(k, t, p);
    leak readonly_wrapper_share(k, t, p);
    close CharSliceSearcher_share::<'a, 'b>(k, t, p);
    leak CharSliceSearcher_share::<'a, 'b>(k, t, p);
}

pred<'a, F> <CharPredicateSearcher<'a, F>>.share(k, t, l) = [_]readonly_wrapper_share(k, t, l);

lem CharPredicateSearcher_share_mono<'a, F>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *CharPredicateSearcher<'a, F>)
    req lifetime_inclusion(k1, k) == true &*& [_]CharPredicateSearcher_share::<'a, F>(k, t, l);
    ens [_]CharPredicateSearcher_share::<'a, F>(k1, t, l);
{
    open CharPredicateSearcher_share::<'a, F>(k, t, l);
    open readonly_wrapper_share(k, t, l);
    assert [_]exists::<CharPredicateSearcher<'a, F>>(?s);
    frac_borrow_mono(k, k1, mk_points_to(l, s));
    close readonly_wrapper_share(k1, t, l);
    leak readonly_wrapper_share(k1, t, l);
    close CharPredicateSearcher_share::<'a, F>(k1, t, l);
    leak CharPredicateSearcher_share::<'a, F>(k1, t, l);
}

lem CharPredicateSearcher_sync<'a, F>(t1: thread_id_t)
    req [_]CharPredicateSearcher_share::<'a, F>(?k, ?t, ?l);
    ens [_]CharPredicateSearcher_share::<'a, F>(k, t1, l);
{
    open CharPredicateSearcher_share::<'a, F>(k, t, l);
    open readonly_wrapper_share(k, t, l);
    close readonly_wrapper_share(k, t1, l);
    leak readonly_wrapper_share(k, t1, l);
    close CharPredicateSearcher_share::<'a, F>(k, t1, l);
    leak CharPredicateSearcher_share::<'a, F>(k, t1, l);
}

lem CharPredicateSearcher_share_full<'a, F>(k: lifetime_t, t: thread_id_t, l: *CharPredicateSearcher<'a, F>)
    req atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, CharPredicateSearcher_full_borrow_content::<'a, F>(t, l));
    ens atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]CharPredicateSearcher_share::<'a, F>(k, t, l);
{
    open_full_borrow_strong_m_(k, CharPredicateSearcher_full_borrow_content::<'a, F>(t, l));
    open CharPredicateSearcher_full_borrow_content::<'a, F>(t, l)();
    close_points_to(l);
    assert *l |-> ?s;
    open CharPredicateSearcher_own::<'a, F>(t, s);
    open MultiCharEqSearcher_own::<'a, F>(t, s.0);
    assert [_]str_bytes('a, (s.0).haystack, ?hb);
    close MultiCharEqSearcher_own::<'a, F>(t, s.0);
    close CharPredicateSearcher_own::<'a, F>(t, s);
    close Hay('a, (s.0).haystack)(hb);
    leak Hay('a, (s.0).haystack)(hb);
    close mk_points_to::<CharPredicateSearcher<'a, F>>(l, s)();
    {
        pred Ctx() = CharPredicateSearcher_own::<'a, F>(t, s);
        close Ctx();
        produce_lem_ptr_chunk restore_full_borrow_(Ctx, mk_points_to(l, s), CharPredicateSearcher_full_borrow_content::<'a, F>(t, l))() {
            open Ctx();
            open mk_points_to::<CharPredicateSearcher<'a, F>>(l, s)();
            open_points_to(l);
            close_points_to(&(*l).0);
            close CharPredicateSearcher_full_borrow_content::<'a, F>(t, l)();
        } {
            close_full_borrow_strong_m_();
        }
    }
    full_borrow_into_frac_m(k, mk_points_to(l, s));
    close exists::<CharPredicateSearcher<'a, F>>(s);
    leak exists::<CharPredicateSearcher<'a, F>>(s);
    close readonly_wrapper_share(k, t, l);
    leak readonly_wrapper_share(k, t, l);
    close CharPredicateSearcher_share::<'a, F>(k, t, l);
    leak CharPredicateSearcher_share::<'a, F>(k, t, l);
}

lem init_ref_CharPredicateSearcher<'a, F>(p: *CharPredicateSearcher<'a, F>)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]CharPredicateSearcher_share::<'a, F>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]CharPredicateSearcher_share::<'a, F>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open CharPredicateSearcher_share::<'a, F>(k, t, x);
    open readonly_wrapper_share(k, t, x);
    assert [_]exists::<CharPredicateSearcher<'a, F>>(?s);
    open_frac_borrow_for_init_ref_lemma(mk_points_to(x, s), q);
    open [?fr]mk_points_to::<CharPredicateSearcher<'a, F>>(x, s)();
    init_ref_readonly(p, 1/2);
    close [fr/2]mk_points_to::<CharPredicateSearcher<'a, F>>(p, s)();
    {
        pred Ctx() = ref_readonly_end_token(p, x, fr/2) &*& [fr/2](*x |-> s);
        close Ctx();
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<CharPredicateSearcher<'a, F>>(Ctx, fr, mk_points_to(p, s), p, mk_points_to(x, s))() {
            open Ctx();
            open [fr/2]mk_points_to::<CharPredicateSearcher<'a, F>>(p, s)();
            end_ref_readonly(p);
            close [fr]mk_points_to::<CharPredicateSearcher<'a, F>>(x, s)();
        } {
            close_frac_borrow_for_init_ref_lemma::<CharPredicateSearcher<'a, F>>();
        }
    }
    close readonly_wrapper_share(k, t, p);
    leak readonly_wrapper_share(k, t, p);
    close CharPredicateSearcher_share::<'a, F>(k, t, p);
    leak CharPredicateSearcher_share::<'a, F>(k, t, p);
}
@*/
// END C20 WRAPPER SHARING

macro_rules! searcher_methods {
    (forward) => {
        #[inline]
        fn haystack(&self) -> &'a str
        //  req [?f](*self |-> ?s) &*& [_]str_bytes('a, (s.0).haystack, ?hb);
        //  ens [f](*self |-> s) &*& result == (s.0).haystack;
        //  on_unwind_ens false;
        /* 
        safety_proof {
            assert [?q]lifetime_token('_);
            open <Self>.share('_, _t, self);
            let fq = wrapper_share_read('_, _t, self, q);
            assert [?fp](*self |-> ?s);
            open Hay('a, (s.0).haystack)(?hb);
            let getter_call_outcome = call();
            match getter_call_outcome {
                returning(value) => {
                    wrapper_share_unread('_, self);
                    open str_bytes('a, (s.0).haystack, hb);
                    close exists::<list<u8>>(hb);
                    close str_share('a, _t, (s.0).haystack);
                    leak str_share('a, _t, (s.0).haystack);
                }
                unwinding => {}
            }
        }
        @*/
        {
            //  open_points_to(self);
            //  close_points_to(&(*self).0, f);
            //  let r = precreate_ref(&(*self).0);
            //  init_ref_readonly(r, 1/2);
            let result = self.0.haystack();
            //  end_ref_readonly(r);
            //  open_points_to(&(*self).0);
            //  close_points_to(self, f);
            result
        }
        #[inline]
        fn next(&mut self) -> SearchStep
        //  req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
        /* 
        ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*&
            <SearchStep>.own(t, result) &*& (s1.0).haystack == (s0.0).haystack &*&
            [_]Hay('a, (s0.0).haystack)(?hb) &*& step_ok(result, hb) == true;
        @*/
        /* 
        on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& <Self>.wrapper_padding(self) &*&
            struct_MultiCharEqSearcher_padding(&(*self).0) &*&
            (*self).0.haystack |-> (s0.0).haystack &*& (*self).0.char_eq |-> ?eq1 &*& (owned_pred(eq1))(t, eq1) &*&
            (*self).0.char_indices |-> ?ci1 &*& [_]str_bytes('a, (s0.0).haystack, ?hb) &*&
            ci1.as_str() as *u8 == (s0.0).haystack as *u8 + ci1.offset() &*&
            0 <= ci1.as_str().len() &*& ci1.offset() + ci1.as_str().len() <= length(hb) &*&
            is_char_boundary(hb, ci1.offset()) == true &*&
            is_char_boundary(hb, ci1.offset() + ci1.as_str().len()) == true;
        @*/
        /* 
        safety_proof {
            let wrapper_call_outcome = call();
            match wrapper_call_outcome {
                returning(value) => {}
                unwinding => {
                    open <Self>.wrapper_padding(self);
                    open_points_to(&(*self).0.char_eq);
                    close_points_to(&(*self).0);
                    assert (*self).0 |-> ?inner;
                    close_mce_own(currentThread, inner);
                    open_points_to(&(*self).0);
                    close_points_to(self);
                    assert *self |-> ?after;
                    close <Self>.own(currentThread, after);
                }
            }
        }
        @*/
        {
            //  open <Self>.own(t, s0);
            //  open_points_to(self);
            //  close <Self>.wrapper_padding(self);
            //  close_points_to(&(*self).0);
            self.0.next()/*  { open_points_to(&(*self).0); open <Self>.wrapper_padding(self); close_points_to(self); assert *self |-> ?s1; close <Self>.own(t, s1); } @*/
        }
        #[inline]
        fn next_match(&mut self) -> Option<(usize, usize)>
        //  req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
        /* 
        ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <std::option::Option<(usize, usize)>>.own(t, result) &*&
            (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& [_](<Self>.hay)(s0)(?hb) &*&
            match result {
                Option::None => true,
                Option::Some(p) => p.0 <= p.1 &*& p.1 <= length(hb) &*& is_char_boundary(hb, p.0) == true &*& is_char_boundary(hb, p.1) == true
            };
        @*/
        /* 
        on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& <Self>.wrapper_padding(self) &*&
            (*self).0 |-> ?inner &*& (owned_pred(inner))(t, inner) &*& Hay('a, inner.haystack) == Hay('a, (s0.0).haystack);
        @*/
        /* 
        safety_proof {
            let wrapper_call_outcome = call();
            match wrapper_call_outcome {
                returning(value) => {}
                unwinding => {
                    open <Self>.wrapper_padding(self);
                    open_points_to(&(*self).0);
                    close_points_to(self);
                    assert *self |-> ?after;
                    close <Self>.own(currentThread, after);
                }
            }
        }
        @*/
        {
            //  open <Self>.own(t, s0);
            //  open_points_to(self);
            //  close <Self>.wrapper_padding(self);
            //  close_points_to(&(*self).0);
            self.0.next_match/* ::<_, 'a, _>@*/()/*  { open_points_to(&(*self).0); open <Self>.wrapper_padding(self); close_points_to(self); assert *self |-> ?s1; close <Self>.own(t, s1); } @*/
        }
        #[inline]
        fn next_reject(&mut self) -> Option<(usize, usize)>
        //  req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
        /* 
        ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <std::option::Option<(usize, usize)>>.own(t, result) &*&
            (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& [_](<Self>.hay)(s0)(?hb) &*&
            match result {
                Option::None => true,
                Option::Some(p) => p.0 <= p.1 &*& p.1 <= length(hb) &*& is_char_boundary(hb, p.0) == true &*& is_char_boundary(hb, p.1) == true
            };
        @*/
        /* 
        on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& <Self>.wrapper_padding(self) &*&
            (*self).0 |-> ?inner &*& (owned_pred(inner))(t, inner) &*& Hay('a, inner.haystack) == Hay('a, (s0.0).haystack);
        @*/
        /* 
        safety_proof {
            let wrapper_call_outcome = call();
            match wrapper_call_outcome {
                returning(value) => {}
                unwinding => {
                    open <Self>.wrapper_padding(self);
                    open_points_to(&(*self).0);
                    close_points_to(self);
                    assert *self |-> ?after;
                    close <Self>.own(currentThread, after);
                }
            }
        }
        @*/
        {
            //  open <Self>.own(t, s0);
            //  open_points_to(self);
            //  close <Self>.wrapper_padding(self);
            //  close_points_to(&(*self).0);
            self.0.next_reject/* ::<_, 'a, _>@*/()/*  { open_points_to(&(*self).0); open <Self>.wrapper_padding(self); close_points_to(self); assert *self |-> ?s1; close <Self>.own(t, s1); } @*/
        }
    };
    (reverse) => {
        #[inline]
        fn next_back(&mut self) -> SearchStep
        //  req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
        /* 
        ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*&
            <SearchStep>.own(t, result) &*& (s1.0).haystack == (s0.0).haystack &*&
            [_]Hay('a, (s0.0).haystack)(?hb) &*& step_ok(result, hb) == true;
        @*/
        /* 
        on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& <Self>.wrapper_padding(self) &*&
            struct_MultiCharEqSearcher_padding(&(*self).0) &*&
            (*self).0.haystack |-> (s0.0).haystack &*& (*self).0.char_eq |-> ?eq1 &*& (owned_pred(eq1))(t, eq1) &*&
            (*self).0.char_indices |-> ?ci1 &*& [_]str_bytes('a, (s0.0).haystack, ?hb) &*&
            ci1.as_str() as *u8 == (s0.0).haystack as *u8 + ci1.offset() &*&
            0 <= ci1.as_str().len() &*& ci1.offset() + ci1.as_str().len() <= length(hb) &*&
            is_char_boundary(hb, ci1.offset()) == true &*&
            is_char_boundary(hb, ci1.offset() + ci1.as_str().len()) == true;
        @*/
        /* 
        safety_proof {
            let wrapper_call_outcome = call();
            match wrapper_call_outcome {
                returning(value) => {}
                unwinding => {
                    open <Self>.wrapper_padding(self);
                    open_points_to(&(*self).0.char_eq);
                    close_points_to(&(*self).0);
                    assert (*self).0 |-> ?inner;
                    close_mce_own(currentThread, inner);
                    open_points_to(&(*self).0);
                    close_points_to(self);
                    assert *self |-> ?after;
                    close <Self>.own(currentThread, after);
                }
            }
        }
        @*/
        {
            //  open <Self>.own(t, s0);
            //  open_points_to(self);
            //  close <Self>.wrapper_padding(self);
            //  close_points_to(&(*self).0);
            self.0.next_back()/*  { open_points_to(&(*self).0); open <Self>.wrapper_padding(self); close_points_to(self); assert *self |-> ?s1; close <Self>.own(t, s1); } @*/
        }
        #[inline]
        fn next_match_back(&mut self) -> Option<(usize, usize)>
        //  req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
        /* 
        ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <std::option::Option<(usize, usize)>>.own(t, result) &*&
            (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& [_](<Self>.hay)(s0)(?hb) &*&
            match result {
                Option::None => true,
                Option::Some(p) => p.0 <= p.1 &*& p.1 <= length(hb) &*& is_char_boundary(hb, p.0) == true &*& is_char_boundary(hb, p.1) == true
            };
        @*/
        /* 
        on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& <Self>.wrapper_padding(self) &*&
            (*self).0 |-> ?inner &*& (owned_pred(inner))(t, inner) &*& Hay('a, inner.haystack) == Hay('a, (s0.0).haystack);
        @*/
        /* 
        safety_proof {
            let wrapper_call_outcome = call();
            match wrapper_call_outcome {
                returning(value) => {}
                unwinding => {
                    open <Self>.wrapper_padding(self);
                    open_points_to(&(*self).0);
                    close_points_to(self);
                    assert *self |-> ?after;
                    close <Self>.own(currentThread, after);
                }
            }
        }
        @*/
        {
            //  open <Self>.own(t, s0);
            //  open_points_to(self);
            //  close <Self>.wrapper_padding(self);
            //  close_points_to(&(*self).0);
            self.0.next_match_back/* ::<_, 'a, _>@*/()/*  { open_points_to(&(*self).0); open <Self>.wrapper_padding(self); close_points_to(self); assert *self |-> ?s1; close <Self>.own(t, s1); } @*/
        }
        #[inline]
        fn next_reject_back(&mut self) -> Option<(usize, usize)>
        //  req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
        /* 
        ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <std::option::Option<(usize, usize)>>.own(t, result) &*&
            (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& [_](<Self>.hay)(s0)(?hb) &*&
            match result {
                Option::None => true,
                Option::Some(p) => p.0 <= p.1 &*& p.1 <= length(hb) &*& is_char_boundary(hb, p.0) == true &*& is_char_boundary(hb, p.1) == true
            };
        @*/
        /* 
        on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& <Self>.wrapper_padding(self) &*&
            (*self).0 |-> ?inner &*& (owned_pred(inner))(t, inner) &*& Hay('a, inner.haystack) == Hay('a, (s0.0).haystack);
        @*/
        /* 
        safety_proof {
            let wrapper_call_outcome = call();
            match wrapper_call_outcome {
                returning(value) => {}
                unwinding => {
                    open <Self>.wrapper_padding(self);
                    open_points_to(&(*self).0);
                    close_points_to(self);
                    assert *self |-> ?after;
                    close <Self>.own(currentThread, after);
                }
            }
        }
        @*/
        {
            //  open <Self>.own(t, s0);
            //  open_points_to(self);
            //  close <Self>.wrapper_padding(self);
            //  close_points_to(&(*self).0);
            self.0.next_reject_back/* ::<_, 'a, _>@*/()/*  { open_points_to(&(*self).0); open <Self>.wrapper_padding(self); close_points_to(self); assert *self |-> ?s1; close <Self>.own(t, s1); } @*/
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
    type Searcher<'a> = CharArraySearcher<'a, N>;
    #[inline]
    fn into_searcher<'a>(self, haystack: &'a str) -> CharArraySearcher<'a, N>
    //  req thread_token(?t) &*& [?q]lifetime_token('a) &*& <Self>.own(t, self) &*& [_]str_share('a, t, haystack);
    //  ens thread_token(t) &*& [q]lifetime_token('a) &*& <MultiCharEqSearcher<'a, [char; N]>>.own(t, result.0) &*& result.0.haystack == haystack &*& 0 <= int_of_const(typeid(N));
    //  on_unwind_ens false;
    /* 
    safety_proof {
        let outcome = call();
        match outcome {
            returning(value) => { close <CharArraySearcher<'a, N>>.own(_t, value); }
            unwinding => {}
        }
    }
    @*/
    {
        CharArraySearcher(MultiCharEqPattern(self).into_searcher/* ::<[char; N], 'a>@*/(haystack))
    }

    pattern_methods!(@rest, 'a, CharArraySearcher<'a, N>, MultiCharEqPattern, CharArraySearcher);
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
    type Searcher<'a> = CharArrayRefSearcher<'a, 'b, N>;
    #[inline]
    fn into_searcher<'a>(self, haystack: &'a str) -> CharArrayRefSearcher<'a, 'b, N>
    //  req thread_token(?t) &*& [?q]lifetime_token('a) &*& <Self>.own(t, self) &*& [_]str_share('a, t, haystack);
    //  ens thread_token(t) &*& [q]lifetime_token('a) &*& <MultiCharEqSearcher<'a, &'b [char; N]>>.own(t, result.0) &*& result.0.haystack == haystack;
    //  on_unwind_ens false;
    /* 
    safety_proof {
        close Shared_ref_own::<'b, [char; N]>()(_t, self);
        let outcome = call();
        match outcome {
            returning(value) => { close <CharArrayRefSearcher<'a, 'b, N>>.own(_t, value); }
            unwinding => {}
        }
    }
    @*/
    {
        CharArrayRefSearcher(MultiCharEqPattern(self).into_searcher/* ::<&'b [char; N], 'a>@*/(haystack))
    }

    pattern_methods!(@rest, 'a, CharArrayRefSearcher<'a, 'b, N>, MultiCharEqPattern, CharArrayRefSearcher);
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
    type Searcher<'a> = CharSliceSearcher<'a, 'b>;
    #[inline]
    fn into_searcher<'a>(self, haystack: &'a str) -> CharSliceSearcher<'a, 'b>
    //  req thread_token(?t) &*& [?q]lifetime_token('a) &*& <Self>.own(t, self) &*& [_]str_share('a, t, haystack);
    //  ens thread_token(t) &*& [q]lifetime_token('a) &*& <MultiCharEqSearcher<'a, &'b [char]>>.own(t, result.0) &*& result.0.haystack == haystack;
    //  on_unwind_ens false;
    /* 
    safety_proof {
        close Shared_ref_own::<'b, [char]>()(_t, self);
        let outcome = call();
        match outcome {
            returning(value) => { close <CharSliceSearcher<'a, 'b>>.own(_t, value); }
            unwinding => {}
        }
    }
    @*/
    {
        CharSliceSearcher(MultiCharEqPattern(self).into_searcher/* ::<&'b [char], 'a>@*/(haystack))
    }

    pattern_methods!(@rest, 'a, CharSliceSearcher<'a, 'b>, MultiCharEqPattern, CharSliceSearcher);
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
    type Searcher<'a> = CharPredicateSearcher<'a, F>;
    #[inline]
    fn into_searcher<'a>(self, haystack: &'a str) -> CharPredicateSearcher<'a, F>
    //  req thread_token(?t) &*& [?q]lifetime_token('a) &*& <Self>.own(t, self) &*& [_]str_share('a, t, haystack);
    //  ens thread_token(t) &*& [q]lifetime_token('a) &*& <MultiCharEqSearcher<'a, F>>.own(t, result.0) &*& result.0.haystack == haystack;
    //  on_unwind_ens false;
    /* 
    safety_proof {
        let outcome = call();
        match outcome {
            returning(value) => { close <CharPredicateSearcher<'a, F>>.own(_t, value); }
            unwinding => {}
        }
    }
    @*/
    {
        CharPredicateSearcher(MultiCharEqPattern(self).into_searcher/* ::<F, 'a>@*/(haystack))
    }

    pattern_methods!(@rest, 'a, CharPredicateSearcher<'a, F>, MultiCharEqPattern, CharPredicateSearcher);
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

/*@

// Challenge 20 proof support. The unannotated substring-search implementation below
// remains part of the source-fidelity check; this unit makes no proof claim about it.
// Trusted lifetime operations are provided by VeriFast's RustBelt model.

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

// ---------------------------------------------------------------------------------------------
// The invariant C, TwoWaySearcher part (constants and mode). n = |needle|, nb = needle bytes.
// The facts marked OWED are what match soundness (hence boundary safety of Match) needs; `new`
// establishes them (see tw_short_owed).
// ---------------------------------------------------------------------------------------------

fix usize_max_() -> i32 { 18446744073709551615 }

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
        nil => { return 0; } //~allow_dead_code
        cons(x, xs0) => {
            match ys {
                nil => { return 0; } //~allow_dead_code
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

// Challenge 20: the haystack's bytes as a points-to chunk (also for an empty haystack).
pred str_pts_token(k: lifetime_t, l: *str, bs: list<u8>, qp: real, q: real) =
    close_frac_borrow_token(qp, mk_array(l as *u8, l.len(), bs), q, k);

lem open_str_pts(k: lifetime_t, l: *str, bs: list<u8>, q: real) -> real
    nonghost_callers_only
    req [_]str_bytes(k, l, bs) &*& [q]lifetime_token(k);
    ens [result](l as *u8)[..l.len()] |-> bs &*& str_pts_token(k, l, bs, result, q);
{
    open str_bytes(k, l, bs);
    let qp = open_frac_borrow(k, mk_array(l as *u8, l.len(), bs), q);
    open [qp]mk_array::<u8>(l as *u8, l.len(), bs)();
    close str_pts_token(k, l, bs, qp, q);
    return qp;
}

lem close_str_pts(k: lifetime_t, l: *str, bs: list<u8>)
    nonghost_callers_only
    req str_pts_token(k, l, bs, ?qp, ?q) &*& [qp](l as *u8)[..l.len()] |-> bs;
    ens [q]lifetime_token(k);
{
    open str_pts_token(k, l, bs, qp, q);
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

// Challenge 20: CharSearcher's variance obligation (C only mentions 'a through the haystack's bytes).
lem CharSearcher_own_mono<'a0, 'a1>()
    req CharSearcher_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens CharSearcher_own::<'a1>(t, CharSearcher::<'a1> { haystack: v.haystack, finger: upcast(v.finger), finger_back: upcast(v.finger_back), needle: upcast(v.needle), utf8_size: upcast(v.utf8_size), utf8_encoded: upcast(v.utf8_encoded) });
{
    open <CharSearcher<'a0>>.own(t, v);
    assert [_]str_bytes('a0, v.haystack, ?hb);
    str_bytes_mono('a0, 'a1, v.haystack, hb);
    upcast_usize(v.finger);
    upcast_usize(v.finger_back);
    upcast_char(v.needle);
    upcast_u8(v.utf8_size);
    upcast_u8_array(v.utf8_encoded);
    close <CharSearcher<'a1>>.own(t, CharSearcher::<'a1> { haystack: v.haystack, finger: upcast(v.finger), finger_back: upcast(v.finger_back), needle: upcast(v.needle), utf8_size: upcast(v.utf8_size), utf8_encoded: upcast(v.utf8_encoded) });
}

// Challenge 20: MultiCharEqSearcher's variance obligation. CharIndices_upcast (assumed, in VeriFast's std specs) says the upcast keeps
// the remaining string and the offset.
lem MultiCharEqSearcher_own_mono<'a0, 'a1, C0, C1>()
    req type_interp::<C0>() &*& type_interp::<C1>() &*& MultiCharEqSearcher_own::<'a0, C0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<C0, C1>() == true;
    ens type_interp::<C0>() &*& type_interp::<C1>() &*& MultiCharEqSearcher_own::<'a1, C1>(t, MultiCharEqSearcher::<'a1, C1> { char_eq: upcast(v.char_eq), haystack: v.haystack, char_indices: upcast(v.char_indices) });
{
    open <MultiCharEqSearcher<'a0, C0>>.own(t, v);
    assert [_]str_bytes('a0, v.haystack, ?hb);
    str_bytes_mono('a0, 'a1, v.haystack, hb);
    own_mono::<C0, C1>(t, v.char_eq);
    std::str::CharIndices_upcast::<'a0, 'a1>(v.char_indices);
    close <MultiCharEqSearcher<'a1, C1>>.own(t, MultiCharEqSearcher::<'a1, C1> { char_eq: upcast(v.char_eq), haystack: v.haystack, char_indices: upcast(v.char_indices) });
}

pred<C> <MultiCharEqPattern<C>>.own(t, p) = <C>.own(t, p.0);

lem MultiCharEqPattern_drop<C>()
    req MultiCharEqPattern_own::<C>(?_t, ?_v);
    ens <C>.own(_t, _v.0);
{
    open <MultiCharEqPattern<C>>.own(_t, _v);
}

lem MultiCharEqPattern_own_mono<C0, C1>()
    req type_interp::<C0>() &*& type_interp::<C1>() &*& MultiCharEqPattern_own::<C0>(?t, ?v) &*& is_subtype_of::<C0, C1>() == true;
    ens type_interp::<C0>() &*& type_interp::<C1>() &*& MultiCharEqPattern_own::<C1>(t, MultiCharEqPattern::<C1> { 0: upcast(v.0) });
{
    open <MultiCharEqPattern<C0>>.own(t, v);
    own_mono::<C0, C1>(t, v.0);
    close <MultiCharEqPattern<C1>>.own(t, MultiCharEqPattern::<C1> { 0: upcast(v.0) });
}

lem MultiCharEqPattern_send<C>(t1: thread_id_t)
    req type_interp::<C>() &*& is_Send(typeid(MultiCharEqPattern<C>)) == true &*& MultiCharEqPattern_own::<C>(?t0, ?v);
    ens type_interp::<C>() &*& MultiCharEqPattern_own::<C>(t1, v);
{
    open <MultiCharEqPattern<C>>.own(t0, v);
    Send::send::<C>(t0, t1, v.0);
    close <MultiCharEqPattern<C>>.own(t1, v);
}

// Challenge 20: C for the four wrappers is C of the MultiCharEqSearcher inside. (Without a user-defined own, the own of
// a struct with private fields is `false`, and specs that use it hold vacuously.)
pred<'a, N> <CharArraySearcher<'a, N>>.own(t, s) = 0 <= int_of_const(typeid(N)) &*& <MultiCharEqSearcher<'a, [char; N]>>.own(t, s.0);
pred<'a, 'b, N> <CharArrayRefSearcher<'a, 'b, N>>.own(t, s) = <MultiCharEqSearcher<'a, &'b [char; N]>>.own(t, s.0);
pred<'a, 'b> <CharSliceSearcher<'a, 'b>>.own(t, s) = <MultiCharEqSearcher<'a, &'b [char]>>.own(t, s.0);
pred<'a, F> <CharPredicateSearcher<'a, F>>.own(t, s) = <MultiCharEqSearcher<'a, F>>.own(t, s.0);

// Creating a wrapper establishes its C: pattern_methods! makes it as `Wrapper(MultiCharEqPattern(self).into_searcher(haystack))`,
// and MultiCharEqPattern::into_searcher (verified above) gives a MultiCharEqSearcher that satisfies C. (The macro's
// into_searcher itself has no spec: the macro is also expanded for `&&str`, whose searcher is not such a wrapper.)
lem CharArraySearcher_create<'a, N: ?Sized>(t: thread_id_t, m: MultiCharEqSearcher<'a, [char; N]>)
    req 0 <= int_of_const(typeid(N)) &*& <MultiCharEqSearcher<'a, [char; N]>>.own(t, m);
    ens <CharArraySearcher<'a, N>>.own(t, CharArraySearcher::<'a, N> { 0: m });
{
    close <CharArraySearcher<'a, N>>.own(t, CharArraySearcher::<'a, N> { 0: m });
}

lem CharArrayRefSearcher_create<'a, 'b, N: ?Sized>(t: thread_id_t, m: MultiCharEqSearcher<'a, &'b [char; N]>)
    req <MultiCharEqSearcher<'a, &'b [char; N]>>.own(t, m);
    ens <CharArrayRefSearcher<'a, 'b, N>>.own(t, CharArrayRefSearcher::<'a, 'b, N> { 0: m });
{
    close <CharArrayRefSearcher<'a, 'b, N>>.own(t, CharArrayRefSearcher::<'a, 'b, N> { 0: m });
}

lem CharSliceSearcher_create<'a, 'b>(t: thread_id_t, m: MultiCharEqSearcher<'a, &'b [char]>)
    req <MultiCharEqSearcher<'a, &'b [char]>>.own(t, m);
    ens <CharSliceSearcher<'a, 'b>>.own(t, CharSliceSearcher::<'a, 'b> { 0: m });
{
    close <CharSliceSearcher<'a, 'b>>.own(t, CharSliceSearcher::<'a, 'b> { 0: m });
}

lem CharPredicateSearcher_create<'a, F>(t: thread_id_t, m: MultiCharEqSearcher<'a, F>)
    req <MultiCharEqSearcher<'a, F>>.own(t, m);
    ens <CharPredicateSearcher<'a, F>>.own(t, CharPredicateSearcher::<'a, F> { 0: m });
{
    close <CharPredicateSearcher<'a, F>>.own(t, CharPredicateSearcher::<'a, F> { 0: m });
}

// The ownership of chars, owned or shared, does not depend on the thread (as in VeriFast's tests/rust/safe_abstraction/
// array_own.rs). This is what the wrappers' send lemmas need.
lem c20_foreach_char_send(t0: thread_id_t, t1: thread_id_t, cs: list<char>)
    req foreach(cs, own::<char>(t0));
    ens foreach(cs, own::<char>(t1));
{
    open foreach(cs, own::<char>(t0));
    match cs {
        nil => {}
        cons(c, cs0) => {
            open own::<char>(t0)(c);
            open char_own(t0, c);
            close char_own(t1, c);
            close own::<char>(t1)(c);
            c20_foreach_char_send(t0, t1, cs0);
        }
    }
    close foreach(cs, own::<char>(t1));
}

lem c20_char_share_sync(k: lifetime_t, t0: thread_id_t, t1: thread_id_t, l: *char)
    req [_]char_share(k, t0, l);
    ens [_]char_share(k, t1, l);
{
    open char_share(k, t0, l);
    produce_lem_ptr_chunk implies_frac(char_full_borrow_content(t0, l), char_full_borrow_content(t1, l))() {
        open [?f]char_full_borrow_content(t0, l)();
        open [f]char_own(t0, ?c);
        close [f]char_own(t1, c);
        close [f]char_full_borrow_content(t1, l)();
    }{
        produce_lem_ptr_chunk implies_frac(char_full_borrow_content(t1, l), char_full_borrow_content(t0, l))() {
            open [?f]char_full_borrow_content(t1, l)();
            open [f]char_own(t1, ?c);
            close [f]char_own(t0, c);
            close [f]char_full_borrow_content(t0, l)();
        }{
            frac_borrow_implies(k, char_full_borrow_content(t0, l), char_full_borrow_content(t1, l));
        }
    }
    close char_share(k, t1, l);
    leak char_share(k, t1, l);
}

lem c20_char_array_share_sync(k: lifetime_t, t0: thread_id_t, t1: thread_id_t, l: *char, n: i32)
    req [_]array_share::<char>(k, t0, l, n);
    ens [_]array_share::<char>(k, t1, l, n);
{
    open array_share::<char>(k, t0, l, n);
    if n != 0 {
        c20_char_share_sync(k, t0, t1, l);
        c20_char_array_share_sync(k, t0, t1, l + 1, n - 1);
    }
    close array_share::<char>(k, t1, l, n);
    leak array_share::<char>(k, t1, l, n);
}

lem CharArraySearcher_drop<'a, N: ?Sized>()
    req CharArraySearcher_own::<'a, N>(?_t, ?_v);
    ens <MultiCharEqSearcher<'a, [char; N]>>.own(_t, _v.0);
{
    open <CharArraySearcher<'a, N>>.own(_t, _v);
}

lem CharArraySearcher_send<'a, N: ?Sized>(t1: thread_id_t)
    req is_Send(typeid(CharArraySearcher<'a, N>)) == true &*& CharArraySearcher_own::<'a, N>(?t0, ?v);
    ens CharArraySearcher_own::<'a, N>(t1, v);
{
    open <CharArraySearcher<'a, N>>.own(t0, v);
    open <MultiCharEqSearcher<'a, [char; N]>>.own(t0, v.0);
    open Array_own::<char, N>()(t0, (v.0).char_eq);
    c20_foreach_char_send(t0, t1, Array_elems::<char, N>((v.0).char_eq));
    close Array_own::<char, N>()(t1, (v.0).char_eq);
    close <MultiCharEqSearcher<'a, [char; N]>>.own(t1, v.0);
    close <CharArraySearcher<'a, N>>.own(t1, v);
}

lem CharArrayRefSearcher_drop<'a, 'b, N: ?Sized>()
    req CharArrayRefSearcher_own::<'a, 'b, N>(?_t, ?_v);
    ens <MultiCharEqSearcher<'a, &'b [char; N]>>.own(_t, _v.0);
{
    open <CharArrayRefSearcher<'a, 'b, N>>.own(_t, _v);
}

lem CharArrayRefSearcher_send<'a, 'b, N: ?Sized>(t1: thread_id_t)
    req is_Send(typeid(CharArrayRefSearcher<'a, 'b, N>)) == true &*& CharArrayRefSearcher_own::<'a, 'b, N>(?t0, ?v);
    ens CharArrayRefSearcher_own::<'a, 'b, N>(t1, v);
{
    open <CharArrayRefSearcher<'a, 'b, N>>.own(t0, v);
    open <MultiCharEqSearcher<'a, &'b [char; N]>>.own(t0, v.0);
    let r = (v.0).char_eq;
    open Shared_ref_own::<'b, [char; N]>()(t0, r);
    open Array_share::<char, N>()('b, t0, r);
    c20_char_array_share_sync('b, t0, t1, r as *char, int_of_const(typeid(N)));
    assert [?f]array_share::<char>('b, t1, _, _);
    close [f]Array_share::<char, N>()('b, t1, r);
    leak [f]Array_share::<char, N>()('b, t1, r);
    close Shared_ref_own::<'b, [char; N]>()(t1, r);
    close <MultiCharEqSearcher<'a, &'b [char; N]>>.own(t1, v.0);
    close <CharArrayRefSearcher<'a, 'b, N>>.own(t1, v);
}

lem CharSliceSearcher_drop<'a, 'b>()
    req CharSliceSearcher_own::<'a, 'b>(?_t, ?_v);
    ens <MultiCharEqSearcher<'a, &'b [char]>>.own(_t, _v.0);
{
    open <CharSliceSearcher<'a, 'b>>.own(_t, _v);
}

lem CharSliceSearcher_send<'a, 'b>(t1: thread_id_t)
    req is_Send(typeid(CharSliceSearcher<'a, 'b>)) == true &*& CharSliceSearcher_own::<'a, 'b>(?t0, ?v);
    ens CharSliceSearcher_own::<'a, 'b>(t1, v);
{
    open <CharSliceSearcher<'a, 'b>>.own(t0, v);
    open <MultiCharEqSearcher<'a, &'b [char]>>.own(t0, v.0);
    let r = (v.0).char_eq;
    open Shared_ref_own::<'b, [char]>()(t0, r);
    open slice_share::<char>()('b, t0, r);
    c20_char_array_share_sync('b, t0, t1, strip_pointer_metadata(r as pointer) as *char, r.len());
    assert [?f]array_share::<char>('b, t1, _, _);
    close [f]slice_share::<char>()('b, t1, r);
    leak [f]slice_share::<char>()('b, t1, r);
    close Shared_ref_own::<'b, [char]>()(t1, r);
    close <MultiCharEqSearcher<'a, &'b [char]>>.own(t1, v.0);
    close <CharSliceSearcher<'a, 'b>>.own(t1, v);
}

lem CharPredicateSearcher_drop<'a, F>()
    req CharPredicateSearcher_own::<'a, F>(?_t, ?_v);
    ens <MultiCharEqSearcher<'a, F>>.own(_t, _v.0);
{
    open <CharPredicateSearcher<'a, F>>.own(_t, _v);
}

// A CharPredicateSearcher<'a, F> is Send only if F is.
lem CharPredicateSearcher_send<'a, F>(t1: thread_id_t)
    req type_interp::<F>() &*& is_Send(typeid(CharPredicateSearcher<'a, F>)) == true &*& CharPredicateSearcher_own::<'a, F>(?t0, ?v);
    ens type_interp::<F>() &*& CharPredicateSearcher_own::<'a, F>(t1, v);
{
    open <CharPredicateSearcher<'a, F>>.own(t0, v);
    open <MultiCharEqSearcher<'a, F>>.own(t0, v.0);
    assert is_Send(typeid(MultiCharEqSearcher<'a, F>)) == true;
    Send::send::<F>(t0, t1, (v.0).char_eq);
    close <MultiCharEqSearcher<'a, F>>.own(t1, v.0);
    close <CharPredicateSearcher<'a, F>>.own(t1, v);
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

/*@
// Concrete instance refinement. The envelope is justified by the actual
// native cursors; it is not a detachable token of historical claims.
pred Char_refined_state<'a>(t: thread_id_t, s: CharSearcher<'a>, h: *str,
        hb: list<u8>, front: usize, back: usize) =
    [_]str_bytes('a, h, hb) &*& s.haystack == h &*&
    char_searcher_ok(s, hb) == true &*&
    front <= s.finger &*& s.finger_back <= back &*& back <= length(hb) &*&
    is_char_boundary(hb, front) == true &*& is_char_boundary(hb, back) == true;

pred_ctor Char_refined_slot<'a>(t: thread_id_t, p: *CharSearcher<'a>, h: *str,
        hb: list<u8>, front: usize, back: usize)() =
    type_interp::<CharSearcher<'a>>() &*& *p |-> ?s &*&
    Char_refined_state::<'a>(t, s, h, hb, front, back);

// This constructive view is indexed by the real reference, not merely its
// origin. The exact known native value is retained by a readonly borrow.
pred Char_refined_view<'a>(k: lifetime_t, t: thread_id_t, p: *CharSearcher<'a>,
        h: *str, hb: list<u8>) =
    [_]exists::<CharSearcher<'a>>(?s) &*&
    [_]frac_borrow(k, mk_points_to(p, s)) &*&
    [_]str_bytes('a, h, hb) &*& s.haystack == h;

lem Char_refined_cancel<'a>(t: thread_id_t, s: CharSearcher<'a>, h: *str,
        hb: list<u8>, front: usize, back: usize)
    req Char_refined_state::<'a>(t, s, h, hb, front, back);
    ens CharSearcher_own::<'a>(t, s);
{
    open Char_refined_state::<'a>(t, s, h, hb, front, back);
    close CharSearcher_own::<'a>(t, s);
}

// For this concrete native representation, the physical cursors themselves
// justify capture. This is not a generic ownership-to-history rule.
lem Char_refined_capture<'a>(t: thread_id_t, s: CharSearcher<'a>)
    req CharSearcher_own::<'a>(t, s);
    ens Char_refined_state::<'a>(t, s, s.haystack, ?hb, s.finger, s.finger_back);
{
    open CharSearcher_own::<'a>(t, s);
    assert [_]str_bytes('a, s.haystack, ?hb);
    close Char_refined_state::<'a>(t, s, s.haystack, hb, s.finger, s.finger_back);
}

lem Char_refined_send<'a>(t0: thread_id_t, t1: thread_id_t, s: CharSearcher<'a>,
        h: *str, hb: list<u8>, front: usize, back: usize)
    req type_interp::<CharSearcher<'a>>() &*& is_Send(typeid(CharSearcher<'a>)) == true &*&
        Char_refined_state::<'a>(t0, s, h, hb, front, back);
    ens type_interp::<CharSearcher<'a>>() &*& Char_refined_state::<'a>(t1, s, h, hb, front, back);
{
    open Char_refined_state::<'a>(t0, s, h, hb, front, back);
    close Char_refined_state::<'a>(t1, s, h, hb, front, back);
}

lem Char_refined_share<'a>(k: lifetime_t, t: thread_id_t, p: *CharSearcher<'a>,
        h: *str, hb: list<u8>, front: usize, back: usize)
    req atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*&
        full_borrow(k, Char_refined_slot::<'a>(t, p, h, hb, front, back));
    ens atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*&
        [_]CharSearcher_share::<'a>(k, t, p) &*& [_]Char_refined_view::<'a>(k, t, p, h, hb);
{
    open_full_borrow_strong_m_(k, Char_refined_slot::<'a>(t, p, h, hb, front, back));
    open Char_refined_slot::<'a>(t, p, h, hb, front, back)();
    assert *p |-> ?s;
    open Char_refined_state::<'a>(t, s, h, hb, front, back);
    close Char_refined_state::<'a>(t, s, h, hb, front, back);
    close mk_points_to::<CharSearcher<'a>>(p, s)();
    {
        pred Ctx() = type_interp::<CharSearcher<'a>>() &*& Char_refined_state::<'a>(t, s, h, hb, front, back);
        close Ctx();
        produce_lem_ptr_chunk restore_full_borrow_(Ctx, mk_points_to(p, s), Char_refined_slot::<'a>(t, p, h, hb, front, back))() {
            open Ctx();
            open mk_points_to::<CharSearcher<'a>>(p, s)();
            close Char_refined_slot::<'a>(t, p, h, hb, front, back)();
        } {
            close_full_borrow_strong_m_();
        }
    }
    full_borrow_into_frac_m(k, mk_points_to(p, s));
    close exists::<CharSearcher<'a>>(s);
    leak exists::<CharSearcher<'a>>(s);
    close CharSearcher_share::<'a>(k, t, p);
    leak CharSearcher_share::<'a>(k, t, p);
    close Char_refined_view::<'a>(k, t, p, h, hb);
    leak Char_refined_view::<'a>(k, t, p, h, hb);
}

lem Char_refined_view_mono<'a>(k: lifetime_t, k1: lifetime_t, t: thread_id_t,
        p: *CharSearcher<'a>, h: *str, hb: list<u8>)
    req lifetime_inclusion(k1, k) == true &*& [_]CharSearcher_share::<'a>(k, t, p) &*&
        [_]Char_refined_view::<'a>(k, t, p, h, hb);
    ens [_]CharSearcher_share::<'a>(k1, t, p) &*& [_]Char_refined_view::<'a>(k1, t, p, h, hb);
{
    open Char_refined_view::<'a>(k, t, p, h, hb);
    assert [_]exists::<CharSearcher<'a>>(?s);
    frac_borrow_mono(k, k1, mk_points_to(p, s));
    CharSearcher_share_mono::<'a>(k, k1, t, p);
    close Char_refined_view::<'a>(k1, t, p, h, hb);
    leak Char_refined_view::<'a>(k1, t, p, h, hb);
}

lem Char_refined_view_sync<'a>(k: lifetime_t, t0: thread_id_t, t1: thread_id_t,
        p: *CharSearcher<'a>, h: *str, hb: list<u8>)
    req is_Sync(typeid(CharSearcher<'a>)) == true &*& [_]CharSearcher_share::<'a>(k, t0, p) &*&
        [_]Char_refined_view::<'a>(k, t0, p, h, hb);
    ens [_]CharSearcher_share::<'a>(k, t1, p) &*& [_]Char_refined_view::<'a>(k, t1, p, h, hb);
{
    open Char_refined_view::<'a>(k, t0, p, h, hb);
    CharSearcher_sync::<'a>(k, t0, t1, p);
    close Char_refined_view::<'a>(k, t1, p, h, hb);
    leak Char_refined_view::<'a>(k, t1, p, h, hb);
}

lem Char_refined_init_ref<'a>(k: lifetime_t, t: thread_id_t, p: *CharSearcher<'a>,
        h: *str, hb: list<u8>)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [?q]lifetime_token(k) &*&
        [_]CharSearcher_share::<'a>(k, t, x) &*& [_]Char_refined_view::<'a>(k, t, x, h, hb);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*&
        [_]CharSearcher_share::<'a>(k, t, p) &*& [_]Char_refined_view::<'a>(k, t, p, h, hb) &*&
        [_]frac_borrow(k, ref_initialized_(p));
{
    open Char_refined_view::<'a>(k, t, x, h, hb);
    assert [_]exists::<CharSearcher<'a>>(?s);
    open_frac_borrow_for_init_ref_lemma(mk_points_to(x, s), q);
    open [?fr]mk_points_to::<CharSearcher<'a>>(x, s)();
    init_ref_readonly(p, 1/2);
    close [fr/2]mk_points_to::<CharSearcher<'a>>(p, s)();
    {
        pred Ctx() = ref_readonly_end_token(p, x, fr/2) &*& [fr/2](*x |-> s);
        close Ctx();
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<CharSearcher<'a>>(Ctx, fr, mk_points_to(p, s), p, mk_points_to(x, s))() {
            open Ctx();
            open [fr/2]mk_points_to::<CharSearcher<'a>>(p, s)();
            end_ref_readonly(p);
            close [fr]mk_points_to::<CharSearcher<'a>>(x, s)();
        } {
            close_frac_borrow_for_init_ref_lemma::<CharSearcher<'a>>();
        }
    }
    close CharSearcher_share::<'a>(k, t, p);
    leak CharSearcher_share::<'a>(k, t, p);
    close Char_refined_view::<'a>(k, t, p, h, hb);
    leak Char_refined_view::<'a>(k, t, p, h, hb);
}
@*/

/*@
// Mask-preserving application of the already checked sharing view shift.
lem Char_refined_share_runtime<'a>(k: lifetime_t, t: thread_id_t, p: *CharSearcher<'a>,
        h: *str, hb: list<u8>, front: usize, back: usize)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& full_borrow(k, Char_refined_slot::<'a>(t, p, h, hb, front, back));
    ens [q]lifetime_token(k) &*& [_]CharSearcher_share::<'a>(k, t, p) &*& [_]Char_refined_view::<'a>(k, t, p, h, hb);
{
    {
    pred Pre() = [q]lifetime_token(k) &*& full_borrow(k, Char_refined_slot::<'a>(t, p, h, hb, front, back));
    pred Post() = [q]lifetime_token(k) &*& [_]CharSearcher_share::<'a>(k, t, p) &*& [_]Char_refined_view::<'a>(k, t, p, h, hb);
    close Pre();
    produce_lem_ptr_chunk atomic_block(Pre, Post)() {
        open Pre();
        Char_refined_share::<'a>(k, t, p, h, hb, front, back);
        close Post();
    } {
        perform_atomically();
    }
    open Post();
    }
}

// The runtime form constructs the same initialized native alias using the
// standard strong fractional-borrow rule. No atomic mask is fabricated.
lem Char_refined_init_ref_runtime<'a>(k: lifetime_t, t: thread_id_t, p: *CharSearcher<'a>,
        h: *str, hb: list<u8>)
    nonghost_callers_only
    req ref_init_perm(p, ?x) &*& [?q]lifetime_token(k) &*&
        [_]CharSearcher_share::<'a>(k, t, x) &*& [_]Char_refined_view::<'a>(k, t, x, h, hb);
    ens [q]lifetime_token(k) &*& [_]CharSearcher_share::<'a>(k, t, p) &*&
        [_]Char_refined_view::<'a>(k, t, p, h, hb) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open Char_refined_view::<'a>(k, t, x, h, hb);
    assert [_]exists::<CharSearcher<'a>>(?s);
    open_frac_borrow_strong_(k, mk_points_to(x, s), q);
    open [?fr]mk_points_to::<CharSearcher<'a>>(x, s)();
    init_ref_readonly(p, 1/2);
    close [fr/2]mk_points_to::<CharSearcher<'a>>(p, s)();
    close [fr/2]ref_initialized_::<CharSearcher<'a>>(p)();
    close [fr/2]sep_(mk_points_to(p, s), ref_initialized_(p))();
    close scaledp(fr/2, sep_(mk_points_to(p, s), ref_initialized_(p)))();
    {
        pred Ctx() = ref_readonly_end_token(p, x, fr/2) &*& [fr/2](*x |-> s) &*& [1-fr/2]ref_initialized(p);
        close Ctx();
        produce_lem_ptr_chunk restore_frac_borrow(Ctx, scaledp(fr/2, sep_(mk_points_to(p, s), ref_initialized_(p))), fr, mk_points_to(x, s))() {
            open Ctx();
            open scaledp(fr/2, sep_(mk_points_to(p, s), ref_initialized_(p)))();
            open [fr/2]sep_(mk_points_to(p, s), ref_initialized_(p))();
            open [fr/2]ref_initialized_::<CharSearcher<'a>>(p)();
            open [fr/2]mk_points_to::<CharSearcher<'a>>(p, s)();
            merge_fractions ref_initialized::<CharSearcher<'a>>(p);
            end_ref_readonly(p);
            close [fr]mk_points_to::<CharSearcher<'a>>(x, s)();
        } {
            close_frac_borrow_strong_();
        }
    }
    full_borrow_into_frac(k, scaledp(fr/2, sep_(mk_points_to(p, s), ref_initialized_(p))));
    frac_borrow_implies_scaled(k, fr/2, sep_(mk_points_to(p, s), ref_initialized_(p)));
    frac_borrow_split(k, mk_points_to(p, s), ref_initialized_(p));
    close CharSearcher_share::<'a>(k, t, p);
    leak CharSearcher_share::<'a>(k, t, p);
    close Char_refined_view::<'a>(k, t, p, h, hb);
    leak Char_refined_view::<'a>(k, t, p, h, hb);
}

// The same construction works for any mask containing the lifetime namespace.
lem Char_refined_init_ref_m<'a>(k: lifetime_t, t: thread_id_t, p: *CharSearcher<'a>,
        h: *str, hb: list<u8>)
    req atomic_mask(?mask) &*& mask_le(Nlft, mask) == true &*& ref_init_perm(p, ?x) &*& [?q]lifetime_token(k) &*&
        [_]CharSearcher_share::<'a>(k, t, x) &*& [_]Char_refined_view::<'a>(k, t, x, h, hb);
    ens atomic_mask(mask) &*& [q]lifetime_token(k) &*& [_]CharSearcher_share::<'a>(k, t, p) &*&
        [_]Char_refined_view::<'a>(k, t, p, h, hb) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open Char_refined_view::<'a>(k, t, x, h, hb);
    assert [_]exists::<CharSearcher<'a>>(?s);
    open_frac_borrow_strong__m(k, mk_points_to(x, s), q);
    open [?fr]mk_points_to::<CharSearcher<'a>>(x, s)();
    init_ref_readonly(p, 1/2);
    close [fr/2]mk_points_to::<CharSearcher<'a>>(p, s)();
    close [fr/2]ref_initialized_::<CharSearcher<'a>>(p)();
    close [fr/2]sep_(mk_points_to(p, s), ref_initialized_(p))();
    close scaledp(fr/2, sep_(mk_points_to(p, s), ref_initialized_(p)))();
    {
        pred Ctx() = ref_readonly_end_token(p, x, fr/2) &*& [fr/2](*x |-> s) &*& [1-fr/2]ref_initialized(p);
        close Ctx();
        produce_lem_ptr_chunk restore_frac_borrow(Ctx, scaledp(fr/2, sep_(mk_points_to(p, s), ref_initialized_(p))), fr, mk_points_to(x, s))() {
            open Ctx();
            open scaledp(fr/2, sep_(mk_points_to(p, s), ref_initialized_(p)))();
            open [fr/2]sep_(mk_points_to(p, s), ref_initialized_(p))();
            open [fr/2]ref_initialized_::<CharSearcher<'a>>(p)();
            open [fr/2]mk_points_to::<CharSearcher<'a>>(p, s)();
            merge_fractions ref_initialized::<CharSearcher<'a>>(p);
            end_ref_readonly(p);
            close [fr]mk_points_to::<CharSearcher<'a>>(x, s)();
        } {
            close_frac_borrow_strong__m();
        }
    }
    full_borrow_into_frac_m(k, scaledp(fr/2, sep_(mk_points_to(p, s), ref_initialized_(p))));
    frac_borrow_implies_scaled(k, fr/2, sep_(mk_points_to(p, s), ref_initialized_(p)));
    frac_borrow_split(k, mk_points_to(p, s), ref_initialized_(p));
    close CharSearcher_share::<'a>(k, t, p);
    leak CharSearcher_share::<'a>(k, t, p);
    close Char_refined_view::<'a>(k, t, p, h, hb);
    leak Char_refined_view::<'a>(k, t, p, h, hb);
}
@*/

/*@
// Agreement is obtained by opening two real byte borrows during a live lifetime.
// This is not an injective haystack-token axiom.
lem Char_bytes_agree(k: lifetime_t, h: *str, hb0: list<u8>, hb1: list<u8>, q: real)
    nonghost_callers_only
    req [q]lifetime_token(k) &*& [_]str_bytes(k, h, hb0) &*& [_]str_bytes(k, h, hb1);
    ens [q]lifetime_token(k) &*& hb0 == hb1;
{
    open str_bytes(k, h, hb0);
    open str_bytes(k, h, hb1);
    let f0 = open_frac_borrow(k, mk_array(h as *u8, h.len(), hb0), q/2);
    let f1 = open_frac_borrow(k, mk_array(h as *u8, h.len(), hb1), q/2);
    open [f0]mk_array::<u8>(h as *u8, h.len(), hb0)();
    open [f1]mk_array::<u8>(h as *u8, h.len(), hb1)();
    merge_fractions array::<u8>(h as *u8, h.len(), _);
    close [f0]mk_array::<u8>(h as *u8, h.len(), hb0)();
    close [f1]mk_array::<u8>(h as *u8, h.len(), hb1)();
    close_frac_borrow(f0, mk_array(h as *u8, h.len(), hb0));
    close_frac_borrow(f1, mk_array(h as *u8, h.len(), hb1));
    merge_fractions lifetime_token(k);
}
@*/

// Concrete proof adapter for the ordinary native getter. Its permission is
// constructed by Char_refined_share/Char_refined_init_ref, including real refs.
unsafe fn char_refined_haystack<'a, 'b>(s: &'b CharSearcher<'a>) -> &'a str
/*@
req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [?qb]lifetime_token('b) &*&
    [_]frac_borrow('b, ref_initialized_(s)) &*& [_]CharSearcher_share::<'a>('b, t, s) &*&
    [_]Char_refined_view::<'a>('b, t, s, ?h, ?hb);
@*/
/*@
ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b) &*&
    [_]frac_borrow('b, ref_initialized_(s)) &*& [_]CharSearcher_share::<'a>('b, t, s) &*&
    [_]Char_refined_view::<'a>('b, t, s, h, hb) &*& result == h;
@*/
//@ on_unwind_ens false;
{
    //@ open Char_refined_view::<'a>('b, t, s, h, hb);
    //@ assert [_]exists::<CharSearcher<'a>>(?v);
    //@ let fq = open_frac_borrow('b, mk_points_to(s, v), qb/2);
    //@ open [fq]mk_points_to::<CharSearcher<'a>>(s, v)();
    let result = s.haystack();
    //@ close [fq]mk_points_to::<CharSearcher<'a>>(s, v)();
    //@ close_frac_borrow(fq, mk_points_to(s, v));
    //@ close Char_refined_view::<'a>('b, t, s, h, hb);
    //@ leak Char_refined_view::<'a>('b, t, s, h, hb);
    result
}

// No marker-trait premise is used. The native optimized matcher's proved
// common-window postcondition supplies the full interval fact for this instance.
unsafe fn char_refined_next_match<'a>(s: &mut CharSearcher<'a>) -> Option<(usize, usize)>
/*@
req thread_token(?t) &*& [?qa]lifetime_token('a) &*& *s |-> ?s0 &*&
    Char_refined_state::<'a>(t, s0, ?h, ?hb, ?front, ?back);
@*/
/*@
ens thread_token(t) &*& [qa]lifetime_token('a) &*& *s |-> ?s1 &*&
    <std::option::Option<(usize, usize)>>.own(t, result) &*&
    match result {
        Option::None => Char_refined_state::<'a>(t, s1, h, hb, front, back),
        Option::Some(r) => Char_refined_state::<'a>(t, s1, h, hb, r.1, back) &*&
            front <= r.0 &*& r.0 <= r.1 &*& r.1 <= back &*&
            is_char_boundary(hb, r.0) == true &*& is_char_boundary(hb, r.1) == true
    };
@*/
//@ on_unwind_ens false;
{
    //@ open Char_refined_state::<'a>(t, s0, h, hb, front, back);
    //@ close CharSearcher_own::<'a>(t, s0);
    let result = s.next_match();
    //@ assert *s |-> ?s1;
    //@ open CharSearcher_own::<'a>(t, s1);
    //@ assert [_]str_bytes('a, h, ?hb1);
    //@ Char_bytes_agree('a, h, hb, hb1, qa);
    //@ assert [_]Hay('a, h)(?hb2);
    //@ open Hay('a, h)(hb2);
    //@ Char_bytes_agree('a, h, hb, hb2, qa);
    match result {
        None => { //@ close Char_refined_state::<'a>(t, s1, h, hb, front, back);
        }
        Some(r) => { //@ close Char_refined_state::<'a>(t, s1, h, hb, r.1, back);
        }
    }
    result
}

unsafe fn char_refined_next_match_back<'a>(s: &mut CharSearcher<'a>) -> Option<(usize, usize)>
/*@
req thread_token(?t) &*& [?qa]lifetime_token('a) &*& *s |-> ?s0 &*&
    Char_refined_state::<'a>(t, s0, ?h, ?hb, ?front, ?back);
@*/
/*@
ens thread_token(t) &*& [qa]lifetime_token('a) &*& *s |-> ?s1 &*&
    <std::option::Option<(usize, usize)>>.own(t, result) &*&
    match result {
        Option::None => Char_refined_state::<'a>(t, s1, h, hb, front, back),
        Option::Some(r) => Char_refined_state::<'a>(t, s1, h, hb, front, r.0) &*&
            front <= r.0 &*& r.0 <= r.1 &*& r.1 <= back &*&
            is_char_boundary(hb, r.0) == true &*& is_char_boundary(hb, r.1) == true
    };
@*/
//@ on_unwind_ens false;
{
    //@ open Char_refined_state::<'a>(t, s0, h, hb, front, back);
    //@ close CharSearcher_own::<'a>(t, s0);
    let result = s.next_match_back();
    //@ assert *s |-> ?s1;
    //@ open CharSearcher_own::<'a>(t, s1);
    //@ assert [_]str_bytes('a, h, ?hb1);
    //@ Char_bytes_agree('a, h, hb, hb1, qa);
    //@ assert [_]Hay('a, h)(?hb2);
    //@ open Hay('a, h)(hb2);
    //@ Char_bytes_agree('a, h, hb, hb2, qa);
    match result {
        None => { //@ close Char_refined_state::<'a>(t, s1, h, hb, front, back);
        }
        Some(r) => { //@ close Char_refined_state::<'a>(t, s1, h, hb, front, r.0);
        }
    }
    result
}

// Exercise the constructive view with two simultaneous initialized Rust aliases
// and recover the actual native slot and the same admissible envelope afterward.
unsafe fn char_refined_two_aliases<'a>(s: &mut CharSearcher<'a>) -> &'a str
/*@
req thread_token(?t) &*& [?qa]lifetime_token('a) &*& *s |-> ?s0 &*&
    Char_refined_state::<'a>(t, s0, ?h, ?hb, ?front, ?back);
@*/
/*@
ens thread_token(t) &*& [qa]lifetime_token('a) &*& *s |-> ?s1 &*&
    Char_refined_state::<'a>(t, s1, h, hb, front, back) &*& result == h;
@*/
//@ on_unwind_ens false;
{
    //@ produce_type_interp::<CharSearcher<'a>>();
    //@ let k = begin_lifetime();
    //@ close Char_refined_slot::<'a>(t, s, h, hb, front, back)();
    //@ borrow(k, Char_refined_slot::<'a>(t, s, h, hb, front, back));
    //@ Char_refined_share_runtime::<'a>(k, t, s, h, hb, front, back);
    let result;
    {
        //@ let_lft 'k = k;
        //@ let r1 = precreate_ref(s);
        //@ Char_refined_init_ref_runtime::<'a>(k, t, r1, h, hb);
        //@ let f1 = open_frac_borrow(k, ref_initialized_(r1), 1/4);
        //@ open [f1]ref_initialized_::<CharSearcher<'a>>(r1)();
        let first = &*s;
        //@ close [f1]ref_initialized_::<CharSearcher<'a>>(r1)();
        //@ close_frac_borrow(f1, ref_initialized_(r1));
        //@ let r2 = precreate_ref(s);
        //@ Char_refined_init_ref_runtime::<'a>(k, t, r2, h, hb);
        //@ let f2 = open_frac_borrow(k, ref_initialized_(r2), 1/4);
        //@ open [f2]ref_initialized_::<CharSearcher<'a>>(r2)();
        let second = &*s;
        //@ close [f2]ref_initialized_::<CharSearcher<'a>>(r2)();
        //@ close_frac_borrow(f2, ref_initialized_(r2));
        result = unsafe { char_refined_haystack/*@::<'a, 'k>@*/(first) };
        let _right = unsafe { char_refined_haystack/*@::<'a, 'k>@*/(second) };
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, Char_refined_slot::<'a>(t, s, h, hb, front, back));
    //@ open Char_refined_slot::<'a>(t, s, h, hb, front, back)();
    //@ leak type_interp::<CharSearcher<'a>>();
    result
}
