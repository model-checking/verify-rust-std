//! Iterators for `str` methods.

use safety::requires;

use super::pattern::{DoubleEndedSearcher, Pattern, ReverseSearcher, Searcher};
use super::validations::{next_code_point, next_code_point_reverse};
use super::{
    BytesIsNotEmpty, CharEscapeDebug, CharEscapeDefault, CharEscapeUnicode, IsAsciiWhitespace,
    IsNotEmpty, IsWhitespace, LinesMap, UnsafeBytesToStr, from_utf8_unchecked,
};
use crate::char as char_mod;
use crate::fmt::{self, Write};
use crate::iter::{
    Copied, Filter, FlatMap, FusedIterator, Map, TrustedLen, TrustedRandomAccess,
    TrustedRandomAccessNoCoerce,
};
#[cfg(kani)]
use crate::kani;
use crate::num::NonZero;
use crate::ops::Try;
use crate::slice::{self, Split as SliceSplit};

/// An iterator over the [`char`]s of a string slice.
///
///
/// This struct is created by the [`chars`] method on [`str`].
/// See its documentation for more.
///
/// [`char`]: prim@char
/// [`chars`]: str::chars
#[derive(Clone)]
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[stable(feature = "rust1", since = "1.0.0")]
pub struct Chars<'a> {
    pub(super) iter: slice::Iter<'a, u8>,
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a> Iterator for Chars<'a> {
    type Item = char;

    #[inline]
    fn next(&mut self) -> Option<char> {
        // SAFETY: `str` invariant says `self.iter` is a valid UTF-8 string and
        // the resulting `ch` is a valid Unicode Scalar Value.
        unsafe { next_code_point(&mut self.iter).map(|ch| char::from_u32_unchecked(ch)) }
    }

    #[inline]
    fn count(self) -> usize {
        super::count::count_chars(self.as_str())
    }

    #[inline]
    fn advance_by(&mut self, mut remainder: usize) -> Result<(), NonZero<usize>> {
        const CHUNK_SIZE: usize = 32;

        if remainder >= CHUNK_SIZE {
            let mut chunks = self.iter.as_slice().as_chunks::<CHUNK_SIZE>().0.iter();
            let mut bytes_skipped: usize = 0;

            #[safety::loop_invariant(verify_support::kani_chunk_loop_inv(
                chunks.kani_raw_bounds(),
                on_entry(chunks.kani_raw_bounds_non_inv()),
                bytes_skipped,
                remainder,
                on_entry(remainder),
            ))]
            while remainder > CHUNK_SIZE
                && let Some(chunk) = chunks.next()
            {
                bytes_skipped += CHUNK_SIZE;

                let mut start_bytes = [false; CHUNK_SIZE];

                #[cfg_attr(kani, kani::loop_modifies(&raw mut start_bytes))]
                #[safety::loop_invariant(unsafe {
                    verify_support::kani_bool32_valid(&raw const start_bytes)
                })]
                for i in 0..CHUNK_SIZE {
                    start_bytes[i] = !super::validations::utf8_is_cont_byte(chunk[i]);
                }

                remainder -= start_bytes.into_iter().map(|i| i as u8).sum::<u8>() as usize;
            }

            // SAFETY: The amount of bytes exists since we just iterated over them,
            // so advance_by will succeed.
            unsafe { self.iter.advance_by(bytes_skipped).unwrap_unchecked() };

            // skip trailing continuation bytes
            #[cfg_attr(kani, kani::loop_modifies(self.iter.kani_ptr_raw()))]
            #[safety::loop_invariant(verify_support::kani_cont_loop_inv(
                self.iter.kani_raw_bounds(),
                on_entry(self.iter.kani_raw_bounds_non_inv()),
            ))]
            while self.iter.len() > 0 {
                let b = self.iter.as_slice()[0];
                if !super::validations::utf8_is_cont_byte(b) {
                    break;
                }
                // SAFETY: We just peeked at the byte, therefore it exists
                unsafe { self.iter.advance_by(1).unwrap_unchecked() };
            }
        }

        #[cfg_attr(kani, kani::loop_modifies(self.iter.kani_ptr_raw(), &mut remainder))]
        #[safety::loop_invariant(unsafe {
            verify_support::kani_char_loop_inv(
                self.iter.kani_raw_bounds(),
                on_entry(self.iter.kani_raw_bounds_non_inv()),
                remainder,
                on_entry(remainder),
            )
        })]
        while (remainder > 0) && (self.iter.len() > 0) {
            remainder -= 1;
            let b = self.iter.as_slice()[0];
            let slurp = super::validations::utf8_char_width(b);
            // SAFETY: utf8 validity requires that the string must contain
            // the continuation bytes (if any)
            unsafe { self.iter.advance_by(slurp).unwrap_unchecked() };
        }

        NonZero::new(remainder).map_or(Ok(()), Err)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let len = self.iter.len();
        (len.div_ceil(4), Some(len))
    }

    #[inline]
    fn last(mut self) -> Option<char> {
        // No need to go through the entire string.
        self.next_back()
    }
}

#[stable(feature = "chars_debug_impl", since = "1.38.0")]
impl fmt::Debug for Chars<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Chars(")?;
        f.debug_list().entries(self.clone()).finish()?;
        write!(f, ")")?;
        Ok(())
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a> DoubleEndedIterator for Chars<'a> {
    #[inline]
    fn next_back(&mut self) -> Option<char> {
        // SAFETY: `str` invariant says `self.iter` is a valid UTF-8 string and
        // the resulting `ch` is a valid Unicode Scalar Value.
        unsafe { next_code_point_reverse(&mut self.iter).map(|ch| char::from_u32_unchecked(ch)) }
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl FusedIterator for Chars<'_> {}

impl<'a> Chars<'a> {
    /// Views the underlying data as a subslice of the original data.
    ///
    /// This has the same lifetime as the original slice, and so the
    /// iterator can continue to be used while this exists.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut chars = "abc".chars();
    ///
    /// assert_eq!(chars.as_str(), "abc");
    /// chars.next();
    /// assert_eq!(chars.as_str(), "bc");
    /// chars.next();
    /// chars.next();
    /// assert_eq!(chars.as_str(), "");
    /// ```
    #[stable(feature = "iter_to_slice", since = "1.4.0")]
    #[must_use]
    #[inline]
    pub fn as_str(&self) -> &'a str {
        // SAFETY: `Chars` is only made from a str, which guarantees the iter is valid UTF-8.
        unsafe { from_utf8_unchecked(self.iter.as_slice()) }
    }
}

/// An iterator over the [`char`]s of a string slice, and their positions.
///
/// This struct is created by the [`char_indices`] method on [`str`].
/// See its documentation for more.
///
/// [`char`]: prim@char
/// [`char_indices`]: str::char_indices
#[derive(Clone, Debug)]
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[stable(feature = "rust1", since = "1.0.0")]
pub struct CharIndices<'a> {
    pub(super) front_offset: usize,
    pub(super) iter: Chars<'a>,
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a> Iterator for CharIndices<'a> {
    type Item = (usize, char);

    #[inline]
    fn next(&mut self) -> Option<(usize, char)> {
        let pre_len = self.iter.iter.len();
        match self.iter.next() {
            None => None,
            Some(ch) => {
                let index = self.front_offset;
                let len = self.iter.iter.len();
                self.front_offset += pre_len - len;
                Some((index, ch))
            }
        }
    }

    #[inline]
    fn count(self) -> usize {
        self.iter.count()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.iter.size_hint()
    }

    #[inline]
    fn last(mut self) -> Option<(usize, char)> {
        // No need to go through the entire string.
        self.next_back()
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a> DoubleEndedIterator for CharIndices<'a> {
    #[inline]
    fn next_back(&mut self) -> Option<(usize, char)> {
        self.iter.next_back().map(|ch| {
            let index = self.front_offset + self.iter.iter.len();
            (index, ch)
        })
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl FusedIterator for CharIndices<'_> {}

impl<'a> CharIndices<'a> {
    /// Views the underlying data as a subslice of the original data.
    ///
    /// This has the same lifetime as the original slice, and so the
    /// iterator can continue to be used while this exists.
    #[stable(feature = "iter_to_slice", since = "1.4.0")]
    #[must_use]
    #[inline]
    pub fn as_str(&self) -> &'a str {
        self.iter.as_str()
    }

    /// Returns the byte position of the next character, or the length
    /// of the underlying string if there are no more characters.
    ///
    /// This means that, when the iterator has not been fully consumed,
    /// the returned value will match the index that will be returned
    /// by the next call to [`next()`](Self::next).
    ///
    /// # Examples
    ///
    /// ```
    /// let mut chars = "a楽".char_indices();
    ///
    /// // `next()` has not been called yet, so `offset()` returns the byte
    /// // index of the first character of the string, which is always 0.
    /// assert_eq!(chars.offset(), 0);
    /// // As expected, the first call to `next()` also returns 0 as index.
    /// assert_eq!(chars.next(), Some((0, 'a')));
    ///
    /// // `next()` has been called once, so `offset()` returns the byte index
    /// // of the second character ...
    /// assert_eq!(chars.offset(), 1);
    /// // ... which matches the index returned by the next call to `next()`.
    /// assert_eq!(chars.next(), Some((1, '楽')));
    ///
    /// // Once the iterator has been consumed, `offset()` returns the length
    /// // in bytes of the string.
    /// assert_eq!(chars.offset(), 4);
    /// assert_eq!(chars.next(), None);
    /// ```
    #[inline]
    #[must_use]
    #[stable(feature = "char_indices_offset", since = "1.82.0")]
    pub fn offset(&self) -> usize {
        self.front_offset
    }
}

/// An iterator over the bytes of a string slice.
///
/// This struct is created by the [`bytes`] method on [`str`].
/// See its documentation for more.
///
/// [`bytes`]: str::bytes
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[stable(feature = "rust1", since = "1.0.0")]
#[derive(Clone, Debug)]
pub struct Bytes<'a>(pub(super) Copied<slice::Iter<'a, u8>>);

#[stable(feature = "rust1", since = "1.0.0")]
impl Iterator for Bytes<'_> {
    type Item = u8;

    #[inline]
    fn next(&mut self) -> Option<u8> {
        self.0.next()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }

    #[inline]
    fn count(self) -> usize {
        self.0.count()
    }

    #[inline]
    fn last(self) -> Option<Self::Item> {
        self.0.last()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        self.0.nth(n)
    }

    #[inline]
    fn all<F>(&mut self, f: F) -> bool
    where
        F: FnMut(Self::Item) -> bool,
    {
        self.0.all(f)
    }

    #[inline]
    fn any<F>(&mut self, f: F) -> bool
    where
        F: FnMut(Self::Item) -> bool,
    {
        self.0.any(f)
    }

    #[inline]
    fn find<P>(&mut self, predicate: P) -> Option<Self::Item>
    where
        P: FnMut(&Self::Item) -> bool,
    {
        self.0.find(predicate)
    }

    #[inline]
    fn position<P>(&mut self, predicate: P) -> Option<usize>
    where
        P: FnMut(Self::Item) -> bool,
    {
        self.0.position(predicate)
    }

    #[inline]
    fn rposition<P>(&mut self, predicate: P) -> Option<usize>
    where
        P: FnMut(Self::Item) -> bool,
    {
        self.0.rposition(predicate)
    }

    #[inline]
    #[requires(idx < self.0.len())]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> u8 {
        // SAFETY: the caller must uphold the safety contract
        // for `Iterator::__iterator_get_unchecked`.
        unsafe { self.0.__iterator_get_unchecked(idx) }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl DoubleEndedIterator for Bytes<'_> {
    #[inline]
    fn next_back(&mut self) -> Option<u8> {
        self.0.next_back()
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        self.0.nth_back(n)
    }

    #[inline]
    fn rfind<P>(&mut self, predicate: P) -> Option<Self::Item>
    where
        P: FnMut(&Self::Item) -> bool,
    {
        self.0.rfind(predicate)
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl ExactSizeIterator for Bytes<'_> {
    #[inline]
    fn len(&self) -> usize {
        self.0.len()
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl FusedIterator for Bytes<'_> {}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl TrustedLen for Bytes<'_> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl TrustedRandomAccess for Bytes<'_> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl TrustedRandomAccessNoCoerce for Bytes<'_> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

/// This macro generates a Clone impl for string pattern API
/// wrapper types of the form X<'a, P>
macro_rules! derive_pattern_clone {
    (clone $t:ident with |$s:ident| $e:expr) => {
        impl<'a, P> Clone for $t<'a, P>
        where
            P: Pattern<Searcher<'a>: Clone>,
        {
            fn clone(&self) -> Self {
                let $s = self;
                $e
            }
        }
    };
}

/// This macro generates two public iterator structs
/// wrapping a private internal one that makes use of the `Pattern` API.
///
/// For all patterns `P: Pattern` the following items will be
/// generated (generics omitted):
///
/// struct $forward_iterator($internal_iterator);
/// struct $reverse_iterator($internal_iterator);
///
/// impl Iterator for $forward_iterator
/// { /* internal ends up calling Searcher::next_match() */ }
///
/// impl DoubleEndedIterator for $forward_iterator
///       where P::Searcher: DoubleEndedSearcher
/// { /* internal ends up calling Searcher::next_match_back() */ }
///
/// impl Iterator for $reverse_iterator
///       where P::Searcher: ReverseSearcher
/// { /* internal ends up calling Searcher::next_match_back() */ }
///
/// impl DoubleEndedIterator for $reverse_iterator
///       where P::Searcher: DoubleEndedSearcher
/// { /* internal ends up calling Searcher::next_match() */ }
///
/// The internal one is defined outside the macro, and has almost the same
/// semantic as a DoubleEndedIterator by delegating to `pattern::Searcher` and
/// `pattern::ReverseSearcher` for both forward and reverse iteration.
///
/// "Almost", because a `Searcher` and a `ReverseSearcher` for a given
/// `Pattern` might not return the same elements, so actually implementing
/// `DoubleEndedIterator` for it would be incorrect.
/// (See the docs in `str::pattern` for more details)
///
/// However, the internal struct still represents a single ended iterator from
/// either end, and depending on pattern is also a valid double ended iterator,
/// so the two wrapper structs implement `Iterator`
/// and `DoubleEndedIterator` depending on the concrete pattern type, leading
/// to the complex impls seen above.
macro_rules! generate_pattern_iterators {
    {
        // Forward iterator
        forward:
            $(#[$forward_iterator_attribute:meta])*
            struct $forward_iterator:ident;

        // Reverse iterator
        reverse:
            $(#[$reverse_iterator_attribute:meta])*
            struct $reverse_iterator:ident;

        // Stability of all generated items
        stability:
            $(#[$common_stability_attribute:meta])*

        // Internal almost-iterator that is being delegated to
        internal:
            $internal_iterator:ident yielding ($iterty:ty);

        // Kind of delegation - either single ended or double ended
        delegate $($t:tt)*
    } => {
        $(#[$forward_iterator_attribute])*
        $(#[$common_stability_attribute])*
        pub struct $forward_iterator<'a, P: Pattern>(pub(super) $internal_iterator<'a, P>);

        $(#[$common_stability_attribute])*
        impl<'a, P> fmt::Debug for $forward_iterator<'a, P>
        where
            P: Pattern<Searcher<'a>: fmt::Debug>,
        {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.debug_tuple(stringify!($forward_iterator))
                    .field(&self.0)
                    .finish()
            }
        }

        $(#[$common_stability_attribute])*
        impl<'a, P: Pattern> Iterator for $forward_iterator<'a, P> {
            type Item = $iterty;

            #[inline]
            fn next(&mut self) -> Option<$iterty> {
                self.0.next()
            }
        }

        $(#[$common_stability_attribute])*
        impl<'a, P> Clone for $forward_iterator<'a, P>
        where
            P: Pattern<Searcher<'a>: Clone>,
        {
            fn clone(&self) -> Self {
                $forward_iterator(self.0.clone())
            }
        }

        $(#[$reverse_iterator_attribute])*
        $(#[$common_stability_attribute])*
        pub struct $reverse_iterator<'a, P: Pattern>(pub(super) $internal_iterator<'a, P>);

        $(#[$common_stability_attribute])*
        impl<'a, P> fmt::Debug for $reverse_iterator<'a, P>
        where
            P: Pattern<Searcher<'a>: fmt::Debug>,
        {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.debug_tuple(stringify!($reverse_iterator))
                    .field(&self.0)
                    .finish()
            }
        }

        $(#[$common_stability_attribute])*
        impl<'a, P> Iterator for $reverse_iterator<'a, P>
        where
            P: Pattern<Searcher<'a>: ReverseSearcher<'a>>,
        {
            type Item = $iterty;

            #[inline]
            fn next(&mut self) -> Option<$iterty> {
                self.0.next_back()
            }
        }

        $(#[$common_stability_attribute])*
        impl<'a, P> Clone for $reverse_iterator<'a, P>
        where
            P: Pattern<Searcher<'a>: Clone>,
        {
            fn clone(&self) -> Self {
                $reverse_iterator(self.0.clone())
            }
        }

        #[stable(feature = "fused", since = "1.26.0")]
        impl<'a, P: Pattern> FusedIterator for $forward_iterator<'a, P> {}

        #[stable(feature = "fused", since = "1.26.0")]
        impl<'a, P> FusedIterator for $reverse_iterator<'a, P>
        where
            P: Pattern<Searcher<'a>: ReverseSearcher<'a>>,
        {}

        generate_pattern_iterators!($($t)* with $(#[$common_stability_attribute])*,
                                                $forward_iterator,
                                                $reverse_iterator, $iterty);
    };
    {
        double ended; with $(#[$common_stability_attribute:meta])*,
                           $forward_iterator:ident,
                           $reverse_iterator:ident, $iterty:ty
    } => {
        $(#[$common_stability_attribute])*
        impl<'a, P> DoubleEndedIterator for $forward_iterator<'a, P>
        where
            P: Pattern<Searcher<'a>: DoubleEndedSearcher<'a>>,
        {
            #[inline]
            fn next_back(&mut self) -> Option<$iterty> {
                self.0.next_back()
            }
        }

        $(#[$common_stability_attribute])*
        impl<'a, P> DoubleEndedIterator for $reverse_iterator<'a, P>
        where
            P: Pattern<Searcher<'a>: DoubleEndedSearcher<'a>>,
        {
            #[inline]
            fn next_back(&mut self) -> Option<$iterty> {
                self.0.next()
            }
        }
    };
    {
        single ended; with $(#[$common_stability_attribute:meta])*,
                           $forward_iterator:ident,
                           $reverse_iterator:ident, $iterty:ty
    } => {}
}

derive_pattern_clone! {
    clone SplitInternal
    with |s| SplitInternal { matcher: s.matcher.clone(), ..*s }
}

pub(super) struct SplitInternal<'a, P: Pattern> {
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) matcher: P::Searcher<'a>,
    pub(super) allow_trailing_empty: bool,
    pub(super) finished: bool,
}

impl<'a, P> fmt::Debug for SplitInternal<'a, P>
where
    P: Pattern<Searcher<'a>: fmt::Debug>,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SplitInternal")
            .field("start", &self.start)
            .field("end", &self.end)
            .field("matcher", &self.matcher)
            .field("allow_trailing_empty", &self.allow_trailing_empty)
            .field("finished", &self.finished)
            .finish()
    }
}

impl<'a, P: Pattern> SplitInternal<'a, P> {
    #[inline]
    fn get_end(&mut self) -> Option<&'a str> {
        if !self.finished {
            self.finished = true;

            if self.allow_trailing_empty || self.end - self.start > 0 {
                // SAFETY: `self.start` and `self.end` always lie on unicode boundaries.
                let string = unsafe { self.matcher.haystack().get_unchecked(self.start..self.end) };
                return Some(string);
            }
        }

        None
    }

    #[inline]
    fn next(&mut self) -> Option<&'a str> {
        if self.finished {
            return None;
        }

        let haystack = self.matcher.haystack();
        match self.matcher.next_match() {
            // SAFETY: `Searcher` guarantees that:
            // - `a` and `b` lie on unicode boundaries.
            // - `a <= b <= haystack().len()` is satisfied.
            Some((a, b)) => unsafe {
                let elt = haystack.get_unchecked(self.start..a);
                self.start = b;
                Some(elt)
            },
            None => self.get_end(),
        }
    }

    #[inline]
    fn next_inclusive(&mut self) -> Option<&'a str> {
        if self.finished {
            return None;
        }

        let haystack = self.matcher.haystack();
        match self.matcher.next_match() {
            // SAFETY: `Searcher` guarantees that:
            // - `b` lies on unicode boundary.
            // - `self.start` is either the start of the original string,
            // or `b` was assigned to it, so it also lies on unicode boundary.
            // - `self.start <= b <= haystack().len()` is satisfied.
            Some((_, b)) => unsafe {
                let elt = haystack.get_unchecked(self.start..b);
                self.start = b;
                Some(elt)
            },
            None => self.get_end(),
        }
    }

    #[inline]
    fn next_back(&mut self) -> Option<&'a str>
    where
        P::Searcher<'a>: ReverseSearcher<'a>,
    {
        if self.finished {
            return None;
        }

        if !self.allow_trailing_empty {
            self.allow_trailing_empty = true;
            match self.next_back() {
                Some(elt) if !elt.is_empty() => return Some(elt),
                _ => {
                    if self.finished {
                        return None;
                    }
                }
            }
        }

        let haystack = self.matcher.haystack();
        match self.matcher.next_match_back() {
            // SAFETY: `Searcher` guarantees that:
            // - `a` and `b` lie on unicode boundaries.
            // - `self.end` is either the end of the original string,
            // or `a` was assigned to it, so it also lies on unicode boundary.
            // - `a <= b <= haystack().len()` is satisfied.
            Some((a, b)) => unsafe {
                let elt = haystack.get_unchecked(b..self.end);
                self.end = a;
                Some(elt)
            },
            // SAFETY: `self.start` and `self.end` always lie on unicode boundaries.
            None => unsafe {
                self.finished = true;
                Some(haystack.get_unchecked(self.start..self.end))
            },
        }
    }

    #[inline]
    fn next_back_inclusive(&mut self) -> Option<&'a str>
    where
        P::Searcher<'a>: ReverseSearcher<'a>,
    {
        if self.finished {
            return None;
        }

        if !self.allow_trailing_empty {
            self.allow_trailing_empty = true;
            match self.next_back_inclusive() {
                Some(elt) if !elt.is_empty() => return Some(elt),
                _ => {
                    if self.finished {
                        return None;
                    }
                }
            }
        }

        let haystack = self.matcher.haystack();
        match self.matcher.next_match_back() {
            // SAFETY: `Searcher` guarantees that:
            // - `b` lies on unicode boundary.
            // - self.end is either the end of the original string,
            // or `b` was assigned to it, so it also lies on unicode boundary.
            // - `self.end <= b <= haystack.len()` is satisfied.
            Some((_, b)) => unsafe {
                let elt = haystack.get_unchecked(b..self.end);
                self.end = b;
                Some(elt)
            },
            // SAFETY: self.start is either the start of the original string,
            // or start of a substring that represents the part of the string that hasn't
            // iterated yet. Either way, it is guaranteed to lie on unicode boundary.
            // self.end is either the end of the original string,
            // or `b` was assigned to it, so it also lies on unicode boundary.
            None => unsafe {
                self.finished = true;
                Some(haystack.get_unchecked(self.start..self.end))
            },
        }
    }

    #[inline]
    fn remainder(&self) -> Option<&'a str> {
        // `Self::get_end` doesn't change `self.start`
        if self.finished {
            return None;
        }

        // SAFETY: `self.start` and `self.end` always lie on unicode boundaries.
        Some(unsafe { self.matcher.haystack().get_unchecked(self.start..self.end) })
    }
}

generate_pattern_iterators! {
    forward:
        /// Created with the method [`split`].
        ///
        /// [`split`]: str::split
        struct Split;
    reverse:
        /// Created with the method [`rsplit`].
        ///
        /// [`rsplit`]: str::rsplit
        struct RSplit;
    stability:
        #[stable(feature = "rust1", since = "1.0.0")]
    internal:
        SplitInternal yielding (&'a str);
    delegate double ended;
}

impl<'a, P: Pattern> Split<'a, P> {
    /// Returns remainder of the split string.
    ///
    /// If the iterator is empty, returns `None`.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(str_split_remainder)]
    /// let mut split = "Mary had a little lamb".split(' ');
    /// assert_eq!(split.remainder(), Some("Mary had a little lamb"));
    /// split.next();
    /// assert_eq!(split.remainder(), Some("had a little lamb"));
    /// split.by_ref().for_each(drop);
    /// assert_eq!(split.remainder(), None);
    /// ```
    #[inline]
    #[unstable(feature = "str_split_remainder", issue = "77998")]
    pub fn remainder(&self) -> Option<&'a str> {
        self.0.remainder()
    }
}

impl<'a, P: Pattern> RSplit<'a, P> {
    /// Returns remainder of the split string.
    ///
    /// If the iterator is empty, returns `None`.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(str_split_remainder)]
    /// let mut split = "Mary had a little lamb".rsplit(' ');
    /// assert_eq!(split.remainder(), Some("Mary had a little lamb"));
    /// split.next();
    /// assert_eq!(split.remainder(), Some("Mary had a little"));
    /// split.by_ref().for_each(drop);
    /// assert_eq!(split.remainder(), None);
    /// ```
    #[inline]
    #[unstable(feature = "str_split_remainder", issue = "77998")]
    pub fn remainder(&self) -> Option<&'a str> {
        self.0.remainder()
    }
}

generate_pattern_iterators! {
    forward:
        /// Created with the method [`split_terminator`].
        ///
        /// [`split_terminator`]: str::split_terminator
        struct SplitTerminator;
    reverse:
        /// Created with the method [`rsplit_terminator`].
        ///
        /// [`rsplit_terminator`]: str::rsplit_terminator
        struct RSplitTerminator;
    stability:
        #[stable(feature = "rust1", since = "1.0.0")]
    internal:
        SplitInternal yielding (&'a str);
    delegate double ended;
}

impl<'a, P: Pattern> SplitTerminator<'a, P> {
    /// Returns remainder of the split string.
    ///
    /// If the iterator is empty, returns `None`.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(str_split_remainder)]
    /// let mut split = "A..B..".split_terminator('.');
    /// assert_eq!(split.remainder(), Some("A..B.."));
    /// split.next();
    /// assert_eq!(split.remainder(), Some(".B.."));
    /// split.by_ref().for_each(drop);
    /// assert_eq!(split.remainder(), None);
    /// ```
    #[inline]
    #[unstable(feature = "str_split_remainder", issue = "77998")]
    pub fn remainder(&self) -> Option<&'a str> {
        self.0.remainder()
    }
}

impl<'a, P: Pattern> RSplitTerminator<'a, P> {
    /// Returns remainder of the split string.
    ///
    /// If the iterator is empty, returns `None`.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(str_split_remainder)]
    /// let mut split = "A..B..".rsplit_terminator('.');
    /// assert_eq!(split.remainder(), Some("A..B.."));
    /// split.next();
    /// assert_eq!(split.remainder(), Some("A..B"));
    /// split.by_ref().for_each(drop);
    /// assert_eq!(split.remainder(), None);
    /// ```
    #[inline]
    #[unstable(feature = "str_split_remainder", issue = "77998")]
    pub fn remainder(&self) -> Option<&'a str> {
        self.0.remainder()
    }
}

derive_pattern_clone! {
    clone SplitNInternal
    with |s| SplitNInternal { iter: s.iter.clone(), ..*s }
}

pub(super) struct SplitNInternal<'a, P: Pattern> {
    pub(super) iter: SplitInternal<'a, P>,
    /// The number of splits remaining
    pub(super) count: usize,
}

impl<'a, P> fmt::Debug for SplitNInternal<'a, P>
where
    P: Pattern<Searcher<'a>: fmt::Debug>,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SplitNInternal")
            .field("iter", &self.iter)
            .field("count", &self.count)
            .finish()
    }
}

impl<'a, P: Pattern> SplitNInternal<'a, P> {
    #[inline]
    fn next(&mut self) -> Option<&'a str> {
        match self.count {
            0 => None,
            1 => {
                self.count = 0;
                self.iter.get_end()
            }
            _ => {
                self.count -= 1;
                self.iter.next()
            }
        }
    }

    #[inline]
    fn next_back(&mut self) -> Option<&'a str>
    where
        P::Searcher<'a>: ReverseSearcher<'a>,
    {
        match self.count {
            0 => None,
            1 => {
                self.count = 0;
                self.iter.get_end()
            }
            _ => {
                self.count -= 1;
                self.iter.next_back()
            }
        }
    }

    #[inline]
    fn remainder(&self) -> Option<&'a str> {
        self.iter.remainder()
    }
}

generate_pattern_iterators! {
    forward:
        /// Created with the method [`splitn`].
        ///
        /// [`splitn`]: str::splitn
        struct SplitN;
    reverse:
        /// Created with the method [`rsplitn`].
        ///
        /// [`rsplitn`]: str::rsplitn
        struct RSplitN;
    stability:
        #[stable(feature = "rust1", since = "1.0.0")]
    internal:
        SplitNInternal yielding (&'a str);
    delegate single ended;
}

impl<'a, P: Pattern> SplitN<'a, P> {
    /// Returns remainder of the split string.
    ///
    /// If the iterator is empty, returns `None`.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(str_split_remainder)]
    /// let mut split = "Mary had a little lamb".splitn(3, ' ');
    /// assert_eq!(split.remainder(), Some("Mary had a little lamb"));
    /// split.next();
    /// assert_eq!(split.remainder(), Some("had a little lamb"));
    /// split.by_ref().for_each(drop);
    /// assert_eq!(split.remainder(), None);
    /// ```
    #[inline]
    #[unstable(feature = "str_split_remainder", issue = "77998")]
    pub fn remainder(&self) -> Option<&'a str> {
        self.0.remainder()
    }
}

impl<'a, P: Pattern> RSplitN<'a, P> {
    /// Returns remainder of the split string.
    ///
    /// If the iterator is empty, returns `None`.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(str_split_remainder)]
    /// let mut split = "Mary had a little lamb".rsplitn(3, ' ');
    /// assert_eq!(split.remainder(), Some("Mary had a little lamb"));
    /// split.next();
    /// assert_eq!(split.remainder(), Some("Mary had a little"));
    /// split.by_ref().for_each(drop);
    /// assert_eq!(split.remainder(), None);
    /// ```
    #[inline]
    #[unstable(feature = "str_split_remainder", issue = "77998")]
    pub fn remainder(&self) -> Option<&'a str> {
        self.0.remainder()
    }
}

derive_pattern_clone! {
    clone MatchIndicesInternal
    with |s| MatchIndicesInternal(s.0.clone())
}

pub(super) struct MatchIndicesInternal<'a, P: Pattern>(pub(super) P::Searcher<'a>);

impl<'a, P> fmt::Debug for MatchIndicesInternal<'a, P>
where
    P: Pattern<Searcher<'a>: fmt::Debug>,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("MatchIndicesInternal").field(&self.0).finish()
    }
}

impl<'a, P: Pattern> MatchIndicesInternal<'a, P> {
    #[inline]
    fn next(&mut self) -> Option<(usize, &'a str)> {
        self.0
            .next_match()
            // SAFETY: `Searcher` guarantees that `start` and `end` lie on unicode boundaries.
            .map(|(start, end)| unsafe { (start, self.0.haystack().get_unchecked(start..end)) })
    }

    #[inline]
    fn next_back(&mut self) -> Option<(usize, &'a str)>
    where
        P::Searcher<'a>: ReverseSearcher<'a>,
    {
        self.0
            .next_match_back()
            // SAFETY: `Searcher` guarantees that `start` and `end` lie on unicode boundaries.
            .map(|(start, end)| unsafe { (start, self.0.haystack().get_unchecked(start..end)) })
    }
}

generate_pattern_iterators! {
    forward:
        /// Created with the method [`match_indices`].
        ///
        /// [`match_indices`]: str::match_indices
        struct MatchIndices;
    reverse:
        /// Created with the method [`rmatch_indices`].
        ///
        /// [`rmatch_indices`]: str::rmatch_indices
        struct RMatchIndices;
    stability:
        #[stable(feature = "str_match_indices", since = "1.5.0")]
    internal:
        MatchIndicesInternal yielding ((usize, &'a str));
    delegate double ended;
}

derive_pattern_clone! {
    clone MatchesInternal
    with |s| MatchesInternal(s.0.clone())
}

pub(super) struct MatchesInternal<'a, P: Pattern>(pub(super) P::Searcher<'a>);

impl<'a, P> fmt::Debug for MatchesInternal<'a, P>
where
    P: Pattern<Searcher<'a>: fmt::Debug>,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("MatchesInternal").field(&self.0).finish()
    }
}

impl<'a, P: Pattern> MatchesInternal<'a, P> {
    #[inline]
    fn next(&mut self) -> Option<&'a str> {
        // SAFETY: `Searcher` guarantees that `start` and `end` lie on unicode boundaries.
        self.0.next_match().map(|(a, b)| unsafe {
            // Indices are known to be on utf8 boundaries
            self.0.haystack().get_unchecked(a..b)
        })
    }

    #[inline]
    fn next_back(&mut self) -> Option<&'a str>
    where
        P::Searcher<'a>: ReverseSearcher<'a>,
    {
        // SAFETY: `Searcher` guarantees that `start` and `end` lie on unicode boundaries.
        self.0.next_match_back().map(|(a, b)| unsafe {
            // Indices are known to be on utf8 boundaries
            self.0.haystack().get_unchecked(a..b)
        })
    }
}

generate_pattern_iterators! {
    forward:
        /// Created with the method [`matches`].
        ///
        /// [`matches`]: str::matches
        struct Matches;
    reverse:
        /// Created with the method [`rmatches`].
        ///
        /// [`rmatches`]: str::rmatches
        struct RMatches;
    stability:
        #[stable(feature = "str_matches", since = "1.2.0")]
    internal:
        MatchesInternal yielding (&'a str);
    delegate double ended;
}

/// An iterator over the lines of a string, as string slices.
///
/// This struct is created with the [`lines`] method on [`str`].
/// See its documentation for more.
///
/// [`lines`]: str::lines
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[derive(Clone, Debug)]
pub struct Lines<'a>(pub(super) Map<SplitInclusive<'a, char>, LinesMap>);

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a> Iterator for Lines<'a> {
    type Item = &'a str;

    #[inline]
    fn next(&mut self) -> Option<&'a str> {
        self.0.next()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }

    #[inline]
    fn last(mut self) -> Option<&'a str> {
        self.next_back()
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a> DoubleEndedIterator for Lines<'a> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a str> {
        self.0.next_back()
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl FusedIterator for Lines<'_> {}

impl<'a> Lines<'a> {
    /// Returns the remaining lines of the split string.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(str_lines_remainder)]
    ///
    /// let mut lines = "a\nb\nc\nd".lines();
    /// assert_eq!(lines.remainder(), Some("a\nb\nc\nd"));
    ///
    /// lines.next();
    /// assert_eq!(lines.remainder(), Some("b\nc\nd"));
    ///
    /// lines.by_ref().for_each(drop);
    /// assert_eq!(lines.remainder(), None);
    /// ```
    #[inline]
    #[must_use]
    #[unstable(feature = "str_lines_remainder", issue = "77998")]
    pub fn remainder(&self) -> Option<&'a str> {
        self.0.iter.remainder()
    }
}

/// Created with the method [`lines_any`].
///
/// [`lines_any`]: str::lines_any
#[stable(feature = "rust1", since = "1.0.0")]
#[deprecated(since = "1.4.0", note = "use lines()/Lines instead now")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[derive(Clone, Debug)]
#[allow(deprecated)]
pub struct LinesAny<'a>(pub(super) Lines<'a>);

#[stable(feature = "rust1", since = "1.0.0")]
#[allow(deprecated)]
impl<'a> Iterator for LinesAny<'a> {
    type Item = &'a str;

    #[inline]
    fn next(&mut self) -> Option<&'a str> {
        self.0.next()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
#[allow(deprecated)]
impl<'a> DoubleEndedIterator for LinesAny<'a> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a str> {
        self.0.next_back()
    }
}

#[stable(feature = "fused", since = "1.26.0")]
#[allow(deprecated)]
impl FusedIterator for LinesAny<'_> {}

/// An iterator over the non-whitespace substrings of a string,
/// separated by any amount of whitespace.
///
/// This struct is created by the [`split_whitespace`] method on [`str`].
/// See its documentation for more.
///
/// [`split_whitespace`]: str::split_whitespace
#[stable(feature = "split_whitespace", since = "1.1.0")]
#[derive(Clone, Debug)]
pub struct SplitWhitespace<'a> {
    pub(super) inner: Filter<Split<'a, IsWhitespace>, IsNotEmpty>,
}

/// An iterator over the non-ASCII-whitespace substrings of a string,
/// separated by any amount of ASCII whitespace.
///
/// This struct is created by the [`split_ascii_whitespace`] method on [`str`].
/// See its documentation for more.
///
/// [`split_ascii_whitespace`]: str::split_ascii_whitespace
#[stable(feature = "split_ascii_whitespace", since = "1.34.0")]
#[derive(Clone, Debug)]
pub struct SplitAsciiWhitespace<'a> {
    pub(super) inner:
        Map<Filter<SliceSplit<'a, u8, IsAsciiWhitespace>, BytesIsNotEmpty>, UnsafeBytesToStr>,
}

/// An iterator over the substrings of a string,
/// terminated by a substring matching to a predicate function.
/// Unlike `Split`, it contains the matched part as a terminator
/// of the subslice.
///
/// This struct is created by the [`split_inclusive`] method on [`str`].
/// See its documentation for more.
///
/// [`split_inclusive`]: str::split_inclusive
#[stable(feature = "split_inclusive", since = "1.51.0")]
pub struct SplitInclusive<'a, P: Pattern>(pub(super) SplitInternal<'a, P>);

#[stable(feature = "split_whitespace", since = "1.1.0")]
impl<'a> Iterator for SplitWhitespace<'a> {
    type Item = &'a str;

    #[inline]
    fn next(&mut self) -> Option<&'a str> {
        self.inner.next()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.inner.size_hint()
    }

    #[inline]
    fn last(mut self) -> Option<&'a str> {
        self.next_back()
    }
}

#[stable(feature = "split_whitespace", since = "1.1.0")]
impl<'a> DoubleEndedIterator for SplitWhitespace<'a> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a str> {
        self.inner.next_back()
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl FusedIterator for SplitWhitespace<'_> {}

impl<'a> SplitWhitespace<'a> {
    /// Returns remainder of the split string
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(str_split_whitespace_remainder)]
    ///
    /// let mut split = "Mary had a little lamb".split_whitespace();
    /// assert_eq!(split.remainder(), Some("Mary had a little lamb"));
    ///
    /// split.next();
    /// assert_eq!(split.remainder(), Some("had a little lamb"));
    ///
    /// split.by_ref().for_each(drop);
    /// assert_eq!(split.remainder(), None);
    /// ```
    #[inline]
    #[must_use]
    #[unstable(feature = "str_split_whitespace_remainder", issue = "77998")]
    pub fn remainder(&self) -> Option<&'a str> {
        self.inner.iter.remainder()
    }
}

#[stable(feature = "split_ascii_whitespace", since = "1.34.0")]
impl<'a> Iterator for SplitAsciiWhitespace<'a> {
    type Item = &'a str;

    #[inline]
    fn next(&mut self) -> Option<&'a str> {
        self.inner.next()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.inner.size_hint()
    }

    #[inline]
    fn last(mut self) -> Option<&'a str> {
        self.next_back()
    }
}

#[stable(feature = "split_ascii_whitespace", since = "1.34.0")]
impl<'a> DoubleEndedIterator for SplitAsciiWhitespace<'a> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a str> {
        self.inner.next_back()
    }
}

#[stable(feature = "split_ascii_whitespace", since = "1.34.0")]
impl FusedIterator for SplitAsciiWhitespace<'_> {}

impl<'a> SplitAsciiWhitespace<'a> {
    /// Returns remainder of the split string.
    ///
    /// If the iterator is empty, returns `None`.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(str_split_whitespace_remainder)]
    ///
    /// let mut split = "Mary had a little lamb".split_ascii_whitespace();
    /// assert_eq!(split.remainder(), Some("Mary had a little lamb"));
    ///
    /// split.next();
    /// assert_eq!(split.remainder(), Some("had a little lamb"));
    ///
    /// split.by_ref().for_each(drop);
    /// assert_eq!(split.remainder(), None);
    /// ```
    #[inline]
    #[must_use]
    #[unstable(feature = "str_split_whitespace_remainder", issue = "77998")]
    pub fn remainder(&self) -> Option<&'a str> {
        if self.inner.iter.iter.finished {
            return None;
        }

        // SAFETY: Slice is created from str.
        Some(unsafe { crate::str::from_utf8_unchecked(self.inner.iter.iter.v) })
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<'a, P: Pattern> Iterator for SplitInclusive<'a, P> {
    type Item = &'a str;

    #[inline]
    fn next(&mut self) -> Option<&'a str> {
        self.0.next_inclusive()
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<'a, P: Pattern<Searcher<'a>: fmt::Debug>> fmt::Debug for SplitInclusive<'a, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SplitInclusive").field("0", &self.0).finish()
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<'a, P: Pattern<Searcher<'a>: Clone>> Clone for SplitInclusive<'a, P> {
    fn clone(&self) -> Self {
        SplitInclusive(self.0.clone())
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<'a, P: Pattern<Searcher<'a>: DoubleEndedSearcher<'a>>> DoubleEndedIterator
    for SplitInclusive<'a, P>
{
    #[inline]
    fn next_back(&mut self) -> Option<&'a str> {
        self.0.next_back_inclusive()
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<'a, P: Pattern> FusedIterator for SplitInclusive<'a, P> {}

impl<'a, P: Pattern> SplitInclusive<'a, P> {
    /// Returns remainder of the split string.
    ///
    /// If the iterator is empty, returns `None`.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(str_split_inclusive_remainder)]
    /// let mut split = "Mary had a little lamb".split_inclusive(' ');
    /// assert_eq!(split.remainder(), Some("Mary had a little lamb"));
    /// split.next();
    /// assert_eq!(split.remainder(), Some("had a little lamb"));
    /// split.by_ref().for_each(drop);
    /// assert_eq!(split.remainder(), None);
    /// ```
    #[inline]
    #[unstable(feature = "str_split_inclusive_remainder", issue = "77998")]
    pub fn remainder(&self) -> Option<&'a str> {
        self.0.remainder()
    }
}

/// An iterator of [`u16`] over the string encoded as UTF-16.
///
/// This struct is created by the [`encode_utf16`] method on [`str`].
/// See its documentation for more.
///
/// [`encode_utf16`]: str::encode_utf16
#[derive(Clone)]
#[stable(feature = "encode_utf16", since = "1.8.0")]
pub struct EncodeUtf16<'a> {
    pub(super) chars: Chars<'a>,
    pub(super) extra: u16,
}

#[stable(feature = "collection_debug", since = "1.17.0")]
impl fmt::Debug for EncodeUtf16<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EncodeUtf16").finish_non_exhaustive()
    }
}

#[stable(feature = "encode_utf16", since = "1.8.0")]
impl<'a> Iterator for EncodeUtf16<'a> {
    type Item = u16;

    #[inline]
    fn next(&mut self) -> Option<u16> {
        if self.extra != 0 {
            let tmp = self.extra;
            self.extra = 0;
            return Some(tmp);
        }

        let mut buf = [0; 2];
        self.chars.next().map(|ch| {
            let n = ch.encode_utf16(&mut buf).len();
            if n == 2 {
                self.extra = buf[1];
            }
            buf[0]
        })
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let len = self.chars.iter.len();
        // The highest bytes:code units ratio occurs for 3-byte sequences,
        // since a 4-byte sequence results in 2 code units. The lower bound
        // is therefore determined by assuming the remaining bytes contain as
        // many 3-byte sequences as possible. The highest bytes:code units
        // ratio is for 1-byte sequences, so use this for the upper bound.
        if self.extra == 0 {
            (len.div_ceil(3), Some(len))
        } else {
            // We're in the middle of a surrogate pair, so add the remaining
            // surrogate to the bounds.
            (len.div_ceil(3) + 1, Some(len + 1))
        }
    }

    #[inline]
    fn count(self) -> usize {
        let extra = if self.extra == 0 { 0 } else { 1 };
        // Find UTF-8 non-continuation bytes and map:
        //
        // len_utf8() | len_utf16()
        // -----------|------------
        // 1          | 1
        // 2          | 1
        // 3          | 1
        // 4          | 2
        //
        // Because we never map to larger values the result is never larger than
        // `self.chars.as_str().len()` so the sum can never overflow
        self.chars.as_str().as_bytes().iter().fold(extra, |acc, &byte| {
            acc.wrapping_add({
                if byte < 0b1000_0000 {
                    // 0b0xxx_xxxx: ASCII-compatible U+0000 to U+007F
                    1
                } else if byte < 0b1100_0000 {
                    // 0b10xx_xxxx: UTF-8 continuation byte, skip
                    0
                } else if byte < 0b1111_0000 {
                    // 0b110x_xxxx: start of a 2-byte UTF-8 sequence for U+0080 to U+07FF
                    // 0b1110_xxxx: start of a 3-byte UTF-8 sequence for U+0800 to U+FFFF
                    1
                } else {
                    // 0b1111_0xxx: start of a 4-byte UTF-8 sequence for U+010000 to U+10FFFF
                    // This is exactly the range encoded as a surrogate pair in UTF-16
                    //
                    // 0b1111_1xxx: would fall here but never occurs in valid UTF-8
                    2
                }
            })
        })
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl FusedIterator for EncodeUtf16<'_> {}

/// The return type of [`str::escape_debug`].
#[stable(feature = "str_escape", since = "1.34.0")]
#[derive(Clone, Debug)]
pub struct EscapeDebug<'a> {
    pub(super) inner: FlatMap<Chars<'a>, char_mod::EscapeDebug, CharEscapeDebug>,
}

/// The return type of [`str::escape_default`].
#[stable(feature = "str_escape", since = "1.34.0")]
#[derive(Clone, Debug)]
pub struct EscapeDefault<'a> {
    pub(super) inner: FlatMap<Chars<'a>, char_mod::EscapeDefault, CharEscapeDefault>,
}

impl<'a> EscapeDefault<'a> {
    /// Disassembles the iterator into its internal state.
    /// Used by alloc for an optimized to_string impl.
    #[unstable(feature = "std_internals", issue = "none")]
    pub fn into_parts(
        self,
    ) -> (Option<impl Iterator<Item = char>>, Option<Chars<'a>>, Option<impl Iterator<Item = char>>)
    {
        self.inner.into_parts()
    }
}

/// The return type of [`str::escape_unicode`].
#[stable(feature = "str_escape", since = "1.34.0")]
#[derive(Clone, Debug)]
pub struct EscapeUnicode<'a> {
    pub(super) inner: FlatMap<Chars<'a>, char_mod::EscapeUnicode, CharEscapeUnicode>,
}

macro_rules! escape_types_impls {
    ($( $Name: ident ),+) => {$(
        #[stable(feature = "str_escape", since = "1.34.0")]
        impl<'a> fmt::Display for $Name<'a> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                self.clone().try_for_each(|c| f.write_char(c))
            }
        }

        #[stable(feature = "str_escape", since = "1.34.0")]
        impl<'a> Iterator for $Name<'a> {
            type Item = char;

            #[inline]
            fn next(&mut self) -> Option<char> { self.inner.next() }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>) { self.inner.size_hint() }

            #[inline]
            fn try_fold<Acc, Fold, R>(&mut self, init: Acc, fold: Fold) -> R where
                Self: Sized, Fold: FnMut(Acc, Self::Item) -> R, R: Try<Output = Acc>
            {
                self.inner.try_fold(init, fold)
            }

            #[inline]
            fn fold<Acc, Fold>(self, init: Acc, fold: Fold) -> Acc
                where Fold: FnMut(Acc, Self::Item) -> Acc,
            {
                self.inner.fold(init, fold)
            }
        }

        #[stable(feature = "str_escape", since = "1.34.0")]
        impl<'a> FusedIterator for $Name<'a> {}
    )+}
}

escape_types_impls!(EscapeDebug, EscapeDefault, EscapeUnicode);

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
pub mod verify_support {
    use super::*;
    use crate::str::pattern::SearchStep;

    #[inline(always)]
    pub(crate) const fn kani_is_cont_byte(b: u8) -> bool {
        (b as i8) < -64
    }

    #[inline(always)]
    pub const fn kani_utf8_char_width(b: u8) -> usize {
        if b < 0x80 {
            1
        } else if b >= 0xC2 && b <= 0xDF {
            2
        } else if b >= 0xE0 && b <= 0xEF {
            3
        } else if b >= 0xF0 && b <= 0xF4 {
            4
        } else {
            0
        }
    }

    #[inline(always)]
    pub(crate) unsafe fn kani_bool32_valid(ptr: *const [bool; 32]) -> bool {
        // Pure intrinsic read (zero function calls, kani#4796).
        // SAFETY: caller guarantees `ptr` is valid for reading 32 initialized bytes;
        // `[bool; 32]` has the exact size (32) and alignment (1) of `[u8; 32]`.
        let raw: [u8; 32] = unsafe { *(ptr as *const [u8; 32]) };
        let words: [u64; 4] = unsafe { crate::intrinsics::transmute_unchecked(raw) };
        ((words[0] | words[1] | words[2] | words[3]) & 0xFEFE_FEFE_FEFE_FEFE) == 0
    }

    #[inline(always)]
    const fn is_valid_utf8_2(b0: u8, b1: u8) -> bool {
        b0 >= 0xC2 && b0 <= 0xDF && kani_is_cont_byte(b1)
    }

    #[inline(always)]
    const fn is_valid_utf8_3(b0: u8, b1: u8, b2: u8) -> bool {
        let valid_b1 = (b0 == 0xE0 && b1 >= 0xA0 && b1 <= 0xBF)
            || (b0 >= 0xE1 && b0 <= 0xEC && kani_is_cont_byte(b1))
            || (b0 == 0xED && b1 >= 0x80 && b1 <= 0x9F)
            || (b0 >= 0xEE && b0 <= 0xEF && kani_is_cont_byte(b1));
        valid_b1 && kani_is_cont_byte(b2)
    }

    #[inline(always)]
    const fn is_valid_utf8_4(b0: u8, b1: u8, b2: u8, b3: u8) -> bool {
        let valid_b1 = (b0 == 0xF0 && b1 >= 0x90 && b1 <= 0xBF)
            || (b0 >= 0xF1 && b0 <= 0xF3 && kani_is_cont_byte(b1))
            || (b0 == 0xF4 && b1 >= 0x80 && b1 <= 0x8F);
        valid_b1 && kani_is_cont_byte(b2) && kani_is_cont_byte(b3)
    }

    /// Full RFC 3629 Table 3-7 check that `s` starts with a valid 1..=4 byte UTF-8
    /// scalar value (vacuously true if `s.is_empty()`).
    pub(crate) fn is_valid_first_utf8_char(s: &[u8]) -> bool {
        if s.is_empty() {
            return true;
        }
        let b0 = s[0];
        if b0 < 0x80 {
            true
        } else if b0 >= 0xC2 && b0 <= 0xDF {
            s.len() >= 2 && is_valid_utf8_2(b0, s[1])
        } else if b0 >= 0xE0 && b0 <= 0xEF {
            s.len() >= 3 && is_valid_utf8_3(b0, s[1], s[2])
        } else if b0 >= 0xF0 && b0 <= 0xF4 {
            s.len() >= 4 && is_valid_utf8_4(b0, s[1], s[2], s[3])
        } else {
            false
        }
    }

    /// Full RFC 3629 Table 3-7 check that `s` ends with a valid 1..=4 byte UTF-8
    /// scalar value (vacuously true if `s.is_empty()`).
    pub(crate) fn is_valid_last_utf8_char(s: &[u8]) -> bool {
        let len = s.len();
        if len == 0 {
            return true;
        }
        if s[len - 1] < 0x80 {
            true
        } else if len >= 2 && is_valid_utf8_2(s[len - 2], s[len - 1]) {
            true
        } else if len >= 3 && is_valid_utf8_3(s[len - 3], s[len - 2], s[len - 1]) {
            true
        } else if len >= 4 && is_valid_utf8_4(s[len - 4], s[len - 3], s[len - 2], s[len - 1]) {
            true
        } else {
            false
        }
    }

    /// Local UTF-8 boundary step property implied by valid UTF-8 (`core::str::from_utf8`)
    /// at every character boundary: `s` starts with a valid RFC 3629 UTF-8 scalar of
    /// width `w`, and either `w == s.len()` or `s[w]` is a valid UTF-8 lead byte.
    pub(crate) fn is_valid_utf8_boundary_step(s: &[u8]) -> bool {
        if s.is_empty() {
            return true;
        }
        if !is_valid_first_utf8_char(s) {
            return false;
        }
        let w = kani_utf8_char_width(s[0]);
        w == s.len() || kani_utf8_char_width(s[w]) > 0
    }

    /// Exact, stateless, assumption-free model of `slice::Iter::as_slice`
    /// (Challenge 22 Assumption 1; proved equivalent to real `slice::Iter::as_slice`
    /// in `check_iter_as_slice_refinement`). Recovers the allocation base from
    /// `iter.end_or_len` (`e`, which is never modified or havoced across `advance_by`'s
    /// loops) via `kani::mem::pointer_offset` and re-anchors `p` from that base so CBMC
    /// preserves single-object provenance after loop-contract havoc of `self.iter.ptr`
    /// (kani#4993) with zero global state.
    pub(crate) fn kani_iter_as_slice_raw<'a, T: 'a>(iter: &slice::Iter<'a, T>) -> &'a [T] {
        assert!(crate::mem::size_of::<T>() == 1, "kani_iter_as_slice_raw is for byte iterators");
        let (p, e) = iter.kani_raw_bounds_non_inv();
        let start_off = crate::kani::mem::pointer_offset(p);
        let end_off = crate::kani::mem::pointer_offset(e);
        assert!(start_off <= end_off);
        let len = end_off - start_off;
        let neg_end = (0usize).wrapping_sub(end_off) as isize;
        let base = unsafe { crate::intrinsics::arith_offset(e, neg_end) };
        let anchored_p = unsafe { crate::intrinsics::arith_offset(base, start_off as isize) };
        assert_eq!(anchored_p, p);
        // SAFETY: `anchored_p == p` lies in the same allocation as `e` with `len == e - p`
        // valid initialized bytes (`size_of::<T>() == 1`).
        unsafe { crate::slice::from_raw_parts(anchored_p, len) }
    }

    /// Thin UTF-8-aware wrapper around `kani_iter_as_slice_raw` used as the stub for
    /// `slice::Iter::as_slice` in `check_chars_advance_by_{small_n,chunked}`. Whenever
    /// the returned byte slice is non-empty and starts on a non-continuation byte (a
    /// character boundary of a valid UTF-8 `&str`), assumes the local UTF-8 boundary step
    /// properties under Challenge 22 Assumption 4 (proved implied by valid UTF-8 in
    /// `check_local_utf8_implied_by_from_utf8`): valid lead byte width `1 <= w <= len`,
    /// continuation byte at offset `1` when `w >= 2`, and end-of-slice or valid UTF-8
    /// lead byte at offset `w`.
    pub(crate) fn kani_iter_as_slice_utf8<'a, T: 'a>(iter: &slice::Iter<'a, T>) -> &'a [T] {
        let s = kani_iter_as_slice_raw(iter);
        let len = s.len();
        if len > 0 {
            let p = s.as_ptr().cast::<u8>();
            // SAFETY: `len > 0` and `size_of::<T>() == 1`.
            let b0 = unsafe { *p };
            if !kani_is_cont_byte(b0) {
                let w = kani_utf8_char_width(b0);
                kani::assume(w > 0 && w <= len);
                if w >= 2 {
                    // SAFETY: `1 < w <= len`.
                    let b1 = unsafe { *crate::intrinsics::arith_offset(p, 1) };
                    kani::assume(kani_is_cont_byte(b1));
                }
                if w < len {
                    // SAFETY: `w < len`, so `p + w` is in bounds.
                    let bw = unsafe { *crate::intrinsics::arith_offset(p, w as isize) };
                    kani::assume(kani_utf8_char_width(bw) > 0);
                }
            }
        }
        s
    }

    #[inline(always)]
    pub(crate) fn kani_chunk_loop_inv(
        bounds: (*const [u8; 32], *const [u8; 32]),
        entry_bounds: (*const [u8; 32], *const [u8; 32]),
        bytes_skipped: usize,
        remainder: usize,
        entry_rem: usize,
    ) -> bool {
        let (cp, ce) = bounds;
        let (ep, ee) = entry_bounds;
        let ep_u8 = ep as *const u8;
        let entry_bytes = crate::intrinsics::wrapping_sub(ee as usize, ep as usize);
        let expected_cp = unsafe { crate::intrinsics::arith_offset(ep_u8, bytes_skipped as isize) };
        (bytes_skipped & 31) == 0
            && bytes_skipped <= entry_bytes
            && (cp as *const u8) == expected_cp
            && ce == ee
            && remainder > 0
            && remainder <= entry_rem
            && entry_rem - remainder <= bytes_skipped
    }

    #[inline(always)]
    pub(crate) fn kani_cont_loop_inv(
        bounds: (*const u8, *const u8),
        entry_bounds: (*const u8, *const u8),
    ) -> bool {
        let (p, e) = bounds;
        let (ep, ee) = entry_bounds;
        let entry_off = crate::kani::mem::pointer_offset(ep);
        let end_off = crate::kani::mem::pointer_offset(ee);
        let off = crate::kani::mem::pointer_offset(p);
        let neg_end = crate::intrinsics::wrapping_sub(0usize, end_off) as isize;
        let base = unsafe { crate::intrinsics::arith_offset(ee, neg_end) };
        let expected_p = unsafe { crate::intrinsics::arith_offset(base, off as isize) };
        entry_off <= off && off <= end_off && p == expected_p && e == ee
    }

    /// Stateless loop invariant for `Chars::advance_by`'s single-char loop.
    ///
    /// Recovers the allocation base from `ee` (`self.iter.end_or_len`, which is never
    /// modified or havoced by any loop in `advance_by`) via `kani::mem::pointer_offset`
    /// and re-anchors `expected_p = base + pointer_offset(p)` rather than offsetting from
    /// `ep` (`self.iter.ptr`, which Loop 2 havocs when `remainder >= 32`). This preserves
    /// CBMC single-object pointer provenance for both arbitrary-length verification
    /// harnesses and ordinary safe callers (`chars().advance_by(n)` / `chars().nth(n)`
    /// for `n >= 32`) with zero global state and zero invariant stubbing.
    #[inline(always)]
    pub(crate) unsafe fn kani_char_loop_inv(
        bounds: (*const u8, *const u8),
        entry_bounds: (*const u8, *const u8),
        remainder: usize,
        entry_rem: usize,
    ) -> bool {
        let (p, e) = bounds;
        let (ep, ee) = entry_bounds;
        let entry_off = crate::kani::mem::pointer_offset(ep);
        let end_off = crate::kani::mem::pointer_offset(ee);
        let off = crate::kani::mem::pointer_offset(p);
        if !(entry_off <= off && off <= end_off && e == ee) {
            return false;
        }
        let neg_end = crate::intrinsics::wrapping_sub(0usize, end_off) as isize;
        let base = unsafe { crate::intrinsics::arith_offset(ee, neg_end) };
        let expected_p = unsafe { crate::intrinsics::arith_offset(base, off as isize) };
        let cur = crate::intrinsics::wrapping_sub(off, entry_off);
        if !(p == expected_p && remainder <= entry_rem && entry_rem - remainder <= cur) {
            return false;
        }
        off == end_off || (unsafe { *expected_p } as i8) >= -64
    }

    // Most-general sound symbolic `Pattern` / `Searcher` / `ReverseSearcher` /
    // `DoubleEndedSearcher` over-approximating every legal `pattern.rs` implementation.
    //
    // Justification (Challenge 22 Assumption 2, `doc/src/challenges/0022-str-iter.md`):
    // Challenge 22 permits assuming the safety and functional correctness of all
    // functions in `library/core/src/str/pattern.rs`. The `unsafe trait` guarantees in
    // `pattern.rs` (`Pattern::into_searcher`, `Searcher::{haystack, next, next_match}`,
    // `ReverseSearcher::{next_back, next_match_back}`) state that `haystack()` is
    // unchanged and every returned `(a, b)` satisfies `front <= a <= b <= back <= len`
    // with `haystack.is_char_boundary(a) && haystack.is_char_boundary(b)` without
    // revisiting consumed portions. Concrete stdlib searchers (`CharSearcher`,
    // `CharSliceSearcher`, `StrSearcher` `EmptyNeedle`/`ByteNeedle`) are cross-checked
    // from arbitrary reachable states in `library/core/src/str/pattern.rs` and driven
    // by unbounded harnesses in `library/alloc/src/str.rs`.
    struct SymbolicPattern;

    #[derive(Clone)]
    struct SymbolicSearcher<'a> {
        haystack: &'a str,
        front: usize,
        back: usize,
    }

    impl<'a> SymbolicSearcher<'a> {
        fn is_valid(&self) -> bool {
            self.front <= self.back
                && self.back <= self.haystack.len()
                && self.haystack.is_char_boundary(self.front)
                && self.haystack.is_char_boundary(self.back)
        }
    }

    unsafe impl Pattern for SymbolicPattern {
        type Searcher<'a> = SymbolicSearcher<'a>;

        fn into_searcher(self, haystack: &str) -> Self::Searcher<'_> {
            SymbolicSearcher { haystack, front: 0, back: haystack.len() }
        }
    }

    unsafe impl<'a> Searcher<'a> for SymbolicSearcher<'a> {
        fn haystack(&self) -> &'a str {
            self.haystack
        }

        fn next(&mut self) -> SearchStep {
            if self.front == self.back {
                if kani::any() {
                    return SearchStep::Done;
                }
                return SearchStep::Match(self.front, self.front);
            }
            let b: usize = kani::any();
            kani::assume(self.front <= b && b <= self.back);
            kani::assume(self.haystack.is_char_boundary(b));
            let a = self.front;
            self.front = b;
            if a == b || kani::any() { SearchStep::Match(a, b) } else { SearchStep::Reject(a, b) }
        }

        fn next_match(&mut self) -> Option<(usize, usize)> {
            if kani::any() {
                self.front = self.back;
                None
            } else {
                let a: usize = kani::any();
                let b: usize = kani::any();
                kani::assume(self.front <= a && a <= b && b <= self.back);
                kani::assume(self.haystack.is_char_boundary(a));
                kani::assume(self.haystack.is_char_boundary(b));
                self.front = b;
                Some((a, b))
            }
        }
    }

    unsafe impl<'a> ReverseSearcher<'a> for SymbolicSearcher<'a> {
        fn next_back(&mut self) -> SearchStep {
            if self.front == self.back {
                if kani::any() {
                    return SearchStep::Done;
                }
                return SearchStep::Match(self.back, self.back);
            }
            let a: usize = kani::any();
            kani::assume(self.front <= a && a <= self.back);
            kani::assume(self.haystack.is_char_boundary(a));
            let b = self.back;
            self.back = a;
            if a == b || kani::any() { SearchStep::Match(a, b) } else { SearchStep::Reject(a, b) }
        }

        fn next_match_back(&mut self) -> Option<(usize, usize)> {
            if kani::any() {
                self.back = self.front;
                None
            } else {
                let a: usize = kani::any();
                let b: usize = kani::any();
                kani::assume(self.front <= a && a <= b && b <= self.back);
                kani::assume(self.haystack.is_char_boundary(a));
                kani::assume(self.haystack.is_char_boundary(b));
                self.back = a;
                Some((a, b))
            }
        }
    }

    impl<'a> DoubleEndedSearcher<'a> for SymbolicSearcher<'a> {}

    /// Explicitly asserts that a returned `&str` subslice lies within `haystack`
    /// and that both endpoints are valid UTF-8 character boundaries of `haystack`.
    /// Because Kani does not automatically enforce `&str` UTF-8 validity on
    /// `get_unchecked` / `from_utf8_unchecked` outputs, this directly verifies
    /// UTF-8 validity preservation on every returned `&str`.
    pub fn assert_valid_subslice(haystack: &str, sub: &str) {
        let off = (sub.as_ptr() as usize).wrapping_sub(haystack.as_ptr() as usize);
        assert!(off <= haystack.len());
        assert!(sub.len() <= haystack.len() - off);
        assert_eq!(sub.as_ptr(), haystack.as_ptr().wrapping_add(off));
        assert!(haystack.is_char_boundary(off));
        assert!(haystack.is_char_boundary(off + sub.len()));
    }

    // Note on `SplitInternal` state space: in every unfinished reachable state of
    // `SplitInternal`, `self.start == self.matcher.front` (`start` is initialized to
    // `0 == front`, and every forward step sets `self.start = b == self.matcher.front`;
    // reverse steps only move `end`/`back`). Only once `finished == true` can
    // `start < matcher.front` occur (after `get_end`), in which case every method
    // returns `None` without inspecting `matcher`.
    fn any_split_internal(haystack: &str) -> SplitInternal<'_, SymbolicPattern> {
        let len = haystack.len();
        let start: usize = kani::any();
        let back: usize = kani::any();
        let end: usize = kani::any();
        kani::assume(start <= back && back <= end && end <= len);
        kani::assume(haystack.is_char_boundary(start));
        kani::assume(haystack.is_char_boundary(back));
        kani::assume(haystack.is_char_boundary(end));
        SplitInternal {
            start,
            end,
            matcher: SymbolicSearcher { haystack, front: start, back },
            allow_trailing_empty: kani::any(),
            finished: kani::any(),
        }
    }

    fn split_internal_inv(s: &SplitInternal<'_, SymbolicPattern>) -> bool {
        let h = s.matcher.haystack();
        (s.finished || s.start == s.matcher.front)
            && s.start <= s.matcher.front
            && s.matcher.is_valid()
            && s.matcher.back <= s.end
            && s.end <= h.len()
            && h.is_char_boundary(s.start)
            && h.is_char_boundary(s.end)
    }

    fn any_symbolic_searcher(haystack: &str) -> SymbolicSearcher<'_> {
        let len = haystack.len();
        let front: usize = kani::any();
        let back: usize = kani::any();
        kani::assume(front <= back && back <= len);
        kani::assume(haystack.is_char_boundary(front));
        kani::assume(haystack.is_char_boundary(back));
        SymbolicSearcher { haystack, front, back }
    }

    /// Inductive base-case helper: proves public `str` split/match constructors
    /// establish the invariants assumed by the inductive step helpers below.
    pub fn check_split_internal_base_case_on(haystack: &str) {
        assert!(haystack.is_char_boundary(0));
        assert!(haystack.is_char_boundary(haystack.len()));

        let sp = haystack.split(SymbolicPattern);
        assert!(split_internal_inv(&sp.0));

        let spi = haystack.split_inclusive(SymbolicPattern);
        assert!(split_internal_inv(&spi.0));

        let rsp = haystack.rsplit(SymbolicPattern);
        assert!(split_internal_inv(&rsp.0));

        let spt = haystack.split_terminator(SymbolicPattern);
        assert!(split_internal_inv(&spt.0));

        let m = haystack.matches(SymbolicPattern);
        assert!(m.0.0.is_valid());

        let mi = haystack.match_indices(SymbolicPattern);
        assert!(mi.0.0.is_valid());

        let saw = haystack.split_ascii_whitespace();
        let rem = saw.remainder().unwrap();
        assert_valid_subslice(haystack, rem);
        assert_eq!(rem.len(), haystack.len());

        // Inductive step for `SplitAsciiWhitespace`: splitting on any ASCII whitespace
        // byte (`<= 0x7F`) preserves UTF-8 character boundaries at both `idx` and `idx + 1`.
        if !haystack.is_empty() {
            let idx: usize = kani::any();
            kani::assume(idx < haystack.len());
            if haystack.as_bytes()[idx].is_ascii_whitespace() {
                assert!(haystack.is_char_boundary(idx));
                assert!(haystack.is_char_boundary(idx + 1));
            }
        }
    }

    pub fn check_split_internal_get_end_on(haystack: &str) -> Option<&str> {
        let mut split = any_split_internal(haystack);
        let was_finished = split.finished;
        let allow_trailing = split.allow_trailing_empty;
        let old_start = split.start;
        let old_end = split.end;
        let res = split.get_end();
        assert!(split.finished);
        assert!(split_internal_inv(&split));
        if !was_finished && (allow_trailing || old_end > old_start) {
            let tail = res.unwrap();
            assert_valid_subslice(haystack, tail);
            assert_eq!(tail.len(), old_end - old_start);
            assert_eq!(tail.as_ptr(), haystack.as_ptr().wrapping_add(old_start));
        } else {
            assert!(res.is_none());
        }
        res
    }

    pub fn check_split_internal_next_on(haystack: &str) -> (Option<&str>, bool) {
        let mut split = any_split_internal(haystack);
        let res = split.next();
        assert!(split_internal_inv(&split));
        if let Some(part) = res {
            assert_valid_subslice(haystack, part);
        }
        (res, split.finished)
    }

    pub fn check_split_internal_next_inclusive_on(haystack: &str) -> (Option<&str>, bool) {
        let mut split = any_split_internal(haystack);
        let res = split.next_inclusive();
        assert!(split_internal_inv(&split));
        if let Some(part) = res {
            assert_valid_subslice(haystack, part);
        }
        (res, split.finished)
    }

    // Covers the `next_match_back | SplitInternal` entry in `0022-str-iter.md`
    // (the actual `SplitInternal` method is `SplitInternal::next_back`).
    pub fn check_split_internal_next_back_on(haystack: &str) -> (Option<&str>, bool) {
        let mut split = any_split_internal(haystack);
        let res = split.next_back();
        assert!(split_internal_inv(&split));
        if let Some(part) = res {
            assert_valid_subslice(haystack, part);
        }
        (res, split.finished)
    }

    pub fn check_split_internal_next_back_inclusive_on(haystack: &str) -> (Option<&str>, bool) {
        let mut split = any_split_internal(haystack);
        let res = split.next_back_inclusive();
        assert!(split_internal_inv(&split));
        if let Some(part) = res {
            assert_valid_subslice(haystack, part);
        }
        (res, split.finished)
    }

    pub fn check_split_internal_remainder_on(haystack: &str) -> Option<&str> {
        let split = any_split_internal(haystack);
        let res = split.remainder();
        if split.finished {
            assert!(res.is_none());
        } else {
            let rem = res.unwrap();
            assert_valid_subslice(haystack, rem);
            assert_eq!(rem.len(), split.end - split.start);
            assert_eq!(rem.as_ptr(), haystack.as_ptr().wrapping_add(split.start));
        }
        res
    }

    pub fn check_match_indices_internal_next_on(haystack: &str) -> Option<(usize, &str)> {
        let mut mi = MatchIndicesInternal::<SymbolicPattern>(any_symbolic_searcher(haystack));
        let res = mi.next();
        assert!(mi.0.is_valid());
        if let Some((idx, part)) = res {
            assert_valid_subslice(haystack, part);
            assert_eq!(part.as_ptr(), haystack.as_ptr().wrapping_add(idx));
        }
        res
    }

    pub fn check_match_indices_internal_next_back_on(haystack: &str) -> Option<(usize, &str)> {
        let mut mi = MatchIndicesInternal::<SymbolicPattern>(any_symbolic_searcher(haystack));
        let res = mi.next_back();
        assert!(mi.0.is_valid());
        if let Some((idx, part)) = res {
            assert_valid_subslice(haystack, part);
            assert_eq!(part.as_ptr(), haystack.as_ptr().wrapping_add(idx));
        }
        res
    }

    pub fn check_matches_internal_next_on(haystack: &str) -> Option<&str> {
        let mut m = MatchesInternal::<SymbolicPattern>(any_symbolic_searcher(haystack));
        let res = m.next();
        assert!(m.0.is_valid());
        if let Some(part) = res {
            assert_valid_subslice(haystack, part);
        }
        res
    }

    pub fn check_matches_internal_next_back_on(haystack: &str) -> Option<&str> {
        let mut m = MatchesInternal::<SymbolicPattern>(any_symbolic_searcher(haystack));
        let res = m.next_back();
        assert!(m.0.is_valid());
        if let Some(part) = res {
            assert_valid_subslice(haystack, part);
        }
        res
    }

    /// Constructs a `Bytes` iterator directly over an arbitrary byte subslice
    /// (including slices starting/ending mid-multibyte UTF-8 character) in O(1),
    /// matching any reachable state of `str::bytes()` after arbitrary `next`/`next_back`.
    pub fn bytes_from_subslice<'a>(slice: &'a [u8]) -> Bytes<'a> {
        Bytes(slice.iter().copied())
    }

    pub fn check_split_ascii_whitespace_remainder_on(haystack: &str) -> Option<&str> {
        let mut iter = haystack.split_ascii_whitespace();
        let lo: usize = kani::any();
        let hi: usize = kani::any();
        kani::assume(lo <= hi && hi <= haystack.len());
        kani::assume(haystack.is_char_boundary(lo));
        kani::assume(haystack.is_char_boundary(hi));
        iter.inner.iter.iter.v = &haystack.as_bytes()[lo..hi];
        iter.inner.iter.iter.finished = kani::any();
        let res = iter.remainder();
        if iter.inner.iter.iter.finished {
            assert!(res.is_none());
        } else {
            let rem = res.unwrap();
            assert_valid_subslice(haystack, rem);
            assert_eq!(rem.len(), hi - lo);
            assert_eq!(rem.as_ptr(), haystack.as_ptr().wrapping_add(lo));
        }
        res
    }

    const CBMC_MAX_ALLOCATION_BYTES: usize = (1usize << 51) - 1;

    /// Shared unbounded verification body for `Chars::advance_by(n)` across
    /// `0..=CBMC_MAX_ALLOCATION_BYTES` (`(1 << 51) - 1` bytes). Called by the
    /// exhaustive partition `check_chars_advance_by_small_n` (`n < 32`) and
    /// `check_chars_advance_by_chunked` (`n >= 32`), whose union covers all
    /// `n: usize` (`0..=usize::MAX`) without merging the `if remainder >= 32`
    /// diamond before Loop 3.
    fn check_chars_advance_by_impl(n: usize) -> (Result<(), NonZero<usize>>, usize) {
        unsafe extern "C" {
            fn malloc(size: usize) -> *mut u8;
            fn __CPROVER_havoc_slice(ptr: *mut crate::ffi::c_void, len: usize);
        }

        let len: usize = kani::any();
        kani::assume(len <= CBMC_MAX_ALLOCATION_BYTES);
        // Allocate a single CBMC object for all `0..=CBMC_MAX_ALLOCATION_BYTES`.
        // SAFETY: `len <= (1 << 51) - 1 < isize::MAX`.
        let ptr = unsafe { malloc(len) };
        kani::assume(!ptr.is_null());
        unsafe {
            crate::ptr::write_bytes(ptr, 0u8, len);
            if len > 0 {
                __CPROVER_havoc_slice(ptr.cast(), len);
            }
        }
        // SAFETY: `ptr` is valid for `len` initialized bytes.
        let slice = unsafe { crate::slice::from_raw_parts(ptr, len) };
        // Challenge 22 Assumption 4: enforce full RFC 3629 UTF-8 validity at both
        // endpoints of the input slice (rejecting invalid sequences such as `[0x61, 0xFF]`,
        // overlong encodings, surrogates, and truncated trailing characters); interior
        // character boundaries inspected during stepping are constrained identically by
        // `kani_iter_as_slice_utf8`. Construct `Chars` directly over `slice.iter()` to
        // avoid calling `from_utf8_unchecked` in harness setup.
        kani::assume(is_valid_utf8_boundary_step(slice));
        kani::assume(is_valid_last_utf8_char(slice));
        let mut chars = Chars { iter: slice.iter() };
        let res = chars.advance_by(n);
        let tail = kani_iter_as_slice_raw(&chars.iter);
        assert!(tail.len() <= len);
        let consumed = len - tail.len();
        assert_eq!(tail.as_ptr(), slice.as_ptr().wrapping_add(consumed));
        // On a valid UTF-8 slice (Challenge 22 Assumption 4), a position is a UTF-8
        // character boundary iff it is at the end or not a continuation byte (`0x80..=0xBF`),
        // matching `u8::is_utf8_char_boundary`. Read directly via assumption-free
        // `kani_iter_as_slice_raw` so no `kani::assume` executes in this post-check.
        assert!(tail.is_empty() || !kani_is_cont_byte(tail[0]));
        match res {
            Ok(()) => {
                assert!(n <= consumed);
            }
            Err(rem) => {
                assert!(tail.is_empty());
                assert!(rem.get() <= n);
                assert!(n - rem.get() <= len);
            }
        }
        (res, len)
    }

    /// Unbounded verification of `Chars::advance_by(n)` for all `n < 32` across
    /// `0..=CBMC_MAX_ALLOCATION_BYTES` (exact shipped loop invariant, zero globals).
    #[kani::proof]
    #[kani::stub(
        crate::slice::Iter::as_slice,
        crate::str::iter::verify_support::kani_iter_as_slice_utf8
    )]
    #[kani::stub(
        crate::str::validations::utf8_char_width,
        crate::str::iter::verify_support::kani_utf8_char_width
    )]
    fn check_chars_advance_by_small_n() {
        let n: usize = kani::any();
        kani::assume(n < 32);
        let (res, len) = check_chars_advance_by_impl(n);
        kani::cover(res.is_ok() && len > 4096, "advance_by Ok n < 32 len > 4096");
        kani::cover(res.is_err() && len > 0, "advance_by Err n < 32 non-empty");
        kani::cover(
            res.is_ok() && len == CBMC_MAX_ALLOCATION_BYTES,
            "advance_by Ok n < 32 at max len",
        );
        kani::cover(len == 0 && n == 0 && res.is_ok(), "advance_by empty n == 0");
        kani::cover(len == 0 && n > 0 && res.is_err(), "advance_by empty 0 < n < 32");
    }

    /// Unbounded verification of `Chars::advance_by(n)` for all `n >= 32` across
    /// `0..=CBMC_MAX_ALLOCATION_BYTES` through all four loops (exact shipped loop
    /// invariants, zero invariant stubbing, zero globals). Together with
    /// `check_chars_advance_by_small_n` (`n < 32`), exhaustively covers all `n: usize`.
    #[kani::proof]
    #[kani::stub(
        crate::slice::Iter::as_slice,
        crate::str::iter::verify_support::kani_iter_as_slice_utf8
    )]
    #[kani::stub(
        crate::array::iter::iter_inner::PolymorphicIter::fold,
        crate::array::iter::iter_inner::PolymorphicIter::kani_fold_arity32
    )]
    #[kani::stub(
        crate::str::validations::utf8_char_width,
        crate::str::iter::verify_support::kani_utf8_char_width
    )]
    fn check_chars_advance_by_chunked() {
        let n: usize = kani::any();
        kani::assume(n >= 32);
        let (res, len) = check_chars_advance_by_impl(n);
        kani::cover(res.is_ok() && n > 64 && len > 4096, "advance_by Ok n > 64 len > 4096");
        kani::cover(res.is_err() && n > 64 && len > 4096, "advance_by Err n > 64 len > 4096");
        kani::cover(
            res.is_ok() && len == CBMC_MAX_ALLOCATION_BYTES,
            "advance_by Ok n >= 32 at max len",
        );
        kani::cover(len == 0 && res.is_err(), "advance_by empty n >= 32");
    }

    /// Unbounded refinement harness proving `kani_iter_as_slice_raw` agrees identically
    /// with real `slice::Iter::as_slice` across arbitrary byte slices up to
    /// `CBMC_MAX_ALLOCATION_BYTES` and arbitrary subslices `0 <= start <= end <= len`.
    #[kani::proof]
    fn check_iter_as_slice_refinement() {
        unsafe extern "C" {
            fn malloc(size: usize) -> *mut u8;
            fn __CPROVER_havoc_slice(ptr: *mut crate::ffi::c_void, len: usize);
        }

        let len: usize = kani::any();
        kani::assume(len <= CBMC_MAX_ALLOCATION_BYTES);
        let ptr = unsafe { malloc(len) };
        kani::assume(!ptr.is_null());
        unsafe {
            crate::ptr::write_bytes(ptr, 0u8, len);
            if len > 0 {
                __CPROVER_havoc_slice(ptr.cast(), len);
            }
        }
        let full = unsafe { crate::slice::from_raw_parts(ptr, len) };
        let start: usize = kani::any();
        let end: usize = kani::any();
        kani::assume(start <= end && end <= len);
        let iter = full[start..end].iter();

        let real = iter.as_slice();
        let model = kani_iter_as_slice_raw(&iter);
        assert_eq!(model.as_ptr(), real.as_ptr());
        assert_eq!(model.len(), real.len());
        if !real.is_empty() {
            let idx: usize = kani::any();
            kani::assume(idx < real.len());
            assert_eq!(model[idx], real[idx]);
        }
        kani::cover(len == 0, "iter_as_slice empty buffer");
        kani::cover(start == end && len > 0, "iter_as_slice empty subslice");
        kani::cover(
            start > 0 && end < len && start < end && len > 4096,
            "iter_as_slice interior subslice len > 4096",
        );
        kani::cover(
            len == CBMC_MAX_ALLOCATION_BYTES && start < end,
            "iter_as_slice at max allocation bytes",
        );
    }

    /// Exhaustive bounded cross-check (0..=2 arbitrary Unicode scalar values, 0..=8
    /// UTF-8 bytes, zero `#[kani::unwind]`, loop-free) proving that every valid UTF-8
    /// string built via `char::encode_utf8` satisfies `is_valid_first_utf8_char`,
    /// `is_valid_last_utf8_char`, and `is_valid_utf8_boundary_step` at every character
    /// boundary (and that `!kani_is_cont_byte` matches `str::is_char_boundary`), while
    /// invalid sequences such as `[0x61, 0xFF]`, surrogates, and overlong encodings are
    /// rejected. (Constructed via `char::encode_utf8` rather than `str::from_utf8` because
    /// upstream `run_utf8_validation` carries a loop invariant under `-Z loop-contracts`.)
    #[kani::proof]
    fn check_local_utf8_implied_by_from_utf8() {
        let mut buf = [0u8; 8];
        let mut len = 0usize;
        let num_chars: usize = kani::any();
        kani::assume(num_chars <= 2);
        if num_chars >= 1 {
            let c1: char = kani::any();
            let mut enc = [0u8; 4];
            let b1 = c1.encode_utf8(&mut enc).as_bytes();
            let w1 = b1.len();
            buf[0] = b1[0];
            if w1 > 1 {
                buf[1] = b1[1];
            }
            if w1 > 2 {
                buf[2] = b1[2];
            }
            if w1 > 3 {
                buf[3] = b1[3];
            }
            len = w1;
            if num_chars == 2 {
                let c2: char = kani::any();
                let mut enc2 = [0u8; 4];
                let b2 = c2.encode_utf8(&mut enc2).as_bytes();
                let w2 = b2.len();
                buf[len] = b2[0];
                if w2 > 1 {
                    buf[len + 1] = b2[1];
                }
                if w2 > 2 {
                    buf[len + 2] = b2[2];
                }
                if w2 > 3 {
                    buf[len + 3] = b2[3];
                }
                len += w2;
            }
        }
        let slice = &buf[..len];
        // SAFETY: `slice` is a concatenation of `char::encode_utf8` outputs.
        let s = unsafe { crate::str::from_utf8_unchecked(slice) };
        assert!(is_valid_first_utf8_char(slice));
        assert!(is_valid_last_utf8_char(slice));
        assert!(is_valid_utf8_boundary_step(slice));
        let pos: usize = kani::any();
        kani::assume(pos <= len);
        let is_bnd = pos == len || !kani_is_cont_byte(slice[pos]);
        assert_eq!(s.is_char_boundary(pos), is_bnd);
        if is_bnd {
            assert!(is_valid_utf8_boundary_step(&slice[pos..]));
        }
        assert!(!is_valid_utf8_boundary_step(&[0x61, 0xFF]));
        assert!(!is_valid_last_utf8_char(&[0x61, 0xFF]));
        assert!(!is_valid_first_utf8_char(&[0xED, 0xA0, 0x80]));
        assert!(!is_valid_first_utf8_char(&[0xE0, 0x80, 0x80]));
        assert!(!is_valid_last_utf8_char(&[0x61, 0xC2]));
        assert!(!is_valid_utf8_boundary_step(&[0x61, 0x80]));
        kani::cover(len == 0, "valid utf8 empty");
        kani::cover(len == 4 && num_chars == 1, "valid 4-byte utf8 scalar");
        kani::cover(len == 8 && pos == 4 && is_bnd, "valid 8-byte utf8 interior boundary");
        kani::cover(
            len >= 4 && pos > 0 && pos < len && !is_bnd,
            "valid utf8 interior continuation byte",
        );
    }

    /// Exhaustive refinement harness proving `kani_utf8_char_width` equals
    /// `validations::utf8_char_width` for every possible `u8` (`0..=255`).
    #[kani::proof]
    fn check_utf8_char_width_refinement() {
        let b: u8 = kani::any();
        let real = crate::str::validations::utf8_char_width(b);
        let stub = kani_utf8_char_width(b);
        assert_eq!(real, stub);
        kani::cover(stub == 0, "utf8_char_width 0");
        kani::cover(stub == 1, "utf8_char_width 1");
        kani::cover(stub == 2, "utf8_char_width 2");
        kani::cover(stub == 3, "utf8_char_width 3");
        kani::cover(stub == 4, "utf8_char_width 4");
    }

    /// Ordinary safe-caller regression harness (zero stubs, zero globals):
    /// verifies `"abc".chars().advance_by(1)` safety cleanly under `-Z loop-contracts`
    /// without initializing any harness globals or stubs.
    #[kani::proof]
    fn check_chars_advance_by_client_ascii() {
        let mut chars = "abc".chars();
        let res = chars.advance_by(1);
        if res.is_err() {
            assert!(chars.as_str().is_empty());
        }
        kani::cover(res.is_ok(), "ordinary ascii advance_by(1) Ok");
    }

    /// Ordinary safe-caller regression harness (zero stubs, zero globals):
    /// verifies `"a\u{e9}b".chars().advance_by(1)` safety cleanly under `-Z loop-contracts`
    /// without initializing any harness globals or stubs.
    #[kani::proof]
    fn check_chars_advance_by_client_utf8() {
        let mut chars = "a\u{e9}b".chars();
        let res = chars.advance_by(1);
        if res.is_err() {
            assert!(chars.as_str().is_empty());
        }
        kani::cover(res.is_ok(), "ordinary utf8 advance_by(1) Ok");
    }

    /// Ordinary safe-caller regression harness (zero `as_slice` stub, zero invariant stub,
    /// zero globals; only `PolymorphicIter::fold -> kani_fold_arity32` to prevent CBMC's
    /// automatic Loop 1 assigns inference from aliasing `IndexRange::start` onto the
    /// uninitialized `chunk` temporary): verifies `"a\u{e9}b".chars().advance_by(n)` across
    /// arbitrary `n >= 32`.
    #[kani::proof]
    #[kani::stub(
        crate::array::iter::iter_inner::PolymorphicIter::fold,
        crate::array::iter::iter_inner::PolymorphicIter::kani_fold_arity32
    )]
    fn check_chars_advance_by_client_short_n_ge_32() {
        let s = "a\u{e9}b";
        let n: usize = kani::any();
        kani::assume(n >= 32);
        let mut chars = s.chars();
        let res = chars.advance_by(n);
        assert!(res.is_err());
        assert!(chars.as_str().is_empty());
        kani::cover(n == 32, "ordinary short utf8 advance_by(32)");
        kani::cover(n > 64, "ordinary short utf8 advance_by(>64)");
    }

    /// Ordinary safe-caller regression harness (zero `as_slice` stub, zero invariant stub,
    /// zero globals; only `PolymorphicIter::fold -> kani_fold_arity32`): verifies
    /// `"a\u{e9}b".chars().nth(n)` across arbitrary `n >= 32`.
    #[kani::proof]
    #[kani::stub(
        crate::array::iter::iter_inner::PolymorphicIter::fold,
        crate::array::iter::iter_inner::PolymorphicIter::kani_fold_arity32
    )]
    fn check_chars_nth_client_short_n_ge_32() {
        let n: usize = kani::any();
        kani::assume(n >= 32);
        let ch = "a\u{e9}b".chars().nth(n);
        assert!(ch.is_none());
        kani::cover(n == 32, "ordinary short utf8 nth(32)");
        kani::cover(n > 64, "ordinary short utf8 nth(>64)");
    }

    /// Ordinary safe-caller regression harness (zero invariant stub, zero globals,
    /// zero UTF-8 assumptions; uses only the stateless refinement-verified
    /// `kani_iter_as_slice_raw` and `kani_fold_arity32` helpers): verifies
    /// `chars().advance_by(n)` on a 44-byte, 36-char multi-byte UTF-8 string across
    /// arbitrary `n >= 32` through all four loops of `Chars::advance_by`, and decodes
    /// the next `char` from the resulting tail to confirm valid UTF-8 boundary alignment
    /// (both `Ok -> 'a'` at `n = 32, 34`, `Ok -> '\u{e9}'` at `n = 33, 35`, and `Err`
    /// at `n >= 37` are genuinely reachable in concrete Rust execution).
    #[kani::proof]
    #[kani::stub(
        crate::slice::Iter::as_slice,
        crate::str::iter::verify_support::kani_iter_as_slice_raw
    )]
    #[kani::stub(
        crate::array::iter::iter_inner::PolymorphicIter::fold,
        crate::array::iter::iter_inner::PolymorphicIter::kani_fold_arity32
    )]
    fn check_chars_advance_by_client_chunked_n_ge_32() {
        let s = "a\u{e9}a\u{e9}a\u{e9}a\u{e9}a\u{e9}a\u{e9}aaaaaaaaaaaaaaaaaaaaa\u{e9}a\u{e9}";
        let n: usize = kani::any();
        kani::assume(n >= 32);
        let mut chars = s.chars();
        let res = chars.advance_by(n);
        let tail = chars.as_str();
        assert!(tail.len() <= s.len());
        let next_ch = if res.is_ok() {
            let ch = tail.chars().next();
            if let Some(c) = ch {
                assert!(c == 'a' || c == '\u{e9}');
            }
            ch
        } else {
            assert!(tail.is_empty());
            None
        };
        kani::cover(
            res.is_ok() && next_ch == Some('a'),
            "chunked utf8 advance_by(n>=32) Ok -> 'a'",
        );
        kani::cover(
            res.is_ok() && next_ch == Some('\u{e9}'),
            "chunked utf8 advance_by(n>=32) Ok -> '\u{e9}'",
        );
        kani::cover(res.is_err(), "chunked utf8 advance_by(n>=32) Err");
    }

    /// Exhaustive full-range (`0..32`) refinement proof for `PolymorphicIter::kani_fold_arity32`,
    /// scoped under `str::iter::verify_support` so it does not match ESBMC's `^array::` selector.
    #[kani::proof]
    fn check_kani_fold_arity32_full_refinement() {
        crate::array::IntoIter::<(), 0>::kani_check_fold_arity32_full_refinement();
    }

    /// Exhaustive subrange (`0 <= start <= end <= 32`) refinement proof for
    /// `PolymorphicIter::kani_fold_arity32` with dead slots left `MaybeUninit::uninit()`,
    /// scoped under `str::iter::verify_support` so it does not match ESBMC's `^array::` selector.
    #[kani::proof]
    fn check_kani_fold_arity32_subrange_refinement() {
        crate::array::IntoIter::<(), 0>::kani_check_fold_arity32_subrange_refinement();
    }

    /// Exhaustive soundness harness proving `kani_bool32_valid` matches
    /// `kani::mem::can_dereference::<[bool; 32]>` and exact per-byte `b <= 1`
    /// across all `2^256` 32-byte bit patterns.
    #[kani::proof]
    fn check_bool32_valid_refinement() {
        let raw: [u8; 32] = kani::any();
        let ptr = (&raw as *const [u8; 32]).cast::<[bool; 32]>();
        // SAFETY: `raw` is a valid initialized 32-byte array on the stack.
        let swar = unsafe { kani_bool32_valid(ptr) };
        let mem_valid = kani::mem::can_dereference(ptr);
        assert_eq!(swar, mem_valid);
        let idx: usize = kani::any();
        kani::assume(idx < 32);
        if swar {
            assert!(raw[idx] <= 1);
        } else {
            let mut any_invalid = false;
            let mut k = 0usize;
            while k < 32 {
                if raw[k] > 1 {
                    any_invalid = true;
                }
                k += 1;
            }
            assert!(any_invalid);
        }
        kani::cover(swar, "bool32_valid true");
        kani::cover(!swar && raw[0] > 1, "bool32_valid invalid byte 0");
        kani::cover(!swar && raw[15] > 1, "bool32_valid invalid byte 15");
        kani::cover(!swar && raw[31] > 1, "bool32_valid invalid byte 31");
    }
}
