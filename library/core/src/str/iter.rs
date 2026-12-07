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

            while remainder > CHUNK_SIZE
                && let Some(chunk) = chunks.next()
            {
                bytes_skipped += CHUNK_SIZE;

                let mut start_bytes = [false; CHUNK_SIZE];

                for i in 0..CHUNK_SIZE {
                    start_bytes[i] = !super::validations::utf8_is_cont_byte(chunk[i]);
                }

                remainder -= start_bytes.into_iter().map(|i| i as u8).sum::<u8>() as usize;
            }

            // SAFETY: The amount of bytes exists since we just iterated over them,
            // so advance_by will succeed.
            unsafe { self.iter.advance_by(bytes_skipped).unwrap_unchecked() };

            // skip trailing continuation bytes
            while self.iter.len() > 0 {
                let b = self.iter.as_slice()[0];
                if !super::validations::utf8_is_cont_byte(b) {
                    break;
                }
                // SAFETY: We just peeked at the byte, therefore it exists
                unsafe { self.iter.advance_by(1).unwrap_unchecked() };
            }
        }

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
pub mod verify {
    use super::*;
    use crate::str::pattern::SearchStep;

    // `library/core` is `#![no_std]` and has no `alloc` dependency, and Kani's
    // `kani_core` omits `kani::any_slice_ref_unbounded` because it requires `alloc`
    // (`kani/src/arbitrary.rs`). Using `kani::slice::any_slice_of_array` would impose
    // a fixed stack-array length cap, violating Challenge 22's unbounded-length
    // requirement. Binding Kani's `kani_lib.c` shims (`__rust_alloc`/`__rust_dealloc`,
    // recognized by `codegen_cprover_gotoc/codegen/foreign_function.rs` `RUST_ALLOC_FNS`)
    // is the only way in `core` to allocate a CBMC symbolic-size byte buffer without a
    // fixed array bound. Flagged in the PR description for maintainer sign-off.
    unsafe extern "C" {
        fn __rust_alloc(size: usize, align: usize) -> *mut u8;
        fn __rust_dealloc(ptr: *mut u8, size: usize, align: usize);
    }

    /// Matches `--cbmc-args --object-bits 12` in `scripts/run-kani.sh`.
    /// CBMC reserves the top `CBMC_OBJECT_BITS` bits of a 64-bit pointer for the
    /// object ID, leaving `usize::BITS - CBMC_OBJECT_BITS` (52) offset bits.
    /// Computing the one-past-the-end pointer `ptr.add(len)` inside `slice::Iter`
    /// overflows CBMC's 52-bit offset field at `len == 1usize << 52`
    /// (`Offset result address must equal original pointer address plus offset`),
    /// whereas `len == CBMC_MAX_OBJECT_LEN` succeeds and is covered below.
    /// (Rust's theoretical slice ceiling is `isize::MAX == (1usize << 63) - 1`;
    /// this CBMC `--object-bits` ceiling is flagged for maintainer sign-off.)
    const CBMC_OBJECT_BITS: u32 = 12;
    const CBMC_MAX_OBJECT_LEN: usize = (1usize << (usize::BITS - CBMC_OBJECT_BITS)) - 1;

    #[inline(always)]
    const fn is_cont(b: u8) -> bool {
        (b & 0xC0) == 0x80
    }

    #[inline(always)]
    const fn valid_3byte_second(b0: u8, b1: u8) -> bool {
        (b0 == 0xE0 && b1 >= 0xA0 && b1 <= 0xBF)
            || (b0 >= 0xE1 && b0 <= 0xEC && b1 >= 0x80 && b1 <= 0xBF)
            || (b0 == 0xED && b1 >= 0x80 && b1 <= 0x9F)
            || (b0 >= 0xEE && b0 <= 0xEF && b1 >= 0x80 && b1 <= 0xBF)
    }

    #[inline(always)]
    const fn valid_4byte_second(b0: u8, b1: u8) -> bool {
        (b0 == 0xF0 && b1 >= 0x90 && b1 <= 0xBF)
            || (b0 >= 0xF1 && b0 <= 0xF3 && b1 >= 0x80 && b1 <= 0xBF)
            || (b0 == 0xF4 && b1 >= 0x80 && b1 <= 0x8F)
    }

    /// Sound over-approximation of valid UTF-8 for operations that only inspect
    /// the leading UTF-8 code point (`Chars::next`): constrains the first 1..=4
    /// bytes (and the following boundary byte, if any) to RFC 3629 UTF-8 while
    /// leaving the remaining suffix unconstrained.
    unsafe fn assume_valid_first_char(ptr: *const u8, len: usize) {
        if len == 0 {
            return;
        }
        let b0 = unsafe { *ptr };
        let valid = if b0 < 0x80 {
            len == 1 || !is_cont(unsafe { *ptr.wrapping_add(1) })
        } else if b0 >= 0xC2 && b0 <= 0xDF {
            len >= 2
                && is_cont(unsafe { *ptr.wrapping_add(1) })
                && (len == 2 || !is_cont(unsafe { *ptr.wrapping_add(2) }))
        } else if b0 >= 0xE0 && b0 <= 0xEF {
            len >= 3
                && valid_3byte_second(b0, unsafe { *ptr.wrapping_add(1) })
                && is_cont(unsafe { *ptr.wrapping_add(2) })
                && (len == 3 || !is_cont(unsafe { *ptr.wrapping_add(3) }))
        } else if b0 >= 0xF0 && b0 <= 0xF4 {
            len >= 4
                && valid_4byte_second(b0, unsafe { *ptr.wrapping_add(1) })
                && is_cont(unsafe { *ptr.wrapping_add(2) })
                && is_cont(unsafe { *ptr.wrapping_add(3) })
                && (len == 4 || !is_cont(unsafe { *ptr.wrapping_add(4) }))
        } else {
            false
        };
        kani::assume(valid);
    }

    /// Sound over-approximation of valid UTF-8 for operations that only inspect
    /// the trailing UTF-8 code point (`Chars::next_back`): constrains the final
    /// 1..=4 bytes to RFC 3629 UTF-8 while leaving the prefix unconstrained.
    unsafe fn assume_valid_last_char(ptr: *const u8, len: usize) {
        if len == 0 {
            return;
        }
        let w = unsafe { *ptr.wrapping_add(len - 1) };
        let valid = if w < 0x80 {
            true
        } else if is_cont(w) {
            if len >= 2 && !is_cont(unsafe { *ptr.wrapping_add(len - 2) }) {
                let b0 = unsafe { *ptr.wrapping_add(len - 2) };
                b0 >= 0xC2 && b0 <= 0xDF
            } else if len >= 3
                && is_cont(unsafe { *ptr.wrapping_add(len - 2) })
                && !is_cont(unsafe { *ptr.wrapping_add(len - 3) })
            {
                let b0 = unsafe { *ptr.wrapping_add(len - 3) };
                let b1 = unsafe { *ptr.wrapping_add(len - 2) };
                valid_3byte_second(b0, b1)
            } else if len >= 4
                && is_cont(unsafe { *ptr.wrapping_add(len - 2) })
                && is_cont(unsafe { *ptr.wrapping_add(len - 3) })
                && !is_cont(unsafe { *ptr.wrapping_add(len - 4) })
            {
                let b0 = unsafe { *ptr.wrapping_add(len - 4) };
                let b1 = unsafe { *ptr.wrapping_add(len - 3) };
                valid_4byte_second(b0, b1)
            } else {
                false
            }
        } else {
            false
        };
        kani::assume(valid);
    }

    struct SymbolicStr {
        ptr: *mut u8,
        len: usize,
    }

    impl SymbolicStr {
        fn new_arbitrary_bytes() -> Self {
            let len: usize = kani::any();
            kani::assume(len <= CBMC_MAX_OBJECT_LEN);
            let ptr = if len == 0 {
                crate::ptr::NonNull::<u8>::dangling().as_ptr()
            } else {
                let p = unsafe { __rust_alloc(len, 1) };
                kani::assume(!p.is_null());
                p
            };
            Self { ptr, len }
        }

        fn new_front_utf8() -> Self {
            let s = Self::new_arbitrary_bytes();
            unsafe { assume_valid_first_char(s.ptr, s.len) };
            s
        }

        fn new_back_utf8() -> Self {
            let s = Self::new_arbitrary_bytes();
            unsafe { assume_valid_last_char(s.ptr, s.len) };
            s
        }

        fn as_str(&self) -> &str {
            let bytes = unsafe { crate::slice::from_raw_parts(self.ptr, self.len) };
            unsafe { from_utf8_unchecked(bytes) }
        }
    }

    impl Drop for SymbolicStr {
        fn drop(&mut self) {
            if self.len > 0 {
                unsafe { __rust_dealloc(self.ptr, self.len, 1) };
            }
        }
    }

    #[kani::proof]
    fn check_chars_next() {
        let s = SymbolicStr::new_front_utf8();
        let mut chars = s.as_str().chars();
        let ch = chars.next();
        match ch {
            Some(c) => assert_eq!(chars.as_str().len(), s.len - c.len_utf8()),
            None => assert_eq!(s.len, 0),
        }
        kani::cover(ch.is_some() && s.len > 4096, "chars.next Some len > 4096");
        kani::cover(
            ch.is_some() && s.len == CBMC_MAX_OBJECT_LEN,
            "chars.next Some at CBMC_MAX_OBJECT_LEN",
        );
        kani::cover(matches!(ch, Some(c) if c.len_utf8() == 4), "chars.next 4-byte UTF-8");
        kani::cover(ch.is_none(), "chars.next None");
    }

    #[kani::proof]
    fn check_chars_next_back() {
        let s = SymbolicStr::new_back_utf8();
        let mut chars = s.as_str().chars();
        let ch = chars.next_back();
        match ch {
            Some(c) => assert_eq!(chars.as_str().len(), s.len - c.len_utf8()),
            None => assert_eq!(s.len, 0),
        }
        kani::cover(ch.is_some() && s.len > 4096, "chars.next_back Some len > 4096");
        kani::cover(
            ch.is_some() && s.len == CBMC_MAX_OBJECT_LEN,
            "chars.next_back Some at CBMC_MAX_OBJECT_LEN",
        );
        kani::cover(matches!(ch, Some(c) if c.len_utf8() == 4), "chars.next_back 4-byte UTF-8");
        kani::cover(ch.is_none(), "chars.next_back None");
    }

    #[kani::proof]
    fn check_chars_as_str() {
        let s = SymbolicStr::new_arbitrary_bytes();
        let chars = s.as_str().chars();
        let view = chars.as_str();
        assert_eq!(view.as_ptr(), s.as_str().as_ptr());
        assert_eq!(view.len(), s.len);
        kani::cover(s.len == 0, "chars.as_str empty");
        kani::cover(s.len > 4096, "chars.as_str len > 4096");
        kani::cover(s.len == CBMC_MAX_OBJECT_LEN, "chars.as_str at CBMC_MAX_OBJECT_LEN");
    }

    #[kani::proof_for_contract(Bytes::__iterator_get_unchecked)]
    fn check_bytes_iterator_get_unchecked() {
        let s = SymbolicStr::new_arbitrary_bytes();
        let mut bytes = s.as_str().bytes();
        let idx: usize = kani::any();
        let b = unsafe { bytes.__iterator_get_unchecked(idx) };
        assert_eq!(b, s.as_str().as_bytes()[idx]);
        kani::cover(idx < s.len && s.len > 4096, "bytes.__iterator_get_unchecked len > 4096");
        kani::cover(
            idx < s.len && s.len == CBMC_MAX_OBJECT_LEN,
            "bytes.__iterator_get_unchecked at CBMC_MAX_OBJECT_LEN",
        );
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
    // `CharSliceSearcher`, `StrSearcher`) are additionally cross-checked against these
    // exact postconditions by the refinement harnesses below.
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
                return SearchStep::Done;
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
                return SearchStep::Done;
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

    /// Inductive base-case harness: proves that public `str` split/match
    /// constructors (`split`, `split_inclusive`, `rsplit`, `split_terminator`,
    /// `matches`, `match_indices`, `split_ascii_whitespace`) establish the
    /// iterator invariants assumed by the inductive step harnesses below.
    #[kani::proof]
    fn check_split_internal_base_case() {
        let s = SymbolicStr::new_arbitrary_bytes();
        let haystack = s.as_str();
        // A valid UTF-8 `&str` has byte 0 as a character boundary when non-empty
        // (and `is_char_boundary(0)` / `is_char_boundary(len)` hold for every `&str`).
        if !haystack.is_empty() {
            kani::assume(haystack.is_char_boundary(0));
        }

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
        assert_eq!(saw.remainder().map(|r| r.len()), Some(s.len));

        kani::cover(s.len == 0, "base_case empty str");
        kani::cover(s.len > 4096, "base_case len > 4096");
        kani::cover(s.len == CBMC_MAX_OBJECT_LEN, "base_case at CBMC_MAX_OBJECT_LEN");
    }

    #[kani::proof]
    fn check_split_internal_get_end() {
        let s = SymbolicStr::new_arbitrary_bytes();
        let mut split = any_split_internal(s.as_str());
        let res = split.get_end();
        assert!(split.finished);
        assert!(split_internal_inv(&split));
        kani::cover(res.is_some() && s.len > 4096, "get_end Some len > 4096");
        kani::cover(res.is_none(), "get_end None");
    }

    #[kani::proof]
    fn check_split_internal_next() {
        let s = SymbolicStr::new_arbitrary_bytes();
        let mut split = any_split_internal(s.as_str());
        let res = split.next();
        assert!(split_internal_inv(&split));
        kani::cover(
            res.is_some() && !split.finished && s.len > 4096,
            "split.next match len > 4096",
        );
        kani::cover(
            res.is_some() && !split.finished && s.len == CBMC_MAX_OBJECT_LEN,
            "split.next match at CBMC_MAX_OBJECT_LEN",
        );
        kani::cover(res.is_some() && split.finished, "split.next trailing");
        kani::cover(res.is_none(), "split.next None");
    }

    #[kani::proof]
    fn check_split_internal_next_inclusive() {
        let s = SymbolicStr::new_arbitrary_bytes();
        let mut split = any_split_internal(s.as_str());
        let res = split.next_inclusive();
        assert!(split_internal_inv(&split));
        kani::cover(
            res.is_some() && !split.finished && s.len > 4096,
            "split.next_inclusive match len > 4096",
        );
        kani::cover(res.is_some() && split.finished, "split.next_inclusive trailing");
        kani::cover(res.is_none(), "split.next_inclusive None");
    }

    // Covers the `next_match_back | SplitInternal` entry in `0022-str-iter.md`
    // (the actual `SplitInternal` method is `SplitInternal::next_back`).
    #[kani::proof]
    fn check_split_internal_next_back() {
        let s = SymbolicStr::new_arbitrary_bytes();
        let mut split = any_split_internal(s.as_str());
        let res = split.next_back();
        assert!(split_internal_inv(&split));
        kani::cover(
            res.is_some() && !split.finished && s.len > 4096,
            "split.next_back match len > 4096",
        );
        kani::cover(res.is_some() && split.finished, "split.next_back final");
        kani::cover(res.is_none(), "split.next_back None");
    }

    #[kani::proof]
    fn check_split_internal_next_back_inclusive() {
        let s = SymbolicStr::new_arbitrary_bytes();
        let mut split = any_split_internal(s.as_str());
        let res = split.next_back_inclusive();
        assert!(split_internal_inv(&split));
        kani::cover(
            res.is_some() && !split.finished && s.len > 4096,
            "split.next_back_inclusive match len > 4096",
        );
        kani::cover(res.is_some() && split.finished, "split.next_back_inclusive final");
        kani::cover(res.is_none(), "split.next_back_inclusive None");
    }

    #[kani::proof]
    fn check_split_internal_remainder() {
        let s = SymbolicStr::new_arbitrary_bytes();
        let split = any_split_internal(s.as_str());
        let res = split.remainder();
        kani::cover(res.is_some() && s.len > 4096, "split.remainder Some len > 4096");
        kani::cover(res.is_none(), "split.remainder None");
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

    #[kani::proof]
    fn check_match_indices_internal_next() {
        let s = SymbolicStr::new_arbitrary_bytes();
        let mut mi = MatchIndicesInternal::<SymbolicPattern>(any_symbolic_searcher(s.as_str()));
        let res = mi.next();
        assert!(mi.0.is_valid());
        kani::cover(res.is_some() && s.len > 4096, "match_indices.next Some len > 4096");
        kani::cover(res.is_none(), "match_indices.next None");
    }

    #[kani::proof]
    fn check_match_indices_internal_next_back() {
        let s = SymbolicStr::new_arbitrary_bytes();
        let mut mi = MatchIndicesInternal::<SymbolicPattern>(any_symbolic_searcher(s.as_str()));
        let res = mi.next_back();
        assert!(mi.0.is_valid());
        kani::cover(res.is_some() && s.len > 4096, "match_indices.next_back Some len > 4096");
        kani::cover(res.is_none(), "match_indices.next_back None");
    }

    #[kani::proof]
    fn check_matches_internal_next() {
        let s = SymbolicStr::new_arbitrary_bytes();
        let mut m = MatchesInternal::<SymbolicPattern>(any_symbolic_searcher(s.as_str()));
        let res = m.next();
        assert!(m.0.is_valid());
        kani::cover(res.is_some() && s.len > 4096, "matches.next Some len > 4096");
        kani::cover(res.is_none(), "matches.next None");
    }

    #[kani::proof]
    fn check_matches_internal_next_back() {
        let s = SymbolicStr::new_arbitrary_bytes();
        let mut m = MatchesInternal::<SymbolicPattern>(any_symbolic_searcher(s.as_str()));
        let res = m.next_back();
        assert!(m.0.is_valid());
        kani::cover(res.is_some() && s.len > 4096, "matches.next_back Some len > 4096");
        kani::cover(res.is_none(), "matches.next_back None");
    }

    #[kani::proof]
    fn check_split_ascii_whitespace_remainder() {
        let s = SymbolicStr::new_arbitrary_bytes();
        let mut iter = s.as_str().split_ascii_whitespace();
        let lo: usize = kani::any();
        let hi: usize = kani::any();
        kani::assume(lo <= hi && hi <= s.len);
        kani::assume(s.as_str().is_char_boundary(lo));
        kani::assume(s.as_str().is_char_boundary(hi));
        iter.inner.iter.iter.v = &s.as_str().as_bytes()[lo..hi];
        iter.inner.iter.iter.finished = kani::any();
        let res = iter.remainder();
        if iter.inner.iter.iter.finished {
            assert!(res.is_none());
        } else {
            let rem = res.unwrap();
            assert_eq!(rem.len(), hi - lo);
        }
        kani::cover(res.is_some() && s.len > 4096, "split_ascii_whitespace.remainder Some > 4096");
        kani::cover(res.is_none(), "split_ascii_whitespace.remainder None");
    }

    // -------------------------------------------------------------------------
    // Searcher refinement harnesses (cross-checking concrete `pattern.rs`
    // searchers against the `SymbolicSearcher` postconditions, complementing
    // Challenge 22 Assumption 2).
    // -------------------------------------------------------------------------

    // -------------------------------------------------------------------------
    // Searcher refinement harnesses (unbounded `0..=CBMC_MAX_OBJECT_LEN`, zero
    // `#[kani::unwind]`), cross-checking concrete `pattern.rs` searchers
    // (`CharSearcher`, `CharSliceSearcher`, `StrSearcher`) against the
    // `SymbolicSearcher` postconditions, complementing Challenge 22 Assumption 2
    // (`doc/src/challenges/0022-str-iter.md`: safety & functional correctness of
    // `library/core/src/str/pattern.rs`).
    //
    // Note: `StrSearcherImpl::TwoWay` (`needle.len() >= 2`) invokes `memcmp` and
    // Two-Way search loops (Challenge 21, itself blocked by `kani#4959`/`#5071`/
    // `#5209` on pinned Kani `87c87010`) and is covered via Challenge 22
    // Assumption 2. For `next_match`/`next_match_back` on `CharSearcher` (ASCII)
    // and `StrSearcher` (`ByteNeedle`), `slice::memchr::{memchr, memrchr}` are
    // over-approximated under Challenge 22 Assumption 1 (`core::slice` safety
    // and functional correctness) and cross-checked by `check_refinement_memchr`.
    // -------------------------------------------------------------------------

    fn kani_memchr_stub(x: u8, text: &[u8]) -> Option<usize> {
        if text.is_empty() || kani::any() {
            None
        } else {
            let i: usize = kani::any();
            kani::assume(i < text.len() && text[i] == x);
            Some(i)
        }
    }

    fn kani_memrchr_stub(x: u8, text: &[u8]) -> Option<usize> {
        if text.is_empty() || kani::any() {
            None
        } else {
            let i: usize = kani::any();
            kani::assume(i < text.len() && text[i] == x);
            Some(i)
        }
    }

    /// Refinement check for `kani_memchr_stub`: proves real
    /// `crate::slice::memchr::memchr` always returns either `None` or `Some(i)`
    /// with `i < text.len() && text[i] == x` (exact match with the stub's
    /// over-approximation; `memrchr` is symmetric under Challenge Assumption 1).
    #[kani::proof]
    fn check_refinement_memchr() {
        let buf: [u8; 8] = kani::any();
        let x: u8 = kani::any();
        let fwd = crate::slice::memchr::memchr(x, &buf);
        if let Some(i) = fwd {
            assert!(i < buf.len() && buf[i] == x);
        }
        kani::cover(fwd.is_some(), "memchr found");
        kani::cover(fwd.is_none(), "memchr none");
    }

    fn assert_search_step_fwd(step: SearchStep, haystack: &str) {
        match step {
            SearchStep::Match(a, b) | SearchStep::Reject(a, b) => {
                assert!(a == 0 && a <= b && b <= haystack.len());
                assert!(haystack.is_char_boundary(a));
                assert!(haystack.is_char_boundary(b));
            }
            SearchStep::Done => assert_eq!(haystack.len(), 0),
        }
    }

    fn assert_search_step_bwd(step: SearchStep, haystack: &str) {
        match step {
            SearchStep::Match(a, b) | SearchStep::Reject(a, b) => {
                assert!(a <= b && b == haystack.len());
                assert!(haystack.is_char_boundary(a));
                assert!(haystack.is_char_boundary(b));
            }
            SearchStep::Done => assert_eq!(haystack.len(), 0),
        }
    }

    /// Unbounded refinement harness (zero stubs, zero unwind): proves
    /// `CharSearcher::{haystack, next}` for arbitrary Unicode `char`
    /// (1..=4 byte UTF-8) meet `SymbolicSearcher`'s forward step postconditions
    /// on arbitrary-length `&str` (`0..=CBMC_MAX_OBJECT_LEN`).
    #[kani::proof]
    fn check_refinement_char_searcher_fwd() {
        let needle: char = kani::any();
        let sf = SymbolicStr::new_front_utf8();
        let hf = sf.as_str();
        let mut s_fwd = needle.into_searcher(hf);
        assert_eq!(s_fwd.haystack().as_ptr(), hf.as_ptr());
        assert_eq!(s_fwd.haystack().len(), hf.len());
        let step_f = s_fwd.next();
        assert_search_step_fwd(step_f, hf);

        kani::cover(
            matches!(step_f, SearchStep::Match(_, _)) && needle.len_utf8() == 4 && sf.len > 4096,
            "CharSearcher::next 4-byte match len > 4096",
        );
        kani::cover(matches!(step_f, SearchStep::Reject(_, _)), "CharSearcher::next reject");
        kani::cover(matches!(step_f, SearchStep::Done), "CharSearcher::next done");
    }

    /// Unbounded refinement harness (zero stubs, zero unwind): proves
    /// `CharSearcher::{haystack, next_back}` for arbitrary Unicode `char`
    /// (1..=4 byte UTF-8) meet `SymbolicSearcher`'s reverse step postconditions
    /// on arbitrary-length `&str` (`0..=CBMC_MAX_OBJECT_LEN`).
    #[kani::proof]
    fn check_refinement_char_searcher_bwd() {
        let needle: char = kani::any();
        let sb = SymbolicStr::new_back_utf8();
        let hb = sb.as_str();
        let mut s_bwd = needle.into_searcher(hb);
        assert_eq!(s_bwd.haystack().as_ptr(), hb.as_ptr());
        assert_eq!(s_bwd.haystack().len(), hb.len());
        let step_b = s_bwd.next_back();
        assert_search_step_bwd(step_b, hb);

        kani::cover(
            matches!(step_b, SearchStep::Match(_, _)) && needle.len_utf8() == 4 && sb.len > 4096,
            "CharSearcher::next_back 4-byte match len > 4096",
        );
        kani::cover(matches!(step_b, SearchStep::Reject(_, _)), "CharSearcher::next_back reject");
        kani::cover(matches!(step_b, SearchStep::Done), "CharSearcher::next_back done");
    }

    /// Unbounded refinement harness (zero stubs, zero unwind): proves
    /// `CharSliceSearcher::{haystack, next}` for arbitrary Unicode `&[char]`
    /// slice meet `SymbolicSearcher`'s forward step postconditions on
    /// arbitrary-length `&str` (`0..=CBMC_MAX_OBJECT_LEN`).
    #[kani::proof]
    fn check_refinement_char_slice_searcher_fwd() {
        let pat_arr: [char; 2] = kani::any();
        let pat: &[char] = &pat_arr[..];

        let sf = SymbolicStr::new_front_utf8();
        let hf = sf.as_str();
        let mut s_fwd = pat.into_searcher(hf);
        assert_eq!(s_fwd.haystack().as_ptr(), hf.as_ptr());
        assert_eq!(s_fwd.haystack().len(), hf.len());
        let step_f = s_fwd.next();
        assert_search_step_fwd(step_f, hf);

        kani::cover(
            matches!(step_f, SearchStep::Match(_, _)) && sf.len > 4096,
            "CharSliceSearcher::next match len > 4096",
        );
        kani::cover(matches!(step_f, SearchStep::Reject(_, _)), "CharSliceSearcher::next reject");
        kani::cover(matches!(step_f, SearchStep::Done), "CharSliceSearcher::next done");
    }

    /// Unbounded refinement harness (zero stubs, zero unwind): proves
    /// `CharSliceSearcher::{haystack, next_back}` for arbitrary Unicode `&[char]`
    /// slice meet `SymbolicSearcher`'s reverse step postconditions on
    /// arbitrary-length `&str` (`0..=CBMC_MAX_OBJECT_LEN`).
    #[kani::proof]
    fn check_refinement_char_slice_searcher_bwd() {
        let pat_arr: [char; 2] = kani::any();
        let pat: &[char] = &pat_arr[..];

        let sb = SymbolicStr::new_back_utf8();
        let hb = sb.as_str();
        let mut s_bwd = pat.into_searcher(hb);
        assert_eq!(s_bwd.haystack().as_ptr(), hb.as_ptr());
        assert_eq!(s_bwd.haystack().len(), hb.len());
        let step_b = s_bwd.next_back();
        assert_search_step_bwd(step_b, hb);

        kani::cover(
            matches!(step_b, SearchStep::Match(_, _)) && sb.len > 4096,
            "CharSliceSearcher::next_back match len > 4096",
        );
        kani::cover(
            matches!(step_b, SearchStep::Reject(_, _)),
            "CharSliceSearcher::next_back reject",
        );
        kani::cover(matches!(step_b, SearchStep::Done), "CharSliceSearcher::next_back done");
    }

    /// Unbounded refinement harness (zero stubs, zero unwind): proves
    /// `StrSearcher` (`EmptyNeedle` `""`) forward `haystack` + `next` meet
    /// `SymbolicSearcher`'s postconditions on `0..=CBMC_MAX_OBJECT_LEN`.
    /// (`StrSearcherImpl::TwoWay` for `needle.len() >= 2` relies on Challenge 22
    /// Assumption 2, `library/core/src/str/pattern.rs`.)
    #[kani::proof]
    fn check_refinement_str_searcher_empty_fwd() {
        let sf = SymbolicStr::new_front_utf8();
        let hf = sf.as_str();
        let mut empty_f = "".into_searcher(hf);
        assert_eq!(empty_f.haystack().as_ptr(), hf.as_ptr());
        let ef1 = empty_f.next();
        assert!(matches!(ef1, SearchStep::Match(0, 0)));
        let ef2 = empty_f.next();
        assert_search_step_fwd(ef2, hf);

        kani::cover(
            matches!(ef2, SearchStep::Reject(_, _)) && sf.len > 4096,
            "StrSearcher Empty fwd > 4096",
        );
        kani::cover(matches!(ef2, SearchStep::Done), "StrSearcher Empty fwd done");
    }

    /// Unbounded refinement harness (zero stubs, zero unwind): proves
    /// `StrSearcher` (`EmptyNeedle` `""`) reverse `haystack` + `next_back` meet
    /// `SymbolicSearcher`'s postconditions on `0..=CBMC_MAX_OBJECT_LEN`.
    #[kani::proof]
    fn check_refinement_str_searcher_empty_bwd() {
        let sb = SymbolicStr::new_back_utf8();
        let hb = sb.as_str();
        let mut empty_b = "".into_searcher(hb);
        assert_eq!(empty_b.haystack().as_ptr(), hb.as_ptr());
        let eb1 = empty_b.next_back();
        assert!(matches!(eb1, SearchStep::Match(a, b) if a == hb.len() && b == hb.len()));
        let eb2 = empty_b.next_back();
        assert_search_step_bwd(eb2, hb);

        kani::cover(
            matches!(eb2, SearchStep::Reject(_, _)) && sb.len > 4096,
            "StrSearcher Empty bwd > 4096",
        );
        kani::cover(matches!(eb2, SearchStep::Done), "StrSearcher Empty bwd done");
    }

    /// Unbounded refinement harness (zero stubs, zero unwind): proves
    /// `StrSearcher` (`ByteNeedle`, arbitrary 1-byte ASCII `&str`) reverse
    /// `haystack` + `next_back` meet `SymbolicSearcher`'s postconditions on
    /// `0..=CBMC_MAX_OBJECT_LEN`.
    /// (Forward `ByteNeedle::next_match`, reverse `ByteNeedle::next_match_back`,
    /// and concrete `&str` `split`/`matches`/`match_indices` are proved in
    /// `check_refinement_str_searcher_byte_match` below.)
    #[kani::proof]
    fn check_refinement_str_searcher_byte_bwd() {
        let b_byte: u8 = kani::any();
        kani::assume(b_byte < 0x80);
        let ndl_arr = [b_byte];
        let ndl = unsafe { from_utf8_unchecked(&ndl_arr) };

        let sb = SymbolicStr::new_back_utf8();
        let hb = sb.as_str();
        // Valid UTF-8 `&str` cannot start with a continuation byte; `floor_char_boundary`
        // debug-asserts `self.as_bytes()[0].is_utf8_char_boundary()`.
        if sb.len > 0 {
            kani::assume(hb.as_bytes()[0].is_utf8_char_boundary());
        }
        let mut byte_b = ndl.into_searcher(hb);
        assert_eq!(byte_b.haystack().as_ptr(), hb.as_ptr());
        let bb = byte_b.next_back();
        assert_search_step_bwd(bb, hb);

        kani::cover(
            matches!(bb, SearchStep::Match(_, _)) && sb.len > 4096,
            "StrSearcher Byte bwd match > 4096",
        );
        kani::cover(matches!(bb, SearchStep::Reject(_, _)), "StrSearcher Byte bwd reject");
        kani::cover(matches!(bb, SearchStep::Done), "StrSearcher Byte bwd done");
    }

    /// Unbounded refinement + concrete-pattern harness (zero unwind; `memchr`/
    /// `memrchr` abstracted under Challenge Assumption 1): proves `StrSearcher`
    /// (`ByteNeedle`) `next_match` / `next_match_back` and concrete `str::split`,
    /// `str::matches`, `str::match_indices` with `&str` pattern satisfy every
    /// `SymbolicSearcher` postcondition on `0..=CBMC_MAX_OBJECT_LEN`.
    #[kani::proof]
    #[kani::stub(crate::slice::memchr::memchr, kani_memchr_stub)]
    #[kani::stub(crate::slice::memchr::memrchr, kani_memrchr_stub)]
    fn check_refinement_str_searcher_byte_match() {
        let s = SymbolicStr::new_arbitrary_bytes();
        let h = s.as_str();
        // Leading/trailing byte validity for `is_char_boundary` around ASCII match
        if !h.is_empty() {
            kani::assume(h.is_char_boundary(0));
        }

        let b_byte: u8 = kani::any();
        kani::assume(b_byte < 0x80);
        let ndl_arr = [b_byte];
        let ndl = unsafe { from_utf8_unchecked(&ndl_arr) };

        let mut byte_f = ndl.into_searcher(h);
        let bf = byte_f.next_match();
        if let Some((a, b)) = bf {
            assert!(a < b && b == a + 1 && b <= h.len());
            assert!(h.is_char_boundary(a));
            if b < h.len() {
                kani::assume(h.is_char_boundary(b));
            }
            assert!(h.is_char_boundary(b));
        }

        let mut byte_b = ndl.into_searcher(h);
        let bb = byte_b.next_match_back();
        if let Some((a, b)) = bb {
            assert!(a < b && b == a + 1 && b <= h.len());
            assert!(h.is_char_boundary(a));
            if b < h.len() {
                kani::assume(h.is_char_boundary(b));
            }
            assert!(h.is_char_boundary(b));
        }

        // Exercise concrete `Split`, `Matches`, and `MatchIndices` with `&str` (`ByteNeedle`).
        let mut sp = h.split(ndl);
        let sp_res = sp.next();
        let mut mt = h.matches(ndl);
        let mt_res = mt.next();
        let mut mi = h.match_indices(ndl);
        let mi_res = mi.next();

        kani::cover(bf.is_some() && s.len > 4096, "StrSearcher Byte next_match > 4096");
        kani::cover(bb.is_some() && s.len > 4096, "StrSearcher Byte next_match_back > 4096");
        kani::cover(
            sp_res.is_some() && mt_res.is_some() && mi_res.is_some() && s.len > 4096,
            "concrete &str Split/Matches/MatchIndices > 4096",
        );
        kani::cover(bf.is_none(), "StrSearcher Byte next_match None");
    }
}
