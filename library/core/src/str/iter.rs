//! Iterators for `str` methods.

use safety::{loop_invariant, requires};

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

            #[loop_invariant(kani_advance_by_chunk_inv(
                &chunks,
                self,
                bytes_skipped,
                on_entry(unsafe { *(&raw const chunks as *const [*const [u8; 32]; 2]) }),
                on_entry(unsafe { *(&raw const self.iter as *const [*const u8; 2]) }),
            ))]
            while remainder > CHUNK_SIZE
                && let Some(chunk) = chunks.next()
            {
                bytes_skipped += CHUNK_SIZE;

                let mut start_bytes = [false; CHUNK_SIZE];

                #[cfg_attr(kani, kani::loop_invariant(i < CHUNK_SIZE && kani::index <= CHUNK_SIZE))]
                for i in 0..CHUNK_SIZE {
                    start_bytes[i] = !super::validations::utf8_is_cont_byte(chunk[i]);
                }

                remainder -= start_bytes.into_iter().map(|i| i as u8).sum::<u8>() as usize;
            }

            // SAFETY: The amount of bytes exists since we just iterated over them,
            // so advance_by will succeed.
            unsafe { self.iter.advance_by(bytes_skipped).unwrap_unchecked() };

            // skip trailing continuation bytes
            #[loop_invariant(kani_chars_suffix_inv(
                self,
                on_entry(unsafe { *(&raw const self.iter as *const [*const u8; 2]) }),
            ))]
            #[cfg_attr(kani, kani::loop_modifies(&self.iter))]
            while self.iter.len() > 0 {
                let b = self.iter.as_slice()[0];
                if !super::validations::utf8_is_cont_byte(b) {
                    break;
                }
                // SAFETY: We just peeked at the byte, therefore it exists
                unsafe { self.iter.advance_by(1).unwrap_unchecked() };
            }
        }

        #[loop_invariant(kani_chars_utf8_boundary_suffix_inv(
            self,
            on_entry(unsafe { *(&raw const self.iter as *const [*const u8; 2]) }),
        ))]
        #[cfg_attr(kani, kani::loop_modifies(&self.iter, &remainder))]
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
#[inline(always)]
fn kani_advance_by_chunk_inv(
    chunks: &slice::Iter<'_, [u8; 32]>,
    chars: &Chars<'_>,
    bytes_skipped: usize,
    orig_chunk_words: [*const [u8; 32]; 2],
    orig_self_words: [*const u8; 2],
) -> bool {
    const { assert!(size_of::<slice::Iter<'_, [u8; 32]>>() == 2 * size_of::<*const [u8; 32]>()) };
    const { assert!(align_of::<slice::Iter<'_, [u8; 32]>>() == align_of::<*const [u8; 32]>()) };
    const { assert!(size_of::<slice::Iter<'_, u8>>() == 2 * size_of::<*const u8>()) };
    const { assert!(align_of::<slice::Iter<'_, u8>>() == align_of::<*const u8>()) };

    let [cs0, cs1] = unsafe { *(&raw const chars.iter as *const [*const u8; 2]) };
    let [s0, s1] = orig_self_words;
    if cs0 != s0 || cs1 != s1 {
        return false;
    }
    if (bytes_skipped & 31) != 0 {
        return false;
    }
    let orig_self_len = if (s0 as usize) <= (s1 as usize) {
        crate::intrinsics::wrapping_sub(s1 as usize, s0 as usize)
    } else {
        crate::intrinsics::wrapping_sub(s0 as usize, s1 as usize)
    };
    if bytes_skipped > orig_self_len {
        return false;
    }

    let [w0, w1] = unsafe { *(&raw const *chunks as *const [*const [u8; 32]; 2]) };
    let [o0, o1] = orig_chunk_words;
    if o0 == o1 {
        return bytes_skipped == 0 && w0 == o0 && w1 == o1;
    }
    let skipped_chunks = bytes_skipped >> 5;
    if (o0 as usize) < (o1 as usize) {
        let orig_chunk_bytes = crate::intrinsics::wrapping_sub(o1 as usize, o0 as usize);
        w1 == o1
            && bytes_skipped <= orig_chunk_bytes
            && w0 == unsafe { crate::intrinsics::arith_offset(o0, skipped_chunks as isize) }
    } else {
        let orig_chunk_bytes = crate::intrinsics::wrapping_sub(o0 as usize, o1 as usize);
        w0 == o0
            && bytes_skipped <= orig_chunk_bytes
            && w1 == unsafe { crate::intrinsics::arith_offset(o1, skipped_chunks as isize) }
    }
}

#[cfg(kani)]
#[inline(always)]
fn kani_chars_suffix_inv(chars: &Chars<'_>, orig_words: [*const u8; 2]) -> bool {
    const { assert!(size_of::<slice::Iter<'_, u8>>() == 2 * size_of::<*const u8>()) };
    const { assert!(align_of::<slice::Iter<'_, u8>>() == align_of::<*const u8>()) };
    let [w0, w1] = unsafe { *(&raw const chars.iter as *const [*const u8; 2]) };
    let [o0, o1] = orig_words;
    if o0 == o1 {
        return w0 == o0 && w1 == o1;
    }
    if (o0 as usize) < (o1 as usize) {
        let orig_len = crate::intrinsics::wrapping_sub(o1 as usize, o0 as usize);
        let diff = crate::intrinsics::wrapping_sub(w0 as usize, o0 as usize);
        w1 == o1
            && diff <= orig_len
            && w0 == unsafe { crate::intrinsics::arith_offset(o0, diff as isize) }
    } else {
        let orig_len = crate::intrinsics::wrapping_sub(o0 as usize, o1 as usize);
        let diff = crate::intrinsics::wrapping_sub(w1 as usize, o1 as usize);
        w0 == o0
            && diff <= orig_len
            && w1 == unsafe { crate::intrinsics::arith_offset(o1, diff as isize) }
    }
}

#[cfg(kani)]
#[inline(always)]
fn kani_chars_utf8_boundary_suffix_inv(chars: &Chars<'_>, orig_words: [*const u8; 2]) -> bool {
    if !kani_chars_suffix_inv(chars, orig_words) {
        return false;
    }
    let [w0, w1] = unsafe { *(&raw const chars.iter as *const [*const u8; 2]) };
    if w0 == w1 {
        return true;
    }
    let [o0, o1] = orig_words;
    let cur_ptr = if (o0 as usize) < (o1 as usize) { w0 } else { w1 };
    (unsafe { *cur_ptr } & 0xC0) != 0x80
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
pub mod verify {
    use super::*;
    use crate::forall;
    use crate::str::pattern::SearchStep;

    unsafe extern "C" {
        fn __rust_alloc(size: usize, align: usize) -> *mut u8;
        fn __rust_alloc_zeroed(size: usize, align: usize) -> *mut u8;
        fn __rust_dealloc(ptr: *mut u8, size: usize, align: usize);
    }

    // Exact CBMC `--object-bits 12` 52-bit signed offset ceiling.
    const MAX_ALLOCATION_BYTES: usize = (1usize << 51) - 1;

    /// Assumes exact RFC 3629 UTF-8 validity over `(ptr, len)` using branchless,
    /// function-call-free `forall!` clauses so Kani's quantifier lowering emits compact
    /// linear-size pure CBMC `forall` expressions suitable for SMT solving.
    unsafe fn assume_valid_utf8(ptr: *const u8, len: usize) {
        if len == 0 {
            return;
        }
        // Start & end boundary rules (no quantifier needed).
        let b_first = unsafe { *ptr };
        kani::assume((b_first & 0xC0) != 0x80);

        let b_last1 = unsafe { *ptr.wrapping_add(len - 1) };
        kani::assume((b_last1 < 0xC2) | (b_last1 > 0xF4));

        if len >= 2 {
            let b_last2 = unsafe { *ptr.wrapping_add(len - 2) };
            kani::assume((b_last2 < 0xE0) | (b_last2 > 0xF4));
            let b1 = unsafe { *ptr.wrapping_add(1) };
            kani::assume(((b1 & 0xC0) != 0x80) | (b_first >= 0xC2));
        }
        if len >= 3 {
            let b_last3 = unsafe { *ptr.wrapping_add(len - 3) };
            kani::assume((b_last3 < 0xF0) | (b_last3 > 0xF4));
            let b1 = unsafe { *ptr.wrapping_add(1) };
            let b2 = unsafe { *ptr.wrapping_add(2) };
            kani::assume(((b2 & 0xC0) != 0x80) | ((b1 & 0xC0) != 0x80) | (b_first >= 0xE0));
        }

        // Clause 1: no illegal UTF-8 byte values anywhere (0xC0, 0xC1, 0xF5..=0xFF).
        kani::assume(forall!(|i in (0, len)| {
            let b0 = unsafe { *ptr.wrapping_add(i) };
            (b0 != 0xC0) & (b0 != 0xC1) & (b0 <= 0xF4)
        }));

        // Clause 2: RFC 3629 second-byte rules for 1-, 2-, 3-, and 4-byte leading bytes.
        if len >= 2 {
            let n1 = len - 1;
            kani::assume(forall!(|i in (0, n1)| {
                let b0 = unsafe { *ptr.wrapping_add(i) };
                let b1 = unsafe { *ptr.wrapping_add(i.wrapping_add(1)) };
                let b1_cont = (b1 & 0xC0) == 0x80;
                let ok1 = (b0 >= 0x80) | !b1_cont;
                let ok2 = (b0 < 0xC2) | (b0 > 0xDF) | b1_cont;
                let ok3 = (b0 < 0xE0)
                    | (b0 > 0xEF)
                    | (((b0 == 0xE0) & (b1 >= 0xA0) & (b1 <= 0xBF))
                        | ((b0 >= 0xE1) & (b0 <= 0xEC) & b1_cont)
                        | ((b0 == 0xED) & (b1 >= 0x80) & (b1 <= 0x9F))
                        | ((b0 >= 0xEE) & (b0 <= 0xEF) & b1_cont));
                let ok4 = (b0 < 0xF0)
                    | (b0 > 0xF4)
                    | (((b0 == 0xF0) & (b1 >= 0x90) & (b1 <= 0xBF))
                        | ((b0 >= 0xF1) & (b0 <= 0xF3) & b1_cont)
                        | ((b0 == 0xF4) & (b1 >= 0x80) & (b1 <= 0x8F)));
                ok1 & ok2 & ok3 & ok4
            }));
        }

        // Clause 3: third-byte rules for 2-, 3-, and 4-byte leading bytes.
        if len >= 3 {
            let n2 = len - 2;
            kani::assume(forall!(|i in (0, n2)| {
                let b0 = unsafe { *ptr.wrapping_add(i) };
                let b2 = unsafe { *ptr.wrapping_add(i.wrapping_add(2)) };
                let b2_cont = (b2 & 0xC0) == 0x80;
                let ok2 = (b0 < 0xC2) | (b0 > 0xDF) | !b2_cont;
                let ok34 = (b0 < 0xE0) | (b0 > 0xF4) | b2_cont;
                ok2 & ok34
            }));
        }

        // Clause 4: fourth-byte rules for 3- and 4-byte leads + at most 3 consecutive cont bytes.
        if len >= 4 {
            let n3 = len - 3;
            kani::assume(forall!(|i in (0, n3)| {
                let b0 = unsafe { *ptr.wrapping_add(i) };
                let b1 = unsafe { *ptr.wrapping_add(i.wrapping_add(1)) };
                let b2 = unsafe { *ptr.wrapping_add(i.wrapping_add(2)) };
                let b3 = unsafe { *ptr.wrapping_add(i.wrapping_add(3)) };
                let b3_cont = (b3 & 0xC0) == 0x80;
                let ok3 = (b0 < 0xE0) | (b0 > 0xEF) | !b3_cont;
                let ok4 = (b0 < 0xF0) | (b0 > 0xF4) | b3_cont;
                let no4cont = ((b0 & 0xC0) != 0x80)
                    | ((b1 & 0xC0) != 0x80)
                    | ((b2 & 0xC0) != 0x80)
                    | !b3_cont;
                ok3 & ok4 & no4cont
            }));
        }

        // Clause 5: byte following a 4-byte sequence cannot be a continuation byte.
        if len >= 5 {
            let n4 = len - 4;
            kani::assume(forall!(|i in (0, n4)| {
                let b0 = unsafe { *ptr.wrapping_add(i) };
                let b4 = unsafe { *ptr.wrapping_add(i.wrapping_add(4)) };
                (b0 < 0xF0) | (b0 > 0xF4) | ((b4 & 0xC0) != 0x80)
            }));
        }
    }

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
            kani::assume(len <= MAX_ALLOCATION_BYTES);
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

        fn new_any() -> Self {
            let s = Self::new_arbitrary_bytes();
            unsafe { assume_valid_utf8(s.ptr, s.len) };
            s
        }

        // Diagnostic-only zero-filled (no-forall) unbounded valid UTF-8 buffer to isolate
        // loop-contract behavior from quantifier solving.
        fn new_zeroed_diag() -> Self {
            let len: usize = kani::any();
            kani::assume(len <= MAX_ALLOCATION_BYTES);
            let ptr = if len == 0 {
                crate::ptr::NonNull::<u8>::dangling().as_ptr()
            } else {
                let p = unsafe { __rust_alloc_zeroed(len, 1) };
                kani::assume(!p.is_null());
                p
            };
            Self { ptr, len }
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

    fn kani_sum_bool32_stub<I: Iterator<Item = u8>>(iter: I) -> u8 {
        assert_eq!(iter.size_hint(), (32, Some(32)));
        let sum: u8 = kani::any();
        kani::assume(sum <= 32);
        sum
    }

    // Refinement harness (zero stubs, zero unwind): proves the real
    // `start_bytes.into_iter().map(|i| i as u8).sum::<u8>()` never panics/overflows
    // and always returns a value in `0..=32` matching a direct sum.
    #[kani::proof]
    fn day0_refinement_sum_bool32() {
        let start_bytes: [bool; 32] = kani::any();
        let real_sum = start_bytes.into_iter().map(|i| i as u8).sum::<u8>();
        assert!(real_sum <= 32);
        let mut expected: u8 = 0;
        for i in 0..32 {
            expected += start_bytes[i] as u8;
        }
        assert_eq!(real_sum, expected);
        kani::cover(real_sum == 0, "all false -> 0");
        kani::cover(real_sum == 32, "all true -> 32");
    }

    // Diagnostic probe A: Chars::advance_by loop contracts WITHOUT forall!, WITHOUT stubs (CaDiCaL).
    #[kani::proof]
    fn day0_chars_advance_by_no_forall_diag() {
        let s = SymbolicStr::new_zeroed_diag();
        let mut chars = s.as_str().chars();
        let n: usize = kani::any();
        let res = chars.advance_by(n);
        kani::cover(res.is_ok() && n > 64 && s.len > 64, "advance_by Ok across chunks");
        kani::cover(res.is_err() && n > 64 && s.len > 64, "advance_by Err across chunks");
    }

    // Diagnostic probe B: Chars::advance_by loop contracts WITHOUT forall!, WITH refinement-checked Sum stub (CaDiCaL).
    #[kani::proof]
    #[kani::stub(<u8 as crate::iter::Sum>::sum, kani_sum_bool32_stub)]
    fn day0_chars_advance_by_stubsum_diag() {
        let s = SymbolicStr::new_zeroed_diag();
        let mut chars = s.as_str().chars();
        let n: usize = kani::any();
        let res = chars.advance_by(n);
        kani::cover(res.is_ok() && n > 64 && s.len > 64, "advance_by Ok across chunks");
        kani::cover(res.is_err() && n > 64 && s.len > 64, "advance_by Err across chunks");
    }

    // Diagnostic probe C: Chars::advance_by on FULL arbitrary RFC 3629 UTF-8 (forall!, CVC5, no cover).
    #[kani::proof]
    #[kani::solver(cvc5)]
    #[kani::stub(<u8 as crate::iter::Sum>::sum, kani_sum_bool32_stub)]
    fn day0_chars_advance_by_utf8_cvc5_diag() {
        let s = SymbolicStr::new_any();
        let mut chars = s.as_str().chars();
        let n: usize = kani::any();
        let _res = chars.advance_by(n);
    }

    // Diagnostic probe D: Chars::next on FULL arbitrary RFC 3629 UTF-8 (forall!, CVC5, no cover)
    // to confirm whether UNSAT safety check passes cleanly with MAX_ALLOCATION_BYTES.
    #[kani::proof]
    #[kani::solver(cvc5)]
    fn day0_chars_next_utf8_cvc5_nocover_diag() {
        let s = SymbolicStr::new_any();
        let mut chars = s.as_str().chars();
        let _ch = chars.next();
    }

    // Minimal Day-0 probe for the hardest target: Chars::advance_by
    #[kani::proof]
    fn day0_chars_advance_by() {
        let s = SymbolicStr::new_any();
        let mut chars = s.as_str().chars();
        let n: usize = kani::any();
        let res = chars.advance_by(n);
        kani::cover(res.is_ok() && n > 64 && s.len > 64, "advance_by Ok across chunks");
        kani::cover(res.is_err() && n > 64 && s.len > 64, "advance_by Err across chunks");
    }

    #[kani::proof]
    fn day0_chars_next() {
        let s = SymbolicStr::new_front_utf8();
        let mut chars = s.as_str().chars();
        let ch = chars.next();
        kani::cover(ch.is_some() && s.len > 4096, "chars.next Some len > 4096");
        kani::cover(ch.is_none(), "chars.next None");
    }

    #[kani::proof]
    fn day0_chars_next_back() {
        let s = SymbolicStr::new_back_utf8();
        let mut chars = s.as_str().chars();
        let ch = chars.next_back();
        kani::cover(ch.is_some() && s.len > 4096, "chars.next_back Some len > 4096");
        kani::cover(ch.is_none(), "chars.next_back None");
    }

    #[kani::proof]
    fn day0_chars_as_str() {
        let s = SymbolicStr::new_arbitrary_bytes();
        let chars = s.as_str().chars();
        let view = chars.as_str();
        assert_eq!(view.len(), s.len);
        kani::cover(s.len > 4096, "chars.as_str len > 4096");
    }

    #[kani::proof_for_contract(Bytes::__iterator_get_unchecked)]
    fn day0_bytes_iterator_get_unchecked() {
        let s = SymbolicStr::new_arbitrary_bytes();
        let mut bytes = s.as_str().bytes();
        let idx: usize = kani::any();
        let b = unsafe { bytes.__iterator_get_unchecked(idx) };
        assert_eq!(b, s.as_str().as_bytes()[idx]);
        kani::cover(idx < s.len && s.len > 4096, "bytes.__iterator_get_unchecked len > 4096");
    }

    // Most-general sound symbolic Pattern / DoubleEndedSearcher over-approximating
    // every legal `Searcher` / `ReverseSearcher` / `DoubleEndedSearcher` implementation.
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

    #[kani::proof]
    fn day0_split_internal_get_end() {
        let s = SymbolicStr::new_arbitrary_bytes();
        let mut split = any_split_internal(s.as_str());
        let res = split.get_end();
        assert!(split.finished);
        assert!(split_internal_inv(&split));
        kani::cover(res.is_some() && s.len > 4096, "get_end Some len > 4096");
        kani::cover(res.is_none(), "get_end None");
    }

    #[kani::proof]
    fn day0_split_internal_next() {
        let s = SymbolicStr::new_arbitrary_bytes();
        let mut split = any_split_internal(s.as_str());
        let res = split.next();
        assert!(split_internal_inv(&split));
        kani::cover(
            res.is_some() && !split.finished && s.len > 4096,
            "split.next match len > 4096",
        );
        kani::cover(res.is_some() && split.finished, "split.next trailing");
        kani::cover(res.is_none(), "split.next None");
    }

    #[kani::proof]
    fn day0_split_internal_next_inclusive() {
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

    #[kani::proof]
    fn day0_split_internal_next_back() {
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
    fn day0_split_internal_next_back_inclusive() {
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
    fn day0_split_internal_remainder() {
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
    fn day0_match_indices_internal_next() {
        let s = SymbolicStr::new_arbitrary_bytes();
        let mut mi = MatchIndicesInternal::<SymbolicPattern>(any_symbolic_searcher(s.as_str()));
        let res = mi.next();
        assert!(mi.0.is_valid());
        kani::cover(res.is_some() && s.len > 4096, "match_indices.next Some len > 4096");
        kani::cover(res.is_none(), "match_indices.next None");
    }

    #[kani::proof]
    fn day0_match_indices_internal_next_back() {
        let s = SymbolicStr::new_arbitrary_bytes();
        let mut mi = MatchIndicesInternal::<SymbolicPattern>(any_symbolic_searcher(s.as_str()));
        let res = mi.next_back();
        assert!(mi.0.is_valid());
        kani::cover(res.is_some() && s.len > 4096, "match_indices.next_back Some len > 4096");
        kani::cover(res.is_none(), "match_indices.next_back None");
    }

    #[kani::proof]
    fn day0_matches_internal_next() {
        let s = SymbolicStr::new_arbitrary_bytes();
        let mut m = MatchesInternal::<SymbolicPattern>(any_symbolic_searcher(s.as_str()));
        let res = m.next();
        assert!(m.0.is_valid());
        kani::cover(res.is_some() && s.len > 4096, "matches.next Some len > 4096");
        kani::cover(res.is_none(), "matches.next None");
    }

    #[kani::proof]
    fn day0_matches_internal_next_back() {
        let s = SymbolicStr::new_arbitrary_bytes();
        let mut m = MatchesInternal::<SymbolicPattern>(any_symbolic_searcher(s.as_str()));
        let res = m.next_back();
        assert!(m.0.is_valid());
        kani::cover(res.is_some() && s.len > 4096, "matches.next_back Some len > 4096");
        kani::cover(res.is_none(), "matches.next_back None");
    }

    #[kani::proof]
    fn day0_split_ascii_whitespace_remainder() {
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
}
