// SCAFFOLDING for str/iter.rs; see ../lib.rs.
#[stable(feature = "rust1", since = "1.0.0")]
pub use core::str::CharIndices;
use core::str::from_utf8_unchecked;

#[stable(feature = "rust1", since = "1.0.0")]
pub mod iter;
#[unstable(feature = "pattern", issue = "27721")]
pub use ch22_pattern::pattern;
mod validations;
mod count { pub(super) fn count_chars(s: &str) -> usize { s.chars().count() } }

/// The body of `str::chars` (library/core/src/str/mod.rs): how a `Chars` is made. Witness that its invariant holds of something.
pub(crate) fn chars<'a>(s: &'a str) -> iter::Chars<'a>
{
    iter::Chars { iter: s.as_bytes().iter() }
}

/// The SplitInternal that `str::split` (library/core/src/str/mod.rs) makes. Witness for its invariant.
pub(crate) unsafe fn split_internal<'a, P: pattern::Pattern>(s: &'a str, pat: P) -> iter::SplitInternal<'a, P>
{
    let matcher = pat.into_searcher(s);
    let r = iter::SplitInternal { start: 0, end: s.len(), matcher, allow_trailing_empty: true, finished: false };
    r
}

/// The MatchesInternal that `str::matches` makes (MatchIndicesInternal is the same). Witness for their invariant.
pub(crate) unsafe fn matches_internal<'a, P: pattern::Pattern>(s: &'a str, pat: P) -> iter::MatchesInternal<'a, P>
{
    let matcher = pat.into_searcher(s);
    iter::MatchesInternal(matcher)
}

macro_rules! zst_fn {
    ($(struct $Name:ident <$($l:lifetime),*> |$arg:ident: $ArgTy:ty| -> $Ret:ty $body:block)+) => {$(
        #[derive(Clone)]
        #[stable(feature = "rust1", since = "1.0.0")]
        pub struct $Name;
        #[stable(feature = "rust1", since = "1.0.0")]
        impl<$($l),*> Fn<($ArgTy,)> for $Name {
            extern "rust-call" fn call(&self, ($arg,): ($ArgTy,)) -> $Ret { $body }
        }
        #[stable(feature = "rust1", since = "1.0.0")]
        impl<$($l),*> FnMut<($ArgTy,)> for $Name {
            extern "rust-call" fn call_mut(&mut self, ($arg,): ($ArgTy,)) -> $Ret { $body }
        }
        #[stable(feature = "rust1", since = "1.0.0")]
        impl<$($l),*> FnOnce<($ArgTy,)> for $Name {
            type Output = $Ret;
            extern "rust-call" fn call_once(self, ($arg,): ($ArgTy,)) -> $Ret { $body }
        }
    )+}
}

zst_fn! {
    struct LinesMap<'a> |line: &'a str| -> &'a str { line }
    struct CharEscapeDebug<> |c: char| -> crate::char::EscapeDebug { crate::char::EscapeDebug { c: Some(c) } }
    struct CharEscapeUnicode<> |c: char| -> crate::char::EscapeUnicode { crate::char::EscapeUnicode { c: Some(c) } }
    struct CharEscapeDefault<> |c: char| -> crate::char::EscapeDefault { crate::char::EscapeDefault { c: Some(c) } }
    struct IsWhitespace<> |c: char| -> bool { c.is_whitespace() }
    struct IsAsciiWhitespace<'a> |byte: &'a u8| -> bool { byte.is_ascii_whitespace() }
    struct IsNotEmpty<'a, 'b> |s: &'a &'b str| -> bool { !s.is_empty() }
    struct BytesIsNotEmpty<'a, 'b> |s: &'a &'b [u8]| -> bool { !s.is_empty() }
    struct UnsafeBytesToStr<'a> |bytes: &'a [u8]| -> &'a str { unsafe { from_utf8_unchecked(bytes) } }
}

// Native constructor witnesses adapted from exact PR832 str methods.
pub(crate) fn split<'a, P: pattern::Pattern>(s: &'a str, pat: P) -> iter::Split<'a, P>
{
        iter::Split(iter::SplitInternal {
            start: 0,
            end: s.len(),
            matcher: pat.into_searcher(s),
            allow_trailing_empty: true,
            finished: false,
        })
    }

pub(crate) fn matches<'a, P: pattern::Pattern>(s: &'a str, pat: P) -> iter::Matches<'a, P>
{
        iter::Matches(iter::MatchesInternal(pat.into_searcher(s)))
    }

pub(crate) fn match_indices<'a, P: pattern::Pattern>(s: &'a str, pat: P) -> iter::MatchIndices<'a, P>
{
        iter::MatchIndices(iter::MatchIndicesInternal(pat.into_searcher(s)))
    }

pub(crate) fn rsplit<'a, P: pattern::Pattern>(s: &'a str, pat: P) -> iter::RSplit<'a, P>
where for<'b> P::Searcher<'b>: pattern::ReverseSearcher<'b>,
{
        iter::RSplit(split(s, pat).0)
    }

pub(crate) fn rmatches<'a, P: pattern::Pattern>(s: &'a str, pat: P) -> iter::RMatches<'a, P>
where for<'b> P::Searcher<'b>: pattern::ReverseSearcher<'b>,
{
        iter::RMatches(matches(s, pat).0)
    }

pub(crate) fn rmatch_indices<'a, P: pattern::Pattern>(s: &'a str, pat: P) -> iter::RMatchIndices<'a, P>
where for<'b> P::Searcher<'b>: pattern::ReverseSearcher<'b>,
{
        iter::RMatchIndices(match_indices(s, pat).0)
    }

