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
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]str_share('a, t, s);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <str::iter::Chars<'a>>.own(t, result);
//@ on_unwind_ens false;
//@ safety_proof { let outcome = call(); }
{
    let iter = s.as_bytes().iter/*@::<u8, 'a>@*/();
    //@ str::iter::str_share_to_utf8_slice('a, t, s, std::slice::Iter::as_slice::<'a, u8>(iter), q);
    //@ close <str::iter::Chars<'a>>.own(t, str::iter::Chars::<'a> { iter });
    iter::Chars { iter }
}

/// The SplitInternal that `str::split` (library/core/src/str/mod.rs) makes. Witness for its invariant.
pub(crate) unsafe fn split_internal<'a, P: pattern::Pattern>(s: &'a str, pat: P) -> iter::SplitInternal<'a, P>
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <P>.own(t, pat) &*& [_]str_share('a, t, s);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& str::iter::SplitInternal_inv::<'a, P>(t, result, s, _, 0, s.len());
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ str::iter::str_share_to_str_utf8('a, t, s, q);
    //@ assert [_]str::iter::str_utf8('a, s, ?hb);
    //@ open str::iter::str_utf8('a, s, hb);
    //@ close exists::<list<u8>>(hb);
    let matcher = pat.into_searcher/*@::<P, 'a>@*/(s);
    //@ close str::iter::str_utf8('a, s, hb);
    //@ leak str::iter::str_utf8('a, s, hb);
    let r = iter::SplitInternal { start: 0, end: s.len(), matcher, allow_trailing_empty: true, finished: false };
    //@ close str::iter::SplitInternal_inv::<'a, P>(t, r, s, hb, 0, s.len());
    r
} //~allow_dead_code

/// The MatchesInternal that `str::matches` makes (MatchIndicesInternal is the same). Witness for their invariant.
pub(crate) unsafe fn matches_internal<'a, P: pattern::Pattern>(s: &'a str, pat: P) -> iter::MatchesInternal<'a, P>
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <P>.own(t, pat) &*& [_]str_share('a, t, s);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& str::iter::Searcher_inv::<'a, P>(t, result.0, s, _, 0, s.len());
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ str::iter::str_share_to_str_utf8('a, t, s, q);
    //@ assert [_]str::iter::str_utf8('a, s, ?hb);
    //@ open str::iter::str_utf8('a, s, hb);
    //@ close exists::<list<u8>>(hb);
    let matcher = pat.into_searcher/*@::<P, 'a>@*/(s);
    //@ close str::iter::str_utf8('a, s, hb);
    //@ leak str::iter::str_utf8('a, s, hb);
    //@ close str::iter::Searcher_inv::<'a, P>(t, matcher, s, hb, 0, s.len());
    iter::MatchesInternal(matcher)
} //~allow_dead_code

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

// Free-function forms of the exact PR832 str constructors. The receiver is named s.
pub(crate) fn split<'a, P: pattern::Pattern>(s: &'a str, pat: P) -> iter::Split<'a, P>
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <P>.own(t, pat) &*& [_]str_share('a, t, s);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& type_interp::< <P as ch22_pattern::pattern::Pattern<'a>>::Searcher>() &*& str::iter::SplitInternal_inv::<'a, P>(t, result.0, s, _, 0, s.len());
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
/*@ safety_proof {
    let outcome = call();
    match outcome { returning(r) => { close <str::iter::Split<'a, P>>.own(_t, r); } unwinding => {} }
} @*/
{
    //@ str::iter::str_share_to_str_utf8('a, t, s, q);
    //@ assert [_]str::iter::str_utf8('a, s, ?hb);
    //@ open str::iter::str_utf8('a, s, hb);
    //@ close exists::<list<u8>>(hb);
    let r = iter::Split(iter::SplitInternal {
        start: 0,
        end: s.len(),
        matcher: pat.into_searcher/*@::<P, 'a>@*/(s),
        allow_trailing_empty: true,
        finished: false,
    });
    //@ close str::iter::str_utf8('a, s, hb);
    //@ leak str::iter::str_utf8('a, s, hb);
    //@ close str::iter::SplitInternal_inv::<'a, P>(t, r.0, s, hb, 0, s.len());
    //@ produce_type_interp::< <P as ch22_pattern::pattern::Pattern<'a>>::Searcher>();
    r
} //~allow_dead_code

pub(crate) fn matches<'a, P: pattern::Pattern>(s: &'a str, pat: P) -> iter::Matches<'a, P>
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <P>.own(t, pat) &*& [_]str_share('a, t, s);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& type_interp::< <P as ch22_pattern::pattern::Pattern<'a>>::Searcher>() &*& str::iter::Searcher_inv::<'a, P>(t, (result.0).0, s, _, 0, s.len());
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
/*@ safety_proof {
    let outcome = call();
    match outcome { returning(r) => { close <str::iter::Matches<'a, P>>.own(_t, r); } unwinding => {} }
} @*/
{
    //@ str::iter::str_share_to_str_utf8('a, t, s, q);
    //@ assert [_]str::iter::str_utf8('a, s, ?hb);
    //@ open str::iter::str_utf8('a, s, hb);
    //@ close exists::<list<u8>>(hb);
    let r = iter::Matches(iter::MatchesInternal(pat.into_searcher/*@::<P, 'a>@*/(s)));
    //@ close str::iter::str_utf8('a, s, hb);
    //@ leak str::iter::str_utf8('a, s, hb);
    //@ close str::iter::Searcher_inv::<'a, P>(t, (r.0).0, s, hb, 0, s.len());
    //@ produce_type_interp::< <P as ch22_pattern::pattern::Pattern<'a>>::Searcher>();
    r
} //~allow_dead_code

pub(crate) fn match_indices<'a, P: pattern::Pattern>(s: &'a str, pat: P) -> iter::MatchIndices<'a, P>
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <P>.own(t, pat) &*& [_]str_share('a, t, s);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& type_interp::< <P as ch22_pattern::pattern::Pattern<'a>>::Searcher>() &*& str::iter::Searcher_inv::<'a, P>(t, (result.0).0, s, _, 0, s.len());
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
/*@ safety_proof {
    let outcome = call();
    match outcome { returning(r) => { close <str::iter::MatchIndices<'a, P>>.own(_t, r); } unwinding => {} }
} @*/
{
    //@ str::iter::str_share_to_str_utf8('a, t, s, q);
    //@ assert [_]str::iter::str_utf8('a, s, ?hb);
    //@ open str::iter::str_utf8('a, s, hb);
    //@ close exists::<list<u8>>(hb);
    let r = iter::MatchIndices(iter::MatchIndicesInternal(pat.into_searcher/*@::<P, 'a>@*/(s)));
    //@ close str::iter::str_utf8('a, s, hb);
    //@ leak str::iter::str_utf8('a, s, hb);
    //@ close str::iter::Searcher_inv::<'a, P>(t, (r.0).0, s, hb, 0, s.len());
    //@ produce_type_interp::< <P as ch22_pattern::pattern::Pattern<'a>>::Searcher>();
    r
} //~allow_dead_code

pub(crate) fn rsplit<'a, P: pattern::Pattern>(s: &'a str, pat: P) -> iter::RSplit<'a, P>
where for<'b> P::Searcher<'b>: pattern::ReverseSearcher<'b>,
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <P>.own(t, pat) &*& [_]str_share('a, t, s);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <str::iter::RSplit<'a, P>>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
//@ safety_proof { let outcome = call(); }
{
    let f = split/*@::<P, 'a>@*/(s, pat);
    let r = iter::RSplit(f.0);
    //@ close <str::iter::RSplit<'a, P>>.own(t, r);
    r
}

pub(crate) fn rmatches<'a, P: pattern::Pattern>(s: &'a str, pat: P) -> iter::RMatches<'a, P>
where for<'b> P::Searcher<'b>: pattern::ReverseSearcher<'b>,
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <P>.own(t, pat) &*& [_]str_share('a, t, s);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <str::iter::RMatches<'a, P>>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
//@ safety_proof { let outcome = call(); }
{
    let f = matches/*@::<P, 'a>@*/(s, pat);
    let r = iter::RMatches(f.0);
    //@ close <str::iter::RMatches<'a, P>>.own(t, r);
    r
}

pub(crate) fn rmatch_indices<'a, P: pattern::Pattern>(s: &'a str, pat: P) -> iter::RMatchIndices<'a, P>
where for<'b> P::Searcher<'b>: pattern::ReverseSearcher<'b>,
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <P>.own(t, pat) &*& [_]str_share('a, t, s);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <str::iter::RMatchIndices<'a, P>>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
//@ safety_proof { let outcome = call(); }
{
    let f = match_indices/*@::<P, 'a>@*/(s, pat);
    let r = iter::RMatchIndices(f.0);
    //@ close <str::iter::RMatchIndices<'a, P>>.own(t, r);
    r
}

// Additional continuation clients; native constructor bodies above are unchanged.
mod composed_clients;
