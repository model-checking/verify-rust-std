// SCAFFOLDING for str/iter.rs; see ../lib.rs.
#[stable(feature = "rust1", since = "1.0.0")]
pub use core::str::CharIndices;
use core::str::from_utf8_unchecked;

#[stable(feature = "rust1", since = "1.0.0")]
pub mod iter;
#[unstable(feature = "pattern", issue = "27721")]
pub use core::str::pattern;
mod validations;
mod count { pub(super) fn count_chars(s: &str) -> usize { s.chars().count() } }

/// The body of `str::chars` (library/core/src/str/mod.rs): how a `Chars` is made. Witness that its invariant holds of something.
pub(crate) fn chars<'a>(s: &'a str) -> iter::Chars<'a>
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]str_share('a, t, s);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <str::iter::Chars<'a>>.own(t, result);
//@ on_unwind_ens false;
{
    // `iter` asks for the bytes (G338). They are shared for `'a`, whose token the contract holds.
    //@ str::iter::str_share_to_str_utf8('a, t, s, q);
    //@ assert [_]str::iter::str_utf8('a, s, ?sb);
    //@ let qs = str::iter::open_str_utf8('a, s, sb, q);
    let bytes = s.as_bytes();
    //@ str::iter::array_lend_elems_or_empty(bytes as *u8, bytes.len());
    //@ close std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), std::slice::SliceRead(qs/2, sb));
    let iter = bytes.iter/*@::<u8, 'a>@*/();
    //@ open std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), _);
    //@ str::iter::elems_or_empty_return(bytes as *u8, bytes.len());
    //@ open str::iter::str_utf8_token('a, s, sb, qs, q);
    //@ close [qs]mk_array::<u8>(s as *u8, s.len(), sb)();
    //@ close_frac_borrow(qs, mk_array(s as *u8, s.len(), sb));
    //@ str::iter::str_share_to_utf8_slice('a, t, s, std::slice::Iter::as_slice::<'a, u8>(iter), q);
    //@ close <str::iter::Chars<'a>>.own(t, str::iter::Chars::<'a> { iter });
    iter::Chars { iter }
}

/// The SplitInternal that `str::split` (library/core/src/str/mod.rs) makes. Witness for its invariant.
pub(crate) unsafe fn split_internal<'a, P: pattern::Pattern>(s: &'a str, pat: P) -> iter::SplitInternal<'a, P>
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& std::str::pattern::is_honest_pattern(typeid(P)) == true &*& <P>.own(t, pat) &*& [_]str_share('a, t, s);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& str::iter::SplitInternal_inv::<'a, P>(t, result, s, _, 0, s.len());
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
}

/// The MatchesInternal that `str::matches` makes (MatchIndicesInternal is the same). Witness for their invariant.
pub(crate) unsafe fn matches_internal<'a, P: pattern::Pattern>(s: &'a str, pat: P) -> iter::MatchesInternal<'a, P>
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& std::str::pattern::is_honest_pattern(typeid(P)) == true &*& <P>.own(t, pat) &*& [_]str_share('a, t, s);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& str::iter::Searcher_inv::<'a, P>(t, result.0, s, _, 0, s.len());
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

// Challenge 22, panics: what a program can do with a `Chars` after `advance_by` panicked. VeriFast has no contract of `catch_unwind`, so
// the catch is modelled by two functions: the first calls `advance_by`, and its `on_unwind_ens` is what is left after the panic. The second
// asks for exactly that, the same text, and uses the iterator again in every way. Nothing calls these functions; they aren't part of `core`.
unsafe fn chars_panic__VeriFast_wrapper<'a>(chars: &mut iter::Chars<'a>, n: usize) -> Result<(), crate::num::NonZero<usize>>
//@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& *chars |-> ?c0 &*& <str::iter::Chars<'a>>.own(t, c0);
//@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *chars |-> ?c1 &*& <str::iter::Chars<'a>>.own(t, c1) &*& <std::result::Result<(), std::num::NonZero<usize>>>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& ref_mut_end_token(?p, chars) &*& *p |-> c0 &*& <str::iter::Chars<'a>>.own(t, c0);
{
    let r = chars.advance_by(n);
    //@ end_ref_mut_::<str::iter::Chars<'a>>();
    r
}

unsafe fn chars_after_panic__VeriFast_wrapper<'a>(chars: &mut iter::Chars<'a>, n: usize) -> Option<char>
//@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& ref_mut_end_token(?p, chars) &*& *p |-> ?c0 &*& <str::iter::Chars<'a>>.own(t, c0);
//@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *chars |-> ?c1 &*& <str::iter::Chars<'a>>.own(t, c1) &*& <std::option::Option<char>>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& ref_mut_end_token(?p1, chars) &*& *p1 |-> ?c1 &*& <str::iter::Chars<'a>>.own(t, c1);
{
    //@ end_ref_mut(p);
    let first = chars.next();
    //@ leak <std::option::Option<char>>.own(t, first);
    let last = chars.next_back();
    //@ leak <std::option::Option<char>>.own(t, last);
    let r = chars.advance_by(n);
    //@ end_ref_mut_::<str::iter::Chars<'a>>();
    //@ leak <std::result::Result<(), std::num::NonZero<usize>>>.own(t, r);
    let c = chars.next();
    c
}
