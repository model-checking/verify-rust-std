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

/*@

// ---------------------------------------------------------------------------------------------
// Challenge 22: the invariant of Chars (challenge assumption 4: the bytes left to iterate over come from a str).
// The specs of core's own Chars in VeriFast's prelude are not used: this Chars is a different, crate-local type.
// ---------------------------------------------------------------------------------------------

// UTF-8 lemmas, copied unchanged from our proof for Challenge 20.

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



// A shared `&'k str` with its bytes named.
pred str_utf8(k: lifetime_t, l: *str, bs: list<u8>) =
    [_]frac_borrow(k, mk_array(l as *u8, l.len(), bs)) &*& is_valid_utf8(bs) == true &*& length(bs) == l.len();

lem str_share_to_str_utf8(k: lifetime_t, t: thread_id_t, s: *str, q: real)
    nonghost_callers_only
    req [_]str_share(k, t, s) &*& [q]lifetime_token(k);
    ens [_]str_utf8(k, s, _) &*& [q]lifetime_token(k);
{
    open str_share(k, t, s);
    assert [_]exists::<list<u8>>(?bs);
    let qp = open_frac_borrow(k, mk_array(s as *u8, s.len(), bs), q);
    open [qp]mk_array::<u8>(s as *u8, s.len(), bs)();
    close [qp]mk_array::<u8>(s as *u8, s.len(), bs)();
    close_frac_borrow(qp, mk_array(s as *u8, s.len(), bs));
    close str_utf8(k, s, bs);
    leak str_utf8(k, s, bs);
}

pred str_utf8_token(k: lifetime_t, l: *str, bs: list<u8>, qp: real, q: real) =
    close_frac_borrow_token(qp, mk_array(l as *u8, l.len(), bs), q, k);

lem open_str_utf8(k: lifetime_t, l: *str, bs: list<u8>, q: real) -> real
    nonghost_callers_only
    req [_]str_utf8(k, l, bs) &*& [q]lifetime_token(k);
    ens [result](l as *u8)[..l.len()] |-> bs &*& str_utf8_token(k, l, bs, result, q) &*& is_valid_utf8(bs) == true &*& length(bs) == l.len();
{
    open str_utf8(k, l, bs);
    let qp = open_frac_borrow(k, mk_array(l as *u8, l.len(), bs), q);
    open [qp]mk_array::<u8>(l as *u8, l.len(), bs)();
    close str_utf8_token(k, l, bs, qp, q);
    return qp;
}

// Ends a `get_unchecked(a..b)`: joins the three parts it returns and gives the lifetime token back.
lem close_str_utf8_parts(k: lifetime_t, l: *str, bs: list<u8>, a: i32, b: i32)
    nonghost_callers_only
    req [?qp](l as *u8)[..a] |-> take(a, bs) &*& [qp](l as *u8 + a)[..b - a] |-> take(b - a, drop(a, bs)) &*&
        [qp](l as *u8 + b)[..l.len() - b] |-> drop(b, bs) &*& str_utf8_token(k, l, bs, qp, ?q) &*&
        0 <= a &*& a <= b &*& b <= l.len() &*& length(bs) == l.len();
    ens [q]lifetime_token(k);
{
    window_join(bs, a, b);
    array_join(l as *u8);
    array_join(l as *u8);
    open str_utf8_token(k, l, bs, qp, q);
    close [qp]mk_array::<u8>(l as *u8, l.len(), bs)();
    close_frac_borrow(qp, mk_array(l as *u8, l.len(), bs));
}

// A part of a fractured borrow of bytes.
lem bytes_window(k: lifetime_t, p: *u8, n: i32, bs: list<u8>, a: i32, b: i32)
    req [_]frac_borrow(k, mk_array(p, n, bs)) &*& 0 <= a &*& a <= b &*& b <= n &*& length(bs) == n;
    ens [_]frac_borrow(k, mk_array(p + a, b - a, take(b - a, drop(a, bs))));
{
    window_join(bs, a, b);
    let w = take(b - a, drop(a, bs));
    let whole = mk_array(p, n, bs);
    let parts = sep_(mk_array(p + a, b - a, w), sep_(mk_array(p, a, take(a, bs)), mk_array(p + b, n - b, drop(b, bs))));
    produce_lem_ptr_chunk implies_frac(mk_array(p, n, bs), sep_(mk_array(p + a, b - a, w), sep_(mk_array(p, a, take(a, bs)), mk_array(p + b, n - b, drop(b, bs)))))() {
        open [?f]mk_array::<u8>(p, n, bs)();
        array_split(p, a);
        array_split(p + a, b - a);
        c20_drop_drop(b - a, a, bs);
        close [f]mk_array::<u8>(p + a, b - a, w)();
        close [f]mk_array::<u8>(p, a, take(a, bs))();
        close [f]mk_array::<u8>(p + b, n - b, drop(b, bs))();
        close [f]sep_(mk_array(p, a, take(a, bs)), mk_array(p + b, n - b, drop(b, bs)))();
        close [f]sep_(mk_array(p + a, b - a, w), sep_(mk_array(p, a, take(a, bs)), mk_array(p + b, n - b, drop(b, bs))))();
    } {
        produce_lem_ptr_chunk implies_frac(sep_(mk_array(p + a, b - a, w), sep_(mk_array(p, a, take(a, bs)), mk_array(p + b, n - b, drop(b, bs)))), mk_array(p, n, bs))() {
            open [?f]sep_(mk_array(p + a, b - a, w), sep_(mk_array(p, a, take(a, bs)), mk_array(p + b, n - b, drop(b, bs))))();
            open [f]sep_(mk_array(p, a, take(a, bs)), mk_array(p + b, n - b, drop(b, bs)))();
            open [f]mk_array::<u8>(p + a, b - a, w)();
            open [f]mk_array::<u8>(p, a, take(a, bs))();
            open [f]mk_array::<u8>(p + b, n - b, drop(b, bs))();
            array_join(p);
            array_join(p);
            close [f]mk_array::<u8>(p, n, bs)();
        } {
            frac_borrow_implies(k, whole, parts);
        }
    }
    frac_borrow_split(k, mk_array(p + a, b - a, w), sep_(mk_array(p, a, take(a, bs)), mk_array(p + b, n - b, drop(b, bs))));
}

// The part of a shared str between two char boundaries is a shared str: what `get_unchecked(a..b)` returns is a valid `&'k str`.
lem str_window_share(k: lifetime_t, t: thread_id_t, l: *str, bs: list<u8>, a: i32, b: i32, r: *str)
    req [_]str_utf8(k, l, bs) &*& 0 <= a &*& a <= b &*& b <= l.len() &*&
        is_char_boundary(bs, a) == true &*& is_char_boundary(bs, b) == true &*&
        r as *u8 == l as *u8 + a &*& r.len() == b - a;
    ens [_]str_share(k, t, r);
{
    open str_utf8(k, l, bs);
    utf8_window_valid(bs, a, b);
    bytes_window(k, l as *u8, l.len(), bs, a, b);
    close exists(take(b - a, drop(a, bs)));
    close str_share(k, t, r);
    leak str_share(k, t, r);
}

// A shared `&'k [u8]` whose bytes `bs` are valid UTF-8.
pred utf8_slice(k: lifetime_t, l: *[u8], bs: list<u8>) =
    [_]frac_borrow(k, mk_array(l as *u8, l.len(), bs)) &*& is_valid_utf8(bs) == true &*& length(bs) == l.len();

lem utf8_slice_mono(k: lifetime_t, k1: lifetime_t, l: *[u8], l1: *[u8])
    req [_]utf8_slice(k, l, ?bs) &*& lifetime_inclusion(k1, k) == true &*& l1 as *u8 == l as *u8 &*& l1.len() == l.len();
    ens [_]utf8_slice(k1, l1, bs);
{
    open utf8_slice(k, l, bs);
    frac_borrow_mono(k, k1, mk_array(l as *u8, l.len(), bs));
    close utf8_slice(k1, l1, bs);
    leak utf8_slice(k1, l1, bs);
}

pred utf8_slice_token(k: lifetime_t, l: *[u8], bs: list<u8>, qp: real, q: real) =
    close_frac_borrow_token(qp, mk_array(l as *u8, l.len(), bs), q, k);

lem open_utf8_slice(k: lifetime_t, l: *[u8], bs: list<u8>, q: real) -> real
    nonghost_callers_only
    req [_]utf8_slice(k, l, bs) &*& [q]lifetime_token(k);
    ens [result](l as *u8)[..l.len()] |-> bs &*& utf8_slice_token(k, l, bs, result, q) &*& is_valid_utf8(bs) == true &*& length(bs) == l.len();
{
    open utf8_slice(k, l, bs);
    let qp = open_frac_borrow(k, mk_array(l as *u8, l.len(), bs), q);
    open [qp]mk_array::<u8>(l as *u8, l.len(), bs)();
    close utf8_slice_token(k, l, bs, qp, q);
    return qp;
}

lem close_utf8_slice(k: lifetime_t, l: *[u8], bs: list<u8>)
    nonghost_callers_only
    req [?qp](l as *u8)[..l.len()] |-> bs &*& utf8_slice_token(k, l, bs, qp, ?q);
    ens [q]lifetime_token(k);
{
    open utf8_slice_token(k, l, bs, qp, q);
    close [qp]mk_array::<u8>(l as *u8, l.len(), bs)();
    close_frac_borrow(qp, mk_array(l as *u8, l.len(), bs));
}

// What a safe function returning `&'k str` must give.
lem utf8_slice_to_str_share(k: lifetime_t, t: thread_id_t, l: *[u8], s: *str)
    req [_]utf8_slice(k, l, ?bs) &*& s as *u8 == l as *u8 &*& s.len() == l.len();
    ens [_]str_share(k, t, s);
{
    open utf8_slice(k, l, bs);
    close exists(bs);
    close str_share(k, t, s);
    leak str_share(k, t, s);
}

lem str_share_to_utf8_slice(k: lifetime_t, t: thread_id_t, s: *str, l: *[u8], q: real)
    nonghost_callers_only
    req [_]str_share(k, t, s) &*& [q]lifetime_token(k) &*& l as *u8 == s as *u8 &*& l.len() == s.len();
    ens [_]utf8_slice(k, l, _) &*& [q]lifetime_token(k);
{
    open str_share(k, t, s);
    assert [_]exists::<list<u8>>(?bs);
    let qp = open_frac_borrow(k, mk_array(s as *u8, s.len(), bs), q);
    open [qp]mk_array::<u8>(s as *u8, s.len(), bs)();
    close [qp]mk_array::<u8>(s as *u8, s.len(), bs)();
    close_frac_borrow(qp, mk_array(s as *u8, s.len(), bs));
    close utf8_slice(k, l, bs);
    leak utf8_slice(k, l, bs);
}

// The bytes left after taking whole chars off the front and the back.
lem utf8_slice_window(k: lifetime_t, l: *[u8], bs: list<u8>, a: i32, b: i32, l1: *[u8])
    req [_]utf8_slice(k, l, bs) &*& 0 <= a &*& a <= b &*& b <= l.len() &*& is_valid_utf8(take(b - a, drop(a, bs))) == true &*&
        l1 as *u8 == l as *u8 + a &*& l1.len() == b - a;
    ens [_]utf8_slice(k, l1, take(b - a, drop(a, bs)));
{
    open utf8_slice(k, l, bs);
    bytes_window(k, l as *u8, l.len(), bs, a, b);
    length_drop(a, bs);
    length_take(b - a, drop(a, bs));
    close utf8_slice(k, l1, take(b - a, drop(a, bs)));
    leak utf8_slice(k, l1, take(b - a, drop(a, bs)));
}

pred<'a> <Chars<'a>>.own(t, c) = [_]utf8_slice('a, c.iter.as_slice(), _);

lem Chars_own_mono<'a0, 'a1>()
    req Chars_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens Chars_own::<'a1>(t, Chars::<'a1> { iter: upcast(v.iter) });
{
    open <Chars<'a0>>.own(t, v);
    std::slice::Iter_upcast::<'a0, 'a1, u8>(v.iter);
    utf8_slice_mono('a0, 'a1, v.iter.as_slice(), v.iter.as_slice());
    close <Chars<'a1>>.own(t, Chars::<'a1> { iter: upcast(v.iter) });
}

lem Chars_send<'a>(t1: thread_id_t)
    req Chars_own::<'a>(?t0, ?v);
    ens Chars_own::<'a>(t1, v);
{
    open <Chars<'a>>.own(t0, v);
    close <Chars<'a>>.own(t1, v);
}

// Shared Chars: no interior mutability, so a fractured borrow of its points-to, plus the invariant (which is duplicable).
pred<'a> <Chars<'a>>.share(k, t, l) =
    [_]exists::<Chars<'a>>(?c) &*& [_]frac_borrow(k, mk_points_to(l, c)) &*& [_]utf8_slice('a, c.iter.as_slice(), _);

lem Chars_share_mono<'a>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Chars<'a>)
    req lifetime_inclusion(k1, k) == true &*& [_]Chars_share::<'a>(k, t, l);
    ens [_]Chars_share::<'a>(k1, t, l);
{
    open Chars_share::<'a>(k, t, l);
    assert [_]exists::<Chars<'a>>(?c);
    frac_borrow_mono(k, k1, mk_points_to(l, c));
    close Chars_share::<'a>(k1, t, l);
    leak Chars_share::<'a>(k1, t, l);
}

// Variance of the share predicate.
lem Chars_share_upcast<'a0, 'a1>(k: lifetime_t, t: thread_id_t, l: *Chars<'a0>)
    req [_]Chars_share::<'a0>(k, t, l) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<Chars<'a0>, Chars<'a1>>() == true;
    ens [_]Chars_share::<'a1>(k, t, l as *Chars<'a1>);
{
    open Chars_share::<'a0>(k, t, l);
    assert [_]exists::<Chars<'a0>>(?v);
    let l1 = l as *Chars<'a1>;
    let v1 = upcast::<Chars<'a0>, Chars<'a1>>(v);
    produce_lem_ptr_chunk implies_frac(mk_points_to(l, v), mk_points_to(l1, v1))() {
        open [?f]mk_points_to::<Chars<'a0>>(l, v)();
        points_to_upcast::<Chars<'a0>, Chars<'a1>>(l);
        close [f]mk_points_to::<Chars<'a1>>(l1, v1)();
    } {
        produce_lem_ptr_chunk implies_frac(mk_points_to(l1, v1), mk_points_to(l, v))() {
            open [?f]mk_points_to::<Chars<'a1>>(l1, v1)();
            points_to_downcast::<Chars<'a0>, Chars<'a1>>(l, v);
            close [f]mk_points_to::<Chars<'a0>>(l, v)();
        } {
            frac_borrow_implies(k, mk_points_to(l, v), mk_points_to(l1, v1));
        }
    }
    Chars_upcast::<'a0, 'a1>(v);
    std::slice::Iter_upcast::<'a0, 'a1, u8>(v.iter);
    utf8_slice_mono('a0, 'a1, v.iter.as_slice(), v.iter.as_slice());
    close exists::<Chars<'a1>>(v1);
    leak exists::<Chars<'a1>>(v1);
    close Chars_share::<'a1>(k, t, l1);
    leak Chars_share::<'a1>(k, t, l1);
}

lem Chars_sync<'a>(k: lifetime_t, t: thread_id_t, t1: thread_id_t, l: *Chars<'a>)
    req [_]Chars_share::<'a>(k, t, l);
    ens [_]Chars_share::<'a>(k, t1, l);
{
    open Chars_share::<'a>(k, t, l);
    close Chars_share::<'a>(k, t1, l);
    leak Chars_share::<'a>(k, t1, l);
}

lem Chars_share_full<'a>(k: lifetime_t, t: thread_id_t, l: *Chars<'a>)
    req atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, Chars_full_borrow_content::<'a>(t, l));
    ens atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]Chars_share::<'a>(k, t, l);
{
    open_full_borrow_strong_m_(k, Chars_full_borrow_content::<'a>(t, l));
    open Chars_full_borrow_content::<'a>(t, l)();
    close_points_to(l);
    assert *l |-> ?c;
    open <Chars<'a>>.own(t, c);
    close mk_points_to::<Chars<'a>>(l, c)();
    {
        pred Ctx() = [_]utf8_slice('a, c.iter.as_slice(), _);
        close Ctx();
        produce_lem_ptr_chunk restore_full_borrow_(Ctx, mk_points_to(l, c), Chars_full_borrow_content::<'a>(t, l))() {
            open Ctx();
            open mk_points_to::<Chars<'a>>(l, c)();
            open_points_to(l);
            close <Chars<'a>>.own(t, c);
            close Chars_full_borrow_content::<'a>(t, l)();
        } {
            close_full_borrow_strong_m_();
        }
    }
    full_borrow_into_frac_m(k, mk_points_to(l, c));
    close exists::<Chars<'a>>(c);
    leak exists::<Chars<'a>>(c);
    close Chars_share::<'a>(k, t, l);
    leak Chars_share::<'a>(k, t, l);
}

lem init_ref_Chars<'a>(p: *Chars<'a>)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]Chars_share::<'a>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]Chars_share::<'a>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open Chars_share::<'a>(k, t, x);
    assert [_]exists::<Chars<'a>>(?c);
    open_frac_borrow_for_init_ref_lemma(mk_points_to(x, c), q);
    open [?fr]mk_points_to::<Chars<'a>>(x, c)();
    init_ref_readonly(p, 1/2);
    close [fr/2]mk_points_to::<Chars<'a>>(p, c)();
    {
        pred Ctx() = ref_readonly_end_token(p, x, fr/2) &*& [fr/2](*x |-> c);
        close Ctx();
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<Chars<'a>>(Ctx, fr, mk_points_to(p, c), p, mk_points_to(x, c))() {
            open Ctx();
            open [fr/2]mk_points_to::<Chars<'a>>(p, c)();
            end_ref_readonly(p);
            close [fr]mk_points_to::<Chars<'a>>(x, c)();
        } {
            close_frac_borrow_for_init_ref_lemma::<Chars<'a>>();
        }
    }
    close Chars_share::<'a>(k, t, p);
    leak Chars_share::<'a>(k, t, p);
}

// For Chars::advance_by.

// What `(*self).iter` is after `k` bytes of the original slice have been skipped.
fix at_offset<'a>(i: std::slice::Iter<'a, u8>, p: *u8, n: i32, k: i32) -> bool {
    i.as_slice() as *u8 == p + k && i.as_slice().len() == n - k && 0 <= k && k <= n
}

// One step of a pointer to 32-byte chunks is 32 bytes. The chunk must be in memory: that shows that its type exists.
lem chunk_ptr_step(p: *[u8; 32], s: *u8, k: i32)
    req p as *u8 == s + k &*& [?f](s + k)[..32] |-> ?bs;
    ens [f](s + k)[..32] |-> bs &*&
        ptr_add_(p as pointer, 1, typeid([u8; 32])) as *u8 == s + (k + 32); // `p + 1` as a spec generic in T gives it, at T = [u8; 32]
{
    array_to_Array::<u8, 32>(p);
    size_of_array_in_memory::<u8, 32>(p);
    Array_to_array::<u8, 32>(p);
    assert ptr_add_(p as pointer, 1, typeid([u8; 32])) == ptr_add(p as pointer, 32);
    assert (s + k) + 32 == s + (k + 32);
}

// The bytes of a row of chunks
fix chunk_bytes(cs: list<[u8; 32]>) -> list<u8> {
    match cs {
        nil => nil,
        cons(c, cs0) => append(Array_elems::<u8, 32>(c), chunk_bytes(cs0))
    }
}

// By induction on `fuel`, any list that is long enough
lem bytes_to_chunks_(q: *[u8; 32], n: i32, fuel: list<u8>)
    req [?f](q as *u8)[..n * 32] |-> ?bs &*& 0 <= n &*& n <= length(fuel);
    ens [f]q[..n] |-> ?cs &*& chunk_bytes(cs) == bs;
{
    match fuel {
        nil => {
            open array::<u8>(q as *u8, n * 32, _);
            close [f]array::<[u8; 32]>(q, 0, nil);
        }
        cons(b0, fuel0) => {
            if n <= 0 {
                open array::<u8>(q as *u8, n * 32, _);
                close [f]array::<[u8; 32]>(q, 0, nil);
            } else {
                array_split(q as *u8, 32);
                chunk_ptr_step(q, q as *u8, 0);
                array_to_Array::<u8, 32>(q);
                bytes_to_chunks_(q + 1, n - 1, fuel0);
                close [f]array::<[u8; 32]>(q, n, _);
            }
        }
    }
}

lem bytes_to_chunks(q: *[u8; 32], n: i32)
    req [?f](q as *u8)[..n * 32] |-> ?bs &*& 0 <= n;
    ens [f]q[..n] |-> ?cs &*& chunk_bytes(cs) == bs;
{
    bytes_to_chunks_(q, n, bs);
}

lem chunks_to_bytes(q: *[u8; 32], n: i32)
    req [?f]q[..n] |-> ?cs;
    ens [f](q as *u8)[..n * 32] |-> chunk_bytes(cs);
{
    open array::<[u8; 32]>(q, n, cs);
    if n == 0 {
        close [f]array::<u8>(q as *u8, 0, nil);
    } else {
        Array_to_array::<u8, 32>(q);
        chunk_ptr_step(q, q as *u8, 0);
        chunks_to_bytes(q + 1, n - 1);
        array_join(q as *u8);
    }
}

// The chunks as `[T]::iter` asks for them (G338), and back.
lem array_to_elems_or_empty<T>(p: *T, n: i32)
    req [?f]p[..n] |-> ?vs;
    ens [f]std::slice::elems_or_empty::<T>(p, n, vs);
{
    if n == 0 { open [f]array::<T>(p, 0, vs); }
    close [f]std::slice::elems_or_empty::<T>(p, n, vs);
}

// Half of a read permission, as `[T]::iter` asks for it (G338), and back.
lem array_lend_elems_or_empty<T>(p: *T, n: i32)
    req [?f]p[..n] |-> ?vs;
    ens [f/2]p[..n] |-> vs &*& [f/2]std::slice::elems_or_empty::<T>(p, n, vs);
{
    match vs { nil => {} cons(v0, vs0) => {} }
    close [f/2]std::slice::elems_or_empty::<T>(p, n, vs);
}

lem elems_or_empty_return<T>(p: *T, n: i32)
    req [?f]std::slice::elems_or_empty::<T>(p, n, ?vs) &*& [?g]p[..n] |-> vs;
    ens [f + g]p[..n] |-> vs;
{
    open std::slice::elems_or_empty::<T>(p, n, vs);
    if n == 0 {
        close [f]array::<T>(p, 0, nil);
    }
}

lem chunks_or_empty_join(q: *[u8; 32], n: i32, p: *u8)
    req [?f]std::slice::elems_or_empty::<[u8; 32]>(q, n, ?cs) &*& q as *u8 == p &*& 0 <= n &*& [f](p + n * 32)[..?k] |-> ?rest;
    ens [f]p[..n * 32 + k] |-> append(chunk_bytes(cs), rest);
{
    open std::slice::elems_or_empty::<[u8; 32]>(q, n, cs);
    if n != 0 {
        chunks_to_bytes(q, n);
        array_join(p);
    }
}

// Shows that the bytes from k on are still there, for a call of a method of slice::Iter.
lem lend_rest(p: *u8, k: i32)
    req [?f]p[..?n] |-> ?bs &*& 0 <= k &*& k <= n;
    ens [f]p[..k] |-> take(k, bs) &*& std::slice::elems_alive::<u8>(p + k, n - k, std::slice::ReadAccess(f, drop(k, bs))) &*& length(bs) == n;
{
    array_split(p, k);
    close std::slice::elems_alive::<u8>(p + k, n - k, std::slice::ReadAccess(f, drop(k, bs)));
}

lem return_rest(p: *u8, k: i32, bs: list<u8>)
    req [?f]p[..k] |-> take(k, bs) &*& std::slice::elems_alive::<u8>(p + k, length(bs) - k, std::slice::ReadAccess(f, drop(k, bs))) &*& 0 <= k &*& k <= length(bs);
    ens [f]p[..length(bs)] |-> bs;
{
    open std::slice::elems_alive::<u8>(p + k, length(bs) - k, _);
    array_join(p);
}

// The first char of what is left after a char boundary: its width fits, and what follows is a boundary again.
lem utf8_width_step(bs: list<u8>, k: i32)
    req is_valid_utf8(bs) == true &*& 0 <= k &*& k < length(bs) &*& is_char_boundary(bs, k) == true;
    ens k + utf8_seq_len(nth(k, bs)) <= length(bs) &*& is_char_boundary(bs, k + utf8_seq_len(nth(k, bs))) == true &*&
        (nth(k, bs) <= 0x7F || 0xC2 <= nth(k, bs) && nth(k, bs) <= 0xF4);
{
    utf8_drop_boundary(bs, k);
    drop_n_plus_one(k, bs);
    let w = drop(k, bs);
    utf8_first_char(w);
    let m = utf8_seq_len(head(w));
    c20_drop_drop(m, k, bs);
    utf8_valid_drop_boundary(bs, k + m);
    match w { nil => {} cons(b0, r0) => { match r0 { nil => {} cons(b1, r1) => { match r1 { nil => {} cons(b2, r2) => { match r2 { nil => {} cons(b3, r3) => {} } } } } } } }
}

lem join_one(p: *bool, i: i32)
    req *(p + i) |-> ?b &*& (p + i + 1)[..31 - i] |-> ?bs &*& 0 <= i &*& i < 32;
    ens (p + i)[..32 - i] |-> cons(b, bs);
{
    points_to_limits(p + i);
    close array::<bool>(p + i, 32 - i, cons(b, bs));
}

@*/

// Challenge 22: `start_bytes` of Chars::advance_by, and the loop that fills it. In a fn of its own, because VeriFast forgets the address of an array that
// is assigned in a loop. The refinement checker inlines it. `chunk` is a raw pointer because the original has no reborrow of it either.
unsafe fn start_bytes__VeriFast_wrapper(chunk: *const [u8; 32]) -> core::array::IntoIter<bool, 32>
//@ req thread_token(?t) &*& [?f](chunk as *u8)[..32] |-> ?bs;
//@ ens thread_token(t) &*& [f](chunk as *u8)[..32] |-> bs &*& <std::array::IntoIter<bool, 32>>.own(t, result);
//@ on_unwind_ens false;
{
    let mut start_bytes = [false; 32];
    //@ let p = chunk as *u8;
    //@ let sb = &start_bytes as *bool;
    //@ close array::<bool>(sb + 32, 0, nil);
    //@ join_one(sb, 31);
    //@ join_one(sb, 30);
    //@ join_one(sb, 29);
    //@ join_one(sb, 28);
    //@ join_one(sb, 27);
    //@ join_one(sb, 26);
    //@ join_one(sb, 25);
    //@ join_one(sb, 24);
    //@ join_one(sb, 23);
    //@ join_one(sb, 22);
    //@ join_one(sb, 21);
    //@ join_one(sb, 20);
    //@ join_one(sb, 19);
    //@ join_one(sb, 18);
    //@ join_one(sb, 17);
    //@ join_one(sb, 16);
    //@ join_one(sb, 15);
    //@ join_one(sb, 14);
    //@ join_one(sb, 13);
    //@ join_one(sb, 12);
    //@ join_one(sb, 11);
    //@ join_one(sb, 10);
    //@ join_one(sb, 9);
    //@ join_one(sb, 8);
    //@ join_one(sb, 7);
    //@ join_one(sb, 6);
    //@ join_one(sb, 5);
    //@ join_one(sb, 4);
    //@ join_one(sb, 3);
    //@ join_one(sb, 2);
    //@ join_one(sb, 1);
    //@ join_one(sb, 0);

    for i in 0..32 {
        /*@
        req iter |-> ?r &*& 0 <= r.start &*& r.end == 32 &*& sb[..32] |-> ?fl &*& [f]p[..32] |-> bs;
        ens iter |-> ?r1 &*& sb[..32] |-> ?fl1 &*& [f]p[..32] |-> bs;
        @*/
        //@ array_split(sb, i);
        start_bytes[i] = !super::validations::utf8_is_cont_byte((*chunk)[i]);
        //@ close array::<bool>(sb + i, 32 - i, _);
        //@ array_join(sb);
    }

    start_bytes.into_iter()
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a> Iterator for Chars<'a> {
    type Item = char;

    #[inline]
    fn next(&mut self) -> Option<char>
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& *self |-> ?c0 &*& <Chars<'a>>.own(t, c0);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?c1 &*& <Chars<'a>>.own(t, c1) &*& <std::option::Option<char>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ open <Chars<'a>>.own(t, c0);
        //@ let l0 = c0.iter.as_slice();
        //@ assert [_]utf8_slice('a, l0, ?bs);
        //@ let qp = open_utf8_slice('a, l0, bs, qa);
        //@ open_points_to(self);
        //@ std::slice::byte_iter_slice_Iter::<'a>(c0.iter);
        // SAFETY: `str` invariant says `self.iter` is a valid UTF-8 string and
        // the resulting `ch` is a valid Unicode Scalar Value.
        unsafe {
            let r = next_code_point(&mut self.iter);
            //@ close_utf8_slice('a, l0, bs);
            //@ assert (*self).iter |-> ?i1;
            //@ std::slice::byte_iter_slice_Iter::<'a>(i1);
            //@ close_points_to(self);
            match r {
                None => {
                    //@ close <Chars<'a>>.own(t, Chars::<'a> { iter: i1 });
                    //@ close <std::option::Option<char>>.own(t, std::option::Option::None);
                    None
                }
                Some(ch) => {
                    //@ utf8_first_char(bs);
                    //@ let n = utf8_seq_len(head(bs));
                    //@ length_drop(n, bs);
                    //@ take_length(drop(n, bs));
                    //@ utf8_slice_window('a, l0, bs, n, l0.len(), i1.as_slice());
                    //@ close <Chars<'a>>.own(t, Chars::<'a> { iter: i1 });
                    let c = char::from_u32_unchecked(ch);
                    //@ close char_own(t, c);
                    //@ close <std::option::Option<char>>.own(t, std::option::Option::Some(c));
                    Some(c)
                }
            }
        }
    }

    #[inline]
    fn count(self) -> usize {
        super::count::count_chars(self.as_str())
    }

    #[inline]
    fn advance_by(&mut self, mut remainder: usize) -> Result<(), NonZero<usize>>
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& *self |-> ?c0 &*& <Chars<'a>>.own(t, c0);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?c1 &*& <Chars<'a>>.own(t, c1) &*& <std::result::Result<(), std::num::NonZero<usize>>>.own(t, result);
    // Only `sum` can panic here, if overflow checks are on. The iterator is then what it was: it moves only after all the counting.
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> c0 &*& <Chars<'a>>.own(t, c0);
    {
        const CHUNK_SIZE: usize = 32;

        //@ open <Chars<'a>>.own(t, c0);
        //@ let l0 = c0.iter.as_slice();
        //@ let p = l0 as *u8;
        //@ let n = l0.len();
        //@ assert [_]utf8_slice('a, l0, ?bs);
        //@ let qp = open_utf8_slice('a, l0, bs, qa);
        //@ open_points_to(self);
        if remainder >= CHUNK_SIZE {
            //@ let r0 = precreate_ref(&(*self).iter);
            //@ init_ref_readonly(r0, 1/2);
            // Half of the access to the bytes is for `as_slice`, and half for `as_chunks`.
            //@ close std::slice::elems_alive::<u8>(p, n, std::slice::ReadAccess(qp/2, bs));
            let chunks_and_rest = self.iter.as_slice().as_chunks::<CHUNK_SIZE>();
            //@ open std::slice::elems_alive::<u8>(p, n, _);
            // `iter` on the chunks asks for evidence that they are alive (G338): the bytes, shown as the `n / 32` chunks of 32
            // bytes that `as_chunks` returned, and back.
            //@ div_rem_nonneg(n, 32);
            //@ let n32 = chunks_and_rest.0.len();
            //@ let q32 = chunks_and_rest.0 as *[u8; 32];
            //@ array_split(p, n32 * 32);
            //@ bytes_to_chunks(q32, n32);
            //@ array_to_elems_or_empty(q32, n32);
            //@ assert [qp]std::slice::elems_or_empty::<[u8; 32]>(q32, n32, ?chs);
            //@ close std::slice::slice_alive::<[u8; 32]>(chunks_and_rest.0 as *[u8; 32], chunks_and_rest.0.len(), std::slice::SliceRead(qp, chs));
            let mut chunks = chunks_and_rest.0.iter();
            //@ open std::slice::slice_alive::<[u8; 32]>(chunks_and_rest.0 as *[u8; 32], chunks_and_rest.0.len(), _);
            //@ chunks_or_empty_join(q32, n32, p);
            //@ end_ref_readonly(r0);
            let mut bytes_skipped: usize = 0;

            loop {
                /*@
                inv chunks |-> ?c &*& 0 <= bytes_skipped &*& thread_token(t) &*&
                    c.as_slice() as *[u8; 32] as *u8 == p + bytes_skipped &*& 0 <= c.as_slice().len() &*&
                    bytes_skipped + c.as_slice().len() * 32 <= n &*& [?qp1]p[..n] |-> bs &*&
                    utf8_slice_token('a, l0, bs, qp1, qa) &*& [_]utf8_slice('a, l0, bs) &*& (*self).iter |-> c0.iter;
                @*/
                if !(remainder > CHUNK_SIZE) {
                    break;
                }
                //@ let k0 = bytes_skipped;
                //@ let cp = c.as_slice() as *[u8; 32];
                //@ let cn = c.as_slice().len();
                //@ array_split(p, k0);
                //@ array_split(p + k0, cn * 32);
                //@ bytes_to_chunks(cp, cn);
                //@ assert [qp1]cp[..cn] |-> ?cs;
                //@ close std::slice::elems_alive::<[u8; 32]>(cp, cn, std::slice::ReadAccess(qp1, cs));
                if let Some(chunk) = chunks.next() {
                    //@ open std::slice::elems_alive::<[u8; 32]>(cp, cn, _);
                    //@ chunks_to_bytes(cp, cn);
                    //@ array_split(p + k0, 32);
                    //@ chunk_ptr_step(cp, p, k0);
                    bytes_skipped += CHUNK_SIZE;

                    let start_bytes = unsafe { start_bytes__VeriFast_wrapper(chunk) };

                    // Give everything back before the calls that can panic: the iterator hasn't moved yet.
                    //@ array_join(p + k0);
                    //@ array_join(p + k0);
                    //@ array_join(p);
                    //@ close_utf8_slice('a, l0, bs);
                    //@ close_points_to(self);
                    //@ close <Chars<'a>>.own(t, c0);
                    //@ close_closure_own::<{closure 0}>(t);
                    //@ std::iter::closure_is_verified::<{closure 0}>();
                    remainder -=start_bytes.map(|i| i as u8).sum::<u8>() as usize;
                    //@ open <Chars<'a>>.own(t, c0);
                    //@ let qp1_ = open_utf8_slice('a, l0, bs, qa);
                    //@ open_points_to(self);
                } else {
                    //@ open std::slice::elems_alive::<[u8; 32]>(cp, cn, _);
                    //@ chunks_to_bytes(cp, cn);
                    //@ array_join(p + k0);
                    //@ array_join(p);
                    break;
                }
            }

            //@ lend_rest(p, 0);
            // SAFETY: The amount of bytes exists since we just iterated over them,
            // so advance_by will succeed.
            unsafe { self.iter.advance_by(bytes_skipped).unwrap_unchecked() };
            //@ end_ref_mut_::<core::slice::Iter<'a, u8>>();
            //@ return_rest(p, 0, bs);

            // skip trailing continuation bytes
            loop {
                //@ inv (*self).iter |-> ?it &*& at_offset(it, p, n, n - it.as_slice().len()) == true &*& [?qp2]p[..n] |-> bs &*& utf8_slice_token('a, l0, bs, qp2, qa);
                //@ let k = n - it.as_slice().len();
                //@ let r1 = precreate_ref(&(*self).iter);
                //@ init_ref_readonly(r1, 1/2);
                //@ lend_rest(p, k);
                let len = self.iter.len();
                //@ end_ref_readonly(r1);
                //@ return_rest(p, k, bs);
                if !(len > 0) {
                    break;
                }
                //@ let r1b = precreate_ref(&(*self).iter);
                //@ init_ref_readonly(r1b, 1/2);
                //@ array_split(p, k);
                //@ drop_n_plus_one(k, bs);
                //@ close std::slice::elems_alive::<u8>(p + k, n - k, std::slice::ReadAccess(qp2/2, drop(k, bs)));
                let b = self.iter.as_slice()[0];
                //@ open std::slice::elems_alive::<u8>(p + k, n - k, _);
                //@ end_ref_readonly(r1b);
                //@ array_join(p);
                if !super::validations::utf8_is_cont_byte(b) {
                    break;
                }
                //@ lend_rest(p, k);
                // SAFETY: We just peeked at the byte, therefore it exists
                unsafe { self.iter.advance_by(1).unwrap_unchecked() };
                //@ end_ref_mut_::<core::slice::Iter<'a, u8>>();
                //@ return_rest(p, k, bs);
            }
        }

        loop {
            /*@
            inv (*self).iter |-> ?j &*& at_offset(j, p, n, n - j.as_slice().len()) == true &*& [?qp3]p[..n] |-> bs &*& utf8_slice_token('a, l0, bs, qp3, qa) &*&
                is_char_boundary(bs, n - j.as_slice().len()) == true;
            @*/
            //@ let m = n - j.as_slice().len();
            if !(remainder > 0) {
                break;
            }
            //@ let r2 = precreate_ref(&(*self).iter);
            //@ init_ref_readonly(r2, 1/2);
            //@ lend_rest(p, m);
            let len = self.iter.len();
            //@ end_ref_readonly(r2);
            //@ return_rest(p, m, bs);
            if !(len > 0) {
                break;
            }
            remainder -= 1;
            //@ let r2b = precreate_ref(&(*self).iter);
            //@ init_ref_readonly(r2b, 1/2);
            //@ array_split(p, m);
            //@ drop_n_plus_one(m, bs);
            //@ close std::slice::elems_alive::<u8>(p + m, n - m, std::slice::ReadAccess(qp3/2, drop(m, bs)));
            let b = self.iter.as_slice()[0];
            //@ open std::slice::elems_alive::<u8>(p + m, n - m, _);
            //@ end_ref_readonly(r2b);
            //@ array_join(p);
            //@ utf8_width_step(bs, m);
            let slurp = super::validations::utf8_char_width(b);
            //@ lend_rest(p, m);
            // SAFETY: utf8 validity requires that the string must contain
            // the continuation bytes (if any)
            unsafe { self.iter.advance_by(slurp).unwrap_unchecked() };
            //@ end_ref_mut_::<core::slice::Iter<'a, u8>>();
            //@ return_rest(p, m, bs);
        }

        //@ assert (*self).iter |-> ?i1;
        //@ let k1 = n - i1.as_slice().len();
        //@ close_utf8_slice('a, l0, bs);
        //@ utf8_drop_boundary(bs, k1);
        //@ length_drop(k1, bs);
        //@ take_length(drop(k1, bs));
        //@ utf8_slice_window('a, l0, bs, k1, n, i1.as_slice());
        //@ close_points_to(self);
        //@ close <Chars<'a>>.own(t, Chars::<'a> { iter: i1 });
        match NonZero::new(remainder) {
            None => {
                //@ close_tuple_0_own(t);
                //@ close <std::result::Result<(), std::num::NonZero<usize>>>.own(t, std::result::Result::Ok(std_tuple_0_ {}));
                Ok(())
            }
            Some(left) => {
                //@ std::num::close_NonZero_usize_own(t, left);
                //@ close <std::result::Result<(), std::num::NonZero<usize>>>.own(t, std::result::Result::Err(left));
                Err(left)
            }
        }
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
    fn next_back(&mut self) -> Option<char>
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& *self |-> ?c0 &*& <Chars<'a>>.own(t, c0);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?c1 &*& <Chars<'a>>.own(t, c1) &*& <std::option::Option<char>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ open <Chars<'a>>.own(t, c0);
        //@ let l0 = c0.iter.as_slice();
        //@ assert [_]utf8_slice('a, l0, ?bs);
        //@ let qp = open_utf8_slice('a, l0, bs, qa);
        //@ open_points_to(self);
        //@ std::slice::byte_iter_slice_Iter::<'a>(c0.iter);
        // SAFETY: `str` invariant says `self.iter` is a valid UTF-8 string and
        // the resulting `ch` is a valid Unicode Scalar Value.
        unsafe {
            let r = next_code_point_reverse(&mut self.iter);
            //@ close_utf8_slice('a, l0, bs);
            //@ assert (*self).iter |-> ?i1;
            //@ std::slice::byte_iter_slice_Iter::<'a>(i1);
            //@ close_points_to(self);
            match r {
                None => {
                    //@ close <Chars<'a>>.own(t, Chars::<'a> { iter: i1 });
                    //@ close <std::option::Option<char>>.own(t, std::option::Option::None);
                    None
                }
                Some(ch) => {
                    //@ utf8_slice_window('a, l0, bs, 0, i1.as_slice().len(), i1.as_slice());
                    //@ close <Chars<'a>>.own(t, Chars::<'a> { iter: i1 });
                    let c = char::from_u32_unchecked(ch);
                    //@ close char_own(t, c);
                    //@ close <std::option::Option<char>>.own(t, std::option::Option::Some(c));
                    Some(c)
                }
            }
        }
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
    pub fn as_str(&self) -> &'a str
    //@ req [?f](*self |-> ?c) &*& [?qa]lifetime_token('a) &*& [_]utf8_slice('a, c.iter.as_slice(), ?bs);
    /*@
    ens [f](*self |-> c) &*& [qa]lifetime_token('a) &*&
        result as *u8 == c.iter.as_slice() as *u8 &*& result.len() == c.iter.as_slice().len();
    @*/
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open <Chars<'a>>.share(?k, _t, self);
        assert [_]exists::<Chars<'a>>(?c) &*& [_q_a]lifetime_token('a) &*& [?q]lifetime_token(k);
        let fq = open_frac_borrow(k, mk_points_to(self, c), q);
        open [fq]mk_points_to::<Chars<'a>>(self, c)();
        let o = call();
        close [fq]mk_points_to::<Chars<'a>>(self, c)();
        close_frac_borrow(fq, mk_points_to(self, c));
        match o { returning(r) => { utf8_slice_to_str_share('a, _t, c.iter.as_slice(), r); } unwinding => {} }
    }
    @*/
    {
        //@ open_points_to(self);
        //@ let ri = precreate_ref(&(*self).iter);
        //@ init_ref_readonly(ri, 1/2);
        //@ let qp = open_utf8_slice('a, c.iter.as_slice(), bs, qa);
        // Half of the access to the bytes is for `as_slice`, and half for `from_utf8_unchecked`.
        //@ close std::slice::elems_alive::<u8>(c.iter.as_slice() as *u8, c.iter.as_slice().len(), std::slice::ReadAccess(qp/2, bs));
        // SAFETY: `Chars` is only made from a str, which guarantees the iter is valid UTF-8.
        unsafe { from_utf8_unchecked(self.iter.as_slice()) }
        //@ open std::slice::elems_alive::<u8>(c.iter.as_slice() as *u8, c.iter.as_slice().len(), _);
        //@ close_utf8_slice('a, c.iter.as_slice(), bs);
        //@ end_ref_readonly(ri);
        //@ close_points_to(self, f);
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
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> u8
    //@ req *self |-> ?b &*& [?f](b.0.it.as_slice() as *u8)[..b.0.it.as_slice().len()] |-> ?bs &*& idx < b.0.it.as_slice().len();
    //@ ens *self |-> b &*& [f](b.0.it.as_slice() as *u8)[..b.0.it.as_slice().len()] |-> bs &*& result == nth(idx, bs);
    //@ on_unwind_ens false;
    {
        // SAFETY: the caller must uphold the safety contract
        // for `Iterator::__iterator_get_unchecked`.
        //@ open_points_to(self);
        //@ close_points_to(&(*self).0);
        unsafe { self.0.__iterator_get_unchecked(idx) }
        //@ open_points_to(&(*self).0);
        //@ close_points_to(self);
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
                unsafe { self.0.next() }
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
                unsafe { self.0.next_back() }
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
                unsafe { self.0.next_back() }
            }
        }

        $(#[$common_stability_attribute])*
        impl<'a, P> DoubleEndedIterator for $reverse_iterator<'a, P>
        where
            P: Pattern<Searcher<'a>: DoubleEndedSearcher<'a>>,
        {
            #[inline]
            fn next_back(&mut self) -> Option<$iterty> {
                unsafe { self.0.next() }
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

/*@

// Challenge 22, panics. The calls of the searcher are calls of user code, so each can panic. VeriFast's contracts of these methods give
// nothing back then: not the searcher, nor the thread token or the lifetime token. No ghost code can run after the panic, so the clauses
// `on_unwind_ens` below list exactly what is still held, with the fields of the iterator. This depends on the call, which is marked first.
inductive panic_site = in_haystack | in_next_match | in_get_end | in_recursion;

// `site` is the call in progress, in the method called with `&mut *p`.
pred panicked_at<T>(p: *T, site: panic_site) = true;

@*/

// Challenge 22: the searcher calls. `P::Searcher<'a>` implements `Searcher<'a>` only because of the bound in trait Pattern, and VeriFast does not support a
// direct call for such a type. In these fns the bound is a where-clause. Each contract is that of the fn it calls. The refinement checker inlines them.
unsafe fn haystack__VeriFast_wrapper<'a, 'b, S: Searcher<'a>>(s: &'b S) -> &'a str
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [?g]ref_initialized(s) &*& [?f]std::str::pattern::Searcher_ref::<'a, S>(t, s, ?id, ?haystack, ?hb, ?front, ?back);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& [g]ref_initialized(s) &*& [f]std::str::pattern::Searcher_ref::<'a, S>(t, s, id, haystack, hb, front, back) &*& result == haystack;
// User code: it can panic. VeriFast's contract of `Searcher::haystack` gives nothing back then, so the searcher's permissions are lost here.
//@ on_unwind_ens [g]ref_initialized(s);
{
    Searcher::haystack/*@::<S, 'a, 'b>@*/(&*s)
}

// For the fns with `P::Searcher<'a>: ReverseSearcher<'a>`. There both that bound and trait Pattern's give Searcher<'a>, and VeriFast can't tell which is used.
unsafe fn haystack_rev__VeriFast_wrapper<'a, 'b, S: ReverseSearcher<'a>>(s: &'b S) -> &'a str
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [?g]ref_initialized(s) &*& [?f]std::str::pattern::Searcher_ref::<'a, S>(t, s, ?id, ?haystack, ?hb, ?front, ?back);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& [g]ref_initialized(s) &*& [f]std::str::pattern::Searcher_ref::<'a, S>(t, s, id, haystack, hb, front, back) &*& result == haystack;
// User code: it can panic. VeriFast's contract of `Searcher::haystack` gives nothing back then, so the searcher's permissions are lost here.
//@ on_unwind_ens [g]ref_initialized(s);
{
    Searcher::haystack/*@::<S, 'a, 'b>@*/(&*s)
}

unsafe fn next_match__VeriFast_wrapper<'a, 'b, S: Searcher<'a>>(s: &'b mut S) -> Option<(usize, usize)>
/*@
req thread_token(?t) &*& [?q]lifetime_token('a) &*& *s |-> ?s0 &*& std::str::pattern::Searcher_state::<'a, S>(t, s0, ?haystack, ?hb, ?front, ?back) &*&
    back == haystack.len() || std::str::pattern::is_double_ended(typeid(S));
@*/
/*@
ens thread_token(t) &*& [q]lifetime_token('a) &*& *s |-> ?s1 &*&
    match result {
        Option::None => std::str::pattern::Searcher_state::<'a, S>(t, s1, haystack, hb, front, back),
        Option::Some(r) =>
            std::str::pattern::Searcher_state::<'a, S>(t, s1, haystack, hb, r.1, back) &*&
            front <= r.0 &*& r.0 <= r.1 &*& r.1 <= back &*&
            is_char_boundary(hb, r.0) == true &*& is_char_boundary(hb, r.1) == true
    };
@*/
// User code: it can panic, and VeriFast's contract of the method gives nothing back then. What is left is the end of the reborrow.
//@ on_unwind_ens ref_mut_end_token(?p, s);
{
    s.next_match/*@::<S, 'a, 'b>@*/()
}

unsafe fn next_match_back__VeriFast_wrapper<'a, 'b, S: ReverseSearcher<'a>>(s: &'b mut S) -> Option<(usize, usize)>
/*@
req thread_token(?t) &*& [?q]lifetime_token('a) &*& *s |-> ?s0 &*& std::str::pattern::Searcher_state::<'a, S>(t, s0, ?haystack, ?hb, ?front, ?back) &*&
    front == 0 || std::str::pattern::is_double_ended(typeid(S));
@*/
/*@
ens thread_token(t) &*& [q]lifetime_token('a) &*& *s |-> ?s1 &*&
    match result {
        Option::None => std::str::pattern::Searcher_state::<'a, S>(t, s1, haystack, hb, front, back),
        Option::Some(r) =>
            std::str::pattern::Searcher_state::<'a, S>(t, s1, haystack, hb, front, r.0) &*&
            front <= r.0 &*& r.0 <= r.1 &*& r.1 <= back &*&
            is_char_boundary(hb, r.0) == true &*& is_char_boundary(hb, r.1) == true
    };
@*/
// User code: it can panic, and VeriFast's contract of the method gives nothing back then. What is left is the end of the reborrow.
//@ on_unwind_ens ref_mut_end_token(?p, s);
{
    s.next_match_back/*@::<S, 'a, 'b>@*/()
}

/*@

// Challenge 22, the invariant of SplitInternal. `front` and `back` bound the searcher's later matches (Searcher_state).
// The part of the haystack not yet returned is [start, end): start is never past a later match, end never before one.
fix is_double_ended_searcher<'a, P>() -> bool { std::str::pattern::is_double_ended(typeid(<P as std::str::pattern::Pattern<'a>>::Searcher)) }

pred SplitInternal_inv<'a, P>(t: thread_id_t, s: SplitInternal<'a, P>, haystack: *str, hb: list<u8>, front: usize, back: usize) =
    std::str::pattern::Searcher_state::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, s.matcher, haystack, hb, front, back) &*&
    [_]str_utf8('a, haystack, hb) &*&
    s.start <= front &*& back <= s.end &*& s.start <= s.end &*& s.end <= haystack.len() &*&
    is_char_boundary(hb, s.start) == true &*& is_char_boundary(hb, s.end) == true;

// The same behind a shared reference `p`: a part `f` of the fields and of the searcher's reference (Searcher_ref). Other users of the
// same `&` may hold other parts, on this thread, or on another one if the searcher is Sync (SplitInternal_ref_sync).
pred SplitInternal_ref<'a, P>(t: thread_id_t, p: *SplitInternal<'a, P>, f: real, id: i32, start: usize, end: usize, allow_trailing_empty: bool, finished: bool, haystack: *str, hb: list<u8>, front: usize, back: usize) =
    [f](*p).start |-> start &*& [f](*p).end |-> end &*& [f](*p).allow_trailing_empty |-> allow_trailing_empty &*& [f](*p).finished |-> finished &*&
    [f]std::str::pattern::Searcher_ref::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, &(*p).matcher, id, haystack, hb, front, back) &*&
    pointer_within_limits(&(*p).matcher) == true &*& [_]str_utf8('a, haystack, hb) &*&
    start <= front &*& back <= end &*& start <= end &*& end <= haystack.len() &*&
    is_char_boundary(hb, start) == true &*& is_char_boundary(hb, end) == true;

// Proved from Searcher_ref_sync: if the searcher is Sync, a part may be used on another thread.
lem SplitInternal_ref_sync<'a, P>(t0: thread_id_t, t1: thread_id_t, p: *SplitInternal<'a, P>)
    req is_Sync(typeid(<P as std::str::pattern::Pattern<'a>>::Searcher)) == true &*&
        SplitInternal_ref::<'a, P>(t0, p, ?f, ?id, ?start, ?end, ?allow, ?finished, ?haystack, ?hb, ?front, ?back);
    ens SplitInternal_ref::<'a, P>(t1, p, f, id, start, end, allow, finished, haystack, hb, front, back);
{
    open SplitInternal_ref::<'a, P>(t0, p, f, id, start, end, allow, finished, haystack, hb, front, back);
    std::str::pattern::Searcher_ref_sync::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t0, t1, &(*p).matcher);
    close SplitInternal_ref::<'a, P>(t1, p, f, id, start, end, allow, finished, haystack, hb, front, back);
}

@*/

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
    unsafe fn get_end(&mut self) -> Option<&'a str>
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?s0 &*& SplitInternal_inv::<'a, P>(t, s0, ?hay, ?hb, ?front, ?back);
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?s1 &*& SplitInternal_inv::<'a, P>(t, s1, hay, hb, front, back) &*& s1.start == s0.start &*& s1.end == s0.end &*&
        <std::option::Option<&'a str>>.own(t, result) &*& s1.finished == true;
    @*/
    // Only `haystack`, which is user code, can panic. `finished` is set by then: the rest of the string will not be returned.
    /*@
    on_unwind_ens
        (*self).start |-> s0.start &*& (*self).end |-> s0.end &*& (*self).allow_trailing_empty |-> s0.allow_trailing_empty &*& (*self).finished |-> true &*&
        struct_SplitInternal_padding::<'a, P>(self) &*&
        s0.start <= s0.end &*& s0.end <= hay.len() &*& is_char_boundary(hb, s0.start) == true &*& is_char_boundary(hb, s0.end) == true &*&
        ref_initialized::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?rm) &*&
        std::str::pattern::Searcher_ref_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, rm, &(*self).matcher, ?id, 1) &*&
        std::str::pattern::Searcher_shared_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, &(*self).matcher, id) &*&
        [?qp](hay as *u8)[..hay.len()] |-> hb &*& str_utf8_token('a, hay, hb, qp, q/2);
    @*/
    {
        //@ open SplitInternal_inv::<'a, P>(t, s0, hay, hb, front, back);
        //@ open_points_to(self);
        if !self.finished {
            self.finished = true;

            if self.allow_trailing_empty || self.end - self.start > 0 {
                //@ let sx = &(*self).matcher;
                //@ std::str::pattern::share_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(sx);
                //@ let rm = precreate_ref(sx);
                //@ std::str::pattern::init_ref_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(rm);
                //@ let qp = open_str_utf8('a, hay, hb, q/2); // haystack needs the other half
                // SAFETY: `self.start` and `self.end` always lie on unicode boundaries.
                let string = unsafe { haystack__VeriFast_wrapper/*@::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher, 'a>@*/(&self.matcher).get_unchecked(self.start..self.end) };
                //@ std::str::pattern::end_ref_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(rm);
                //@ std::str::pattern::unshare_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(sx);
                //@ close_str_utf8_parts('a, hay, hb, s0.start, s0.end);
                //@ str_window_share('a, t, hay, hb, s0.start, s0.end, string);
                //@ close Shared_ref_own::<'a, str>()(t, string);
                //@ close <std::option::Option<&'a str>>.own(t, std::option::Option::Some(string));
                //@ close_points_to(self);
                //@ assert *self |-> ?s1;
                //@ close SplitInternal_inv::<'a, P>(t, s1, hay, hb, front, back);
                return Some(string);
            }
        }

        //@ close_points_to(self);
        //@ assert *self |-> ?s1;
        //@ close SplitInternal_inv::<'a, P>(t, s1, hay, hb, front, back);
        //@ close <std::option::Option<&'a str>>.own(t, std::option::Option::None);
        None
    }

    #[inline]
    unsafe fn next(&mut self) -> Option<&'a str>
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?s0 &*& SplitInternal_inv::<'a, P>(t, s0, ?hay, ?hb, ?front, ?back) &*&
        back == hay.len() || is_double_ended_searcher::<'a, P>();
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?s1 &*& SplitInternal_inv::<'a, P>(t, s1, hay, hb, _, back) &*& s0.start <= s1.start &*& s1.end == s0.end &*&
        <std::option::Option<&'a str>>.own(t, result);
    @*/
    // The searcher's methods can panic (user code). `start` and `end` haven't changed then: no piece was taken. In `get_end`, `finished` is set.
    /*@
    on_unwind_ens
        panicked_at::<SplitInternal<'a, P>>(self, ?site) &*&
        s0.start <= s0.end &*& s0.end <= hay.len() &*& is_char_boundary(hb, s0.start) == true &*& is_char_boundary(hb, s0.end) == true &*&
        match site {
            in_haystack =>
                (*self).start |-> s0.start &*& (*self).end |-> s0.end &*& (*self).allow_trailing_empty |-> s0.allow_trailing_empty &*& (*self).finished |-> false &*&
                struct_SplitInternal_padding::<'a, P>(self) &*& ref_initialized::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?rm) &*&
                std::str::pattern::Searcher_ref_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, rm, &(*self).matcher, ?id, 1) &*&
                std::str::pattern::Searcher_shared_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, &(*self).matcher, id),
            in_next_match =>
                (*self).start |-> s0.start &*& (*self).end |-> s0.end &*& (*self).allow_trailing_empty |-> s0.allow_trailing_empty &*& (*self).finished |-> false &*&
                struct_SplitInternal_padding::<'a, P>(self) &*& ref_mut_end_token::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?pn, ?pm) &*& ref_mut_end_token::< <P as std::str::pattern::Pattern<'a>>::Searcher>(pm, &(*self).matcher),
            in_get_end =>
                ref_mut_end_token::<SplitInternal<'a, P>>(?p, self) &*&
                (*p).start |-> s0.start &*& (*p).end |-> s0.end &*& (*p).allow_trailing_empty |-> s0.allow_trailing_empty &*& (*p).finished |-> true &*&
                struct_SplitInternal_padding::<'a, P>(p) &*& ref_initialized::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?rm) &*&
                std::str::pattern::Searcher_ref_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, rm, &(*p).matcher, ?id, 1) &*&
                std::str::pattern::Searcher_shared_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, &(*p).matcher, id) &*&
                [?qp](hay as *u8)[..hay.len()] |-> hb &*& str_utf8_token('a, hay, hb, qp, q/2),
            in_recursion => false
        };
    @*/
    {
        //@ open SplitInternal_inv::<'a, P>(t, s0, hay, hb, front, back);
        //@ open_points_to(self);
        if self.finished {
            //@ close_points_to(self);
            //@ close SplitInternal_inv::<'a, P>(t, s0, hay, hb, front, back);
            //@ close <std::option::Option<&'a str>>.own(t, std::option::Option::None);
            return None;
        }

        //@ let sx = &(*self).matcher;
        //@ std::str::pattern::share_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(sx);
        //@ let rm = precreate_ref(sx);
        //@ std::str::pattern::init_ref_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(rm);
        //@ close panicked_at::<SplitInternal<'a, P>>(self, in_haystack);
        let haystack = haystack__VeriFast_wrapper/*@::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher, 'a>@*/(&self.matcher);
        //@ open panicked_at::<SplitInternal<'a, P>>(self, _);
        //@ std::str::pattern::end_ref_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(rm);
        //@ std::str::pattern::unshare_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(sx);
        //@ close panicked_at::<SplitInternal<'a, P>>(self, in_next_match);
        match next_match__VeriFast_wrapper/*@::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher, 'a>@*/(&mut self.matcher) {
            // SAFETY: `Searcher` guarantees that:
            // - `a` and `b` lie on unicode boundaries.
            // - `a <= b <= haystack().len()` is satisfied.
            Some((a, b)) => unsafe {
                //@ open panicked_at::<SplitInternal<'a, P>>(self, _);
                //@ let qp = open_str_utf8('a, hay, hb, q);
                let elt = haystack.get_unchecked(self.start..a);
                //@ close_str_utf8_parts('a, hay, hb, s0.start, a);
                //@ str_window_share('a, t, hay, hb, s0.start, a, elt);
                //@ close Shared_ref_own::<'a, str>()(t, elt);
                //@ close <std::option::Option<&'a str>>.own(t, std::option::Option::Some(elt));
                self.start = b;
                //@ close_points_to(self);
                //@ assert *self |-> ?s2;
                //@ close SplitInternal_inv::<'a, P>(t, s2, hay, hb, b, back);
                Some(elt)
            },
            None => {
                //@ open panicked_at::<SplitInternal<'a, P>>(self, _);
                //@ close_points_to(self);
                //@ assert *self |-> ?s2;
                //@ close SplitInternal_inv::<'a, P>(t, s2, hay, hb, front, back);
                //@ close panicked_at::<SplitInternal<'a, P>>(self, in_get_end);
                let r = self.get_end();
                //@ open panicked_at::<SplitInternal<'a, P>>(self, _);
                //@ end_ref_mut_::<SplitInternal<'a, P>>();
                r
            }
        }
    }

    #[inline]
    unsafe fn next_inclusive(&mut self) -> Option<&'a str>
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?s0 &*& SplitInternal_inv::<'a, P>(t, s0, ?hay, ?hb, ?front, ?back) &*&
        back == hay.len() || is_double_ended_searcher::<'a, P>();
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?s1 &*& SplitInternal_inv::<'a, P>(t, s1, hay, hb, _, back) &*& s0.start <= s1.start &*& s1.end == s0.end &*&
        <std::option::Option<&'a str>>.own(t, result);
    @*/
    // The searcher's methods can panic (user code). `start` and `end` haven't changed then: no piece was taken. In `get_end`, `finished` is set.
    /*@
    on_unwind_ens
        panicked_at::<SplitInternal<'a, P>>(self, ?site) &*&
        s0.start <= s0.end &*& s0.end <= hay.len() &*& is_char_boundary(hb, s0.start) == true &*& is_char_boundary(hb, s0.end) == true &*&
        match site {
            in_haystack =>
                (*self).start |-> s0.start &*& (*self).end |-> s0.end &*& (*self).allow_trailing_empty |-> s0.allow_trailing_empty &*& (*self).finished |-> false &*&
                struct_SplitInternal_padding::<'a, P>(self) &*& ref_initialized::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?rm) &*&
                std::str::pattern::Searcher_ref_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, rm, &(*self).matcher, ?id, 1) &*&
                std::str::pattern::Searcher_shared_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, &(*self).matcher, id),
            in_next_match =>
                (*self).start |-> s0.start &*& (*self).end |-> s0.end &*& (*self).allow_trailing_empty |-> s0.allow_trailing_empty &*& (*self).finished |-> false &*&
                struct_SplitInternal_padding::<'a, P>(self) &*& ref_mut_end_token::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?pn, ?pm) &*& ref_mut_end_token::< <P as std::str::pattern::Pattern<'a>>::Searcher>(pm, &(*self).matcher),
            in_get_end =>
                ref_mut_end_token::<SplitInternal<'a, P>>(?p, self) &*&
                (*p).start |-> s0.start &*& (*p).end |-> s0.end &*& (*p).allow_trailing_empty |-> s0.allow_trailing_empty &*& (*p).finished |-> true &*&
                struct_SplitInternal_padding::<'a, P>(p) &*& ref_initialized::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?rm) &*&
                std::str::pattern::Searcher_ref_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, rm, &(*p).matcher, ?id, 1) &*&
                std::str::pattern::Searcher_shared_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, &(*p).matcher, id) &*&
                [?qp](hay as *u8)[..hay.len()] |-> hb &*& str_utf8_token('a, hay, hb, qp, q/2),
            in_recursion => false
        };
    @*/
    {
        //@ open SplitInternal_inv::<'a, P>(t, s0, hay, hb, front, back);
        //@ open_points_to(self);
        if self.finished {
            //@ close_points_to(self);
            //@ close SplitInternal_inv::<'a, P>(t, s0, hay, hb, front, back);
            //@ close <std::option::Option<&'a str>>.own(t, std::option::Option::None);
            return None;
        }

        //@ let sx = &(*self).matcher;
        //@ std::str::pattern::share_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(sx);
        //@ let rm = precreate_ref(sx);
        //@ std::str::pattern::init_ref_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(rm);
        //@ close panicked_at::<SplitInternal<'a, P>>(self, in_haystack);
        let haystack = haystack__VeriFast_wrapper/*@::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher, 'a>@*/(&self.matcher);
        //@ open panicked_at::<SplitInternal<'a, P>>(self, _);
        //@ std::str::pattern::end_ref_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(rm);
        //@ std::str::pattern::unshare_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(sx);
        //@ close panicked_at::<SplitInternal<'a, P>>(self, in_next_match);
        match next_match__VeriFast_wrapper/*@::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher, 'a>@*/(&mut self.matcher) {
            // SAFETY: `Searcher` guarantees that:
            // - `b` lies on unicode boundary.
            // - `self.start` is either the start of the original string,
            // or `b` was assigned to it, so it also lies on unicode boundary.
            // - `self.start <= b <= haystack().len()` is satisfied.
            Some((_, b)) => unsafe {
                //@ open panicked_at::<SplitInternal<'a, P>>(self, _);
                //@ let qp = open_str_utf8('a, hay, hb, q);
                let elt = haystack.get_unchecked(self.start..b);
                //@ close_str_utf8_parts('a, hay, hb, s0.start, b);
                //@ str_window_share('a, t, hay, hb, s0.start, b, elt);
                //@ close Shared_ref_own::<'a, str>()(t, elt);
                //@ close <std::option::Option<&'a str>>.own(t, std::option::Option::Some(elt));
                self.start = b;
                //@ close_points_to(self);
                //@ assert *self |-> ?s2;
                //@ close SplitInternal_inv::<'a, P>(t, s2, hay, hb, b, back);
                Some(elt)
            },
            None => {
                //@ open panicked_at::<SplitInternal<'a, P>>(self, _);
                //@ close_points_to(self);
                //@ assert *self |-> ?s2;
                //@ close SplitInternal_inv::<'a, P>(t, s2, hay, hb, front, back);
                //@ close panicked_at::<SplitInternal<'a, P>>(self, in_get_end);
                let r = self.get_end();
                //@ open panicked_at::<SplitInternal<'a, P>>(self, _);
                //@ end_ref_mut_::<SplitInternal<'a, P>>();
                r
            }
        }
    }

    #[inline]
    unsafe fn next_back(&mut self) -> Option<&'a str>
    where
        P::Searcher<'a>: ReverseSearcher<'a>,
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?s0 &*& SplitInternal_inv::<'a, P>(t, s0, ?hay, ?hb, ?front, ?back) &*&
        front == 0 || is_double_ended_searcher::<'a, P>();
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?s1 &*& SplitInternal_inv::<'a, P>(t, s1, hay, hb, front, _) &*& s1.start == s0.start &*& s1.end <= s0.end &*& s0.finished || s1.allow_trailing_empty &*&
        <std::option::Option<&'a str>>.own(t, result);
    @*/
    // The searcher's methods can panic (user code). `start` hasn't changed then. `end` can only have moved inwards, to a char boundary, if
    // the first of the two searches for a trailing empty piece was done. `finished` is not set.
    /*@
    on_unwind_ens
        panicked_at::<SplitInternal<'a, P>>(self, ?site) &*&
        s0.start <= s0.end &*& s0.end <= hay.len() &*& is_char_boundary(hb, s0.start) == true &*&
        match site {
            in_haystack =>
                (*self).start |-> s0.start &*& (*self).end |-> ?e &*& (*self).allow_trailing_empty |-> true &*& (*self).finished |-> false &*&
                s0.start <= e &*& e <= s0.end &*& is_char_boundary(hb, e) == true &*& !s0.allow_trailing_empty || e == s0.end &*&
                struct_SplitInternal_padding::<'a, P>(self) &*& ref_initialized::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?rm) &*&
                std::str::pattern::Searcher_ref_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, rm, &(*self).matcher, ?id, 1) &*&
                std::str::pattern::Searcher_shared_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, &(*self).matcher, id),
            in_next_match =>
                (*self).start |-> s0.start &*& (*self).end |-> ?e &*& (*self).allow_trailing_empty |-> true &*& (*self).finished |-> false &*&
                s0.start <= e &*& e <= s0.end &*& is_char_boundary(hb, e) == true &*& !s0.allow_trailing_empty || e == s0.end &*&
                struct_SplitInternal_padding::<'a, P>(self) &*& ref_mut_end_token::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?pm, &(*self).matcher) &*& ref_mut_end_token::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?pn, pm),
            in_get_end => false,
            in_recursion =>
                s0.allow_trailing_empty == false &*&
                ref_mut_end_token::<SplitInternal<'a, P>>(?p, self) &*& panicked_at::<SplitInternal<'a, P>>(p, ?site1) &*&
                (*p).start |-> s0.start &*& (*p).end |-> s0.end &*& (*p).allow_trailing_empty |-> true &*& (*p).finished |-> false &*&
                is_char_boundary(hb, s0.end) == true &*& struct_SplitInternal_padding::<'a, P>(p) &*&
                match site1 {
                    in_haystack =>
                        ref_initialized::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?rm) &*&
                        std::str::pattern::Searcher_ref_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, rm, &(*p).matcher, ?id, 1) &*&
                        std::str::pattern::Searcher_shared_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, &(*p).matcher, id),
                    in_next_match => ref_mut_end_token::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?pm, &(*p).matcher) &*& ref_mut_end_token::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?pn, pm),
                    in_get_end => false,
                    in_recursion => false
                }
        };
    @*/
    {
        //@ open SplitInternal_inv::<'a, P>(t, s0, hay, hb, front, back);
        //@ open_points_to(self);
        if self.finished {
            //@ close_points_to(self);
            //@ close SplitInternal_inv::<'a, P>(t, s0, hay, hb, front, back);
            //@ close <std::option::Option<&'a str>>.own(t, std::option::Option::None);
            return None;
        }

        if !self.allow_trailing_empty {
            self.allow_trailing_empty = true;
            //@ close_points_to(self);
            //@ assert *self |-> ?s_rec;
            //@ close SplitInternal_inv::<'a, P>(t, s_rec, hay, hb, front, back);
            //@ close panicked_at::<SplitInternal<'a, P>>(self, in_recursion);
            let r = self.next_back();
            //@ open panicked_at::<SplitInternal<'a, P>>(self, _);
            //@ end_ref_mut_::<SplitInternal<'a, P>>();
            if let Some(elt) = r {
                // `is_empty` asks for the bytes of `elt` (G338). They are shared for `'a`, whose token the contract holds.
                //@ open <std::option::Option<&'a str>>.own(t, r);
                //@ open Shared_ref_own::<'a, str>()(t, elt);
                //@ str_share_to_str_utf8('a, t, elt, q);
                //@ close Shared_ref_own::<'a, str>()(t, elt);
                //@ close <std::option::Option<&'a str>>.own(t, r);
                //@ assert [_]str_utf8('a, elt, ?eb);
                //@ let qe = open_str_utf8('a, elt, eb, q);
                if !elt.is_empty() {
                    //@ open str_utf8_token('a, elt, eb, qe, q);
                    //@ close [qe]mk_array::<u8>(elt as *u8, elt.len(), eb)();
                    //@ close_frac_borrow(qe, mk_array(elt as *u8, elt.len(), eb));
                    return Some(elt);
                }
                //@ open str_utf8_token('a, elt, eb, qe, q);
                //@ close [qe]mk_array::<u8>(elt as *u8, elt.len(), eb)();
                //@ close_frac_borrow(qe, mk_array(elt as *u8, elt.len(), eb));
            }
            //@ leak <std::option::Option<&'a str>>.own(t, _);
            //@ open_points_to(self);
            if self.finished {
                //@ close_points_to(self);
                //@ close <std::option::Option<&'a str>>.own(t, std::option::Option::None);
                return None;
            }
            //@ close_points_to(self);
        } else {
            //@ close_points_to(self);
            //@ close SplitInternal_inv::<'a, P>(t, s0, hay, hb, front, back);
        }

        //@ assert SplitInternal_inv::<'a, P>(t, ?s3, hay, hb, front, ?back3);
        //@ open SplitInternal_inv::<'a, P>(t, s3, hay, hb, front, back3);
        //@ open_points_to(self);
        //@ let sx = &(*self).matcher;
        //@ std::str::pattern::share_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(sx);
        //@ let rm = precreate_ref(sx);
        //@ std::str::pattern::init_ref_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(rm);
        //@ close panicked_at::<SplitInternal<'a, P>>(self, in_haystack);
        let haystack = haystack_rev__VeriFast_wrapper/*@::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher, 'a>@*/(&self.matcher);
        //@ open panicked_at::<SplitInternal<'a, P>>(self, _);
        //@ std::str::pattern::end_ref_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(rm);
        //@ std::str::pattern::unshare_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(sx);
        //@ close panicked_at::<SplitInternal<'a, P>>(self, in_next_match);
        match next_match_back__VeriFast_wrapper/*@::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher, 'a>@*/(&mut self.matcher) {
            // SAFETY: `Searcher` guarantees that:
            // - `a` and `b` lie on unicode boundaries.
            // - `self.end` is either the end of the original string,
            // or `a` was assigned to it, so it also lies on unicode boundary.
            // - `a <= b <= haystack().len()` is satisfied.
            Some((a, b)) => unsafe {
                //@ open panicked_at::<SplitInternal<'a, P>>(self, _);
                //@ let qp = open_str_utf8('a, hay, hb, q);
                let elt = haystack.get_unchecked(b..self.end);
                //@ close_str_utf8_parts('a, hay, hb, b, s3.end);
                //@ str_window_share('a, t, hay, hb, b, s3.end, elt_1);
                //@ close Shared_ref_own::<'a, str>()(t, elt_1);
                //@ close <std::option::Option<&'a str>>.own(t, std::option::Option::Some(elt_1));
                self.end = a;
                //@ close_points_to(self);
                //@ assert *self |-> ?s2;
                //@ close SplitInternal_inv::<'a, P>(t, s2, hay, hb, front, _);
                Some(elt)
            },
            // SAFETY: `self.start` and `self.end` always lie on unicode boundaries.
            None => unsafe {
                //@ open panicked_at::<SplitInternal<'a, P>>(self, _);
                self.finished = true;
                //@ let qp = open_str_utf8('a, hay, hb, q);
                let rest = haystack.get_unchecked(self.start..self.end);
                //@ close_str_utf8_parts('a, hay, hb, s3.start, s3.end);
                //@ str_window_share('a, t, hay, hb, s3.start, s3.end, rest);
                //@ close Shared_ref_own::<'a, str>()(t, rest);
                //@ close <std::option::Option<&'a str>>.own(t, std::option::Option::Some(rest));
                //@ close_points_to(self);
                //@ assert *self |-> ?s2;
                //@ close SplitInternal_inv::<'a, P>(t, s2, hay, hb, front, back3);
                Some(rest)
            },
        }
    }

    #[inline]
    unsafe fn next_back_inclusive(&mut self) -> Option<&'a str>
    where
        P::Searcher<'a>: ReverseSearcher<'a>,
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?s0 &*& SplitInternal_inv::<'a, P>(t, s0, ?hay, ?hb, ?front, ?back) &*&
        front == 0 || is_double_ended_searcher::<'a, P>();
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?s1 &*& SplitInternal_inv::<'a, P>(t, s1, hay, hb, front, _) &*& s1.start == s0.start &*& s1.end <= s0.end &*& s0.finished || s1.allow_trailing_empty &*&
        <std::option::Option<&'a str>>.own(t, result);
    @*/
    // The searcher's methods can panic (user code). `start` hasn't changed then. `end` can only have moved inwards, to a char boundary, if
    // the first of the two searches for a trailing empty piece was done. `finished` is not set.
    /*@
    on_unwind_ens
        panicked_at::<SplitInternal<'a, P>>(self, ?site) &*&
        s0.start <= s0.end &*& s0.end <= hay.len() &*& is_char_boundary(hb, s0.start) == true &*&
        match site {
            in_haystack =>
                (*self).start |-> s0.start &*& (*self).end |-> ?e &*& (*self).allow_trailing_empty |-> true &*& (*self).finished |-> false &*&
                s0.start <= e &*& e <= s0.end &*& is_char_boundary(hb, e) == true &*& !s0.allow_trailing_empty || e == s0.end &*&
                struct_SplitInternal_padding::<'a, P>(self) &*& ref_initialized::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?rm) &*&
                std::str::pattern::Searcher_ref_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, rm, &(*self).matcher, ?id, 1) &*&
                std::str::pattern::Searcher_shared_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, &(*self).matcher, id),
            in_next_match =>
                (*self).start |-> s0.start &*& (*self).end |-> ?e &*& (*self).allow_trailing_empty |-> true &*& (*self).finished |-> false &*&
                s0.start <= e &*& e <= s0.end &*& is_char_boundary(hb, e) == true &*& !s0.allow_trailing_empty || e == s0.end &*&
                struct_SplitInternal_padding::<'a, P>(self) &*& ref_mut_end_token::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?pm, &(*self).matcher) &*& ref_mut_end_token::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?pn, pm),
            in_get_end => false,
            in_recursion =>
                s0.allow_trailing_empty == false &*&
                ref_mut_end_token::<SplitInternal<'a, P>>(?p, self) &*& panicked_at::<SplitInternal<'a, P>>(p, ?site1) &*&
                (*p).start |-> s0.start &*& (*p).end |-> s0.end &*& (*p).allow_trailing_empty |-> true &*& (*p).finished |-> false &*&
                is_char_boundary(hb, s0.end) == true &*& struct_SplitInternal_padding::<'a, P>(p) &*&
                match site1 {
                    in_haystack =>
                        ref_initialized::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?rm) &*&
                        std::str::pattern::Searcher_ref_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, rm, &(*p).matcher, ?id, 1) &*&
                        std::str::pattern::Searcher_shared_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, &(*p).matcher, id),
                    in_next_match => ref_mut_end_token::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?pm, &(*p).matcher) &*& ref_mut_end_token::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?pn, pm),
                    in_get_end => false,
                    in_recursion => false
                }
        };
    @*/
    {
        //@ open SplitInternal_inv::<'a, P>(t, s0, hay, hb, front, back);
        //@ open_points_to(self);
        if self.finished {
            //@ close_points_to(self);
            //@ close SplitInternal_inv::<'a, P>(t, s0, hay, hb, front, back);
            //@ close <std::option::Option<&'a str>>.own(t, std::option::Option::None);
            return None;
        }

        if !self.allow_trailing_empty {
            self.allow_trailing_empty = true;
            //@ close_points_to(self);
            //@ assert *self |-> ?s_rec;
            //@ close SplitInternal_inv::<'a, P>(t, s_rec, hay, hb, front, back);
            //@ close panicked_at::<SplitInternal<'a, P>>(self, in_recursion);
            let r = self.next_back_inclusive();
            //@ open panicked_at::<SplitInternal<'a, P>>(self, _);
            //@ end_ref_mut_::<SplitInternal<'a, P>>();
            if let Some(elt) = r {
                // `is_empty` asks for the bytes of `elt` (G338). They are shared for `'a`, whose token the contract holds.
                //@ open <std::option::Option<&'a str>>.own(t, r);
                //@ open Shared_ref_own::<'a, str>()(t, elt);
                //@ str_share_to_str_utf8('a, t, elt, q);
                //@ close Shared_ref_own::<'a, str>()(t, elt);
                //@ close <std::option::Option<&'a str>>.own(t, r);
                //@ assert [_]str_utf8('a, elt, ?eb);
                //@ let qe = open_str_utf8('a, elt, eb, q);
                if !elt.is_empty() {
                    //@ open str_utf8_token('a, elt, eb, qe, q);
                    //@ close [qe]mk_array::<u8>(elt as *u8, elt.len(), eb)();
                    //@ close_frac_borrow(qe, mk_array(elt as *u8, elt.len(), eb));
                    return Some(elt);
                }
                //@ open str_utf8_token('a, elt, eb, qe, q);
                //@ close [qe]mk_array::<u8>(elt as *u8, elt.len(), eb)();
                //@ close_frac_borrow(qe, mk_array(elt as *u8, elt.len(), eb));
            }
            //@ leak <std::option::Option<&'a str>>.own(t, _);
            //@ open_points_to(self);
            if self.finished {
                //@ close_points_to(self);
                //@ close <std::option::Option<&'a str>>.own(t, std::option::Option::None);
                return None;
            }
            //@ close_points_to(self);
        } else {
            //@ close_points_to(self);
            //@ close SplitInternal_inv::<'a, P>(t, s0, hay, hb, front, back);
        }

        //@ assert SplitInternal_inv::<'a, P>(t, ?s3, hay, hb, front, ?back3);
        //@ open SplitInternal_inv::<'a, P>(t, s3, hay, hb, front, back3);
        //@ open_points_to(self);
        //@ let sx = &(*self).matcher;
        //@ std::str::pattern::share_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(sx);
        //@ let rm = precreate_ref(sx);
        //@ std::str::pattern::init_ref_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(rm);
        //@ close panicked_at::<SplitInternal<'a, P>>(self, in_haystack);
        let haystack = haystack_rev__VeriFast_wrapper/*@::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher, 'a>@*/(&self.matcher);
        //@ open panicked_at::<SplitInternal<'a, P>>(self, _);
        //@ std::str::pattern::end_ref_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(rm);
        //@ std::str::pattern::unshare_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(sx);
        //@ close panicked_at::<SplitInternal<'a, P>>(self, in_next_match);
        match next_match_back__VeriFast_wrapper/*@::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher, 'a>@*/(&mut self.matcher) {
            // SAFETY: `Searcher` guarantees that:
            // - `b` lies on unicode boundary.
            // - self.end is either the end of the original string,
            // or `b` was assigned to it, so it also lies on unicode boundary.
            // - `self.end <= b <= haystack.len()` is satisfied.
            Some((_, b)) => unsafe {
                //@ open panicked_at::<SplitInternal<'a, P>>(self, _);
                //@ let qp = open_str_utf8('a, hay, hb, q);
                let elt = haystack.get_unchecked(b..self.end);
                //@ close_str_utf8_parts('a, hay, hb, b, s3.end);
                //@ str_window_share('a, t, hay, hb, b, s3.end, elt_1);
                //@ close Shared_ref_own::<'a, str>()(t, elt_1);
                //@ close <std::option::Option<&'a str>>.own(t, std::option::Option::Some(elt_1));
                self.end = b;
                //@ close_points_to(self);
                //@ assert *self |-> ?s2;
                //@ close SplitInternal_inv::<'a, P>(t, s2, hay, hb, front, _);
                Some(elt)
            },
            // SAFETY: self.start is either the start of the original string,
            // or start of a substring that represents the part of the string that hasn't
            // iterated yet. Either way, it is guaranteed to lie on unicode boundary.
            // self.end is either the end of the original string,
            // or `b` was assigned to it, so it also lies on unicode boundary.
            None => unsafe {
                //@ open panicked_at::<SplitInternal<'a, P>>(self, _);
                self.finished = true;
                //@ let qp = open_str_utf8('a, hay, hb, q);
                let rest = haystack.get_unchecked(self.start..self.end);
                //@ close_str_utf8_parts('a, hay, hb, s3.start, s3.end);
                //@ str_window_share('a, t, hay, hb, s3.start, s3.end, rest);
                //@ close Shared_ref_own::<'a, str>()(t, rest);
                //@ close <std::option::Option<&'a str>>.own(t, std::option::Option::Some(rest));
                //@ close_points_to(self);
                //@ assert *self |-> ?s2;
                //@ close SplitInternal_inv::<'a, P>(t, s2, hay, hb, front, back3);
                Some(rest)
            },
        }
    }

    #[inline]
    // Any part of the shared iterator will do, so several users of one `&` can call it, on one thread or, for a Sync searcher, on several.
    unsafe fn remainder(&self) -> Option<&'a str>
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*& [?g]ref_initialized(self) &*&
        SplitInternal_ref::<'a, P>(t, self, ?f, ?id, ?start, ?end, ?allow, ?finished, ?hay, ?hb, ?front, ?back);
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*& [g]ref_initialized(self) &*&
        SplitInternal_ref::<'a, P>(t, self, f, id, start, end, allow, finished, hay, hb, front, back) &*&
        <std::option::Option<&'a str>>.own(t, result);
    @*/
    // Only `haystack`, which is user code, can panic. The fields haven't changed then.
    /*@
    on_unwind_ens
        [f](*self).start |-> start &*& [f](*self).end |-> end &*& [f](*self).allow_trailing_empty |-> allow &*& [f](*self).finished |-> finished &*&
        start <= end &*& end <= hay.len() &*& is_char_boundary(hb, start) == true &*& is_char_boundary(hb, end) == true &*&
        [?qp](hay as *u8)[..hay.len()] |-> hb &*& str_utf8_token('a, hay, hb, qp, q/2) &*&
        [g]ref_initialized(&(*self).start) &*& [g]ref_initialized(&(*self).end) &*& [g]ref_initialized(&(*self).matcher) &*&
        [g]ref_initialized(&(*self).allow_trailing_empty) &*& [g]ref_initialized(&(*self).finished) &*& [g]ref_padding_initialized(self);
    @*/
    {
        //@ open SplitInternal_ref::<'a, P>(t, self, f, id, start, end, allow, finished, hay, hb, front, back);
        // `Self::get_end` doesn't change `self.start`
        if self.finished {
            //@ close SplitInternal_ref::<'a, P>(t, self, f, id, start, end, allow, finished, hay, hb, front, back);
            //@ close <std::option::Option<&'a str>>.own(t, std::option::Option::None);
            return None;
        }

        //@ open_ref_initialized_SplitInternal(self);
        //@ reborrow_ref_(&(*self).matcher);
        //@ let qp = open_str_utf8('a, hay, hb, q/2); // haystack needs the other half
        // SAFETY: `self.start` and `self.end` always lie on unicode boundaries.
        let elt = unsafe { haystack__VeriFast_wrapper/*@::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher, 'a>@*/(&self.matcher).get_unchecked(self.start..self.end) };
        //@ close_ref_initialized_SplitInternal(self);
        //@ close_str_utf8_parts('a, hay, hb, start, end);
        //@ str_window_share('a, t, hay, hb, start, end, elt);
        //@ close Shared_ref_own::<'a, str>()(t, elt);
        //@ close <std::option::Option<&'a str>>.own(t, std::option::Option::Some(elt));
        //@ close SplitInternal_ref::<'a, P>(t, self, f, id, start, end, allow, finished, hay, hb, front, back);
        Some(elt)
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
        unsafe { self.0.remainder() }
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
        unsafe { self.0.remainder() }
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
        unsafe { self.0.remainder() }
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
        unsafe { self.0.remainder() }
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
                unsafe { self.iter.get_end() }
            }
            _ => {
                self.count -= 1;
                unsafe { self.iter.next() }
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
                unsafe { self.iter.get_end() }
            }
            _ => {
                self.count -= 1;
                unsafe { self.iter.next_back() }
            }
        }
    }

    #[inline]
    fn remainder(&self) -> Option<&'a str> {
        unsafe { self.iter.remainder() }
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
        unsafe { self.0.remainder() }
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
        unsafe { self.0.remainder() }
    }
}

derive_pattern_clone! {
    clone MatchIndicesInternal
    with |s| MatchIndicesInternal(s.0.clone())
}

pub(super) struct MatchIndicesInternal<'a, P: Pattern>(pub(super) P::Searcher<'a>);

/*@

// Challenge 22, the invariant of MatchIndicesInternal and MatchesInternal: a searcher over a shared str.
pred Searcher_inv<'a, P>(t: thread_id_t, m: <P as std::str::pattern::Pattern<'a>>::Searcher, haystack: *str, hb: list<u8>, front: usize, back: usize) =
    std::str::pattern::Searcher_state::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, m, haystack, hb, front, back) &*&
    [_]str_utf8('a, haystack, hb) &*& 0 <= front &*& back <= haystack.len();

@*/

impl<'a, P> fmt::Debug for MatchIndicesInternal<'a, P>
where
    P: Pattern<Searcher<'a>: fmt::Debug>,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("MatchIndicesInternal").field(&self.0).finish()
    }
}

impl<'a, P: Pattern> MatchIndicesInternal<'a, P> {
    // The closure of `next`
    unsafe fn next__VeriFast_closure<'b>(m: &'b P::Searcher<'a>, x: (usize, usize)) -> (usize, &'a str)
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*& [?g]ref_initialized(m) &*&
        [?f]std::str::pattern::Searcher_ref::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, m, ?id, ?hay, ?hb, ?front, ?back) &*& [_]str_utf8('a, hay, hb) &*&
        0 <= x.0 &*& x.0 <= x.1 &*& x.1 <= hay.len() &*& is_char_boundary(hb, x.0) == true &*& is_char_boundary(hb, x.1) == true;
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*& [g]ref_initialized(m) &*&
        [f]std::str::pattern::Searcher_ref::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, m, id, hay, hb, front, back) &*&
        <(usize, &'a str)>.own(t, result);
    @*/
    // Only `haystack`, which is user code, can panic.
    //@ on_unwind_ens [g]ref_initialized(m);
    {
        let (start, end) = x;
        let h = haystack__VeriFast_wrapper/*@::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher, 'b>@*/(&*m);
        //@ let qp = open_str_utf8('a, hay, hb, q);
        let elt = h.get_unchecked(start..end);
        //@ close_str_utf8_parts('a, hay, hb, start, end);
        //@ str_window_share('a, t, hay, hb, start, end, elt);
        //@ close Shared_ref_own::<'a, str>()(t, elt);
        //@ close usize_own(t, start);
        //@ close_tuple_2_own::<usize, &'a str>(t, std_tuple_2_::<usize, &'a str> { 0: start, 1: elt });
        (start, elt)
    }

    #[inline]
    unsafe fn next(&mut self) -> Option<(usize, &'a str)>
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?s0 &*& Searcher_inv::<'a, P>(t, s0.0, ?hay, ?hb, ?front, ?back) &*&
        back == hay.len() || is_double_ended_searcher::<'a, P>();
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?s1 &*& Searcher_inv::<'a, P>(t, s1.0, hay, hb, _, back) &*&
        <std::option::Option<(usize, &'a str)>>.own(t, result);
    @*/
    // The searcher's methods can panic (user code). In `haystack` (here `in_haystack`), the match just found is lost: the searcher is past it.
    /*@
    on_unwind_ens
        panicked_at::<MatchIndicesInternal<'a, P>>(self, ?site) &*&
        match site {
            in_haystack =>
                ref_initialized::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?rm) &*&
                std::str::pattern::Searcher_ref_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, rm, &(*self).0, ?id, 1) &*&
                std::str::pattern::Searcher_shared_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, &(*self).0, id),
            in_next_match => ref_mut_end_token::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?pn, ?pm) &*& ref_mut_end_token::< <P as std::str::pattern::Pattern<'a>>::Searcher>(pm, &(*self).0),
            in_get_end => false,
            in_recursion => false
        } &*& struct_MatchIndicesInternal_padding::<'a, P>(self);
    @*/
    {
        //@ open Searcher_inv::<'a, P>(t, s0.0, hay, hb, front, back);
        //@ open_points_to(self);
        // SAFETY: `Searcher` guarantees that `start` and `end` lie on unicode boundaries.
        //@ close panicked_at::<MatchIndicesInternal<'a, P>>(self, in_next_match);
        let r = next_match__VeriFast_wrapper/*@::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher, 'a>@*/(&mut self.0);
        //@ open panicked_at::<MatchIndicesInternal<'a, P>>(self, _);
        //@ let sx = &(*self).0;
        //@ std::str::pattern::share_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(sx);
        //@ let rm = precreate_ref(sx);
        //@ std::str::pattern::init_ref_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(rm);
        let m = &self.0; // where the original's closure captures it
        match r {
            None => {
                //@ std::str::pattern::end_ref_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(rm);
                //@ std::str::pattern::unshare_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(sx);
                //@ close_points_to(self);
                //@ assert *self |-> ?s1;
                //@ close Searcher_inv::<'a, P>(t, s1.0, hay, hb, front, back);
                //@ close <std::option::Option<(usize, &'a str)>>.own(t, std::option::Option::None);
                None
            }
            Some(x) => {
                //@ close panicked_at::<MatchIndicesInternal<'a, P>>(self, in_haystack);
                let y = Self::next__VeriFast_closure/*@::<'a, P, 'a>@*/(&*m, x);
                //@ open panicked_at::<MatchIndicesInternal<'a, P>>(self, _);
                //@ std::str::pattern::end_ref_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(rm);
                //@ std::str::pattern::unshare_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(sx);
                //@ close_points_to(self);
                //@ assert *self |-> ?s1;
                //@ close Searcher_inv::<'a, P>(t, s1.0, hay, hb, x.1, back);
                //@ close <std::option::Option<(usize, &'a str)>>.own(t, std::option::Option::Some(y));
                Some(y)
            }
        }
    }

    // The closure of `next_back`
    unsafe fn next_back__VeriFast_closure<'b>(m: &'b P::Searcher<'a>, x: (usize, usize)) -> (usize, &'a str)
    where
        P::Searcher<'a>: ReverseSearcher<'a>,
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*& [?g]ref_initialized(m) &*&
        [?f]std::str::pattern::Searcher_ref::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, m, ?id, ?hay, ?hb, ?front, ?back) &*& [_]str_utf8('a, hay, hb) &*&
        0 <= x.0 &*& x.0 <= x.1 &*& x.1 <= hay.len() &*& is_char_boundary(hb, x.0) == true &*& is_char_boundary(hb, x.1) == true;
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*& [g]ref_initialized(m) &*&
        [f]std::str::pattern::Searcher_ref::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, m, id, hay, hb, front, back) &*&
        <(usize, &'a str)>.own(t, result);
    @*/
    // Only `haystack`, which is user code, can panic.
    //@ on_unwind_ens [g]ref_initialized(m);
    {
        let (start, end) = x;
        let h = haystack_rev__VeriFast_wrapper/*@::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher, 'b>@*/(&*m);
        //@ let qp = open_str_utf8('a, hay, hb, q);
        let elt = h.get_unchecked(start..end);
        //@ close_str_utf8_parts('a, hay, hb, start, end);
        //@ str_window_share('a, t, hay, hb, start, end, elt);
        //@ close Shared_ref_own::<'a, str>()(t, elt);
        //@ close usize_own(t, start);
        //@ close_tuple_2_own::<usize, &'a str>(t, std_tuple_2_::<usize, &'a str> { 0: start, 1: elt });
        (start, elt)
    }

    #[inline]
    unsafe fn next_back(&mut self) -> Option<(usize, &'a str)>
    where
        P::Searcher<'a>: ReverseSearcher<'a>,
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?s0 &*& Searcher_inv::<'a, P>(t, s0.0, ?hay, ?hb, ?front, ?back) &*&
        front == 0 || is_double_ended_searcher::<'a, P>();
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?s1 &*& Searcher_inv::<'a, P>(t, s1.0, hay, hb, front, _) &*&
        <std::option::Option<(usize, &'a str)>>.own(t, result);
    @*/
    // The searcher's methods can panic (user code). In `haystack` (here `in_haystack`), the match just found is lost: the searcher is past it.
    /*@
    on_unwind_ens
        panicked_at::<MatchIndicesInternal<'a, P>>(self, ?site) &*&
        match site {
            in_haystack =>
                ref_initialized::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?rm) &*&
                std::str::pattern::Searcher_ref_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, rm, &(*self).0, ?id, 1) &*&
                std::str::pattern::Searcher_shared_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, &(*self).0, id),
            in_next_match => ref_mut_end_token::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?pn, ?pm) &*& ref_mut_end_token::< <P as std::str::pattern::Pattern<'a>>::Searcher>(pm, &(*self).0),
            in_get_end => false,
            in_recursion => false
        } &*& struct_MatchIndicesInternal_padding::<'a, P>(self);
    @*/
    {
        //@ open Searcher_inv::<'a, P>(t, s0.0, hay, hb, front, back);
        //@ open_points_to(self);
        // SAFETY: `Searcher` guarantees that `start` and `end` lie on unicode boundaries.
        //@ close panicked_at::<MatchIndicesInternal<'a, P>>(self, in_next_match);
        let r = next_match_back__VeriFast_wrapper/*@::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher, 'a>@*/(&mut self.0);
        //@ open panicked_at::<MatchIndicesInternal<'a, P>>(self, _);
        //@ let sx = &(*self).0;
        //@ std::str::pattern::share_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(sx);
        //@ let rm = precreate_ref(sx);
        //@ std::str::pattern::init_ref_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(rm);
        let m = &self.0; // where the original's closure captures it
        match r {
            None => {
                //@ std::str::pattern::end_ref_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(rm);
                //@ std::str::pattern::unshare_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(sx);
                //@ close_points_to(self);
                //@ assert *self |-> ?s1;
                //@ close Searcher_inv::<'a, P>(t, s1.0, hay, hb, front, back);
                //@ close <std::option::Option<(usize, &'a str)>>.own(t, std::option::Option::None);
                None
            }
            Some(x) => {
                //@ close panicked_at::<MatchIndicesInternal<'a, P>>(self, in_haystack);
                let y = Self::next_back__VeriFast_closure/*@::<'a, P, 'a>@*/(&*m, x);
                //@ open panicked_at::<MatchIndicesInternal<'a, P>>(self, _);
                //@ std::str::pattern::end_ref_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(rm);
                //@ std::str::pattern::unshare_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(sx);
                //@ close_points_to(self);
                //@ assert *self |-> ?s1;
                //@ close Searcher_inv::<'a, P>(t, s1.0, hay, hb, front, x.0);
                //@ close <std::option::Option<(usize, &'a str)>>.own(t, std::option::Option::Some(y));
                Some(y)
            }
        }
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
    // The closure of `next`
    unsafe fn next__VeriFast_closure<'b>(m: &'b P::Searcher<'a>, x: (usize, usize)) -> &'a str
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*& [?g]ref_initialized(m) &*&
        [?f]std::str::pattern::Searcher_ref::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, m, ?id, ?hay, ?hb, ?front, ?back) &*& [_]str_utf8('a, hay, hb) &*&
        0 <= x.0 &*& x.0 <= x.1 &*& x.1 <= hay.len() &*& is_char_boundary(hb, x.0) == true &*& is_char_boundary(hb, x.1) == true;
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*& [g]ref_initialized(m) &*&
        [f]std::str::pattern::Searcher_ref::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, m, id, hay, hb, front, back) &*&
        <&'a str>.own(t, result);
    @*/
    // Only `haystack`, which is user code, can panic.
    //@ on_unwind_ens [g]ref_initialized(m);
    {
        let (a, b) = x;
        let h = haystack__VeriFast_wrapper/*@::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher, 'b>@*/(&*m);
        //@ let qp = open_str_utf8('a, hay, hb, q);
        let elt = h.get_unchecked(a..b);
        //@ close_str_utf8_parts('a, hay, hb, a, b);
        //@ str_window_share('a, t, hay, hb, a, b, elt);
        //@ close Shared_ref_own::<'a, str>()(t, elt);
        elt
    }

    #[inline]
    unsafe fn next(&mut self) -> Option<&'a str>
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?s0 &*& Searcher_inv::<'a, P>(t, s0.0, ?hay, ?hb, ?front, ?back) &*&
        back == hay.len() || is_double_ended_searcher::<'a, P>();
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?s1 &*& Searcher_inv::<'a, P>(t, s1.0, hay, hb, _, back) &*&
        <std::option::Option<&'a str>>.own(t, result);
    @*/
    // The searcher's methods can panic (user code). In `haystack` (here `in_haystack`), the match just found is lost: the searcher is past it.
    /*@
    on_unwind_ens
        panicked_at::<MatchesInternal<'a, P>>(self, ?site) &*&
        match site {
            in_haystack =>
                ref_initialized::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?rm) &*&
                std::str::pattern::Searcher_ref_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, rm, &(*self).0, ?id, 1) &*&
                std::str::pattern::Searcher_shared_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, &(*self).0, id),
            in_next_match => ref_mut_end_token::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?pn, ?pm) &*& ref_mut_end_token::< <P as std::str::pattern::Pattern<'a>>::Searcher>(pm, &(*self).0),
            in_get_end => false,
            in_recursion => false
        } &*& struct_MatchesInternal_padding::<'a, P>(self);
    @*/
    {
        //@ open Searcher_inv::<'a, P>(t, s0.0, hay, hb, front, back);
        //@ open_points_to(self);
        // SAFETY: `Searcher` guarantees that `start` and `end` lie on unicode boundaries.
        //@ close panicked_at::<MatchesInternal<'a, P>>(self, in_next_match);
        let r = next_match__VeriFast_wrapper/*@::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher, 'a>@*/(&mut self.0);
        //@ open panicked_at::<MatchesInternal<'a, P>>(self, _);
        //@ let sx = &(*self).0;
        //@ std::str::pattern::share_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(sx);
        //@ let rm = precreate_ref(sx);
        //@ std::str::pattern::init_ref_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(rm);
        let m = &self.0; // where the original's closure captures it
        match r {
            None => {
                //@ std::str::pattern::end_ref_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(rm);
                //@ std::str::pattern::unshare_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(sx);
                //@ close_points_to(self);
                //@ assert *self |-> ?s1;
                //@ close Searcher_inv::<'a, P>(t, s1.0, hay, hb, front, back);
                //@ close <std::option::Option<&'a str>>.own(t, std::option::Option::None);
                None
            }
            Some(x) => {
                //@ close panicked_at::<MatchesInternal<'a, P>>(self, in_haystack);
                let y = Self::next__VeriFast_closure/*@::<'a, P, 'a>@*/(&*m, x);
                //@ open panicked_at::<MatchesInternal<'a, P>>(self, _);
                //@ std::str::pattern::end_ref_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(rm);
                //@ std::str::pattern::unshare_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(sx);
                //@ close_points_to(self);
                //@ assert *self |-> ?s1;
                //@ close Searcher_inv::<'a, P>(t, s1.0, hay, hb, x.1, back);
                //@ close <std::option::Option<&'a str>>.own(t, std::option::Option::Some(y));
                Some(y)
            }
        }
    }

    // The closure of `next_back`
    unsafe fn next_back__VeriFast_closure<'b>(m: &'b P::Searcher<'a>, x: (usize, usize)) -> &'a str
    where
        P::Searcher<'a>: ReverseSearcher<'a>,
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*& [?g]ref_initialized(m) &*&
        [?f]std::str::pattern::Searcher_ref::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, m, ?id, ?hay, ?hb, ?front, ?back) &*& [_]str_utf8('a, hay, hb) &*&
        0 <= x.0 &*& x.0 <= x.1 &*& x.1 <= hay.len() &*& is_char_boundary(hb, x.0) == true &*& is_char_boundary(hb, x.1) == true;
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*& [g]ref_initialized(m) &*&
        [f]std::str::pattern::Searcher_ref::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, m, id, hay, hb, front, back) &*&
        <&'a str>.own(t, result);
    @*/
    // Only `haystack`, which is user code, can panic.
    //@ on_unwind_ens [g]ref_initialized(m);
    {
        let (a, b) = x;
        let h = haystack_rev__VeriFast_wrapper/*@::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher, 'b>@*/(&*m);
        //@ let qp = open_str_utf8('a, hay, hb, q);
        let elt = h.get_unchecked(a..b);
        //@ close_str_utf8_parts('a, hay, hb, a, b);
        //@ str_window_share('a, t, hay, hb, a, b, elt);
        //@ close Shared_ref_own::<'a, str>()(t, elt);
        elt
    }

    #[inline]
    unsafe fn next_back(&mut self) -> Option<&'a str>
    where
        P::Searcher<'a>: ReverseSearcher<'a>,
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?s0 &*& Searcher_inv::<'a, P>(t, s0.0, ?hay, ?hb, ?front, ?back) &*&
        front == 0 || is_double_ended_searcher::<'a, P>();
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?s1 &*& Searcher_inv::<'a, P>(t, s1.0, hay, hb, front, _) &*&
        <std::option::Option<&'a str>>.own(t, result);
    @*/
    // The searcher's methods can panic (user code). In `haystack` (here `in_haystack`), the match just found is lost: the searcher is past it.
    /*@
    on_unwind_ens
        panicked_at::<MatchesInternal<'a, P>>(self, ?site) &*&
        match site {
            in_haystack =>
                ref_initialized::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?rm) &*&
                std::str::pattern::Searcher_ref_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, rm, &(*self).0, ?id, 1) &*&
                std::str::pattern::Searcher_shared_end_token::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, &(*self).0, id),
            in_next_match => ref_mut_end_token::< <P as std::str::pattern::Pattern<'a>>::Searcher>(?pn, ?pm) &*& ref_mut_end_token::< <P as std::str::pattern::Pattern<'a>>::Searcher>(pm, &(*self).0),
            in_get_end => false,
            in_recursion => false
        } &*& struct_MatchesInternal_padding::<'a, P>(self);
    @*/
    {
        //@ open Searcher_inv::<'a, P>(t, s0.0, hay, hb, front, back);
        //@ open_points_to(self);
        // SAFETY: `Searcher` guarantees that `start` and `end` lie on unicode boundaries.
        //@ close panicked_at::<MatchesInternal<'a, P>>(self, in_next_match);
        let r = next_match_back__VeriFast_wrapper/*@::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher, 'a>@*/(&mut self.0);
        //@ open panicked_at::<MatchesInternal<'a, P>>(self, _);
        //@ let sx = &(*self).0;
        //@ std::str::pattern::share_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(sx);
        //@ let rm = precreate_ref(sx);
        //@ std::str::pattern::init_ref_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(rm);
        let m = &self.0; // where the original's closure captures it
        match r {
            None => {
                //@ std::str::pattern::end_ref_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(rm);
                //@ std::str::pattern::unshare_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(sx);
                //@ close_points_to(self);
                //@ assert *self |-> ?s1;
                //@ close Searcher_inv::<'a, P>(t, s1.0, hay, hb, front, back);
                //@ close <std::option::Option<&'a str>>.own(t, std::option::Option::None);
                None
            }
            Some(x) => {
                //@ close panicked_at::<MatchesInternal<'a, P>>(self, in_haystack);
                let y = Self::next_back__VeriFast_closure/*@::<'a, P, 'a>@*/(&*m, x);
                //@ open panicked_at::<MatchesInternal<'a, P>>(self, _);
                //@ std::str::pattern::end_ref_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(rm);
                //@ std::str::pattern::unshare_Searcher::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(sx);
                //@ close_points_to(self);
                //@ assert *self |-> ?s1;
                //@ close Searcher_inv::<'a, P>(t, s1.0, hay, hb, front, x.0);
                //@ close <std::option::Option<&'a str>>.own(t, std::option::Option::Some(y));
                Some(y)
            }
        }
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
        unsafe { self.0.next() }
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
        unsafe { self.0.next_back() }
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
        unsafe { self.0.iter.remainder() }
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
        unsafe { self.0.next() }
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
        unsafe { self.0.next_back() }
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

/*@

// Challenge 22, invariant of SplitAsciiWhitespace (challenge assumption 4): the bytes not yet split are valid UTF-8.
pred<'a> <SplitAsciiWhitespace<'a>>.own(t, c) = [_]utf8_slice('a, c.inner.iter.iter.v, _);

lem SplitAsciiWhitespace_own_mono<'a0, 'a1>()
    req SplitAsciiWhitespace_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens SplitAsciiWhitespace_own::<'a1>(t, SplitAsciiWhitespace::<'a1> { inner: upcast(v.inner) });
{
    open <SplitAsciiWhitespace<'a0>>.own(t, v);
    iter::Map_upcast::<iter::Filter<slice::Split<'a0, u8, str::IsAsciiWhitespace>, str::BytesIsNotEmpty>, iter::Filter<slice::Split<'a1, u8, str::IsAsciiWhitespace>, str::BytesIsNotEmpty>, str::UnsafeBytesToStr, str::UnsafeBytesToStr>(v.inner);
    iter::Filter_upcast::<slice::Split<'a0, u8, str::IsAsciiWhitespace>, slice::Split<'a1, u8, str::IsAsciiWhitespace>, str::BytesIsNotEmpty, str::BytesIsNotEmpty>(v.inner.iter);
    slice::Split_upcast::<'a0, 'a1, u8, u8, str::IsAsciiWhitespace, str::IsAsciiWhitespace>(v.inner.iter.iter);
    utf8_slice_mono('a0, 'a1, v.inner.iter.iter.v, v.inner.iter.iter.v);
    close <SplitAsciiWhitespace<'a1>>.own(t, SplitAsciiWhitespace::<'a1> { inner: upcast(v.inner) });
}

lem SplitAsciiWhitespace_send<'a>(t1: thread_id_t)
    req SplitAsciiWhitespace_own::<'a>(?t0, ?v);
    ens SplitAsciiWhitespace_own::<'a>(t1, v);
{
    open <SplitAsciiWhitespace<'a>>.own(t0, v);
    close <SplitAsciiWhitespace<'a>>.own(t1, v);
}

// Shared SplitAsciiWhitespace: no interior mutability, so a fractured borrow of its points-to, plus the invariant (which is duplicable).
pred<'a> <SplitAsciiWhitespace<'a>>.share(k, t, l) =
    [_]exists::<SplitAsciiWhitespace<'a>>(?c) &*& [_]frac_borrow(k, mk_points_to(l, c)) &*& [_]utf8_slice('a, c.inner.iter.iter.v, _);

lem SplitAsciiWhitespace_share_mono<'a>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *SplitAsciiWhitespace<'a>)
    req lifetime_inclusion(k1, k) == true &*& [_]SplitAsciiWhitespace_share::<'a>(k, t, l);
    ens [_]SplitAsciiWhitespace_share::<'a>(k1, t, l);
{
    open SplitAsciiWhitespace_share::<'a>(k, t, l);
    assert [_]exists::<SplitAsciiWhitespace<'a>>(?c);
    frac_borrow_mono(k, k1, mk_points_to(l, c));
    close SplitAsciiWhitespace_share::<'a>(k1, t, l);
    leak SplitAsciiWhitespace_share::<'a>(k1, t, l);
}

lem SplitAsciiWhitespace_share_upcast<'a0, 'a1>(k: lifetime_t, t: thread_id_t, l: *SplitAsciiWhitespace<'a0>)
    req [_]SplitAsciiWhitespace_share::<'a0>(k, t, l) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<SplitAsciiWhitespace<'a0>, SplitAsciiWhitespace<'a1>>() == true;
    ens [_]SplitAsciiWhitespace_share::<'a1>(k, t, l as *SplitAsciiWhitespace<'a1>);
{
    open SplitAsciiWhitespace_share::<'a0>(k, t, l);
    assert [_]exists::<SplitAsciiWhitespace<'a0>>(?v);
    let l1 = l as *SplitAsciiWhitespace<'a1>;
    let v1 = upcast::<SplitAsciiWhitespace<'a0>, SplitAsciiWhitespace<'a1>>(v);
    produce_lem_ptr_chunk implies_frac(mk_points_to(l, v), mk_points_to(l1, v1))() {
        open [?f]mk_points_to::<SplitAsciiWhitespace<'a0>>(l, v)();
        points_to_upcast::<SplitAsciiWhitespace<'a0>, SplitAsciiWhitespace<'a1>>(l);
        close [f]mk_points_to::<SplitAsciiWhitespace<'a1>>(l1, v1)();
    } {
        produce_lem_ptr_chunk implies_frac(mk_points_to(l1, v1), mk_points_to(l, v))() {
            open [?f]mk_points_to::<SplitAsciiWhitespace<'a1>>(l1, v1)();
            points_to_downcast::<SplitAsciiWhitespace<'a0>, SplitAsciiWhitespace<'a1>>(l, v);
            close [f]mk_points_to::<SplitAsciiWhitespace<'a0>>(l, v)();
        } {
            frac_borrow_implies(k, mk_points_to(l, v), mk_points_to(l1, v1));
        }
    }
    SplitAsciiWhitespace_upcast::<'a0, 'a1>(v);
    iter::Map_upcast::<iter::Filter<slice::Split<'a0, u8, str::IsAsciiWhitespace>, str::BytesIsNotEmpty>, iter::Filter<slice::Split<'a1, u8, str::IsAsciiWhitespace>, str::BytesIsNotEmpty>, str::UnsafeBytesToStr, str::UnsafeBytesToStr>(v.inner);
    iter::Filter_upcast::<slice::Split<'a0, u8, str::IsAsciiWhitespace>, slice::Split<'a1, u8, str::IsAsciiWhitespace>, str::BytesIsNotEmpty, str::BytesIsNotEmpty>(v.inner.iter);
    slice::Split_upcast::<'a0, 'a1, u8, u8, str::IsAsciiWhitespace, str::IsAsciiWhitespace>(v.inner.iter.iter);
    utf8_slice_mono('a0, 'a1, v.inner.iter.iter.v, v.inner.iter.iter.v);
    close exists::<SplitAsciiWhitespace<'a1>>(v1);
    leak exists::<SplitAsciiWhitespace<'a1>>(v1);
    close SplitAsciiWhitespace_share::<'a1>(k, t, l1);
    leak SplitAsciiWhitespace_share::<'a1>(k, t, l1);
}

lem SplitAsciiWhitespace_sync<'a>(k: lifetime_t, t: thread_id_t, t1: thread_id_t, l: *SplitAsciiWhitespace<'a>)
    req [_]SplitAsciiWhitespace_share::<'a>(k, t, l);
    ens [_]SplitAsciiWhitespace_share::<'a>(k, t1, l);
{
    open SplitAsciiWhitespace_share::<'a>(k, t, l);
    close SplitAsciiWhitespace_share::<'a>(k, t1, l);
    leak SplitAsciiWhitespace_share::<'a>(k, t1, l);
}

lem SplitAsciiWhitespace_share_full<'a>(k: lifetime_t, t: thread_id_t, l: *SplitAsciiWhitespace<'a>)
    req atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, SplitAsciiWhitespace_full_borrow_content::<'a>(t, l));
    ens atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]SplitAsciiWhitespace_share::<'a>(k, t, l);
{
    open_full_borrow_strong_m_(k, SplitAsciiWhitespace_full_borrow_content::<'a>(t, l));
    open SplitAsciiWhitespace_full_borrow_content::<'a>(t, l)();
    open_points_to(&(*l).inner);
    close_points_to(l);
    assert *l |-> ?c;
    open <SplitAsciiWhitespace<'a>>.own(t, c);
    close mk_points_to::<SplitAsciiWhitespace<'a>>(l, c)();
    {
        pred Ctx() = [_]utf8_slice('a, c.inner.iter.iter.v, _);
        close Ctx();
        produce_lem_ptr_chunk restore_full_borrow_(Ctx, mk_points_to(l, c), SplitAsciiWhitespace_full_borrow_content::<'a>(t, l))() {
            open Ctx();
            open mk_points_to::<SplitAsciiWhitespace<'a>>(l, c)();
            open_points_to(l);
            close_points_to(&(*l).inner);
            close <SplitAsciiWhitespace<'a>>.own(t, c);
            close SplitAsciiWhitespace_full_borrow_content::<'a>(t, l)();
        } {
            close_full_borrow_strong_m_();
        }
    }
    full_borrow_into_frac_m(k, mk_points_to(l, c));
    close exists::<SplitAsciiWhitespace<'a>>(c);
    leak exists::<SplitAsciiWhitespace<'a>>(c);
    close SplitAsciiWhitespace_share::<'a>(k, t, l);
    leak SplitAsciiWhitespace_share::<'a>(k, t, l);
}

lem init_ref_SplitAsciiWhitespace<'a>(p: *SplitAsciiWhitespace<'a>)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]SplitAsciiWhitespace_share::<'a>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]SplitAsciiWhitespace_share::<'a>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open SplitAsciiWhitespace_share::<'a>(k, t, x);
    assert [_]exists::<SplitAsciiWhitespace<'a>>(?c);
    open_frac_borrow_for_init_ref_lemma(mk_points_to(x, c), q);
    open [?fr]mk_points_to::<SplitAsciiWhitespace<'a>>(x, c)();
    init_ref_readonly(p, 1/2);
    close [fr/2]mk_points_to::<SplitAsciiWhitespace<'a>>(p, c)();
    {
        pred Ctx() = ref_readonly_end_token(p, x, fr/2) &*& [fr/2](*x |-> c);
        close Ctx();
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<SplitAsciiWhitespace<'a>>(Ctx, fr, mk_points_to(p, c), p, mk_points_to(x, c))() {
            open Ctx();
            open [fr/2]mk_points_to::<SplitAsciiWhitespace<'a>>(p, c)();
            end_ref_readonly(p);
            close [fr]mk_points_to::<SplitAsciiWhitespace<'a>>(x, c)();
        } {
            close_frac_borrow_for_init_ref_lemma::<SplitAsciiWhitespace<'a>>();
        }
    }
    close SplitAsciiWhitespace_share::<'a>(k, t, p);
    leak SplitAsciiWhitespace_share::<'a>(k, t, p);
}

@*/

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
        unsafe { self.inner.iter.remainder() }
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
    pub fn remainder(&self) -> Option<&'a str>
    //@ req [?f](*self |-> ?c) &*& [?qa]lifetime_token('a) &*& [_]utf8_slice('a, c.inner.iter.iter.v, ?bs);
    /*@
    ens [f](*self |-> c) &*& [qa]lifetime_token('a) &*&
        match result {
            Option::None => c.inner.iter.iter.finished == true,
            Option::Some(r) => c.inner.iter.iter.finished == false &*& r as *u8 == c.inner.iter.iter.v as *u8 &*& r.len() == c.inner.iter.iter.v.len()
        };
    @*/
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open <SplitAsciiWhitespace<'a>>.share(?k, _t, self);
        assert [_]exists::<SplitAsciiWhitespace<'a>>(?c) &*& [_q_a]lifetime_token('a) &*& [?q]lifetime_token(k);
        let fq = open_frac_borrow(k, mk_points_to(self, c), q);
        open [fq]mk_points_to::<SplitAsciiWhitespace<'a>>(self, c)();
        let o = call();
        close [fq]mk_points_to::<SplitAsciiWhitespace<'a>>(self, c)();
        close_frac_borrow(fq, mk_points_to(self, c));
        match o {
            returning(r) => {
                match r {
                    Option::None => {}
                    Option::Some(s) => { utf8_slice_to_str_share('a, _t, c.inner.iter.iter.v, s); close Shared_ref_own::<'a, str>()(_t, s); }
                }
                close <std::option::Option<&'a str>>.own(_t, r);
            }
            unwinding => {}
        }
    }
    @*/
    {
        //@ open_points_to(self);
        // Closing and reopening each nested field makes its address known to be in bounds.
        //@ close_points_to(&(*self).inner.iter.iter, f);
        //@ open_points_to(&(*self).inner.iter.iter);
        //@ close_points_to(&(*self).inner.iter, f);
        //@ open_points_to(&(*self).inner.iter);
        if self.inner.iter.iter.finished {
            //@ close_points_to(self, f);
            return None;
        }

        //@ let v = c.inner.iter.iter.v;
        //@ let qp = open_utf8_slice('a, v, bs, qa);
        // SAFETY: Slice is created from str.
        Some(unsafe { crate::str::from_utf8_unchecked(self.inner.iter.iter.v) })
        //@ close_utf8_slice('a, v, bs);
        //@ close_points_to(self, f);
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<'a, P: Pattern> Iterator for SplitInclusive<'a, P> {
    type Item = &'a str;

    #[inline]
    fn next(&mut self) -> Option<&'a str> {
        unsafe { self.0.next_inclusive() }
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
        unsafe { self.0.next_back_inclusive() }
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
        unsafe { self.0.remainder() }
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
