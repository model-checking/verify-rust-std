// verifast_options{skip_specless_fns ignore_unwind_paths}

// Crate root for verifying StrSearcher in library/core/src/str/pattern.rs (Challenge 21) with VeriFast.
// str/pattern.rs is a copy of that file (see README.md for the lines that differ). The `crate::` and
// `super::` paths it uses are re-exported from core below. Build for aarch64 with
// `-C target-feature=-neon`, which turns off `simd_contains` / `small_slice_eq` (they need the `safety` crate).

#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![allow(unused_imports)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![feature(pattern)]
#![feature(slice_internals)]
#![feature(portable_simd)]
#![stable(feature = "rust1", since = "1.0.0")]

mod cmp { pub use core::cmp::*; }
mod fmt { pub use core::fmt::*; }
mod convert { pub use core::convert::*; }
mod ops { pub use core::ops::*; }
mod simd { pub use core::simd::*; }
mod slice { pub use core::slice::memchr; }

/*@

// UTF-8 lemmas for Challenge 21. They name no type of str/pattern.rs, so they can be kept apart from the code.
// c21_drop_drop says the same as drop_drop_u8 in str/pattern.rs.

lem c21_drop_drop(i: i32, j: i32, xs: list<u8>)
    req 0 <= i &*& 0 <= j;
    ens drop(i, drop(j, xs)) == drop(i + j, xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => { if j != 0 { c21_drop_drop(i, j - 1, xs0); } }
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

// An occurrence of a non-empty valid UTF-8 needle in a valid UTF-8 haystack starts and ends at char
// boundaries.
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
    c21_drop_drop(n, a, hb);
    utf8_valid_drop_boundary(hb, a + n);
}

// In valid UTF-8, the index after an ASCII byte is a char boundary.
lem utf8_ascii_next_boundary(bs: list<u8>, i: i32)
    req is_valid_utf8(bs) == true &*& 0 <= i &*& i < length(bs) &*& nth(i, bs) <= 0x7F;
    ens is_char_boundary(bs, i + 1) == true;
{
    match bs {
        nil => {}
        cons(b0, r0) => {
            assert nth(i + 1, bs) == nth(i, r0);
            if i < 1 {
                match r0 { nil => {} cons(b1, r1) => { utf8_valid_head(r0); } }
            } else if b0 <= 0x7F {
                utf8_ascii_next_boundary(r0, i - 1);
            } else {
                match r0 {
                    nil => {}
                    cons(b1, r1) => {
                        if b0 <= 0xDF {
                            if 1 < i {
                                assert nth(i - 1, r0) == nth(i - 2, r1);
                                assert nth(i, r0) == nth(i - 1, r1);
                                utf8_ascii_next_boundary(r1, i - 2);
                            }
                        } else {
                            match r1 {
                                nil => {}
                                cons(b2, r2) => {
                                    if b0 <= 0xEF {
                                        if 2 < i {
                                            assert nth(i - 1, r0) == nth(i - 2, r1);
                                            assert nth(i - 2, r1) == nth(i - 3, r2);
                                            assert nth(i, r0) == nth(i - 1, r1);
                                            assert nth(i - 1, r1) == nth(i - 2, r2);
                                            utf8_ascii_next_boundary(r2, i - 3);
                                        } else if 1 < i {
                                        }
                                    } else {
                                        match r2 {
                                            nil => {}
                                            cons(b3, r3) => {
                                                if 3 < i {
                                                    assert nth(i - 1, r0) == nth(i - 2, r1);
                                                    assert nth(i - 2, r1) == nth(i - 3, r2);
                                                    assert nth(i - 3, r2) == nth(i - 4, r3);
                                                    assert nth(i, r0) == nth(i - 1, r1);
                                                    assert nth(i - 1, r1) == nth(i - 2, r2);
                                                    assert nth(i - 2, r2) == nth(i - 3, r3);
                                                    utf8_ascii_next_boundary(r3, i - 4);
                                                } else if 2 < i {
                                                } else if 1 < i {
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


// Valid UTF-8 that is not empty: dropping its first sequence leaves valid UTF-8 (unfolds is_valid_utf8 once).
lem utf8_drop_first_seq(bs: list<u8>)
    req is_valid_utf8(bs) == true &*& bs != nil;
    ens utf8_seq_len(head(bs)) <= length(bs) &*& is_valid_utf8(drop(utf8_seq_len(head(bs)), bs)) == true;
{
    match bs {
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

// The next char boundary after a boundary `i` inside valid UTF-8 is `i` plus the length of the sequence there.
lem utf8_next_char_boundary(hb: list<u8>, i: i32)
    req is_valid_utf8(hb) == true &*& 0 <= i &*& i < length(hb) &*& is_char_boundary(hb, i) == true;
    ens i + utf8_seq_len(nth(i, hb)) <= length(hb) &*& is_char_boundary(hb, i + utf8_seq_len(nth(i, hb))) == true;
{
    utf8_drop_boundary(hb, i);
    let w = drop(i, hb);
    drop_n_plus_one(i, hb);
    length_drop(i, hb);
    utf8_drop_first_seq(w);
    let l = utf8_seq_len(nth(i, hb));
    c21_drop_drop(l, i, hb);
    utf8_valid_drop_boundary(hb, i + l);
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


// A boundary of what follows the first d bytes is a boundary of the whole (valid UTF-8 after the cut).
lem utf8_boundary_lift(bs: list<u8>, d: i32, j: i32)
    req 1 <= d &*& d <= j &*& j <= length(bs) &*& is_valid_utf8(drop(d, bs)) == true &*& is_char_boundary(drop(d, bs), j - d) == true;
    ens is_char_boundary(bs, j) == true;
{
    length_drop(d, bs);
    if j < length(bs) {
        nth_drop(j - d, d, bs);
        if j - d == 0 {
            drop_n_plus_one(d, bs);
            utf8_valid_head(drop(d, bs));
        }
    }
}

// A valid UTF-8 prefix of valid UTF-8 ends at a char boundary.
lem utf8_valid_prefix_boundary(bs: list<u8>, j: i32)
    req is_valid_utf8(bs) == true &*& 0 <= j &*& j <= length(bs) &*& is_valid_utf8(take(j, bs)) == true;
    ens is_char_boundary(bs, j) == true;
{
    match bs {
        nil => {}
        cons(b0, r0) => {
            if j < 1 {
            } else if b0 <= 0x7F {
                utf8_valid_prefix_boundary(r0, j - 1);
                utf8_boundary_lift(bs, 1, j);
            } else {
                match r0 {
                    nil => {}
                    cons(b1, r1) => {
                        if j < 2 {
                        } else if b0 <= 0xDF {
                            utf8_valid_prefix_boundary(r1, j - 2);
                            utf8_boundary_lift(bs, 2, j);
                        } else {
                            match r1 {
                                nil => {}
                                cons(b2, r2) => {
                                    if j < 3 {
                                    } else if b0 <= 0xEF {
                                        utf8_valid_prefix_boundary(r2, j - 3);
                                        utf8_boundary_lift(bs, 3, j);
                                    } else {
                                        match r2 {
                                            nil => {}
                                            cons(b3, r3) => {
                                                if j < 4 {
                                                } else {
                                                    utf8_valid_prefix_boundary(r3, j - 4);
                                                    utf8_boundary_lift(bs, 4, j);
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

// In a valid UTF-8 needle with period per (take(n - per, nb) == drop(per, nb)), n - per is a char boundary:
// byte per equals byte 0, a lead byte, so per is a boundary, the bytes from per on are valid, and so is the
// equal prefix of length n - per. This is what keeps `StrSearcher::next_back`'s end on a boundary.
lem utf8_period_boundary(nb: list<u8>, per: i32)
    req is_valid_utf8(nb) == true &*& 1 <= per &*& per <= length(nb) &*& take(length(nb) - per, nb) == drop(per, nb);
    ens is_char_boundary(nb, length(nb) - per) == true;
{
    let n = length(nb);
    if per < n {
        length_drop(per, nb);
        drop_n_plus_one(per, nb);
        assert nth(0, take(n - per, nb)) == nth(0, nb);
        match nb { nil => {} cons(x0, xs0) => { utf8_valid_head(nb); } }
        utf8_drop_boundary(nb, per);
        utf8_valid_prefix_boundary(nb, n - per);
    }
}

// A haystack position whose byte is the periodic needle's byte n - per is a char boundary (the TwoWay reject in
// `StrSearcher::next_back` after a right-part shift; see `window_shift_back`).
lem tw_back_reject_boundary(hb: list<u8>, nb: list<u8>, a: i32, per: i32)
    req is_valid_utf8(hb) == true &*& is_valid_utf8(nb) == true &*& 1 <= per &*& per <= length(nb) &*&
        take(length(nb) - per, nb) == drop(per, nb) &*& 0 <= a &*& a <= length(hb) &*&
        (a == length(hb) || nth(a, hb) == nth(length(nb) - per, nb));
    ens is_char_boundary(hb, a) == true;
{
    if 0 < a && a < length(hb) {
        utf8_period_boundary(nb, per);
        if per == length(nb) {
            match nb { nil => {} cons(x0, xs0) => { utf8_valid_head(nb); } }
        }
    }
}

// A position where a non-empty prefix of a valid UTF-8 needle is remembered (and the whole needle would fit) is a
// char boundary: the byte there is the needle's first byte, which is not a continuation byte. This is what makes
// `ceil_char_boundary` the identity after a TwoWay reject in `StrSearcher::next`.
lem tw_prefix_boundary(hb: list<u8>, nb: list<u8>, b: i32, m: i32)
    req is_valid_utf8(nb) == true &*& 1 <= m &*& m <= length(nb) &*& 0 <= b &*& b + length(nb) <= length(hb) &*&
        take(m, drop(b, hb)) == take(m, nb);
    ens is_char_boundary(hb, b) == true;
{
    if 0 < b {
        length_drop(b, hb);
        drop_n_plus_one(b, hb);
        assert nth(0, take(m, drop(b, hb))) == nth(0, drop(b, hb));
        assert nth(0, take(m, nb)) == nth(0, nb);
        match nb { nil => {} cons(n0, nr) => { utf8_valid_head(nb); } }
    }
}

@*/

#[stable(feature = "rust1", since = "1.0.0")]
pub mod str;
