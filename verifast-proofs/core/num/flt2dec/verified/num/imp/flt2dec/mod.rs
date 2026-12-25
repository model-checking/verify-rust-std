/*!

Floating-point number to decimal conversion routines.

# Problem statement

We are given the floating-point number `v = f * 2^e` with an integer `f`,
and its bounds `minus` and `plus` such that any number between `v - minus` and
`v + plus` will be rounded to `v`. For the simplicity we assume that
this range is exclusive. Then we would like to get the unique decimal
representation `V = 0.d[0..n-1] * 10^k` such that:

- `d[0]` is non-zero.

- It's correctly rounded when parsed back: `v - minus < V < v + plus`.
  Furthermore it is shortest such one, i.e., there is no representation
  with less than `n` digits that is correctly rounded.

- It's closest to the original value: `abs(V - v) <= 10^(k-n) / 2`. Note that
  there might be two representations satisfying this uniqueness requirement,
  in which case some tie-breaking mechanism is used.

We will call this mode of operation as to the *shortest* mode. This mode is used
when there is no additional constraint, and can be thought as a "natural" mode
as it matches the ordinary intuition (it at least prints `0.1f32` as "0.1").

We have two more modes of operation closely related to each other. In these modes
we are given either the number of significant digits `n` or the last-digit
limitation `limit` (which determines the actual `n`), and we would like to get
the representation `V = 0.d[0..n-1] * 10^k` such that:

- `d[0]` is non-zero, unless `n` was zero in which case only `k` is returned.

- It's closest to the original value: `abs(V - v) <= 10^(k-n) / 2`. Again,
  there might be some tie-breaking mechanism.

When `limit` is given but not `n`, we set `n` such that `k - n = limit`
so that the last digit `d[n-1]` is scaled by `10^(k-n) = 10^limit`.
If such `n` is negative, we clip it to zero so that we will only get `k`.
We are also limited by the supplied buffer. This limitation is used to print
the number up to given number of fractional digits without knowing
the correct `k` beforehand.

We will call the mode of operation requiring `n` as to the *exact* mode,
and one requiring `limit` as to the *fixed* mode. The exact mode is a subset of
the fixed mode: the sufficiently large last-digit limitation will eventually fill
the supplied buffer and let the algorithm to return.

# Implementation overview

It is easy to get the floating point printing correct but slow (Russ Cox has
[demonstrated](https://research.swtch.com/ftoa) how it's easy), or incorrect but
fast (naïve division and modulo). But it is surprisingly hard to print
floating point numbers correctly *and* efficiently.

There are two classes of algorithms widely known to be correct.

- The "Dragon" family of algorithm is first described by Guy L. Steele Jr. and
  Jon L. White. They rely on the fixed-size big integer for their correctness.
  A slight improvement was found later, which is posthumously described by
  Robert G. Burger and R. Kent Dybvig. David Gay's `dtoa.c` routine is
  a popular implementation of this strategy.

- The "Grisu" family of algorithm is first described by Florian Loitsch.
  They use very cheap integer-only procedure to determine the close-to-correct
  representation which is at least guaranteed to be shortest. The variant,
  Grisu3, actively detects if the resulting representation is incorrect.

We implement both algorithms with necessary tweaks to suit our requirements.
In particular, published literatures are short of the actual implementation
difficulties like how to avoid arithmetic overflows. Each implementation,
available in `strategy::dragon` and `strategy::grisu` respectively,
extensively describes all necessary justifications and many proofs for them.
(It is still difficult to follow though. You have been warned.)

Both implementations expose two public functions:

- `format_shortest(decoded, buf)`, which always needs at least
  `MAX_SIG_DIGITS` digits of buffer. Implements the shortest mode.

- `format_exact(decoded, buf, limit)`, which accepts as small as
  one digit of buffer. Implements exact and fixed modes.

They try to fill the `u8` buffer with digits and returns the number of digits
written and the exponent `k`. They are total for all finite `f32` and `f64`
inputs (Grisu internally falls back to Dragon if necessary).

The rendered digits are formatted into the actual string form with
four functions:

- `to_shortest_str` prints the shortest representation, which can be padded by
  zeroes to make *at least* given number of fractional digits.

- `to_shortest_exp_str` prints the shortest representation, which can be
  padded by zeroes when its exponent is in the specified ranges,
  or can be printed in the exponential form such as `1.23e45`.

- `to_exact_exp_str` prints the exact representation with given number of
  digits in the exponential form.

- `to_exact_fixed_str` prints the fixed representation with *exactly*
  given number of fractional digits.

They all return a slice of preallocated `Part` array, which corresponds to
the individual part of strings: a fixed string, a part of rendered digits,
a number of zeroes or a small (`u16`) number. The caller is expected to
provide a large enough buffer and `Part` array, and to assemble the final
string from resulting `Part`s itself.

All algorithms and formatting functions are accompanied by extensive tests
in `coretests::num::flt2dec` module. It also shows how to use individual
functions.

*/

// while this is extensively documented, this is in principle private which is
// only made public for testing. do not expose us.
#![doc(hidden)]
#![unstable(
    feature = "flt2dec",
    reason = "internal routines only exposed for testing",
    issue = "none"
)]

pub use self::decoder::{DecodableFloat, Decoded, FullDecoded, decode};
use super::fmt::{Formatted, Part};
use crate::mem::MaybeUninit;
//@ use std::mem::MaybeUninit;
//@ use num::imp::fmt::Part;
//@ use num::imp::flt2dec::decoder::{Decoded, FullDecoded};
//@ use std::option::Option;

pub mod decoder;
pub mod estimator;

/// Digit-generation algorithms.
pub mod strategy {
    pub mod dragon;
    pub mod grisu;
}

/// The minimum size of buffer necessary for the shortest mode.
///
/// It is a bit non-trivial to derive, but this is one plus the maximal number of
/// significant decimal digits from formatting algorithms with the shortest result.
/// The exact formula is `ceil(# bits in mantissa * log_10 2 + 1)`.
pub const MAX_SIG_DIGITS: usize = 17;

/// When `d` contains decimal digits, increase the last digit and propagate carry.
/// Returns a next digit when it causes the length to change.
#[doc(hidden)]
pub fn round_up(d: &mut [u8]) -> Option<u8>
// The contract that VeriFast generates for this signature (the bytes of `d` and their ownership, in and out).
//@ req thread_token(?t) &*& slice_ptr_valid::<u8>(d as *u8, d.len()) == true &*& (d as *u8)[..d.len()] |-> ?vs &*& foreach(vs, own::<u8>(t));
//@ ens thread_token(t) &*& slice_ptr_valid::<u8>(d as *u8, d.len()) == true &*& (d as *u8)[..d.len()] |-> ?ws &*& foreach(ws, own::<u8>(t)) &*& <std::option::Option<u8>>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& slice_ptr_valid::<u8>(d as *u8, d.len()) == true &*& (d as *u8)[..d.len()] |-> ?ws &*& foreach(ws, own::<u8>(t));
{
    // `d.iter()` is done by rposition__VeriFast_wrapper (the refinement checker inlines it), on a new shared slice r of d's bytes
    // (create_slice_ref; ro_init), shared for a new lifetime k (round_up_share) that ends after the search; then
    // ro_finish gives the bytes back to d. (The idea of a function of its own for the search is from
    // model-checking/verify-rust-std#850.)
    //@ leak foreach(vs, own::<u8>(t));
    //@ let r = precreate_slice_ref::<u8>(d as *u8, d.len());
    //@ ro_init::<u8>(r);
    //@ let k = begin_lifetime();
    //@ num::imp::flt2dec::round_up_share(k, t, r, d.len(), vs);
    //@ close_closure_own::<{closure 0}>(t);
    //@ std::iter::closure_is_verified::<{closure 0}>();
    let pos;
    {
        //@ let_lft 'k = k;
        // After a panic (in the closure): k ends, and the bytes come back to d, as after a return.
        //@ on_unwind { end_lifetime(k); num::imp::flt2dec::round_up_unshare(k, r, d.len()); ro_finish::<u8>(r); foreach_u8_own(t, vs); }
        pos = unsafe { rposition__VeriFast_wrapper/*@::<'k, std_closure_<{closure 0}>>@*/(d, |&c| c != b'9') };
    }
    //@ end_lifetime(k);
    //@ num::imp::flt2dec::round_up_unshare(k, r, d.len());
    //@ ro_finish::<u8>(r);
    //@ open <std::option::Option<usize>>.own(t, pos);
    // `d.is_empty()` reads d's length, with half of its bytes as evidence (G338).
    //@ if d.len() == 0 { open array::<u8>(d as *u8, 0, vs); close array::<u8>(d as *u8, 0, vs); }
    //@ close [1/2]std::slice::elems_or_empty::<u8>(d as *u8, d.len(), vs);
    //@ close std::slice::slice_alive::<u8>(d as *u8, d.len(), std::slice::SliceRead(1/2, vs));
    match pos {
        Some(i) => {
            //@ open std::slice::slice_alive::<u8>(d as *u8, d.len(), _);
            //@ open [1/2]std::slice::elems_or_empty::<u8>(d as *u8, d.len(), vs);
            //@ merge_fractions array::<u8>(d as *u8, d.len(), _);
            //@ produce_limits(i);
            // The byte at i, for `d[i] += 1` (if i is not below the length, the index check panics).
            //@ if i < d.len() { array_split(d as *u8, i); open array::<u8>(d as *u8 + i, d.len() - i, _); }
            // d[i+1..n] is all nines
            //@ on_unwind { round_up_own_all(t, d as *u8, d.len()); }
            d[i] += 1;
            //@ close array::<u8>(d as *u8 + i, d.len() - i, _);
            //@ array_join(d as *u8);
            // The tail `d[i + 1..]` gets its bytes (array_split), as `fill` asks; fill on bytes cannot panic.
            // After a panic (the range check of the index), d's bytes are owned again.
            //@ on_unwind { round_up_own_all(t, d as *u8, d.len()); }
            let tail = &mut d[i + 1..];
            //@ round_up_tail(t, d as *u8, d.len(), i + 1);
            // After fill: d's bytes again, owned (round_up_end).
            tail.fill(b'0');
            //@ round_up_end(t, d as *u8, d.len(), i + 1);
            //@ close <std::option::Option<u8>>.own(t, std::option::Option::None);
            None
        }
        None if d.is_empty() => {
            //@ open std::slice::slice_alive::<u8>(d as *u8, d.len(), _);
            //@ open [1/2]std::slice::elems_or_empty::<u8>(d as *u8, d.len(), vs);
            //@ merge_fractions array::<u8>(d as *u8, d.len(), _);
            //@ foreach_u8_own(t, vs);
            //@ close u8_own(t, 49);
            //@ close <std::option::Option<u8>>.own(t, std::option::Option::Some(49));
            // an empty buffer rounds up (a bit strange but reasonable)
            Some(b'1')
        }
        None => {
            //@ open std::slice::slice_alive::<u8>(d as *u8, d.len(), _);
            //@ open [1/2]std::slice::elems_or_empty::<u8>(d as *u8, d.len(), vs);
            //@ merge_fractions array::<u8>(d as *u8, d.len(), _);
            // 999..999 rounds to 1000..000 with an increased exponent
            d[0] = b'1';
            //@ on_unwind { round_up_own_all(t, d as *u8, d.len()); }
            let tail = &mut d[1..];
            //@ round_up_tail(t, d as *u8, d.len(), 1);
            // After fill: d's bytes again, owned (round_up_end).
            tail.fill(b'0');
            //@ round_up_end(t, d as *u8, d.len(), 1);
            //@ close u8_own(t, 48);
            //@ close <std::option::Option<u8>>.own(t, std::option::Option::Some(48));
            Some(b'0')
        }
    }
}

// `d.iter().rposition(predicate)` of `round_up`, in a function of its own so that the iterator's lifetime is this function's 'k
// (the refinement checker inlines it). d's bytes are shared for 'k, so the iterator is owned (iter_own_from_share), as
// rposition asks.
unsafe fn rposition__VeriFast_wrapper<'k, P: FnMut(&'k u8) -> bool>(d: &'k [u8], predicate: P) -> Option<usize>
//@ req thread_token(?t) &*& [?q]lifetime_token('k) &*& [_]array_share::<u8>('k, t, d as *u8, d.len()) &*& slice_ptr_valid::<u8>(d as *u8, d.len()) == true &*& <P>.own(t, predicate) &*& std::iter::is_verified_closure(typeid(P)) == true;
//@ ens thread_token(t) &*& [q]lifetime_token('k) &*& <std::option::Option<usize>>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('k);
// Unsafe: P must be a closure whose body VeriFast verifies (is_verified_closure), as rposition asks; its type does not say so.
// (A type of the program can implement FnMut, and its call_mut is not checked against a safe function's contract.)
{
    //@ assert [?f0]array_share::<u8>('k, t, d as *u8, d.len());
    //@ close [f0]slice_share::<u8>()('k, t, d);
    //@ close num::imp::bignum::slice_shared::<u8>('k, t, d);
    //@ leak num::imp::bignum::slice_shared::<u8>('k, t, d);
    //@ num::imp::bignum::digits_slice_alive('k, t, d, q/2);
    let mut it = d.iter/*@::<u8, 'k>@*/();
    //@ num::imp::bignum::digits_iter_own(t, it);
    let r = it.rposition/*@::<'k, u8, P, 'static>@*/(predicate);
    // An Option<usize> owns nothing.
    //@ match r { Option::None => {} Option::Some(i) => { close usize_own(t, i); } }
    //@ close <std::option::Option<usize>>.own(t, r);
    r
}

/*@

// For round_up: a quarter of the new shared slice's bytes is lent to k, so each byte is shared for k.
lem round_up_share(k: lifetime_t, t: thread_id_t, r: *u8, n: i32, vs: list<u8>)
    nonghost_callers_only
    req [1/2]array::<u8>(r, n, vs);
    ens [1/4]array::<u8>(r, n, vs) &*& [_]array_share::<u8>(k, t, r, n) &*& borrow_end_token(k, scaledp(1/4, num::imp::bignum::digits_at::<u8>(r, n)));
{
    close [1/4]num::imp::bignum::digits_at::<u8>(r, n)();
    close scaledp(1/4, num::imp::bignum::digits_at::<u8>(r, n))();
    borrow(k, scaledp(1/4, num::imp::bignum::digits_at::<u8>(r, n)));
    full_borrow_into_frac(k, scaledp(1/4, num::imp::bignum::digits_at::<u8>(r, n)));
    frac_borrow_implies_scaled(k, 1/4, num::imp::bignum::digits_at::<u8>(r, n));
    num::imp::bignum::digits_share_u8(k, t, r, n, vs);
}

// Bytes own nothing. (As foreach_u8_own in lib.rs, which comes after these lemmas in the crate.)
lem round_up_bytes_own(t: thread_id_t, vs: list<u8>)
    req true;
    ens foreach(vs, own::<u8>(t));
{
    match vs {
        nil => { close foreach(nil, own::<u8>(t)); }
        cons(v, vs0) => {
            round_up_bytes_own(t, vs0);
            close u8_own(t, v);
            close own::<u8>(t)(v);
            close foreach(vs, own::<u8>(t));
        }
    }
}

// Before `fill` on `d[s..]`: the tail's bytes (fill on bytes asks for nothing else).
lem round_up_tail(t: thread_id_t, p: *u8, n: i32, s: i32)
    req p[..n] |-> ?vs &*& 0 <= s &*& s <= n;
    ens p[..s] |-> take(s, vs) &*& (p + s)[..n - s] |-> drop(s, vs);
{
    array_split(p, s);
    // (t is not needed here; it is kept so that the call sites read as before.)
    assert true;
}

// After `fill`: the bytes of d again, owned.
lem round_up_end(t: thread_id_t, p: *u8, n: i32, s: i32)
    req p[..s] |-> ?vs1 &*& (p + s)[..n - s] |-> ?vs2;
    ens p[..n] |-> append(vs1, vs2) &*& foreach(append(vs1, vs2), own::<u8>(t));
{
    assert true;
    array_join(p);
    round_up_bytes_own(t, append(vs1, vs2));
}

// After a panic: the bytes of d, owned.
lem round_up_own_all(t: thread_id_t, p: *u8, n: i32)
    req p[..n] |-> ?vs;
    ens p[..n] |-> vs &*& foreach(vs, own::<u8>(t));
{
    round_up_bytes_own(t, vs);
}

// After k: the quarter comes back.
lem round_up_unshare(k: lifetime_t, r: *u8, n: i32)
    nonghost_callers_only
    req [1/4]array::<u8>(r, n, ?vs) &*& [_]lifetime_dead_token(k) &*& borrow_end_token(k, scaledp(1/4, num::imp::bignum::digits_at::<u8>(r, n)));
    ens [1/2]array::<u8>(r, n, vs);
{
    borrow_end(k, scaledp(1/4, num::imp::bignum::digits_at::<u8>(r, n)));
    open scaledp(1/4, num::imp::bignum::digits_at::<u8>(r, n))();
    open [1/4]num::imp::bignum::digits_at::<u8>(r, n)();
}

// After a panic in digits_to_dec_str or digits_to_exp_str: `s` says in which part of the body it was, so which borrows were open.
pred dts_at(s: i32) = true;

lem dts_go(s: i32)
    req dts_at(_);
    ens dts_at(s);
{
    open dts_at(_);
    close dts_at(s);
}

// After a panic in to_shortest_str, to_shortest_exp_str, to_exact_exp_str or to_exact_fixed_str: `s` says whether the
// panic was where the function writes `parts` itself (the arms for NaN, infinity and zero): 0 no, 1 while an element
// is written, 2 while the reference to the written prefix is made. VeriFast takes no on_unwind block on those lines
// (more than one call or check that may unwind), so the caller ends that state (parts_unwind).
pred tos_at(s: i32) = true;

lem tos_go(s: i32)
    req tos_at(_);
    ens tos_at(s);
{
    open tos_at(_);
    close tos_at(s);
}

// The element being written is given back, written or not.
lem init_prefix_unhole<T>(p: *T, n: usize)
    req init_prefix_hole::<T>(?t, p, ?len, n) &*& *(p as *MaybeUninit<T> + n) |-> ?v;
    ens init_prefix::<T>(t, p, len, n);
{
    open init_prefix_hole::<T>(t, p, len, n);
    assert (p as *MaybeUninit<T> + n + 1)[..len - n - 1] |-> ?rest;
    close array::<MaybeUninit<T>>(p as *MaybeUninit<T> + n, len - n, cons(v, rest));
    close init_prefix::<T>(t, p, len, n);
}

@*/

/// Formats given decimal digits `0.<...buf...> * 10^exp` into the decimal form
/// with at least given number of fractional digits. The result is stored to
/// the supplied parts array and a slice of written parts is returned.
///
/// `frac_digits` can be less than the number of actual fractional digits in `buf`;
/// it will be ignored and full digits will be printed. It is only used to print
/// additional zeroes after rendered digits. Thus `frac_digits` of 0 means that
/// it will only print given digits and nothing else.
fn digits_to_dec_str<'a>(
    buf: &'a [u8],
    exp: i16,
    frac_digits: usize,
    parts: &'a mut [MaybeUninit<Part<'a>>],
) -> &'a [Part<'a>]
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]array_share::<u8>('a, t, buf as *u8, buf.len()) &*& slice_ptr_valid::<u8>(buf as *u8, buf.len()) == true &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts));
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& [_]array_share::<Part<'a>>('a, t, result as *Part<'a>, result.len()) &*& slice_ptr_valid::<Part<'a>>(result as *Part<'a>, result.len()) == true;
/*@
on_unwind_ens thread_token(t) &*& dts_at(?s) &*&
    if s == 0 {
        std::slice::slice_alive::<u8>(buf as *u8, buf.len(), std::slice::SliceShared('a, t, q)) &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts))
    } else if s == 1 {
        [q/2]lifetime_token('a) &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts)) &*&
        close_frac_borrow_token(?f0, u8_full_borrow_content(t, buf as *u8), q/2, 'a) &*& [f0](*(buf as *u8) |-> ?_)
    } else if s == 2 {
        close_full_borrow_token(slice_full_borrow_content::<MaybeUninit<Part<'a>>>(t, parts), q, 'a) &*&
        (parts as *MaybeUninit<Part<'a>>)[..parts.len()] |-> ?vs &*& foreach(vs, own::<MaybeUninit<Part<'a>>>(t)) &*&
        slice_ptr_valid::<MaybeUninit<Part<'a>>>(parts as *MaybeUninit<Part<'a>>, parts.len()) == true
    } else if s == 3 {
        bytes_lent('a, t, buf as *u8, buf.len(), ?bvs, ?fb, q/2) &*& [fb]std::slice::elems_or_empty::<u8>(buf as *u8, buf.len(), bvs) &*&
        0 < buf.len() &*& type_interp::<u8>() &*& type_interp::<Part<'a>>() &*&
        close_full_borrow_token_strong_('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(t, parts), q/2) &*&
        slice_ptr_valid::<MaybeUninit<Part<'a>>>(parts as *MaybeUninit<Part<'a>>, parts.len()) == true &*&
        init_prefix_hole::<Part<'a>>(t, parts as *Part<'a>, parts.len(), ?n) &*& *((parts as *Part<'a>) as *MaybeUninit<Part<'a>> + n) |-> ?_
    } else {
        s == 4 &*& [q/2]lifetime_token('a) &*& type_interp::<u8>() &*& type_interp::<Part<'a>>() &*&
        close_full_borrow_token_strong_('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(t, parts), q/2) &*&
        slice_ptr_valid::<MaybeUninit<Part<'a>>>(parts as *MaybeUninit<Part<'a>>, parts.len()) == true &*& 0 < parts.len() &*&
        exists::<list<Part<'a>>>(?vs) &*& prefix_kept::<Part<'a>>(parts as *MaybeUninit<Part<'a>>, ?r, parts.len(), ?n) &*&
        slice_ref_initialized::<MaybeUninit<Part<'a>>>(r, parts.len()) &*&
        [1/2]std::slice::elems_or_empty::<MaybeUninit<Part<'a>>>(r, parts.len(), ?all) &*&
        take(n, all) == map(MaybeUninit::new, vs) &*& foreach(vs, own::<Part<'a>>(t)) &*& length(vs) == n
    };
@*/
/*@
safety_proof {
    open slice_share::<u8>()('a, _t, buf);
    let outcome = call();
    match outcome {
        returning(result) => {
            assert [?f]array_share::<Part<'a>>('a, _t, result as *Part<'a>, result.len());
            close [f]slice_share::<Part<'a>>()('a, _t, result);
            leak [f]slice_share::<Part<'a>>()('a, _t, result);
        }
        unwinding => { dts_recover::<'a>(_t, _q_a, buf, parts); }
    }
}
@*/
{
    //@ { close dts_at(0); lend_shared_alive('a, t, buf, q); }
    assert!(!buf.is_empty());
    //@ { return_shared_alive('a, t, buf, q); first_byte_share('a, t, buf as *u8, buf.len()); }
    //@ produce_limits(buf.len());
    //@ let f0 = open_frac_borrow('a, u8_full_borrow_content(t, buf as *u8), q/2);
    //@ open [f0]u8_full_borrow_content(t, buf as *u8)();
    //@ dts_go(1);
    assert!(buf[0] > b'0');
    //@ close [f0]u8_full_borrow_content(t, buf as *u8)();
    //@ close_frac_borrow(f0, u8_full_borrow_content(t, buf as *u8));
    //@ open_for_len::<Part<'a>>('a, t, parts);
    //@ dts_go(2);
    assert!(parts.len() >= 4);
    //@ close_after_len::<Part<'a>>('a, t, parts);
    //@ dts_go(3);
    //@ let p = parts as *Part<'a>;
    //@ shared_bytes_limits('a, t, buf as *u8, buf.len());
    //@ lend_bytes('a, t, buf as *u8, buf.len(), q/2);
    //@ open_full_borrow_strong_('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts));
    //@ init_prefix_start::<Part<'a>>(t, parts);
    //@ produce_type_interp::<u8>();
    //@ produce_type_interp::<Part<'a>>();
    //@ init_prefix_next::<Part<'a>>(p, 0);

    // if there is the restriction on the last digit position, `buf` is assumed to be
    // left-padded with the virtual zeroes. the number of virtual zeroes, `nzeroes`,
    // equals to `max(0, exp + frac_digits - buf.len())`, so that the position of
    // the last digit `exp - buf.len() - nzeroes` is no more than `-frac_digits`:
    //
    //                       |<-virtual->|
    //       |<---- buf ---->|  zeroes   |     exp
    //    0. 1 2 3 4 5 6 7 8 9 _ _ _ _ _ _ x 10
    //    |                  |           |
    // 10^exp    10^(exp-buf.len())   10^(exp-buf.len()-nzeroes)
    //
    // `nzeroes` is individually calculated for each case in order to avoid overflow.

    if exp <= 0 {
        // the decimal point is before rendered digits: [0.][000...000][1234][____]
        //@ end_lend_bytes(buf as *u8);
        let minus_exp = -(exp as i32) as usize;
        parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"0."));
        //@ assert <&'static [u8; 2]>.own(t, ?l0);
        //@ extend_const::<'a, 2>(p, 0, l0);
        //@ init_prefix_next::<Part<'a>>(p, 1);
        parts[1] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Zero(minus_exp));
        //@ extend_part::<'a>(p, 1);
        //@ init_prefix_next::<Part<'a>>(p, 2);
        parts[2] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(buf));
        //@ extend_part::<'a>(p, 2);
        if frac_digits > buf.len() && frac_digits - buf.len() > minus_exp {
            //@ init_prefix_next::<Part<'a>>(p, 3);
            parts[3] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Zero((frac_digits - buf.len()) - minus_exp));
            //@ extend_part::<'a>(p, 3);
            //@ begin_ref_prefix::<Part<'a>>(p, 4);
            //@ dts_go(4);
            // SAFETY: we just initialized the elements `..4`.
            unsafe { parts[..4].assume_init_ref() }
            //@ finish_parts::<'a>(t, parts, 4);
            //@ leak dts_at(_);
        } else {
            //@ begin_ref_prefix::<Part<'a>>(p, 3);
            //@ dts_go(4);
            // SAFETY: we just initialized the elements `..3`.
            unsafe { parts[..3].assume_init_ref() }
            //@ finish_parts::<'a>(t, parts, 3);
            //@ leak dts_at(_);
        }
    } else {
        let exp = exp as usize;
        if exp < buf.len() {
            // the decimal point is inside rendered digits: [12][.][34][____]
            //@ array_share_split::<u8>('a, t, buf as *u8, buf.len(), exp);
            //@ bytes_valid_sub(buf as *u8, buf.len(), 0, exp);
            //@ { bytes_valid_sub(buf as *u8, buf.len(), exp, buf.len() - exp); show_whole_slice(buf as *u8, buf.len()); }
            parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(&buf[..exp]));
            //@ join_bytes(buf as *u8, exp);
            //@ extend_part::<'a>(p, 0);
            //@ init_prefix_next::<Part<'a>>(p, 1);
            parts[1] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"."));
            //@ assert <&'static [u8; 1]>.own(t, ?l1);
            //@ extend_const::<'a, 1>(p, 1, l1);
            //@ { init_prefix_next::<Part<'a>>(p, 2); show_whole_slice(buf as *u8, buf.len()); }
            parts[2] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(&buf[exp..]));
            //@ join_bytes(buf as *u8, exp);
            //@ end_lend_bytes(buf as *u8);
            //@ extend_part::<'a>(p, 2);
            if frac_digits > buf.len() - exp {
                //@ init_prefix_next::<Part<'a>>(p, 3);
                parts[3] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Zero(frac_digits - (buf.len() - exp)));
                //@ extend_part::<'a>(p, 3);
                //@ begin_ref_prefix::<Part<'a>>(p, 4);
                //@ dts_go(4);
                // SAFETY: we just initialized the elements `..4`.
                unsafe { parts[..4].assume_init_ref() }
                //@ finish_parts::<'a>(t, parts, 4);
                //@ leak dts_at(_);
            } else {
                //@ begin_ref_prefix::<Part<'a>>(p, 3);
                //@ dts_go(4);
                // SAFETY: we just initialized the elements `..3`.
                unsafe { parts[..3].assume_init_ref() }
                //@ finish_parts::<'a>(t, parts, 3);
                //@ leak dts_at(_);
            }
        } else {
            // the decimal point is after rendered digits: [1234][____0000] or [1234][__][.][__].
            //@ end_lend_bytes(buf as *u8);
            parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(buf));
            //@ extend_part::<'a>(p, 0);
            //@ init_prefix_next::<Part<'a>>(p, 1);
            parts[1] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Zero(exp - buf.len()));
            //@ extend_part::<'a>(p, 1);
            if frac_digits > 0 {
                //@ init_prefix_next::<Part<'a>>(p, 2);
                parts[2] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"."));
                //@ assert <&'static [u8; 1]>.own(t, ?l2);
                //@ extend_const::<'a, 1>(p, 2, l2);
                //@ init_prefix_next::<Part<'a>>(p, 3);
                parts[3] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Zero(frac_digits));
                //@ extend_part::<'a>(p, 3);
                //@ begin_ref_prefix::<Part<'a>>(p, 4);
                //@ dts_go(4);
                // SAFETY: we just initialized the elements `..4`.
                unsafe { parts[..4].assume_init_ref() }
                //@ finish_parts::<'a>(t, parts, 4);
                //@ leak dts_at(_);
            } else {
                //@ begin_ref_prefix::<Part<'a>>(p, 2);
                //@ dts_go(4);
                // SAFETY: we just initialized the elements `..2`.
                unsafe { parts[..2].assume_init_ref() }
                //@ finish_parts::<'a>(t, parts, 2);
                //@ leak dts_at(_);
            }
        }
    }
}

/// Formats the given decimal digits `0.<...buf...> * 10^exp` into the exponential
/// form with at least the given number of fractional digits. When `upper` is `true`,
/// the exponent will be prefixed by `E`; otherwise that's `e`. The result is
/// stored to the supplied parts array and a slice of written parts is returned.
///
/// `frac_digits` can be less than the number of actual fractional digits in `buf`;
/// it will be ignored and full digits will be printed. It is only used to print
/// additional zeroes after rendered digits. Thus, `frac_digits == 0` means that
/// it will only print the given digits and nothing else.
///
/// For example, `buf = b"123", exp = 3, frac_digits = 4` yields the parts for
/// `1.2300e2`.
fn digits_to_exp_str<'a>(
    buf: &'a [u8],
    exp: i16,
    frac_digits: usize,
    upper: bool,
    parts: &'a mut [MaybeUninit<Part<'a>>],
) -> &'a [Part<'a>]
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]array_share::<u8>('a, t, buf as *u8, buf.len()) &*& slice_ptr_valid::<u8>(buf as *u8, buf.len()) == true &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts));
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& [_]array_share::<Part<'a>>('a, t, result as *Part<'a>, result.len()) &*& slice_ptr_valid::<Part<'a>>(result as *Part<'a>, result.len()) == true;
/*@
on_unwind_ens thread_token(t) &*& dts_at(?s) &*&
    if s == 0 {
        std::slice::slice_alive::<u8>(buf as *u8, buf.len(), std::slice::SliceShared('a, t, q)) &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts))
    } else if s == 1 {
        [q/2]lifetime_token('a) &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts)) &*&
        close_frac_borrow_token(?f0, u8_full_borrow_content(t, buf as *u8), q/2, 'a) &*& [f0](*(buf as *u8) |-> ?_)
    } else if s == 2 {
        close_full_borrow_token(slice_full_borrow_content::<MaybeUninit<Part<'a>>>(t, parts), q, 'a) &*&
        (parts as *MaybeUninit<Part<'a>>)[..parts.len()] |-> ?vs &*& foreach(vs, own::<MaybeUninit<Part<'a>>>(t)) &*&
        slice_ptr_valid::<MaybeUninit<Part<'a>>>(parts as *MaybeUninit<Part<'a>>, parts.len()) == true
    } else if s == 3 {
        bytes_lent('a, t, buf as *u8, buf.len(), ?bvs, ?fb, q/2) &*& [fb]std::slice::elems_or_empty::<u8>(buf as *u8, buf.len(), bvs) &*&
        0 < buf.len() &*& type_interp::<u8>() &*& type_interp::<Part<'a>>() &*&
        close_full_borrow_token_strong_('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(t, parts), q/2) &*&
        slice_ptr_valid::<MaybeUninit<Part<'a>>>(parts as *MaybeUninit<Part<'a>>, parts.len()) == true &*&
        init_prefix_hole::<Part<'a>>(t, parts as *Part<'a>, parts.len(), ?n) &*& *((parts as *Part<'a>) as *MaybeUninit<Part<'a>> + n) |-> ?_
    } else {
        s == 4 &*& [q/2]lifetime_token('a) &*& type_interp::<u8>() &*& type_interp::<Part<'a>>() &*&
        close_full_borrow_token_strong_('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(t, parts), q/2) &*&
        slice_ptr_valid::<MaybeUninit<Part<'a>>>(parts as *MaybeUninit<Part<'a>>, parts.len()) == true &*& 0 < parts.len() &*&
        exists::<list<Part<'a>>>(?vs) &*& prefix_kept::<Part<'a>>(parts as *MaybeUninit<Part<'a>>, ?r, parts.len(), ?n) &*&
        slice_ref_initialized::<MaybeUninit<Part<'a>>>(r, parts.len()) &*&
        [1/2]std::slice::elems_or_empty::<MaybeUninit<Part<'a>>>(r, parts.len(), ?all) &*&
        take(n, all) == map(MaybeUninit::new, vs) &*& foreach(vs, own::<Part<'a>>(t)) &*& length(vs) == n
    };
@*/
/*@
safety_proof {
    open slice_share::<u8>()('a, _t, buf);
    let outcome = call();
    match outcome {
        returning(result) => {
            assert [?f]array_share::<Part<'a>>('a, _t, result as *Part<'a>, result.len());
            close [f]slice_share::<Part<'a>>()('a, _t, result);
            leak [f]slice_share::<Part<'a>>()('a, _t, result);
        }
        unwinding => { dts_recover::<'a>(_t, _q_a, buf, parts); }
    }
}
@*/
{
    //@ { close dts_at(0); lend_shared_alive('a, t, buf, q); }
    assert!(!buf.is_empty());
    //@ { return_shared_alive('a, t, buf, q); produce_limits(buf.len()); }
    //@ first_byte_share('a, t, buf as *u8, buf.len());
    //@ let f0 = open_frac_borrow('a, u8_full_borrow_content(t, buf as *u8), q/2);
    //@ open [f0]u8_full_borrow_content(t, buf as *u8)();
    //@ dts_go(1);
    assert!(buf[0] > b'0');
    //@ close [f0]u8_full_borrow_content(t, buf as *u8)();
    //@ close_frac_borrow(f0, u8_full_borrow_content(t, buf as *u8));
    //@ open_for_len::<Part<'a>>('a, t, parts);
    //@ dts_go(2);
    assert!(parts.len() >= 6);
    //@ close_after_len::<Part<'a>>('a, t, parts);
    //@ dts_go(3);
    //@ let p = parts as *Part<'a>;
    //@ shared_bytes_limits('a, t, buf as *u8, buf.len());
    //@ lend_bytes('a, t, buf as *u8, buf.len(), q/2);
    //@ open_full_borrow_strong_('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts));
    //@ init_prefix_start::<Part<'a>>(t, parts);
    //@ produce_type_interp::<u8>();
    //@ produce_type_interp::<Part<'a>>();
    //@ array_share_split::<u8>('a, t, buf as *u8, buf.len(), 1);
    //@ bytes_valid_sub(buf as *u8, buf.len(), 0, 1);
    //@ bytes_valid_sub(buf as *u8, buf.len(), 1, buf.len() - 1);

    let mut n = 0;

    //@ { init_prefix_next::<Part<'a>>(p, 0); show_whole_slice(buf as *u8, buf.len()); }
    parts[n] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(&buf[..1]));
    //@ join_bytes(buf as *u8, 1);
    //@ extend_part::<'a>(p, 0);
    n += 1;

    // The first generated digit becomes the integral digit, anything after that is already part of
    // the fractional portion we can emit verbatim.
    let actual_frac_digits = buf.len() - 1;
    if actual_frac_digits > 0 || frac_digits > 0 {
        // Emit a decimal point either when we already have fractional digits or when the requested
        // precision needs trailing zeroes after the radix point.
        //@ init_prefix_next::<Part<'a>>(p, n);
        parts[n] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"."));
        //@ assert <&'static [u8; 1]>.own(t, ?l1);
        //@ extend_const::<'a, 1>(p, n, l1);
        n += 1;
        if actual_frac_digits > 0 {
            //@ { init_prefix_next::<Part<'a>>(p, n); show_whole_slice(buf as *u8, buf.len()); }
            parts[n] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(&buf[1..]));
            //@ join_bytes(buf as *u8, 1);
            //@ extend_part::<'a>(p, n);
            n += 1;
        }
        if frac_digits > actual_frac_digits {
            // format_exact exhausted the meaningful digits, so extend the fractional part with
            // zeroes up to the requested precision.
            //@ init_prefix_next::<Part<'a>>(p, n);
            parts[n] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Zero(frac_digits - actual_frac_digits));
            //@ extend_part::<'a>(p, n);
            n += 1;
        }
    }

    // 0.1234 x 10^exp = 1.234 x 10^(exp-1)
    let exp = exp as i32 - 1; // avoid underflow when exp is i16::MIN
    //@ init_prefix_next::<Part<'a>>(p, n);
    if exp < 0 {
        parts[n] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(if upper { b"E-" } else { b"e-" }));
        //@ assert <&'static [u8; 2]>.own(t, ?le);
        //@ extend_const::<'a, 2>(p, n, le);
        //@ init_prefix_next::<Part<'a>>(p, n + 1);
        parts[n + 1] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Num(-exp as u16));
        //@ extend_part::<'a>(p, n + 1);
    } else {
        parts[n] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(if upper { b"E" } else { b"e" }));
        //@ assert <&'static [u8; 1]>.own(t, ?le);
        //@ extend_const::<'a, 1>(p, n, le);
        //@ init_prefix_next::<Part<'a>>(p, n + 1);
        parts[n + 1] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Num(exp as u16));
        //@ extend_part::<'a>(p, n + 1);
    }
    //@ end_lend_bytes(buf as *u8);
    //@ begin_ref_prefix::<Part<'a>>(p, n + 2);
    //@ dts_go(4);
    // SAFETY: we just initialized the elements `..n + 2`.
    unsafe { parts[..n + 2].assume_init_ref() }
    //@ finish_parts::<'a>(t, parts, n + 2);
    //@ leak dts_at(_);
}

/// Sign formatting options.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Sign {
    /// Prints `-` for any negative value.
    Minus, // -inf -1 -0  0  1  inf nan
    /// Prints `-` for any negative value, or `+` otherwise.
    MinusPlus, // -inf -1 -0 +0 +1 +inf nan
}

/// Returns the static byte string corresponding to the sign to be formatted.
/// It can be either `""`, `"+"` or `"-"`.
fn determine_sign(sign: Sign, decoded: &FullDecoded, negative: bool) -> &'static str
//@ req [?f](*decoded) |-> ?d;
//@ ens [f](*decoded) |-> d &*& [_](result as *u8)[..result.len()] |-> ?bs &*& is_valid_utf8(bs) == true;
//@ on_unwind_ens false;
/*@
safety_proof {
    // FullDecoded is plain-shared, so VeriFast defines its share as a read of the bytes for k (see README.md). The share's
    // predicate is named here: `open (<FullDecoded>.share)(..)` does not find the definition from this module.
    assert [_](<FullDecoded>.share)(?k, _t, decoded) &*& [?q]lifetime_token(k);
    open num::imp::flt2dec::decoder::FullDecoded_share(k, _t, decoded);
    assert [_]exists::<FullDecoded>(?v);
    let r = open_frac_borrow(k, mk_points_to::<FullDecoded>(decoded, v), q);
    open [r]mk_points_to::<FullDecoded>(decoded, v)();
    leak <Sign>.own(_t, sign) &*& bool_own(_t, negative);
    let outcome = call();
    match outcome {
        returning(result) => {
            close [r]mk_points_to::<FullDecoded>(decoded, v)();
            close_frac_borrow(r, mk_points_to::<FullDecoded>(decoded, v));
            const_str_share('static, _t, result);
        }
        unwinding => {} // on_unwind_ens false: it cannot panic
    }
}
@*/
{
    match (*decoded, sign) {
        (FullDecoded::Nan, _) => "",
        (_, Sign::Minus) => {
            if negative {
                "-"
            } else {
                ""
            }
        }
        (_, Sign::MinusPlus) => {
            if negative {
                "-"
            } else {
                "+"
            }
        }
    }
}

/// Formats the given floating point number into the decimal form with at least
/// given number of fractional digits. The result is stored to the supplied parts
/// array while utilizing given byte buffer as a scratch. `upper` is currently
/// unused but left for the future decision to change the case of non-finite values,
/// i.e., `inf` and `nan`. The first part to be rendered is always a `Part::Sign`
/// (which can be an empty string if no sign is rendered).
///
/// `format_shortest` should be the underlying digit-generation function.
/// It should return the part of the buffer that it initialized.
/// You probably would want `strategy::grisu::format_shortest` for this.
///
/// `frac_digits` can be less than the number of actual fractional digits in `v`;
/// it will be ignored and full digits will be printed. It is only used to print
/// additional zeroes after rendered digits. Thus `frac_digits` of 0 means that
/// it will only print given digits and nothing else.
///
/// The byte buffer should be at least `MAX_SIG_DIGITS` bytes long.
/// There should be at least 4 parts available, due to the worst case like
/// `[+][0.][0000][2][0000]` with `frac_digits = 10`.
pub fn to_shortest_str<'a, T, F>(
    mut format_shortest: F,
    v: T,
    sign: Sign,
    frac_digits: usize,
    buf: &'a mut [MaybeUninit<u8>],
    parts: &'a mut [MaybeUninit<Part<'a>>],
) -> Formatted<'a>
where
    T: DecodableFloat,
    F: FnMut(&Decoded, &'a mut [MaybeUninit<u8>]) -> (&'a [u8], i16),
//@ req thread_token(?t) &*& t == currentThread &*& [?q]lifetime_token('a) &*& <F>.own(t, format_shortest) &*& <T>.own(t, v) &*& <Sign>.own(t, sign) &*& full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf)) &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts));
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& [_](<str>.share)('static, t, result.sign) &*& [_]array_share::<Part<'a>>('a, t, result.parts as *Part<'a>, result.parts.len()) &*& slice_ptr_valid::<Part<'a>>(result.parts as *Part<'a>, result.parts.len()) == true;
/*@
on_unwind_ens thread_token(t) &*& tos_at(?s) &*&
    if s == 0 {
        [q]lifetime_token('a)
    } else {
        type_interp::<u8>() &*& type_interp::<Part<'a>>() &*&
        close_full_borrow_token_strong_('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(t, parts), q) &*&
        slice_ptr_valid::<MaybeUninit<Part<'a>>>(parts as *MaybeUninit<Part<'a>>, parts.len()) == true &*&
        if s == 1 {
            init_prefix_hole::<Part<'a>>(t, parts as *Part<'a>, parts.len(), ?n) &*& *((parts as *Part<'a>) as *MaybeUninit<Part<'a>> + n) |-> ?_
        } else {
            0 < parts.len() &*&
            exists::<list<Part<'a>>>(?vs) &*& prefix_kept::<Part<'a>>(parts as *MaybeUninit<Part<'a>>, ?r, parts.len(), ?n) &*&
            slice_ref_initialized::<MaybeUninit<Part<'a>>>(r, parts.len()) &*&
            [1/2]std::slice::elems_or_empty::<MaybeUninit<Part<'a>>>(r, parts.len(), ?all) &*&
            take(n, all) == map(MaybeUninit::new, vs) &*& foreach(vs, own::<Part<'a>>(t)) &*& length(vs) == n
        }
    };
@*/
/*@
safety_proof {
    let o = call();
    match o {
        returning(result) => {
            assert [?f]array_share::<Part<'a>>('a, _t, result.parts as *Part<'a>, result.parts.len());
            close [f]slice_share::<Part<'a>>()('a, _t, result.parts);
            leak [f]slice_share::<Part<'a>>()('a, _t, result.parts);
            close num::imp::fmt::Formatted_own::<'a>(_t, result);
        }
        unwinding => { tos_recover::<'a>(_t, _q_a, parts); }
    }
}
@*/
{
    //@ close tos_at(0);
    //@ open_for_len::<Part<'a>>('a, t, parts);
    //@ on_unwind { close_after_len::<Part<'a>>('a, t, parts); leak <T>.own(t, v) &*& <Sign>.own(t, sign) &*& full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf)) &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts)); }
    assert!(parts.len() >= 4);
    //@ close_after_len::<Part<'a>>('a, t, parts);
    //@ open_for_len::<u8>('a, t, buf);
    //@ on_unwind { close_after_len::<u8>('a, t, buf); leak <T>.own(t, v) &*& <Sign>.own(t, sign) &*& full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf)) &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts)); }
    assert!(buf.len() >= MAX_SIG_DIGITS);
    //@ close_after_len::<u8>('a, t, buf);

    //@ on_unwind { leak <Sign>.own(t, sign) &*& full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf)) &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts)); }
    let (negative, /*@~mut@*/ full_decoded) = decode(v);
    //@ let sign0 = sign;
    //@ let fp = precreate_ref(&full_decoded);
    //@ init_ref_readonly(fp, 1/2);
    let sign = determine_sign(sign, &full_decoded, negative);
    //@ end_ref_readonly(fp);
    //@ leak <Sign>.own(t, sign0);
    //@ leak <(bool, FullDecoded)>.own(t, _);
    //@ const_str_share('static, t, sign_1);
    //@ let p = parts as *Part<'a>;
    //@ produce_type_interp::<u8>();
    //@ produce_type_interp::<Part<'a>>();
    //@ let k = begin_lifetime();
    //@ assert full_decoded |-> ?fd0;
    //@ open_enum_variant_shared(&full_decoded);
    /*@
    match fd0 {
        FullDecoded::Finite(d0) => { assert [?dc]points_to::<Decoded>(?dp, d0); let dq = precreate_ref(dp); init_ref_readonly(dq, 1/2); }
        FullDecoded::Nan => {}
        FullDecoded::Infinite => {}
        FullDecoded::Zero => {}
    }
    @*/
    match full_decoded {
        FullDecoded::Nan => {
            //@ end_lifetime(k);
            //@ close_enum_variant_shared(&full_decoded);
            //@ leak full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf));
            //@ parts_begin::<'a>(t, parts);
            //@ tos_go(1);
            parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"NaN"));
            //@ assert <&'static [u8; 3]>.own(t, ?l0);
            //@ extend_const::<'a, 3>(p, 0, l0);
            //@ begin_ref_prefix::<Part<'a>>(p, 1);
            //@ tos_go(2);
            // SAFETY: we just initialized the elements `..1`.
            Formatted { sign, parts: unsafe { parts[..1].assume_init_ref() } }
            //@ finish_parts::<'a>(t, parts, 1);
            //@ leak tos_at(_);
        }
        FullDecoded::Infinite => {
            //@ end_lifetime(k);
            //@ close_enum_variant_shared(&full_decoded);
            //@ leak full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf));
            //@ parts_begin::<'a>(t, parts);
            //@ tos_go(1);
            parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"inf"));
            //@ assert <&'static [u8; 3]>.own(t, ?l0);
            //@ extend_const::<'a, 3>(p, 0, l0);
            //@ begin_ref_prefix::<Part<'a>>(p, 1);
            //@ tos_go(2);
            // SAFETY: we just initialized the elements `..1`.
            Formatted { sign, parts: unsafe { parts[..1].assume_init_ref() } }
            //@ finish_parts::<'a>(t, parts, 1);
            //@ leak tos_at(_);
        }
        FullDecoded::Zero => {
            //@ end_lifetime(k);
            //@ close_enum_variant_shared(&full_decoded);
            //@ leak full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf));
            //@ parts_begin::<'a>(t, parts);
            //@ tos_go(1);
            if frac_digits > 0 {
                // [0.][0000]
                parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"0."));
                //@ assert <&'static [u8; 2]>.own(t, ?l0);
                //@ extend_const::<'a, 2>(p, 0, l0);
                //@ init_prefix_next::<Part<'a>>(p, 1);
                parts[1] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Zero(frac_digits));
                //@ extend_part::<'a>(p, 1);
                //@ begin_ref_prefix::<Part<'a>>(p, 2);
                //@ tos_go(2);
                Formatted {
                    sign,
                    // SAFETY: we just initialized the elements `..2`.
                    parts: unsafe { parts[..2].assume_init_ref() },
                }
                //@ finish_parts::<'a>(t, parts, 2);
                //@ leak tos_at(_);
            } else {
                parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"0"));
                //@ assert <&'static [u8; 1]>.own(t, ?l0);
                //@ extend_const::<'a, 1>(p, 0, l0);
                //@ begin_ref_prefix::<Part<'a>>(p, 1);
                //@ tos_go(2);
                Formatted {
                    sign,
                    // SAFETY: we just initialized the elements `..1`.
                    parts: unsafe { parts[..1].assume_init_ref() },
                }
                //@ finish_parts::<'a>(t, parts, 1);
                //@ leak tos_at(_);
            }
        }
        FullDecoded::Finite(ref decoded) => {
            //@ lend_Decoded(k, t, decoded);
            let r;
            {
                //@ let_lft 'x = k;
                //@ let dr = precreate_ref(decoded);
                //@ produce_type_interp::<Decoded>();
                //@ init_ref_share::<Decoded>(k, t, dr);
                //@ leak type_interp::<Decoded>();
                //@ let fd = open_frac_borrow(k, ref_initialized_(dr), 1/2);
                //@ open [fd]ref_initialized_::<Decoded>(dr)();
                let decoded1 = unsafe { &*(decoded as *const Decoded) };
                //@ close [fd]ref_initialized_::<Decoded>(dr)();
                //@ close_frac_borrow(fd, ref_initialized_(dr));
                //@ close_ref_own::<'x, Decoded>(decoded1);
                //@ close_ref_mut_own::<'a, [MaybeUninit<u8>]>(t, buf);
                //@ close_tuple_2_own::<&'x Decoded, &'a mut [MaybeUninit<u8>]>(t, std_tuple_2_::<&'x Decoded, &'a mut [MaybeUninit<u8>]> { 0: decoded1,1: buf });
                //@ on_unwind { end_lifetime(k); unlend_Decoded(k, t, decoded); end_ref_readonly(decoded); close_enum_variant_shared(&full_decoded); leak full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts)) &*& type_interp::<u8>() &*& type_interp::<Part<'a>>(); }
                r = format_shortest/*@::<F, (&'x Decoded, &'a mut [MaybeUninit<u8>]), 'static>@*/(decoded1, buf);
            }
            let (buf, exp) = r;
            //@ end_lifetime(k);
            //@ unlend_Decoded(k, t, decoded);
            //@ end_ref_readonly(decoded);
            //@ close_enum_variant_shared(&full_decoded);
            //@ assert <(&'a [u8], i16)>.own(t, ?r0);
            //@ open_tuple_2_own::<&'a [u8], i16>(t, r0);
            //@ leak <i16>.own(t, _);
            //@ ref_own_share::<'a, [u8]>(t, r0.0);
            //@ open slice_share::<u8>()('a, t, r0.0);
            //@ leak type_interp::<u8>() &*& type_interp::<Part<'a>>();
            //@ on_unwind { dts_recover::<'a>(t, q, r0.0, parts); }
            Formatted { sign, parts: digits_to_dec_str/*@::<'a>@*/(buf, exp, frac_digits, parts) }
            //@ leak tos_at(_);
        }
    }
    //@ on_unwind { close tos_at(0); }
}

/// Formats the given floating point number into the decimal form or
/// the exponential form, depending on the resulting exponent. The result is
/// stored to the supplied parts array while utilizing given byte buffer
/// as a scratch. `upper` is used to determine the case of non-finite values
/// (`inf` and `nan`) or the case of the exponent prefix (`e` or `E`).
/// The first part to be rendered is always a `Part::Sign` (which can be
/// an empty string if no sign is rendered).
///
/// `format_shortest` should be the underlying digit-generation function.
/// It should return the part of the buffer that it initialized.
/// You probably would want `strategy::grisu::format_shortest` for this.
///
/// The `dec_bounds` is a tuple `(lo, hi)` such that the number is formatted
/// as decimal only when `10^lo <= V < 10^hi`. Note that this is the *apparent* `V`
/// instead of the actual `v`! Thus any printed exponent in the exponential form
/// cannot be in this range, avoiding any confusion.
///
/// The byte buffer should be at least `MAX_SIG_DIGITS` bytes long.
/// There should be at least 6 parts available, due to the worst case like
/// `[+][1][.][2345][e][-][6]`.
pub fn to_shortest_exp_str<'a, T, F>(
    mut format_shortest: F,
    v: T,
    sign: Sign,
    dec_bounds: (i16, i16),
    upper: bool,
    buf: &'a mut [MaybeUninit<u8>],
    parts: &'a mut [MaybeUninit<Part<'a>>],
) -> Formatted<'a>
where
    T: DecodableFloat,
    F: FnMut(&Decoded, &'a mut [MaybeUninit<u8>]) -> (&'a [u8], i16),
//@ req thread_token(?t) &*& t == currentThread &*& [?q]lifetime_token('a) &*& <F>.own(t, format_shortest) &*& <T>.own(t, v) &*& <Sign>.own(t, sign) &*& full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf)) &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts));
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& [_](<str>.share)('static, t, result.sign) &*& [_]array_share::<Part<'a>>('a, t, result.parts as *Part<'a>, result.parts.len()) &*& slice_ptr_valid::<Part<'a>>(result.parts as *Part<'a>, result.parts.len()) == true;
/*@
on_unwind_ens thread_token(t) &*& tos_at(?s) &*&
    if s == 0 {
        [q]lifetime_token('a)
    } else {
        type_interp::<u8>() &*& type_interp::<Part<'a>>() &*&
        close_full_borrow_token_strong_('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(t, parts), q) &*&
        slice_ptr_valid::<MaybeUninit<Part<'a>>>(parts as *MaybeUninit<Part<'a>>, parts.len()) == true &*&
        if s == 1 {
            init_prefix_hole::<Part<'a>>(t, parts as *Part<'a>, parts.len(), ?n) &*& *((parts as *Part<'a>) as *MaybeUninit<Part<'a>> + n) |-> ?_
        } else {
            0 < parts.len() &*&
            exists::<list<Part<'a>>>(?vs) &*& prefix_kept::<Part<'a>>(parts as *MaybeUninit<Part<'a>>, ?r, parts.len(), ?n) &*&
            slice_ref_initialized::<MaybeUninit<Part<'a>>>(r, parts.len()) &*&
            [1/2]std::slice::elems_or_empty::<MaybeUninit<Part<'a>>>(r, parts.len(), ?all) &*&
            take(n, all) == map(MaybeUninit::new, vs) &*& foreach(vs, own::<Part<'a>>(t)) &*& length(vs) == n
        }
    };
@*/
/*@
safety_proof {
    leak <(i16, i16)>.own(_t, dec_bounds);
    let o = call();
    match o {
        returning(result) => {
            assert [?f]array_share::<Part<'a>>('a, _t, result.parts as *Part<'a>, result.parts.len());
            close [f]slice_share::<Part<'a>>()('a, _t, result.parts);
            leak [f]slice_share::<Part<'a>>()('a, _t, result.parts);
            close num::imp::fmt::Formatted_own::<'a>(_t, result);
        }
        unwinding => { tos_recover::<'a>(_t, _q_a, parts); }
    }
}
@*/
{
    //@ close tos_at(0);
    //@ open_for_len::<Part<'a>>('a, t, parts);
    //@ on_unwind { close_after_len::<Part<'a>>('a, t, parts); leak <T>.own(t, v) &*& <Sign>.own(t, sign) &*& full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf)) &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts)); }
    assert!(parts.len() >= 6);
    //@ close_after_len::<Part<'a>>('a, t, parts);
    //@ open_for_len::<u8>('a, t, buf);
    //@ on_unwind { close_after_len::<u8>('a, t, buf); leak <T>.own(t, v) &*& <Sign>.own(t, sign) &*& full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf)) &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts)); }
    assert!(buf.len() >= MAX_SIG_DIGITS);
    //@ close_after_len::<u8>('a, t, buf);
    //@ on_unwind { leak <T>.own(t, v) &*& <Sign>.own(t, sign) &*& full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf)) &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts)); }
    assert!(dec_bounds.0 <= dec_bounds.1);

    //@ on_unwind { leak <Sign>.own(t, sign) &*& full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf)) &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts)); }
    let (negative, /*@~mut@*/ full_decoded) = decode(v);
    //@ let sign0 = sign;
    //@ let fp = precreate_ref(&full_decoded);
    //@ init_ref_readonly(fp, 1/2);
    let sign = determine_sign(sign, &full_decoded, negative);
    //@ end_ref_readonly(fp);
    //@ leak <Sign>.own(t, sign0);
    //@ leak <(bool, FullDecoded)>.own(t, _);
    //@ const_str_share('static, t, sign_1);
    //@ let p = parts as *Part<'a>;
    //@ produce_type_interp::<u8>();
    //@ produce_type_interp::<Part<'a>>();
    //@ let k = begin_lifetime();
    //@ assert full_decoded |-> ?fd0;
    //@ open_enum_variant_shared(&full_decoded);
    /*@
    match fd0 {
        FullDecoded::Finite(d0) => { assert [?dc]points_to::<Decoded>(?dp, d0); let dq = precreate_ref(dp); init_ref_readonly(dq, 1/2); }
        FullDecoded::Nan => {}
        FullDecoded::Infinite => {}
        FullDecoded::Zero => {}
    }
    @*/
    match full_decoded {
        FullDecoded::Nan => {
            //@ end_lifetime(k);
            //@ close_enum_variant_shared(&full_decoded);
            //@ leak full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf));
            //@ parts_begin::<'a>(t, parts);
            //@ tos_go(1);
            parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"NaN"));
            //@ assert <&'static [u8; 3]>.own(t, ?l0);
            //@ extend_const::<'a, 3>(p, 0, l0);
            //@ begin_ref_prefix::<Part<'a>>(p, 1);
            //@ tos_go(2);
            // SAFETY: we just initialized the elements `..1`.
            Formatted { sign, parts: unsafe { parts[..1].assume_init_ref() } }
            //@ finish_parts::<'a>(t, parts, 1);
            //@ leak tos_at(_);
        }
        FullDecoded::Infinite => {
            //@ end_lifetime(k);
            //@ close_enum_variant_shared(&full_decoded);
            //@ leak full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf));
            //@ parts_begin::<'a>(t, parts);
            //@ tos_go(1);
            parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"inf"));
            //@ assert <&'static [u8; 3]>.own(t, ?l0);
            //@ extend_const::<'a, 3>(p, 0, l0);
            //@ begin_ref_prefix::<Part<'a>>(p, 1);
            //@ tos_go(2);
            // SAFETY: we just initialized the elements `..1`.
            Formatted { sign, parts: unsafe { parts[..1].assume_init_ref() } }
            //@ finish_parts::<'a>(t, parts, 1);
            //@ leak tos_at(_);
        }
        FullDecoded::Zero => {
            //@ end_lifetime(k);
            //@ close_enum_variant_shared(&full_decoded);
            //@ leak full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf));
            //@ parts_begin::<'a>(t, parts);
            //@ tos_go(1);
            parts[0] = if dec_bounds.0 <= 0 && 0 < dec_bounds.1 {
                MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"0"))
            } else {
                MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(if upper { b"0E0" } else { b"0e0" }))
            };
            /*@
            if dec_bounds.0 <= 0 && 0 < dec_bounds.1 {
                assert <&'static [u8; 1]>.own(t, ?l0);
                extend_const::<'a, 1>(p, 0, l0);
            } else {
                assert <&'static [u8; 3]>.own(t, ?l0);
                extend_const::<'a, 3>(p, 0, l0);
            }
            @*/
            //@ begin_ref_prefix::<Part<'a>>(p, 1);
            //@ tos_go(2);
            // SAFETY: we just initialized the elements `..1`.
            Formatted { sign, parts: unsafe { parts[..1].assume_init_ref() } }
            //@ finish_parts::<'a>(t, parts, 1);
            //@ leak tos_at(_);
        }
        FullDecoded::Finite(ref decoded) => {
            //@ lend_Decoded(k, t, decoded);
            let r;
            {
                //@ let_lft 'x = k;
                //@ let dr = precreate_ref(decoded);
                //@ produce_type_interp::<Decoded>();
                //@ init_ref_share::<Decoded>(k, t, dr);
                //@ leak type_interp::<Decoded>();
                //@ let fd = open_frac_borrow(k, ref_initialized_(dr), 1/2);
                //@ open [fd]ref_initialized_::<Decoded>(dr)();
                let decoded1 = unsafe { &*(decoded as *const Decoded) };
                //@ close [fd]ref_initialized_::<Decoded>(dr)();
                //@ close_frac_borrow(fd, ref_initialized_(dr));
                //@ close_ref_own::<'x, Decoded>(decoded1);
                //@ close_ref_mut_own::<'a, [MaybeUninit<u8>]>(t, buf);
                //@ close_tuple_2_own::<&'x Decoded, &'a mut [MaybeUninit<u8>]>(t, std_tuple_2_::<&'x Decoded, &'a mut [MaybeUninit<u8>]> { 0: decoded1,1: buf });
                //@ on_unwind { end_lifetime(k); unlend_Decoded(k, t, decoded); end_ref_readonly(decoded); close_enum_variant_shared(&full_decoded); leak full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts)) &*& type_interp::<u8>() &*& type_interp::<Part<'a>>(); }
                r = format_shortest/*@::<F, (&'x Decoded, &'a mut [MaybeUninit<u8>]), 'static>@*/(decoded1, buf);
            }
            let (buf, exp) = r;
            //@ end_lifetime(k);
            //@ unlend_Decoded(k, t, decoded);
            //@ end_ref_readonly(decoded);
            //@ close_enum_variant_shared(&full_decoded);
            //@ assert <(&'a [u8], i16)>.own(t, ?r0);
            //@ open_tuple_2_own::<&'a [u8], i16>(t, r0);
            //@ leak <i16>.own(t, _);
            //@ ref_own_share::<'a, [u8]>(t, r0.0);
            //@ open slice_share::<u8>()('a, t, r0.0);
            //@ leak type_interp::<u8>() &*& type_interp::<Part<'a>>();
            let vis_exp = exp as i32 - 1;
            let parts = if dec_bounds.0 as i32 <= vis_exp && vis_exp < dec_bounds.1 as i32 {
                //@ on_unwind { dts_recover::<'a>(t, q, r0.0, parts); }
                digits_to_dec_str/*@::<'a>@*/(buf, exp, 0, parts)
            } else {
                //@ on_unwind { dts_recover::<'a>(t, q, r0.0, parts); }
                digits_to_exp_str/*@::<'a>@*/(buf, exp, 0, upper, parts)
            };
            Formatted { sign, parts }
            //@ leak tos_at(_);
        }
    }
    //@ on_unwind { close tos_at(0); }
}

/// Returns a rather crude approximation (upper bound) for the maximum buffer size
/// calculated from the given decoded exponent.
///
/// The exact limit is:
///
/// - when `exp < 0`, the maximum length is `ceil(log_10 (5^-exp * (2^64 - 1)))`.
/// - when `exp >= 0`, the maximum length is `ceil(log_10 (2^exp * (2^64 - 1)))`.
///
/// `ceil(log_10 (x^exp * (2^64 - 1)))` is less than `ceil(log_10 (2^64 - 1)) +
/// ceil(exp * log_10 x)`, which is in turn less than `20 + (1 + exp * log_10 x)`.
/// We use the facts that `log_10 2 < 5/16` and `log_10 5 < 12/16`, which is
/// enough for our purposes.
///
/// Why do we need this? `format_exact` functions will fill the entire buffer
/// unless limited by the last digit restriction, but it is possible that
/// the number of digits requested is ridiculously large (say, 30,000 digits).
/// The vast majority of buffer will be filled with zeroes, so we don't want to
/// allocate all the buffer beforehand. Consequently, for any given arguments,
/// 826 bytes of buffer should be sufficient for `f64`. Compare this with
/// the actual number for the worst case: 770 bytes (when `exp = -1074`).
fn estimate_max_buf_len(exp: i16) -> usize
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens false;
//@ safety_proof { leak i16_own(_t, exp); call(); }
{
    21 + ((if exp < 0 { -12 } else { 5 } * exp as i32) as usize >> 4)
}

/// Formats given floating point number into the exponential form with
/// exactly given number of fractional digits. The result is stored to
/// the supplied parts array while utilizing given byte buffer as a scratch.
/// `upper` is used to determine the case of the exponent prefix (`e` or `E`).
/// The first part to be rendered is always a `Part::Sign` (which can be
/// an empty string if no sign is rendered).
///
/// `format_exact` should be the underlying digit-generation function.
/// It should return the part of the buffer that it initialized.
/// You probably would want `strategy::grisu::format_exact` for this.
///
/// The returned format is `[sign][digit][.fraction?][zero padding?][e|E][exponent]`.
///
/// The byte buffer should be at least `frac_digits + 1` bytes long unless
/// `frac_digits` is so large that only the fixed number of digits will be ever written.
/// (The tipping point for `f64` is about 800, so 1000 bytes should be enough.)
/// There should be at least 6 parts available, due to the worst case like
/// `[+][1][.][2345][e][-][6]`.
pub fn to_exact_exp_str<'a, T, F>(
    mut format_exact: F,
    v: T,
    sign: Sign,
    frac_digits: usize,
    upper: bool,
    buf: &'a mut [MaybeUninit<u8>],
    parts: &'a mut [MaybeUninit<Part<'a>>],
) -> Formatted<'a>
where
    T: DecodableFloat,
    F: FnMut(&Decoded, &'a mut [MaybeUninit<u8>], i16) -> (&'a [u8], i16),
//@ req thread_token(?t) &*& t == currentThread &*& [?q]lifetime_token('a) &*& <F>.own(t, format_exact) &*& <T>.own(t, v) &*& <Sign>.own(t, sign) &*& full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf)) &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts));
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& [_](<str>.share)('static, t, result.sign) &*& [_]array_share::<Part<'a>>('a, t, result.parts as *Part<'a>, result.parts.len()) &*& slice_ptr_valid::<Part<'a>>(result.parts as *Part<'a>, result.parts.len()) == true;
/*@
on_unwind_ens thread_token(t) &*& tos_at(?s) &*&
    if s == 0 {
        [q]lifetime_token('a)
    } else {
        type_interp::<u8>() &*& type_interp::<Part<'a>>() &*&
        close_full_borrow_token_strong_('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(t, parts), q) &*&
        slice_ptr_valid::<MaybeUninit<Part<'a>>>(parts as *MaybeUninit<Part<'a>>, parts.len()) == true &*&
        if s == 1 {
            init_prefix_hole::<Part<'a>>(t, parts as *Part<'a>, parts.len(), ?n) &*& *((parts as *Part<'a>) as *MaybeUninit<Part<'a>> + n) |-> ?_
        } else {
            0 < parts.len() &*&
            exists::<list<Part<'a>>>(?vs) &*& prefix_kept::<Part<'a>>(parts as *MaybeUninit<Part<'a>>, ?r, parts.len(), ?n) &*&
            slice_ref_initialized::<MaybeUninit<Part<'a>>>(r, parts.len()) &*&
            [1/2]std::slice::elems_or_empty::<MaybeUninit<Part<'a>>>(r, parts.len(), ?all) &*&
            take(n, all) == map(MaybeUninit::new, vs) &*& foreach(vs, own::<Part<'a>>(t)) &*& length(vs) == n
        }
    };
@*/
/*@
safety_proof {
    let o = call();
    match o {
        returning(result) => {
            assert [?f]array_share::<Part<'a>>('a, _t, result.parts as *Part<'a>, result.parts.len());
            close [f]slice_share::<Part<'a>>()('a, _t, result.parts);
            leak [f]slice_share::<Part<'a>>()('a, _t, result.parts);
            close num::imp::fmt::Formatted_own::<'a>(_t, result);
        }
        unwinding => { tos_recover::<'a>(_t, _q_a, parts); }
    }
}
@*/
{
    //@ close tos_at(0);
    //@ open_for_len::<Part<'a>>('a, t, parts);
    //@ on_unwind { close_after_len::<Part<'a>>('a, t, parts); leak <T>.own(t, v) &*& <Sign>.own(t, sign) &*& full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf)) &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts)); }
    assert!(parts.len() >= 6);
    //@ close_after_len::<Part<'a>>('a, t, parts);

    //@ on_unwind { leak <Sign>.own(t, sign) &*& full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf)) &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts)); }
    let (negative, /*@~mut@*/ full_decoded) = decode(v);
    //@ let sign0 = sign;
    //@ let fp = precreate_ref(&full_decoded);
    //@ init_ref_readonly(fp, 1/2);
    let sign = determine_sign(sign, &full_decoded, negative);
    //@ end_ref_readonly(fp);
    //@ leak <Sign>.own(t, sign0);
    //@ leak <(bool, FullDecoded)>.own(t, _);
    //@ const_str_share('static, t, sign_1);
    //@ let p = parts as *Part<'a>;
    //@ produce_type_interp::<u8>();
    //@ produce_type_interp::<Part<'a>>();
    //@ let k = begin_lifetime();
    //@ assert full_decoded |-> ?fd0;
    //@ open_enum_variant_shared(&full_decoded);
    /*@
    match fd0 {
        FullDecoded::Finite(d0) => { assert [?dc]points_to::<Decoded>(?dp, d0); let dq = precreate_ref(dp); init_ref_readonly(dq, 1/2); }
        FullDecoded::Nan => {}
        FullDecoded::Infinite => {}
        FullDecoded::Zero => {}
    }
    @*/
    match full_decoded {
        FullDecoded::Nan => {
            //@ end_lifetime(k);
            //@ close_enum_variant_shared(&full_decoded);
            //@ leak full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf));
            //@ parts_begin::<'a>(t, parts);
            //@ tos_go(1);
            parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"NaN"));
            //@ assert <&'static [u8; 3]>.own(t, ?l0);
            //@ extend_const::<'a, 3>(p, 0, l0);
            //@ begin_ref_prefix::<Part<'a>>(p, 1);
            //@ tos_go(2);
            // SAFETY: we just initialized the elements `..1`.
            Formatted { sign, parts: unsafe { parts[..1].assume_init_ref() } }
            //@ finish_parts::<'a>(t, parts, 1);
            //@ leak tos_at(_);
        }
        FullDecoded::Infinite => {
            //@ end_lifetime(k);
            //@ close_enum_variant_shared(&full_decoded);
            //@ leak full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf));
            //@ parts_begin::<'a>(t, parts);
            //@ tos_go(1);
            parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"inf"));
            //@ assert <&'static [u8; 3]>.own(t, ?l0);
            //@ extend_const::<'a, 3>(p, 0, l0);
            //@ begin_ref_prefix::<Part<'a>>(p, 1);
            //@ tos_go(2);
            // SAFETY: we just initialized the elements `..1`.
            Formatted { sign, parts: unsafe { parts[..1].assume_init_ref() } }
            //@ finish_parts::<'a>(t, parts, 1);
            //@ leak tos_at(_);
        }
        FullDecoded::Zero => {
            //@ end_lifetime(k);
            //@ close_enum_variant_shared(&full_decoded);
            //@ leak full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf));
            //@ parts_begin::<'a>(t, parts);
            //@ tos_go(1);
            if frac_digits > 0 {
                // [0.][0000][e0]
                parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"0."));
                //@ assert <&'static [u8; 2]>.own(t, ?l0);
                //@ extend_const::<'a, 2>(p, 0, l0);
                //@ init_prefix_next::<Part<'a>>(p, 1);
                parts[1] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Zero(frac_digits));
                //@ extend_part::<'a>(p, 1);
                //@ init_prefix_next::<Part<'a>>(p, 2);
                parts[2] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(if upper { b"E0" } else { b"e0" }));
                //@ assert <&'static [u8; 2]>.own(t, ?l2);
                //@ extend_const::<'a, 2>(p, 2, l2);
                //@ begin_ref_prefix::<Part<'a>>(p, 3);
                //@ tos_go(2);
                Formatted {
                    sign,
                    // SAFETY: we just initialized the elements `..3`.
                    parts: unsafe { parts[..3].assume_init_ref() },
                }
                //@ finish_parts::<'a>(t, parts, 3);
                //@ leak tos_at(_);
            } else {
                parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(if upper { b"0E0" } else { b"0e0" }));
                //@ assert <&'static [u8; 3]>.own(t, ?l0);
                //@ extend_const::<'a, 3>(p, 0, l0);
                //@ begin_ref_prefix::<Part<'a>>(p, 1);
                //@ tos_go(2);
                Formatted {
                    sign,
                    // SAFETY: we just initialized the elements `..1`.
                    parts: unsafe { parts[..1].assume_init_ref() },
                }
                //@ finish_parts::<'a>(t, parts, 1);
                //@ leak tos_at(_);
            }
        }
        FullDecoded::Finite(ref decoded) => {
            //@ open_points_to(decoded);
            let maxlen = estimate_max_buf_len(decoded.exp);
            //@ close_points_to(decoded, 1/4);
            //@ produce_limits(maxlen);
            // Scratch space is only needed for the significant digits that `format_exact` can
            // actually generate. Any remaining requested fractional precision becomes a trailing
            // `Part::Zero`.
            let sig_digits = if frac_digits < maxlen { frac_digits + 1 } else { maxlen };
            //@ open_for_len::<u8>('a, t, buf);
            //@ on_unwind { close_after_len::<u8>('a, t, buf); end_lifetime(k); end_ref_readonly(decoded); close_enum_variant_shared(&full_decoded); leak full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf)) &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts)) &*& type_interp::<u8>() &*& type_interp::<Part<'a>>(); }
            assert!(buf.len() >= sig_digits);
            //@ close_after_len::<u8>('a, t, buf);

            //@ lend_Decoded(k, t, decoded);
            let r;
            {
                //@ let_lft 'x = k;
                //@ let dr = precreate_ref(decoded);
                //@ produce_type_interp::<Decoded>();
                //@ init_ref_share::<Decoded>(k, t, dr);
                //@ leak type_interp::<Decoded>();
                //@ let fd = open_frac_borrow(k, ref_initialized_(dr), 1/2);
                //@ open [fd]ref_initialized_::<Decoded>(dr)();
                let decoded1 = unsafe { &*(decoded as *const Decoded) };
                //@ close [fd]ref_initialized_::<Decoded>(dr)();
                //@ close_frac_borrow(fd, ref_initialized_(dr));
                //@ on_unwind { end_lifetime(k); unlend_Decoded(k, t, decoded); end_ref_readonly(decoded); close_enum_variant_shared(&full_decoded); leak full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts)) &*& type_interp::<u8>() &*& type_interp::<Part<'a>>(); }
                r = format_exact/*@::<F, (&'x Decoded, &'a mut [MaybeUninit<u8>], i16), 'static>@*/(
                    decoded1,
                    {
                        //@ open_for_len::<u8>('a, t, buf);
                        //@ on_unwind { close_after_len::<u8>('a, t, buf); end_lifetime(k); unlend_Decoded(k, t, decoded); end_ref_readonly(decoded); close_enum_variant_shared(&full_decoded); leak full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf)) &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts)) &*& type_interp::<u8>() &*& type_interp::<Part<'a>>(); }
                        let buf1 = &mut buf[..sig_digits];
                        //@ close_after_len::<u8>('a, t, buf);
                        //@ shrink_slice_borrow::<MaybeUninit<u8>>('a, t, buf, buf1);
                        //@ close_ref_own::<'x, Decoded>(decoded1);
                        //@ close_ref_mut_own::<'a, [MaybeUninit<u8>]>(t, buf1);
                        //@ close i16_own(t, -32768);
                        //@ close_tuple_3_own::<&'x Decoded, &'a mut [MaybeUninit<u8>], i16>(t, std_tuple_3_::<&'x Decoded, &'a mut [MaybeUninit<u8>], i16> { 0: decoded1,1: buf1, 2: -32768 });
                        buf1
                    },
                    i16::MIN,
                );
            }
            //@ end_lifetime(k);
            //@ unlend_Decoded(k, t, decoded);
            //@ end_ref_readonly(decoded);
            //@ close_enum_variant_shared(&full_decoded);
            //@ assert <(&'a [u8], i16)>.own(t, ?r0);
            //@ open_tuple_2_own::<&'a [u8], i16>(t, r0);
            //@ leak <i16>.own(t, _);
            //@ ref_own_share::<'a, [u8]>(t, r0.0);
            //@ open slice_share::<u8>()('a, t, r0.0);
            //@ leak type_interp::<u8>() &*& type_interp::<Part<'a>>();
            let (buf, exp) = r;
            //@ on_unwind { dts_recover::<'a>(t, q, r0.0, parts); }
            Formatted { sign, parts: digits_to_exp_str/*@::<'a>@*/(buf, exp, frac_digits, upper, parts) }
            //@ leak tos_at(_);
        }
    }
    //@ on_unwind { close tos_at(0); }
}

/// Formats given floating point number into the decimal form with exactly
/// given number of fractional digits. The result is stored to the supplied parts
/// array while utilizing given byte buffer as a scratch. `upper` is currently
/// unused but left for the future decision to change the case of non-finite values,
/// i.e., `inf` and `nan`. The first part to be rendered is always a `Part::Sign`
/// (which can be an empty string if no sign is rendered).
///
/// `format_exact` should be the underlying digit-generation function.
/// It should return the part of the buffer that it initialized.
/// You probably would want `strategy::grisu::format_exact` for this.
///
/// The byte buffer should be enough for the output unless `frac_digits` is
/// so large that only the fixed number of digits will be ever written.
/// (The tipping point for `f64` is about 800, and 1000 bytes should be enough.)
/// There should be at least 4 parts available, due to the worst case like
/// `[+][0.][0000][2][0000]` with `frac_digits = 10`.
pub fn to_exact_fixed_str<'a, T, F>(
    mut format_exact: F,
    v: T,
    sign: Sign,
    frac_digits: usize,
    buf: &'a mut [MaybeUninit<u8>],
    parts: &'a mut [MaybeUninit<Part<'a>>],
) -> Formatted<'a>
where
    T: DecodableFloat,
    F: FnMut(&Decoded, &'a mut [MaybeUninit<u8>], i16) -> (&'a [u8], i16),
//@ req thread_token(?t) &*& t == currentThread &*& [?q]lifetime_token('a) &*& <F>.own(t, format_exact) &*& <T>.own(t, v) &*& <Sign>.own(t, sign) &*& full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf)) &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts));
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& [_](<str>.share)('static, t, result.sign) &*& [_]array_share::<Part<'a>>('a, t, result.parts as *Part<'a>, result.parts.len()) &*& slice_ptr_valid::<Part<'a>>(result.parts as *Part<'a>, result.parts.len()) == true;
/*@
on_unwind_ens thread_token(t) &*& tos_at(?s) &*&
    if s == 0 {
        [q]lifetime_token('a)
    } else {
        type_interp::<u8>() &*& type_interp::<Part<'a>>() &*&
        close_full_borrow_token_strong_('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(t, parts), q) &*&
        slice_ptr_valid::<MaybeUninit<Part<'a>>>(parts as *MaybeUninit<Part<'a>>, parts.len()) == true &*&
        if s == 1 {
            init_prefix_hole::<Part<'a>>(t, parts as *Part<'a>, parts.len(), ?n) &*& *((parts as *Part<'a>) as *MaybeUninit<Part<'a>> + n) |-> ?_
        } else {
            0 < parts.len() &*&
            exists::<list<Part<'a>>>(?vs) &*& prefix_kept::<Part<'a>>(parts as *MaybeUninit<Part<'a>>, ?r, parts.len(), ?n) &*&
            slice_ref_initialized::<MaybeUninit<Part<'a>>>(r, parts.len()) &*&
            [1/2]std::slice::elems_or_empty::<MaybeUninit<Part<'a>>>(r, parts.len(), ?all) &*&
            take(n, all) == map(MaybeUninit::new, vs) &*& foreach(vs, own::<Part<'a>>(t)) &*& length(vs) == n
        }
    };
@*/
/*@
safety_proof {
    let o = call();
    match o {
        returning(result) => {
            assert [?f]array_share::<Part<'a>>('a, _t, result.parts as *Part<'a>, result.parts.len());
            close [f]slice_share::<Part<'a>>()('a, _t, result.parts);
            leak [f]slice_share::<Part<'a>>()('a, _t, result.parts);
            close num::imp::fmt::Formatted_own::<'a>(_t, result);
        }
        unwinding => { tos_recover::<'a>(_t, _q_a, parts); }
    }
}
@*/
{
    //@ close tos_at(0);
    //@ open_for_len::<Part<'a>>('a, t, parts);
    //@ on_unwind { close_after_len::<Part<'a>>('a, t, parts); leak <T>.own(t, v) &*& <Sign>.own(t, sign) &*& full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf)) &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts)); }
    assert!(parts.len() >= 4);
    //@ close_after_len::<Part<'a>>('a, t, parts);

    //@ on_unwind { leak <Sign>.own(t, sign) &*& full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf)) &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts)); }
    let (negative, /*@~mut@*/ full_decoded) = decode(v);
    //@ let sign0 = sign;
    //@ let fp = precreate_ref(&full_decoded);
    //@ init_ref_readonly(fp, 1/2);
    let sign = determine_sign(sign, &full_decoded, negative);
    //@ end_ref_readonly(fp);
    //@ leak <Sign>.own(t, sign0);
    //@ leak <(bool, FullDecoded)>.own(t, _);
    //@ const_str_share('static, t, sign_1);
    //@ let p = parts as *Part<'a>;
    //@ produce_type_interp::<u8>();
    //@ produce_type_interp::<Part<'a>>();
    //@ let k = begin_lifetime();
    //@ assert full_decoded |-> ?fd0;
    //@ open_enum_variant_shared(&full_decoded);
    /*@
    match fd0 {
        FullDecoded::Finite(d0) => { assert [?dc]points_to::<Decoded>(?dp, d0); let dq = precreate_ref(dp); init_ref_readonly(dq, 1/2); }
        FullDecoded::Nan => {}
        FullDecoded::Infinite => {}
        FullDecoded::Zero => {}
    }
    @*/
    match full_decoded {
        FullDecoded::Nan => {
            //@ end_lifetime(k);
            //@ close_enum_variant_shared(&full_decoded);
            //@ leak full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf));
            //@ parts_begin::<'a>(t, parts);
            //@ tos_go(1);
            parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"NaN"));
            //@ assert <&'static [u8; 3]>.own(t, ?l0);
            //@ extend_const::<'a, 3>(p, 0, l0);
            //@ begin_ref_prefix::<Part<'a>>(p, 1);
            //@ tos_go(2);
            // SAFETY: we just initialized the elements `..1`.
            Formatted { sign, parts: unsafe { parts[..1].assume_init_ref() } }
            //@ finish_parts::<'a>(t, parts, 1);
            //@ leak tos_at(_);
        }
        FullDecoded::Infinite => {
            //@ end_lifetime(k);
            //@ close_enum_variant_shared(&full_decoded);
            //@ leak full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf));
            //@ parts_begin::<'a>(t, parts);
            //@ tos_go(1);
            parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"inf"));
            //@ assert <&'static [u8; 3]>.own(t, ?l0);
            //@ extend_const::<'a, 3>(p, 0, l0);
            //@ begin_ref_prefix::<Part<'a>>(p, 1);
            //@ tos_go(2);
            // SAFETY: we just initialized the elements `..1`.
            Formatted { sign, parts: unsafe { parts[..1].assume_init_ref() } }
            //@ finish_parts::<'a>(t, parts, 1);
            //@ leak tos_at(_);
        }
        FullDecoded::Zero => {
            //@ end_lifetime(k);
            //@ close_enum_variant_shared(&full_decoded);
            //@ leak full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf));
            //@ parts_begin::<'a>(t, parts);
            //@ tos_go(1);
            if frac_digits > 0 {
                // [0.][0000]
                parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"0."));
                //@ assert <&'static [u8; 2]>.own(t, ?l0);
                //@ extend_const::<'a, 2>(p, 0, l0);
                //@ init_prefix_next::<Part<'a>>(p, 1);
                parts[1] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Zero(frac_digits));
                //@ extend_part::<'a>(p, 1);
                //@ begin_ref_prefix::<Part<'a>>(p, 2);
                //@ tos_go(2);
                Formatted {
                    sign,
                    // SAFETY: we just initialized the elements `..2`.
                    parts: unsafe { parts[..2].assume_init_ref() },
                }
                //@ finish_parts::<'a>(t, parts, 2);
                //@ leak tos_at(_);
            } else {
                parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"0"));
                //@ assert <&'static [u8; 1]>.own(t, ?l0);
                //@ extend_const::<'a, 1>(p, 0, l0);
                //@ begin_ref_prefix::<Part<'a>>(p, 1);
                //@ tos_go(2);
                Formatted {
                    sign,
                    // SAFETY: we just initialized the elements `..1`.
                    parts: unsafe { parts[..1].assume_init_ref() },
                }
                //@ finish_parts::<'a>(t, parts, 1);
                //@ leak tos_at(_);
            }
        }
        FullDecoded::Finite(ref decoded) => {
            //@ open_points_to(decoded);
            let maxlen = estimate_max_buf_len(decoded.exp);
            //@ close_points_to(decoded, 1/4);
            //@ produce_limits(maxlen);
            //@ open_for_len::<u8>('a, t, buf);
            //@ on_unwind { close_after_len::<u8>('a, t, buf); end_lifetime(k); end_ref_readonly(decoded); close_enum_variant_shared(&full_decoded); leak full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf)) &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts)) &*& type_interp::<u8>() &*& type_interp::<Part<'a>>(); }
            assert!(buf.len() >= maxlen);
            //@ close_after_len::<u8>('a, t, buf);

            // it *is* possible that `frac_digits` is ridiculously large.
            // `format_exact` will end rendering digits much earlier in this case,
            // because we are strictly limited by `maxlen`.
            let limit = if frac_digits < 0x8000 { -(frac_digits as i16) } else { i16::MIN };
            //@ lend_Decoded(k, t, decoded);
            let r;
            {
                //@ let_lft 'x = k;
                //@ let dr = precreate_ref(decoded);
                //@ produce_type_interp::<Decoded>();
                //@ init_ref_share::<Decoded>(k, t, dr);
                //@ leak type_interp::<Decoded>();
                //@ let fd = open_frac_borrow(k, ref_initialized_(dr), 1/2);
                //@ open [fd]ref_initialized_::<Decoded>(dr)();
                let decoded1 = unsafe { &*(decoded as *const Decoded) };
                //@ close [fd]ref_initialized_::<Decoded>(dr)();
                //@ close_frac_borrow(fd, ref_initialized_(dr));
                //@ on_unwind { end_lifetime(k); unlend_Decoded(k, t, decoded); end_ref_readonly(decoded); close_enum_variant_shared(&full_decoded); leak full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts)) &*& type_interp::<u8>() &*& type_interp::<Part<'a>>(); }
                r = format_exact/*@::<F, (&'x Decoded, &'a mut [MaybeUninit<u8>], i16), 'static>@*/(
                    decoded1,
                    {
                        //@ open_for_len::<u8>('a, t, buf);
                        //@ on_unwind { close_after_len::<u8>('a, t, buf); end_lifetime(k); unlend_Decoded(k, t, decoded); end_ref_readonly(decoded); close_enum_variant_shared(&full_decoded); leak full_borrow('a, (<[MaybeUninit<u8>]>.full_borrow_content)(t, buf)) &*& full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts)) &*& type_interp::<u8>() &*& type_interp::<Part<'a>>(); }
                        let buf1 = &mut buf[..maxlen];
                        //@ close_after_len::<u8>('a, t, buf);
                        //@ shrink_slice_borrow::<MaybeUninit<u8>>('a, t, buf, buf1);
                        //@ close_ref_own::<'x, Decoded>(decoded1);
                        //@ close_ref_mut_own::<'a, [MaybeUninit<u8>]>(t, buf1);
                        //@ close i16_own(t, limit);
                        //@ close_tuple_3_own::<&'x Decoded, &'a mut [MaybeUninit<u8>], i16>(t, std_tuple_3_::<&'x Decoded, &'a mut [MaybeUninit<u8>], i16> { 0: decoded1,1: buf1, 2: limit });
                        buf1
                    },
                    limit,
                );
            }
            //@ end_lifetime(k);
            //@ unlend_Decoded(k, t, decoded);
            //@ end_ref_readonly(decoded);
            //@ close_enum_variant_shared(&full_decoded);
            //@ assert <(&'a [u8], i16)>.own(t, ?r0);
            //@ open_tuple_2_own::<&'a [u8], i16>(t, r0);
            //@ leak <i16>.own(t, _);
            //@ ref_own_share::<'a, [u8]>(t, r0.0);
            //@ open slice_share::<u8>()('a, t, r0.0);
            let (buf, exp) = r;
            if exp <= limit {
                // the restriction couldn't been met, so this should render like zero no matter
                // `exp` was. this does not include the case that the restriction has been met
                // only after the final rounding-up; it's a regular case with `exp = limit + 1`.
                debug_assert_eq!(buf.len(), 0);
                //@ parts_begin::<'a>(t, parts);
                //@ tos_go(1);
                if frac_digits > 0 {
                    // [0.][0000]
                    parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"0."));
                    //@ assert <&'static [u8; 2]>.own(t, ?l0);
                    //@ extend_const::<'a, 2>(p, 0, l0);
                    //@ init_prefix_next::<Part<'a>>(p, 1);
                    parts[1] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Zero(frac_digits));
                    //@ extend_part::<'a>(p, 1);
                    //@ begin_ref_prefix::<Part<'a>>(p, 2);
                    //@ tos_go(2);
                    Formatted {
                        sign,
                        // SAFETY: we just initialized the elements `..2`.
                        parts: unsafe { parts[..2].assume_init_ref() },
                    }
                    //@ finish_parts::<'a>(t, parts, 2);
                    //@ leak tos_at(_);
                } else {
                    parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"0"));
                    //@ assert <&'static [u8; 1]>.own(t, ?l0);
                    //@ extend_const::<'a, 1>(p, 0, l0);
                    //@ begin_ref_prefix::<Part<'a>>(p, 1);
                    //@ tos_go(2);
                    Formatted {
                        sign,
                        // SAFETY: we just initialized the elements `..1`.
                        parts: unsafe { parts[..1].assume_init_ref() },
                    }
                    //@ finish_parts::<'a>(t, parts, 1);
                    //@ leak tos_at(_);
                }
            } else {
                //@ leak type_interp::<u8>() &*& type_interp::<Part<'a>>();
                //@ on_unwind { dts_recover::<'a>(t, q, r0.0, parts); }
                Formatted { sign, parts: digits_to_dec_str/*@::<'a>@*/(buf, exp, frac_digits, parts) }
                //@ leak tos_at(_);
            }
        }
    }
    //@ on_unwind { close tos_at(0); }
}
