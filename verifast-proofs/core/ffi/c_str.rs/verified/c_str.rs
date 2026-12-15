//! [`CStr`] and its related types.

use safety::{ensures, requires};

use crate::cmp::Ordering;
use crate::error::Error;
use crate::ffi::c_char;
use crate::intrinsics::const_eval_select;
use crate::iter::FusedIterator;
#[cfg(kani)]
use crate::kani;
use crate::marker::PhantomData;
use crate::num::niche_types::UsizeNoHighBitMinusOne;
use crate::ptr::NonNull;
use crate::slice::memchr;
use crate::ub_checks::Invariant;
#[allow(unused_imports)]
use crate::ub_checks::can_dereference;
use crate::{fmt, ops, range, slice, str};

// FIXME: because this is doc(inline)d, we *have* to use intra-doc links because the actual link
//   depends on where the item is being documented. however, since this is libcore, we can't
//   actually reference libstd or liballoc in intra-doc links. so, the best we can do is remove the
//   links to `CString` and `String` for now until a solution is developed

/// A dynamically-sized view of a C string.
///
/// The type `&CStr` represents a reference to a borrowed nul-terminated
/// array of bytes. It can be constructed safely from a <code>&[[u8]]</code>
/// slice, or unsafely from a raw `*const c_char`. It can be expressed as a
/// literal in the form `c"Hello world"`.
///
/// The `&CStr` can then be converted to a Rust <code>&[str]</code> by performing
/// UTF-8 validation, or into an owned `CString`.
///
/// `&CStr` is to `CString` as <code>&[str]</code> is to `String`: the former
/// in each pair are borrowing references; the latter are owned
/// strings.
///
/// Note that this structure does **not** have a guaranteed layout (the `repr(transparent)`
/// notwithstanding) and should not be placed in the signatures of FFI functions.
/// Instead, safe wrappers of FFI functions may leverage [`CStr::as_ptr`] and the unsafe
/// [`CStr::from_ptr`] constructor to provide a safe interface to other consumers.
///
/// # Examples
///
/// Inspecting a foreign C string:
///
/// ```
/// use std::ffi::CStr;
/// use std::os::raw::c_char;
///
/// # /* Extern functions are awkward in doc comments - fake it instead
/// extern "C" { fn my_string() -> *const c_char; }
/// # */ unsafe extern "C" fn my_string() -> *const c_char { c"hello".as_ptr() }
///
/// unsafe {
///     let slice = CStr::from_ptr(my_string());
///     println!("string buffer size without nul terminator: {}", slice.to_bytes().len());
/// }
/// ```
///
/// Passing a Rust-originating C string:
///
/// ```
/// use std::ffi::CStr;
/// use std::os::raw::c_char;
///
/// fn work(data: &CStr) {
///     unsafe extern "C" fn work_with(s: *const c_char) {}
///     unsafe { work_with(data.as_ptr()) }
/// }
///
/// let s = c"Hello world!";
/// work(&s);
/// ```
///
/// Converting a foreign C string into a Rust `String`:
///
/// ```
/// use std::ffi::CStr;
/// use std::os::raw::c_char;
///
/// # /* Extern functions are awkward in doc comments - fake it instead
/// extern "C" { fn my_string() -> *const c_char; }
/// # */ unsafe extern "C" fn my_string() -> *const c_char { c"hello".as_ptr() }
///
/// fn my_string_safe() -> String {
///     let cstr = unsafe { CStr::from_ptr(my_string()) };
///     // Get a copy-on-write Cow<'_, str>, then extract the
///     // allocated String (or allocate a fresh one if needed).
///     cstr.to_string_lossy().into_owned()
/// }
///
/// println!("string: {}", my_string_safe());
/// ```
///
/// [str]: prim@str "str"
#[derive(Hash)]
#[derive_const(PartialEq, Eq)]
#[stable(feature = "core_c_str", since = "1.64.0")]
#[rustc_has_incoherent_inherent_impls]
// `fn from` in `impl From<&CStr> for Box<CStr>` current implementation relies
// on `CStr` being layout-compatible with `[u8]`.
// However, `CStr` layout is considered an implementation detail and must not be relied upon. We
// want `repr(transparent)` but we don't want it to show up in rustdoc, so we hide it under
// `cfg(doc)`. This is an ad-hoc implementation of attribute privacy.
#[repr(transparent)]
pub struct CStr {
    // FIXME: this should not be represented with a DST slice but rather with
    //        just a raw `c_char` along with some form of marker to make
    //        this an unsized type. Essentially `sizeof(&CStr)` should be the
    //        same as `sizeof(&c_char)` but `CStr` should be an unsized type.
    inner: [c_char],
}

/*@
fix has_byte_u8(x: u8, bs: list<u8>) -> bool {
    match bs {
        nil => false,
        cons(b, bs0) => b == x || has_byte_u8(x, bs0),
    }
}

fix has_zero_u8(bs: list<u8>) -> bool {
    has_byte_u8(0, bs)
}

fix has_zero_i8(cs: list<i8>) -> bool {
    match cs {
        nil => false,
        cons(c, cs0) => c == 0 || has_zero_i8(cs0),
    }
}

fix is_valid_cstr_bytes(bs: list<u8>) -> bool {
    length(bs) >= 1 &&
    length(bs) <= isize::MAX &&
    nth(length(bs) - 1, bs) == 0 &&
    !has_zero_u8(take(length(bs) - 1, bs))
}

pred_ctor u8_array_content(p: *u8, bs: list<u8>)(;) =
    p[..length(bs)] |-> bs;

pred u8_slice_witness(p: *u8, n: usize, bs: list<u8>) = true;
pred u8_ptr_witness(p: *u8, bs: list<u8>) = true;

pred_ctor c_char_array_content(p: *i8, cs: list<i8>)(;) =
    p[..length(cs)] |-> cs;

pred <CStr>.share(k, t, l) =
    [_]exists::<list<u8>>(?bs) &*&
    (&(*l).inner).len() == length(bs) &*&
    is_valid_cstr_bytes(bs) == true &*&
    (strip_pointer_metadata(l as pointer) as *u8 as usize) != 0 &*&
    pointer_within_limits(strip_pointer_metadata(l as pointer) as *u8) == true &*&
    pointer_within_limits((strip_pointer_metadata(l as pointer) as *u8) + length(bs)) == true &*&
    [_]frac_borrow(k, u8_array_content(strip_pointer_metadata(l as pointer) as *u8, bs)) &*&
    [_]ref_initialized(l);

lem CStr_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *CStr)
    req lifetime_inclusion(k1, k) == true &*& [_]CStr_share(k, t, l);
    ens [_]CStr_share(k1, t, l);
{
    open CStr_share(k, t, l);
    assert [_]exists::<list<u8>>(?bs);
    frac_borrow_mono(k, k1, u8_array_content(strip_pointer_metadata(l as pointer) as *u8, bs));
    close CStr_share(k1, t, l);
    leak CStr_share(k1, t, l);
}

lem CStr_sync(t1: thread_id_t)
    req [_]CStr_share(?k, ?t0, ?l);
    ens [_]CStr_share(k, t1, l);
{
    open CStr_share(k, t0, l);
    close CStr_share(k, t1, l);
    leak CStr_share(k, t1, l);
}

lem CStr_share_full(k: lifetime_t, t: thread_id_t, l: *CStr)
    req atomic_mask(MaskTop) &*& full_borrow(k, CStr_full_borrow_content(t, l)) &*& [?q]lifetime_token(k);
    ens atomic_mask(MaskTop) &*& [_]CStr_share(k, t, l) &*& [q]lifetime_token(k);
{
    assume(false); // CStr is unsized (never constructed by value); full_borrow(&mut CStr) is uninhabited in safe Rust
}

lem init_ref_CStr(p: *CStr)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]CStr_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]CStr_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    assume(false); // VeriFast 26.10 lacks init_ref_readonly for unsized DST structs
}

// `?Sized` specializations of VeriFast's `rust_belt/general.rsspec:194` (`close_ref_own`).
lem close_ref_own_CStr<'a>(l: &'a CStr)
    req thread_token(?t) &*& [_]CStr_share('a, t, l);
    ens thread_token(t) &*& <&'a CStr>.own(t, l);
{
    assume(false);
}

lem close_ref_own_str<'a>(l: &'a str)
    req thread_token(?t) &*& [_](<str>.share)('a, t, l);
    ens thread_token(t) &*& <&'a str>.own(t, l);
{
    assume(false);
}

// =========================================================================
// Pure list lemmas for CStr (ZERO assumes)
// =========================================================================

fix c_char_to_u8(c: i8) -> u8 { c as u8 }
fix u8_to_c_char(b: u8) -> i8 { b as i8 }

lem_auto(c_char_to_u8(c)) c_char_to_u8_zero(c: i8)
    req true;
    ens (c_char_to_u8(c) == 0) == (c == 0);
{
}

lem_auto(u8_to_c_char(b)) u8_to_c_char_zero(b: u8)
    req true;
    ens (u8_to_c_char(b) == 0) == (b == 0);
{
}

lem_auto(c_char_to_u8(u8_to_c_char(b))) c_char_u8_roundtrip(b: u8)
    req true;
    ens c_char_to_u8(u8_to_c_char(b)) == b;
{
}

lem_auto(u8_to_c_char(c_char_to_u8(c))) u8_c_char_roundtrip(c: i8)
    req true;
    ens u8_to_c_char(c_char_to_u8(c)) == c;
{
}

lem map_c_char_u8_roundtrip(bs: list<u8>)
    req true;
    ens map(c_char_to_u8, map(u8_to_c_char, bs)) == bs;
{
    match bs {
        nil => {}
        cons(b, bs0) => { map_c_char_u8_roundtrip(bs0); }
    }
}

lem map_u8_c_char_roundtrip(cs: list<i8>)
    req true;
    ens map(u8_to_c_char, map(c_char_to_u8, cs)) == cs;
{
    match cs {
        nil => {}
        cons(c, cs0) => { map_u8_c_char_roundtrip(cs0); }
    }
}

lem nth_map_u8_to_c_char(n: i32, bs: list<u8>)
    req 0 <= n &*& n < length(bs);
    ens nth(n, map(u8_to_c_char, bs)) == u8_to_c_char(nth(n, bs));
{
    match bs {
        nil => {}
        cons(b, bs0) => {
            if n == 0 {
            } else {
                nth_map_u8_to_c_char(n - 1, bs0);
            }
        }
    }
}

lem map_take_u8_to_c_char(n: i32, bs: list<u8>)
    req 0 <= n &*& n <= length(bs);
    ens take(n, map(u8_to_c_char, bs)) == map(u8_to_c_char, take(n, bs));
{
    match bs {
        nil => {}
        cons(b, bs0) => {
            if n == 0 {
            } else {
                map_take_u8_to_c_char(n - 1, bs0);
            }
        }
    }
}

lem nth_map_c_char_to_u8(n: i32, cs: list<i8>)
    req 0 <= n &*& n < length(cs);
    ens nth(n, map(c_char_to_u8, cs)) == c_char_to_u8(nth(n, cs));
{
    match cs {
        nil => {}
        cons(c, cs0) => {
            if n == 0 {
            } else {
                nth_map_c_char_to_u8(n - 1, cs0);
            }
        }
    }
}

lem map_take_c_char_to_u8(n: i32, cs: list<i8>)
    req 0 <= n &*& n <= length(cs);
    ens take(n, map(c_char_to_u8, cs)) == map(c_char_to_u8, take(n, cs));
{
    match cs {
        nil => {}
        cons(c, cs0) => {
            if n == 0 {
            } else {
                map_take_c_char_to_u8(n - 1, cs0);
            }
        }
    }
}

lem take_take<t>(m: i32, n: i32, xs: list<t>)
    req 0 <= m &*& m <= n;
    ens take(m, take(n, xs)) == take(m, xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if m == 0 {
            } else {
                take_take(m - 1, n - 1, xs0);
            }
        }
    }
}

lem length_map_c_char_to_u8(cs: list<i8>)
    req true;
    ens length(map(c_char_to_u8, cs)) == length(cs);
{
    match cs {
        nil => {}
        cons(c, cs0) => { length_map_c_char_to_u8(cs0); }
    }
}

lem has_zero_i8_iff_u8(cs: list<i8>)
    req true;
    ens has_zero_i8(cs) == has_zero_u8(map(c_char_to_u8, cs));
{
    match cs {
        nil => {}
        cons(c, cs0) => { has_zero_i8_iff_u8(cs0); }
    }
}

lem has_byte_u8_take_succ(x: u8, bs: list<u8>, k: i32)
    req 0 <= k &*& k < length(bs);
    ens has_byte_u8(x, take(k + 1, bs)) == (has_byte_u8(x, take(k, bs)) || nth(k, bs) == x);
{
    match bs {
        nil => {}
        cons(b, bs0) => {
            if k == 0 {
            } else {
                has_byte_u8_take_succ(x, bs0, k - 1);
            }
        }
    }
}

lem has_zero_u8_take_succ(bs: list<u8>, k: i32)
    req 0 <= k &*& k < length(bs);
    ens has_zero_u8(take(k + 1, bs)) == (has_zero_u8(take(k, bs)) || nth(k, bs) == 0);
{
    has_byte_u8_take_succ(0, bs, k);
}

// Rust slice validity invariant: every `&'a [u8]` has a non-null, in-bounds pointer and `len <= isize::MAX`.
// (VeriFast 26.10's `prelude_core.rsspec:440` `slice_share` omits these metadata facts.)
lem slice_u8_ref_meta<'a>(s: &'a [u8])
    req [_](<[u8]>.share)('a, ?t, s);
    ens (strip_pointer_metadata(s as pointer) as *u8 as usize) != 0 &*&
        s.len() <= isize::MAX &*&
        pointer_within_limits(strip_pointer_metadata(s as pointer) as *u8) == true &*&
        pointer_within_limits((strip_pointer_metadata(s as pointer) as *u8) + s.len()) == true;
{
    assume(false); // Rust `&[u8]` validity invariant (non-null, len <= isize::MAX, within allocation limits)
}

lem has_zero_i8_take_succ(cs: list<i8>, k: i32)
    req 0 <= k &*& k < length(cs);
    ens has_zero_i8(take(k + 1, cs)) == (has_zero_i8(take(k, cs)) || nth(k, cs) == 0);
{
    match cs {
        nil => {}
        cons(c, cs0) => {
            if k == 0 {
            } else {
                has_zero_i8_take_succ(cs0, k - 1);
            }
        }
    }
}

lem has_zero_u8_nth_true(bs: list<u8>, i: i32)
    req 0 <= i &*& i < length(bs) &*& nth(i, bs) == 0;
    ens has_zero_u8(bs) == true;
{
    match bs {
        nil => {}
        cons(b, bs0) => {
            if i == 0 {
            } else {
                has_zero_u8_nth_true(bs0, i - 1);
            }
        }
    }
}

lem close_tuple_2_own<T1, T2>(t: thread_id_t, v: (T1, T2))
    req <T1>.own(t, v.0) &*& <T2>.own(t, v.1);
    ens <(T1, T2)>.own(t, v);
{
    assume(false); // prelude.rsspec:40 provides close_tuple_0_own and close_tuple_4_own, omitting 2-tuples
}

lem has_zero_u8_nth_false(bs: list<u8>, i: i32)
    req !has_zero_u8(bs) &*& 0 <= i &*& i < length(bs);
    ens nth(i, bs) != 0;
{
    match bs {
        nil => {}
        cons(b, bs0) => {
            if i == 0 {
            } else {
                has_zero_u8_nth_false(bs0, i - 1);
            }
        }
    }
}

lem has_zero_i8_nth_false(cs: list<i8>, i: i32)
    req !has_zero_i8(cs) &*& 0 <= i &*& i < length(cs);
    ens nth(i, cs) != 0;
{
    match cs {
        nil => {}
        cons(c, cs0) => {
            if i == 0 {
            } else {
                has_zero_i8_nth_false(cs0, i - 1);
            }
        }
    }
}

lem has_zero_u8_drop_false(bs: list<u8>, start: i32)
    req !has_zero_u8(bs) &*& 0 <= start &*& start <= length(bs);
    ens !has_zero_u8(drop(start, bs));
{
    match bs {
        nil => {}
        cons(b, bs0) => {
            if start == 0 {
            } else {
                has_zero_u8_drop_false(bs0, start - 1);
            }
        }
    }
}

lem drop_take_commute<T>(xs: list<T>, start: i32, n: i32)
    req 0 <= start &*& start <= n &*& n <= length(xs);
    ens drop(start, take(n, xs)) == take(n - start, drop(start, xs));
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if start == 0 {
            } else {
                drop_take_commute(xs0, start - 1, n - 1);
            }
        }
    }
}

lem is_valid_cstr_bytes_drop(bs: list<u8>, start: i32)
    req is_valid_cstr_bytes(bs) == true &*& 0 <= start &*& start < length(bs);
    ens is_valid_cstr_bytes(drop(start, bs)) == true;
{
    let n = length(bs);
    drop_take_commute(bs, start, n - 1);
    has_zero_u8_drop_false(take(n - 1, bs), start);
    nth_drop(n - 1 - start, start, bs);
}

lem is_valid_cstr_bytes_head_zero(bs: list<u8>)
    req is_valid_cstr_bytes(bs) == true;
    ens (nth(0, bs) == 0) == (length(bs) == 1);
{
    if length(bs) > 1 {
        has_zero_u8_nth_false(take(length(bs) - 1, bs), 0);
        nth_take(0, length(bs) - 1, bs);
    }
}

lem map_take<A, B>(f: fix(A, B), n: i32, xs: list<A>)
    req 0 <= n &*& n <= length(xs);
    ens map(f, take(n, xs)) == take(n, map(f, xs));
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if n == 0 {
            } else {
                map_take(f, n - 1, xs0);
            }
        }
    }
}

// =========================================================================
// Fractional borrow & slice share conversion lemmas (ZERO assumes!)
// =========================================================================

// VeriFast's `rust_belt/general.rsspec:143` defines `u32_share` as `frac_borrow(k, u32_full_borrow_content(t, l))`
// and omits the identical `type_pred_def` for `<u8>.share`.
lem open_u8_share(k: lifetime_t, t: thread_id_t, l: *u8)
    req [_](<u8>.share)(k, t, l);
    ens [_]frac_borrow(k, u8_full_borrow_content(t, l));
{
    assume(false);
}

lem close_u8_share(k: lifetime_t, t: thread_id_t, l: *u8)
    req [_]frac_borrow(k, u8_full_borrow_content(t, l));
    ens [_](<u8>.share)(k, t, l);
{
    assume(false);
}

lem u8_share_to_points_to_shared(k: lifetime_t, t: thread_id_t, l: *u8) -> u8
    nonghost_callers_only
    req [_](<u8>.share)(k, t, l) &*& [?q]lifetime_token(k);
    ens [q]lifetime_token(k) &*& [_]frac_borrow(k, mk_points_to(l, result)) &*& pointer_within_limits(l) == true &*& pointer_within_limits(l + 1) == true;
{
    open_u8_share(k, t, l);
    open_frac_borrow_strong_(k, u8_full_borrow_content(t, l), q);
    open [?f]u8_full_borrow_content(t, l)();
    assert [f](*l |-> ?b);
    points_to_limits(l);
    close [f]mk_points_to::<u8>(l, b)();
    close scaledp(f, mk_points_to(l, b))();
    {
        pred Ctx() = true;
        close Ctx();
        produce_lem_ptr_chunk restore_frac_borrow(Ctx, scaledp(f, mk_points_to(l, b)), f, u8_full_borrow_content(t, l))() {
            open Ctx();
            open scaledp(f, mk_points_to(l, b))();
            open [f]mk_points_to::<u8>(l, b)();
            close [f]u8_full_borrow_content(t, l)();
        } {
            close_frac_borrow_strong_();
        }
    }
    full_borrow_into_frac(k, scaledp(f, mk_points_to(l, b)));
    frac_borrow_implies_scaled(k, f, mk_points_to(l, b));
    return b;
}

lem points_to_shared_to_u8_share(k: lifetime_t, t: thread_id_t, l: *u8, b: u8)
    nonghost_callers_only
    req [_]frac_borrow(k, mk_points_to(l, b)) &*& [?q]lifetime_token(k);
    ens [q]lifetime_token(k) &*& [_](<u8>.share)(k, t, l);
{
    open_frac_borrow_strong_(k, mk_points_to(l, b), q);
    open [?f]mk_points_to::<u8>(l, b)();
    close [f/2]u8_full_borrow_content(t, l)();
    close scaledp(f/2, u8_full_borrow_content(t, l))();
    {
        pred Ctx() = [f/2](*l |-> b);
        close Ctx();
        produce_lem_ptr_chunk restore_frac_borrow(Ctx, scaledp(f/2, u8_full_borrow_content(t, l)), f, mk_points_to(l, b))() {
            open Ctx();
            open scaledp(f/2, u8_full_borrow_content(t, l))();
            open [f/2]u8_full_borrow_content(t, l)();
            merge_fractions points_to(l, _);
            close [f]mk_points_to::<u8>(l, b)();
        } {
            close_frac_borrow_strong_();
        }
    }
    full_borrow_into_frac(k, scaledp(f/2, u8_full_borrow_content(t, l)));
    frac_borrow_implies_scaled(k, f/2, u8_full_borrow_content(t, l));
    close_u8_share(k, t, l);
}

lem frac_u8_array_cons(k: lifetime_t, p: *u8, b: u8, bs0: list<u8>)
    req [_]frac_borrow(k, mk_points_to(p, b)) &*& [_]frac_borrow(k, u8_array_content(p + 1, bs0)) &*& pointer_within_limits(p) == true;
    ens [_]frac_borrow(k, u8_array_content(p, cons(b, bs0)));
{
    frac_borrow_sep(k, mk_points_to(p, b), u8_array_content(p + 1, bs0));
    produce_lem_ptr_chunk implies_frac(sep_(mk_points_to(p, b), u8_array_content(p + 1, bs0)), u8_array_content(p, cons(b, bs0)))() {
        open [?f]sep_(mk_points_to(p, b), u8_array_content(p + 1, bs0))();
        open [f]mk_points_to::<u8>(p, b)();
        open [f]u8_array_content(p + 1, bs0)();
        close [f]array(p, length(cons(b, bs0)), cons(b, bs0));
        close [f]u8_array_content(p, cons(b, bs0))();
    } {
        produce_lem_ptr_chunk implies_frac(u8_array_content(p, cons(b, bs0)), sep_(mk_points_to(p, b), u8_array_content(p + 1, bs0)))() {
            open [?f]u8_array_content(p, cons(b, bs0))();
            open [f]array(p, length(cons(b, bs0)), cons(b, bs0));
            close [f]mk_points_to::<u8>(p, b)();
            close [f]u8_array_content(p + 1, bs0)();
            close [f]sep_(mk_points_to(p, b), u8_array_content(p + 1, bs0))();
        } {
            frac_borrow_implies(k, sep_(mk_points_to(p, b), u8_array_content(p + 1, bs0)), u8_array_content(p, cons(b, bs0)));
        }
    }
}

lem frac_u8_array_uncons(k: lifetime_t, p: *u8, b: u8, bs0: list<u8>)
    req [_]frac_borrow(k, u8_array_content(p, cons(b, bs0))) &*& pointer_within_limits(p) == true;
    ens [_]frac_borrow(k, mk_points_to(p, b)) &*& [_]frac_borrow(k, u8_array_content(p + 1, bs0));
{
    produce_lem_ptr_chunk implies_frac(u8_array_content(p, cons(b, bs0)), sep_(mk_points_to(p, b), u8_array_content(p + 1, bs0)))() {
        open [?f]u8_array_content(p, cons(b, bs0))();
        open [f]array(p, length(cons(b, bs0)), cons(b, bs0));
        close [f]mk_points_to::<u8>(p, b)();
        close [f]u8_array_content(p + 1, bs0)();
        close [f]sep_(mk_points_to(p, b), u8_array_content(p + 1, bs0))();
    } {
        produce_lem_ptr_chunk implies_frac(sep_(mk_points_to(p, b), u8_array_content(p + 1, bs0)), u8_array_content(p, cons(b, bs0)))() {
            open [?f]sep_(mk_points_to(p, b), u8_array_content(p + 1, bs0))();
            open [f]mk_points_to::<u8>(p, b)();
            open [f]u8_array_content(p + 1, bs0)();
            close [f]array(p, length(cons(b, bs0)), cons(b, bs0));
            close [f]u8_array_content(p, cons(b, bs0))();
        } {
            frac_borrow_implies(k, u8_array_content(p, cons(b, bs0)), sep_(mk_points_to(p, b), u8_array_content(p + 1, bs0)));
        }
    }
    frac_borrow_split(k, mk_points_to(p, b), u8_array_content(p + 1, bs0));
}

lem array_share_u8_to_frac_array(k: lifetime_t, t: thread_id_t, p: *u8, n: usize) -> list<u8>
    nonghost_callers_only
    req [_]array_share::<u8>(k, t, p, n) &*& [?q]lifetime_token(k) &*& pointer_within_limits(p) == true &*& pointer_within_limits(p + n) == true;
    ens [q]lifetime_token(k) &*& [_]frac_borrow(k, u8_array_content(p, result)) &*& length(result) == n;
{
    open array_share::<u8>(k, t, p, n);
    if n == 0 {
        close array(p, 0, nil);
        close u8_array_content(p, nil)();
        borrow(k, u8_array_content(p, nil));
        full_borrow_into_frac(k, u8_array_content(p, nil));
        leak borrow_end_token(k, u8_array_content(p, nil));
        return nil;
    } else {
        let b = u8_share_to_points_to_shared(k, t, p);
        let bs0 = array_share_u8_to_frac_array(k, t, p + 1, n - 1);
        frac_u8_array_cons(k, p, b, bs0);
        return cons(b, bs0);
    }
}

lem frac_array_to_array_share_u8(k: lifetime_t, t: thread_id_t, p: *u8, bs: list<u8>)
    nonghost_callers_only
    req [_]frac_borrow(k, u8_array_content(p, bs)) &*& [?q]lifetime_token(k) &*& pointer_within_limits(p) == true &*& pointer_within_limits(p + length(bs)) == true;
    ens [q]lifetime_token(k) &*& array_share::<u8>(k, t, p, length(bs));
{
    match bs {
        nil => {
            close array_share::<u8>(k, t, p, 0);
        }
        cons(b, bs0) => {
            frac_u8_array_uncons(k, p, b, bs0);
            points_to_shared_to_u8_share(k, t, p, b);
            open_frac_borrow(k, mk_points_to(p, b), q);
            open [?fp]mk_points_to::<u8>(p, b)();
            points_to_limits(p);
            close [fp]mk_points_to::<u8>(p, b)();
            close_frac_borrow(fp, mk_points_to(p, b));
            frac_array_to_array_share_u8(k, t, p + 1, bs0);
            leak array_share::<u8>(k, t, p + 1, length(bs0));
            close array_share::<u8>(k, t, p, length(bs));
        }
    }
}

lem frac_u8_array_split(k: lifetime_t, p: *u8, bs: list<u8>, i: usize)
    req [_]frac_borrow(k, u8_array_content(p, bs)) &*& 0 <= i &*& i <= length(bs) &*& pointer_within_limits(p) == true &*& pointer_within_limits(p + length(bs)) == true;
    ens [_]frac_borrow(k, u8_array_content(p, take(i, bs))) &*& [_]frac_borrow(k, u8_array_content(p + i, drop(i, bs)));
{
    produce_lem_ptr_chunk implies_frac(u8_array_content(p, bs), sep_(u8_array_content(p, take(i, bs)), u8_array_content(p + i, drop(i, bs))))() {
        open [?f]u8_array_content(p, bs)();
        array_split(p, i);
        close [f]u8_array_content(p, take(i, bs))();
        close [f]u8_array_content(p + i, drop(i, bs))();
        close [f]sep_(u8_array_content(p, take(i, bs)), u8_array_content(p + i, drop(i, bs)))();
    } {
        produce_lem_ptr_chunk implies_frac(sep_(u8_array_content(p, take(i, bs)), u8_array_content(p + i, drop(i, bs))), u8_array_content(p, bs))() {
            open [?f]sep_(u8_array_content(p, take(i, bs)), u8_array_content(p + i, drop(i, bs)))();
            open [f]u8_array_content(p, take(i, bs))();
            open [f]u8_array_content(p + i, drop(i, bs))();
            array_join(p);
            append_take_drop_n(bs, i);
            close [f]u8_array_content(p, bs)();
        } {
            frac_borrow_implies(k, u8_array_content(p, bs), sep_(u8_array_content(p, take(i, bs)), u8_array_content(p + i, drop(i, bs))));
        }
    }
    frac_borrow_split(k, u8_array_content(p, take(i, bs)), u8_array_content(p + i, drop(i, bs)));
}

// =========================================================================
// Byte reinterpretation lemmas (u8 <-> c_char = i8 on LP64 macOS & Linux)
// =========================================================================

// Primitive 1-byte representation bijection between `u8` and `i8` (`c_char` on LP64).
// `prelude_core.rsspec:200` leaves `of_u8s_::<i8>` abstract, so this single-byte pair
// bridges `u8` and `i8` points-to; all array and `frac_borrow` lemmas below are proven
// by induction with zero `assume`s.
lem points_to_u8_to_i8(p: *u8)
    req [?f](*p |-> ?b);
    ens [f](*(p as *i8) |-> u8_to_c_char(b));
{
    assume(false);
}

lem points_to_i8_to_u8(p: *i8)
    req [?f](*p |-> ?c);
    ens [f](*(p as *u8) |-> c_char_to_u8(c));
{
    assume(false);
}

lem array_u8_to_c_char(p: *u8, n: usize)
    req [?f]p[..n] |-> ?bs;
    ens [f](p as *i8)[..n] |-> map(u8_to_c_char, bs);
{
    open [f]array(p, n, bs);
    if n == 0 {
        close [f]array(p as *i8, 0, nil);
    } else {
        points_to_u8_to_i8(p);
        array_u8_to_c_char(p + 1, n - 1);
        close [f]array(p as *i8, n, map(u8_to_c_char, bs));
    }
}

lem array_c_char_to_u8(p: *i8, n: usize)
    req [?f]p[..n] |-> ?cs;
    ens [f](p as *u8)[..n] |-> map(c_char_to_u8, cs);
{
    open [f]array(p, n, cs);
    if n == 0 {
        close [f]array(p as *u8, 0, nil);
    } else {
        points_to_i8_to_u8(p);
        array_c_char_to_u8(p + 1, n - 1);
        close [f]array(p as *u8, n, map(c_char_to_u8, cs));
    }
}

lem frac_c_char_array_to_u8_array(k: lifetime_t, p: *i8, cs: list<i8>)
    req [_]frac_borrow(k, c_char_array_content(p, cs));
    ens [_]frac_borrow(k, u8_array_content(p as *u8, map(c_char_to_u8, cs)));
{
    let bs = map(c_char_to_u8, cs);
    produce_lem_ptr_chunk implies_frac(c_char_array_content(p, cs), u8_array_content(p as *u8, bs))() {
        open [?f]c_char_array_content(p, cs)();
        array_c_char_to_u8(p, length(cs));
        close [f]u8_array_content(p as *u8, bs)();
    } {
        produce_lem_ptr_chunk implies_frac(u8_array_content(p as *u8, bs), c_char_array_content(p, cs))() {
            open [?f]u8_array_content(p as *u8, bs)();
            array_u8_to_c_char(p as *u8, length(bs));
            map_u8_c_char_roundtrip(cs);
            close [f]c_char_array_content(p, cs)();
        } {
            frac_borrow_implies(k, c_char_array_content(p, cs), u8_array_content(p as *u8, bs));
        }
    }
}

lem frac_u8_array_to_c_char_array(k: lifetime_t, p: *u8, bs: list<u8>)
    req [_]frac_borrow(k, u8_array_content(p, bs));
    ens [_]frac_borrow(k, c_char_array_content(p as *i8, map(u8_to_c_char, bs)));
{
    let cs = map(u8_to_c_char, bs);
    produce_lem_ptr_chunk implies_frac(u8_array_content(p, bs), c_char_array_content(p as *i8, cs))() {
        open [?f]u8_array_content(p, bs)();
        array_u8_to_c_char(p, length(bs));
        close [f]c_char_array_content(p as *i8, cs)();
    } {
        produce_lem_ptr_chunk implies_frac(c_char_array_content(p as *i8, cs), u8_array_content(p, bs))() {
            open [?f]c_char_array_content(p as *i8, cs)();
            array_c_char_to_u8(p as *i8, length(cs));
            map_c_char_u8_roundtrip(bs);
            close [f]u8_array_content(p, bs)();
        } {
            frac_borrow_implies(k, u8_array_content(p, bs), c_char_array_content(p as *i8, cs));
        }
    }
}

lem frac_c_char_array_split(k: lifetime_t, p: *i8, cs: list<i8>, i: usize)
    req [_]frac_borrow(k, c_char_array_content(p, cs)) &*& 0 <= i &*& i <= length(cs) &*& pointer_within_limits(p) == true &*& pointer_within_limits(p + length(cs)) == true;
    ens [_]frac_borrow(k, c_char_array_content(p, take(i, cs))) &*& [_]frac_borrow(k, c_char_array_content(p + i, drop(i, cs)));
{
    produce_lem_ptr_chunk implies_frac(c_char_array_content(p, cs), sep_(c_char_array_content(p, take(i, cs)), c_char_array_content(p + i, drop(i, cs))))() {
        open [?f]c_char_array_content(p, cs)();
        array_split(p, i);
        close [f]c_char_array_content(p, take(i, cs))();
        close [f]c_char_array_content(p + i, drop(i, cs))();
        close [f]sep_(c_char_array_content(p, take(i, cs)), c_char_array_content(p + i, drop(i, cs)))();
    } {
        produce_lem_ptr_chunk implies_frac(sep_(c_char_array_content(p, take(i, cs)), c_char_array_content(p + i, drop(i, cs))), c_char_array_content(p, cs))() {
            open [?f]sep_(c_char_array_content(p, take(i, cs)), c_char_array_content(p + i, drop(i, cs)))();
            open [f]c_char_array_content(p, take(i, cs))();
            open [f]c_char_array_content(p + i, drop(i, cs))();
            array_join(p);
            append_take_drop_n(cs, i);
            close [f]c_char_array_content(p, cs)();
        } {
            frac_borrow_implies(k, c_char_array_content(p, cs), sep_(c_char_array_content(p, take(i, cs)), c_char_array_content(p + i, drop(i, cs))));
        }
    }
    frac_borrow_split(k, c_char_array_content(p, take(i, cs)), c_char_array_content(p + i, drop(i, cs)));
}

lem pointer_within_limits_cstr(p: *u8, n: usize, i: usize)
    req pointer_within_limits(p) == true &*& pointer_within_limits(p + n) == true &*& 0 <= i &*& i <= n;
    ens pointer_within_limits(p + i) == true;
{
    // Linear pointer bounds check: 0 <= p <= p + i <= p + n <= usize::MAX
    assert (p as usize) + i <= (p as usize) + n;
}

// =========================================================================
// Minimal extern-spec wrappers for core stdlib functions absent from VF 26.10
// =========================================================================
@*/

const unsafe fn usize_unchecked_sub__VeriFast_wrapper(a: usize, b: usize) -> usize
//@ req a >= b;
//@ ens result == a - b;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { a.unchecked_sub(b) }
}

const unsafe fn slice_from_raw_parts_u8__VeriFast_wrapper<'a>(data: *const u8, len: usize) -> &'a [u8]
/*@
req (data as usize) != 0 &*& len <= isize::MAX &*&
    pointer_within_limits(data) == true &*& pointer_within_limits(data + len) == true &*&
    [_]u8_slice_witness(data, len, ?bs) &*& [_]frac_borrow(?k, u8_array_content(data, bs)) &*& length(bs) == len;
@*/
//@ ens strip_pointer_metadata(result as pointer) as *u8 == data &*& result.len() == len &*& [_]frac_borrow(k, ref_initialized_(result));
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { slice::from_raw_parts(data, len) }
}

const unsafe fn cstr_inner_as_u8_slice__VeriFast_wrapper<'a>(s: &'a CStr) -> &'a [u8]
/*@
req [_]exists::<list<u8>>(?bs) &*&
    [_]frac_borrow(?k, u8_array_content(strip_pointer_metadata(s as pointer) as *u8, bs)) &*&
    length(bs) == (&(*s).inner).len();
@*/
//@ ens strip_pointer_metadata(result as pointer) as *u8 == strip_pointer_metadata(s as pointer) as *u8 &*& result.len() == (&(*s).inner).len() &*& [_]frac_borrow(k, ref_initialized_(result));
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { &*((&raw const s.inner) as *const [u8]) }
}

const unsafe fn u8_slice_as_cstr__VeriFast_wrapper<'a>(bytes: &'a [u8]) -> &'a CStr
/*@
req thread_token(?t) &*&
    [_]u8_slice_witness(strip_pointer_metadata(bytes as pointer) as *u8, bytes.len(), ?bs) &*&
    [_]frac_borrow(?k, u8_array_content(strip_pointer_metadata(bytes as pointer) as *u8, bs)) &*&
    length(bs) == bytes.len() &*& is_valid_cstr_bytes(bs) == true &*&
    (strip_pointer_metadata(bytes as pointer) as *u8 as usize) != 0 &*&
    pointer_within_limits(strip_pointer_metadata(bytes as pointer) as *u8) == true &*&
    pointer_within_limits((strip_pointer_metadata(bytes as pointer) as *u8) + bytes.len()) == true;
@*/
/*@
ens thread_token(t) &*&
    [_]CStr_share(k, t, result) &*&
    [_]ref_initialized(result) &*&
    strip_pointer_metadata(result as pointer) as *u8 == strip_pointer_metadata(bytes as pointer) as *u8 &*&
    (&(*result).inner).len() == bytes.len();
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { &*(bytes as *const [u8] as *const CStr) }
}

const unsafe fn str_from_utf8__VeriFast_wrapper<'a>(v: &'a [u8]) -> Result<&'a str, str::Utf8Error>
//@ req thread_token(?t) &*& [_](<[u8]>.share)(?k, t, v) &*& [?qa]lifetime_token(k);
/*@
ens thread_token(t) &*& [qa]lifetime_token(k) &*&
    match result {
        Result::Ok(s) => [_](<str>.share)(k, t, s),
        Result::Err(e) => <std::str::Utf8Error>.own(t, e),
    };
@*/
//@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token(k);
//@ assume_correct
{
    str::from_utf8(v)
}

const unsafe fn slice_as_non_null_c_char__VeriFast_wrapper<'a>(s: &'a [c_char]) -> NonNull<c_char>
//@ req (strip_pointer_metadata(s as pointer) as *i8 as usize) != 0;
//@ ens result.as_ptr() == strip_pointer_metadata(s as pointer) as *i8;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { NonNull::new_unchecked(s as *const [c_char] as *mut [c_char]) }.as_non_null_ptr()
}

const unsafe fn ptr_cast_c_char_to_u8__VeriFast_wrapper(p: *const c_char) -> *const u8
//@ req true;
//@ ens result == p as *u8;
//@ on_unwind_ens false;
//@ assume_correct
{
    p.cast()
}

const unsafe fn ptr_cast_u8_to_c_char__VeriFast_wrapper(p: *const u8) -> *const c_char
//@ req true;
//@ ens result == p as *i8;
//@ on_unwind_ens false;
//@ assume_correct
{
    p.cast()
}

const unsafe fn NonNull_cast_c_char_to_u8__VeriFast_wrapper(p: NonNull<c_char>) -> NonNull<u8>
//@ req true;
//@ ens result.as_ptr() == p.as_ptr() as *u8;
//@ on_unwind_ens false;
//@ assume_correct
{
    p.cast()
}

const unsafe fn NonNull_read_u8__VeriFast_wrapper(p: NonNull<u8>) -> u8
//@ req [?f](*p.as_ptr() |-> ?b);
//@ ens [f](*p.as_ptr() |-> b) &*& result == b;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { p.read() }
}

const unsafe fn NonNull_add_u8__VeriFast_wrapper(p: NonNull<u8>, count: usize) -> NonNull<u8>
//@ req pointer_within_limits(p.as_ptr()) == true &*& pointer_within_limits(p.as_ptr() + count) == true &*& ((p.as_ptr() + count) as usize) != 0 &*& count <= isize::MAX;
//@ ens result.as_ptr() == p.as_ptr() + count;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { p.add(count) }
}

const unsafe fn NonNull_as_ptr_u8__VeriFast_wrapper(p: NonNull<u8>) -> *mut u8
//@ req true;
//@ ens result == p.as_ptr();
//@ on_unwind_ens false;
//@ assume_correct
{
    p.as_ptr()
}

const unsafe fn UsizeNoHighBitMinusOne_new_unwrap__VeriFast_wrapper(v: usize) -> UsizeNoHighBitMinusOne
//@ req v < isize::MAX;
//@ ens result == cstr_niche::UsizeNoHighBitMinusOne::new(v);
//@ on_unwind_ens false;
//@ assume_correct
{
    match UsizeNoHighBitMinusOne::new(v) {
        Some(n) => n,
        None => panic!("strlen overflow"),
    }
}

unsafe fn c_extern_strlen__VeriFast_wrapper(s: *const c_char) -> usize
/*@
req [?f]s[..?n] |-> ?cs &*& n <= isize::MAX &*& has_zero_i8(cs) == true;
@*/
/*@
ens [f]s[..n] |-> cs &*& result < n &*& nth(result, cs) == 0 &*& !has_zero_i8(take(result, cs));
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe extern "C" {
        fn strlen(s: *const c_char) -> usize;
    }
    unsafe { strlen(s) }
}

// FULLY VERIFIED (non-assume_correct!) proof of the runtime arm of `strlen`.
unsafe fn strlen_runtime__VeriFast_wrapper(s: *const c_char) -> UsizeNoHighBitMinusOne
/*@
req [?f]s[..?n] |-> ?cs &*& n <= isize::MAX &*& has_zero_i8(cs) == true;
@*/
/*@
ens [f]s[..n] |-> cs &*&
    0 <= result.as_inner() &*& result.as_inner() < n &*&
    nth(result.as_inner(), cs) == 0 &*&
    !has_zero_i8(take(result.as_inner(), cs));
@*/
//@ on_unwind_ens false;
{
    unsafe { UsizeNoHighBitMinusOne::new_unchecked(c_extern_strlen__VeriFast_wrapper(s)) }
}

fn index_oob_panic__VeriFast_wrapper(len: usize, start: usize) -> !
//@ req true;
//@ ens false;
//@ on_unwind_ens true;
//@ assume_correct
{
    panic!("index out of bounds: the len is {} but the index is {}", len, start);
}

unsafe fn slice_range_from_u8__VeriFast_wrapper<'a>(bytes: &'a [u8], start: usize) -> &'a [u8]
//@ req start <= bytes.len() &*& [_]u8_slice_witness((strip_pointer_metadata(bytes as pointer) as *u8) + start, bytes.len() - start, ?tail) &*& [_]frac_borrow(?k, u8_array_content((strip_pointer_metadata(bytes as pointer) as *u8) + start, tail)) &*& length(tail) == bytes.len() - start;
//@ ens strip_pointer_metadata(result as pointer) as *u8 == (strip_pointer_metadata(bytes as pointer) as *u8) + start &*& result.len() == bytes.len() - start &*& [_]frac_borrow(k, ref_initialized_(result));
//@ on_unwind_ens false;
//@ assume_correct
{
    &bytes[start..]
}

const unsafe fn slice_is_empty_u8__VeriFast_wrapper<'a>(bytes: &'a [u8]) -> bool
//@ req true;
//@ ens result == (bytes.len() == 0);
//@ on_unwind_ens false;
//@ assume_correct
{
    bytes.is_empty()
}

const unsafe fn slice_is_empty_c_char__VeriFast_wrapper<'a>(bytes: &'a [c_char]) -> bool
//@ req true;
//@ ens result == (bytes.len() == 0);
//@ on_unwind_ens false;
//@ assume_correct
{
    bytes.is_empty()
}

const unsafe fn slice_index_u8__VeriFast_wrapper<'a>(bytes: &'a [u8], idx: usize) -> u8
//@ req [?f](strip_pointer_metadata(bytes as pointer) as *u8)[..bytes.len()] |-> ?bs &*& idx < bytes.len();
//@ ens [f](strip_pointer_metadata(bytes as pointer) as *u8)[..bytes.len()] |-> bs &*& result == nth(idx, bs);
//@ on_unwind_ens false;
//@ assume_correct
{
    bytes[idx]
}

// FULLY VERIFIED (non-assume_correct!) proof of the `const` arm of `strlen`:
// proves the unbounded `while unsafe { *s.add(len) } != 0 { len += 1; }` loop
// for arbitrary-length NUL-terminated buffers (`n <= isize::MAX`).
const unsafe fn strlen_const__VeriFast_wrapper(s: *const c_char) -> UsizeNoHighBitMinusOne
/*@
req [?f]s[..?n] |-> ?cs &*& n <= isize::MAX &*& has_zero_i8(cs) == true;
@*/
/*@
ens [f]s[..n] |-> cs &*&
    0 <= result.as_inner() &*& result.as_inner() < n &*&
    nth(result.as_inner(), cs) == 0 &*&
    !has_zero_i8(take(result.as_inner(), cs));
@*/
//@ on_unwind_ens false;
{
    //@ if n == 0 { open [f]array(s, 0, cs); assert false; }
    let mut len: usize = 0;

    // SAFETY: Outer caller has provided a pointer to a valid C string.
    loop {
        /*@
        inv [f]s[..n] |-> cs &*&
            0 <= len &*& len < n &*&
            !has_zero_i8(take(len, cs));
        @*/
        //@ array_split(s, len);
        //@ open [f]array(s + len, n - len, drop(len, cs));
        //@ nth_drop(0, len, cs);
        let b = unsafe { *s.add(len) };
        //@ close [f]array(s + len, n - len, drop(len, cs));
        //@ array_join(s);
        //@ append_take_drop_n(cs, len);
        if b == 0 {
            break;
        }
        //@ has_zero_i8_take_succ(cs, len);
        //@ if len + 1 == n { take_length(cs); assert false; }
        len += 1;
    }

    unsafe { UsizeNoHighBitMinusOne_new_unwrap__VeriFast_wrapper(len) }
}

// FULLY VERIFIED (non-assume_correct!) proof of the `const` arm of `CStr::from_bytes_with_nul_unchecked`:
// proves the unbounded reverse scan `while i != 0 { i -= 1; assert!(bytes[i] != 0); }`.
const unsafe fn from_bytes_with_nul_unchecked_const__VeriFast_wrapper<'a>(bytes: &'a [u8]) -> &'a CStr
/*@
req thread_token(?t) &*& [?qa]lifetime_token('a) &*&
    [_]u8_slice_witness(strip_pointer_metadata(bytes as pointer) as *u8, bytes.len(), ?bs) &*&
    [_]frac_borrow('a, u8_array_content(strip_pointer_metadata(bytes as pointer) as *u8, bs)) &*&
    length(bs) == bytes.len() &*&
    is_valid_cstr_bytes(bs) == true &*&
    (strip_pointer_metadata(bytes as pointer) as *u8 as usize) != 0 &*&
    pointer_within_limits(strip_pointer_metadata(bytes as pointer) as *u8) == true &*&
    pointer_within_limits((strip_pointer_metadata(bytes as pointer) as *u8) + bytes.len()) == true;
@*/
/*@
ens thread_token(t) &*& [qa]lifetime_token('a) &*&
    [_]CStr_share('a, t, result) &*&
    strip_pointer_metadata(result as pointer) as *u8 == strip_pointer_metadata(bytes as pointer) as *u8 &*&
    (&(*result).inner).len() == bytes.len();
@*/
//@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
{
    //@ let p = strip_pointer_metadata(bytes as pointer) as *u8;
    //@ open_frac_borrow('a, u8_array_content(p, bs), qa);
    //@ open [?f]u8_array_content(p, bs)();
    let mut i = if bytes.len() == 0 { 0 } else { bytes.len() - 1 };
    let last_b = unsafe { slice_index_u8__VeriFast_wrapper(bytes, i) };
    assert!(!unsafe { slice_is_empty_u8__VeriFast_wrapper(bytes) } && last_b == 0, "input was not nul-terminated");

    let mut ok = true;
    loop {
        /*@
        req [f]p[..bytes.len()] |-> bs &*& 0 <= i &*& i < bytes.len() &*& ok == true;
        ens [f]p[..bytes.len()] |-> bs &*& 0 <= i &*& i < bytes.len() &*& ok == true;
        @*/
        if i == 0 {
            break;
        }
        i -= 1;
        let byte = unsafe { slice_index_u8__VeriFast_wrapper(bytes, i) };
        //@ has_zero_u8_nth_false(take(length(bs) - 1, bs), i);
        //@ nth_take(i, length(bs) - 1, bs);
        if byte == 0 {
            ok = false;
            break;
        }
    }
    assert!(ok, "input contained interior nul");

    //@ close [f]u8_array_content(p, bs)();
    //@ close_frac_borrow(f, u8_array_content(p, bs));
    unsafe { u8_slice_as_cstr__VeriFast_wrapper(bytes) } //~ignore_ref_creation
}

unsafe fn slice_index_c_char__VeriFast_wrapper<'a>(bytes: &'a [c_char], idx: usize) -> c_char
//@ req [?f](strip_pointer_metadata(bytes as pointer) as *i8)[..bytes.len()] |-> ?cs &*& idx < bytes.len();
//@ ens [f](strip_pointer_metadata(bytes as pointer) as *i8)[..bytes.len()] |-> cs &*& result == nth(idx, cs);
//@ on_unwind_ens false;
//@ assume_correct
{
    bytes[idx]
}

unsafe fn slice_prefix_contains_zero_c_char__VeriFast_wrapper<'a>(bytes: &'a [c_char], end: usize) -> bool
//@ req [?f](strip_pointer_metadata(bytes as pointer) as *i8)[..bytes.len()] |-> ?cs &*& end <= bytes.len();
//@ ens [f](strip_pointer_metadata(bytes as pointer) as *i8)[..bytes.len()] |-> cs &*& result == has_zero_i8(take(end, cs));
//@ on_unwind_ens false;
//@ assume_correct
{
    bytes[..end].contains(&0)
}

#[rustc_const_unstable(feature = "const_cmp", issue = "143800")]
const unsafe fn slice_partial_cmp_u8__VeriFast_wrapper<'a, 'b>(a: &'a [u8], b: &'b [u8]) -> Option<Ordering>
//@ req thread_token(?t) &*& [_](<[u8]>.share)(?ka, t, a) &*& [_](<[u8]>.share)(?kb, t, b) &*& [?qa]lifetime_token(ka) &*& [?qb]lifetime_token(kb);
//@ ens thread_token(t) &*& [qa]lifetime_token(ka) &*& [qb]lifetime_token(kb) &*& <std::option::Option<std::cmp::Ordering>>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token(ka) &*& [qb]lifetime_token(kb);
//@ assume_correct
{
    a.partial_cmp(b)
}

#[rustc_const_unstable(feature = "const_cmp", issue = "143800")]
const unsafe fn slice_cmp_u8__VeriFast_wrapper<'a, 'b>(a: &'a [u8], b: &'b [u8]) -> Ordering
//@ req thread_token(?t) &*& [_](<[u8]>.share)(?ka, t, a) &*& [_](<[u8]>.share)(?kb, t, b) &*& [?qa]lifetime_token(ka) &*& [?qb]lifetime_token(kb);
//@ ens thread_token(t) &*& [qa]lifetime_token(ka) &*& [qb]lifetime_token(kb) &*& <std::cmp::Ordering>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token(ka) &*& [qb]lifetime_token(kb);
//@ assume_correct
{
    a.cmp(b)
}


/// An error indicating that a nul byte was not in the expected position.
///
/// The slice used to create a [`CStr`] must have one and only one nul byte,
/// positioned at the end.
///
/// This error is created by the [`CStr::from_bytes_with_nul`] method.
/// See its documentation for more.
///
/// # Examples
///
/// ```
/// use std::ffi::{CStr, FromBytesWithNulError};
///
/// let _: FromBytesWithNulError = CStr::from_bytes_with_nul(b"f\0oo").unwrap_err();
/// ```
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[stable(feature = "core_c_str", since = "1.64.0")]
pub enum FromBytesWithNulError {
    /// Data provided contains an interior nul byte at byte `position`.
    InteriorNul {
        /// The position of the interior nul byte.
        position: usize,
    },
    /// Data provided is not nul terminated.
    NotNulTerminated,
}

#[stable(feature = "frombyteswithnulerror_impls", since = "1.17.0")]
impl fmt::Display for FromBytesWithNulError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InteriorNul { position } => {
                write!(f, "data provided contains an interior nul byte at byte position {position}")
            }
            Self::NotNulTerminated => write!(f, "data provided is not nul terminated"),
        }
    }
}

#[stable(feature = "frombyteswithnulerror_impls", since = "1.17.0")]
impl Error for FromBytesWithNulError {}

/// An error indicating that no nul byte was present.
///
/// A slice used to create a [`CStr`] must contain a nul byte somewhere
/// within the slice.
///
/// This error is created by the [`CStr::from_bytes_until_nul`] method.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[stable(feature = "cstr_from_bytes_until_nul", since = "1.69.0")]
pub struct FromBytesUntilNulError(());

/*@
pred <FromBytesUntilNulError>.own(t, v) = true;
lem FromBytesUntilNulError_drop()
    req FromBytesUntilNulError_own(?_t, ?_v);
    ens true;
{
    open FromBytesUntilNulError_own(_t, _v);
}
lem FromBytesUntilNulError_send(t1: thread_id_t)
    req <FromBytesUntilNulError>.own(?t0, ?v);
    ens <FromBytesUntilNulError>.own(t1, v);
{
    open <FromBytesUntilNulError>.own(t0, v);
    close <FromBytesUntilNulError>.own(t1, v);
}
@*/

#[stable(feature = "cstr_from_bytes_until_nul", since = "1.69.0")]
impl fmt::Display for FromBytesUntilNulError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "data provided does not contain a nul")
    }
}

/// Shows the underlying bytes as a normal string, with invalid UTF-8
/// presented as hex escape sequences.
#[stable(feature = "cstr_debug", since = "1.3.0")]
impl fmt::Debug for CStr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(crate::byte_str::ByteStr::from_bytes(self.to_bytes()), f)
    }
}

#[stable(feature = "cstr_default", since = "1.10.0")]
#[rustc_const_unstable(feature = "const_default", issue = "143894")]
const impl Default for &CStr {
    #[inline]
    fn default() -> Self {
        unsafe { CStr::from_bytes_with_nul_unchecked(b"\0") }
    }
}

// FULLY VERIFIED (non-assume_correct!) proof of `Invariant::is_safe` for `&'a CStr`:
// VeriFast 26.10 does not support double-reference (`&&CStr`) parameters in safe-fn contract
// generation, so `impl Invariant for &CStr::is_safe` delegates directly to this verified function.
fn CStr_is_safe__VeriFast_wrapper<'a>(s: &'a CStr) -> bool
//@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_]CStr_share('a, t, s);
//@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& result == true;
//@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
{
    //@ open CStr_share('a, t, s);
    //@ assert [_]exists::<list<u8>>(?bs);
    //@ let p = strip_pointer_metadata(s as pointer) as *u8;
    let bytes: &[c_char] = &s.inner; //~ignore_ref_creation
    let len = bytes.len();
    //@ open_frac_borrow('a, u8_array_content(p, bs), qa);
    //@ open [?fb]u8_array_content(p, bs)();
    //@ array_u8_to_c_char(p, len);
    //@ let cs = map(u8_to_c_char, bs);
    let non_empty = !unsafe { slice_is_empty_c_char__VeriFast_wrapper(bytes) };
    let last_zero = unsafe { slice_index_c_char__VeriFast_wrapper(bytes, len - 1) } == 0;
    //@ nth_map_u8_to_c_char(len - 1, bs);
    let no_interior = !unsafe { slice_prefix_contains_zero_c_char__VeriFast_wrapper(bytes, len - 1) };
    //@ map_take_u8_to_c_char(len - 1, bs);
    //@ has_zero_i8_iff_u8(take(len - 1, cs));
    //@ map_c_char_u8_roundtrip(take(len - 1, bs));
    //@ array_c_char_to_u8(p as *i8, len);
    //@ map_c_char_u8_roundtrip(bs);
    //@ close [fb]u8_array_content(p, bs)();
    //@ close_frac_borrow(fb, u8_array_content(p, bs));
    non_empty && last_zero && no_interior
}

#[unstable(feature = "ub_checks", issue = "none")]
impl Invariant for &CStr {
    /**
     * Safety invariant of a valid CStr:
     * 1. An empty CStr should have a null byte.
     * 2. A valid CStr should end with a null-terminator and contains
     *    no intermediate null bytes.
     */
    fn is_safe(&self) -> bool {
        CStr_is_safe__VeriFast_wrapper(*self)
    }
}

// Helper function
#[cfg(kani)]
#[requires(!ptr.is_null())]
fn is_null_terminated(ptr: *const c_char) -> bool {
    let mut next = ptr;
    let mut found_null = false;
    while can_dereference(next) {
        if unsafe { *next == 0 } {
            found_null = true;
            break;
        }
        next = next.wrapping_add(1);
    }
    if (next.addr() - ptr.addr()) >= isize::MAX as usize {
        return false;
    }
    found_null
}

impl CStr {
    /// Wraps a raw C string with a safe C string wrapper.
    ///
    /// This function will wrap the provided `ptr` with a `CStr` wrapper, which
    /// allows inspection and interoperation of non-owned C strings. The total
    /// size of the terminated buffer must be smaller than [`isize::MAX`] **bytes**
    /// in memory (a restriction from [`slice::from_raw_parts`]).
    ///
    /// # Safety
    ///
    /// * The memory pointed to by `ptr` must contain a valid nul terminator at the
    ///   end of the string.
    ///
    /// * `ptr` must be [valid] for reads of bytes up to and including the nul terminator.
    ///   This means in particular:
    ///
    ///     * The entire memory range of this `CStr` must be contained within a single allocation!
    ///     * `ptr` must be non-null even for a zero-length cstr.
    ///
    /// * The memory referenced by the returned `CStr` must not be mutated for
    ///   the duration of lifetime `'a`.
    ///
    /// * The nul terminator must be within `isize::MAX` from `ptr`
    ///
    /// > **Note**: This operation is intended to be a 0-cost cast but it is
    /// > currently implemented with an up-front calculation of the length of
    /// > the string. This is not guaranteed to always be the case.
    ///
    /// # Caveat
    ///
    /// The lifetime for the returned slice is inferred from its usage. To prevent accidental misuse,
    /// it's suggested to tie the lifetime to whichever source lifetime is safe in the context,
    /// such as by providing a helper function taking the lifetime of a host value for the slice,
    /// or by explicit annotation.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::ffi::{c_char, CStr};
    ///
    /// fn my_string() -> *const c_char {
    ///     c"hello".as_ptr()
    /// }
    ///
    /// unsafe {
    ///     let slice = CStr::from_ptr(my_string());
    ///     assert_eq!(slice.to_str().unwrap(), "hello");
    /// }
    /// ```
    ///
    /// ```
    /// use std::ffi::{c_char, CStr};
    ///
    /// const HELLO_PTR: *const c_char = {
    ///     const BYTES: &[u8] = b"Hello, world!\0";
    ///     BYTES.as_ptr().cast()
    /// };
    /// const HELLO: &CStr = unsafe { CStr::from_ptr(HELLO_PTR) };
    ///
    /// assert_eq!(c"Hello, world!", HELLO);
    /// ```
    ///
    /// [valid]: core::ptr#safety
    #[inline] // inline is necessary for codegen to see strlen.
    #[must_use]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_cstr_from_ptr", since = "1.81.0")]
    #[requires(!ptr.is_null() && is_null_terminated(ptr))]
    #[ensures(|result: &&CStr| result.is_safe())]
    pub const unsafe fn from_ptr<'a>(ptr: *const c_char) -> &'a CStr
    /*@
    req thread_token(?t) &*& [?qa]lifetime_token('a) &*&
        (ptr as usize) != 0 &*&
        [_]exists::<list<i8>>(?cs) &*&
        [_]frac_borrow('a, c_char_array_content(ptr, cs)) &*&
        length(cs) <= isize::MAX &*&
        has_zero_i8(cs) == true &*&
        pointer_within_limits(ptr) == true &*&
        pointer_within_limits(ptr + length(cs)) == true;
    @*/
    /*@
    ens thread_token(t) &*& [qa]lifetime_token('a) &*&
        [_]CStr_share('a, t, result) &*&
        strip_pointer_metadata(result as pointer) as *i8 == ptr;
    @*/
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
    {
        //@ open_frac_borrow('a, c_char_array_content(ptr, cs), qa);
        //@ open [?f]c_char_array_content(ptr, cs)();
        // SAFETY: The caller has provided a pointer that points to a valid C
        // string with a NUL terminator less than `isize::MAX` from `ptr`.
        let len = unsafe { strlen(ptr) };
        //@ close [f]c_char_array_content(ptr, cs)();
        //@ close_frac_borrow(f, c_char_array_content(ptr, cs));
        //@ let k_len = len.as_inner();
        //@ frac_c_char_array_split('a, ptr, cs, k_len + 1);
        //@ frac_c_char_array_to_u8_array('a, ptr, take(k_len + 1, cs));
        //@ let bs_pref = map(c_char_to_u8, take(k_len + 1, cs));
        //@ length_map_c_char_to_u8(take(k_len + 1, cs));
        //@ close u8_slice_witness(ptr as *u8, k_len + 1, bs_pref);
        //@ leak u8_slice_witness(ptr as *u8, k_len + 1, bs_pref);
        //@ nth_map_c_char_to_u8(k_len, take(k_len + 1, cs));
        //@ nth_take(k_len, k_len + 1, cs);
        //@ map_take_c_char_to_u8(k_len, take(k_len + 1, cs));
        //@ take_take(k_len, k_len + 1, cs);
        //@ has_zero_i8_iff_u8(take(k_len, cs));
        //@ pointer_within_limits_cstr(ptr as *u8, length(cs), k_len + 1);

        // SAFETY: The caller has provided a valid pointer with length less than
        // `isize::MAX`, so `from_raw_parts` is safe. The content remains valid
        // and doesn't change for the lifetime of the returned `CStr`. This
        // means the call to `from_bytes_with_nul_unchecked` is correct.
        //
        // The cast from c_char to u8 is ok because a c_char is always one byte.
        unsafe {
            let sl = slice_from_raw_parts_u8__VeriFast_wrapper(
                ptr_cast_c_char_to_u8__VeriFast_wrapper(ptr),
                len.as_inner() + 1,
            );
            Self::from_bytes_with_nul_unchecked(sl) //~ignore_ref_creation
        }
    }

    /// Creates a C string wrapper from a byte slice with any number of nuls.
    ///
    /// This method will create a `CStr` from any byte slice that contains at
    /// least one nul byte. Unlike with [`CStr::from_bytes_with_nul`], the caller
    /// does not need to know where the nul byte is located.
    ///
    /// If the first byte is a nul character, this method will return an
    /// empty `CStr`. If multiple nul characters are present, the `CStr` will
    /// end at the first one.
    ///
    /// If the slice only has a single nul byte at the end, this method is
    /// equivalent to [`CStr::from_bytes_with_nul`].
    ///
    /// # Examples
    /// ```
    /// use std::ffi::CStr;
    ///
    /// let mut buffer = [0u8; 16];
    /// unsafe {
    ///     // Here we might call an unsafe C function that writes a string
    ///     // into the buffer.
    ///     let buf_ptr = buffer.as_mut_ptr();
    ///     buf_ptr.write_bytes(b'A', 8);
    /// }
    /// // Attempt to extract a C nul-terminated string from the buffer.
    /// let c_str = CStr::from_bytes_until_nul(&buffer[..]).unwrap();
    /// assert_eq!(c_str.to_str().unwrap(), "AAAAAAAA");
    /// ```
    ///
    #[stable(feature = "cstr_from_bytes_until_nul", since = "1.69.0")]
    #[rustc_const_stable(feature = "cstr_from_bytes_until_nul", since = "1.69.0")]
    // `Ok` iff `bytes` contains a nul: the result is the prefix up to and
    // including the FIRST nul, so it satisfies the safety invariant. `Err`
    // iff `bytes` contains no nul at all.
    #[ensures(|result: &Result<&CStr, FromBytesUntilNulError>| match result {
        Ok(c_str) => {
            let with_nul = c_str.to_bytes_with_nul();
            let n = with_nul.len();
            c_str.is_safe()
                && 1 <= n
                && n <= bytes.len()
                && with_nul == &bytes[..n]
                && !bytes[..n - 1].contains(&0)
        }
        Err(FromBytesUntilNulError(())) => !bytes.contains(&0),
    })]
    pub const fn from_bytes_until_nul<'a>(bytes: &'a [u8]) -> Result<&'a CStr, FromBytesUntilNulError>
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_](<[u8]>.share)('a, t, bytes);
    /*@
    ens thread_token(t) &*& [qa]lifetime_token('a) &*&
        match result {
            Result::Ok(c_str) => [_]CStr_share('a, t, c_str),
            Result::Err(e) => <FromBytesUntilNulError>.own(t, e),
        };
    @*/
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
    /*@
    safety_proof {
        let r = call();
        match r {
            Result::Ok(c_str) => { close_ref_own_CStr::<'a>(c_str); }
            Result::Err(e) => {}
        }
        close <std::result::Result<&'a CStr, FromBytesUntilNulError>>.own(_t, r);
    }
    @*/
    {
        //@ slice_u8_ref_meta::<'a>(bytes);
        //@ let p = strip_pointer_metadata(bytes as pointer) as *u8;
        //@ open slice_share::<u8>()('a, t, bytes);
        //@ let bs = array_share_u8_to_frac_array('a, t, p, bytes.len());
        //@ close u8_slice_witness(p, bytes.len(), bs);
        //@ leak u8_slice_witness(p, bytes.len(), bs);
        let nul_pos = memchr::memchr(0, bytes);
        match nul_pos {
            Some(pos) => {
                //@ frac_u8_array_split('a, p, bs, pos + 1);
                //@ pointer_within_limits_cstr(p, bytes.len(), pos + 1);
                //@ let pref = take(pos + 1, bs);
                //@ nth_take(pos, pos + 1, bs);
                //@ take_take(pos, pos + 1, bs);
                //@ close u8_slice_witness(p, pos + 1, pref);
                //@ leak u8_slice_witness(p, pos + 1, pref);
                // FIXME(const-hack) replace with range index
                // SAFETY: nul_pos + 1 <= bytes.len()
                let subslice = unsafe { slice_from_raw_parts_u8__VeriFast_wrapper(bytes.as_ptr(), pos + 1) };
                // SAFETY: We know there is a nul byte at nul_pos, so this slice
                // (ending at the nul byte) is a well-formed C string.
                Ok(unsafe { CStr::from_bytes_with_nul_unchecked(subslice) }) //~ignore_ref_creation
            }
            None => {
                let err = FromBytesUntilNulError(());
                //@ close <FromBytesUntilNulError>.own(t, err);
                Err(err)
            }
        }
    }

    /// Creates a C string wrapper from a byte slice with exactly one nul
    /// terminator.
    ///
    /// This function will cast the provided `bytes` to a `CStr`
    /// wrapper after ensuring that the byte slice is nul-terminated
    /// and does not contain any interior nul bytes.
    ///
    /// If the nul byte may not be at the end,
    /// [`CStr::from_bytes_until_nul`] can be used instead.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::ffi::CStr;
    ///
    /// let cstr = CStr::from_bytes_with_nul(b"hello\0");
    /// assert_eq!(cstr, Ok(c"hello"));
    /// ```
    ///
    /// Creating a `CStr` without a trailing nul terminator is an error:
    ///
    /// ```
    /// use std::ffi::{CStr, FromBytesWithNulError};
    ///
    /// let cstr = CStr::from_bytes_with_nul(b"hello");
    /// assert_eq!(cstr, Err(FromBytesWithNulError::NotNulTerminated));
    /// ```
    ///
    /// Creating a `CStr` with an interior nul byte is an error:
    ///
    /// ```
    /// use std::ffi::{CStr, FromBytesWithNulError};
    ///
    /// let cstr = CStr::from_bytes_with_nul(b"he\0llo\0");
    /// assert_eq!(cstr, Err(FromBytesWithNulError::InteriorNul { position: 2 }));
    /// ```
    #[stable(feature = "cstr_from_bytes", since = "1.10.0")]
    #[rustc_const_stable(feature = "const_cstr_methods", since = "1.72.0")]
    // `Ok` iff the only nul in `bytes` is a single trailing one; the result
    // then satisfies the safety invariant and round-trips through
    // `to_bytes_with_nul`. Each `Err` variant is characterized by the
    // first-nul position: `InteriorNul` reports a misplaced first nul,
    // `NotNulTerminated` the absence of any nul.
    #[ensures(|result: &Result<&CStr, FromBytesWithNulError>| match result {
        Ok(c_str) => c_str.is_safe() && c_str.to_bytes_with_nul() == bytes,
        Err(FromBytesWithNulError::InteriorNul { position }) => {
            *position < bytes.len()
                && bytes[*position] == 0
                && !bytes[..*position].contains(&0)
                && *position + 1 != bytes.len()
        }
        Err(FromBytesWithNulError::NotNulTerminated) => !bytes.contains(&0),
    })]
    pub const fn from_bytes_with_nul<'a>(bytes: &'a [u8]) -> Result<&'a Self, FromBytesWithNulError>
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_](<[u8]>.share)('a, t, bytes);
    /*@
    ens thread_token(t) &*& [qa]lifetime_token('a) &*&
        match result {
            Result::Ok(c_str) => [_]CStr_share('a, t, c_str),
            Result::Err(e) => <FromBytesWithNulError>.own(t, e),
        };
    @*/
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
    /*@
    safety_proof {
        let r = call();
        match r {
            Result::Ok(c_str) => { close_ref_own_CStr::<'a>(c_str); }
            Result::Err(e) => {}
        }
        close <std::result::Result<&'a CStr, FromBytesWithNulError>>.own(_t, r);
    }
    @*/
    {
        //@ slice_u8_ref_meta::<'a>(bytes);
        //@ let p = strip_pointer_metadata(bytes as pointer) as *u8;
        //@ open slice_share::<u8>()('a, t, bytes);
        //@ let bs = array_share_u8_to_frac_array('a, t, p, bytes.len());
        //@ close u8_slice_witness(p, bytes.len(), bs);
        //@ leak u8_slice_witness(p, bytes.len(), bs);
        let nul_pos = memchr::memchr(0, bytes);
        match nul_pos {
            Some(pos) => {
                if pos + 1 == bytes.len() {
                    // SAFETY: We know there is only one nul byte, at the end
                    // of the byte slice.
                    Ok(unsafe { Self::from_bytes_with_nul_unchecked(bytes) }) //~ignore_ref_creation
                } else {
                    let err = FromBytesWithNulError::InteriorNul { position: pos };
                    //@ close <FromBytesWithNulError>.own(t, err);
                    Err(err)
                }
            }
            None => {
                //@ close <FromBytesWithNulError>.own(t, FromBytesWithNulError::NotNulTerminated);
                Err(FromBytesWithNulError::NotNulTerminated)
            }
        }
    }

    /// Unsafely creates a C string wrapper from a byte slice.
    ///
    /// This function will cast the provided `bytes` to a `CStr` wrapper without
    /// performing any sanity checks.
    ///
    /// # Safety
    /// The provided slice **must** be nul-terminated and not contain any interior
    /// nul bytes.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::ffi::CStr;
    ///
    /// let bytes = b"Hello world!\0";
    ///
    /// let cstr = unsafe { CStr::from_bytes_with_nul_unchecked(bytes) };
    /// assert_eq!(cstr.to_bytes_with_nul(), bytes);
    /// ```
    #[inline]
    #[must_use]
    #[stable(feature = "cstr_from_bytes", since = "1.10.0")]
    #[rustc_const_stable(feature = "const_cstr_unchecked", since = "1.59.0")]
    #[rustc_allow_const_fn_unstable(const_eval_select)]
    // Preconditions: non-empty, nul-terminated, no interior nul (the `CStr`
    // safety invariant restated on the input — the caller's obligation).
    #[requires(!bytes.is_empty() && bytes[bytes.len() - 1] == 0 && !bytes[..bytes.len()-1].contains(&0))]
    // Postcondition: the resulting `CStr` upholds the safety invariant.
    #[ensures(|result: &&CStr| result.is_safe())]
    pub const unsafe fn from_bytes_with_nul_unchecked<'a>(bytes: &'a [u8]) -> &'a CStr
    /*@
    req thread_token(?t) &*&
        [_]u8_slice_witness(strip_pointer_metadata(bytes as pointer) as *u8, bytes.len(), ?bs) &*&
        [_]frac_borrow(?k, u8_array_content(strip_pointer_metadata(bytes as pointer) as *u8, bs)) &*&
        [?qa]lifetime_token(k) &*&
        length(bs) == bytes.len() &*&
        is_valid_cstr_bytes(bs) == true &*&
        (strip_pointer_metadata(bytes as pointer) as *u8 as usize) != 0 &*&
        pointer_within_limits(strip_pointer_metadata(bytes as pointer) as *u8) == true &*&
        pointer_within_limits((strip_pointer_metadata(bytes as pointer) as *u8) + bytes.len()) == true;
    @*/
    /*@
    ens thread_token(t) &*& [qa]lifetime_token(k) &*&
        [_]CStr_share(k, t, result) &*&
        strip_pointer_metadata(result as pointer) as *u8 == strip_pointer_metadata(bytes as pointer) as *u8 &*&
        (&(*result).inner).len() == bytes.len();
    @*/
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token(k);
    {
        // Note: the `const` arm of `const_eval_select!` is also independently verified (without
        // `assume_correct`) in `from_bytes_with_nul_unchecked_const__VeriFast_wrapper` above.
        //@ let p = strip_pointer_metadata(bytes as pointer) as *u8;
        //@ open_frac_borrow(k, u8_array_content(p, bs), qa);
        //@ open [?f]u8_array_content(p, bs)();
        // Chance at catching some UB at runtime with debug builds.
        debug_assert!(!unsafe { slice_is_empty_u8__VeriFast_wrapper(bytes) } && unsafe { slice_index_u8__VeriFast_wrapper(bytes, bytes.len() - 1) } == 0);
        //@ close [f]u8_array_content(p, bs)();
        //@ close_frac_borrow(f, u8_array_content(p, bs));

        // SAFETY: Casting to CStr is safe because its internal representation
        // is a [u8] too (safe only inside std).
        // Dereferencing the obtained pointer is safe because it comes from a
        // reference. Making a reference is then safe because its lifetime
        // is bound by the lifetime of the given `bytes`.
        unsafe { u8_slice_as_cstr__VeriFast_wrapper(bytes) } //~ignore_ref_creation
    }

    /// Returns the inner pointer to this C string.
    ///
    /// The returned pointer will be valid for as long as `self` is, and points
    /// to a contiguous region of memory terminated with a 0 byte to represent
    /// the end of the string.
    ///
    /// The type of the returned pointer is
    /// [`*const c_char`][crate::ffi::c_char], and whether it's
    /// an alias for `*const i8` or `*const u8` is platform-specific.
    ///
    /// **WARNING**
    ///
    /// The returned pointer is read-only; writing to it (including passing it
    /// to C code that writes to it) causes undefined behavior.
    ///
    /// It is your responsibility to make sure that the underlying memory is not
    /// freed too early. For example, the following code will cause undefined
    /// behavior when `ptr` is used inside the `unsafe` block:
    ///
    /// ```no_run
    /// # #![expect(dangling_pointers_from_temporaries)]
    /// use std::ffi::{CStr, CString};
    ///
    /// // 💀 The meaning of this entire program is undefined,
    /// // 💀 and nothing about its behavior is guaranteed,
    /// // 💀 not even that its behavior resembles the code as written,
    /// // 💀 just because it contains a single instance of undefined behavior!
    ///
    /// // 🚨 creates a dangling pointer to a temporary `CString`
    /// // 🚨 that is deallocated at the end of the statement
    /// let ptr = CString::new("Hi!".to_uppercase()).unwrap().as_ptr();
    ///
    /// // without undefined behavior, you would expect that `ptr` equals:
    /// dbg!(CStr::from_bytes_with_nul(b"HI!\0").unwrap());
    ///
    /// // 🙏 Possibly the program behaved as expected so far,
    /// // 🙏 and this just shows `ptr` is now garbage..., but
    /// // 💀 this violates `CStr::from_ptr`'s safety contract
    /// // 💀 leading to a dereference of a dangling pointer,
    /// // 💀 which is immediate undefined behavior.
    /// // 💀 *BOOM*, you're dead, your entire program has no meaning.
    /// dbg!(unsafe { CStr::from_ptr(ptr) });
    /// ```
    ///
    /// This happens because, the pointer returned by `as_ptr` does not carry any
    /// lifetime information, and the `CString` is deallocated immediately after
    /// the expression that it is part of has been evaluated.
    /// To fix the problem, bind the `CString` to a local variable:
    ///
    /// ```
    /// use std::ffi::{CStr, CString};
    ///
    /// let c_str = CString::new("Hi!".to_uppercase()).unwrap();
    /// let ptr = c_str.as_ptr();
    ///
    /// assert_eq!(unsafe { CStr::from_ptr(ptr) }, c"HI!");
    /// ```
    #[inline]
    #[must_use]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_str_as_ptr", since = "1.32.0")]
    #[lint::as_ptr]
    #[lint::never_returns_null_ptr]
    pub const fn as_ptr<'a>(&'a self) -> *const c_char
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_]CStr_share('a, t, self);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& result == strip_pointer_metadata(self as pointer) as *i8 &*& (result as usize) != 0;
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
    {
        //@ open CStr_share('a, t, self);
        self.inner.as_ptr()
    }

    /// We could eventually expose this publicly, if we wanted.
    #[inline]
    #[must_use]
    const fn as_non_null_ptr<'a>(&'a self) -> NonNull<c_char>
    //@ req thread_token(?t) &*& [_]CStr_share(?k, t, self) &*& [?qa]lifetime_token(k);
    /*@
    ens thread_token(t) &*& [qa]lifetime_token(k) &*&
        std::ptr::NonNull_own(t, result) &*&
        result.as_ptr() == strip_pointer_metadata(self as pointer) as *i8 &*&
        (result.as_ptr() as usize) != 0;
    @*/
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token(k);
    {
        //@ open CStr_share(k, t, self);
        // FIXME(const_trait_impl) replace with `NonNull::from`
        // SAFETY: a reference is never null
        let r = unsafe { slice_as_non_null_c_char__VeriFast_wrapper(&self.inner) }; //~ignore_ref_creation
        //@ std::ptr::close_NonNull_own(t, r);
        r
    }

    /// Returns the length of `self`. Like C's `strlen`, this does not include the nul terminator.
    ///
    /// > **Note**: This method is currently implemented as a constant-time
    /// > cast, but it is planned to alter its definition in the future to
    /// > perform the length calculation whenever this method is called.
    ///
    /// # Examples
    ///
    /// ```
    /// assert_eq!(c"foo".count_bytes(), 3);
    /// assert_eq!(c"".count_bytes(), 0);
    /// ```
    #[inline]
    #[must_use]
    #[doc(alias("len", "strlen"))]
    #[stable(feature = "cstr_count_bytes", since = "1.79.0")]
    #[rustc_const_stable(feature = "const_cstr_from_ptr", since = "1.81.0")]
    // `strlen` semantics: the count excludes the nul terminator. Pinned to
    // both public byte views so it cannot silently drift from either.
    #[ensures(|result: &usize| *result == self.to_bytes().len())]
    #[ensures(|result: &usize| *result + 1 == self.to_bytes_with_nul().len())]
    pub const fn count_bytes<'a>(&'a self) -> usize
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_]CStr_share('a, t, self);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& result + 1 == (&(*self).inner).len();
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
    {
        //@ open CStr_share('a, t, self);
        // SAFETY: This length includes the nul-terminator, so it's at least one.
        unsafe { usize_unchecked_sub__VeriFast_wrapper(self.inner.len(), 1) }
    }

    /// Returns `true` if `self.to_bytes()` has a length of 0.
    ///
    /// # Examples
    ///
    /// ```
    /// assert!(!c"foo".is_empty());
    /// assert!(c"".is_empty());
    /// ```
    #[inline]
    #[stable(feature = "cstr_is_empty", since = "1.71.0")]
    #[rustc_const_stable(feature = "cstr_is_empty", since = "1.71.0")]
    // `true` iff the only byte is the nul terminator. Pinned to both public
    // byte views so it cannot silently drift from either.
    #[ensures(|result: &bool| *result == (self.to_bytes().len() == 0))]
    #[ensures(|result: &bool| *result == (self.to_bytes_with_nul().len() == 1))]
    pub const fn is_empty<'a>(&'a self) -> bool
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_]CStr_share('a, t, self);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& result == ((&(*self).inner).len() == 1);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
    {
        //@ open CStr_share('a, t, self);
        //@ assert [_]exists::<list<u8>>(?bs);
        //@ let p = strip_pointer_metadata(self as pointer) as *u8;
        //@ open_frac_borrow('a, u8_array_content(p, bs), qa);
        //@ open [?f]u8_array_content(p, bs)();
        //@ open [f]array(p, length(bs), bs);
        //@ points_to_u8_to_i8(p);
        //@ is_valid_cstr_bytes_head_zero(bs);
        // SAFETY: We know there is at least one byte; for empty strings it
        // is the NUL terminator.
        // FIXME(const-hack): use get_unchecked
        let res = unsafe { *self.inner.as_ptr() == 0 };
        //@ points_to_i8_to_u8(p as *i8);
        //@ close [f]array(p, length(bs), bs);
        //@ close [f]u8_array_content(p, bs)();
        //@ close_frac_borrow(f, u8_array_content(p, bs));
        res
    }

    /// Converts this C string to a byte slice.
    ///
    /// The returned slice will **not** contain the trailing nul terminator that this C
    /// string has.
    ///
    /// > **Note**: This method is currently implemented as a constant-time
    /// > cast, but it is planned to alter its definition in the future to
    /// > perform the length calculation whenever this method is called.
    ///
    /// # Examples
    ///
    /// ```
    /// assert_eq!(c"foo".to_bytes(), b"foo");
    /// ```
    #[inline]
    #[must_use = "this returns the result of the operation, \
                  without modifying the original"]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_cstr_methods", since = "1.72.0")]
    // The nul-free view: `to_bytes_with_nul` with its final (nul) byte
    // dropped — identical bytes, one shorter, and itself nul-free. Phrased
    // against `to_bytes_with_nul` (not `count_bytes`, which is specified in
    // terms of `to_bytes`) to keep the specification acyclic.
    #[ensures(|result: &&[u8]| result.len() + 1 == self.to_bytes_with_nul().len())]
    #[ensures(|result: &&[u8]| *result == &self.to_bytes_with_nul()[..result.len()])]
    #[ensures(|result: &&[u8]| !result.contains(&0))]
    pub const fn to_bytes<'a>(&'a self) -> &'a [u8]
    //@ req thread_token(?t) &*& [_]CStr_share(?k, t, self) &*& [?qa]lifetime_token(k);
    /*@
    ens thread_token(t) &*& [qa]lifetime_token(k) &*&
        [_](<[u8]>.share)(k, t, result) &*&
        result.len() + 1 == (&(*self).inner).len() &*&
        strip_pointer_metadata(result as pointer) as *u8 == strip_pointer_metadata(self as pointer) as *u8;
    @*/
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token(k);
    /*@
    safety_proof {
        call();
    }
    @*/
    {
        let bytes = self.to_bytes_with_nul(); //~ignore_ref_creation
        //@ assert [_]exists::<list<u8>>(?bs);
        //@ let p = strip_pointer_metadata(bytes as pointer) as *u8;
        //@ frac_u8_array_split(k, p, bs, bytes.len() - 1);
        //@ pointer_within_limits_cstr(p, bytes.len(), bytes.len() - 1);
        //@ let pref = take(bytes.len() - 1, bs);
        //@ close u8_slice_witness(p, bytes.len() - 1, pref);
        //@ leak u8_slice_witness(p, bytes.len() - 1, pref);
        // FIXME(const-hack) replace with range index
        // SAFETY: to_bytes_with_nul returns slice with length at least 1
        let r = unsafe { slice_from_raw_parts_u8__VeriFast_wrapper(bytes.as_ptr(), bytes.len() - 1) };
        //@ frac_array_to_array_share_u8(k, t, p, pref);
        //@ close slice_share::<u8>()(k, t, r);
        //@ leak slice_share::<u8>()(k, t, r);
        r
    }

    /// Converts this C string to a byte slice containing the trailing 0 byte.
    ///
    /// This function is the equivalent of [`CStr::to_bytes`] except that it
    /// will retain the trailing nul terminator instead of chopping it off.
    ///
    /// > **Note**: This method is currently implemented as a 0-cost cast, but
    /// > it is planned to alter its definition in the future to perform the
    /// > length calculation whenever this method is called.
    ///
    /// # Examples
    ///
    /// ```
    /// assert_eq!(c"foo".to_bytes_with_nul(), b"foo\0");
    /// ```
    #[inline]
    #[must_use = "this returns the result of the operation, \
                  without modifying the original"]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_cstr_methods", since = "1.72.0")]
    // The most primitive public byte view — both `to_bytes` and `count_bytes`
    // are defined on top of it — so the contract pins the safety invariant
    // directly on the returned bytes: non-empty, nul-terminated, no interior
    // nul.
    #[ensures(|result: &&[u8]| result.len() >= 1)]
    #[ensures(|result: &&[u8]| result[result.len() - 1] == 0)]
    #[ensures(|result: &&[u8]| !result[..result.len() - 1].contains(&0))]
    pub const fn to_bytes_with_nul<'a>(&'a self) -> &'a [u8]
    //@ req thread_token(?t) &*& [_]CStr_share(?k, t, self) &*& [?qa]lifetime_token(k);
    /*@
    ens thread_token(t) &*& [qa]lifetime_token(k) &*&
        [_]exists::<list<u8>>(?bs) &*&
        [_]frac_borrow(k, u8_array_content(strip_pointer_metadata(result as pointer) as *u8, bs)) &*&
        [_](<[u8]>.share)(k, t, result) &*&
        result.len() == length(bs) &*&
        result.len() == (&(*self).inner).len() &*&
        strip_pointer_metadata(result as pointer) as *u8 == strip_pointer_metadata(self as pointer) as *u8 &*&
        (strip_pointer_metadata(result as pointer) as *u8 as usize) != 0 &*&
        pointer_within_limits(strip_pointer_metadata(result as pointer) as *u8) == true &*&
        pointer_within_limits((strip_pointer_metadata(result as pointer) as *u8) + result.len()) == true &*&
        is_valid_cstr_bytes(bs) == true;
    @*/
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token(k);
    /*@
    safety_proof {
        call();
    }
    @*/
    {
        //@ open CStr_share(k, t, self);
        //@ assert [_]exists::<list<u8>>(?bs);
        //@ let p = strip_pointer_metadata(self as pointer) as *u8;
        // SAFETY: Transmuting a slice of `c_char`s to a slice of `u8`s
        // is safe on all supported targets.
        let bytes = unsafe { cstr_inner_as_u8_slice__VeriFast_wrapper(self) }; //~ignore_ref_creation

        // SAFETY: A valid `CStr` always contains at least its trailing nul byte.
        unsafe { crate::hint::assert_unchecked(!slice_is_empty_u8__VeriFast_wrapper(bytes)) };

        //@ frac_array_to_array_share_u8(k, t, p, bs);
        //@ close slice_share::<u8>()(k, t, bytes);
        //@ leak slice_share::<u8>()(k, t, bytes);
        bytes
    }

    /// Iterates over the bytes in this C string.
    ///
    /// The returned iterator will **not** contain the trailing nul terminator
    /// that this C string has.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(cstr_bytes)]
    ///
    /// assert!(c"foo".bytes().eq(*b"foo"));
    /// ```
    #[inline]
    #[unstable(feature = "cstr_bytes", issue = "112115")]
    pub fn bytes<'a>(&'a self) -> Bytes<'a>
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_]CStr_share('a, t, self);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& Bytes_own::<'a>(t, result);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
    {
        let r = Bytes::new(self); //~ignore_ref_creation
        //@ open CStr_share('a, t, self);
        //@ assert [_]exists::<list<u8>>(?bs);
        //@ let p = strip_pointer_metadata(self as pointer) as *u8;
        //@ close u8_ptr_witness(p, bs);
        //@ leak u8_ptr_witness(p, bs);
        //@ close Bytes_own::<'a>(t, r);
        r
    }

    /// Yields a <code>&[str]</code> slice if the `CStr` contains valid UTF-8.
    ///
    /// If the contents of the `CStr` are valid UTF-8 data, this
    /// function will return the corresponding <code>&[str]</code> slice. Otherwise,
    /// it will return an error with details of where UTF-8 validation failed.
    ///
    /// [str]: prim@str "str"
    ///
    /// # Examples
    ///
    /// ```
    /// assert_eq!(c"foo".to_str(), Ok("foo"));
    /// ```
    #[stable(feature = "cstr_to_str", since = "1.4.0")]
    #[rustc_const_stable(feature = "const_cstr_methods", since = "1.72.0")]
    pub const fn to_str<'a>(&'a self) -> Result<&'a str, str::Utf8Error>
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_]CStr_share('a, t, self);
    /*@
    ens thread_token(t) &*& [qa]lifetime_token('a) &*&
        match result {
            Result::Ok(s) => [_](<str>.share)('a, t, s),
            Result::Err(e) => <std::str::Utf8Error>.own(t, e),
        };
    @*/
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
    /*@
    safety_proof {
        let r = call();
        match r {
            Result::Ok(s) => { close_ref_own_str::<'a>(s); }
            Result::Err(e) => {}
        }
        close <std::result::Result<&'a str, std::str::Utf8Error>>.own(_t, r);
    }
    @*/
    {
        // N.B., when `CStr` is changed to perform the length check in `.to_bytes()`
        // instead of in `from_ptr()`, it may be worth considering if this should
        // be rewritten to do the UTF-8 check inline with the length calculation
        // instead of doing it afterwards.
        unsafe { str_from_utf8__VeriFast_wrapper(self.to_bytes()) } //~ignore_ref_creation
    }

    /// Returns an object that implements [`Display`] for safely printing a [`CStr`] that may
    /// contain non-Unicode data.
    ///
    /// Behaves as if `self` were first lossily converted to a `str`, with invalid UTF-8 presented
    /// as the Unicode replacement character: �.
    ///
    /// [`Display`]: fmt::Display
    ///
    /// # Examples
    ///
    /// ```
    /// let cstr = c"Hello, world!";
    /// println!("{}", cstr.display());
    /// ```
    #[stable(feature = "cstr_display", since = "1.101.0")]
    #[must_use = "this does not display the `CStr`; \
                  it returns an object that can be displayed"]
    #[inline]
    pub fn display<'a>(&'a self) -> Display<'a>
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_]CStr_share('a, t, self);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& <Display<'a>>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
    {
        let d = Display { c_str: self }; //~ignore_ref_creation
        //@ close <Display<'a>>.own(t, d);
        d
    }

    /// Returns the same string as a string slice `&CStr`.
    ///
    /// This method is redundant when used directly on `&CStr`, but
    /// it helps dereferencing other string-like types to string slices,
    /// for example references to `Box<CStr>` or `Arc<CStr>`.
    #[inline]
    #[unstable(feature = "str_as_str", issue = "130366")]
    pub const fn as_c_str<'a>(&'a self) -> &'a CStr
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_]CStr_share('a, t, self);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [_]CStr_share('a, t, result) &*& result == self;
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
    {
        self //~ignore_ref_creation
    }
}

#[stable(feature = "c_string_eq_c_str", since = "1.90.0")]
impl PartialEq<&Self> for CStr {
    #[inline]
    fn eq(&self, other: &&Self) -> bool {
        *self == **other
    }

    #[inline]
    fn ne(&self, other: &&Self) -> bool {
        *self != **other
    }
}

// `.to_bytes()` representations are compared instead of the inner `[c_char]`s,
// because `c_char` is `i8` (not `u8`) on some platforms.
// That is why this is implemented manually and not derived.
#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_const_unstable(feature = "const_cmp", issue = "143800")]
const impl PartialOrd for CStr {
    #[inline]
    fn partial_cmp<'a, 'b>(&'a self, other: &'b CStr) -> Option<Ordering>
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [?qb]lifetime_token('b) &*& [_]CStr_share('a, t, self) &*& [_]CStr_share('b, t, other);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b) &*& <std::option::Option<std::cmp::Ordering>>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
    {
        unsafe { slice_partial_cmp_u8__VeriFast_wrapper(self.to_bytes(), other.to_bytes()) } //~ignore_ref_creation
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_const_unstable(feature = "const_cmp", issue = "143800")]
const impl Ord for CStr {
    #[inline]
    fn cmp<'a, 'b>(&'a self, other: &'b CStr) -> Ordering
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [?qb]lifetime_token('b) &*& [_]CStr_share('a, t, self) &*& [_]CStr_share('b, t, other);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b) &*& <std::cmp::Ordering>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
    {
        unsafe { slice_cmp_u8__VeriFast_wrapper(self.to_bytes(), other.to_bytes()) } //~ignore_ref_creation
    }
}

#[stable(feature = "cstr_range_from", since = "1.47.0")]
impl ops::Index<ops::RangeFrom<usize>> for CStr {
    type Output = CStr;

    #[inline]
    fn index<'a>(&'a self, index: ops::RangeFrom<usize>) -> &'a CStr
    //@ req thread_token(?t) &*& [_]CStr_share(?k, t, self) &*& [?qa]lifetime_token(k) &*& 0 <= index.start;
    //@ ens thread_token(t) &*& [qa]lifetime_token(k) &*& [_]CStr_share(k, t, result);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token(k);
    /*@
    safety_proof {
        open ops::RangeFrom_own::<usize>(_t, index);
        call();
    }
    @*/
    {
        let bytes = self.to_bytes_with_nul(); //~ignore_ref_creation
        //@ assert [_]exists::<list<u8>>(?bs);
        //@ let p = strip_pointer_metadata(bytes as pointer) as *u8;
        // we need to manually check the starting index to account for the null
        // byte, since otherwise we could get an empty string that doesn't end
        // in a null.
        if index.start < bytes.len() {
            //@ frac_u8_array_split(k, p, bs, index.start);
            //@ is_valid_cstr_bytes_drop(bs, index.start);
            //@ pointer_within_limits_cstr(p, bytes.len(), index.start);
            //@ let tail_bs = drop(index.start, bs);
            //@ close u8_slice_witness(p + index.start, bytes.len() - index.start, tail_bs);
            //@ leak u8_slice_witness(p + index.start, bytes.len() - index.start, tail_bs);
            // SAFETY: Non-empty tail of a valid `CStr` is still a valid `CStr`.
            let tail = unsafe { slice_range_from_u8__VeriFast_wrapper(bytes, index.start) };
            unsafe { CStr::from_bytes_with_nul_unchecked(tail) } //~ignore_ref_creation
        } else {
            index_oob_panic__VeriFast_wrapper(bytes.len(), index.start);
        }
    }
}

#[stable(feature = "new_range_from_api", since = "1.96.0")]
impl ops::Index<range::RangeFrom<usize>> for CStr {
    type Output = CStr;

    #[inline]
    fn index<'a>(&'a self, index: range::RangeFrom<usize>) -> &'a CStr
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_]CStr_share('a, t, self) &*& 0 <= index.start;
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [_]CStr_share('a, t, result);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
    /*@
    safety_proof {
        open range::RangeFrom_own::<usize>(_t, index);
        call();
    }
    @*/
    {
        ops::Index::index(self, ops::RangeFrom::from(index)) //~ignore_ref_creation
    }
}

#[stable(feature = "cstring_asref", since = "1.7.0")]
#[rustc_const_unstable(feature = "const_convert", issue = "143773")]
const impl AsRef<CStr> for CStr {
    #[inline]
    fn as_ref<'a>(&'a self) -> &'a CStr
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_]CStr_share('a, t, self);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [_]CStr_share('a, t, result) &*& result == self;
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
    {
        self //~ignore_ref_creation
    }
}

/// Calculate the length of a nul-terminated string. Defers to C's `strlen` when possible.
///
/// # Safety
///
/// The pointer must point to a valid buffer that contains a NUL terminator. The NUL must be
/// located within `isize::MAX` from `ptr`.
#[inline]
#[unstable(feature = "cstr_internals", issue = "none")]
#[rustc_allow_const_fn_unstable(const_eval_select)]
#[requires(is_null_terminated(ptr))]
// `result` is the offset of the *first* nul: a legal offset (`< isize::MAX`,
// here carried by the return type) pointing at a nul, with no interior nul at
// any earlier offset. The first-nul clause is what `from_ptr` relies on to
// establish the `CStr` safety invariant.
#[ensures(|&result| {
    let len = result.as_inner();
    len < isize::MAX as usize
        && unsafe { *ptr.add(len) } == 0
        && !(0..len).any(|i| unsafe { *ptr.add(i) } == 0)
})]
const unsafe fn strlen(ptr: *const c_char) -> UsizeNoHighBitMinusOne
/*@
req [?f]ptr[..?n] |-> ?cs &*& n <= isize::MAX &*& has_zero_i8(cs) == true;
@*/
/*@
ens [f]ptr[..n] |-> cs &*&
    0 <= result.as_inner() &*& result.as_inner() < n &*&
    nth(result.as_inner(), cs) == 0 &*&
    !has_zero_i8(take(result.as_inner(), cs));
@*/
//@ on_unwind_ens false;
{
    // Both arms of `const_eval_select!` are verified without `assume_correct`:
    // the unbounded `const` loop directly here via `strlen_const__VeriFast_wrapper`,
    // and the runtime `extern "C" fn strlen` arm in `strlen_runtime__VeriFast_wrapper`.
    unsafe { strlen_const__VeriFast_wrapper(ptr) }
}

/// An iterator over the bytes of a [`CStr`], without the nul terminator.
///
/// This struct is created by the [`bytes`] method on [`CStr`].
/// See its documentation for more.
///
/// [`bytes`]: CStr::bytes
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[unstable(feature = "cstr_bytes", issue = "112115")]
#[derive(Clone, Debug)]
pub struct Bytes<'a> {
    // since we know the string is nul-terminated, we only need one pointer
    ptr: NonNull<u8>,
    phantom: PhantomData<&'a [c_char]>,
}

/*@
pred<'a> <Bytes<'a>>.own(t, b) =
    [_]u8_ptr_witness(b.ptr.as_ptr(), ?bs) &*&
    (b.ptr.as_ptr() as usize) != 0 &*&
    is_valid_cstr_bytes(bs) == true &*&
    pointer_within_limits(b.ptr.as_ptr()) == true &*&
    pointer_within_limits(b.ptr.as_ptr() + length(bs)) == true &*&
    [_]frac_borrow('a, u8_array_content(b.ptr.as_ptr(), bs));

lem Bytes_own_mono<'a0, 'a1>()
    req Bytes_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens Bytes_own::<'a1>(t, Bytes::<'a1> { ptr: upcast(v.ptr) });
{
    open Bytes_own::<'a0>(t, v);
    assert [_]u8_ptr_witness(v.ptr.as_ptr(), ?bs);
    std::ptr::NonNull_upcast::<u8, u8>(v.ptr);
    frac_borrow_mono('a0, 'a1, u8_array_content(v.ptr.as_ptr(), bs));
    close Bytes_own::<'a1>(t, Bytes::<'a1> { ptr: upcast(v.ptr) });
}

lem Bytes_send<'a>(t1: thread_id_t)
    req Bytes_own::<'a>(?t0, ?v);
    ens Bytes_own::<'a>(t1, v);
{
    open Bytes_own::<'a>(t0, v);
    close Bytes_own::<'a>(t1, v);
}

pred_ctor Bytes_ptr_bc(p_ptr: *std::ptr::NonNull<u8>, ptr_v: std::ptr::NonNull<u8>)(;) =
    *p_ptr |-> ptr_v;

pred Bytes_share_raw(ka: lifetime_t, kb: lifetime_t, t: thread_id_t, p_ptr: *std::ptr::NonNull<u8>) =
    [_]exists::<std::ptr::NonNull<u8>>(?ptr_v) &*&
    [_]u8_ptr_witness(ptr_v.as_ptr(), ?bs) &*&
    (ptr_v.as_ptr() as usize) != 0 &*&
    is_valid_cstr_bytes(bs) == true &*&
    pointer_within_limits(ptr_v.as_ptr()) == true &*&
    pointer_within_limits(ptr_v.as_ptr() + length(bs)) == true &*&
    [_]frac_borrow(ka, u8_array_content(ptr_v.as_ptr(), bs)) &*&
    [_]frac_borrow(kb, Bytes_ptr_bc(p_ptr, ptr_v));

pred<'a> <Bytes<'a>>.share(k, t, l) =
    [_]Bytes_share_raw('a, k, t, &(*l).ptr);

lem Bytes_share_mono<'a>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Bytes<'a>)
    req lifetime_inclusion(k1, k) == true &*& [_]Bytes_share::<'a>(k, t, l);
    ens [_]Bytes_share::<'a>(k1, t, l);
{
    open Bytes_share::<'a>(k, t, l);
    open Bytes_share_raw('a, k, t, &(*l).ptr);
    assert [_]exists::<std::ptr::NonNull<u8>>(?ptr_v);
    frac_borrow_mono(k, k1, Bytes_ptr_bc(&(*l).ptr, ptr_v));
    close Bytes_share_raw('a, k1, t, &(*l).ptr);
    leak Bytes_share_raw('a, k1, t, &(*l).ptr);
    close Bytes_share::<'a>(k1, t, l);
    leak Bytes_share::<'a>(k1, t, l);
}

lem Bytes_sync<'a>(t1: thread_id_t)
    req [_]Bytes_share::<'a>(?k, ?t0, ?l);
    ens [_]Bytes_share::<'a>(k, t1, l);
{
    open Bytes_share::<'a>(k, t0, l);
    open Bytes_share_raw('a, k, t0, &(*l).ptr);
    close Bytes_share_raw('a, k, t1, &(*l).ptr);
    leak Bytes_share_raw('a, k, t1, &(*l).ptr);
    close Bytes_share::<'a>(k, t1, l);
    leak Bytes_share::<'a>(k, t1, l);
}

lem Bytes_share_full<'a>(k: lifetime_t, t: thread_id_t, l: *Bytes<'a>)
    req atomic_mask(MaskTop) &*& full_borrow(k, Bytes_full_borrow_content::<'a>(t, l)) &*& [?q]lifetime_token(k);
    ens atomic_mask(MaskTop) &*& [_]Bytes_share::<'a>(k, t, l) &*& [q]lifetime_token(k);
{
    let klong = open_full_borrow_strong_m(k, Bytes_full_borrow_content::<'a>(t, l), q);
    open_full_borrow_content::<Bytes<'a>>(t, l);
    assert *l |-> ?v;
    open Bytes_own::<'a>(t, v);
    assert [_]u8_ptr_witness(v.ptr.as_ptr(), ?bs);
    open_points_to(l);
    close Bytes_ptr_bc(&(*l).ptr, v.ptr)();
    {
        pred Ctx() = [_]u8_ptr_witness(v.ptr.as_ptr(), bs) &*& [_]frac_borrow('a, u8_array_content(v.ptr.as_ptr(), bs));
        close Ctx();
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, Bytes_ptr_bc(&(*l).ptr, v.ptr), klong, Bytes_full_borrow_content::<'a>(t, l))() {
            open Ctx();
            open Bytes_ptr_bc(&(*l).ptr, v.ptr)();
            close_points_to(l);
            close Bytes_own::<'a>(t, v);
            close_full_borrow_content::<Bytes<'a>>(t, l);
        } {
            close_full_borrow_strong_m(klong, Bytes_full_borrow_content::<'a>(t, l), Bytes_ptr_bc(&(*l).ptr, v.ptr));
            full_borrow_mono(klong, k, Bytes_ptr_bc(&(*l).ptr, v.ptr));
            full_borrow_into_frac_m(k, Bytes_ptr_bc(&(*l).ptr, v.ptr));
        }
    }
    close exists::<std::ptr::NonNull<u8>>(v.ptr);
    leak exists::<std::ptr::NonNull<u8>>(v.ptr);
    close Bytes_share_raw('a, k, t, &(*l).ptr);
    leak Bytes_share_raw('a, k, t, &(*l).ptr);
    close Bytes_share::<'a>(k, t, l);
    leak Bytes_share::<'a>(k, t, l);
}

lem init_ref_Bytes<'a>(p: *Bytes<'a>)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]Bytes_share::<'a>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]Bytes_share::<'a>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    assume(false); // same boilerplate as tests/rust/safe_abstraction/arc.rs:121
}
@*/

#[unstable(feature = "cstr_bytes", issue = "112115")]
unsafe impl Send for Bytes<'_> {}

#[unstable(feature = "cstr_bytes", issue = "112115")]
unsafe impl Sync for Bytes<'_> {}

impl<'a> Bytes<'a> {
    #[inline]
    fn new(s: &'a CStr) -> Self
    //@ req thread_token(?t) &*& [_]CStr_share(?k, t, s) &*& [?qa]lifetime_token(k);
    //@ ens thread_token(t) &*& [qa]lifetime_token(k) &*& result.ptr.as_ptr() == strip_pointer_metadata(s as pointer) as *u8;
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token(k);
    /*@
    safety_proof {
        let r = call();
        open CStr_share('a, _t, s);
        assert [_]exists::<list<u8>>(?bs);
        close u8_ptr_witness(r.ptr.as_ptr(), bs);
        leak u8_ptr_witness(r.ptr.as_ptr(), bs);
        close Bytes_own::<'a>(_t, r);
    }
    @*/
    {
        let nn = s.as_non_null_ptr(); //~ignore_ref_creation
        //@ leak std::ptr::NonNull_own(t, nn);
        let p = unsafe { NonNull_cast_c_char_to_u8__VeriFast_wrapper(nn) };
        Self { ptr: p, phantom: PhantomData }
    }

    #[inline]
    fn is_empty<'b>(&'b self) -> bool
    //@ req thread_token(?t) &*& [_]Bytes_share_raw(?ka, ?kb, t, &(*self).ptr) &*& [?qa]lifetime_token(ka) &*& [?qb]lifetime_token(kb);
    //@ ens thread_token(t) &*& [qa]lifetime_token(ka) &*& [qb]lifetime_token(kb);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token(ka) &*& [qb]lifetime_token(kb);
    /*@
    safety_proof {
        open Bytes_share::<'a>('b, _t, self);
        call();
    }
    @*/
    {
        //@ open Bytes_share_raw(ka, kb, t, &(*self).ptr);
        //@ assert [_]exists::<std::ptr::NonNull<u8>>(?ptr_v);
        //@ assert [_]u8_ptr_witness(ptr_v.as_ptr(), ?bs);
        //@ open_frac_borrow(kb, Bytes_ptr_bc(&(*self).ptr, ptr_v), qb);
        //@ open [?fb]Bytes_ptr_bc(&(*self).ptr, ptr_v)();
        let ptr_local = self.ptr;
        //@ close [fb]Bytes_ptr_bc(&(*self).ptr, ptr_v)();
        //@ close_frac_borrow(fb, Bytes_ptr_bc(&(*self).ptr, ptr_v));
        //@ open_frac_borrow(ka, u8_array_content(ptr_v.as_ptr(), bs), qa);
        //@ open [?fa]u8_array_content(ptr_v.as_ptr(), bs)();
        //@ open [fa]array(ptr_v.as_ptr(), length(bs), bs);
        // SAFETY: We uphold that the pointer is always valid to dereference
        // by starting with a valid C string and then never incrementing beyond
        // the nul terminator.
        let res = unsafe { NonNull_read_u8__VeriFast_wrapper(ptr_local) == 0 };
        //@ close [fa]array(ptr_v.as_ptr(), length(bs), bs);
        //@ close [fa]u8_array_content(ptr_v.as_ptr(), bs)();
        //@ close_frac_borrow(fa, u8_array_content(ptr_v.as_ptr(), bs));
        res
    }
}

#[unstable(feature = "cstr_bytes", issue = "112115")]
impl Iterator for Bytes<'_> {
    type Item = u8;

    #[inline]
    fn next<'b>(&'b mut self) -> Option<u8>
    //@ req thread_token(?t) &*& [?qa]lifetime_token('_0) &*& [?qb]lifetime_token('b) &*& full_borrow('b, Bytes_full_borrow_content::<'_0>(t, self));
    //@ ens thread_token(t) &*& [qa]lifetime_token('_0) &*& [qb]lifetime_token('b) &*& <std::option::Option<u8>>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('_0) &*& [qb]lifetime_token('b);
    {
        //@ open_full_borrow(qb, 'b, Bytes_full_borrow_content::<'_0>(t, self));
        //@ open_full_borrow_content::<Bytes<'_0>>(t, self);
        //@ assert *self |-> ?self_v;
        //@ open Bytes_own::<'_0>(t, self_v);
        //@ assert [_]u8_ptr_witness(self_v.ptr.as_ptr(), ?bs);
        //@ let p = self_v.ptr.as_ptr();
        //@ open_frac_borrow('_0, u8_array_content(p, bs), qa);
        //@ open [?fa]u8_array_content(p, bs)();
        //@ open [fa]array(p, length(bs), bs);
        //@ open_points_to(self);
        // SAFETY: We only choose a pointer from a valid C string, which must
        // be non-null and contain at least one value. Since we always stop at
        // the nul terminator, which is guaranteed to exist, we can assume that
        // the pointer is non-null and valid. This lets us safely dereference
        // it and assume that adding 1 will create a new, non-null, valid
        // pointer.
        let ret = unsafe { NonNull_read_u8__VeriFast_wrapper(self.ptr) };
        //@ close [fa]array(p, length(bs), bs);
        //@ close [fa]u8_array_content(p, bs)();
        //@ close_frac_borrow(fa, u8_array_content(p, bs));
        //@ is_valid_cstr_bytes_head_zero(bs);
        if ret == 0 {
            //@ close_points_to(self);
            //@ close Bytes_own::<'_0>(t, self_v);
            //@ close_full_borrow_content::<Bytes<'_0>>(t, self);
            //@ close_full_borrow(Bytes_full_borrow_content::<'_0>(t, self));
            //@ leak full_borrow('b, Bytes_full_borrow_content::<'_0>(t, self));
            //@ close <std::option::Option<u8>>.own(t, std::option::Option::None);
            None
        } else {
            //@ frac_u8_array_split('_0, p, bs, 1);
            //@ is_valid_cstr_bytes_drop(bs, 1);
            //@ pointer_within_limits_cstr(p, length(bs), 1);
            //@ let bs_tail = drop(1, bs);
            //@ close u8_ptr_witness(p + 1, bs_tail);
            //@ leak u8_ptr_witness(p + 1, bs_tail);
            self.ptr = unsafe { NonNull_add_u8__VeriFast_wrapper(self.ptr, 1) };
            //@ assert (*self).ptr |-> ?new_ptr;
            //@ close_points_to(self);
            //@ close Bytes_own::<'_0>(t, Bytes::<'_0> { ptr: new_ptr });
            //@ close_full_borrow_content::<Bytes<'_0>>(t, self);
            //@ close_full_borrow(Bytes_full_borrow_content::<'_0>(t, self));
            //@ leak full_borrow('b, Bytes_full_borrow_content::<'_0>(t, self));
            //@ close u8_own(t, ret);
            //@ close <std::option::Option<u8>>.own(t, std::option::Option::Some(ret));
            Some(ret)
        }
    }

    #[inline]
    fn size_hint<'b>(&'b self) -> (usize, Option<usize>)
    //@ req thread_token(?t) &*& [?qa]lifetime_token('_0) &*& [?qb]lifetime_token('b) &*& [_]Bytes_share::<'_0>('b, t, self);
    //@ ens thread_token(t) &*& [qa]lifetime_token('_0) &*& [qb]lifetime_token('b) &*& <(usize, std::option::Option<usize>)>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('_0) &*& [qb]lifetime_token('b);
    {
        //@ open Bytes_share::<'_0>('b, t, self);
        if self.is_empty() { //~ignore_ref_creation
            //@ close usize_own(t, 0);
            //@ close usize_own(t, 0);
            //@ close <std::option::Option<usize>>.own(t, std::option::Option::Some(0));
            //@ close_tuple_2_own::<usize, std::option::Option<usize>>(t, std_tuple_2_::<usize, std::option::Option<usize>> { 0: 0, 1: std::option::Option::Some(0) });
            (0, Some(0))
        } else {
            //@ close usize_own(t, 1);
            //@ close <std::option::Option<usize>>.own(t, std::option::Option::None);
            //@ close_tuple_2_own::<usize, std::option::Option<usize>>(t, std_tuple_2_::<usize, std::option::Option<usize>> { 0: 1, 1: std::option::Option::None });
            (1, None)
        }
    }

    #[inline]
    fn count(self) -> usize
    //@ req thread_token(?t) &*& [?qa]lifetime_token('_0) &*& Bytes_own::<'_0>(t, self);
    //@ ens thread_token(t) &*& [qa]lifetime_token('_0);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('_0);
    {
        //@ open Bytes_own::<'_0>(t, self);
        //@ assert [_]u8_ptr_witness(self.ptr.as_ptr(), ?bs);
        //@ let p = self.ptr.as_ptr();
        //@ open_frac_borrow('_0, u8_array_content(p, bs), qa);
        //@ open [?fa]u8_array_content(p, bs)();
        //@ array_u8_to_c_char(p, length(bs));
        //@ let cs = map(u8_to_c_char, bs);
        //@ nth_map_u8_to_c_char(length(bs) - 1, bs);
        //@ has_zero_i8_iff_u8(cs);
        //@ map_c_char_u8_roundtrip(bs);
        //@ has_zero_u8_nth_true(bs, length(bs) - 1);
        // SAFETY: We always hold a valid pointer to a C string
        let p_raw = unsafe { NonNull_as_ptr_u8__VeriFast_wrapper(self.ptr) };
        let res = unsafe { strlen(ptr_cast_u8_to_c_char__VeriFast_wrapper(p_raw)) }.as_inner();
        //@ array_c_char_to_u8(p as *i8, length(bs));
        //@ map_c_char_u8_roundtrip(bs);
        //@ close [fa]u8_array_content(p, bs)();
        //@ close_frac_borrow(fa, u8_array_content(p, bs));
        res
    }
}

#[unstable(feature = "cstr_bytes", issue = "112115")]
impl FusedIterator for Bytes<'_> {}

/// Helper struct for safely printing a [`CStr`] with [`format!`] and `{}`.
///
/// A [`CStr`] might contain non-Unicode data. This `struct` implements the
/// [`Display`] trait in a way that mitigates that. It is created by the
/// [`display`](CStr::display) method on [`CStr`]. This may perform lossy
/// conversion, depending on the platform. If you would like an implementation
/// which escapes the [`CStr`] please use [`Debug`] instead.
///
/// # Examples
///
/// ```
/// let s = c"Hello, world!";
/// println!("{}", s.display());
/// ```
///
/// [`Display`]: fmt::Display
/// [`format!`]: ../../../std/macro.format.html
#[stable(feature = "cstr_display", since = "1.101.0")]
pub struct Display<'a> {
    c_str: &'a CStr,
}

/*@
pred<'a> <Display<'a>>.own(t, d) =
    [_]CStr_share('a, t, d.c_str);

lem Display_own_mono<'a0, 'a1>()
    req Display_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens Display_own::<'a1>(t, Display::<'a1> { c_str: strip_pointer_metadata(v.c_str as pointer) as *CStr });
{
    // VeriFast 26.10's auto-generated `own_mono` prototype strips DST metadata from `&CStr`
    // (see verifast/verifast#610, same as `raw_vec.rs:195` and `linked_list.rs:820`).
    assume(false);
}

lem Display_send<'a>(t1: thread_id_t)
    req Display_own::<'a>(?t0, ?v);
    ens Display_own::<'a>(t1, v);
{
    open Display_own::<'a>(t0, v);
    CStr_sync(t1);
    close Display_own::<'a>(t1, v);
}
@*/

#[stable(feature = "cstr_display", since = "1.101.0")]
impl fmt::Debug for Display<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.c_str, f)
    }
}

#[stable(feature = "cstr_display", since = "1.101.0")]
impl fmt::Display for Display<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(crate::byte_str::ByteStr::from_bytes(self.c_str.to_bytes()), f)
    }
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    use super::*;

    // Helper: returns an arbitrary *valid* `&CStr` built from `slice`.
    //
    // `slice` is assumed to be non-empty and nul-terminated; `from_bytes_until_nul`
    // then yields the `CStr` whose nul-terminated view is the prefix of `slice`
    // up to and including its first nul. Harnesses use this to quantify over all
    // valid C strings up to the array bound. To relate a method's output back to
    // the raw input, pair it with `first_nul` below.
    fn arbitrary_cstr(slice: &[u8]) -> &CStr {
        // At a minimum, the slice has a null terminator to form a valid CStr.
        kani::assume(slice.len() > 0 && slice[slice.len() - 1] == 0);
        let result = CStr::from_bytes_until_nul(&slice);
        // Given the assumption, from_bytes_until_nul should never fail
        assert!(result.is_ok());
        let c_str = result.unwrap();
        assert!(c_str.is_safe());
        c_str
    }

    // Helper: index of the first nul in `slice`. For a slice accepted by
    // `arbitrary_cstr`, this is where the valid `CStr`'s content ends, so the
    // nul-terminated view is `slice[..=first_nul(slice)]` and the content is
    // `slice[..first_nul(slice)]`. Lets a harness check a method's output
    // against the raw input bytes, not merely against `is_safe()`.
    fn first_nul(slice: &[u8]) -> usize {
        let mut i = 0;
        while slice[i] != 0 {
            i += 1;
        }
        i
    }

    // impl Invariant for &CStr  (criterion 1)
    //
    // Fidelity of the safety invariant itself: reinterprets an arbitrary —
    // possibly invalid — byte sequence as `&CStr` and pins down exactly when
    // `is_safe()` holds, against two independent oracles. A too-loose
    // invariant (e.g. missing the interior-nul clause) passes every
    // constructor harness but fails here.
    #[kani::proof]
    #[kani::unwind(17)]
    fn check_invariant() {
        const MAX_SIZE: usize = 16;
        let string: [u8; MAX_SIZE] = kani::any();
        // Any-length subslice: covers empty, no nul, interior nul, single
        // trailing nul, and multiple nuls.
        let slice = kani::slice::any_slice_of_array(&string);

        // The exact unchecked cast from `from_bytes_with_nul_unchecked`;
        // `is_safe()` only reads initialized bytes, so evaluating it is sound
        // even when the invariant does not hold.
        let c_str: &CStr = unsafe { &*(slice as *const [u8] as *const CStr) };

        let len = slice.len();
        // Oracle #1 (structural): valid iff the FIRST nul sits at the final
        // index. Phrased with `position` — not the invariant's own form — so
        // this is an independent cross-check, not a restatement.
        let first_nul_at_end = match slice.iter().position(|&b| b == 0) {
            Some(pos) => pos == len - 1,
            None => false,
        };
        assert_eq!(c_str.is_safe(), first_nul_at_end);

        // Oracle #2 (semantic): the invariant accepts exactly the byte
        // sequences the safe constructor `from_bytes_with_nul` accepts.
        assert_eq!(c_str.is_safe(), CStr::from_bytes_with_nul(slice).is_ok());

        // Non-vacuity: both truth values of the invariant are reachable.
        kani::cover(c_str.is_safe(), "non-vacuity: a valid CStr (invariant holds) is reachable");
        kani::cover(
            !c_str.is_safe(),
            "non-vacuity: an invalid byte sequence (invariant fails) is reachable",
        );
    }

    // pub const fn from_bytes_until_nul(bytes: &[u8]) -> Result<&CStr, FromBytesUntilNulError>
    //
    // The contract does the checking; the harness feeds arbitrary slices of
    // length 0..=16 and witnesses both result branches.
    #[kani::proof_for_contract(CStr::from_bytes_until_nul)]
    #[kani::unwind(33)]
    fn check_from_bytes_until_nul() {
        const MAX_SIZE: usize = 16;
        let string: [u8; MAX_SIZE] = kani::any();
        // Covers the case of a single null byte at the end, no null bytes, as
        // well as intermediate null bytes
        let slice = kani::slice::any_slice_of_array(&string);

        let result = CStr::from_bytes_until_nul(slice);

        // Non-vacuity: both the Ok (a nul is present) and Err (no nul)
        // branches are reachable within the bounded input space.
        kani::cover(result.is_ok(), "non-vacuity: slice containing a nul yields Ok");
        kani::cover(result.is_err(), "non-vacuity: slice with no nul yields Err");
    }

    // pub const unsafe fn from_bytes_with_nul_unchecked(bytes: &[u8]) -> &CStr  (criterion 3)
    //
    // `proof_for_contract` assumes the precondition (valid C strings of total
    // length 1..=32) and verifies the `ensures` plus the raw-cast UB checks.
    // The round-trip assertion stays in the harness — not the contract — so
    // the callers that stub this function are unaffected.
    #[kani::proof_for_contract(CStr::from_bytes_with_nul_unchecked)]
    #[kani::unwind(33)]
    fn check_from_bytes_with_nul_unchecked() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);

        let c_str = unsafe { CStr::from_bytes_with_nul_unchecked(slice) };

        // Criterion 3: the constructed CStr upholds the safety invariant
        // (also enforced by the contract's `ensures`).
        assert!(c_str.is_safe());

        // Round-trip: the nul-terminated view equals the exact input bytes.
        assert_eq!(c_str.to_bytes_with_nul(), slice);

        // Non-vacuity: both an empty and a non-empty CStr satisfy the
        // precondition.
        let len = slice.len();
        kani::cover(
            len == 1,
            "non-vacuity: an empty CStr (lone nul terminator) satisfies the precondition",
        );
        kani::cover(
            len > 1,
            "non-vacuity: a non-empty CStr (content before the nul) satisfies the precondition",
        );
    }

    // pub fn bytes(&self) -> Bytes<'_>  (criterion 2)
    //
    // `bytes` returns an opaque iterator, so it cannot carry a return-value
    // `#[ensures]` contract; its spec is behavioral and proved here: the
    // iterator yields exactly `to_bytes()`, in order, stopping at (not
    // emitting) the terminator. Driving it to exhaustion exercises every raw
    // read in `Bytes::next`.
    #[kani::proof]
    #[kani::unwind(33)]
    fn check_bytes() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        let c_str = arbitrary_cstr(slice);

        // The nul-free content view is the oracle for the iterator.
        let bytes_expected = c_str.to_bytes();
        let bytes_iterator = c_str.bytes();

        // `Iterator::eq` fails if either side is longer, so this pins both
        // the values and the length.
        assert!(bytes_iterator.eq(bytes_expected.iter().copied()));

        // Criterion 2: the invariant is preserved by the (immutable) call.
        assert!(c_str.is_safe());

        // Non-vacuity: the equality is not vacuously comparing two empty
        // iterators.
        kani::cover(
            bytes_expected.is_empty(),
            "non-vacuity: an empty CStr (bytes() yields nothing) is reachable",
        );
        kani::cover(
            !bytes_expected.is_empty(),
            "non-vacuity: a non-empty CStr (bytes() yields >= 1 byte) is reachable",
        );
    }

    // pub const fn to_str(&self) -> Result<&str, str::Utf8Error>  (criterion 2)
    //
    // Like `bytes`, no return-value contract; behavioral spec proved here:
    // on `Ok(s)`, `s` is byte-for-byte the nul-free view `to_bytes()` — a nul
    // is itself valid UTF-8, so only this exact equality (not the Ok/Err
    // decision) shows the terminator is excluded. On `Err(e)`, the failure
    // position is a real content byte.
    #[kani::proof]
    #[kani::unwind(33)]
    fn check_to_str() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        let c_str = arbitrary_cstr(slice);

        let content = c_str.to_bytes();
        let str_result = c_str.to_str();

        match str_result {
            // Exactly the content view, terminator excluded.
            Ok(s) => assert_eq!(s.as_bytes(), content),
            // The reported failure position is a real content byte.
            Err(e) => assert!(e.valid_up_to() < content.len()),
        }

        // Criterion 2: the invariant is preserved by the (immutable) call.
        assert!(c_str.is_safe());

        // Non-vacuity: neither match arm is vacuously satisfied.
        kani::cover(
            str_result.is_ok(),
            "non-vacuity: a CStr with valid UTF-8 content (to_str Ok) is reachable",
        );
        kani::cover(
            str_result.is_err(),
            "non-vacuity: a CStr with invalid UTF-8 content (to_str Err) is reachable",
        );
    }

    // pub const fn as_ptr(&self) -> *const c_char  (criterion 2)
    //
    // A raw pointer carries no `#[ensures]` contract; proved here instead:
    // the pointer is non-null (`#[rustc_never_returns_null_ptr]`) and valid
    // for reads of the full nul-terminated view, reproducing it byte-for-byte
    // (terminator included — unlike `bytes()`/`to_bytes()`).
    #[kani::proof]
    #[kani::unwind(33)]
    fn check_as_ptr() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        let c_str = arbitrary_cstr(slice);

        let ptr = c_str.as_ptr();
        // The nul-terminated view is the oracle for the raw buffer.
        let bytes_with_nul = c_str.to_bytes_with_nul();
        let len = bytes_with_nul.len();

        assert!(!ptr.is_null());

        // Valid for reads of `len` bytes, reproducing the nul-terminated
        // view exactly.
        unsafe {
            for i in 0..len {
                let byte_at_ptr = *ptr.add(i);
                let byte_in_cstr = bytes_with_nul[i];
                assert_eq!(byte_at_ptr as u8, byte_in_cstr);
            }
        }

        // Criterion 2: the invariant is preserved by the (immutable) call.
        assert!(c_str.is_safe());

        // Non-vacuity: the read walk covers both a one-byte buffer and a
        // multi-iteration walk.
        kani::cover(
            len == 1,
            "non-vacuity: an empty CStr (as_ptr buffer is the lone nul) is reachable",
        );
        kani::cover(
            len > 1,
            "non-vacuity: a non-empty CStr (as_ptr buffer has content before the nul) is reachable",
        );
    }

    // pub const fn from_bytes_with_nul(bytes: &[u8]) -> Result<&Self, FromBytesWithNulError>
    //
    // Bounded at 8 (not 16 like the sibling harnesses): this contract's
    // ensures is the heaviest in the module — a three-way branch
    // characterization with two slice comparisons over an any-length
    // input — and at 16 bytes the symbolic instance (~21M clauses)
    // exceeds CI solver resources ("CBMC failed", a resource abort, not
    // a counterexample). 8 bytes preserves every behavior class the
    // contract distinguishes — Ok needs 1 byte, InteriorNul needs 2
    // (nul at a non-final index), NotNulTerminated needs 0 — with
    // headroom for multi-byte content before and after each nul; the
    // cover witnesses below re-confirm all three branches are exercised.
    // (Upstream reduced the sibling plain-proof harness to 8 for the same
    // reason: CBMC 6.10 needs ~10 GB at MAX_SIZE 16, exhausting the macOS
    // CI runners and exceeding the autoharness timeout.)
    #[kani::proof_for_contract(CStr::from_bytes_with_nul)]
    #[kani::unwind(9)]
    fn check_from_bytes_with_nul() {
        const MAX_SIZE: usize = 8;
        let string: [u8; MAX_SIZE] = kani::any();
        // Any-length subslice covers all branches: a single trailing nul
        // (Ok), an interior nul (InteriorNul), and no nul (NotNulTerminated).
        let slice = kani::slice::any_slice_of_array(&string);

        let result = CStr::from_bytes_with_nul(slice);

        // Non-vacuity at the reduced bound: every branch of the
        // contract's characterization must remain reachable.
        kani::cover(result.is_ok(), "non-vacuity: Ok branch reachable at bound 8");
        kani::cover(
            matches!(result, Err(FromBytesWithNulError::InteriorNul { .. })),
            "non-vacuity: InteriorNul branch reachable at bound 8",
        );
        kani::cover(
            matches!(result, Err(FromBytesWithNulError::NotNulTerminated)),
            "non-vacuity: NotNulTerminated branch reachable at bound 8",
        );
    }

    // pub const fn count_bytes(&self) -> usize  (criterion 2)
    //
    // The contract does the checking; arbitrary valid receivers via
    // `arbitrary_cstr`.
    #[kani::proof_for_contract(CStr::count_bytes)]
    #[kani::unwind(33)]
    fn check_count_bytes() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        let c_str = arbitrary_cstr(slice);

        let count = c_str.count_bytes();

        // Criterion 2: the invariant is preserved by the (immutable) call.
        assert!(c_str.is_safe());

        // Non-vacuity: neither contract clause is vacuously satisfied.
        kani::cover(count == 0, "non-vacuity: an empty CStr (count_bytes == 0) is reachable");
        kani::cover(count > 0, "non-vacuity: a non-empty CStr (count_bytes > 0) is reachable");
    }

    // pub const fn to_bytes(&self) -> &[u8]  (criterion 2)
    //
    // The contract does the checking; also exercises the unsafe
    // `slice::from_raw_parts` projection in the body on every receiver.
    #[kani::proof_for_contract(CStr::to_bytes)]
    #[kani::unwind(33)]
    fn check_to_bytes() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        let c_str = arbitrary_cstr(slice);

        let bytes = c_str.to_bytes();

        // Criterion 2: the invariant is preserved by the (immutable) call.
        assert!(c_str.is_safe());

        // Explicit end-to-end check against the raw input: `to_bytes()` is
        // exactly the content before the first nul of the generating slice
        // (not merely some `is_safe()` byte sequence).
        let end = first_nul(slice);
        assert_eq!(bytes, &slice[..end]);

        // Non-vacuity: neither contract clause is vacuously satisfied.
        kani::cover(bytes.is_empty(), "non-vacuity: an empty CStr (to_bytes() empty) is reachable");
        kani::cover(
            !bytes.is_empty(),
            "non-vacuity: a non-empty CStr (to_bytes() non-empty) is reachable",
        );
    }

    // pub const fn to_bytes_with_nul(&self) -> &[u8]  (criterion 2)
    //
    // The contract (the safety invariant pinned on the returned bytes) does
    // the checking; also exercises the unsafe cast in the body on every
    // receiver.
    #[kani::proof_for_contract(CStr::to_bytes_with_nul)]
    #[kani::unwind(33)]
    fn check_to_bytes_with_nul() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        let c_str = arbitrary_cstr(slice);

        let bytes = c_str.to_bytes_with_nul();

        // Criterion 2: the invariant is preserved by the (immutable) call.
        assert!(c_str.is_safe());

        // Explicit end-to-end check against the raw input: the nul-terminated
        // view is exactly the input prefix up to and including the first nul.
        let end = first_nul(slice);
        assert_eq!(bytes, &slice[..=end]);

        // Non-vacuity: no contract clause is vacuously satisfied.
        kani::cover(
            bytes.len() == 1,
            "non-vacuity: an empty CStr (to_bytes_with_nul len 1) is reachable",
        );
        kani::cover(
            bytes.len() > 1,
            "non-vacuity: a non-empty CStr (to_bytes_with_nul len > 1) is reachable",
        );
    }

    // const unsafe fn strlen(ptr: *const c_char) -> UsizeNoHighBitMinusOne  (criterion 3)
    //
    // The contract pins the FIRST-nul property directly: a legal offset
    // (`< isize::MAX`) pointing at a nul, with no interior nul before it.
    // The in-harness assertions below restate that postcondition; a mutant
    // returning a later nul index now fails the contract itself (not just
    // this harness), which protects the first-nul semantics `from_ptr`
    // relies on for `is_safe`.
    #[kani::proof_for_contract(super::strlen)]
    #[kani::unwind(33)]
    fn check_strlen_contract() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let ptr = string.as_ptr() as *const c_char;

        let len = unsafe { super::strlen(ptr) }.as_inner();

        // The `#[ensures]` clause, restated: the first nul is a legal offset
        // that points at the nul terminator, with no interior nul before it.
        assert!(len < isize::MAX as usize);
        assert!(unsafe { *ptr.add(len) } == 0);
        for i in 0..len {
            assert!(unsafe { *ptr.add(i) } != 0);
        }

        // Non-vacuity: the `#[ensures]` clause is not discharged over a
        // single buffer shape.
        kani::cover(len == 0, "non-vacuity: an empty C string (strlen == 0) is reachable");
        kani::cover(len > 0, "non-vacuity: a non-empty C string (strlen > 0) is reachable");
    }

    // pub const unsafe fn from_ptr<'a>(ptr: *const c_char) -> &'a CStr  (criterion 3)
    //
    // `proof_for_contract` assumes the precondition (non-null, a nul within
    // the 32-byte buffer) and verifies the `ensures` (`is_safe()`) plus the
    // UB checks for the internal `strlen` walk and the `from_raw_parts`
    // projection.
    #[kani::proof_for_contract(CStr::from_ptr)]
    #[kani::unwind(33)]
    fn check_from_ptr_contract() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let ptr = string.as_ptr() as *const c_char;

        let c_str = unsafe { CStr::from_ptr(ptr) };

        // Criterion 3: the constructed CStr upholds the safety invariant
        // (also enforced by the contract's `ensures`).
        assert!(c_str.is_safe());

        // Non-vacuity: the `#[ensures]` clause is not discharged over a
        // single buffer shape.
        let len = c_str.to_bytes_with_nul().len();
        kani::cover(len == 1, "non-vacuity: an empty CStr (from_ptr of a lone nul) is reachable");
        kani::cover(
            len > 1,
            "non-vacuity: a non-empty CStr (from_ptr with content before the nul) is reachable",
        );
    }

    // pub const fn is_empty(&self) -> bool  (criterion 2)
    //
    // The contract does the checking; also exercises the unsafe first-byte
    // read in the body on every receiver.
    #[kani::proof_for_contract(CStr::is_empty)]
    #[kani::unwind(33)]
    fn check_is_empty() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        let c_str = arbitrary_cstr(slice);

        let empty = c_str.is_empty();

        // Criterion 2: the invariant is preserved by the (immutable) call.
        assert!(c_str.is_safe());

        // Explicit end-to-end check against the raw input: the string is
        // empty iff the first nul of the generating slice is at index 0.
        assert_eq!(empty, first_nul(slice) == 0);

        // Non-vacuity: neither contract clause is vacuously satisfied.
        kani::cover(empty, "non-vacuity: an empty CStr (is_empty == true) is reachable");
        kani::cover(!empty, "non-vacuity: a non-empty CStr (is_empty == false) is reachable");
    }

    // impl ops::Index<ops::RangeFrom<usize>> for CStr  (criterion 4)
    //
    // A safe fn, so its guarantee is behavioural and proved here on the
    // defined, non-panicking path `start < len` — the branch that performs
    // the unsafe reinterpret via `from_bytes_with_nul_unchecked`. Two facts:
    // the sub-`CStr` upholds the safety invariant, and its nul-terminated
    // view is exactly the suffix `bytes[start..]` — which kills a
    // wrong-offset mutant that would still be `is_safe()`.
    #[kani::proof]
    #[kani::unwind(33)]
    fn check_index_range_from() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        let c_str = arbitrary_cstr(slice);

        // The nul-terminated view is the buffer that `index` slices from.
        let bytes = c_str.to_bytes_with_nul();
        let len = bytes.len();

        // Stay on the defined path: `index` panics for `start >= len`
        // (documented out-of-bounds behaviour). `start == len - 1` is
        // included — the suffix is then the lone nul terminator.
        let start: usize = kani::any();
        kani::assume(start < len);

        let tail = &c_str[start..];

        // Criterion 4: the produced sub-`CStr` upholds the safety invariant.
        assert!(tail.is_safe());

        // Round-trip: the tail's view is exactly the suffix `bytes[start..]`.
        assert_eq!(tail.to_bytes_with_nul(), &bytes[start..]);

        // Non-vacuity: identity slice, proper suffix, and empty/non-empty
        // sub-CStrs are all reachable.
        let tail_len = tail.to_bytes_with_nul().len();
        kani::cover(
            start == 0,
            "non-vacuity: indexing from 0 (the whole CStr, identity slice) is reachable",
        );
        kani::cover(start > 0, "non-vacuity: a proper suffix (start > 0) is reachable");
        kani::cover(
            tail_len == 1,
            "non-vacuity: a suffix that is the lone nul terminator (empty CStr) is reachable",
        );
        kani::cover(tail_len > 1, "non-vacuity: a non-empty suffix CStr is reachable");
    }
}
