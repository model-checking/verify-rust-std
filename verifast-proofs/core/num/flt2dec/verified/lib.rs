// verifast_options{skip_specless_fns ignore_unwind_paths}

// Crate root for VeriFast on core::num::imp::flt2dec (verify-rust-std Challenge 28). The files under num/imp/ are
// copies of verify-rust-std main 5963c85a, library/core/src/num/imp/. The `crate::` paths they use are re-exported
// from core below.

#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![allow(unused_imports)]
#![allow(unused_features)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![feature(f16)]
#![feature(cfg_target_has_reliable_f16_f128)]
#![feature(core_intrinsics)]
#![feature(ergonomic_clones)]
#![feature(float_masks)]
#![stable(feature = "rust1", since = "1.0.0")]

mod mem { pub use core::mem::*; }
mod cmp { pub use core::cmp::*; }
mod iter { pub use core::iter::*; }
mod ops { pub use core::ops::*; }
mod fmt { pub use core::fmt::*; }
mod clone { pub use core::clone::*; }
mod option { pub use core::option::*; }
mod result { pub use core::result::*; }
mod f64 { pub use core::f64::*; }

mod num {
    pub use core::num::FpCategory;
    pub mod imp {
        pub mod bignum;
        pub mod diy_float;
        pub mod flt2dec;
        pub mod fmt;
        mod traits;
        pub use self::traits::{Float, FloatExt, Int};
    }
}

//@ use std::mem::{MaybeUninit, MaybeUninit_is_init};
//@ use num::imp::fmt::{Part, Part_own};

/*@

// Owning a shared reference is sharing its pointee: by definition.
lem ref_own_share<'a, T: ?Sized>(t: thread_id_t, l: &'a T)
    req <&'a T>.own(t, l);
    ens [_](<T>.share('a, t, l));
{
    open Shared_ref_own::<'a, T>()(t, l);
}

// And the other way round.
lem share_ref_own<'a, T: ?Sized>(t: thread_id_t, l: &'a T)
    req [_](<T>.share('a, t, l));
    ens <&'a T>.own(t, l);
{
    close Shared_ref_own::<'a, T>()(t, l);
}

// A prefix of a valid slice is valid.
lem slice_ptr_valid_prefix<T>(p: *T, n: usize, m: usize)
    req slice_ptr_valid::<T>(p, n) == true &*& 0 <= m &*& m <= n;
    ens slice_ptr_valid::<T>(p, m) == true;
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    mul_mono_l(m, n, std::mem::size_of::<T>());
    mul_mono_l(0, m, std::mem::size_of::<T>());
}

// The same for a slice of MaybeUninit<T>, whose elements have the layout of T.
lem slice_ptr_valid_init<T>(p: *T, n: usize, m: usize)
    req slice_ptr_valid::<MaybeUninit<T>>(p as *MaybeUninit<T>, n) == true &*& 0 <= m &*& m <= n;
    ens slice_ptr_valid::<T>(p, m) == true;
{
    slice_ptr_valid_prefix::<MaybeUninit<T>>(p as *MaybeUninit<T>, n, m);
    std::mem::size_of_MaybeUninit::<T>();
    std::mem::align_of_MaybeUninit::<T>();
}

// Any part of a valid byte slice is valid.
lem bytes_valid_sub(p: *u8, n: usize, a: usize, m: usize)
    req slice_ptr_valid::<u8>(p, n) == true &*& 0 <= a &*& 0 <= m &*& a + m <= n;
    ens slice_ptr_valid::<u8>(p + a, m) == true;
{
    div_rem((p + a) as usize, 1);
    if n == 0 { assert a == 0; }
}

// The bytes of a shared, nonempty array are within limits.
lem shared_bytes_limits(k: lifetime_t, t: thread_id_t, p: *u8, n: usize)
    nonghost_callers_only
    req [_]array_share::<u8>(k, t, p, n) &*& [?q]lifetime_token(k) &*& 0 < n;
    ens [_]array_share::<u8>(k, t, p, n) &*& [q]lifetime_token(k) &*&
        p as usize != 0 &*& pointer_within_limits(p) == true &*& pointer_within_limits(p + n) == true;
{
    open array_share::<u8>(k, t, p, n);
    open u8_share(k, t, p);
    let f = open_frac_borrow(k, u8_full_borrow_content(t, p), q);
    open [f]u8_full_borrow_content(t, p)();
    points_to_limits(p);
    close [f]u8_full_borrow_content(t, p)();
    close_frac_borrow(f, u8_full_borrow_content(t, p));
    if n != 1 { shared_bytes_limits(k, t, p + 1, n - 1); }
    close array_share::<u8>(k, t, p, n);
    leak array_share::<u8>(k, t, p, n);
}

// Read access to all bytes of a shared slice, while its lifetime is kept alive: range indexing asks for it (G338).
// Every byte has its own borrow, which gives its own fraction. A smaller fraction f of all of them is handed out, and bytes_lent keeps the rest.
pred bytes_lent(k: lifetime_t, t: thread_id_t, p: *u8, n: i32, vs: list<u8>, f: real, q: real) =
    match vs {
        nil => n == 0 &*& [q]lifetime_token(k),
        cons(v, vs0) =>
            close_frac_borrow_token(?f1, u8_full_borrow_content(t, p), q/2, k) &*& f < f1 &*& [f1 - f](*p |-> v) &*&
            bytes_lent(k, t, p + 1, n - 1, vs0, ?f2, q/2) &*& f < f2 &*& [f2 - f](p + 1)[..n - 1] |-> vs0
    };

lem byte_fraction_pos(p: *u8)
    req [?f](*p |-> ?v);
    ens [f](*p |-> v) &*& 0 < f;
{}

lem lend_bytes(k: lifetime_t, t: thread_id_t, p: *u8, n: usize, q: real)
    nonghost_callers_only
    req [_]array_share::<u8>(k, t, p, n) &*& [q]lifetime_token(k) &*& 0 <= n &*& pointer_within_limits(p) == true;
    ens [_]array_share::<u8>(k, t, p, n) &*& [?f]p[..n] |-> ?vs &*& 0 < f &*& bytes_lent(k, t, p, n, vs, f, q);
{
    if n == 0 {
        close array::<u8>(p, 0, nil);
        close bytes_lent(k, t, p, 0, nil, 1, q);
    } else {
        open array_share::<u8>(k, t, p, n);
        open u8_share(k, t, p);
        let f1 = open_frac_borrow(k, u8_full_borrow_content(t, p), q/2);
        open [f1]u8_full_borrow_content(t, p)();
        byte_fraction_pos(p);
        points_to_limits(p);
        assert [f1](*p |-> ?v);
        lend_bytes(k, t, p + 1, n - 1, q/2);
        assert [?f2](p + 1)[..n - 1] |-> ?vs0 &*& bytes_lent(k, t, p + 1, n - 1, vs0, f2, q/2);
        let f = if f1 < f2 { f1/2 } else { f2/2 };
        close [f]array::<u8>(p, n, cons(v, vs0));
        close bytes_lent(k, t, p, n, cons(v, vs0), f, q);
        close array_share::<u8>(k, t, p, n);
        leak array_share::<u8>(k, t, p, n);
    }
}

// `buf.is_empty()` (G338): the evidence that buf is alive is its share for k and a part of k's token, lent for the call, and given
// back after it. After a panic in the `assert!` around the call, the caller's state holds the evidence.
lem lend_shared_alive(k: lifetime_t, t: thread_id_t, s: *[u8], q: real)
    req [_]array_share::<u8>(k, t, s as *u8, s.len()) &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true &*& [q]lifetime_token(k) &*& 0 < q;
    ens std::slice::slice_alive::<u8>(s as *u8, s.len(), std::slice::SliceShared(k, t, q));
{
    assert [?f]array_share::<u8>(k, t, s as *u8, s.len());
    close [f]slice_share::<u8>()(k, t, s);
    leak [f]slice_share::<u8>()(k, t, s);
    close std::slice::slice_alive::<u8>(s as *u8, s.len(), std::slice::SliceShared(k, t, q));
}

lem return_shared_alive(k: lifetime_t, t: thread_id_t, s: *[u8], q: real)
    req std::slice::slice_alive::<u8>(s as *u8, s.len(), std::slice::SliceShared(k, t, q));
    ens [q]lifetime_token(k) &*& [_]array_share::<u8>(k, t, s as *u8, s.len());
{
    open std::slice::slice_alive::<u8>(s as *u8, s.len(), _);
    assert [_]slice_share::<u8>()(k, t, ?l);
    open [?g]slice_share::<u8>()(k, t, l);
}

// Before `&s[..i]` or `&s[i..]`: the index asks for the read permission as whole_slice, on the element pointer and length (G338).
lem show_whole_slice<T>(p: *T, n: usize)
    req [?f]p[..n] |-> ?vs;
    ens std::slice::whole_slice::<T>(p, n, std::slice::ReadPart(f, vs));
{
    match vs { nil => {} cons(v0, vs0) => {} }
    if n <= 0 { open [f]array::<T>(p, n, vs); }
    close [f]std::slice::elems_or_empty::<T>(p, n, vs);
    close std::slice::whole_slice::<T>(p, n, std::slice::ReadPart(f, vs));
}

// After `&s[..i]` or `&s[i..]`, which gives the access back in two pieces.
lem join_bytes(p: *u8, i: usize)
    req bytes_lent(?k, ?t, p, ?n, ?vs, ?f, ?q) &*& [f]p[..i] |-> take(i, vs) &*& [f](p + i)[..n - i] |-> drop(i, vs) &*& 0 <= i &*& i <= length(vs);
    ens bytes_lent(k, t, p, n, vs, f, q) &*& [f]p[..n] |-> vs;
{
    array_join(p);
    append_take_drop_n(vs, i);
}

lem end_lend_bytes(p: *u8)
    nonghost_callers_only
    req bytes_lent(?k, ?t, p, ?n, ?vs, ?f, ?q) &*& [f]p[..n] |-> vs;
    ens [q]lifetime_token(k);
{
    open bytes_lent(k, t, p, n, vs, f, q);
    open [f]array::<u8>(p, n, vs);
    match vs {
        nil => {}
        cons(v, vs0) => {
            assert close_frac_borrow_token(?f1, u8_full_borrow_content(t, p), q/2, k);
            end_lend_bytes(p + 1);
            close [f1]u8_full_borrow_content(t, p)();
            close_frac_borrow(f1, u8_full_borrow_content(t, p));
        }
    }
}

@*/

/*@

// Shared slices: a prefix and a suffix of a shared array are shared.
lem array_share_split<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize, i: usize)
    req [_]array_share::<T>(k, t, p, n) &*& 0 <= i &*& i <= n;
    ens [_]array_share::<T>(k, t, p, i) &*& [_]array_share::<T>(k, t, p + i, n - i);
{
    if i == 0 {
        close array_share::<T>(k, t, p, 0);
        leak array_share::<T>(k, t, p, 0);
    } else {
        open array_share::<T>(k, t, p, n);
        array_share_split(k, t, p + 1, n - 1, i - 1);
        close array_share::<T>(k, t, p, i);
        leak array_share::<T>(k, t, p, i);
    }
}

// An initialized array, with ownership of its elements.
pred_ctor arr_fbc<T>(t: thread_id_t, p: *T, n: usize)() = p[..n] |-> ?vs &*& foreach(vs, own::<T>(t));

// Any contents do for a [MaybeUninit<T>].
lem foreach_MaybeUninit_own<T>(t: thread_id_t, vs: list<MaybeUninit<T>>)
    req true;
    ens foreach(vs, own::<MaybeUninit<T>>(t));
{
    match vs {
        nil => {
            close foreach(nil, own::<MaybeUninit<T>>(t));
        }
        cons(v, vs0) => {
            foreach_MaybeUninit_own(t, vs0);
            std::mem::close_MaybeUninit_own(t, v);
            close own::<MaybeUninit<T>>(t)(v);
            close foreach(vs, own::<MaybeUninit<T>>(t));
        }
    }
}

// For `l.len()` and `l.is_empty()` on a borrowed slice: VeriFast asks that the elements are there. The borrow is open only during the call.
lem open_for_len<T>(k: lifetime_t, t: thread_id_t, l: *[MaybeUninit<T>])
    nonghost_callers_only
    req full_borrow(k, slice_full_borrow_content::<MaybeUninit<T>>(t, l)) &*& [?q]lifetime_token(k);
    ens close_full_borrow_token(slice_full_borrow_content::<MaybeUninit<T>>(t, l), q, k) &*&
        (strip_pointer_metadata(l as pointer) as *MaybeUninit<T>)[..l.len()] |-> ?vs &*& foreach(vs, own::<MaybeUninit<T>>(t)) &*&
        slice_ptr_valid::<MaybeUninit<T>>(strip_pointer_metadata(l as pointer) as *MaybeUninit<T>, l.len()) == true;
{
    open_full_borrow(q, k, slice_full_borrow_content::<MaybeUninit<T>>(t, l));
    open slice_full_borrow_content::<MaybeUninit<T>>(t, l)();
}

lem close_after_len<T>(k: lifetime_t, t: thread_id_t, l: *[MaybeUninit<T>])
    nonghost_callers_only
    req close_full_borrow_token(slice_full_borrow_content::<MaybeUninit<T>>(t, l), ?q, k) &*&
        (strip_pointer_metadata(l as pointer) as *MaybeUninit<T>)[..l.len()] |-> ?vs &*& foreach(vs, own::<MaybeUninit<T>>(t)) &*&
        slice_ptr_valid::<MaybeUninit<T>>(strip_pointer_metadata(l as pointer) as *MaybeUninit<T>, l.len()) == true;
    ens full_borrow(k, slice_full_borrow_content::<MaybeUninit<T>>(t, l)) &*& [q]lifetime_token(k);
{
    close slice_full_borrow_content::<MaybeUninit<T>>(t, l)();
    close_full_borrow(slice_full_borrow_content::<MaybeUninit<T>>(t, l));
}

@*/

/*@

// The state while a borrowed [MaybeUninit<T>] of length `len` at `p` is filled front to back: the first `n` elements
// are initialized and owned; nothing is known about the others.
pred init_prefix<T>(t: thread_id_t, p: *T, len: usize, n: usize) =
    0 <= n &*& n <= len &*& p[..n] |-> ?vs &*& foreach(vs, own::<T>(t)) &*& (p as *MaybeUninit<T> + n)[..len - n] |-> ?_;

// The same while element n is being written.
pred init_prefix_hole<T>(t: thread_id_t, p: *T, len: usize, n: usize) =
    0 <= n &*& n < len &*& p[..n] |-> ?vs &*& foreach(vs, own::<T>(t)) &*& (p as *MaybeUninit<T> + n + 1)[..len - n - 1] |-> ?_;

lem init_prefix_start<T>(t: thread_id_t, l: *[MaybeUninit<T>])
    req ((<[MaybeUninit<T>]>.full_borrow_content)(t, l))();
    ens init_prefix::<T>(t, strip_pointer_metadata(l as pointer) as *T, l.len(), 0) &*&
        slice_ptr_valid::<MaybeUninit<T>>(strip_pointer_metadata(l as pointer) as *MaybeUninit<T>, l.len()) == true;
{
    let p = strip_pointer_metadata(l as pointer) as *T;
    open slice_full_borrow_content::<MaybeUninit<T>>(t, l)();
    leak foreach(_, own::<MaybeUninit<T>>(t));
    close array::<T>(p, 0, nil);
    close foreach::<T>(nil, own::<T>(t));
    close init_prefix::<T>(t, p, l.len(), 0);
}

lem init_prefix_next<T>(p: *T, n: usize)
    req init_prefix::<T>(?t, p, ?len, n) &*& n < len;
    ens init_prefix_hole::<T>(t, p, len, n) &*& *(p as *MaybeUninit<T> + n) |-> ?_;
{
    open init_prefix::<T>(t, p, len, n);
    open array(p as *MaybeUninit<T> + n, _, _);
    close init_prefix_hole::<T>(t, p, len, n);
}

lem init_prefix_extend<T>(p: *T, n: usize, v: T)
    req init_prefix_hole::<T>(?t, p, ?len, n) &*& *(p as *MaybeUninit<T> + n) |-> MaybeUninit::new(v) &*& <T>.own(t, v);
    ens init_prefix::<T>(t, p, len, n + 1);
{
    open init_prefix_hole::<T>(t, p, len, n);
    std::mem::open_MaybeUninit(p as *MaybeUninit<T> + n);
    assert p[..n] |-> ?vs;
    close array(p + n + 1, 0, nil);
    close array(p + n, 1, cons(v, nil));
    array_join(p);
    close own::<T>(t)(v);
    close foreach(nil, own::<T>(t));
    close foreach(cons(v, nil), own::<T>(t));
    foreach_append(vs, cons(v, nil));
    close init_prefix::<T>(t, p, len, n + 1);
}

@*/

/*@

// The end of a function that fills the front of a borrowed [MaybeUninit<T>] and returns it as a shared slice: `buf[..n].assume_init_ref()`.
// Rust makes a shared slice of all of `buf` for that. For VeriFast this is a new pointer r, for which half of the permission is given (read-only).

pred ro_end<T>(p: *T, x: *T, n: i32, f: real) =
    ref_origin(p) == ref_origin(x) &*&
    if n <= 0 { true } else { ref_readonly_end_token::<T>(p, x, f) &*& ro_end::<T>(p + 1, x + 1, n - 1, f) };

lem ro_init<T>(p: *T)
    req slice_ref_init_perm::<T>(p, ?x, ?n) &*& [?f]array::<T>(x, n, ?vs) &*& 0 <= n;
    ens ro_end::<T>(p, x, n, f/2) &*& [f/2]array::<T>(x, n, vs) &*& [f/2]array::<T>(p, n, vs) &*& slice_ref_initialized::<T>(p, n);
{
    open slice_ref_init_perm::<T>(p, x, n);
    open [f]array::<T>(x, n, vs);
    assert pointer_within_limits(ref_origin(p)) == pointer_within_limits(p);
    assert pointer_within_limits(ref_origin(x)) == pointer_within_limits(x);
    if n > 0 {
        init_ref_readonly::<T>(p, 1/2);
        ro_init::<T>(p + 1);
    }
    close [f/2]array::<T>(x, n, vs);
    close [f/2]array::<T>(p, n, vs);
    close slice_ref_initialized::<T>(p, n);
    close ro_end::<T>(p, x, n, f/2);
}

lem ro_finish<T>(p: *T)
    req ro_end::<T>(p, ?x, ?n, ?f) &*& [f]array::<T>(x, n, ?vs0) &*& [f]array::<T>(p, n, ?vs) &*& slice_ref_initialized::<T>(p, n) &*& 0 <= n;
    ens [2*f]array::<T>(x, n, vs0);
{
    open ro_end::<T>(p, x, n, f);
    open [f]array::<T>(x, n, vs0);
    open [f]array::<T>(p, n, vs);
    open slice_ref_initialized::<T>(p, n);
    if n > 0 {
        end_ref_readonly::<T>(p);
        ro_finish::<T>(p + 1);
    }
    close [2*f]array::<T>(x, n, vs0);
}

// Initialized elements, as elements written with `MaybeUninit::new`, and back.
lem array_to_new<T>(p: *T)
    req [?f]array::<T>(p, ?n, ?vs);
    ens [f]array::<MaybeUninit<T>>(p as *MaybeUninit<T>, n, map(MaybeUninit::new, vs)) &*& length(vs) == n;
{
    open [f]array::<T>(p, n, vs);
    if n > 0 {
        std::mem::close_MaybeUninit(p as *MaybeUninit<T>);
        array_to_new(p + 1);
    }
    close [f]array::<MaybeUninit<T>>(p as *MaybeUninit<T>, n, map(MaybeUninit::new, vs));
}

lem new_to_array<T>(p: *T, vs: list<T>)
    req [?f]array::<MaybeUninit<T>>(p as *MaybeUninit<T>, length(vs), map(MaybeUninit::new, vs));
    ens [f]array::<T>(p, length(vs), vs);
{
    open [f]array::<MaybeUninit<T>>(p as *MaybeUninit<T>, length(vs), map(MaybeUninit::new, vs));
    match vs {
        nil => {}
        cons(v, vs0) => {
            std::mem::open_MaybeUninit(p as *MaybeUninit<T>);
            new_to_array(p + 1, vs0);
        }
    }
    close [f]array::<T>(p, length(vs), vs);
}

lem all_init<T>(vs: list<T>)
    req true;
    ens forall(map(MaybeUninit::new, vs), MaybeUninit_is_init) == true &*& length(map(MaybeUninit::new, vs)) == length(vs);
{
    match vs { nil => {} cons(v, vs0) => { all_init(vs0); } }
}

// A part f of an initialized array, with ownership of its elements.
pred_ctor part_fbc<T>(t: thread_id_t, p: *T, n: i32, f: real)() = [f]p[..n] |-> ?vs &*& foreach(vs, own::<T>(t));

// Split off the first element.
lem part_fbc_split<T>(k: lifetime_t, t: thread_id_t, p1: *T, n: i32, f: real)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& full_borrow(k, part_fbc::<T>(t, p1, n, f)) &*& 0 < n;
    ens [q]lifetime_token(k) &*& full_borrow(k, Freeze_borrow_content::<T>(t, p1, f)) &*& full_borrow(k, part_fbc::<T>(t, p1 + 1, n - 1, f));
{
    open_full_borrow_strong_(k, part_fbc::<T>(t, p1, n, f));
    open part_fbc::<T>(t, p1, n, f)();
    open [f]array(p1, n, ?vs);
    open foreach(vs, own::<T>(t));
    open own::<T>(t)(_);
    close Freeze_borrow_content::<T>(t, p1, f)();
    close part_fbc::<T>(t, p1 + 1, n - 1, f)();
    close sep(Freeze_borrow_content::<T>(t, p1, f), part_fbc::<T>(t, p1 + 1, n - 1, f))();
    produce_lem_ptr_chunk restore_full_borrow_(True, sep(Freeze_borrow_content::<T>(t, p1, f), part_fbc::<T>(t, p1 + 1, n - 1, f)), part_fbc::<T>(t, p1, n, f))() {
        open sep(Freeze_borrow_content::<T>(t, p1, f), part_fbc::<T>(t, p1 + 1, n - 1, f))();
        open part_fbc::<T>(t, p1 + 1, n - 1, f)();
        assert [f](p1 + 1)[..n - 1] |-> ?vs1;
        open Freeze_borrow_content::<T>(t, p1, f)();
        assert [f](*p1 |-> ?v);
        close own::<T>(t)(v);
        close [f]array(p1, n, cons(v, vs1));
        close foreach(cons(v, vs1), own::<T>(t));
        close part_fbc::<T>(t, p1, n, f)();
    } {
        close_full_borrow_strong_();
    }
    full_borrow_split(k, Freeze_borrow_content::<T>(t, p1, f), part_fbc::<T>(t, p1 + 1, n - 1, f));
}

// Sharing the elements. For a plain enum, such as `Part`:
lem share_part<T>(k: lifetime_t, t: thread_id_t, p: *T, n0: i32, f: real)
    nonghost_callers_only
    req type_interp::<T>() &*& is_plain_enum(typeid(T)) == true &*& 0 < f &*& [?q]lifetime_token(k) &*& full_borrow(k, part_fbc::<T>(t, p, n0, f)) &*& 0 <= n0;
    ens type_interp::<T>() &*& [q]lifetime_token(k) &*& [_]array_share::<T>(k, t, p, n0);
{
    let n = n0;
    let p1 = p;
    while true
        req type_interp::<T>() &*& [q]lifetime_token(k) &*& full_borrow(k, part_fbc::<T>(t, p1, n, f)) &*& 0 <= n;
        ens type_interp::<T>() &*& [q]lifetime_token(k) &*& [_]array_share::<T>(k, t, old_p1, old_n);
        decreases n;
    {
        if n == 0 {
            leak full_borrow(_, _);
            close array_share::<T>(k, t, p1, n);
            leak array_share::<T>(k, t, p1, n);
            break;
        }
        part_fbc_split(k, t, p1, n, f);
        p1 = p1 + 1;
        n = n - 1;
        recursive_call();
        share_full_borrow_Freeze::<T>(k, t, old_p1, f);
        close array_share::<T>(k, t, old_p1, old_n);
        leak array_share::<T>(k, t, old_p1, old_n);
    }
}

// For bytes, whose share is a borrow of a part of the memory by definition:
lem share_part_u8(k: lifetime_t, t: thread_id_t, p: *u8, n0: i32, f: real)
    nonghost_callers_only
    req 0 < f &*& [?q]lifetime_token(k) &*& full_borrow(k, part_fbc::<u8>(t, p, n0, f)) &*& 0 <= n0;
    ens [q]lifetime_token(k) &*& [_]array_share::<u8>(k, t, p, n0);
{
    let n = n0;
    let p1 = p;
    while true
        req [q]lifetime_token(k) &*& full_borrow(k, part_fbc::<u8>(t, p1, n, f)) &*& 0 <= n;
        ens [q]lifetime_token(k) &*& [_]array_share::<u8>(k, t, old_p1, old_n);
        decreases n;
    {
        if n == 0 {
            leak full_borrow(_, _);
            close array_share::<u8>(k, t, p1, n);
            leak array_share::<u8>(k, t, p1, n);
            break;
        }
        part_fbc_split(k, t, p1, n, f);
        p1 = p1 + 1;
        n = n - 1;
        recursive_call();
        produce_lem_ptr_chunk implies(Freeze_borrow_content::<u8>(t, old_p1, f), scaledp(f, u8_full_borrow_content(t, old_p1)))() {
            open Freeze_borrow_content::<u8>(t, old_p1, f)();
            leak u8_own(t, _);
            close [f]u8_full_borrow_content(t, old_p1)();
            close scaledp(f, u8_full_borrow_content(t, old_p1))();
        } {
            produce_lem_ptr_chunk implies(scaledp(f, u8_full_borrow_content(t, old_p1)), Freeze_borrow_content::<u8>(t, old_p1, f))() {
                open scaledp(f, u8_full_borrow_content(t, old_p1))();
                open [f]u8_full_borrow_content(t, old_p1)();
                assert [f](*old_p1 |-> ?v);
                close u8_own(t, v);
                close Freeze_borrow_content::<u8>(t, old_p1, f)();
            } {
                full_borrow_implies(k, Freeze_borrow_content::<u8>(t, old_p1, f), scaledp(f, u8_full_borrow_content(t, old_p1)));
            }
        }
        full_borrow_into_frac(k, scaledp(f, u8_full_borrow_content(t, old_p1)));
        frac_borrow_implies_scaled(k, f, u8_full_borrow_content(t, old_p1));
        close u8_share(k, t, old_p1);
        leak u8_share(k, t, old_p1);
        close array_share::<u8>(k, t, old_p1, old_n);
        leak array_share::<u8>(k, t, old_p1, old_n);
    }
}

// For `buf.len()` while the front of buf is filled: the whole buffer as one array, and back.
pred len_held<T>(t: thread_id_t, p: *T, len: usize, n: usize, vs: list<T>, all: list<MaybeUninit<T>>) =
    0 <= n &*& n <= len &*& length(vs) == n &*& foreach(vs, own::<T>(t)) &*& take(n, all) == map(MaybeUninit::new, vs);

lem prefix_for_len<T>(p: *T, n: usize)
    req init_prefix::<T>(?t, p, ?len, n);
    ens (p as *MaybeUninit<T>)[..len] |-> ?all &*& len_held::<T>(t, p, len, n, ?vs, all);
{
    open init_prefix::<T>(t, p, len, n);
    assert p[..n] |-> ?vs &*& (p as *MaybeUninit<T> + n)[..len - n] |-> ?rest;
    array_to_new(p);
    all_init(vs);
    take_append_l(n, map(MaybeUninit::new, vs), rest);
    array_join(p as *MaybeUninit<T>);
    close len_held::<T>(t, p, len, n, vs, append(map(MaybeUninit::new, vs), rest));
}

lem prefix_after_len<T>(p: *T, n: usize)
    req len_held::<T>(?t, p, ?len, n, ?vs, ?all) &*& (p as *MaybeUninit<T>)[..len] |-> all;
    ens init_prefix::<T>(t, p, len, n);
{
    open len_held::<T>(t, p, len, n, vs, all);
    array_split(p as *MaybeUninit<T>, n);
    new_to_array(p, vs);
    close init_prefix::<T>(t, p, len, n);
}

// What is left next to r's half of the first n elements.
pred prefix_rest<T>(x: *MaybeUninit<T>, r: *MaybeUninit<T>, len: i32, n: i32) =
    0 <= n &*& n <= len &*& ro_end::<MaybeUninit<T>>(r, x, len, 1/2) &*& [1/2]x[..len] |-> ?_ &*& [1/2](r + n)[..len - n] |-> ?_ &*&
    (r as pointer).address == (x as pointer).address &*& ref_origin(r) == ref_origin(x);

// The same during `buf[..n].assume_init_ref()`, without r's half of the other elements: `buf[..n]` asks for r's half of all elements, and gives it back
// in two pieces, cut at n (G338). For an empty buffer it asks for nothing.
pred prefix_kept<T>(x: *MaybeUninit<T>, r: *MaybeUninit<T>, len: i32, n: i32) =
    0 <= n &*& n <= len &*& ro_end::<MaybeUninit<T>>(r, x, len, 1/2) &*& [1/2]x[..len] |-> ?_ &*&
    (r as pointer).address == (x as pointer).address &*& ref_origin(r) == ref_origin(x);

// Before `buf[..n].assume_init_ref()`. The index's read permission is shown as whole_slice, on the new slice's element pointer
// and length (G338).
lem begin_ref_prefix<T>(p: *T, n: usize)
    req init_prefix::<T>(?t, p, ?len, n);
    ens exists::<list<T>>(?vs) &*& slice_ref_precreated_token(p as *MaybeUninit<T>, len, ?r) &*& slice_ref_initialized::<MaybeUninit<T>>(r, len) &*&
        prefix_kept::<T>(p as *MaybeUninit<T>, r, len, n) &*& std::slice::whole_slice::<MaybeUninit<T>>(r, len, std::slice::ReadPart(1/2, ?all)) &*&
        (if len <= 0 { [1/2]r[..0] |-> nil } else { true }) &*&
        take(n, all) == map(MaybeUninit::new, vs) &*& foreach(vs, own::<T>(t)) &*& length(vs) == n &*&
        forall(map(MaybeUninit::new, vs), MaybeUninit_is_init) == true &*& 0 <= n &*& n <= len;
{
    open init_prefix::<T>(t, p, len, n);
    assert p[..n] |-> ?vs &*& (p as *MaybeUninit<T> + n)[..len - n] |-> ?rest;
    array_to_new(p);
    all_init(vs);
    take_append_l(n, map(MaybeUninit::new, vs), rest);
    array_join(p as *MaybeUninit<T>);
    let r = precreate_slice_ref::<MaybeUninit<T>>(p as *MaybeUninit<T>, len);
    ro_init::<MaybeUninit<T>>(r);
    close prefix_kept::<T>(p as *MaybeUninit<T>, r, len, n);
    assert [1/2]r[..len] |-> ?all;
    close [1/2]std::slice::elems_or_empty::<MaybeUninit<T>>(r, len, all);
    close std::slice::whole_slice::<MaybeUninit<T>>(r, len, std::slice::ReadPart(1/2, all));
    close exists(vs);
}

// After it: all of this, in one predicate.
pred ref_prefix<T>(t: thread_id_t, p: *T, r: *T, len: usize, n: usize) =
    slice_ref_initialized::<MaybeUninit<T>>(r as *MaybeUninit<T>, len) &*& prefix_rest::<T>(p as *MaybeUninit<T>, r as *MaybeUninit<T>, len, n) &*&
    [1/2]r[..n] |-> ?vs &*& foreach(vs, own::<T>(t));

lem close_ref_prefix<T>(t: thread_id_t, p: *T, n: usize)
    req exists::<list<T>>(?vs) &*& prefix_kept::<T>(p as *MaybeUninit<T>, ?r, ?len, n) &*& slice_ref_initialized::<MaybeUninit<T>>(r, len) &*&
        [1/2]r[..n] |-> map(MaybeUninit::new, vs) &*& foreach(vs, own::<T>(t)) &*& length(vs) == n &*&
        if len <= 0 { [1/2]std::slice::elems_or_empty::<MaybeUninit<T>>(r, len, _) } else { [1/2](r + n)[..len - n] |-> ?_ };
    ens ref_prefix::<T>(t, p, r as *T, len, n);
{
    open exists(vs);
    open prefix_kept::<T>(p as *MaybeUninit<T>, r, len, n);
    if len <= 0 {
        open [1/2]std::slice::elems_or_empty::<MaybeUninit<T>>(r, len, _);
        close [1/2]array::<MaybeUninit<T>>(r + n, 0, nil);
    }
    close prefix_rest::<T>(p as *MaybeUninit<T>, r, len, n);
    new_to_array(r as *T, vs);
    close ref_prefix::<T>(t, p, r as *T, len, n);
}

// Give up the borrow of `l` for one of r's half of the first n elements. When k ends, the elements go back as (uninterpreted) MaybeUninit elements.
// The elements of l are now at x. Either x is l's own pointer, or (moved) Rust made a new slice x with `&mut *l`, which has to end before l can be used.
pred slice_moved<T>(x: *MaybeUninit<T>, l: *[MaybeUninit<T>], moved: bool) =
    slice_ptr_valid::<MaybeUninit<T>>(x, l.len()) == true &*&
    slice_ptr_valid::<MaybeUninit<T>>(strip_pointer_metadata(l as pointer) as *MaybeUninit<T>, l.len()) == true &*&
    if moved { slice_mut_ends::<MaybeUninit<T>>(x, strip_pointer_metadata(l as pointer) as *MaybeUninit<T>, l.len()) }
    else { x == strip_pointer_metadata(l as pointer) as *MaybeUninit<T> };

// The slice x ends, and l has the elements again.
lem slice_back<T>(t: thread_id_t, x: *MaybeUninit<T>, l: *[MaybeUninit<T>])
    req slice_moved::<T>(x, l, ?moved) &*& x[..l.len()] |-> ?es;
    ens ((<[MaybeUninit<T>]>.full_borrow_content)(t, l))();
{
    open slice_moved::<T>(x, l, moved);
    if moved { end_slice_mut::<MaybeUninit<T>>(x, strip_pointer_metadata(l as pointer) as *MaybeUninit<T>, l.len()); }
    foreach_MaybeUninit_own(t, es);
    close slice_full_borrow_content::<MaybeUninit<T>>(t, l)();
}

pred_ctor ref_prefix_ctx<T>(x: *MaybeUninit<T>, r: *MaybeUninit<T>, l: *[MaybeUninit<T>], n: i32, moved: bool)() =
    prefix_rest::<T>(x, r, l.len(), n) &*& slice_ref_initialized::<MaybeUninit<T>>(r, l.len()) &*& slice_moved::<T>(x, l, moved);

lem release_moved_prefix<T>(k: lifetime_t, t: thread_id_t, x: *MaybeUninit<T>, l: *[MaybeUninit<T>])
    nonghost_callers_only
    req close_full_borrow_token_strong_(k, slice_full_borrow_content::<MaybeUninit<T>>(t, l), ?q) &*&
        slice_moved::<T>(x, l, ?moved) &*&
        ref_prefix::<T>(t, x as *T, ?r, l.len(), ?n);
    ens [q]lifetime_token(k) &*& full_borrow(k, part_fbc::<T>(t, r, n, 1/2)) &*& 0 <= n &*& slice_ptr_valid::<T>(r, n) == true;
{
    let len = l.len();
    let r1 = r as *MaybeUninit<T>;
    open ref_prefix::<T>(t, x as *T, r, len, n);
    open prefix_rest::<T>(x, r1, len, n);
    open slice_moved::<T>(x, l, moved);
    slice_ptr_valid_init::<T>(x as *T, len, n);
    close slice_moved::<T>(x, l, moved);
    close prefix_rest::<T>(x, r1, len, n);
    close part_fbc::<T>(t, r, n, 1/2)();
    close ref_prefix_ctx::<T>(x, r1, l, n, moved)();
    produce_lem_ptr_chunk restore_full_borrow_(ref_prefix_ctx::<T>(x, r1, l, n, moved), part_fbc::<T>(t, r, n, 1/2), slice_full_borrow_content::<MaybeUninit<T>>(t, l))() {
        open ref_prefix_ctx::<T>(x, r1, l, n, moved)();
        open prefix_rest::<T>(x, r1, len, n);
        open part_fbc::<T>(t, r, n, 1/2)();
        leak foreach(_, own::<T>(t));
        array_to_new(r);
        array_join(r1);
        ro_finish(r1);
        slice_back::<T>(t, x, l);
    } {
        close_full_borrow_strong_();
    }
}

lem release_ref_prefix<T>(k: lifetime_t, t: thread_id_t, l: *[MaybeUninit<T>])
    nonghost_callers_only
    req close_full_borrow_token_strong_(k, slice_full_borrow_content::<MaybeUninit<T>>(t, l), ?q) &*&
        slice_ptr_valid::<MaybeUninit<T>>(strip_pointer_metadata(l as pointer) as *MaybeUninit<T>, l.len()) == true &*&
        ref_prefix::<T>(t, strip_pointer_metadata(l as pointer) as *T, ?r, l.len(), ?n);
    ens [q]lifetime_token(k) &*& full_borrow(k, part_fbc::<T>(t, r, n, 1/2)) &*& 0 <= n &*& slice_ptr_valid::<T>(r, n) == true;
{
    let x = strip_pointer_metadata(l as pointer) as *MaybeUninit<T>;
    close slice_moved::<T>(x, l, false);
    release_moved_prefix::<T>(k, t, x, l);
}

lem finish_bytes(k: lifetime_t, t: thread_id_t, l: *[MaybeUninit<u8>])
    nonghost_callers_only
    req close_full_borrow_token_strong_(k, slice_full_borrow_content::<MaybeUninit<u8>>(t, l), ?q) &*&
        slice_ptr_valid::<MaybeUninit<u8>>(strip_pointer_metadata(l as pointer) as *MaybeUninit<u8>, l.len()) == true &*&
        ref_prefix::<u8>(t, strip_pointer_metadata(l as pointer) as *u8, ?r, l.len(), ?n);
    ens [q]lifetime_token(k) &*& [_]array_share::<u8>(k, t, r, n) &*& slice_ptr_valid::<u8>(r, n) == true;
{
    release_ref_prefix::<u8>(k, t, l);
    share_part_u8(k, t, r, n, 1/2);
}

@*/

/*@

lem array_share_mono<T>(k: lifetime_t, k1: lifetime_t, l: *T)
    req [_]array_share(k, ?t, l, ?length) &*& type_interp::<T>() &*& lifetime_inclusion(k1, k) == true;
    ens type_interp::<T>() &*& [_]array_share(k1, t, l, length);
{
    open array_share(k, t, l, length);
    if length != 0 {
        share_mono(k, k1, t, l);
        array_share_mono(k, k1, l + 1);
    }
    close array_share(k1, t, l, length);
    leak array_share(k1, t, l, length);
}

@*/

/*@

// A byte string constant, as a shared slice for any lifetime.
lem const_bytes_own<'a, N>(t: thread_id_t, l: &'static [u8; N])
    nonghost_callers_only
    req <&'static [u8; N]>.own(t, l) &*& type_interp::<u8>() &*& 1 <= int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= 1000;
    ens type_interp::<u8>() &*& [_]array_share::<u8>('a, t, l as *u8, int_of_const(typeid(N))) &*&
        slice_ptr_valid::<u8>(l as *u8, int_of_const(typeid(N))) == true;
{
    ref_own_share::<'static, [u8; N]>(t, l);
    open Array_share::<u8, N>()('static, t, l);
    produce_lifetime_token_static();
    shared_bytes_limits('static, t, l as *u8, int_of_const(typeid(N)));
    leak [_]lifetime_token('static);
    div_rem((l as *u8) as usize, 1);
    lifetime_inclusion_static('a);
    array_share_mono('static, 'a, l as *u8);
}

@*/

/*@

// Ownership of each kind of `Part`.
lem Part_Zero_own<'a>(t: thread_id_t, n: usize)
    req true;
    ens <Part<'a>>.own(t, Part::Zero(n));
{
    close Part_own::<'a>(t, Part::Zero(n));
}

lem Part_Num_own<'a>(t: thread_id_t, n: u16)
    req true;
    ens <Part<'a>>.own(t, Part::Num(n));
{
    close Part_own::<'a>(t, Part::Num(n));
}

lem Part_Copy_own<'a>(s: &'a [u8])
    req thread_token(?t) &*& [_]array_share::<u8>('a, t, s as *u8, s.len()) &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
    ens thread_token(t) &*& <Part<'a>>.own(t, Part::Copy(s));
{
    assert [?f]array_share::<u8>('a, t, s as *u8, s.len());
    close [f]slice_share::<u8>()('a, t, s);
    leak [f]slice_share::<u8>()('a, t, s);
    share_ref_own::<'a, [u8]>(t, s);
    close Part_own::<'a>(t, Part::Copy(s));
}

@*/

/*@

// `parts[n] = MaybeUninit::new(Part::Copy(b"..."))` has been executed.
// That `l` has no metadata is known at the calls, where it is the value of real code, but not from its type here (G392).
lem extend_const<'a, N>(p: *Part<'a>, n: usize, l: &'static [u8; N])
    nonghost_callers_only
    req (l as pointer).metadata == pointer_metadata_none &*& init_prefix_hole::<Part<'a>>(?t, p, ?len, n) &*& thread_token(t) &*& type_interp::<u8>() &*& <&'static [u8; N]>.own(t, l) &*&
        *(p as *MaybeUninit<Part<'a>> + n) |-> MaybeUninit::new(Part::Copy(ptr_unsize_array::<u8>(l as pointer, int_of_const(typeid(N))) as &'a [u8])) &*&
        1 <= int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= 1000;
    ens init_prefix::<Part<'a>>(t, p, len, n + 1) &*& thread_token(t) &*& type_interp::<u8>();
{
    const_bytes_own::<'a, N>(t, l);
    let s = ptr_unsize_array::<u8>(l as pointer, int_of_const(typeid(N))) as &'a [u8];
    Part_Copy_own::<'a>(s);
    init_prefix_extend::<Part<'a>>(p, n, Part::Copy(s));
}

// `parts[n] = MaybeUninit::new(Part::Copy(s))` has been executed, for a shared slice s.
lem extend_copy<'a>(p: *Part<'a>, n: usize, s: &'a [u8])
    req init_prefix_hole::<Part<'a>>(?t, p, ?len, n) &*& thread_token(t) &*& [_]array_share::<u8>('a, t, s as *u8, s.len()) &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true &*&
        *(p as *MaybeUninit<Part<'a>> + n) |-> MaybeUninit::new(Part::Copy(s));
    ens init_prefix::<Part<'a>>(t, p, len, n + 1) &*& thread_token(t);
{
    Part_Copy_own::<'a>(s);
    init_prefix_extend::<Part<'a>>(p, n, Part::Copy(s));
}

lem extend_zero<'a>(p: *Part<'a>, n: usize, v: usize)
    req init_prefix_hole::<Part<'a>>(?t, p, ?len, n) &*&
        *(p as *MaybeUninit<Part<'a>> + n) |-> MaybeUninit::new(Part::Zero(v));
    ens init_prefix::<Part<'a>>(t, p, len, n + 1);
{
    Part_Zero_own::<'a>(t, v);
    init_prefix_extend::<Part<'a>>(p, n, Part::Zero(v));
}

lem extend_num<'a>(p: *Part<'a>, n: usize, v: u16)
    req init_prefix_hole::<Part<'a>>(?t, p, ?len, n) &*&
        *(p as *MaybeUninit<Part<'a>> + n) |-> MaybeUninit::new(Part::Num(v));
    ens init_prefix::<Part<'a>>(t, p, len, n + 1);
{
    Part_Num_own::<'a>(t, v);
    init_prefix_extend::<Part<'a>>(p, n, Part::Num(v));
}

@*/

/*@

// The first byte of a shared, nonempty byte slice can be read.
lem first_byte_share(k: lifetime_t, t: thread_id_t, p: *u8, n: usize)
    req [_]array_share::<u8>(k, t, p, n) &*& n != 0;
    ens [_]array_share::<u8>(k, t, p, n) &*& [_]frac_borrow(k, u8_full_borrow_content(t, p));
{
    open array_share::<u8>(k, t, p, n);
    open u8_share(k, t, p);
    close array_share::<u8>(k, t, p, n);
    leak array_share::<u8>(k, t, p, n);
}

@*/

/*@

// `parts[n] = MaybeUninit::new(part)` has been executed, for any `part` whose bytes, if it has any, are shared.
lem extend_part<'a>(p: *Part<'a>, n: usize)
    req init_prefix_hole::<Part<'a>>(?t, p, ?len, n) &*& thread_token(t) &*&
        *(p as *MaybeUninit<Part<'a>> + n) |-> ?w &*& MaybeUninit::inner(w) == some(?part) &*& w == MaybeUninit::new(part) &*&
        match part {
            Part::Zero(v) => true,
            Part::Num(v) => true,
            Part::Copy(s) => [_]array_share::<u8>('a, t, s as *u8, s.len()) &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true
        };
    ens init_prefix::<Part<'a>>(t, p, len, n + 1) &*& thread_token(t);
{
    match part {
        Part::Zero(v) => { extend_zero::<'a>(p, n, v); }
        Part::Num(v) => { extend_num::<'a>(p, n, v); }
        Part::Copy(s) => { extend_copy::<'a>(p, n, s); }
    }
}

@*/

/*@

// The end of a function that returns the first n parts.
lem finish_parts<'a>(t: thread_id_t, l: *[MaybeUninit<Part<'a>>], n: usize)
    nonghost_callers_only
    req type_interp::<u8>() &*& type_interp::<Part<'a>>() &*&
        close_full_borrow_token_strong_('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(t, l), ?q) &*&
        slice_ptr_valid::<MaybeUninit<Part<'a>>>(strip_pointer_metadata(l as pointer) as *MaybeUninit<Part<'a>>, l.len()) == true &*&
        exists::<list<Part<'a>>>(?vs) &*& prefix_kept::<Part<'a>>(strip_pointer_metadata(l as pointer) as *MaybeUninit<Part<'a>>, ?r, l.len(), n) &*&
        slice_ref_initialized::<MaybeUninit<Part<'a>>>(r, l.len()) &*& [1/2]r[..n] |-> map(MaybeUninit::new, vs) &*& foreach(vs, own::<Part<'a>>(t)) &*& length(vs) == n &*&
        if l.len() <= 0 { [1/2]std::slice::elems_or_empty::<MaybeUninit<Part<'a>>>(r, l.len(), _) } else { [1/2](r + n)[..l.len() - n] |-> ?_ };
    ens [q]lifetime_token('a) &*& [_]array_share::<Part<'a>>('a, t, r as *Part<'a>, n) &*& slice_ptr_valid::<Part<'a>>(r as *Part<'a>, n) == true;
{
    close_ref_prefix::<Part<'a>>(t, strip_pointer_metadata(l as pointer) as *Part<'a>, n);
    release_ref_prefix::<Part<'a>>('a, t, l);
    share_part::<Part<'a>>('a, t, r as *Part<'a>, n, 1/2);
    leak type_interp::<u8>() &*& type_interp::<Part<'a>>();
}

@*/

//@ use num::imp::flt2dec::decoder::{Decoded, Decoded_share};

/*@

// A fraction of a u64/i16/bool place, lent for k.
lem lend_u64(k: lifetime_t, t: thread_id_t, l: *u64)
    nonghost_callers_only
    req [?c](*l |-> ?v);
    ens [_]frac_borrow(k, u64_full_borrow_content(t, l)) &*& borrow_end_token(k, scaledp(c, u64_full_borrow_content(t, l)));
{
    close [c]u64_full_borrow_content(t, l)();
    close scaledp(c, u64_full_borrow_content(t, l))();
    borrow(k, scaledp(c, u64_full_borrow_content(t, l)));
    full_borrow_into_frac(k, scaledp(c, u64_full_borrow_content(t, l)));
    frac_borrow_implies_scaled(k, c, u64_full_borrow_content(t, l));
}

lem unlend_u64(k: lifetime_t, t: thread_id_t, l: *u64, c: real)
    nonghost_callers_only
    req [_]lifetime_dead_token(k) &*& borrow_end_token(k, scaledp(c, u64_full_borrow_content(t, l)));
    ens [c](*l |-> ?v);
{
    borrow_end(k, scaledp(c, u64_full_borrow_content(t, l)));
    open scaledp(c, u64_full_borrow_content(t, l))();
    open [c]u64_full_borrow_content(t, l)();
}

lem lend_i16(k: lifetime_t, t: thread_id_t, l: *i16)
    nonghost_callers_only
    req [?c](*l |-> ?v);
    ens [_]frac_borrow(k, i16_full_borrow_content(t, l)) &*& borrow_end_token(k, scaledp(c, i16_full_borrow_content(t, l)));
{
    close [c]i16_full_borrow_content(t, l)();
    close scaledp(c, i16_full_borrow_content(t, l))();
    borrow(k, scaledp(c, i16_full_borrow_content(t, l)));
    full_borrow_into_frac(k, scaledp(c, i16_full_borrow_content(t, l)));
    frac_borrow_implies_scaled(k, c, i16_full_borrow_content(t, l));
}

lem unlend_i16(k: lifetime_t, t: thread_id_t, l: *i16, c: real)
    nonghost_callers_only
    req [_]lifetime_dead_token(k) &*& borrow_end_token(k, scaledp(c, i16_full_borrow_content(t, l)));
    ens [c](*l |-> ?v);
{
    borrow_end(k, scaledp(c, i16_full_borrow_content(t, l)));
    open scaledp(c, i16_full_borrow_content(t, l))();
    open [c]i16_full_borrow_content(t, l)();
}

lem lend_bool(k: lifetime_t, t: thread_id_t, l: *bool)
    nonghost_callers_only
    req [?c](*l |-> ?v);
    ens [_]frac_borrow(k, bool_full_borrow_content(t, l)) &*& borrow_end_token(k, scaledp(c, bool_full_borrow_content(t, l)));
{
    close [c]bool_full_borrow_content(t, l)();
    close scaledp(c, bool_full_borrow_content(t, l))();
    borrow(k, scaledp(c, bool_full_borrow_content(t, l)));
    full_borrow_into_frac(k, scaledp(c, bool_full_borrow_content(t, l)));
    frac_borrow_implies_scaled(k, c, bool_full_borrow_content(t, l));
}

lem unlend_bool(k: lifetime_t, t: thread_id_t, l: *bool, c: real)
    nonghost_callers_only
    req [_]lifetime_dead_token(k) &*& borrow_end_token(k, scaledp(c, bool_full_borrow_content(t, l)));
    ens [c](*l |-> ?v);
{
    borrow_end(k, scaledp(c, bool_full_borrow_content(t, l)));
    open scaledp(c, bool_full_borrow_content(t, l))();
    open [c]bool_full_borrow_content(t, l)();
}

// A fraction of a Decoded, lent for k, with the evidence that r is a reference: the share needs it (shareable_place).
pred lent_Decoded(k: lifetime_t, t: thread_id_t, r: *Decoded, c: real) =
    borrow_end_token(k, ref_initialized_(r)) &*&
    borrow_end_token(k, scaledp(c, u64_full_borrow_content(t, &(*r).mant))) &*&
    borrow_end_token(k, scaledp(c, u64_full_borrow_content(t, &(*r).minus))) &*&
    borrow_end_token(k, scaledp(c, u64_full_borrow_content(t, &(*r).plus))) &*&
    borrow_end_token(k, scaledp(c, i16_full_borrow_content(t, &(*r).exp))) &*&
    borrow_end_token(k, scaledp(c, bool_full_borrow_content(t, &(*r).inclusive))) &*&
    [c]num::imp::flt2dec::decoder::struct_Decoded_padding(r);

lem lend_Decoded(k: lifetime_t, t: thread_id_t, r: *Decoded)
    nonghost_callers_only
    req [?c](*r |-> ?d) &*& ref_initialized(r);
    ens [_](<Decoded>.share)(k, t, r) &*& lent_Decoded(k, t, r, c);
{
    close ref_initialized_::<Decoded>(r)();
    borrow(k, ref_initialized_(r));
    full_borrow_into_frac(k, ref_initialized_(r));
    num::imp::flt2dec::decoder::close_shareable_place_Decoded(k, r);
    open_points_to(r);
    lend_u64(k, t, &(*r).mant);
    lend_u64(k, t, &(*r).minus);
    lend_u64(k, t, &(*r).plus);
    lend_i16(k, t, &(*r).exp);
    lend_bool(k, t, &(*r).inclusive);
    close lent_Decoded(k, t, r, c);
    close Decoded_share(k, t, r);
    leak Decoded_share(k, t, r);
}

lem unlend_Decoded(k: lifetime_t, t: thread_id_t, r: *Decoded)
    nonghost_callers_only
    req [_]lifetime_dead_token(k) &*& lent_Decoded(k, t, r, ?c);
    ens [c](*r |-> ?d) &*& ref_initialized(r);
{
    open lent_Decoded(k, t, r, c);
    borrow_end(k, ref_initialized_(r));
    open ref_initialized_::<Decoded>(r)();
    unlend_u64(k, t, &(*r).mant, c);
    unlend_u64(k, t, &(*r).minus, c);
    unlend_u64(k, t, &(*r).plus, c);
    unlend_i16(k, t, &(*r).exp, c);
    unlend_bool(k, t, &(*r).inclusive, c);
    close_points_to(r, c);
}

// A string constant, as a shared str.
lem const_str_share(k: lifetime_t, t: thread_id_t, s: *str)
    nonghost_callers_only
    req [_](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true;
    ens [_](<str>.share)(k, t, s);
{
    assert [?c](s as *u8)[..s.len()] |-> bs;
    if s.len() == 0 {
        // No bytes: the whole array can be closed from nothing.
        open [c]array::<u8>(s as *u8, 0, bs);
        close array::<u8>(s as *u8, 0, nil);
        close mk_array::<u8>(s as *u8, s.len(), bs)();
        borrow(k, mk_array(s as *u8, s.len(), bs));
        leak borrow_end_token(k, _);
        full_borrow_into_frac(k, mk_array(s as *u8, s.len(), bs));
    } else {
        // The fraction of the first byte is positive, because it is a real place.
        open [c]array::<u8>(s as *u8, s.len(), bs);
        assert 0 < c;
        close [c]array::<u8>(s as *u8, s.len(), bs);
        close [c]mk_array::<u8>(s as *u8, s.len(), bs)();
        close scaledp(c, mk_array(s as *u8, s.len(), bs))();
        borrow(k, scaledp(c, mk_array(s as *u8, s.len(), bs)));
        leak borrow_end_token(k, _);
        full_borrow_into_frac(k, scaledp(c, mk_array(s as *u8, s.len(), bs)));
        frac_borrow_implies_scaled(k, c, mk_array(s as *u8, s.len(), bs));
    }
    close exists(bs);
    close str_share(k, t, s);
    leak str_share(k, t, s);
}

@*/

/*@

// Open the borrowed parts array, ready for `parts[0] = ..`.
lem parts_begin<'a>(t: thread_id_t, l: *[MaybeUninit<Part<'a>>])
    nonghost_callers_only
    req full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, l)) &*& [?q]lifetime_token('a) &*& 1 <= l.len();
    ens close_full_borrow_token_strong_('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(t, l), q) &*&
        init_prefix_hole::<Part<'a>>(t, strip_pointer_metadata(l as pointer) as *Part<'a>, l.len(), 0) &*&
        *(strip_pointer_metadata(l as pointer) as *MaybeUninit<Part<'a>>) |-> ?_ &*&
        slice_ptr_valid::<MaybeUninit<Part<'a>>>(strip_pointer_metadata(l as pointer) as *MaybeUninit<Part<'a>>, l.len()) == true;
{
    open_full_borrow_strong_('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, l));
    init_prefix_start::<Part<'a>>(t, l);
    init_prefix_next::<Part<'a>>(strip_pointer_metadata(l as pointer) as *Part<'a>, 0);
}

@*/

/*@

// A mutable borrow of a slice gives a mutable borrow of a prefix l1 of it; the rest is given up.
lem shrink_slice_borrow<T>(k: lifetime_t, t: thread_id_t, l: *[T], l1: *[T])
    nonghost_callers_only
    req full_borrow(k, slice_full_borrow_content::<T>(t, l)) &*& [?q]lifetime_token(k) &*&
        strip_pointer_metadata(l1 as pointer) == strip_pointer_metadata(l as pointer) &*& 0 <= l1.len() &*& l1.len() <= l.len();
    ens full_borrow(k, slice_full_borrow_content::<T>(t, l1)) &*& [q]lifetime_token(k);
{
    let p = strip_pointer_metadata(l as pointer) as *T;
    let n = l1.len();
    let m = l.len() - n;
    open_full_borrow_strong_(k, slice_full_borrow_content::<T>(t, l));
    open slice_full_borrow_content::<T>(t, l)();
    assert p[..l.len()] |-> ?vs;
    slice_ptr_valid_prefix::<T>(p, l.len(), n);
    array_split(p, n);
    foreach_split(vs, own::<T>(t), n);
    close slice_full_borrow_content::<T>(t, l1)();
    close arr_fbc::<T>(t, p + n, m)();
    close sep(slice_full_borrow_content::<T>(t, l1), arr_fbc::<T>(t, p + n, m))();
    {
        pred Ctx() = true;
        produce_lem_ptr_chunk restore_full_borrow_(Ctx, sep(slice_full_borrow_content::<T>(t, l1), arr_fbc::<T>(t, p + n, m)), slice_full_borrow_content::<T>(t, l))() {
            open Ctx();
            open sep(slice_full_borrow_content::<T>(t, l1), arr_fbc::<T>(t, p + n, m))();
            open slice_full_borrow_content::<T>(t, l1)();
            assert p[..n] |-> ?vs1;
            open arr_fbc::<T>(t, p + n, m)();
            assert (p + n)[..m] |-> ?vs2;
            array_join(p);
            foreach_append(vs1, vs2);
            close slice_full_borrow_content::<T>(t, l)();
        } {
            close Ctx();
            close_full_borrow_strong_();
        }
    }
    full_borrow_split(k, slice_full_borrow_content::<T>(t, l1), arr_fbc::<T>(t, p + n, m));
    leak full_borrow(k, arr_fbc::<T>(t, p + n, m));
}

@*/

/*@

// Reading the fields of a shared Decoded.
pred opened_Decoded(k: lifetime_t, t: thread_id_t, d: *Decoded, q: real, f1: real, f2: real, f3: real, f4: real, f5: real) =
    close_frac_borrow_token(f1, u64_full_borrow_content(t, &(*d).mant), q/2, k) &*&
    close_frac_borrow_token(f2, u64_full_borrow_content(t, &(*d).minus), q/4, k) &*&
    close_frac_borrow_token(f3, u64_full_borrow_content(t, &(*d).plus), q/8, k) &*&
    close_frac_borrow_token(f4, i16_full_borrow_content(t, &(*d).exp), q/16, k) &*&
    close_frac_borrow_token(f5, bool_full_borrow_content(t, &(*d).inclusive), q/32, k) &*&
    [q/32]lifetime_token(k);

lem open_Decoded(k: lifetime_t, t: thread_id_t, d: *Decoded)
    nonghost_callers_only
    req [_](<Decoded>.share)(k, t, d) &*& [?q]lifetime_token(k);
    ens opened_Decoded(k, t, d, q, ?f1, ?f2, ?f3, ?f4, ?f5) &*&
        [f1](*d).mant |-> ?mant &*& [f2](*d).minus |-> ?minus &*& [f3](*d).plus |-> ?plus &*& [f4](*d).exp |-> ?exp &*& [f5](*d).inclusive |-> ?inclusive;
{
    open Decoded_share(k, t, d);
    let f1 = open_frac_borrow(k, u64_full_borrow_content(t, &(*d).mant), q/2);
    open [f1]u64_full_borrow_content(t, &(*d).mant)();
    let f2 = open_frac_borrow(k, u64_full_borrow_content(t, &(*d).minus), q/4);
    open [f2]u64_full_borrow_content(t, &(*d).minus)();
    let f3 = open_frac_borrow(k, u64_full_borrow_content(t, &(*d).plus), q/8);
    open [f3]u64_full_borrow_content(t, &(*d).plus)();
    let f4 = open_frac_borrow(k, i16_full_borrow_content(t, &(*d).exp), q/16);
    open [f4]i16_full_borrow_content(t, &(*d).exp)();
    let f5 = open_frac_borrow(k, bool_full_borrow_content(t, &(*d).inclusive), q/32);
    open [f5]bool_full_borrow_content(t, &(*d).inclusive)();
    close opened_Decoded(k, t, d, q, f1, f2, f3, f4, f5);
}

lem close_Decoded(d: *Decoded)
    nonghost_callers_only
    req opened_Decoded(?k, ?t, d, ?q, ?f1, ?f2, ?f3, ?f4, ?f5) &*&
        [f1](*d).mant |-> ?mant &*& [f2](*d).minus |-> ?minus &*& [f3](*d).plus |-> ?plus &*& [f4](*d).exp |-> ?exp &*& [f5](*d).inclusive |-> ?inclusive;
    ens [q]lifetime_token(k);
{
    open opened_Decoded(k, t, d, q, f1, f2, f3, f4, f5);
    close [f1]u64_full_borrow_content(t, &(*d).mant)();
    close_frac_borrow(f1, u64_full_borrow_content(t, &(*d).mant));
    close [f2]u64_full_borrow_content(t, &(*d).minus)();
    close_frac_borrow(f2, u64_full_borrow_content(t, &(*d).minus));
    close [f3]u64_full_borrow_content(t, &(*d).plus)();
    close_frac_borrow(f3, u64_full_borrow_content(t, &(*d).plus));
    close [f4]i16_full_borrow_content(t, &(*d).exp)();
    close_frac_borrow(f4, i16_full_borrow_content(t, &(*d).exp));
    close [f5]bool_full_borrow_content(t, &(*d).inclusive)();
    close_frac_borrow(f5, bool_full_borrow_content(t, &(*d).inclusive));
}

// Before `buf[n] = ..`, whose bounds check has not been done yet. If n is out of bounds, the write panics.
lem init_prefix_try_next<T>(p: *T, n: usize)
    req init_prefix::<T>(?t, p, ?len, n);
    ens if n < len { init_prefix_hole::<T>(t, p, len, n) &*& *(p as *MaybeUninit<T> + n) |-> ?_ } else { init_prefix::<T>(t, p, len, n) };
{
    open init_prefix::<T>(t, p, len, n);
    close init_prefix::<T>(t, p, len, n);
    if n < len {
        init_prefix_next(p, n);
    }
}

// `buf[n] = MaybeUninit::new(digit)` has been executed.
lem init_prefix_wrote_byte(p: *u8, n: usize)
    req init_prefix_hole::<u8>(?t, p, ?len, n) &*& *(p as *MaybeUninit<u8> + n) |-> ?w &*& MaybeUninit::inner(w) == some(?v) &*& w == MaybeUninit::new(v);
    ens init_prefix::<u8>(t, p, len, n + 1);
{
    close u8_own(t, v);
    init_prefix_extend::<u8>(p, n, v);
}

// Between `&mut buf[..n]`, which asks for the whole buffer (prefix_for_len), and `.assume_init_mut()`, which asks for the first n bytes.
lem begin_mut_prefix(p: *u8, n: usize)
    req len_held::<u8>(?t, p, ?len, n, ?vs, ?all) &*& (p as *MaybeUninit<u8>)[..len] |-> all &*&
        slice_ptr_valid::<MaybeUninit<u8>>(p as *MaybeUninit<u8>, len) == true;
    ens 0 <= n &*& n <= len &*& p[..n] |-> ?vs1 &*& foreach(vs1, own::<u8>(t)) &*& (p as *MaybeUninit<u8> + n)[..len - n] |-> ?_ &*&
        slice_ptr_valid::<u8>(p, n) == true;
{
    prefix_after_len::<u8>(p, n);
    open init_prefix::<u8>(t, p, len, n);
    slice_ptr_valid_init::<u8>(p, len, n);
}

// The loop `for c in &mut buf[i..m]`: the first n bytes are initialized, the iterator still has those from n to m.
pred fill(t: thread_id_t, p: *u8, len: usize, m: usize, n: usize) =
    0 <= n &*& n <= m &*& m <= len &*& p[..n] |-> ?vs &*& foreach(vs, own::<u8>(t)) &*& (p as *MaybeUninit<u8> + m)[..len - m] |-> ?_;

// Between `&mut buf[n..m]`, which asks for the whole buffer, and `into_iter`, which asks for the bytes from n to m.
lem begin_fill(p: *u8, n: usize, m: usize)
    req len_held::<u8>(?t, p, ?len, n, ?vs, ?all) &*& (p as *MaybeUninit<u8>)[..len] |-> all &*& n <= m &*& m <= len &*&
        slice_ptr_valid::<MaybeUninit<u8>>(p as *MaybeUninit<u8>, len) == true;
    ens fill(t, p, len, m, n) &*& (p as *MaybeUninit<u8> + n)[..m - n] |-> ?_ &*&
        slice_ptr_valid::<MaybeUninit<u8>>(p as *MaybeUninit<u8> + n, m - n) == true;
{
    prefix_after_len::<u8>(p, n);
    open init_prefix::<u8>(t, p, len, n);
    array_split(p as *MaybeUninit<u8> + n, m - n);
    std::mem::size_of_MaybeUninit::<u8>();
    std::mem::align_of_MaybeUninit::<u8>();
    div_rem((p + n) as usize, 1);
    close fill(t, p, len, m, n);
}

lem fill_wrote_byte(p: *u8, n: usize)
    req fill(?t, p, ?len, ?m, n) &*& n < m &*& *(p as *MaybeUninit<u8> + n) |-> ?w &*& MaybeUninit::inner(w) == some(?v) &*& w == MaybeUninit::new(v);
    ens fill(t, p, len, m, n + 1);
{
    open fill(t, p, len, m, n);
    std::mem::open_MaybeUninit(p as *MaybeUninit<u8> + n);
    assert p[..n] |-> ?vs;
    close array(p + n + 1, 0, nil);
    close array(p + n, 1, cons(v, nil));
    array_join(p);
    close u8_own(t, v);
    close own::<u8>(t)(v);
    close foreach(nil, own::<u8>(t));
    close foreach(cons(v, nil), own::<u8>(t));
    foreach_append(vs, cons(v, nil));
    close fill(t, p, len, m, n + 1);
}

lem end_fill(p: *u8, m: usize)
    req fill(?t, p, ?len, m, m) &*& (p as *MaybeUninit<u8> + m)[..0] |-> ?_;
    ens init_prefix::<u8>(t, p, len, m);
{
    open fill(t, p, len, m, m);
    open array(p as *MaybeUninit<u8> + m, 0, _);
    close init_prefix::<u8>(t, p, len, m);
}

// No digits are returned: the caller gets its whole borrow of l back, whatever was written through p.
lem give_back<T>(k: lifetime_t, t: thread_id_t, p: *T, l: *[MaybeUninit<T>])
    nonghost_callers_only
    req close_full_borrow_token_strong_(k, slice_full_borrow_content::<MaybeUninit<T>>(t, l), ?q) &*&
        slice_moved::<T>(p as *MaybeUninit<T>, l, ?moved) &*&
        init_prefix::<T>(t, p, l.len(), ?n);
    ens [q]lifetime_token(k) &*& full_borrow(k, slice_full_borrow_content::<MaybeUninit<T>>(t, l));
{
    open init_prefix::<T>(t, p, l.len(), n);
    leak foreach(_, own::<T>(t));
    array_to_array_(p);
    std::mem::array__to_array_MaybeUninit(p);
    array_join(p as *MaybeUninit<T>);
    slice_back::<T>(t, p as *MaybeUninit<T>, l);
    {
        pred Ctx() = true;
        produce_lem_ptr_chunk restore_full_borrow_(Ctx, slice_full_borrow_content::<MaybeUninit<T>>(t, l), slice_full_borrow_content::<MaybeUninit<T>>(t, l))() {
            open Ctx();
        } {
            close Ctx();
            close_full_borrow_strong_();
        }
    }
}

// The state of the buffer at the end of a digit generator. `some` says whether it returns the first n bytes, through the shared slice r, or None.
pred digits_out(t: thread_id_t, p: *u8, len: usize, some: bool, r: *u8, n: usize) =
    if some { ref_prefix::<u8>(t, p, r, len, n) } else { init_prefix::<u8>(t, p, len, n) };

lem digits_none(p: *u8)
    req init_prefix::<u8>(?t, p, ?len, ?n);
    ens digits_out(t, p, len, false, p, n);
{
    close digits_out(t, p, len, false, p, n);
}

// After `buf[..n].assume_init_ref()`.
lem digits_some(t: thread_id_t, p: *u8, n: usize)
    req exists::<list<u8>>(?vs) &*& prefix_kept::<u8>(p as *MaybeUninit<u8>, ?r, ?len, n) &*& slice_ref_initialized::<MaybeUninit<u8>>(r, len) &*&
        [1/2]r[..n] |-> map(MaybeUninit::new, vs) &*& foreach(vs, own::<u8>(t)) &*& length(vs) == n &*&
        if len <= 0 { [1/2]std::slice::elems_or_empty::<MaybeUninit<u8>>(r, len, _) } else { [1/2](r + n)[..len - n] |-> ?_ };
    ens digits_out(t, p, len, true, r as *u8, n);
{
    close_ref_prefix::<u8>(t, p, n);
    close digits_out(t, p, len, true, r as *u8, n);
}

// For the caller of a digit generator that worked on p: either the digits are lent for k, or the borrow of l is whole again.
lem finish_digits(k: lifetime_t, t: thread_id_t, p: *u8, l: *[MaybeUninit<u8>])
    nonghost_callers_only
    req close_full_borrow_token_strong_(k, slice_full_borrow_content::<MaybeUninit<u8>>(t, l), ?q) &*&
        slice_moved::<u8>(p as *MaybeUninit<u8>, l, ?moved) &*&
        digits_out(t, p, l.len(), ?some, ?r, ?n);
    ens [q]lifetime_token(k) &*&
        if some { [_]array_share::<u8>(k, t, r, n) &*& slice_ptr_valid::<u8>(r, n) == true }
        else { full_borrow(k, slice_full_borrow_content::<MaybeUninit<u8>>(t, l)) };
{
    open digits_out(t, p, l.len(), some, r, n);
    if some {
        release_moved_prefix::<u8>(k, t, p as *MaybeUninit<u8>, l);
        share_part_u8(k, t, r, n, 1/2);
    } else {
        give_back::<u8>(k, t, p, l);
    }
}

lem foreach_u8_own(t: thread_id_t, vs: list<u8>)
    req true;
    ens foreach(vs, own::<u8>(t));
{
    match vs {
        nil => { close foreach(nil, own::<u8>(t)); }
        cons(v, vs0) => {
            foreach_u8_own(t, vs0);
            close u8_own(t, v);
            close own::<u8>(t)(v);
            close foreach(vs, own::<u8>(t));
        }
    }
}

// The first n bytes may have been changed, but they are still initialized.
lem init_prefix_again(t: thread_id_t, p: *u8, len: usize, n: usize)
    req 0 <= n &*& n <= len &*& p[..n] |-> ?vs &*& (p as *MaybeUninit<u8> + n)[..len - n] |-> ?_;
    ens init_prefix::<u8>(t, p, len, n);
{
    foreach_u8_own(t, vs);
    close init_prefix::<u8>(t, p, len, n);
}

// The same for `round_and_weed`, which gets only the n initialized bytes, as a `&mut [u8]`, and returns them as a shared slice r.
// Its postcondition is not in a predicate: ghost code after `Some((buf, exp))` would change the type that rustc infers.
pred weeded_out(t: thread_id_t, p: *u8, len: usize, some: bool, r: *u8, n: usize) =
    0 <= n &*& n <= len &*&
    if some {
        ro_end::<u8>(r, p, n, 1/2) &*& [1/2]p[..n] |-> ?_ &*& [1/2]r[..n] |-> ?_ &*& slice_ref_initialized::<u8>(r, n) &*&
        (p as *MaybeUninit<u8> + n)[..len - n] |-> ?_ &*&
        (r as pointer).address == (p as pointer).address &*& ref_origin(r) == ref_origin(p)
    } else {
        init_prefix::<u8>(t, p, len, n)
    };

// After `round_and_weed`.
lem weeded(t: thread_id_t, p: *u8, len: usize, n: usize)
    req exists::<bool>(?some) &*& exists::<*u8>(?r) &*& 0 <= n &*& n <= len &*&
        if some {
            ro_end::<u8>(r, p, n, 1/2) &*& [1/2]p[..n] |-> ?_ &*& [1/2]r[..n] |-> ?_ &*& slice_ref_initialized::<u8>(r, n) &*&
            (r as pointer).address == (p as pointer).address &*& ref_origin(r) == ref_origin(p)
        } else {
            p[..n] |-> ?_
        } &*&
        (p as *MaybeUninit<u8> + n)[..len - n] |-> ?_;
    ens weeded_out(t, p, len, some, r, n);
{
    open exists::<bool>(some);
    open exists::<*u8>(r);
    if !some { init_prefix_again(t, p, len, n); }
    close weeded_out(t, p, len, some, r, n);
}

pred_ctor weed_ctx(p: *u8, r: *u8, l: *[MaybeUninit<u8>], n: usize, moved: bool)() =
    0 <= n &*& n <= l.len() &*& ro_end::<u8>(r, p, n, 1/2) &*& [1/2]p[..n] |-> ?_ &*& slice_ref_initialized::<u8>(r, n) &*&
    (p as *MaybeUninit<u8> + n)[..l.len() - n] |-> ?_ &*& slice_moved::<u8>(p as *MaybeUninit<u8>, l, moved);

lem finish_weeded(k: lifetime_t, t: thread_id_t, p: *u8, l: *[MaybeUninit<u8>])
    nonghost_callers_only
    req close_full_borrow_token_strong_(k, slice_full_borrow_content::<MaybeUninit<u8>>(t, l), ?q) &*&
        slice_moved::<u8>(p as *MaybeUninit<u8>, l, ?moved) &*&
        weeded_out(t, p, l.len(), ?some, ?r, ?n);
    ens [q]lifetime_token(k) &*&
        if some { [_]array_share::<u8>(k, t, r, n) &*& slice_ptr_valid::<u8>(r, n) == true }
        else { full_borrow(k, slice_full_borrow_content::<MaybeUninit<u8>>(t, l)) };
{
    let len = l.len();
    open weeded_out(t, p, len, some, r, n);
    if some {
        open slice_moved::<u8>(p as *MaybeUninit<u8>, l, moved);
        slice_ptr_valid_init::<u8>(p, len, n);
        close slice_moved::<u8>(p as *MaybeUninit<u8>, l, moved);
        assert [1/2]r[..n] |-> ?vs;
        foreach_u8_own(t, vs);
        close part_fbc::<u8>(t, r, n, 1/2)();
        close weed_ctx(p, r, l, n, moved)();
        produce_lem_ptr_chunk restore_full_borrow_(weed_ctx(p, r, l, n, moved), part_fbc::<u8>(t, r, n, 1/2), slice_full_borrow_content::<MaybeUninit<u8>>(t, l))() {
            open weed_ctx(p, r, l, n, moved)();
            open part_fbc::<u8>(t, r, n, 1/2)();
            leak foreach(_, own::<u8>(t));
            ro_finish(r);
            array_to_new(p);
            array_join(p as *MaybeUninit<u8>);
            slice_back::<u8>(t, p as *MaybeUninit<u8>, l);
        } {
            close_full_borrow_strong_();
        }
        share_part_u8(k, t, r, n, 1/2);
    } else {
        give_back::<u8>(k, t, p, l);
    }
}

@*/

//@ use num::imp::bignum::{Big64x20, Big64x20_own, Big64x20_share, Big64x20_share_mono, Big64x20_full_borrow_content, Big64x20_fbc_open, Big64x20_fbc_close};
//@ use std::cmp::{Ordering, Ordering_share, Ordering_full_borrow_content};

/*@

// Before and after passing `&mut x` to a big-number operation.
lem big_mut(t: thread_id_t, x: *Big64x20)
    req *x |-> ?v;
    ens *x |-> v &*& Big64x20_own(t, v);
{
    close Big64x20_own(t, v);
}

lem big_mut_done(x: *Big64x20)
    req *x |-> ?v &*& Big64x20_own(?t, v);
    ens *x |-> v;
{
    leak Big64x20_own(t, v);
}

// Before and after creating and passing `&x`, for a lifetime k.
pred lent_Big(k: lifetime_t, t: thread_id_t, x: *Big64x20, r: *Big64x20) =
    borrow_end_token(k, scaledp(1/2, Big64x20_full_borrow_content(t, r))) &*&
    borrow_end_token(k, scaledp(1/2, ref_initialized_::<Big64x20>(r))) &*&
    ref_readonly_end_token(r, x, 1/2) &*& [1/2](*x |-> ?v);

// The lifetime that `div_rem_upto_16` uses for its four shared references.
pred common_lifetime(k: lifetime_t, q: real) = [q]lifetime_token(k);

// The intersection of two lifetimes, and back.
pred lifetimes_intersected(k1: lifetime_t, k2: lifetime_t, q: real, q1: real, q2: real) = [q1 - q]lifetime_token(k1) &*& [q2 - q]lifetime_token(k2);

lem intersect_lifetimes(k1: lifetime_t, k2: lifetime_t)
    req [?q1]lifetime_token(k1) &*& [?q2]lifetime_token(k2);
    ens [?q]lifetime_token(lifetime_intersection(k1, k2)) &*& lifetimes_intersected(k1, k2, q, q1, q2);
{
    if q1 < q2 {
        close_lifetime_intersection_token(q1/2, k1, k2);
        close lifetimes_intersected(k1, k2, q1/2, q1, q2);
    } else {
        close_lifetime_intersection_token(q2/2, k1, k2);
        close lifetimes_intersected(k1, k2, q2/2, q1, q2);
    }
}

lem unintersect_lifetimes(k1: lifetime_t, k2: lifetime_t)
    req [?q]lifetime_token(lifetime_intersection(k1, k2)) &*& lifetimes_intersected(k1, k2, q, ?q1, ?q2);
    ens [q1]lifetime_token(k1) &*& [q2]lifetime_token(k2);
{
    open lifetimes_intersected(k1, k2, q, q1, q2);
    open_lifetime_intersection_token(q, k1, k2);
}

// A new lifetime inside k, for a short loan next to references that live for k.
pred lifetime_within(k1: lifetime_t, k: lifetime_t, q: real) = [1 - q/2]lifetime_token(k1);

lem begin_lifetime_within(k: lifetime_t) -> lifetime_t
    nonghost_callers_only
    req [?q]lifetime_token(k);
    ens [q/2]lifetime_token(lifetime_intersection(result, k)) &*& [q/2]lifetime_token(k) &*& lifetime_within(result, k, q) &*& lifetime_inclusion(lifetime_intersection(result, k), k) == true;
{
    let k1 = begin_lifetime();
    lifetime_intersection_symm(k1, k);
    lifetime_inclusion_intersection(k, k1);
    lifetime_token_inv(k);
    close_lifetime_intersection_token(q/2, k1, k);
    close lifetime_within(k1, k, q);
    return k1;
}

lem end_lifetime_within(k1: lifetime_t, k: lifetime_t)
    nonghost_callers_only
    req lifetime_within(k1, k, ?q) &*& [q/2]lifetime_token(lifetime_intersection(k1, k)) &*& [q/2]lifetime_token(k);
    ens [q]lifetime_token(k) &*& [_]lifetime_dead_token(lifetime_intersection(k1, k));
{
    open lifetime_within(k1, k, q);
    open_lifetime_intersection_token(q/2, k1, k);
    end_lifetime(k1);
    close_lifetime_intersection_dead_token(k1, k);
}

lem lend_Big(k: lifetime_t, t: thread_id_t, x: *Big64x20)
    nonghost_callers_only
    req *x |-> ?v;
    ens ref_precreated_token(x, ?r) &*& [1/2]ref_initialized(r) &*& [_]Big64x20_share(k, t, r) &*& [_]frac_borrow(k, ref_initialized_::<Big64x20>(r)) &*& lent_Big(k, t, x, r);
{
    let r = precreate_ref(x);
    init_ref_readonly(r, 1/2);
    Big64x20_fbc_close(t, r);
    close scaledp(1/2, Big64x20_full_borrow_content(t, r))();
    borrow(k, scaledp(1/2, Big64x20_full_borrow_content(t, r)));
    full_borrow_into_frac(k, scaledp(1/2, Big64x20_full_borrow_content(t, r)));
    frac_borrow_implies_scaled(k, 1/2, Big64x20_full_borrow_content(t, r));
    close Big64x20_share(k, t, r);
    leak Big64x20_share(k, t, r);
    close [1/2]ref_initialized_::<Big64x20>(r)();
    close scaledp(1/2, ref_initialized_::<Big64x20>(r))();
    borrow(k, scaledp(1/2, ref_initialized_::<Big64x20>(r)));
    full_borrow_into_frac(k, scaledp(1/2, ref_initialized_::<Big64x20>(r)));
    frac_borrow_implies_scaled(k, 1/2, ref_initialized_::<Big64x20>(r));
    close lent_Big(k, t, x, r);
}

// Before and after `&*(x as *const Big)`, for an x that is itself a shared reference.
pred reborrowing_Big(k: lifetime_t, r: *Big64x20, f: real, q: real) = close_frac_borrow_token(f, ref_initialized_::<Big64x20>(r), q/2, k) &*& [q/2]lifetime_token(k);

lem relent_Big(k: lifetime_t, r: *Big64x20)
    nonghost_callers_only
    req [?f]ref_initialized(r) &*& reborrowing_Big(k, r, f, ?q);
    ens [q]lifetime_token(k);
{
    open reborrowing_Big(k, r, f, q);
    close [f]ref_initialized_::<Big64x20>(r)();
    close_frac_borrow(f, ref_initialized_::<Big64x20>(r));
}

// A shared reference for the lifetime k is also one for a shorter lifetime k1.
lem shorten_Big(k: lifetime_t, k1: lifetime_t, t: thread_id_t, r: *Big64x20)
    req lifetime_inclusion(k1, k) == true &*& [_]Big64x20_share(k, t, r) &*& [_]frac_borrow(k, ref_initialized_::<Big64x20>(r));
    ens [_]Big64x20_share(k1, t, r) &*& [_]frac_borrow(k1, ref_initialized_::<Big64x20>(r));
{
    Big64x20_share_mono(k, k1, t, r);
    frac_borrow_mono(k, k1, ref_initialized_::<Big64x20>(r));
}

lem relend_Big(k: lifetime_t, t: thread_id_t, x: *Big64x20)
    nonghost_callers_only
    req [_]Big64x20_share(k, t, x) &*& [?q]lifetime_token(k);
    ens ref_precreated_token(x, ?r) &*& [_]Big64x20_share(k, t, r) &*& [_]frac_borrow(k, ref_initialized_::<Big64x20>(r)) &*& [?f]ref_initialized(r) &*& reborrowing_Big(k, r, f, q);
{
    let r = precreate_ref(x);
    produce_type_interp::<Big64x20>();
    init_ref_share::<Big64x20>(k, t, r);
    leak type_interp::<Big64x20>();
    let f = open_frac_borrow(k, ref_initialized_::<Big64x20>(r), q/2);
    open [f]ref_initialized_::<Big64x20>(r)();
    close reborrowing_Big(k, r, f, q);
}

lem unlend_Big(k: lifetime_t, x: *Big64x20)
    nonghost_callers_only
    req [_]lifetime_dead_token(k) &*& lent_Big(k, ?t, x, ?r) &*& [1/2]ref_initialized(r);
    ens *x |-> ?v;
{
    open lent_Big(k, t, x, r);
    borrow_end(k, scaledp(1/2, Big64x20_full_borrow_content(t, r)));
    open scaledp(1/2, Big64x20_full_borrow_content(t, r))();
    Big64x20_fbc_open(t, r);
    borrow_end(k, scaledp(1/2, ref_initialized_::<Big64x20>(r)));
    open scaledp(1/2, ref_initialized_::<Big64x20>(r))();
    open ref_initialized_::<Big64x20>(r)();
    end_ref_readonly(r);
}

// The same for an `Ordering`. c is the fraction of its memory that VeriFast holds: 1 for a local marked `/*@~mut@*/`, which VeriFast treats as `mut`
// (`rounding`, `order`), and 1/2 for another immutable local, which is lent through `&*(o as *const Ordering)`.
pred lent_Ordering(k: lifetime_t, t: thread_id_t, x: *Ordering, r: *Ordering, c: real) =
    borrow_end_token(k, scaledp(1/2*c, Ordering_full_borrow_content(t, r))) &*&
    borrow_end_token(k, scaledp(1/2, ref_initialized_::<Ordering>(r))) &*&
    ref_readonly_end_token(r, x, 1/2*c) &*& [1/2*c](*x |-> ?v);

lem lend_Ordering(k: lifetime_t, t: thread_id_t, x: *Ordering)
    nonghost_callers_only
    req [?c](*x |-> ?v);
    ens ref_precreated_token(x, ?r) &*& [1/2]ref_initialized(r) &*& [_]Ordering_share(k, t, r) &*& [_]frac_borrow(k, ref_initialized_::<Ordering>(r)) &*& lent_Ordering(k, t, x, r, c);
{
    let r = precreate_ref(x);
    init_ref_readonly(r, 1/2);
    close [1/2*c]Ordering_full_borrow_content(t, r)();
    close scaledp(1/2*c, Ordering_full_borrow_content(t, r))();
    borrow(k, scaledp(1/2*c, Ordering_full_borrow_content(t, r)));
    full_borrow_into_frac(k, scaledp(1/2*c, Ordering_full_borrow_content(t, r)));
    frac_borrow_implies_scaled(k, 1/2*c, Ordering_full_borrow_content(t, r));
    close Ordering_share(k, t, r);
    leak Ordering_share(k, t, r);
    close [1/2]ref_initialized_::<Ordering>(r)();
    close scaledp(1/2, ref_initialized_::<Ordering>(r))();
    borrow(k, scaledp(1/2, ref_initialized_::<Ordering>(r)));
    full_borrow_into_frac(k, scaledp(1/2, ref_initialized_::<Ordering>(r)));
    frac_borrow_implies_scaled(k, 1/2, ref_initialized_::<Ordering>(r));
    close lent_Ordering(k, t, x, r, c);
}

lem unlend_Ordering(k: lifetime_t, t: thread_id_t, x: *Ordering, c: real)
    nonghost_callers_only
    req [_]lifetime_dead_token(k) &*& lent_Ordering(k, t, x, ?r, c) &*& [1/2]ref_initialized(r);
    ens [c](*x |-> ?v);
{
    open lent_Ordering(k, t, x, r, c);
    borrow_end(k, scaledp(1/2*c, Ordering_full_borrow_content(t, r)));
    open scaledp(1/2*c, Ordering_full_borrow_content(t, r))();
    open [1/2*c]Ordering_full_borrow_content(t, r)();
    borrow_end(k, scaledp(1/2, ref_initialized_::<Ordering>(r)));
    open scaledp(1/2, ref_initialized_::<Ordering>(r))();
    open [1/2]ref_initialized_::<Ordering>(r)();
    end_ref_readonly(r);
}

@*/

/*@

// A constant `&Ordering::X`, for any lifetime.
lem const_Ordering(k: lifetime_t, t: thread_id_t, l: &'static Ordering)
    nonghost_callers_only
    req <&'static Ordering>.own(t, l);
    ens [_]Ordering_share(k, t, l);
{
    ref_own_share::<'static, Ordering>(t, l);
    open Ordering_share('static, t, l);
    lifetime_inclusion_static(k);
    frac_borrow_mono('static, k, Ordering_full_borrow_content(t, l));
    close Ordering_share(k, t, l);
    leak Ordering_share(k, t, l);
}

// Reading the last initialized byte with `buf[n].assume_init()`.
pred peeked(t: thread_id_t, p: *u8, len: usize, n: usize) =
    0 <= n &*& n < len &*& p[..n] |-> ?_ &*& (p as *MaybeUninit<u8> + n + 1)[..len - n - 1] |-> ?_;

lem init_prefix_peek(p: *u8, n: usize)
    req init_prefix::<u8>(?t, p, ?len, n + 1) &*& 0 <= n;
    ens peeked(t, p, len, n) &*& *(p as *MaybeUninit<u8> + n) |-> ?w &*& MaybeUninit::inner(w) == some(?v) &*& w == MaybeUninit::new(v);
{
    open init_prefix::<u8>(t, p, len, n + 1);
    leak foreach(_, own::<u8>(t));
    array_split(p, n);
    open array(p + n, 1, _);
    open array(p + n + 1, 0, _);
    std::mem::close_MaybeUninit((p + n) as *MaybeUninit<u8>);
    close peeked(t, p, len, n);
}

lem init_prefix_unpeek(p: *u8, n: usize)
    req peeked(?t, p, ?len, n) &*& *(p as *MaybeUninit<u8> + n) |-> ?w &*& MaybeUninit::inner(w) == some(?v) &*& w == MaybeUninit::new(v);
    ens init_prefix::<u8>(t, p, len, n + 1);
{
    open peeked(t, p, len, n);
    std::mem::open_MaybeUninit((p + n) as *MaybeUninit<u8>);
    close array(p + n + 1, 0, nil);
    close array(p + n, 1, cons(v, nil));
    array_join(p);
    init_prefix_again(t, p, len, n + 1);
}

@*/

//@ use num::imp::flt2dec::{dts_at, tos_at, init_prefix_unhole};

/*@

// After a panic in digits_to_dec_str or digits_to_exp_str, the caller ends the open borrows, gets the lifetime token
// back, and gives up the rest. `s` (dts_at) says in which part of the body the panic was. Here because a lemma in mod.rs cannot call
// the lemmas of this file.
lem dts_recover<'a>(t: thread_id_t, q: real, buf: *[u8], parts: *[MaybeUninit<Part<'a>>])
    nonghost_callers_only
    req dts_at(?s) &*&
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
    ens [q]lifetime_token('a);
{
    open dts_at(s);
    if s == 0 {
        open std::slice::slice_alive::<u8>(buf as *u8, buf.len(), _);
        leak full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts));
    } else if s == 1 {
        assert close_frac_borrow_token(?f0, u8_full_borrow_content(t, buf as *u8), q/2, 'a);
        close [f0]u8_full_borrow_content(t, buf as *u8)();
        close_frac_borrow(f0, u8_full_borrow_content(t, buf as *u8));
        leak full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts));
    } else if s == 2 {
        close_after_len::<Part<'a>>('a, t, parts);
        leak full_borrow('a, (<[MaybeUninit<Part<'a>>]>.full_borrow_content)(t, parts));
    } else if s == 3 {
        // The range index gave the bytes back in one piece: end the loan of the bytes.
        open std::slice::elems_or_empty::<u8>(buf as *u8, buf.len(), _);
        end_lend_bytes(buf as *u8);
        // The parts written so far are given up: the borrow of `parts` is closed again with any contents.
        let p = parts as *Part<'a>;
        assert init_prefix_hole::<Part<'a>>(t, p, parts.len(), ?n);
        init_prefix_unhole::<Part<'a>>(p, n);
        close slice_moved::<Part<'a>>(p as *MaybeUninit<Part<'a>>, parts, false);
        give_back::<Part<'a>>('a, t, p, parts);
        leak full_borrow('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(t, parts));
        leak type_interp::<u8>() &*& type_interp::<Part<'a>>();
    } else {
        // `parts[..n]` gave its half of the elements back in one piece: cut it at n, as on the normal path, and end as it does.
        assert prefix_kept::<Part<'a>>(_, ?r, _, ?n) &*& [1/2]std::slice::elems_or_empty::<MaybeUninit<Part<'a>>>(r, parts.len(), ?all);
        open [1/2]std::slice::elems_or_empty::<MaybeUninit<Part<'a>>>(r, parts.len(), all);
        open prefix_kept::<Part<'a>>(_, r, _, n);
        close prefix_kept::<Part<'a>>(parts as *MaybeUninit<Part<'a>>, r, parts.len(), n);
        array_split(r, n);
        finish_parts::<'a>(t, parts, n);
    }
}

// After a panic in the to_*_str functions, the caller gets the lifetime token back and gives up the rest. `s` (tos_at)
// says whether the panic was where they write `parts` themselves (the arms for NaN, infinity and zero; parts_begin
// opened `parts`): 1 while element n is written, 2 while the reference to the prefix `..n` is made. Then the borrow of
// `parts` is closed again with any contents, as in dts_recover.
lem tos_recover<'a>(t: thread_id_t, q: real, parts: *[MaybeUninit<Part<'a>>])
    nonghost_callers_only
    req tos_at(?s) &*&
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
    ens [q]lifetime_token('a);
{
    open tos_at(s);
    if s == 0 {
    } else if s == 1 {
        let p = parts as *Part<'a>;
        assert init_prefix_hole::<Part<'a>>(t, p, parts.len(), ?n);
        init_prefix_unhole::<Part<'a>>(p, n);
        close slice_moved::<Part<'a>>(p as *MaybeUninit<Part<'a>>, parts, false);
        give_back::<Part<'a>>('a, t, p, parts);
        leak full_borrow('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(t, parts));
        leak type_interp::<u8>() &*& type_interp::<Part<'a>>();
    } else {
        assert prefix_kept::<Part<'a>>(_, ?r, _, ?n) &*& [1/2]std::slice::elems_or_empty::<MaybeUninit<Part<'a>>>(r, parts.len(), ?all);
        open [1/2]std::slice::elems_or_empty::<MaybeUninit<Part<'a>>>(r, parts.len(), all);
        open prefix_kept::<Part<'a>>(_, r, _, n);
        close prefix_kept::<Part<'a>>(parts as *MaybeUninit<Part<'a>>, r, parts.len(), n);
        array_split(r, n);
        finish_parts::<'a>(t, parts, n);
    }
}

@*/

//@ use num::imp::flt2dec::strategy::grisu::grisu_site;

/*@

// For the safety proofs of Grisu's format_shortest_opt and format_exact_opt. Here because a lemma in grisu.rs cannot call
// the lemmas of this file.

// The state in which format_shortest_opt and format_exact_opt leave their caller after a panic at site class s (the req
// below), for the Decoded d and the buffer p of length len: either d's fields are still being read (10), or the caller's
// token for d is back and the buffer is in one of the states of a digit generator: the range index of
// `buf[..n].assume_init_ref()` (1), of `&mut buf[..n]` (2), after `round_up` (3), or filled up to some n (11).
// After such a panic, this gives what the types promise the caller: d's lifetime token and the buffer's elements (contents unknown).
lem grisu_unwound_end(t: thread_id_t, kd: lifetime_t, qd: real, p: *u8, len: usize)
    nonghost_callers_only
    req grisu_site(?s) &*&
        if s == 10 {
            opened_Decoded(kd, t, ?d, qd, ?f1, ?f2, ?f3, ?f4, ?f5) &*& [f1](*d).mant |-> ?_ &*& [f2](*d).minus |-> ?_ &*&
            [f3](*d).plus |-> ?_ &*& [f4](*d).exp |-> ?_ &*& [f5](*d).inclusive |-> ?_ &*& (p as *MaybeUninit<u8>)[..len] |-> ?_
        } else {
            [qd]lifetime_token(kd) &*&
            if s == 1 {
                prefix_kept::<u8>(p as *MaybeUninit<u8>, ?r, len, ?n) &*& foreach(?vs, own::<u8>(t)) &*&
                slice_ref_initialized::<MaybeUninit<u8>>(r, len) &*& [1/2]std::slice::elems_or_empty::<MaybeUninit<u8>>(r, len, ?all)
            } else if s == 2 {
                (p as *MaybeUninit<u8>)[..len] |-> ?all &*& len_held::<u8>(t, p, len, ?n, ?vs, all)
            } else if s == 3 {
                p[..?n] |-> ?vs &*& foreach(vs, own::<u8>(t)) &*& (p as *MaybeUninit<u8> + n)[..len - n] |-> ?_
            } else {
                s == 11 &*& init_prefix::<u8>(t, p, len, ?n)
            }
        };
    ens [qd]lifetime_token(kd) &*& (p as *MaybeUninit<u8>)[..len] |-> ?_;
{
    open grisu_site(s);
    if s == 10 {
        assert opened_Decoded(kd, t, ?d, qd, _, _, _, _, _);
        close_Decoded(d);
    } else if s == 1 {
        open prefix_kept::<u8>(p as *MaybeUninit<u8>, ?r, len, ?n);
        leak foreach(_, own::<u8>(t));
        open std::slice::elems_or_empty::<MaybeUninit<u8>>(r, len, _);
        if len <= 0 {
            // An empty buffer: nothing was lent. Its (empty) elements come from the half that prefix_kept keeps.
            open [1/2]array::<MaybeUninit<u8>>(p as *MaybeUninit<u8>, len, _);
            close array::<MaybeUninit<u8>>(p as *MaybeUninit<u8>, 0, nil);
            leak ro_end::<MaybeUninit<u8>>(r, _, _, _) &*& slice_ref_initialized::<MaybeUninit<u8>>(r, _);
        } else {
            ro_finish::<MaybeUninit<u8>>(r);
        }
    } else if s == 2 {
        open len_held::<u8>(t, p, len, _, _, _);
        leak foreach(_, own::<u8>(t));
    } else if s == 3 {
        leak foreach(_, own::<u8>(t));
        array_to_new(p);
        array_join(p as *MaybeUninit<u8>);
    } else {
        open init_prefix::<u8>(t, p, len, _);
        leak foreach(_, own::<u8>(t));
        array_to_new(p);
        array_join(p as *MaybeUninit<u8>);
    }
}

// The borrow of l was opened for its whole content, which is back: close it again.
lem grisu_close_whole(k: lifetime_t, t: thread_id_t, l: *[MaybeUninit<u8>])
    nonghost_callers_only
    req close_full_borrow_token_strong_(k, slice_full_borrow_content::<MaybeUninit<u8>>(t, l), ?q) &*&
        (slice_full_borrow_content::<MaybeUninit<u8>>(t, l))();
    ens [q]lifetime_token(k) &*& full_borrow(k, slice_full_borrow_content::<MaybeUninit<u8>>(t, l));
{
    {
        pred Ctx() = true;
        produce_lem_ptr_chunk restore_full_borrow_(Ctx, slice_full_borrow_content::<MaybeUninit<u8>>(t, l), slice_full_borrow_content::<MaybeUninit<u8>>(t, l))() {
            open Ctx();
        } {
            close Ctx();
            close_full_borrow_strong_();
        }
    }
}

// For the on_unwind blocks of Dragon's format_shortest and format_exact (after a panic). The borrow of the buffer l was opened
// for its whole content. With the elements back (contents unknown), it is closed again and given up: that gives back the
// lifetime token, which is what the types promise the caller after a panic.
lem dragon_close_buf(k: lifetime_t, t: thread_id_t, l: *[MaybeUninit<u8>])
    nonghost_callers_only
    req close_full_borrow_token_strong_(k, slice_full_borrow_content::<MaybeUninit<u8>>(t, l), ?q) &*&
        (strip_pointer_metadata(l as pointer) as *MaybeUninit<u8>)[..l.len()] |-> ?es &*&
        slice_ptr_valid::<MaybeUninit<u8>>(strip_pointer_metadata(l as pointer) as *MaybeUninit<u8>, l.len()) == true;
    ens [q]lifetime_token(k);
{
    foreach_MaybeUninit_own(t, es);
    close slice_full_borrow_content::<MaybeUninit<u8>>(t, l)();
    grisu_close_whole(k, t, l);
    leak full_borrow(k, _);
}

// The same, from a buffer filled up to some n (init_prefix); the type_interp that the digit generation used is dropped.
lem dragon_prefix_unwound(k: lifetime_t, t: thread_id_t, l: *[MaybeUninit<u8>])
    nonghost_callers_only
    req close_full_borrow_token_strong_(k, slice_full_borrow_content::<MaybeUninit<u8>>(t, l), ?q) &*&
        init_prefix::<u8>(t, strip_pointer_metadata(l as pointer) as *u8, l.len(), ?n) &*& type_interp::<u8>() &*&
        slice_ptr_valid::<MaybeUninit<u8>>(strip_pointer_metadata(l as pointer) as *MaybeUninit<u8>, l.len()) == true;
    ens [q]lifetime_token(k);
{
    let p = strip_pointer_metadata(l as pointer) as *u8;
    open init_prefix::<u8>(t, p, l.len(), n);
    leak foreach(_, own::<u8>(t));
    array_to_new(p);
    array_join(p as *MaybeUninit<u8>);
    leak type_interp::<u8>();
    dragon_close_buf(k, t, l);
}

@*/
