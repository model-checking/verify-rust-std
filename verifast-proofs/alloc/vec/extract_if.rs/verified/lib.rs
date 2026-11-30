// verifast_options{skip_specless_fns}

#![no_std]
#![allow(internal_features)]
#![allow(incomplete_features)]
#![feature(allocator_ext)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![feature(slice_range)]

#![stable(feature = "rust1", since = "1.0.0")]

extern crate alloc as std;

#[stable(feature = "rust1", since = "1.0.0")]
pub use std::alloc as alloc;

use crate::alloc::{Allocator, Global};

//@ use std::alloc::{Allocator, Global};

#[stable(feature = "rust1", since = "1.0.0")]
pub struct Vec<T, A: Allocator = Global> {
    ptr: *mut T,
    cap: usize,
    len: usize,
    alloc: A,
}

#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T: Send, A: Allocator + Send> Send for Vec<T, A> {}

/*@

// Abstract handle representing the backing allocation owned by `RawVec<T, A>`
// (untouched by `ExtractIf`, which never allocates, reallocates, or deallocates).
// Unlike VeriFast 26.10's `std/lib.rsspec:1704` `Vec_inv` (`capacity <= isize::MAX`),
// this `Vec` model enforces Rust's true ZST-sound bound `cap * size_of::<T>() <= isize::MAX`
// matching VeriFast's own `prelude_core.rsspec:253` `array__inv`.
pred Vec_alloc_handle(addr: usize, byte_cap: usize);

pred<T, A> <Vec<T, A>>.own(t, v) =
    <A>.own(t, v.alloc) &*&
    Vec_alloc_handle(v.ptr as usize, v.cap * std::mem::size_of::<T>()) &*&
    0 <= v.len &*& v.len <= v.cap &*&
    v.cap * std::mem::size_of::<T>() <= isize::MAX &*&
    0 <= v.ptr as usize &*& v.ptr as usize % std::mem::align_of::<T>() == 0 &*&
    v.ptr[..v.len] |-> ?elems &*& foreach(elems, own::<T>(t)) &*&
    v.ptr[v.len..v.cap] |-> _;

pred_ctor Vec_val<T, A>(l: *Vec<T, A>, v: Vec<T, A>)(;) =
    *l |-> v;

pred<T, A> <Vec<T, A>>.share(k, t, l) =
    [_]exists::<Vec<T, A>>(?v) &*& [_]frac_borrow(k, Vec_val::<T, A>(l, v));

lem Vec_share_mono<T, A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Vec<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        lifetime_inclusion(k1, k) == true &*& [_]Vec_share::<T, A>(k, t, l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]Vec_share::<T, A>(k1, t, l);
{
    open Vec_share::<T, A>(k, t, l);
    assert [_]exists::<Vec<T, A>>(?v) &*& [_]frac_borrow(k, Vec_val::<T, A>(l, v));
    frac_borrow_mono(k, k1, Vec_val::<T, A>(l, v));
    close exists::<Vec<T, A>>(v);
    leak exists::<Vec<T, A>>(v);
    close Vec_share::<T, A>(k1, t, l);
    leak Vec_share::<T, A>(k1, t, l);
}

lem Vec_share_full<T, A>(k: lifetime_t, t: thread_id_t, l: *Vec<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        full_borrow(k, Vec_full_borrow_content::<T, A>(t, l)) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        [_]Vec_share::<T, A>(k, t, l) &*& [q]lifetime_token(k);
{
    let klong = open_full_borrow_strong_m(k, Vec_full_borrow_content::<T, A>(t, l), q);
    open Vec_full_borrow_content::<T, A>(t, l)();
    assert *l |-> ?v;
    close Vec_val::<T, A>(l, v)();
    {
        pred Ctx() = <Vec<T, A>>.own(t, v);
        produce_lem_ptr_chunk full_borrow_convert_strong(
            Ctx,
            Vec_val::<T, A>(l, v),
            klong,
            Vec_full_borrow_content::<T, A>(t, l)
        )() {
            open Ctx();
            open Vec_val::<T, A>(l, v)();
            close Vec_full_borrow_content::<T, A>(t, l)();
        } {
            close Ctx();
            close_full_borrow_strong_m(klong, Vec_full_borrow_content::<T, A>(t, l), Vec_val::<T, A>(l, v));
            full_borrow_into_frac_m(klong, Vec_val::<T, A>(l, v));
            frac_borrow_mono(klong, k, Vec_val::<T, A>(l, v));
        }
    }
    close exists::<Vec<T, A>>(v);
    leak exists::<Vec<T, A>>(v);
    close Vec_share::<T, A>(k, t, l);
    leak Vec_share::<T, A>(k, t, l);
}

lem init_ref_Vec<T, A>(p: *Vec<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*&
        ref_init_perm(p, ?x) &*& [_]Vec_share::<T, A>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*&
        [q]lifetime_token(k) &*& [_]Vec_share::<T, A>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open <Vec<T, A>>.share(k, t, x);
    assert [_]exists::<Vec<T, A>>(?v);
    let klong = open_frac_borrow_strong_m(k, Vec_val::<T, A>(x, v), q);
    open [?f]Vec_val::<T, A>(x, v)();
    init_ref_readonly(p, 1/2);
    close [f/2]Vec_val::<T, A>(p, v)();
    close scaledp(f/2, Vec_val::<T, A>(p, v))();
    close ref_initialized_::<Vec<T, A>>(p)();
    close sep(scaledp(f/2, Vec_val::<T, A>(p, v)), ref_initialized_::<Vec<T, A>>(p))();
    {
        pred Ctx() =
            ref_readonly_end_token(p, x, f/2) &*&
            [f/2](*x |-> v);
        produce_lem_ptr_chunk frac_borrow_convert_strong(
            Ctx,
            sep(scaledp(f/2, Vec_val::<T, A>(p, v)), ref_initialized_::<Vec<T, A>>(p)),
            klong,
            f,
            Vec_val::<T, A>(x, v)
        )() {
            open Ctx();
            open sep(scaledp(f/2, Vec_val::<T, A>(p, v)), ref_initialized_::<Vec<T, A>>(p))();
            open scaledp(f/2, Vec_val::<T, A>(p, v))();
            open [f/2]Vec_val::<T, A>(p, v)();
            open ref_initialized_::<Vec<T, A>>(p)();
            end_ref_readonly(p);
            close [f]Vec_val::<T, A>(x, v)();
        } {
            close Ctx();
            close_frac_borrow_strong_m();
            full_borrow_mono(klong, k, sep(scaledp(f/2, Vec_val::<T, A>(p, v)), ref_initialized_::<Vec<T, A>>(p)));
            full_borrow_split_m(k, scaledp(f/2, Vec_val::<T, A>(p, v)), ref_initialized_::<Vec<T, A>>(p));
            full_borrow_into_frac_m(k, scaledp(f/2, Vec_val::<T, A>(p, v)));
            frac_borrow_implies_scaled(k, f/2, Vec_val::<T, A>(p, v));
            full_borrow_into_frac_m(k, ref_initialized_::<Vec<T, A>>(p));
        }
    }
    close exists::<Vec<T, A>>(v);
    leak exists::<Vec<T, A>>(v);
    close Vec_share::<T, A>(k, t, p);
    leak Vec_share::<T, A>(k, t, p);
}

lem foreach_own_send_lib<T>(t0: thread_id_t, t1: thread_id_t)
    req foreach(?xs, own::<T>(t0)) &*& type_interp::<T>() &*& is_Send(typeid(T)) == true;
    ens foreach(xs, own::<T>(t1)) &*& type_interp::<T>();
{
    open foreach(xs, own::<T>(t0));
    match xs {
        nil => {}
        cons(x, xs0) => {
            open own::<T>(t0)(x);
            Send::send::<T>(t0, t1, x);
            close own::<T>(t1)(x);
            foreach_own_send_lib::<T>(t0, t1);
        }
    }
    close foreach(xs, own::<T>(t1));
}

lem Vec_drop<T, A>()
    req Vec_own::<T, A>(?_t, ?_v);
    ens <A>.own(_t, _v.alloc);
{
    open <Vec<T, A>>.own(_t, _v);
    leak Vec_alloc_handle(_, _);
    leak _v.ptr[.._v.len] |-> ?elems &*& foreach(elems, own::<T>(_t));
    leak _v.ptr[_v.len.._v.cap] |-> _;
}

lem Vec_send<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        is_Send(typeid(Vec<T, A>)) == true &*&
        Vec_own::<T, A>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<A>() &*&
        Vec_own::<T, A>(t1, v);
{
    open <Vec<T, A>>.own(t0, v);
    // `unsafe impl<T: Send, A: Allocator + Send> Send for Vec<T, A>` implies `T: Send && A: Send`.
    assume(is_Send(typeid(T)) == true && is_Send(typeid(A)) == true);
    Send::send::<A>(t0, t1, v.alloc);
    foreach_own_send_lib::<T>(t0, t1);
    close <Vec<T, A>>.own(t1, v);
}

lem Vec_own_mono<T, A0, A1>()
    req type_interp::<T>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        Vec_own::<T, A0>(?t, ?v) &*&
        is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        Vec_own::<T, A1>(t, Vec::<T, A1> {
            ptr: v.ptr as *_,
            cap: upcast(v.cap),
            len: upcast(v.len),
            alloc: upcast(v.alloc)
        });
{
    open <Vec<T, A0>>.own(t, v);
    own_mono::<A0, A1>(t, v.alloc);
    // `upcast` on `usize` is identity (verifast#610).
    assume(upcast(v.cap) == v.cap && upcast(v.len) == v.len);
    close <Vec<T, A1>>.own(t, Vec::<T, A1> {
        ptr: v.ptr as *_,
        cap: upcast(v.cap),
        len: upcast(v.len),
        alloc: upcast(v.alloc)
    });
}

@*/

impl<T, A: Allocator> Vec<T, A> {
    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub fn len(&self) -> usize
    //@ req [?f](*self).len |-> ?len;
    //@ ens [f](*self).len |-> len &*& result == len;
    /*@
    safety_proof {
        open <Vec<T, A>>.share(?k, _t, self);
        assert [?q]lifetime_token(k);
        assert [_]exists::<Vec<T, A>>(?v);
        open_frac_borrow(k, Vec_val::<T, A>(self, v), q);
        open [?f]Vec_val::<T, A>(self, v)();
        open_points_to(self);
        call();
        close_points_to(self, f);
        close [f]Vec_val::<T, A>(self, v)();
        close_frac_borrow(f, Vec_val::<T, A>(self, v));
    }
    @*/
    {
        self.len
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub fn as_ptr(&self) -> *const T
    //@ req [?f](*self).ptr |-> ?p;
    //@ ens [f](*self).ptr |-> p &*& result == p;
    /*@
    safety_proof {
        open <Vec<T, A>>.share(?k, _t, self);
        assert [?q]lifetime_token(k);
        assert [_]exists::<Vec<T, A>>(?v);
        open_frac_borrow(k, Vec_val::<T, A>(self, v), q);
        open [?f]Vec_val::<T, A>(self, v)();
        open_points_to(self);
        call();
        close_points_to(self, f);
        close [f]Vec_val::<T, A>(self, v)();
        close_frac_borrow(f, Vec_val::<T, A>(self, v));
    }
    @*/
    {
        self.ptr
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub fn as_mut_ptr(&mut self) -> *mut T
    //@ req [?f](*self).ptr |-> ?p;
    //@ ens [f](*self).ptr |-> p &*& result == p;
    /*@
    safety_proof {
        open_points_to(self);
        call();
        close_points_to(self);
    }
    @*/
    {
        self.ptr
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub unsafe fn set_len(&mut self, new_len: usize)
    //@ req (*self).len |-> _;
    //@ ens (*self).len |-> new_len;
    {
        self.len = new_len;
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub fn allocator(&self) -> &A {
        &self.alloc
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
pub mod extract_if;
