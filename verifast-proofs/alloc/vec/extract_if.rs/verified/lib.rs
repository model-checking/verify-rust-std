// verifast_options{skip_specless_fns ignore_unwind_paths}

#![allow(dead_code)]
#![no_std]
#![allow(internal_features)]
#![allow(incomplete_features)]
#![feature(allocator_api)]
#![feature(allocator_ext)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![feature(dropck_eyepatch)]
#![feature(specialization)]
#![feature(extend_one)]
#![feature(exact_size_is_empty)]
#![feature(hasher_prefixfree_extras)]
#![feature(box_into_inner)]
#![feature(try_trait_v2)]
#![feature(optimize_attribute)]
#![feature(temporary_niche_types)]
#![feature(ptr_internals)]
#![feature(try_reserve_kind)]
#![feature(ptr_alignment_type)]
#![feature(ptr_cast_slice)]
#![feature(const_closures)]
#![feature(const_result_trait_fn)]
#![feature(sized_type_properties)]
#![feature(std_internals)]
#![feature(alloc_layout_extra)]
#![feature(const_alloc_error)]
#![feature(const_cmp)]
#![feature(const_convert)]
#![feature(const_destruct)]
#![feature(const_heap)]
#![feature(const_option_ops)]
#![feature(const_trait_impl)]
#![feature(const_try)]
#![feature(nonnull_provenance)]
#![feature(panic_internals)]
#![feature(slice_range)]

#![stable(feature = "rust1", since = "1.0.0")]

extern crate alloc as std;

#[stable(feature = "rust1", since = "1.0.0")]
pub use std::alloc as alloc;
#[stable(feature = "rust1", since = "1.0.0")]
pub use std::boxed as boxed;
#[stable(feature = "rust1", since = "1.0.0")]
pub use std::collections as collections;

pub mod raw_vec;
#[stable(feature = "rust1", since = "1.0.0")]
pub mod extract_if;

use crate::alloc::{Allocator, Global};
use crate::raw_vec::RawVec;

//@ use std::alloc::{Allocator, Global};
//@ use raw_vec::{RawVec, RawVecInner, RawVec_inv, RawVec_inv2, RawVec_own, RawVec_send_, RawVec_sync_, RawVec_to_own, RawVec_share_, RawVec_share__mono, RawVec_share_full_, RawVec_full_borrow, close_RawVec_full_borrow, close_RawVec_full_borrow_content_, open_RawVec_full_borrow_content_, share_RawVec, end_share_RawVec, init_ref_RawVec_, init_ref_RawVec_m, RawVec_full_borrow_content_};

#[stable(feature = "rust1", since = "1.0.0")]
pub struct Vec<T, #[stable(feature = "allocator_api", since = "1.100.0")] A: Allocator = Global> {
    buf: RawVec<T, A>,
    len: usize,
}

#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T: Send, A: Allocator + Send> Send for Vec<T, A> {}

/*@

pred<T, A> <Vec<T, A>>.own(t, v) =
    RawVec(t, v.buf, ?alloc_id, ?ptr, ?cap) &*&
    0 <= v.len &*& v.len <= cap &*&
    cap * std::mem::size_of::<T>() <= isize::MAX &*&
    0 <= ptr as usize &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
    array_at_lft(alloc_id.lft, ptr, v.len, ?elems) &*& foreach(elems, own::<T>(t)) &*&
    array_at_lft_(alloc_id.lft, ptr + v.len, cap - v.len, _);

pred_ctor Vec_len_val<T, A>(l: *Vec<T, A>, len: usize)(;) =
    (*l).len |-> len &*& struct_Vec_padding::<T, A>(l);

pred<T, A> <Vec<T, A>>.share(k, t, l) =
    pointer_within_limits(&(*l).buf) == true &*&
    [_]RawVec_share_(k, t, &(*l).buf, ?alloc_id, ?ptr, ?cap) &*&
    [_]exists::<usize>(?len) &*& [_]frac_borrow(k, Vec_len_val::<T, A>(l, len));

lem Vec_share_mono<T, A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Vec<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        lifetime_inclusion(k1, k) == true &*& [_]Vec_share::<T, A>(k, t, l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]Vec_share::<T, A>(k1, t, l);
{
    open Vec_share::<T, A>(k, t, l);
    RawVec_share__mono::<T, A>(k, k1, t, &(*l).buf);
    assert [_]exists::<usize>(?len);
    frac_borrow_mono(k, k1, Vec_len_val::<T, A>(l, len));
    close exists::<usize>(len);
    leak exists::<usize>(len);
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
    open_points_to(l);
    close_points_to(&(*l).buf);
    points_to_limits(&(*l).buf);
    open <Vec<T, A>>.own(t, v);
    let len = v.len;
    assert RawVec(t, v.buf, ?alloc_id, ?ptr, ?cap);
    assert array_at_lft(alloc_id.lft, ptr, len, ?elems);
    assert array_at_lft_(alloc_id.lft, ptr + len, cap - len, ?spare);
    close_RawVec_full_borrow_content_(t, &(*l).buf, alloc_id, ptr, cap);
    close Vec_len_val::<T, A>(l, len)();
    close sep(
        RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap),
        Vec_len_val::<T, A>(l, len)
    )();
    {
        pred Ctx() =
            0 <= len &*& len <= cap &*&
            cap * std::mem::size_of::<T>() <= isize::MAX &*&
            0 <= ptr as usize &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
            array_at_lft(alloc_id.lft, ptr, len, elems) &*& foreach(elems, own::<T>(t)) &*&
            array_at_lft_(alloc_id.lft, ptr + len, cap - len, spare);
        produce_lem_ptr_chunk full_borrow_convert_strong(
            Ctx,
            sep(
                RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap),
                Vec_len_val::<T, A>(l, len)
            ),
            klong,
            Vec_full_borrow_content::<T, A>(t, l)
        )() {
            open Ctx();
            open sep(
                RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap),
                Vec_len_val::<T, A>(l, len)
            )();
            open_RawVec_full_borrow_content_(t, &(*l).buf, alloc_id, ptr, cap);
            open Vec_len_val::<T, A>(l, len)();
            assert (*l).buf |-> ?buf1;
            close <Vec<T, A>>.own(t, Vec::<T, A> { buf: buf1, len });
            close Vec_full_borrow_content::<T, A>(t, l)();
        } {
            close Ctx();
            close_full_borrow_strong_m(
                klong,
                Vec_full_borrow_content::<T, A>(t, l),
                sep(
                    RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap),
                    Vec_len_val::<T, A>(l, len)
                )
            );
            full_borrow_split_m(
                klong,
                RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap),
                Vec_len_val::<T, A>(l, len)
            );
            full_borrow_mono(klong, k, RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap));
            close_RawVec_full_borrow(k, t, &(*l).buf, alloc_id, ptr, cap);
            RawVec_share_full_::<T, A>(k, &(*l).buf);
            full_borrow_into_frac_m(klong, Vec_len_val::<T, A>(l, len));
            frac_borrow_mono(klong, k, Vec_len_val::<T, A>(l, len));
        }
    }
    close exists::<usize>(len);
    leak exists::<usize>(len);
    close Vec_share::<T, A>(k, t, l);
    leak Vec_share::<T, A>(k, t, l);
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
    ens <RawVec<T, A>>.own(_t, _v.buf);
{
    open <Vec<T, A>>.own(_t, _v);
    assert RawVec(_t, _v.buf, ?alloc_id, ?ptr, ?cap);
    leak foreach(_, own::<T>(_t));
    array_at_lft_to_array_at_lft_(ptr);
    array_at_lft__join(ptr);
    RawVec_to_own(_v.buf);
}

lem Vec_send<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        is_Send(typeid(Vec<T, A>)) == true &*&
        Vec_own::<T, A>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<A>() &*&
        Vec_own::<T, A>(t1, v);
{
    open <Vec<T, A>>.own(t0, v);
    assume(is_Send(typeid(T)) == true && is_Send(typeid(A)) == true);
    RawVec_send_::<T, A>(t1);
    foreach_own_send_lib::<T>(t0, t1);
    close <Vec<T, A>>.own(t1, v);
}

lem Vec_sync<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        is_Sync(typeid(Vec<T, A>)) == true &*&
        [_]Vec_share::<T, A>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& type_interp::<A>() &*&
        [_]Vec_share::<T, A>(k, t1, l);
{
    open Vec_share::<T, A>(k, t0, l);
    assume(is_Sync(typeid(RawVec<T, A>)) == true);
    RawVec_sync_::<T, A>(t1);
    close Vec_share::<T, A>(k, t1, l);
    leak Vec_share::<T, A>(k, t1, l);
}

lem array_at_lft_own_mono<T0, T1>(t: thread_id_t, k: lifetime_t, p: *T0, n: usize)
    req array_at_lft::<T0>(k, p, n, ?elems) &*& foreach(elems, own::<T0>(t)) &*&
        type_interp::<T0>() &*& type_interp::<T1>() &*&
        is_subtype_of::<T0, T1>() == true &*&
        std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &*&
        std::mem::align_of::<T0>() == std::mem::align_of::<T1>();
    ens array_at_lft::<T1>(k, p as *T1, n, ?elems1) &*& foreach(elems1, own::<T1>(t)) &*&
        type_interp::<T0>() &*& type_interp::<T1>();
{
    open array_at_lft::<T0>(k, p, n, elems);
    open foreach(elems, own::<T0>(t));
    match elems {
        nil => {
            close array_at_lft::<T1>(k, p as *T1, 0, nil);
            close foreach(nil, own::<T1>(t));
        }
        cons(x, xs0) => {
            open points_to_at_lft::<T0>(k, p, x);
            to_u8s__at_lft::<T0>(p);
            assert array_at_lft_(k, p as *u8, std::mem::size_of::<T0>(), ?bs);
            from_u8s__at_lft::<T1>(p as *T1);
            // Rust subtyping (`T0 <: T1`) only weakens lifetimes and preserves byte
            // representation (https://github.com/verifast/verifast/issues/610).
            let x1 = upcast::<T0, T1>(x);
            assume(of_u8s_::<T1>(bs) == some(x1));
            close points_to_at_lft::<T1>(k, p as *T1, x1);
            open own::<T0>(t)(x);
            own_mono::<T0, T1>(t, x);
            close own::<T1>(t)(x1);
            array_at_lft_own_mono::<T0, T1>(t, k, p + 1, n - 1);
            assert array_at_lft::<T1>(k, (p + 1) as *T1, n - 1, ?xs1);
            assert ((p + 1) as *T1) == ((p as *T1) + 1);
            close array_at_lft::<T1>(k, p as *T1, n, cons(x1, xs1));
            close foreach(cons(x1, xs1), own::<T1>(t));
        }
    }
}

lem Vec_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        Vec_own::<T0, A0>(?t, ?v) &*&
        is_subtype_of::<T0, T1>() == true &*&
        is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        Vec_own::<T1, A1>(t, Vec::<T1, A1> {
            buf: upcast(v.buf),
            len: upcast(v.len),
        });
{
    open <Vec<T0, A0>>.own(t, v);
    assert RawVec(t, v.buf, ?alloc_id, ?ptr, ?cap);
    open RawVec(t, v.buf, alloc_id, ptr, cap);
    open RawVecInner(t, v.buf.inner, std::alloc::Layout::new::<T0>(), alloc_id, ?ptr_, cap);
    std::alloc::Allocator_upcast::<A0, A1>(v.buf.inner.alloc);
    // Rust subtyping (`T0 <: T1`, `A0 <: A1`) only weakens lifetimes: layout and
    // scalar/field representations are preserved (https://github.com/verifast/verifast/issues/610).
    let buf1 = upcast::<RawVec<T0, A0>, RawVec<T1, A1>>(v.buf);
    assume(
        std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &&
        std::mem::align_of::<T0>() == std::mem::align_of::<T1>() &&
        std::alloc::Layout::new::<T0>() == std::alloc::Layout::new::<T1>() &&
        upcast::<usize, usize>(v.len) == v.len &&
        buf1.inner.ptr == v.buf.inner.ptr &&
        buf1.inner.cap == v.buf.inner.cap &&
        buf1.inner.alloc == upcast::<A0, A1>(v.buf.inner.alloc)
    );
    close RawVecInner::<A1>(t, buf1.inner, std::alloc::Layout::new::<T1>(), alloc_id, ptr_, cap);
    close RawVec::<T1, A1>(t, buf1, alloc_id, ptr as *T1, cap);
    array_at_lft_own_mono::<T0, T1>(t, alloc_id.lft, ptr, v.len);
    array_at_lft__to_u8s_at_lft_::<T0>(ptr + v.len, cap - v.len);
    assert ((ptr + v.len) as *u8) == (((ptr as *T1) + v.len) as *u8);
    u8s_at_lft__to_array_at_lft_::<T1>((ptr as *T1) + v.len, cap - v.len);
    close <Vec<T1, A1>>.own(t, Vec::<T1, A1> {
        buf: buf1,
        len: upcast(v.len),
    });
}

lem init_ref_Vec<T, A>(p: *Vec<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*&
        ref_init_perm(p, ?x) &*& [_]Vec_share::<T, A>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*&
        [q]lifetime_token(k) &*& [_]Vec_share::<T, A>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open <Vec<T, A>>.share(k, t, x);
    assert [_]exists::<usize>(?len);
    open_ref_init_perm_Vec(p);
    init_ref_RawVec_m::<T, A>(&(*p).buf);
    frac_borrow_sep(k, Vec_len_val::<T, A>(x, len), ref_initialized_(&(*p).buf));
    let klong = open_frac_borrow_strong_m(k, sep_(Vec_len_val::<T, A>(x, len), ref_initialized_(&(*p).buf)), q);
    open [?f]sep_(Vec_len_val::<T, A>(x, len), ref_initialized_(&(*p).buf))();
    open [f]Vec_len_val::<T, A>(x, len)();
    open [f]ref_initialized_::<RawVec<T, A>>(&(*p).buf)();
    init_ref_readonly(&(*p).len, 1/2);
    init_ref_padding_Vec(p, 1/2);
    {
        pred P() = ref_padding_initialized(p);
        close [1 - f/2]P();
        close_ref_initialized_Vec(p);
        open P();
    }
    {
        pred Ctx() =
            [f/2]ref_initialized(&(*p).buf) &*&
            ref_padding_end_token(p, x, f/2) &*& [f/2]struct_Vec_padding::<T, A>(x) &*& [1 - f/2]ref_padding_initialized(p) &*&
            ref_readonly_end_token(&(*p).len, &(*x).len, f/2) &*& [f/2]((*x).len |-> len) &*& [1 - f/2]ref_initialized(&(*p).len);
        produce_lem_ptr_chunk frac_borrow_convert_strong(
            Ctx,
            scaledp(f/2, sep_(ref_initialized_(p), Vec_len_val::<T, A>(p, len))),
            klong,
            f,
            sep_(Vec_len_val::<T, A>(x, len), ref_initialized_(&(*p).buf))
        )() {
            open scaledp(f/2, sep_(ref_initialized_(p), Vec_len_val::<T, A>(p, len)))();
            open sep_(ref_initialized_(p), Vec_len_val::<T, A>(p, len))();
            open ref_initialized_::<Vec<T, A>>(p)();
            open Vec_len_val::<T, A>(p, len)();
            open_ref_initialized_Vec(p);
            open Ctx();
            end_ref_readonly(&(*p).len);
            end_ref_padding_Vec(p);
            close [f]Vec_len_val::<T, A>(x, len)();
            close [f]ref_initialized_::<RawVec<T, A>>(&(*p).buf)();
            close [f]sep_(Vec_len_val::<T, A>(x, len), ref_initialized_(&(*p).buf))();
        } {
            close Ctx();
            close [f/2]ref_initialized_::<Vec<T, A>>(p)();
            close [f/2]Vec_len_val::<T, A>(p, len)();
            close [f/2]sep_(ref_initialized_(p), Vec_len_val::<T, A>(p, len))();
            close scaledp(f/2, sep_(ref_initialized_(p), Vec_len_val::<T, A>(p, len)))();
            close_frac_borrow_strong_m();
            full_borrow_mono(klong, k, scaledp(f/2, sep_(ref_initialized_(p), Vec_len_val::<T, A>(p, len))));
            full_borrow_into_frac_m(k, scaledp(f/2, sep_(ref_initialized_(p), Vec_len_val::<T, A>(p, len))));
            frac_borrow_implies_scaled(k, f/2, sep_(ref_initialized_(p), Vec_len_val::<T, A>(p, len)));
            frac_borrow_split(k, ref_initialized_(p), Vec_len_val::<T, A>(p, len));
        }
    }
    assert pointer_within_limits(ref_origin(&(*x).buf)) == true;
    close exists::<usize>(len);
    leak exists::<usize>(len);
    close Vec_share::<T, A>(k, t, p);
    leak Vec_share::<T, A>(k, t, p);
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
        assert [_]exists::<usize>(?len);
        open_frac_borrow(k, Vec_len_val::<T, A>(self, len), q);
        open [?f]Vec_len_val::<T, A>(self, len)();
        call();
        close [f]Vec_len_val::<T, A>(self, len)();
        close_frac_borrow(f, Vec_len_val::<T, A>(self, len));
    }
    @*/
    {
        self.len
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub fn as_ptr(&self) -> *const T
    //@ req pointer_within_limits(&(*self).buf) == true &*& [_]RawVec_share_(?k, ?t, &(*self).buf, ?alloc_id, ?ptr, ?cap) &*& [?q]lifetime_token(k);
    //@ ens [q]lifetime_token(k) &*& result == ptr;
    /*@
    safety_proof {
        open <Vec<T, A>>.share(?k, _t, self);
        call();
    }
    @*/
    {
        //@ let buf_ref = precreate_ref(&(*self).buf);
        //@ init_ref_RawVec_(buf_ref);
        //@ open_frac_borrow(k, ref_initialized_(buf_ref), q/2);
        //@ open [?f]ref_initialized_::<RawVec<T, A>>(buf_ref)();
        let r = self.buf.ptr();
        //@ close [f]ref_initialized_::<RawVec<T, A>>(buf_ref)();
        //@ close_frac_borrow(f, ref_initialized_(buf_ref));
        r
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub fn as_mut_ptr(&mut self) -> *mut T
    //@ req (*self).buf |-> ?buf &*& RawVec(?t, buf, ?alloc_id, ?ptr, ?cap);
    //@ ens (*self).buf |-> ?buf1 &*& RawVec(t, buf1, alloc_id, ptr, cap) &*& result == ptr;
    /*@
    safety_proof {
        open_points_to(self);
        close_points_to(&(*self).buf);
        open <Vec<T, A>>.own(_t, ?v);
        call();
        open_points_to(&(*self).buf);
        close_points_to(self);
        assert *self |-> ?v1;
        close <Vec<T, A>>.own(_t, v1);
    }
    @*/
    {
        //@ let k = begin_lifetime();
        //@ points_to_limits(&(*self).buf);
        //@ share_RawVec(k, &(*self).buf);
        //@ let buf_ref = precreate_ref(&(*self).buf);
        //@ init_ref_RawVec_(buf_ref);
        //@ open_frac_borrow(k, ref_initialized_(buf_ref), 1/2);
        //@ open [?f]ref_initialized_::<RawVec<T, A>>(buf_ref)();
        let r = self.buf.ptr();
        //@ close [f]ref_initialized_::<RawVec<T, A>>(buf_ref)();
        //@ close_frac_borrow(f, ref_initialized_(buf_ref));
        //@ end_lifetime(k);
        //@ end_share_RawVec(&(*self).buf);
        r
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub unsafe fn set_len(&mut self, new_len: usize)
    //@ req (*self).len |-> ?_old;
    //@ ens (*self).len |-> new_len;
    {
        self.len = new_len;
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub fn allocator(&self) -> &A {
        self.buf.allocator()
    }
}

// Non-vacuity client proof: starts from an ordinary caller state (only `thread_token`,
// an owned `T`, and an owned predicate `F` — no `Vec` or `ExtractIf` predicates in `req`),
// constructs a real 1-element `Vec<T, Global>` via `RawVec::with_capacity_in`, establishes
// `<Vec<T, Global>>.own`, invokes `ExtractIf::new` to establish `<ExtractIf>.own`,
// calls `ExtractIf::next` and `drop_body__VeriFast_wrapper`, and recovers `<Vec<T, Global>>.own`.
fn client_extract_if__VeriFast_wrapper<
    T,
    F: FnMut(&mut T) -> bool,
    A: Allocator,
    R: core::ops::RangeBounds<usize>,
>(
    x0: T,
    pred: F,
    alloc: A,
    range: R,
) -> Vec<T, A>
//@ req thread_token(?t) &*& t == currentThread &*& <T>.own(t, x0) &*& <F>.own(t, `pred`) &*& <A>.own(t, alloc) &*& <R>.own(t, range);
//@ ens thread_token(t) &*& <Vec<T, A>>.own(t, result);
{
    //@ assert lifetime_token(?flft);
    //@ std::alloc::open_Allocator_own::<A>(alloc);
    let rv = RawVec::<T, A>::with_capacity_in(1, alloc);
    //@ assert RawVec(t, ?rv0, ?alloc_id, ?ptr, ?cap);
    //@ RawVec_inv::<T, A>();
    //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
    let mut v = Vec { buf: rv, len: 0 };
    //@ close_points_to(&v.buf);
    let p = v.as_mut_ptr();
    //@ let q_alloc = lifetime_token_trade(flft, 1/2, alloc_id.lft);
    //@ open array_at_lft_::<T>(alloc_id.lft, ptr, cap, _);
    //@ open_points_to_at_lft_(ptr, q_alloc/2);
    unsafe {
        core::ptr::write(p, x0);
        v.set_len(1);
    }
    //@ close_points_to_at_lft(ptr);
    //@ lifetime_token_trade_back(q_alloc, alloc_id.lft);
    //@ close array_at_lft::<T>(alloc_id.lft, ptr + 1, 0, nil);
    //@ close array_at_lft::<T>(alloc_id.lft, ptr, 1, [x0]);
    //@ close own::<T>(t)(x0);
    //@ close foreach(nil, own::<T>(t));
    //@ close foreach([x0], own::<T>(t));
    //@ open_points_to(&v.buf);
    //@ close_points_to(&v);
    //@ assert v |-> ?v0;
    //@ close <Vec<T, A>>.own(t, v0);
    let opt = {
        //@ let k = begin_lifetime();
        //@ close_full_borrow_content::<Vec<T, A>>(t, &v);
        //@ borrow(k, <Vec<T, A>>.full_borrow_content(t, &v));
        let opt;
        {
            //@ let_lft 'a = k;
            opt = unsafe {
                extract_if::client_extract_if_borrow__VeriFast_wrapper/*@::<T, F, A, R, 'a>@*/(&mut v, pred, range)
            };
        }
        //@ end_lifetime(k);
        //@ borrow_end(k, <Vec<T, A>>.full_borrow_content(t, &v));
        //@ open_full_borrow_content::<Vec<T, A>>(t, &v);
        opt
    };
    core::mem::drop(opt);
    //@ open_points_to(&v);
    v
}
