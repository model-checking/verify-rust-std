use core::iter::{
    FusedIterator, InPlaceIterable, SourceIter, TrustedFused, TrustedLen,
    TrustedRandomAccessNoCoerce,
};
#[cfg(kani)]
use core::kani;
use core::marker::PhantomData;
use core::mem::{ManuallyDrop, MaybeUninit, SizedTypeProperties};
use core::num::NonZero;
#[cfg(not(no_global_oom_handling))]
use core::ops::Deref;
use core::panic::UnwindSafe;
use core::ptr::{self, NonNull};
use core::{array, fmt, slice};

use safety::requires;

#[cfg(not(no_global_oom_handling))]
use super::AsVecIntoIter;
use crate::alloc::{Allocator, Global};
#[cfg(not(no_global_oom_handling))]
use crate::collections::VecDeque;
use crate::raw_vec::RawVec;

//@ use std::alloc::{Allocator, alloc_id_t, alloc_block_in, Layout};
//@ use std::ptr::{NonNull, NonNull_as_ptr_nonnull};
//@ use std::option::{Option, Option::None, Option::Some};
//@ use std::ops::ControlFlow;
//@ use raw_vec::{RawVec, RawVec_to_own, RawVec_inv, share_RawVec, end_share_RawVec, init_ref_RawVec_};
//@ use collections::VecDeque;

macro non_null {
    (mut $place:expr, $t:ident) => {{
        #![allow(unused_unsafe)] // we're sometimes used within an unsafe block
        // ignore-tidy-undocumented-unsafe
        unsafe { &mut *((&raw mut $place) as *mut NonNull<$t>) }
    }},
    ($place:expr, $t:ident) => {{
        #![allow(unused_unsafe)] // we're sometimes used within an unsafe block
        // ignore-tidy-undocumented-unsafe
        unsafe { *((&$place as *const *const $t) as *const NonNull<$t>) }
    }},
}

/// An iterator that moves out of a vector.
///
/// This `struct` is created by the `into_iter` method on [`Vec`](super::Vec)
/// (provided by the [`IntoIterator`] trait).
///
/// # Example
///
/// ```
/// let v = vec![0, 1, 2];
/// let iter: std::vec::IntoIter<_> = v.into_iter();
/// ```
#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_insignificant_dtor]
pub struct IntoIter<
    T,
    #[stable(feature = "vec_into_iter_allocator", since = "1.101.0")] A: Allocator = Global,
> {
    pub(super) buf: NonNull<T>,
    pub(super) phantom: PhantomData<T>,
    pub(super) cap: usize,
    // the drop impl reconstructs a RawVec from buf, cap and alloc
    // to avoid dropping the allocator twice we need to wrap it into ManuallyDrop
    pub(super) alloc: ManuallyDrop<A>,
    pub(super) ptr: NonNull<T>,
    /// If T is a ZST, this is actually ptr+len. This encoding is picked so that
    /// ptr == end is a quick test for the Iterator being empty, that works
    /// for both ZST and non-ZST.
    /// For non-ZSTs the pointer is treated as `NonNull<T>`
    pub(super) end: *const T,
}

/*@

lem wrapping_sub_usize_zero(a: usize, b: usize)
    req 0 <= a &*& a <= usize::MAX &*& 0 <= b &*& b <= usize::MAX;
    ens (std::num::wrapping_sub_usize(a, b) == 0) == (a == b);
{
}

lem wrapping_sub_usize_dec(a: usize, b: usize)
    req 0 <= a &*& a <= usize::MAX &*& 0 <= b &*& b <= usize::MAX &*& a != b;
    ens std::num::wrapping_sub_usize(std::num::wrapping_sub_usize(a, 1), b) == std::num::wrapping_sub_usize(a, b) - 1;
{
}

lem wrapping_sub_usize_sub(a: usize, b: usize, n: usize)
    req 0 <= a &*& a <= usize::MAX &*& 0 <= b &*& b <= usize::MAX &*& 0 <= n &*& n <= std::num::wrapping_sub_usize(a, b);
    ens std::num::wrapping_sub_usize(std::num::wrapping_sub_usize(a, n), b) == std::num::wrapping_sub_usize(a, b) - n;
{
}

lem foreach_own_send<T>(t0: thread_id_t, t1: thread_id_t)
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
            foreach_own_send::<T>(t0, t1);
        }
    }
    close foreach(xs, own::<T>(t1));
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

lem foreach_snoc_inv<T>(xs: list<T>, x: T, p: pred(T))
    req foreach(append(xs, [x]), p);
    ens foreach(xs, p) &*& p(x);
{
    match xs {
        nil => {
            open foreach([x], p);
            open foreach(nil, p);
            close foreach(nil, p);
        }
        cons(h, t) => {
            open foreach(cons(h, append(t, [x])), p);
            foreach_snoc_inv(t, x, p);
            close foreach(cons(h, t), p);
        }
    }
}

lem list_split_last<T>(xs: list<T>)
    req length(xs) > 0;
    ens xs == append(take(length(xs) - 1, xs), [nth(length(xs) - 1, xs)]) &*& length(take(length(xs) - 1, xs)) == length(xs) - 1;
{
    match xs {
        nil => {}
        cons(h, t) => {
            if length(t) == 0 {
                match t {
                    nil => {}
                    cons(h1, t1) => {}
                }
            } else {
                list_split_last(t);
            }
        }
    }
}

pred IntoIter_non_zst_buf<T, A>(t: thread_id_t, buf: NonNull<T>, cap: usize, alloc_id: alloc_id_t, ptr: NonNull<T>, end: *T, adv: usize, end_idx: usize, elems: list<T>) =
    0 <= adv &*& adv <= end_idx &*& end_idx <= cap &*&
    cap * std::mem::size_of::<T>() <= isize::MAX &*&
    if cap == 0 {
        true
    } else {
        Layout::new::<T>().repeat(cap) == some(pair(?allocLayout, ?stride)) &*&
        alloc_block_in(alloc_id, buf.as_ptr() as *u8, allocLayout)
    } &*&
    ptr.as_ptr() == buf.as_ptr() + adv &*&
    end == buf.as_ptr() + end_idx &*&
    end != 0 &*& pointer_within_limits(end) == true &*&
    array_at_lft_(alloc_id.lft, buf.as_ptr(), adv, _) &*&
    array_at_lft(alloc_id.lft, ptr.as_ptr(), end_idx - adv, elems) &*&
    foreach(elems, own::<T>(t)) &*&
    array_at_lft_(alloc_id.lft, buf.as_ptr() + end_idx, cap - end_idx, _);

pred<T, A> <IntoIter<T, A>>.own(t, it) =
    Allocator(t, it.alloc, ?alloc_id) &*&
    it.buf.as_ptr() as usize % std::mem::align_of::<T>() == 0 &*&
    pointer_within_limits(it.buf.as_ptr()) == true &*&
    0 <= (it.end as usize) &*& (it.end as usize) <= usize::MAX &*&
    (it.end as pointer) == pointer_ctor((it.ptr.as_ptr() as pointer).provenance, it.end as usize, pointer_metadata_none) &*&
    if std::mem::size_of::<T>() == 0 {
        it.ptr == it.buf &*&
        std::num::wrapping_sub_usize(it.end as usize, it.ptr.as_ptr() as usize) <= it.cap &*&
        (it.cap == 0 || it.cap == usize::MAX) &*&
        array_at_lft(alloc_id.lft, it.ptr.as_ptr(), std::num::wrapping_sub_usize(it.end as usize, it.ptr.as_ptr() as usize), ?elems) &*&
        foreach(elems, own::<T>(t))
    } else {
        IntoIter_non_zst_buf::<T, A>(t, it.buf, it.cap, alloc_id, it.ptr, it.end, ?adv, ?end_idx, ?elems)
    };

pred IntoIter_own_len<T, A>(t: thread_id_t, it: IntoIter<T, A>, len: usize) =
    Allocator(t, it.alloc, ?alloc_id) &*&
    it.buf.as_ptr() as usize % std::mem::align_of::<T>() == 0 &*&
    pointer_within_limits(it.buf.as_ptr()) == true &*&
    0 <= (it.end as usize) &*& (it.end as usize) <= usize::MAX &*&
    (it.end as pointer) == pointer_ctor((it.ptr.as_ptr() as pointer).provenance, it.end as usize, pointer_metadata_none) &*&
    if std::mem::size_of::<T>() == 0 {
        it.ptr == it.buf &*&
        len == std::num::wrapping_sub_usize(it.end as usize, it.ptr.as_ptr() as usize) &*&
        len <= it.cap &*&
        (it.cap == 0 || it.cap == usize::MAX) &*&
        array_at_lft(alloc_id.lft, it.ptr.as_ptr(), len, ?elems) &*&
        foreach(elems, own::<T>(t))
    } else {
        IntoIter_non_zst_buf::<T, A>(t, it.buf, it.cap, alloc_id, it.ptr, it.end, ?adv, ?end_idx, ?elems) &*&
        len == end_idx - adv
    };

lem IntoIter_own_to_len<T, A>(t: thread_id_t, it: IntoIter<T, A>) -> usize
    req <IntoIter<T, A>>.own(t, it);
    ens IntoIter_own_len::<T, A>(t, it, result);
{
    open <IntoIter<T, A>>.own(t, it);
    if std::mem::size_of::<T>() == 0 {
        let len = std::num::wrapping_sub_usize(it.end as usize, it.ptr.as_ptr() as usize);
        close IntoIter_own_len::<T, A>(t, it, len);
        return len;
    } else {
        assert Allocator(t, it.alloc, ?alloc_id);
        open IntoIter_non_zst_buf::<T, A>(t, it.buf, it.cap, alloc_id, it.ptr, it.end, ?adv, ?end_idx, ?elems);
        close IntoIter_non_zst_buf::<T, A>(t, it.buf, it.cap, alloc_id, it.ptr, it.end, adv, end_idx, elems);
        let len = end_idx - adv;
        close IntoIter_own_len::<T, A>(t, it, len);
        return len;
    }
}

lem IntoIter_len_to_own<T, A>(t: thread_id_t, it: IntoIter<T, A>, len: usize)
    req IntoIter_own_len::<T, A>(t, it, len);
    ens <IntoIter<T, A>>.own(t, it);
{
    open IntoIter_own_len::<T, A>(t, it, len);
    close <IntoIter<T, A>>.own(t, it);
}

lem IntoIter_send<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        is_Send(typeid(IntoIter<T, A>)) == true &*&
        IntoIter_own::<T, A>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<A>() &*&
        IntoIter_own::<T, A>(t1, v);
{
    open <IntoIter<T, A>>.own(t0, v);
    assume(is_Send(typeid(T)) == true && is_Send(typeid(A)) == true);
    std::alloc::Allocator_send(t1, v.alloc);
    if std::mem::size_of::<T>() == 0 {
        foreach_own_send::<T>(t0, t1);
    } else {
        open IntoIter_non_zst_buf::<T, A>(t0, v.buf, v.cap, ?alloc_id, v.ptr, v.end, ?adv, ?end_idx, ?elems);
        foreach_own_send::<T>(t0, t1);
        close IntoIter_non_zst_buf::<T, A>(t1, v.buf, v.cap, alloc_id, v.ptr, v.end, adv, end_idx, elems);
    }
    close <IntoIter<T, A>>.own(t1, v);
}

lem IntoIter_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        IntoIter_own::<T0, A0>(?t, ?v) &*&
        is_subtype_of::<T0, T1>() == true &*&
        is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        IntoIter_own::<T1, A1>(t, IntoIter::<T1, A1> {
            buf: upcast(v.buf),
            cap: upcast(v.cap),
            alloc: upcast(v.alloc),
            ptr: upcast(v.ptr),
            end: v.end as *T1,
        });
{
    open <IntoIter<T0, A0>>.own(t, v);
    assert Allocator(t, v.alloc, ?alloc_id);
    std::alloc::Allocator_upcast::<A0, A1>(v.alloc);
    std::ptr::NonNull_upcast::<T0, T1>(v.buf);
    std::ptr::NonNull_upcast::<T0, T1>(v.ptr);
    std::ptr::NonNull_Sized_as_ptr(v.ptr);
    assume(
        std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &&
        std::mem::align_of::<T0>() == std::mem::align_of::<T1>() &&
        Layout::new::<T0>() == Layout::new::<T1>() &&
        upcast::<usize, usize>(v.cap) == v.cap
    );
    if std::mem::size_of::<T0>() == 0 {
        array_at_lft_own_mono::<T0, T1>(t, alloc_id.lft, v.ptr.as_ptr(), std::num::wrapping_sub_usize(v.end as usize, v.ptr.as_ptr() as usize));
    } else {
        open IntoIter_non_zst_buf::<T0, A0>(t, v.buf, v.cap, alloc_id, v.ptr, v.end, ?adv, ?end_idx, ?elems);
        array_at_lft__to_u8s_at_lft_::<T0>(v.buf.as_ptr(), adv);
        u8s_at_lft__to_array_at_lft_::<T1>(v.buf.as_ptr() as *T1, adv);
        array_at_lft_own_mono::<T0, T1>(t, alloc_id.lft, v.ptr.as_ptr(), end_idx - adv);
        array_at_lft__to_u8s_at_lft_::<T0>(v.buf.as_ptr() + end_idx, v.cap - end_idx);
        assert ((v.buf.as_ptr() + end_idx) as *u8) == (((v.buf.as_ptr() as *T1) + end_idx) as *u8);
        u8s_at_lft__to_array_at_lft_::<T1>((v.buf.as_ptr() as *T1) + end_idx, v.cap - end_idx);
        close IntoIter_non_zst_buf::<T1, A1>(t, upcast(v.buf), upcast(v.cap), alloc_id, upcast(v.ptr), v.end as *T1, adv, end_idx, _);
    }
    close <IntoIter<T1, A1>>.own(t, IntoIter::<T1, A1> {
        buf: upcast(v.buf),
        cap: upcast(v.cap),
        alloc: upcast(v.alloc),
        ptr: upcast(v.ptr),
        end: v.end as *T1,
    });
}

pred IntoIter_raw_buf<T, A>(t: thread_id_t, it: IntoIter<T, A>) =
    Allocator(t, it.alloc, ?alloc_id) &*&
    it.buf.as_ptr() as usize % std::mem::align_of::<T>() == 0 &*&
    pointer_within_limits(it.buf.as_ptr()) == true &*&
    if std::mem::size_of::<T>() == 0 {
        true
    } else {
        it.cap * std::mem::size_of::<T>() <= isize::MAX &*&
        (if it.cap == 0 {
            true
        } else {
            Layout::new::<T>().repeat(it.cap) == some(pair(?allocLayout, ?stride)) &*&
            alloc_block_in(alloc_id, it.buf.as_ptr() as *u8, allocLayout)
        }) &*&
        array_at_lft_(alloc_id.lft, it.buf.as_ptr(), it.cap, _)
    };

lem IntoIter_own_to_raw_buf<T, A>(t: thread_id_t, it: IntoIter<T, A>)
    req <IntoIter<T, A>>.own(t, it);
    ens IntoIter_raw_buf::<T, A>(t, it);
{
    open <IntoIter<T, A>>.own(t, it);
    assert Allocator(t, it.alloc, ?alloc_id);
    if std::mem::size_of::<T>() == 0 {
        assert array_at_lft(alloc_id.lft, it.ptr.as_ptr(), ?len, ?elems);
        leak foreach(elems, own::<T>(t));
        leak array_at_lft(alloc_id.lft, it.ptr.as_ptr(), len, elems);
    } else {
        open IntoIter_non_zst_buf::<T, A>(t, it.buf, it.cap, alloc_id, it.ptr, it.end, ?adv, ?end_idx, ?elems);
        leak foreach(elems, own::<T>(t));
        array_at_lft_to_array_at_lft_::<T>(it.ptr.as_ptr());
        array_at_lft__join::<T>(it.buf.as_ptr() + adv);
        array_at_lft__join::<T>(it.buf.as_ptr());
    }
    close IntoIter_raw_buf::<T, A>(t, it);
}

lem zst_array_at_lft_move<T>(elems: list<T>, k: lifetime_t, src: *T, dst: *T, n: usize)
    req array_at_lft::<T>(k, src, n, elems) &*&
        std::mem::size_of::<T>() == 0 &*&
        dst as usize % std::mem::align_of::<T>() == 0 &*&
        pointer_within_limits(dst) == true;
    ens array_at_lft::<T>(k, dst, n, elems);
{
    open array_at_lft::<T>(k, src, n, elems);
    match elems {
        nil => {
            close array_at_lft::<T>(k, dst, 0, nil);
        }
        cons(x, xs0) => {
            open points_to_at_lft::<T>(k, src, x);
            to_u8s__at_lft::<T>(src);
            assert array_at_lft_(k, src as *u8, 0, ?bs);
            open array_at_lft_(k, src as *u8, 0, bs);
            close array_at_lft_::<u8>(k, dst as *u8, 0, nil);
            from_u8s__at_lft::<T>(dst);
            close points_to_at_lft::<T>(k, dst, x);
            zst_array_at_lft_move::<T>(xs0, k, src + 1, dst + 1, n - 1);
            close array_at_lft::<T>(k, dst, n, cons(x, xs0));
        }
    }
}

lem close_slice_own_from_foreach<T>(t: thread_id_t, elems: list<T>)
    req foreach(elems, own::<T>(t));
    ens <[T]>.own(t, slice_of_elems(elems));
{
    close <[T]>.own(t, slice_of_elems(elems));
}

lem mul_comm_nn(x: i32, y: i32)
    req 0 <= x &*& 0 <= y;
    ens x * y == y * x;
{
    let i = x;
    while true
        req 0 <= i;
        ens old_i * y == y * old_i;
        decreases i;
    {
        if i == 0 {
            break;
        }
        i = i - 1;
        recursive_call();
    }
}

lem mul_distrib_l_nn(a: i32, b: i32, c: i32)
    req 0 <= b;
    ens a * (b + c) == a * b + a * c;
{
    let i = b;
    while true
        req 0 <= i;
        ens a * (old_i + c) == a * old_i + a * c;
        decreases i;
    {
        if i == 0 {
            break;
        }
        i = i - 1;
        recursive_call();
    }
}

lem aligned_ptr_add<T>(p: *T, n: usize)
    req p as usize % std::mem::align_of::<T>() == 0 &*& 0 <= n &*& pointer_within_limits(p) == true;
    ens (p + n) as usize % std::mem::align_of::<T>() == 0;
{
    std::alloc::Layout_inv(Layout::new::<T>());
    size_align::<T>();
    let a = std::mem::align_of::<T>();
    let s = std::mem::size_of::<T>();
    let i = n;
    while true
        req 0 <= i &*& i <= n;
        ens (p + old_i) as usize % a == 0;
        decreases i;
    {
        if i == 0 {
            break;
        }
        let prev_i = i - 1;
        i = prev_i;
        recursive_call();
        mul_mono_l(0, prev_i, s);
        let prev = (p + prev_i) as usize;
        assert prev == (p as usize) + prev_i * s;
        div_rem_nonneg(prev, a);
        div_rem_nonneg(s, a);
        let q1 = prev / a;
        let q2 = s / a;
        mul_comm_nn(q1, a);
        mul_comm_nn(q2, a);
        mul_distrib_l_nn(a, q1, q2);
        assert (p + old_i) as usize == prev + s;
        assert (p + old_i) as usize == a * (q1 + q2) + 0;
        div_rem_nonneg_unique((p + old_i) as usize, a, q1 + q2, 0);
    }
}

lem array_share_mono<T>(k: lifetime_t, k1: lifetime_t, l: *T)
    req [_]array_share::<T>(k, ?t, l, ?length) &*& type_interp::<T>() &*& lifetime_inclusion(k1, k) == true;
    ens type_interp::<T>() &*& [_]array_share::<T>(k1, t, l, length);
{
    open array_share::<T>(k, t, l, length);
    if length != 0 {
        share_mono(k, k1, t, l);
        array_share_mono::<T>(k, k1, l + 1);
    }
    close array_share::<T>(k1, t, l, length);
    leak array_share::<T>(k1, t, l, length);
}

lem array_sync<T>(t1: thread_id_t, l: *T)
    req [_]array_share::<T>(?k, ?t, l, ?length) &*& type_interp::<T>() &*& is_Sync(typeid(T)) == true;
    ens type_interp::<T>() &*& [_]array_share::<T>(k, t1, l, length);
{
    open array_share::<T>(k, t, l, length);
    if length != 0 {
        Sync::sync::<T>(k, t, t1, l);
        array_sync::<T>(t1, l + 1);
    }
    close array_share::<T>(k, t1, l, length);
    leak array_share::<T>(k, t1, l, length);
}

pred_ctor array_at_lft_fbc<T>(k: lifetime_t, t: thread_id_t, p: *T, length: usize)() =
    array_at_lft(k, p, length, ?elems) &*& foreach(elems, own::<T>(t));

lem array_at_lft_share_full<T>(k: lifetime_t, k0: lifetime_t, t: thread_id_t, p: *T, length: usize)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, array_at_lft_fbc::<T>(k0, t, p, length)) &*& lifetime_inclusion(k, k0) == true;
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]array_share::<T>(k, t, p, length);
{
    let n = length;
    let p1 = p;
    while true
        req type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& full_borrow(k, array_at_lft_fbc::<T>(k0, t, p1, n));
        ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]array_share::<T>(k, t, old_p1, old_n);
        decreases n;
    {
        if n == 0 {
            leak full_borrow(_, _);
            close array_share::<T>(k, t, p1, n);
            leak array_share::<T>(k, t, p1, n);
            break;
        }
        let klong = open_full_borrow_strong_m(k, array_at_lft_fbc::<T>(k0, t, p1, n), q);
        open array_at_lft_fbc::<T>(k0, t, p1, n)();
        open array_at_lft(k0, p1, n, cons(?v, _));
        open foreach(_, _);
        open own::<T>(t)(v);
        close full_borrow_content_at_lft::<T>(k0, t, p1)();
        close array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1)();
        close sep(full_borrow_content_at_lft::<T>(k0, t, p1), array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1))();
        produce_lem_ptr_chunk full_borrow_convert_strong(True, sep(full_borrow_content_at_lft::<T>(k0, t, p1), array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1)), klong, array_at_lft_fbc::<T>(k0, t, p1, n))() {
            open sep(full_borrow_content_at_lft::<T>(k0, t, p1), array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1))();
            open full_borrow_content_at_lft::<T>(k0, t, p1)();
            open array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1)();
            assert points_to_at_lft(k0, p1, ?elem);
            assert foreach(?elems0, own::<T>(t));
            close own::<T>(t)(elem);
            close foreach(cons(elem, elems0), own::<T>(t));
            close array_at_lft_fbc::<T>(k0, t, p1, n)();
        } {
            close_full_borrow_strong_m(klong, array_at_lft_fbc::<T>(k0, t, p1, n), sep(full_borrow_content_at_lft::<T>(k0, t, p1), array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1)));
            full_borrow_mono(klong, k, sep(full_borrow_content_at_lft::<T>(k0, t, p1), array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1)));
        }
        full_borrow_split_m(k, full_borrow_content_at_lft::<T>(k0, t, p1), array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1));
        p1 = p1 + 1;
        n = n - 1;
        recursive_call();
        full_borrow_at_lft_to_full_borrow(k, k0, t, old_p1);
        share_full_borrow_m(k, t, old_p1);
        close array_share::<T>(k, t, old_p1, old_n);
        leak array_share::<T>(k, t, old_p1, old_n);
    }
}

pred_ctor array_fbc<T>(t: thread_id_t, p: *T, length: usize)() =
    array::<T>(p, length, ?elems) &*& foreach(elems, own::<T>(t));

lem array_at_lft_fbc_to_array_fbc<T>(k: lifetime_t, k0: lifetime_t, t: thread_id_t, p: *T, length: usize)
    nonghost_callers_only
    req full_borrow(k, array_at_lft_fbc::<T>(k0, t, p, length)) &*&
        lifetime_inclusion(k, k0) == true &*&
        0 <= length &*&
        pointer_within_limits(p) == true &*&
        pointer_within_limits(p + length) == true;
    ens full_borrow(k, array_fbc::<T>(t, p, length));
{
    std::alloc::Layout_inv(Layout::new::<T>());
    let n = length;
    let p1 = p;
    while true
        req full_borrow(k, array_at_lft_fbc::<T>(k0, t, p1, n)) &*&
            0 <= n &*&
            pointer_within_limits(p1) == true &*&
            pointer_within_limits(p1 + n) == true;
        ens full_borrow(k, array_fbc::<T>(t, old_p1, old_n));
        decreases n;
    {
        if n == 0 {
            produce_lem_ptr_chunk implies(array_at_lft_fbc::<T>(k0, t, p1, 0), array_fbc::<T>(t, p1, 0))() {
                open array_at_lft_fbc::<T>(k0, t, p1, 0)();
                open array_at_lft(k0, p1, 0, ?elems0);
                close array::<T>(p1, 0, elems0);
                close array_fbc::<T>(t, p1, 0)();
            } {
                produce_lem_ptr_chunk implies(array_fbc::<T>(t, p1, 0), array_at_lft_fbc::<T>(k0, t, p1, 0))() {
                    open array_fbc::<T>(t, p1, 0)();
                    open array::<T>(p1, 0, ?elems0);
                    close array_at_lft::<T>(k0, p1, 0, elems0);
                    close array_at_lft_fbc::<T>(k0, t, p1, 0)();
                } {
                    full_borrow_implies(k, array_at_lft_fbc::<T>(k0, t, p1, 0), array_fbc::<T>(t, p1, 0));
                }
            }
            break;
        }
        produce_lem_ptr_chunk implies(
            array_at_lft_fbc::<T>(k0, t, p1, n),
            sep(full_borrow_content_at_lft::<T>(k0, t, p1), array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1))
        )() {
            open array_at_lft_fbc::<T>(k0, t, p1, n)();
            open array_at_lft(k0, p1, n, cons(?v, _));
            open foreach(_, _);
            open own::<T>(t)(v);
            close full_borrow_content_at_lft::<T>(k0, t, p1)();
            close array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1)();
            close sep(full_borrow_content_at_lft::<T>(k0, t, p1), array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1))();
        } {
            produce_lem_ptr_chunk implies(
                sep(full_borrow_content_at_lft::<T>(k0, t, p1), array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1)),
                array_at_lft_fbc::<T>(k0, t, p1, n)
            )() {
                open sep(full_borrow_content_at_lft::<T>(k0, t, p1), array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1))();
                open full_borrow_content_at_lft::<T>(k0, t, p1)();
                open array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1)();
                assert points_to_at_lft(k0, p1, ?elem);
                assert foreach(?elems0, own::<T>(t));
                close own::<T>(t)(elem);
                close foreach(cons(elem, elems0), own::<T>(t));
                close array_at_lft::<T>(k0, p1, n, cons(elem, elems0));
                close array_at_lft_fbc::<T>(k0, t, p1, n)();
            } {
                full_borrow_implies(
                    k,
                    array_at_lft_fbc::<T>(k0, t, p1, n),
                    sep(full_borrow_content_at_lft::<T>(k0, t, p1), array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1))
                );
            }
        }
        full_borrow_split(k, full_borrow_content_at_lft::<T>(k0, t, p1), array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1));
        full_borrow_at_lft_to_full_borrow(k, k0, t, p1);
        mul_mono_l(1, n, std::mem::size_of::<T>());
        p1 = p1 + 1;
        n = n - 1;
        recursive_call();
        tuple_ext::full_borrow_combine(k, <T>.full_borrow_content(t, old_p1), array_fbc::<T>(t, old_p1 + 1, old_n - 1));
        produce_lem_ptr_chunk implies(
            sep(<T>.full_borrow_content(t, old_p1), array_fbc::<T>(t, old_p1 + 1, old_n - 1)),
            array_fbc::<T>(t, old_p1, old_n)
        )() {
            open sep(<T>.full_borrow_content(t, old_p1), array_fbc::<T>(t, old_p1 + 1, old_n - 1))();
            open_full_borrow_content::<T>(t, old_p1);
            open array_fbc::<T>(t, old_p1 + 1, old_n - 1)();
            assert *old_p1 |-> ?elem;
            assert foreach(?elems0, own::<T>(t));
            close own::<T>(t)(elem);
            close foreach(cons(elem, elems0), own::<T>(t));
            close array::<T>(old_p1, old_n, cons(elem, elems0));
            close array_fbc::<T>(t, old_p1, old_n)();
        } {
            produce_lem_ptr_chunk implies(
                array_fbc::<T>(t, old_p1, old_n),
                sep(<T>.full_borrow_content(t, old_p1), array_fbc::<T>(t, old_p1 + 1, old_n - 1))
            )() {
                open array_fbc::<T>(t, old_p1, old_n)();
                open array::<T>(old_p1, old_n, cons(?v, _));
                open foreach(_, _);
                open own::<T>(t)(v);
                close_full_borrow_content::<T>(t, old_p1);
                close array_fbc::<T>(t, old_p1 + 1, old_n - 1)();
                close sep(<T>.full_borrow_content(t, old_p1), array_fbc::<T>(t, old_p1 + 1, old_n - 1))();
            } {
                full_borrow_implies(
                    k,
                    sep(<T>.full_borrow_content(t, old_p1), array_fbc::<T>(t, old_p1 + 1, old_n - 1)),
                    array_fbc::<T>(t, old_p1, old_n)
                );
            }
        }
    }
}

lem array_at_lft_fbc_to_slice_fbc<T>(k: lifetime_t, k0: lifetime_t, t: thread_id_t, s: *[T])
    nonghost_callers_only
    req full_borrow(k, array_at_lft_fbc::<T>(k0, t, strip_pointer_metadata(s as pointer) as *T, s.len())) &*&
        lifetime_inclusion(k, k0) == true &*&
        0 <= s.len() &*&
        pointer_within_limits(strip_pointer_metadata(s as pointer) as *T) == true &*&
        pointer_within_limits((strip_pointer_metadata(s as pointer) as *T) + s.len()) == true;
    ens full_borrow(k, <[T]>.full_borrow_content(t, s));
{
    let p = strip_pointer_metadata(s as pointer) as *T;
    let n = s.len();
    array_at_lft_fbc_to_array_fbc::<T>(k, k0, t, p, n);
    produce_lem_ptr_chunk implies(array_fbc::<T>(t, p, n), slice_full_borrow_content::<T>(t, s))() {
        open array_fbc::<T>(t, p, n)();
        close slice_full_borrow_content::<T>(t, s)();
    } {
        produce_lem_ptr_chunk implies(slice_full_borrow_content::<T>(t, s), array_fbc::<T>(t, p, n))() {
            open slice_full_borrow_content::<T>(t, s)();
            close array_fbc::<T>(t, p, n)();
        } {
            full_borrow_implies(k, array_fbc::<T>(t, p, n), slice_full_borrow_content::<T>(t, s));
        }
    }
}

lem_type dup_own_t<T>(p: pred(T)) = lem(v: T);
    req p(v);
    ens p(v) &*& p(v);

pred_ctor IntoIter_shared_val<T, A>(l: *IntoIter<T, A>, v: IntoIter<T, A>)(;) =
    (*l).buf |-> v.buf &*&
    (*l).cap |-> v.cap &*&
    (*l).ptr |-> v.ptr &*&
    (*l).end |-> v.end &*&
    struct_IntoIter_padding::<T, A>(l);

pred_ctor IntoIter_shared_alloc(alloc_id: alloc_id_t, buf: *u8, cap: usize, allocLayout: Layout)(;) =
    if cap == 0 {
        true
    } else {
        alloc_block_in(alloc_id, buf, allocLayout)
    };

pred IntoIter_share_<T, A>(k: lifetime_t, t: thread_id_t, l: *IntoIter<T, A>, ptr: *T, len: usize) =
    [_]std::alloc::Allocator_share(k, t, &(*l).alloc, ?alloc_id) &*&
    lifetime_inclusion(lft_of_type::<A>(), alloc_id.lft) == true &*&
    [_]exists::<IntoIter<T, A>>(?v) &*&
    ptr == v.ptr.as_ptr() &*&
    ptr != 0 &*&
    ptr as usize % std::mem::align_of::<T>() == 0 &*&
    0 <= len &*& len <= usize::MAX &*&
    [_]frac_borrow(k, IntoIter_shared_val::<T, A>(l, v)) &*&
    pointer_within_limits(ptr) == true &*&
    0 <= (v.end as usize) &*& (v.end as usize) <= usize::MAX &*&
    (v.end as pointer) == pointer_ctor((ptr as pointer).provenance, v.end as usize, pointer_metadata_none) &*&
    if std::mem::size_of::<T>() == 0 {
        std::num::wrapping_sub_usize(v.end as usize, ptr as usize) == len
    } else {
        [_]exists::<usize>(?adv) &*&
        [_]exists::<Layout>(?allocLayout) &*&
        0 <= adv &*& adv + len <= v.cap &*&
        v.cap * std::mem::size_of::<T>() <= isize::MAX &*&
        ptr == v.buf.as_ptr() + adv &*&
        v.end == ptr + len &*&
        v.end != 0 &*& pointer_within_limits(v.end) == true &*&
        len * std::mem::size_of::<T>() <= isize::MAX &*&
        (if v.cap == 0 { true } else { Layout::new::<T>().repeat(v.cap) == some(pair(allocLayout, ?stride)) }) &*&
        [_]frac_borrow(k, IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout))
    };

pred<T, A> <IntoIter<T, A>>.share(k, t, l) =
    [_]IntoIter_share_::<T, A>(k, t, l, ?ptr, ?len) &*&
    [_]array_share::<T>(k, t, ptr, len);

lem IntoIter_share_mono<T, A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *IntoIter<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        lifetime_inclusion(k1, k) == true &*& [_]IntoIter_share::<T, A>(k, t, l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]IntoIter_share::<T, A>(k1, t, l);
{
    open IntoIter_share::<T, A>(k, t, l);
    open IntoIter_share_::<T, A>(k, t, l, ?ptr, ?len);
    std::alloc::Allocator_share_mono::<A>(k, k1, t, &(*l).alloc);
    assert [_]std::alloc::Allocator_share(k1, t, &(*l).alloc, ?alloc_id);
    assert [_]exists::<IntoIter<T, A>>(?v);
    frac_borrow_mono(k, k1, IntoIter_shared_val::<T, A>(l, v));
    if std::mem::size_of::<T>() != 0 {
        assert [_]exists::<Layout>(?allocLayout);
        frac_borrow_mono(k, k1, IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout));
    }
    close IntoIter_share_::<T, A>(k1, t, l, ptr, len);
    leak IntoIter_share_::<T, A>(k1, t, l, ptr, len);
    array_share_mono::<T>(k, k1, ptr);
    close IntoIter_share::<T, A>(k1, t, l);
    leak IntoIter_share::<T, A>(k1, t, l);
}

lem IntoIter_share_full<T, A>(k: lifetime_t, t: thread_id_t, l: *IntoIter<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        full_borrow(k, IntoIter_full_borrow_content::<T, A>(t, l)) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        [_]IntoIter_share::<T, A>(k, t, l) &*& [q]lifetime_token(k);
{
    // Rust well-formedness for `&'k IntoIter<T, A>` guarantees `A: 'k`
    // (same `TODO: Make this a precondition` as VeriFast's `Vec_share_full`).
    assume(lifetime_inclusion(k, lft_of_type::<A>()) == true);
    let klong = open_full_borrow_strong_m(k, IntoIter_full_borrow_content::<T, A>(t, l), q);
    open IntoIter_full_borrow_content::<T, A>(t, l)();
    assert *l |-> ?v;
    open_points_to(l);
    open <IntoIter<T, A>>.own(t, v);
    assert Allocator(t, v.alloc, ?alloc_id);
    std::alloc::Allocator_inv();
    NonNull_as_ptr_nonnull(v.ptr);
    std::alloc::close_Allocator_full_borrow_content_(t, &(*l).alloc);
    close IntoIter_shared_val::<T, A>(l, v)();
    if std::mem::size_of::<T>() == 0 {
        let len_z = std::num::wrapping_sub_usize(v.end as usize, v.ptr.as_ptr() as usize);
        assert array_at_lft(alloc_id.lft, v.ptr.as_ptr(), len_z, ?elems_z);
        close array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_z)();
        close sep(IntoIter_shared_val::<T, A>(l, v), array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_z))();
        close sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_z)))();
        {
            pred Ctx() =
                v.buf.as_ptr() as usize % std::mem::align_of::<T>() == 0 &*&
                pointer_within_limits(v.buf.as_ptr()) == true &*&
                0 <= (v.end as usize) &*& (v.end as usize) <= usize::MAX &*&
                (v.end as pointer) == pointer_ctor((v.ptr.as_ptr() as pointer).provenance, v.end as usize, pointer_metadata_none) &*&
                v.ptr == v.buf &*&
                len_z <= v.cap &*&
                (v.cap == 0 || v.cap == usize::MAX);
            produce_lem_ptr_chunk full_borrow_convert_strong(
                Ctx,
                sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_z))),
                klong,
                IntoIter_full_borrow_content::<T, A>(t, l)
            )() {
                open Ctx();
                open sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_z)))();
                open sep(IntoIter_shared_val::<T, A>(l, v), array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_z))();
                std::alloc::open_Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id);
                open IntoIter_shared_val::<T, A>(l, v)();
                open array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_z)();
                assert (*l).alloc |-> ?a1;
                close <IntoIter<T, A>>.own(t, IntoIter::<T, A> { buf: v.buf, cap: v.cap, alloc: a1, ptr: v.ptr, end: v.end });
                close IntoIter_full_borrow_content::<T, A>(t, l)();
            } {
                close Ctx();
                close_full_borrow_strong_m(
                    klong,
                    IntoIter_full_borrow_content::<T, A>(t, l),
                    sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_z)))
                );
                full_borrow_split_m(klong, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_z)));
                full_borrow_split_m(klong, IntoIter_shared_val::<T, A>(l, v), array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_z));
                full_borrow_mono(klong, k, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id));
                std::alloc::share_Allocator_full_borrow_content_m(k, t, &(*l).alloc, alloc_id);
                full_borrow_into_frac_m(klong, IntoIter_shared_val::<T, A>(l, v));
                frac_borrow_mono(klong, k, IntoIter_shared_val::<T, A>(l, v));
                full_borrow_mono(klong, k, array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_z));
                lifetime_inclusion_trans(k, lft_of_type::<A>(), alloc_id.lft);
                array_at_lft_share_full::<T>(k, alloc_id.lft, t, v.ptr.as_ptr(), len_z);
            }
        }
        close exists::<IntoIter<T, A>>(v);
        leak exists::<IntoIter<T, A>>(v);
        close IntoIter_share_::<T, A>(k, t, l, v.ptr.as_ptr(), len_z);
        leak IntoIter_share_::<T, A>(k, t, l, v.ptr.as_ptr(), len_z);
    } else {
        open IntoIter_non_zst_buf::<T, A>(t, v.buf, v.cap, alloc_id, v.ptr, v.end, ?adv, ?end_idx, ?elems);
        let len_nz = end_idx - adv;
        std::alloc::Layout_inv(Layout::new::<T>());
        mul_mono_l(len_nz, v.cap, std::mem::size_of::<T>());
        aligned_ptr_add::<T>(v.buf.as_ptr(), adv);
        if v.cap == 0 {
            close exists::<Layout>(Layout::new::<T>());
        } else {
            assert alloc_block_in(alloc_id, v.buf.as_ptr() as *u8, ?al0);
            close exists::<Layout>(al0);
        }
        open exists::<Layout>(?allocLayout);
        close IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout)();
        close array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_nz)();
        close sep(IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout), array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_nz))();
        close sep(IntoIter_shared_val::<T, A>(l, v), sep(IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout), array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_nz)))();
        close sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), sep(IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout), array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_nz))))();
        {
            pred Ctx() =
                v.buf.as_ptr() as usize % std::mem::align_of::<T>() == 0 &*&
                pointer_within_limits(v.buf.as_ptr()) == true &*&
                0 <= (v.end as usize) &*& (v.end as usize) <= usize::MAX &*& pointer_within_limits(v.end) == true &*&
                (v.end as pointer) == pointer_ctor((v.ptr.as_ptr() as pointer).provenance, v.end as usize, pointer_metadata_none) &*&
                0 <= adv &*& adv <= end_idx &*& end_idx <= v.cap &*&
                v.cap * std::mem::size_of::<T>() <= isize::MAX &*&
                (if v.cap == 0 { true } else { Layout::new::<T>().repeat(v.cap) == some(pair(allocLayout, ?stride)) }) &*&
                v.ptr.as_ptr() == v.buf.as_ptr() + adv &*&
                v.end == v.buf.as_ptr() + end_idx &*&
                v.end != 0 &*&
                array_at_lft_(alloc_id.lft, v.buf.as_ptr(), adv, _) &*&
                array_at_lft_(alloc_id.lft, v.buf.as_ptr() + end_idx, v.cap - end_idx, _);
            produce_lem_ptr_chunk full_borrow_convert_strong(
                Ctx,
                sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), sep(IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout), array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_nz)))),
                klong,
                IntoIter_full_borrow_content::<T, A>(t, l)
            )() {
                open Ctx();
                open sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), sep(IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout), array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_nz))))();
                open sep(IntoIter_shared_val::<T, A>(l, v), sep(IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout), array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_nz)))();
                open sep(IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout), array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_nz))();
                std::alloc::open_Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id);
                open IntoIter_shared_val::<T, A>(l, v)();
                open IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout)();
                open array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_nz)();
                assert (*l).alloc |-> ?a1;
                assert array_at_lft(alloc_id.lft, v.ptr.as_ptr(), len_nz, ?elems1);
                close IntoIter_non_zst_buf::<T, A>(t, v.buf, v.cap, alloc_id, v.ptr, v.end, adv, end_idx, elems1);
                close <IntoIter<T, A>>.own(t, IntoIter::<T, A> { buf: v.buf, cap: v.cap, alloc: a1, ptr: v.ptr, end: v.end });
                close IntoIter_full_borrow_content::<T, A>(t, l)();
            } {
                close Ctx();
                close_full_borrow_strong_m(
                    klong,
                    IntoIter_full_borrow_content::<T, A>(t, l),
                    sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), sep(IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout), array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_nz))))
                );
                full_borrow_split_m(klong, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), sep(IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout), array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_nz))));
                full_borrow_split_m(klong, IntoIter_shared_val::<T, A>(l, v), sep(IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout), array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_nz)));
                full_borrow_split_m(klong, IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout), array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_nz));
                full_borrow_mono(klong, k, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id));
                std::alloc::share_Allocator_full_borrow_content_m(k, t, &(*l).alloc, alloc_id);
                full_borrow_into_frac_m(klong, IntoIter_shared_val::<T, A>(l, v));
                frac_borrow_mono(klong, k, IntoIter_shared_val::<T, A>(l, v));
                full_borrow_into_frac_m(klong, IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout));
                frac_borrow_mono(klong, k, IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout));
                full_borrow_mono(klong, k, array_at_lft_fbc::<T>(alloc_id.lft, t, v.ptr.as_ptr(), len_nz));
                lifetime_inclusion_trans(k, lft_of_type::<A>(), alloc_id.lft);
                array_at_lft_share_full::<T>(k, alloc_id.lft, t, v.ptr.as_ptr(), len_nz);
            }
        }
        close exists::<IntoIter<T, A>>(v);
        leak exists::<IntoIter<T, A>>(v);
        close exists::<usize>(adv);
        leak exists::<usize>(adv);
        close exists::<Layout>(allocLayout);
        leak exists::<Layout>(allocLayout);
        close IntoIter_share_::<T, A>(k, t, l, v.ptr.as_ptr(), len_nz);
        leak IntoIter_share_::<T, A>(k, t, l, v.ptr.as_ptr(), len_nz);
    }
    close IntoIter_share::<T, A>(k, t, l);
    leak IntoIter_share::<T, A>(k, t, l);
}

pred_ctor IntoIter_val_fbc<T, A>(t: thread_id_t, l: *IntoIter<T, A>, v: IntoIter<T, A>, alloc_id: alloc_id_t, len: usize)() =
    (*l).buf |-> v.buf &*&
    (*l).cap |-> v.cap &*&
    (*l).ptr |-> v.ptr &*&
    (*l).end |-> v.end &*&
    struct_IntoIter_padding::<T, A>(l) &*&
    (*l).alloc |-> ?a &*&
    Allocator(t, a, alloc_id) &*&
    v.buf.as_ptr() as usize % std::mem::align_of::<T>() == 0 &*&
    pointer_within_limits(v.buf.as_ptr()) == true &*&
    0 <= (v.end as usize) &*& (v.end as usize) <= usize::MAX &*&
    (v.end as pointer) == pointer_ctor((v.ptr.as_ptr() as pointer).provenance, v.end as usize, pointer_metadata_none) &*&
    if std::mem::size_of::<T>() == 0 {
        v.ptr == v.buf &*&
        len == std::num::wrapping_sub_usize(v.end as usize, v.ptr.as_ptr() as usize) &*&
        len <= v.cap &*&
        (v.cap == 0 || v.cap == usize::MAX) &*&
        array_at_lft(alloc_id.lft, v.ptr.as_ptr(), len, ?elems) &*&
        foreach(elems, own::<T>(t))
    } else {
        IntoIter_non_zst_buf::<T, A>(t, v.buf, v.cap, alloc_id, v.ptr, v.end, ?adv, ?end_idx, ?elems) &*&
        len == end_idx - adv
    };

lem IntoIter_share_val_fbc<T, A>(k: lifetime_t, t: thread_id_t, l: *IntoIter<T, A>, v: IntoIter<T, A>, alloc_id: alloc_id_t, len: usize)
    nonghost_callers_only
    req full_borrow(k, IntoIter_val_fbc::<T, A>(t, l, v, alloc_id, len)) &*& [?q]lifetime_token(k);
    ens [_]IntoIter_share_::<T, A>(k, t, l, v.ptr.as_ptr(), len) &*& [q]lifetime_token(k);
{
    let klong = open_full_borrow_strong(k, IntoIter_val_fbc::<T, A>(t, l, v, alloc_id, len), q);
    open IntoIter_val_fbc::<T, A>(t, l, v, alloc_id, len)();
    std::alloc::Allocator_inv();
    NonNull_as_ptr_nonnull(v.ptr);
    std::alloc::close_Allocator_full_borrow_content_(t, &(*l).alloc);
    close IntoIter_shared_val::<T, A>(l, v)();
    if std::mem::size_of::<T>() == 0 {
        assert array_at_lft(alloc_id.lft, v.ptr.as_ptr(), len, ?elems_z);
        close sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), IntoIter_shared_val::<T, A>(l, v))();
        {
            pred Ctx() =
                v.buf.as_ptr() as usize % std::mem::align_of::<T>() == 0 &*&
                pointer_within_limits(v.buf.as_ptr()) == true &*&
                0 <= (v.end as usize) &*& (v.end as usize) <= usize::MAX &*&
                (v.end as pointer) == pointer_ctor((v.ptr.as_ptr() as pointer).provenance, v.end as usize, pointer_metadata_none) &*&
                v.ptr == v.buf &*&
                len == std::num::wrapping_sub_usize(v.end as usize, v.ptr.as_ptr() as usize) &*&
                len <= v.cap &*&
                (v.cap == 0 || v.cap == usize::MAX) &*&
                array_at_lft(alloc_id.lft, v.ptr.as_ptr(), len, elems_z) &*&
                foreach(elems_z, own::<T>(t));
            produce_lem_ptr_chunk full_borrow_convert_strong(
                Ctx,
                sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), IntoIter_shared_val::<T, A>(l, v)),
                klong,
                IntoIter_val_fbc::<T, A>(t, l, v, alloc_id, len)
            )() {
                open Ctx();
                open sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), IntoIter_shared_val::<T, A>(l, v))();
                std::alloc::open_Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id);
                open IntoIter_shared_val::<T, A>(l, v)();
                close IntoIter_val_fbc::<T, A>(t, l, v, alloc_id, len)();
            } {
                close Ctx();
                close_full_borrow_strong(
                    klong,
                    IntoIter_val_fbc::<T, A>(t, l, v, alloc_id, len),
                    sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), IntoIter_shared_val::<T, A>(l, v))
                );
                full_borrow_split(klong, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), IntoIter_shared_val::<T, A>(l, v));
                full_borrow_mono(klong, k, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id));
                std::alloc::share_Allocator_full_borrow_content_(k, t, &(*l).alloc, alloc_id);
                full_borrow_into_frac(klong, IntoIter_shared_val::<T, A>(l, v));
                frac_borrow_mono(klong, k, IntoIter_shared_val::<T, A>(l, v));
            }
        }
        close exists::<IntoIter<T, A>>(v);
        leak exists::<IntoIter<T, A>>(v);
        close IntoIter_share_::<T, A>(k, t, l, v.ptr.as_ptr(), len);
        leak IntoIter_share_::<T, A>(k, t, l, v.ptr.as_ptr(), len);
    } else {
        open IntoIter_non_zst_buf::<T, A>(t, v.buf, v.cap, alloc_id, v.ptr, v.end, ?adv, ?end_idx, ?elems);
        std::alloc::Layout_inv(Layout::new::<T>());
        mul_mono_l(len, v.cap, std::mem::size_of::<T>());
        aligned_ptr_add::<T>(v.buf.as_ptr(), adv);
        if v.cap == 0 {
            close exists::<Layout>(Layout::new::<T>());
        } else {
            assert alloc_block_in(alloc_id, v.buf.as_ptr() as *u8, ?al0);
            close exists::<Layout>(al0);
        }
        open exists::<Layout>(?allocLayout);
        close IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout)();
        close sep(IntoIter_shared_val::<T, A>(l, v), IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout))();
        close sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout)))();
        {
            pred Ctx() =
                v.buf.as_ptr() as usize % std::mem::align_of::<T>() == 0 &*&
                pointer_within_limits(v.buf.as_ptr()) == true &*&
                0 <= (v.end as usize) &*& (v.end as usize) <= usize::MAX &*& pointer_within_limits(v.end) == true &*&
                (v.end as pointer) == pointer_ctor((v.ptr.as_ptr() as pointer).provenance, v.end as usize, pointer_metadata_none) &*&
                0 <= adv &*& adv <= end_idx &*& end_idx <= v.cap &*&
                len == end_idx - adv &*&
                v.cap * std::mem::size_of::<T>() <= isize::MAX &*&
                (if v.cap == 0 { true } else { Layout::new::<T>().repeat(v.cap) == some(pair(allocLayout, ?stride)) }) &*&
                v.ptr.as_ptr() == v.buf.as_ptr() + adv &*&
                v.end == v.buf.as_ptr() + end_idx &*&
                v.end != 0 &*&
                array_at_lft_(alloc_id.lft, v.buf.as_ptr(), adv, _) &*&
                array_at_lft(alloc_id.lft, v.ptr.as_ptr(), len, elems) &*&
                foreach(elems, own::<T>(t)) &*&
                array_at_lft_(alloc_id.lft, v.buf.as_ptr() + end_idx, v.cap - end_idx, _);
            produce_lem_ptr_chunk full_borrow_convert_strong(
                Ctx,
                sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout))),
                klong,
                IntoIter_val_fbc::<T, A>(t, l, v, alloc_id, len)
            )() {
                open Ctx();
                open sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout)))();
                open sep(IntoIter_shared_val::<T, A>(l, v), IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout))();
                std::alloc::open_Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id);
                open IntoIter_shared_val::<T, A>(l, v)();
                open IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout)();
                close IntoIter_non_zst_buf::<T, A>(t, v.buf, v.cap, alloc_id, v.ptr, v.end, adv, end_idx, elems);
                close IntoIter_val_fbc::<T, A>(t, l, v, alloc_id, len)();
            } {
                close Ctx();
                close_full_borrow_strong(
                    klong,
                    IntoIter_val_fbc::<T, A>(t, l, v, alloc_id, len),
                    sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout)))
                );
                full_borrow_split(klong, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout)));
                full_borrow_split(klong, IntoIter_shared_val::<T, A>(l, v), IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout));
                full_borrow_mono(klong, k, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id));
                std::alloc::share_Allocator_full_borrow_content_(k, t, &(*l).alloc, alloc_id);
                full_borrow_into_frac(klong, IntoIter_shared_val::<T, A>(l, v));
                frac_borrow_mono(klong, k, IntoIter_shared_val::<T, A>(l, v));
                full_borrow_into_frac(klong, IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout));
                frac_borrow_mono(klong, k, IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout));
            }
        }
        close exists::<IntoIter<T, A>>(v);
        leak exists::<IntoIter<T, A>>(v);
        close exists::<usize>(adv);
        leak exists::<usize>(adv);
        close exists::<Layout>(allocLayout);
        leak exists::<Layout>(allocLayout);
        close IntoIter_share_::<T, A>(k, t, l, v.ptr.as_ptr(), len);
        leak IntoIter_share_::<T, A>(k, t, l, v.ptr.as_ptr(), len);
    }
}

lem IntoIter_sync<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        is_Sync(typeid(IntoIter<T, A>)) == true &*&
        [_]IntoIter_share::<T, A>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& type_interp::<A>() &*&
        [_]IntoIter_share::<T, A>(k, t1, l);
{
    open IntoIter_share::<T, A>(k, t0, l);
    open IntoIter_share_::<T, A>(k, t0, l, ?ptr, ?len);
    assume(is_Sync(typeid(T)) == true && is_Sync(typeid(A)) == true);
    std::alloc::Allocator_sync::<A>(t1);
    close IntoIter_share_::<T, A>(k, t1, l, ptr, len);
    leak IntoIter_share_::<T, A>(k, t1, l, ptr, len);
    array_sync::<T>(t1, ptr);
    close IntoIter_share::<T, A>(k, t1, l);
    leak IntoIter_share::<T, A>(k, t1, l);
}

lem init_ref_IntoIter<T, A>(p: *IntoIter<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*&
        ref_init_perm(p, ?x) &*& [_]IntoIter_share::<T, A>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*&
        [q]lifetime_token(k) &*& [_]IntoIter_share::<T, A>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open IntoIter_share::<T, A>(k, t, x);
    open IntoIter_share_::<T, A>(k, t, x, ?ptr, ?len);
    assert [_]exists::<IntoIter<T, A>>(?v);
    open_ref_init_perm_IntoIter(p);
    std::alloc::init_ref_Allocator_share_m(k, t, &(*p).alloc);
    frac_borrow_sep(k, IntoIter_shared_val::<T, A>(x, v), ref_initialized_(&(*p).alloc));
    let klong = open_frac_borrow_strong_m(k, sep_(IntoIter_shared_val::<T, A>(x, v), ref_initialized_(&(*p).alloc)), q);
    open [?f]sep_(IntoIter_shared_val::<T, A>(x, v), ref_initialized_(&(*p).alloc))();
    open [f]IntoIter_shared_val::<T, A>(x, v)();
    open [f]ref_initialized_::<A>(&(*p).alloc)();
    std::ptr::init_ref_NonNull(&(*p).buf, 1/2);
    init_ref_readonly(&(*p).cap, 1/2);
    std::ptr::init_ref_NonNull(&(*p).ptr, 1/2);
    init_ref_readonly(&(*p).end, 1/2);
    init_ref_padding_IntoIter(p, 1/2);
    {
        pred P() = ref_padding_initialized(p) &*& ref_initialized(&(*p).buf) &*& ref_initialized(&(*p).cap) &*& ref_initialized(&(*p).ptr) &*& ref_initialized(&(*p).end);
        close [1 - f/2]P();
        close_ref_initialized_IntoIter(p);
        open P();
    }
    {
        pred Ctx() =
            [f/2]ref_initialized(&(*p).alloc) &*&
            ref_padding_end_token(p, x, f/2) &*& [f/2]struct_IntoIter_padding::<T, A>(x) &*& [1 - f/2]ref_padding_initialized(p) &*&
            ref_end_token(&(*p).buf, &(*x).buf, f/2) &*& [f/2]((*x).buf |-> v.buf) &*& [1 - f/2]ref_initialized(&(*p).buf) &*&
            ref_readonly_end_token(&(*p).cap, &(*x).cap, f/2) &*& [f/2]((*x).cap |-> v.cap) &*& [1 - f/2]ref_initialized(&(*p).cap) &*&
            ref_end_token(&(*p).ptr, &(*x).ptr, f/2) &*& [f/2]((*x).ptr |-> v.ptr) &*& [1 - f/2]ref_initialized(&(*p).ptr) &*&
            ref_readonly_end_token(&(*p).end, &(*x).end, f/2) &*& [f/2]((*x).end |-> v.end) &*& [1 - f/2]ref_initialized(&(*p).end);
        produce_lem_ptr_chunk frac_borrow_convert_strong(
            Ctx,
            scaledp(f/2, sep_(ref_initialized_(p), IntoIter_shared_val::<T, A>(p, v))),
            klong,
            f,
            sep_(IntoIter_shared_val::<T, A>(x, v), ref_initialized_(&(*p).alloc))
        )() {
            open scaledp(f/2, sep_(ref_initialized_(p), IntoIter_shared_val::<T, A>(p, v)))();
            open sep_(ref_initialized_(p), IntoIter_shared_val::<T, A>(p, v))();
            open ref_initialized_::<IntoIter<T, A>>(p)();
            open IntoIter_shared_val::<T, A>(p, v)();
            open_ref_initialized_IntoIter(p);
            open Ctx();
            std::ptr::end_ref_NonNull(&(*p).buf);
            end_ref_readonly(&(*p).cap);
            std::ptr::end_ref_NonNull(&(*p).ptr);
            end_ref_readonly(&(*p).end);
            end_ref_padding_IntoIter(p);
            close [f]IntoIter_shared_val::<T, A>(x, v)();
            close [f]ref_initialized_::<A>(&(*p).alloc)();
            close [f]sep_(IntoIter_shared_val::<T, A>(x, v), ref_initialized_(&(*p).alloc))();
        } {
            close Ctx();
            close [f/2]ref_initialized_::<IntoIter<T, A>>(p)();
            close [f/2]IntoIter_shared_val::<T, A>(p, v)();
            close [f/2]sep_(ref_initialized_(p), IntoIter_shared_val::<T, A>(p, v))();
            close scaledp(f/2, sep_(ref_initialized_(p), IntoIter_shared_val::<T, A>(p, v)))();
            close_frac_borrow_strong_m();
            full_borrow_mono(klong, k, scaledp(f/2, sep_(ref_initialized_(p), IntoIter_shared_val::<T, A>(p, v))));
            full_borrow_into_frac_m(k, scaledp(f/2, sep_(ref_initialized_(p), IntoIter_shared_val::<T, A>(p, v))));
            frac_borrow_implies_scaled(k, f/2, sep_(ref_initialized_(p), IntoIter_shared_val::<T, A>(p, v)));
            frac_borrow_split(k, ref_initialized_(p), IntoIter_shared_val::<T, A>(p, v));
        }
    }
    close IntoIter_share_::<T, A>(k, t, p, ptr, len);
    leak IntoIter_share_::<T, A>(k, t, p, ptr, len);
    close IntoIter_share::<T, A>(k, t, p);
    leak IntoIter_share::<T, A>(k, t, p);
}

lem init_ref_IntoIter_share_<T, A>(p: *IntoIter<T, A>)
    nonghost_callers_only
    req ref_init_perm(p, ?x) &*& [_]IntoIter_share_::<T, A>(?k, ?t, x, ?ptr, ?len) &*& [?q]lifetime_token(k);
    ens [q]lifetime_token(k) &*& [_]IntoIter_share_::<T, A>(k, t, p, ptr, len) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open IntoIter_share_::<T, A>(k, t, x, ptr, len);
    assert [_]exists::<IntoIter<T, A>>(?v);
    open_ref_init_perm_IntoIter(p);
    std::alloc::init_ref_Allocator_share(k, t, &(*p).alloc);
    frac_borrow_sep(k, IntoIter_shared_val::<T, A>(x, v), ref_initialized_(&(*p).alloc));
    let klong = open_frac_borrow_strong(k, sep_(IntoIter_shared_val::<T, A>(x, v), ref_initialized_(&(*p).alloc)), q);
    open [?f]sep_(IntoIter_shared_val::<T, A>(x, v), ref_initialized_(&(*p).alloc))();
    open [f]IntoIter_shared_val::<T, A>(x, v)();
    open [f]ref_initialized_::<A>(&(*p).alloc)();
    std::ptr::init_ref_NonNull(&(*p).buf, 1/2);
    init_ref_readonly(&(*p).cap, 1/2);
    std::ptr::init_ref_NonNull(&(*p).ptr, 1/2);
    init_ref_readonly(&(*p).end, 1/2);
    init_ref_padding_IntoIter(p, 1/2);
    {
        pred P() = ref_padding_initialized(p) &*& ref_initialized(&(*p).buf) &*& ref_initialized(&(*p).cap) &*& ref_initialized(&(*p).ptr) &*& ref_initialized(&(*p).end);
        close [1 - f/2]P();
        close_ref_initialized_IntoIter(p);
        open P();
    }
    {
        pred Ctx() =
            [f/2]ref_initialized(&(*p).alloc) &*&
            ref_padding_end_token(p, x, f/2) &*& [f/2]struct_IntoIter_padding::<T, A>(x) &*& [1 - f/2]ref_padding_initialized(p) &*&
            ref_end_token(&(*p).buf, &(*x).buf, f/2) &*& [f/2]((*x).buf |-> v.buf) &*& [1 - f/2]ref_initialized(&(*p).buf) &*&
            ref_readonly_end_token(&(*p).cap, &(*x).cap, f/2) &*& [f/2]((*x).cap |-> v.cap) &*& [1 - f/2]ref_initialized(&(*p).cap) &*&
            ref_end_token(&(*p).ptr, &(*x).ptr, f/2) &*& [f/2]((*x).ptr |-> v.ptr) &*& [1 - f/2]ref_initialized(&(*p).ptr) &*&
            ref_readonly_end_token(&(*p).end, &(*x).end, f/2) &*& [f/2]((*x).end |-> v.end) &*& [1 - f/2]ref_initialized(&(*p).end);
        produce_lem_ptr_chunk frac_borrow_convert_strong(
            Ctx,
            scaledp(f/2, sep_(ref_initialized_(p), IntoIter_shared_val::<T, A>(p, v))),
            klong,
            f,
            sep_(IntoIter_shared_val::<T, A>(x, v), ref_initialized_(&(*p).alloc))
        )() {
            open scaledp(f/2, sep_(ref_initialized_(p), IntoIter_shared_val::<T, A>(p, v)))();
            open sep_(ref_initialized_(p), IntoIter_shared_val::<T, A>(p, v))();
            open ref_initialized_::<IntoIter<T, A>>(p)();
            open IntoIter_shared_val::<T, A>(p, v)();
            open_ref_initialized_IntoIter(p);
            open Ctx();
            std::ptr::end_ref_NonNull(&(*p).buf);
            end_ref_readonly(&(*p).cap);
            std::ptr::end_ref_NonNull(&(*p).ptr);
            end_ref_readonly(&(*p).end);
            end_ref_padding_IntoIter(p);
            close [f]IntoIter_shared_val::<T, A>(x, v)();
            close [f]ref_initialized_::<A>(&(*p).alloc)();
            close [f]sep_(IntoIter_shared_val::<T, A>(x, v), ref_initialized_(&(*p).alloc))();
        } {
            close Ctx();
            close [f/2]ref_initialized_::<IntoIter<T, A>>(p)();
            close [f/2]IntoIter_shared_val::<T, A>(p, v)();
            close [f/2]sep_(ref_initialized_(p), IntoIter_shared_val::<T, A>(p, v))();
            close scaledp(f/2, sep_(ref_initialized_(p), IntoIter_shared_val::<T, A>(p, v)))();
            close_frac_borrow_strong(klong, sep_(IntoIter_shared_val::<T, A>(x, v), ref_initialized_(&(*p).alloc)), scaledp(f/2, sep_(ref_initialized_(p), IntoIter_shared_val::<T, A>(p, v))));
            full_borrow_mono(klong, k, scaledp(f/2, sep_(ref_initialized_(p), IntoIter_shared_val::<T, A>(p, v))));
            full_borrow_into_frac(k, scaledp(f/2, sep_(ref_initialized_(p), IntoIter_shared_val::<T, A>(p, v))));
            frac_borrow_implies_scaled(k, f/2, sep_(ref_initialized_(p), IntoIter_shared_val::<T, A>(p, v)));
            frac_borrow_split(k, ref_initialized_(p), IntoIter_shared_val::<T, A>(p, v));
        }
    }
    close IntoIter_share_::<T, A>(k, t, p, ptr, len);
    leak IntoIter_share_::<T, A>(k, t, p, ptr, len);
}

@*/

// 1-line wrappers for core::mem / core::ptr primitives absent from VeriFast 26.10's std/lib.rsspec.
// Every wrapper is automatically inlined by `refinement-checker` against original/into_iter.rs.
unsafe fn manually_drop_take__VeriFast_wrapper<T>(slot: &mut ManuallyDrop<T>) -> T
//@ req *slot |-> ?v;
//@ ens *slot |-?-> _ &*& result == v;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { ManuallyDrop::take(slot) }
}

fn const_ptr_wrapping_byte_sub_1__VeriFast_wrapper<T>(p: *const T) -> *const T
//@ req true;
//@ ens (result as pointer) == pointer_ctor((p as pointer).provenance, std::num::wrapping_sub_usize(p as usize, 1), (p as pointer).metadata) &*& 0 <= (result as usize) &*& (result as usize) <= usize::MAX;
//@ on_unwind_ens false;
//@ assume_correct
{
    p.wrapping_byte_sub(1)
}

fn const_ptr_cast_mut__VeriFast_wrapper<T>(p: *const T) -> *mut T
//@ req true;
//@ ens result == p;
//@ on_unwind_ens false;
//@ assume_correct
{
    p.cast_mut()
}

fn const_ptr_cast_t_mut__VeriFast_wrapper<T>(p: *const T) -> *mut T
//@ req true;
//@ ens result == p;
//@ on_unwind_ens false;
//@ assume_correct
{
    p.cast::<T>().cast_mut()
}

unsafe fn ptr_ne_end__VeriFast_wrapper<T>(ptr: &NonNull<T>, end: &*const T) -> bool
//@ req [?f1](*ptr |-> ?p) &*& [?f2](*end |-> ?e) &*& e != 0 &*& pointer_within_limits(e) == true &*& (e as pointer) == pointer_ctor((p.as_ptr() as pointer).provenance, e as usize, pointer_metadata_none);
//@ ens [f1](*ptr |-> p) &*& [f2](*end |-> e) &*& result == (p.as_ptr() != e);
//@ on_unwind_ens false;
//@ assume_correct
{
    *ptr != unsafe { *((end as *const *const T) as *const NonNull<T>) }
}

unsafe fn ptr_eq_end__VeriFast_wrapper<T>(ptr: &NonNull<T>, end: &*const T) -> bool
//@ req [?f1](*ptr |-> ?p) &*& [?f2](*end |-> ?e) &*& e != 0 &*& pointer_within_limits(e) == true &*& (e as pointer) == pointer_ctor((p.as_ptr() as pointer).provenance, e as usize, pointer_metadata_none);
//@ ens [f1](*ptr |-> p) &*& [f2](*end |-> e) &*& result == (p.as_ptr() == e);
//@ on_unwind_ens false;
//@ assume_correct
{
    *ptr == unsafe { *((end as *const *const T) as *const NonNull<T>) }
}

/*@
pred LiveSlot<T>(p: *T, k: lifetime_t, q: real, f: real, ov: option<T>) =
    [q]lifetime_token(k) &*&
    match ov {
        some(v) => [f]points_to_at_lft::<T>(k, p, v),
        none => [f]points_to_at_lft_::<T>(k, p, _)
    };

pred LiveRange<T>(p: *T, n: usize, k: lifetime_t, q: real, f: real, elems: list<T>) =
    if n == 0 {
        true
    } else {
        [q]lifetime_token(k) &*& [f]array_at_lft::<T>(k, p, n, elems)
    };
@*/

unsafe fn non_null_add_1__VeriFast_wrapper<T>(p: NonNull<T>) -> NonNull<T>
/*@
req std::mem::size_of::<T>() > 0 &*& std::mem::size_of::<T>() <= isize::MAX &*&
    pointer_within_limits(p.as_ptr() + 1) == true &*& (p.as_ptr() + 1) != 0 &*&
    LiveSlot::<T>(p.as_ptr(), ?k, ?q, ?f, ?ov);
@*/
/*@
ens LiveSlot::<T>(p.as_ptr(), k, q, f, ov) &*&
    result.as_ptr() == p.as_ptr() + 1;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { p.add(1) }
}

unsafe fn exact_size_len__VeriFast_wrapper<'a, 'b, T, A: Allocator>(it: &'a &'b mut IntoIter<T, A>) -> usize
/*@
req thread_token(?t) &*&
    [?f]points_to::<&'b mut IntoIter<T, A>>(it, ?p) &*&
    [_]IntoIter_share_::<T, A>(?k, t, p, ?ptr, ?len) &*&
    [?q]lifetime_token(k);
@*/
/*@
ens thread_token(t) &*&
    [f]points_to::<&'b mut IntoIter<T, A>>(it, p) &*&
    [q]lifetime_token(k) &*&
    result == len;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    it.len()
}

fn usize_min__VeriFast_wrapper(a: usize, b: usize) -> usize
//@ req true;
//@ ens result == (if a <= b { a } else { b });
//@ on_unwind_ens false;
//@ assume_correct
{
    a.min(b)
}

unsafe fn non_null_dangling__VeriFast_wrapper<T>() -> NonNull<T>
//@ req true;
//@ ens result.as_ptr() as usize == std::mem::align_of::<T>() &*& result.as_ptr() as usize % std::mem::align_of::<T>() == 0 &*& pointer_within_limits(result.as_ptr()) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    ptr::NonNull::<T>::dangling()
}

fn const_ptr_wrapping_byte_sub__VeriFast_wrapper<T>(p: *const T, count: usize) -> *const T
//@ req true;
//@ ens (result as pointer) == pointer_ctor((p as pointer).provenance, std::num::wrapping_sub_usize(p as usize, count), (p as pointer).metadata) &*& 0 <= (result as usize) &*& (result as usize) <= usize::MAX;
//@ on_unwind_ens false;
//@ assume_correct
{
    p.wrapping_byte_sub(count)
}

unsafe fn non_null_add__VeriFast_wrapper<T>(p: NonNull<T>, count: usize) -> NonNull<T>
/*@
req std::mem::size_of::<T>() > 0 &*& 0 <= count &*& count * std::mem::size_of::<T>() <= isize::MAX &*&
    pointer_within_limits(p.as_ptr() + count) == true &*& (p.as_ptr() + count) != 0 &*&
    LiveRange::<T>(p.as_ptr(), count, ?k, ?q, ?f, ?elems);
@*/
/*@
ens LiveRange::<T>(p.as_ptr(), count, k, q, f, elems) &*&
    result.as_ptr() == p.as_ptr() + count;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { p.add(count) }
}

unsafe fn non_zero_rem__VeriFast_wrapper(rem: usize) -> Result<(), NonZero<usize>>
//@ req thread_token(?t);
//@ ens thread_token(t) &*& <std::result::Result<(), std::num::NonZero<usize>>>.own(t, result);
//@ on_unwind_ens false;
//@ assume_correct
{
    NonZero::new(rem).map_or(Ok(()), Err)
}

fn call_fold__VeriFast_wrapper<B, T, F: FnMut(B, T) -> B>(f: &mut F, accum: B, item: T) -> B
//@ req thread_token(?t) &*& *f |-> ?f0 &*& <F>.own(t, f0) &*& <B>.own(t, accum) &*& <T>.own(t, item);
//@ ens thread_token(t) &*& *f |-> ?f1 &*& <F>.own(t, f1) &*& <B>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& *f |-> ?f1 &*& <F>.own(t, f1);
//@ assume_correct
{
    f(accum, item)
}

fn const_ptr_addr__VeriFast_wrapper<T>(p: *const T) -> usize
//@ req true;
//@ ens result == p as usize;
//@ on_unwind_ens false;
//@ assume_correct
{
    p.addr()
}

fn mut_ptr_addr__VeriFast_wrapper<T>(p: *mut T) -> usize
//@ req true;
//@ ens result == p as usize;
//@ on_unwind_ens false;
//@ assume_correct
{
    p.addr()
}

unsafe fn non_null_from_end__VeriFast_wrapper<T>(end: &*const T) -> NonNull<T>
//@ req [?f](*end |-> ?e) &*& e != 0 &*& pointer_within_limits(e) == true;
//@ ens [f](*end |-> e) &*& result.as_ptr() == e;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { *((end as *const *const T) as *const NonNull<T>) }
}

// Verified check that `core::iter::ExactSizeIterator::len`'s default implementation
// (`let (lower, upper) = self.size_hint(); assert_eq!(upper, Some(lower)); lower`)
// computes the exact remaining length `len` exposed in `IntoIter_share_`.
fn verify_exact_size_len_from_size_hint__VeriFast_wrapper<T, A: Allocator>(it: &IntoIter<T, A>) -> usize
//@ req thread_token(?t) &*& [?q]lifetime_token(?k) &*& [_]IntoIter_share_::<T, A>(k, t, it, ?ptr, ?len);
//@ ens thread_token(t) &*& [q]lifetime_token(k) &*& result == len;
/*@
safety_proof {
    open <IntoIter<T, A>>.share(?k, _t, it);
    call();
}
@*/
{
    //@ let it_r = precreate_ref(it);
    //@ init_ref_IntoIter_share_(it_r);
    //@ open_frac_borrow(k, ref_initialized_(it_r), q/2);
    //@ open [?f]ref_initialized_::<IntoIter<T, A>>(it_r)();
    let (lower, upper) = unsafe { &*(it as *const IntoIter<T, A>) }.size_hint();
    //@ close [f]ref_initialized_::<IntoIter<T, A>>(it_r)();
    //@ close_frac_borrow(f, ref_initialized_(it_r));
    //@ assert upper == Some(len);
    lower
}

unsafe fn non_null_read__VeriFast_wrapper<T>(p: NonNull<T>) -> T
//@ req *(p.as_ptr()) |-> ?v &*& p.as_ptr() as usize % std::mem::align_of::<T>() == 0;
//@ ens *(p.as_ptr()) |-?-> _ &*& result == v;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { p.read() }
}

unsafe fn non_null_read_copy__VeriFast_wrapper<T>(p: NonNull<T>) -> T
//@ req [?f](*(p.as_ptr()) |-> ?v) &*& p.as_ptr() as usize % std::mem::align_of::<T>() == 0;
//@ ens [f](*(p.as_ptr()) |-> v) &*& result == v;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { p.read() }
}

/*@
pred LiveAddRange<T>(p: *T, count: usize, k: lifetime_t, q: real, f: real, elems: list<T>) =
    if std::mem::size_of::<T>() == 0 {
        true
    } else {
        0 <= count &*& count * std::mem::size_of::<T>() <= isize::MAX &*&
        pointer_within_limits(p + count) == true &*& (p + count) != 0 &*&
        LiveRange::<T>(p, count, k, q, f, elems)
    };
@*/

unsafe fn non_null_add_any__VeriFast_wrapper<T>(p: NonNull<T>, count: usize) -> NonNull<T>
//@ req LiveAddRange::<T>(p.as_ptr(), count, ?k, ?q, ?f, ?elems);
//@ ens LiveAddRange::<T>(p.as_ptr(), count, k, q, f, elems) &*& result.as_ptr() == p.as_ptr() + count;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { p.add(count) }
}

/*@
pred LiveAllocSubrange<T>(alloc_id: alloc_id_t, buf: *T, cap: usize, start: usize, end: usize, f: real) =
    std::mem::size_of::<T>() > 0 &*&
    0 <= start &*& start <= end &*& end <= cap &*&
    cap * std::mem::size_of::<T>() <= isize::MAX &*&
    if start == end {
        true
    } else {
        Layout::new::<T>().repeat(cap) == some(pair(?allocLayout, ?stride)) &*&
        [f]alloc_block_in(alloc_id, buf as *u8, allocLayout)
    };

pred ValidSliceMem<T>(data: *T, len: usize, alloc_id: alloc_id_t, buf: *T, cap: usize, start: usize, f: real) =
    if std::mem::size_of::<T>() == 0 {
        true
    } else {
        LiveAllocSubrange::<T>(alloc_id, buf, cap, start, start + len, f) &*&
        data == buf + start
    };
@*/

unsafe fn non_null_offset_from_unsigned_alloc__VeriFast_wrapper<T>(p: NonNull<T>, origin: NonNull<T>) -> usize
/*@
req LiveAllocSubrange::<T>(?alloc_id, ?buf, ?cap, ?start, ?end, ?f) &*&
    origin.as_ptr() == buf + start &*&
    p.as_ptr() == buf + end;
@*/
/*@
ens LiveAllocSubrange::<T>(alloc_id, buf, cap, start, end, f) &*&
    result == end - start;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { p.offset_from_unsigned(origin) }
}

unsafe fn const_ptr_offset_from_unsigned_alloc__VeriFast_wrapper<T>(p: *const T, origin: *const T) -> usize
/*@
req LiveAllocSubrange::<T>(?alloc_id, origin, ?cap, 0, ?dist, ?f) &*&
    p == origin + dist;
@*/
/*@
ens LiveAllocSubrange::<T>(alloc_id, origin, cap, 0, dist, f) &*&
    result == dist;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { p.offset_from_unsigned(origin) }
}

unsafe fn exact_size_len_md__VeriFast_wrapper<T, A: Allocator>(it: &ManuallyDrop<IntoIter<T, A>>) -> usize
/*@
req thread_token(?t) &*&
    [_]IntoIter_share_::<T, A>(?k, t, it as *IntoIter<T, A>, ?ptr, ?len) &*&
    [?q]lifetime_token(k);
@*/
/*@
ens thread_token(t) &*&
    [q]lifetime_token(k) &*&
    result == len;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    it.len()
}

unsafe fn exact_size_len_ref__VeriFast_wrapper<T, A: Allocator>(it: *const IntoIter<T, A>) -> usize
/*@
req thread_token(?t) &*&
    [_]IntoIter_share_::<T, A>(?k, t, it, ?ptr, ?len) &*&
    [?q]lifetime_token(k);
@*/
/*@
ens thread_token(t) &*&
    [q]lifetime_token(k) &*&
    result == len;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { (&*it).len() }
}

unsafe fn slice_from_raw_parts__VeriFast_wrapper<'a, T>(data: *const T, len: usize) -> &'a [T]
/*@
req thread_token(?t) &*&
    data != 0 &*&
    data as usize % std::mem::align_of::<T>() == 0 &*&
    0 <= len &*& len * std::mem::size_of::<T>() <= isize::MAX &*&
    [_]array_share::<T>('a, t, data, len) &*&
    ValidSliceMem::<T>(data, len, ?alloc_id, ?buf, ?cap, ?start, ?f);
@*/
/*@
ens thread_token(t) &*&
    strip_pointer_metadata(result as pointer) as *T == data &*&
    result.len() == len &*&
    [_](<[T]>.share('a, t, result)) &*&
    ValidSliceMem::<T>(data, len, alloc_id, buf, cap, start, f);
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { slice::from_raw_parts(data, len) }
}

unsafe fn exact_size_len_ptr__VeriFast_wrapper<'b, T, A: Allocator>(it: *const &'b mut IntoIter<T, A>) -> usize
/*@
req thread_token(?t) &*&
    [?f]points_to::<&'b mut IntoIter<T, A>>(it, ?p) &*&
    [_]IntoIter_share_::<T, A>(?k, t, p, ?ptr, ?len) &*&
    [?q]lifetime_token(k);
@*/
/*@
ens thread_token(t) &*&
    [f]points_to::<&'b mut IntoIter<T, A>>(it, p) &*&
    [q]lifetime_token(k) &*&
    result == len;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { (&*it).len() }
}

// Verified (zero `assume_correct`) body of private `IntoIter::as_raw_mut_slice`.
// Marked `unsafe fn` solely because VeriFast 26.10 cannot yet synthesize a
// default `<*mut [T]>.own` predicate for safe functions returning fat raw slice
// pointers; `refinement-checker` inlines this into `IntoIter::as_raw_mut_slice`.
unsafe fn as_raw_mut_slice_body__VeriFast_wrapper<'s, T, A: Allocator>(this: *const &'s mut IntoIter<T, A>) -> *mut [T]
//@ req thread_token(?t) &*& [?f]points_to::<&'s mut IntoIter<T, A>>(this, ?this_p0) &*& *this_p0 |-> ?self0 &*& IntoIter_own_len::<T, A>(t, self0, ?len);
//@ ens thread_token(t) &*& [f]points_to::<&'s mut IntoIter<T, A>>(this, this_p0) &*& *this_p0 |-> ?self1 &*& IntoIter_own_len::<T, A>(t, self1, len) &*& self1.buf == self0.buf &*& self1.cap == self0.cap &*& self1.ptr == self0.ptr &*& self1.end == self0.end &*& result as *T == self0.ptr.as_ptr() &*& strip_pointer_metadata(result as pointer) as *T == self0.ptr.as_ptr() &*& result.len() == len;
{
    //@ open_points_to(this_p0);
    //@ open IntoIter_own_len::<T, A>(t, self0, len);
    //@ assert Allocator(t, self0.alloc, ?alloc_id);
    let ptr = unsafe { (*this).ptr.as_ptr() };
    //@ let k_len = begin_lifetime();
    //@ close IntoIter_val_fbc::<T, A>(t, this_p0, self0, alloc_id, len)();
    //@ borrow(k_len, IntoIter_val_fbc::<T, A>(t, this_p0, self0, alloc_id, len));
    //@ IntoIter_share_val_fbc::<T, A>(k_len, t, this_p0, self0, alloc_id, len);
    let cur_len = unsafe { exact_size_len_ptr__VeriFast_wrapper/*@::<T, A, 's>@*/(this) };
    //@ end_lifetime(k_len);
    //@ borrow_end(k_len, IntoIter_val_fbc::<T, A>(t, this_p0, self0, alloc_id, len));
    //@ open IntoIter_val_fbc::<T, A>(t, this_p0, self0, alloc_id, len)();
    let res = ptr.cast_slice(cur_len);
    //@ close_points_to(this_p0);
    //@ assert *this_p0 |-> ?self1;
    //@ close IntoIter_own_len::<T, A>(t, self1, len);
    res
}

// Call-site bridge to `IntoIter::as_raw_mut_slice`, carrying the exact spec
// proved above by `as_raw_mut_slice_body__VeriFast_wrapper` (inlined by
// `refinement-checker` at every caller).
unsafe fn as_raw_mut_slice_call__VeriFast_wrapper<T, A: Allocator>(this: &mut IntoIter<T, A>) -> *mut [T]
//@ req thread_token(?t) &*& *this |-> ?self0 &*& IntoIter_own_len::<T, A>(t, self0, ?len);
//@ ens thread_token(t) &*& *this |-> ?self1 &*& IntoIter_own_len::<T, A>(t, self1, len) &*& self1.buf == self0.buf &*& self1.cap == self0.cap &*& self1.ptr == self0.ptr &*& self1.end == self0.end &*& result as *T == self0.ptr.as_ptr() &*& strip_pointer_metadata(result as pointer) as *T == self0.ptr.as_ptr() &*& result.len() == len;
//@ on_unwind_ens false;
//@ assume_correct
{
    this.as_raw_mut_slice()
}

// Manually mirroring what `Vec` has,
// because otherwise we get `T: RefUnwindSafe` from `NonNull`.
#[stable(feature = "catch_unwind", since = "1.9.0")]
impl<T: UnwindSafe, A: Allocator + UnwindSafe> UnwindSafe for IntoIter<T, A> {}

#[stable(feature = "vec_intoiter_debug", since = "1.13.0")]
impl<T: fmt::Debug, A: Allocator> fmt::Debug for IntoIter<T, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("IntoIter").field(&self.as_slice()).finish()
    }
}

impl<T, A: Allocator> IntoIter<T, A> {
    /// Returns the remaining items of this iterator as a slice.
    ///
    /// # Examples
    ///
    /// ```
    /// let vec = vec!['a', 'b', 'c'];
    /// let mut into_iter = vec.into_iter();
    /// assert_eq!(into_iter.as_slice(), &['a', 'b', 'c']);
    /// let _ = into_iter.next().unwrap();
    /// assert_eq!(into_iter.as_slice(), &['b', 'c']);
    /// ```
    #[stable(feature = "vec_into_iter_as_slice", since = "1.15.0")]
    pub fn as_slice<'a>(&'a self) -> &'a [T]
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]IntoIter_share_::<T, A>('a, t, self, ?ptr, ?len) &*& [_]array_share::<T>('a, t, ptr, len);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& [_](<[T]>.share('a, t, result)) &*& strip_pointer_metadata(result as pointer) as *T == ptr &*& result.len() == len;
    /*@
    safety_proof {
        open <IntoIter<T, A>>.share('a, _t, self);
        let r = call();
    }
    @*/
    {
        //@ open IntoIter_share_::<T, A>('a, t, self, ptr, len);
        //@ assert [_]std::alloc::Allocator_share('a, t, &(*self).alloc, ?alloc_id);
        //@ assert [_]exists::<IntoIter<T, A>>(?v);
        //@ open_frac_borrow('a, IntoIter_shared_val::<T, A>(self, v), q/2);
        //@ open [?f]IntoIter_shared_val::<T, A>(self, v)();
        let p: *const T = self.ptr.as_ptr();
        //@ close [f]IntoIter_shared_val::<T, A>(self, v)();
        //@ close_frac_borrow(f, IntoIter_shared_val::<T, A>(self, v));
        let cur_len = unsafe { exact_size_len_ref__VeriFast_wrapper(self) };
        /*@ {
        if std::mem::size_of::<T>() == 0 {
            close ValidSliceMem::<T>(p, len, alloc_id, v.buf.as_ptr(), v.cap, 0, 1);
        } else {
            assert [_]exists::<usize>(?adv);
            assert [_]exists::<Layout>(?allocLayout);
            std::alloc::Layout_inv(Layout::new::<T>());
            open_frac_borrow('a, IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout), q/2);
            open [?fa]IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout)();
            close LiveAllocSubrange::<T>(alloc_id, v.buf.as_ptr(), v.cap, adv, adv + len, fa);
            close ValidSliceMem::<T>(p, len, alloc_id, v.buf.as_ptr(), v.cap, adv, fa);
        }
        } @*/
        // ignore-tidy-undocumented-unsafe
        let res = unsafe { slice_from_raw_parts__VeriFast_wrapper/*@::<'a, T>@*/(p, cur_len) };
        /*@ {
        open ValidSliceMem::<T>(p, len, alloc_id, v.buf.as_ptr(), v.cap, ?adv0, ?fa);
        if std::mem::size_of::<T>() != 0 {
            assert [_]exists::<Layout>(?allocLayout);
            open LiveAllocSubrange::<T>(alloc_id, v.buf.as_ptr(), v.cap, adv0, adv0 + len, fa);
            close [fa]IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout)();
            close_frac_borrow(fa, IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout));
        }
        } @*/
        res
    }

    /// Returns the remaining items of this iterator as a mutable slice.
    ///
    /// # Examples
    ///
    /// ```
    /// let vec = vec!['a', 'b', 'c'];
    /// let mut into_iter = vec.into_iter();
    /// assert_eq!(into_iter.as_slice(), &['a', 'b', 'c']);
    /// into_iter.as_mut_slice()[2] = 'z';
    /// assert_eq!(into_iter.next().unwrap(), 'a');
    /// assert_eq!(into_iter.next().unwrap(), 'b');
    /// assert_eq!(into_iter.next().unwrap(), 'z');
    /// ```
    #[stable(feature = "vec_into_iter_as_slice", since = "1.15.0")]
    pub fn as_mut_slice<'a>(&'a mut self) -> &'a mut [T]
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& full_borrow('a, <IntoIter<T, A>>.full_borrow_content(t, self));
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& full_borrow('a, <[T]>.full_borrow_content(t, result));
    {
        // Rust well-formedness for `&'a mut IntoIter<T, A>` guarantees `A: 'a`
        // (same `TODO: Make this a precondition` as VeriFast's `Vec_share_full`).
        //@ assume(lifetime_inclusion('a, lft_of_type::<A>()) == true);
        //@ let klong = open_full_borrow_strong('a, <IntoIter<T, A>>.full_borrow_content(t, self), q);
        //@ open_full_borrow_content::<IntoIter<T, A>>(t, self);
        //@ assert *self |-> ?self0;
        //@ let len = IntoIter_own_to_len::<T, A>(t, self0);
        // ignore-tidy-undocumented-unsafe
        let raw = unsafe { as_raw_mut_slice_call__VeriFast_wrapper(self) };
        //@ assert *self |-> ?self1;
        //@ open IntoIter_own_len::<T, A>(t, self1, len);
        //@ assert Allocator(t, self1.alloc, ?alloc_id);
        //@ std::alloc::Allocator_inv();
        //@ lifetime_inclusion_trans('a, lft_of_type::<A>(), alloc_id.lft);
        /*@ {
        if std::mem::size_of::<T>() == 0 {
            assert array_at_lft(alloc_id.lft, self1.ptr.as_ptr(), len, ?elems_z);
            close array_at_lft_fbc::<T>(alloc_id.lft, t, self1.ptr.as_ptr(), len)();
            {
                pred Ctx() =
                    *self |-> self1 &*&
                    Allocator(t, self1.alloc, alloc_id) &*&
                    self1.buf.as_ptr() as usize % std::mem::align_of::<T>() == 0 &*&
                    pointer_within_limits(self1.buf.as_ptr()) == true &*&
                    0 <= (self1.end as usize) &*& (self1.end as usize) <= usize::MAX &*&
                    (self1.end as pointer) == pointer_ctor((self1.ptr.as_ptr() as pointer).provenance, self1.end as usize, pointer_metadata_none) &*&
                    self1.ptr == self1.buf &*&
                    len == std::num::wrapping_sub_usize(self1.end as usize, self1.ptr.as_ptr() as usize) &*&
                    len <= self1.cap &*&
                    (self1.cap == 0 || self1.cap == usize::MAX);
                produce_lem_ptr_chunk full_borrow_convert_strong(
                    Ctx,
                    array_at_lft_fbc::<T>(alloc_id.lft, t, self1.ptr.as_ptr(), len),
                    klong,
                    <IntoIter<T, A>>.full_borrow_content(t, self)
                )() {
                    open Ctx();
                    open array_at_lft_fbc::<T>(alloc_id.lft, t, self1.ptr.as_ptr(), len)();
                    close <IntoIter<T, A>>.own(t, self1);
                    close_full_borrow_content::<IntoIter<T, A>>(t, self);
                } {
                    close Ctx();
                    close_full_borrow_strong(
                        klong,
                        <IntoIter<T, A>>.full_borrow_content(t, self),
                        array_at_lft_fbc::<T>(alloc_id.lft, t, self1.ptr.as_ptr(), len)
                    );
                }
            }
        } else {
            open IntoIter_non_zst_buf::<T, A>(t, self1.buf, self1.cap, alloc_id, self1.ptr, self1.end, ?adv, ?end_idx, ?elems);
            close array_at_lft_fbc::<T>(alloc_id.lft, t, self1.ptr.as_ptr(), len)();
            {
                pred Ctx() =
                    *self |-> self1 &*&
                    Allocator(t, self1.alloc, alloc_id) &*&
                    self1.buf.as_ptr() as usize % std::mem::align_of::<T>() == 0 &*&
                    pointer_within_limits(self1.buf.as_ptr()) == true &*&
                    0 <= (self1.end as usize) &*& (self1.end as usize) <= usize::MAX &*& pointer_within_limits(self1.end) == true &*&
                    (self1.end as pointer) == pointer_ctor((self1.ptr.as_ptr() as pointer).provenance, self1.end as usize, pointer_metadata_none) &*&
                    0 <= adv &*& adv <= end_idx &*& end_idx <= self1.cap &*&
                    len == end_idx - adv &*&
                    self1.cap * std::mem::size_of::<T>() <= isize::MAX &*&
                    (if self1.cap == 0 {
                        true
                    } else {
                        Layout::new::<T>().repeat(self1.cap) == some(pair(?allocLayout, ?stride)) &*&
                        alloc_block_in(alloc_id, self1.buf.as_ptr() as *u8, allocLayout)
                    }) &*&
                    self1.ptr.as_ptr() == self1.buf.as_ptr() + adv &*&
                    self1.end == self1.buf.as_ptr() + end_idx &*&
                    self1.end != 0 &*&
                    array_at_lft_(alloc_id.lft, self1.buf.as_ptr(), adv, _) &*&
                    array_at_lft_(alloc_id.lft, self1.buf.as_ptr() + end_idx, self1.cap - end_idx, _);
                produce_lem_ptr_chunk full_borrow_convert_strong(
                    Ctx,
                    array_at_lft_fbc::<T>(alloc_id.lft, t, self1.ptr.as_ptr(), len),
                    klong,
                    <IntoIter<T, A>>.full_borrow_content(t, self)
                )() {
                    open Ctx();
                    open array_at_lft_fbc::<T>(alloc_id.lft, t, self1.ptr.as_ptr(), len)();
                    assert array_at_lft(alloc_id.lft, self1.ptr.as_ptr(), len, ?elems2);
                    close IntoIter_non_zst_buf::<T, A>(t, self1.buf, self1.cap, alloc_id, self1.ptr, self1.end, adv, end_idx, elems2);
                    close <IntoIter<T, A>>.own(t, self1);
                    close_full_borrow_content::<IntoIter<T, A>>(t, self);
                } {
                    close Ctx();
                    close_full_borrow_strong(
                        klong,
                        <IntoIter<T, A>>.full_borrow_content(t, self),
                        array_at_lft_fbc::<T>(alloc_id.lft, t, self1.ptr.as_ptr(), len)
                    );
                }
            }
        }
        full_borrow_mono(klong, 'a, array_at_lft_fbc::<T>(alloc_id.lft, t, self1.ptr.as_ptr(), len));
        array_at_lft_fbc_to_slice_fbc::<T>('a, alloc_id.lft, t, raw);
        } @*/
        unsafe { &mut *raw }
    }

    /// Returns a reference to the underlying allocator.
    #[stable(feature = "vec_into_iter_allocator", since = "1.101.0")]
    #[inline]
    pub fn allocator(&self) -> &A {
        &self.alloc
    }

    fn as_raw_mut_slice(&mut self) -> *mut [T] {
        unsafe { as_raw_mut_slice_body__VeriFast_wrapper(&self) }
    }

    /// Drops remaining elements and relinquishes the backing allocation.
    ///
    /// This method guarantees it won't panic before relinquishing the backing
    /// allocation.
    ///
    /// This is roughly equivalent to the following, but more efficient
    ///
    /// ```
    /// # let mut vec = Vec::<u8>::with_capacity(10);
    /// # let ptr = vec.as_mut_ptr();
    /// # let mut into_iter = vec.into_iter();
    /// let mut into_iter = std::mem::replace(&mut into_iter, Vec::new().into_iter());
    /// (&mut into_iter).for_each(drop);
    /// std::mem::forget(into_iter);
    /// # // FIXME(https://github.com/rust-lang/miri/issues/3670):
    /// # // use -Zmiri-disable-leak-check instead of unleaking in tests meant to leak.
    /// # drop(unsafe { Vec::<u8>::from_raw_parts(ptr, 0, 10) });
    /// ```
    ///
    /// This method is used by in-place iteration, refer to the vec::in_place_collect
    /// documentation for an overview.
    #[cfg(not(no_global_oom_handling))]
    pub(super) fn forget_allocation_drop_remaining(&mut self)
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?self0 &*& <IntoIter<T, A>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <IntoIter<T, A>>.own(t, self1) &*& self1.cap == 0 &*& self1.ptr == self1.buf &*& self1.end == self1.buf.as_ptr();
    {
        //@ assert lifetime_token(?flft);
        //@ let len = IntoIter_own_to_len::<T, A>(t, self0);
        let remaining = unsafe { as_raw_mut_slice_call__VeriFast_wrapper(self) };
        //@ assert *self |-> ?self_mid;
        //@ open_points_to(self);
        //@ open IntoIter_own_len::<T, A>(t, self_mid, len);
        //@ assert Allocator(t, self_mid.alloc, ?alloc_id);
        //@ std::alloc::Allocator_inv();
        //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
        /*@ {
        if std::mem::size_of::<T>() == 0 {
            assert array_at_lft(alloc_id.lft, self_mid.ptr.as_ptr(), len, ?elems_z);
            close_slice_own_from_foreach::<T>(t, elems_z);
        } else {
            open IntoIter_non_zst_buf::<T, A>(t, self_mid.buf, self_mid.cap, alloc_id, self_mid.ptr, self_mid.end, ?adv, ?end_idx, ?elems);
            if self_mid.cap != 0 {
                leak alloc_block_in(alloc_id, self_mid.buf.as_ptr() as *u8, _);
            }
            leak array_at_lft_(alloc_id.lft, self_mid.buf.as_ptr(), adv, _);
            leak array_at_lft_(alloc_id.lft, self_mid.buf.as_ptr() + end_idx, self_mid.cap - end_idx, _);
            close_slice_own_from_foreach::<T>(t, elems);
        }
        } @*/

        // overwrite the individual fields instead of creating a new
        // struct and then overwriting &mut self.
        // this creates less assembly
        self.cap = 0;
        {
            let /*@~mut@*/ rv = RawVec::<T>::new();
            //@ assert RawVec::<T, alloc::Global>(t, ?rv_v, ?rv_alloc_id, ?rv_ptr, ?rv_cap);
            //@ RawVec_inv::<T, alloc::Global>();
            //@ let k_rv = begin_lifetime();
            //@ close_points_to(&rv);
            //@ points_to_limits(&rv);
            //@ share_RawVec(k_rv, &rv);
            //@ let rv_ref = precreate_ref(&rv);
            //@ init_ref_RawVec_(rv_ref);
            //@ open_frac_borrow(k_rv, ref_initialized_(rv_ref), 1/2);
            //@ open [?f_rv]ref_initialized_::<RawVec<T, alloc::Global>>(rv_ref)();
            self.buf = rv.non_null();
            //@ close [f_rv]ref_initialized_::<RawVec<T, alloc::Global>>(rv_ref)();
            //@ close_frac_borrow(f_rv, ref_initialized_(rv_ref));
            //@ end_lifetime(k_rv);
            //@ end_share_RawVec(&rv);
            //@ assert *(&rv) |-> ?rv_v1;
            //@ RawVec_to_own(rv_v1);
        }
        //@ assert points_to_::<RawVec<T, alloc::Global>>(?rv_p, _);
        //@ open_points_to_(rv_p);
        self.ptr = self.buf;
        self.end = self.buf.as_ptr();
        /*@ {
        let new_buf = (*self).buf;
        std::ptr::NonNull_Sized_as_ptr(new_buf);
        if std::mem::size_of::<T>() == 0 {
            wrapping_sub_usize_zero(new_buf.as_ptr() as usize, new_buf.as_ptr() as usize);
            close array_at_lft::<T>(alloc_id.lft, new_buf.as_ptr(), 0, nil);
            close foreach(nil, own::<T>(t));
        } else {
            close array_at_lft_::<T>(alloc_id.lft, new_buf.as_ptr(), 0, nil);
            close array_at_lft::<T>(alloc_id.lft, new_buf.as_ptr(), 0, nil);
            close foreach(nil, own::<T>(t));
            close array_at_lft_::<T>(alloc_id.lft, new_buf.as_ptr(), 0, nil);
            close IntoIter_non_zst_buf::<T, A>(t, new_buf, 0, alloc_id, new_buf, new_buf.as_ptr(), 0, 0, nil);
        }
        close_points_to(self);
        close <IntoIter<T, A>>.own(t, *self);
        } @*/

        //@ let q_alloc = lifetime_token_trade(flft, 1/2, alloc_id.lft);
        //@ close_points_to_slice_at_lft(remaining);
        //@ open_points_to_at_lft(remaining, q_alloc/2);
        // Dropping the remaining elements can panic, so this needs to be
        // done only after updating the other fields.
        // ignore-tidy-undocumented-unsafe
        unsafe {
            ptr::drop_in_place(remaining);
        }
        //@ close_points_to_at_lft_(remaining);
        //@ open_points_to_slice_at_lft_(remaining);
        //@ lifetime_token_trade_back(q_alloc, alloc_id.lft);
        //@ leak array_at_lft_(alloc_id.lft, self0.ptr.as_ptr(), len, _);
    }

    /// Forgets to Drop the remaining elements while still allowing the backing allocation to be freed.
    ///
    /// This method does not consume `self`, and leaves deallocation to `impl Drop for IntoIter`.
    /// If consuming `self` is possible, consider calling
    /// [`Self::forget_remaining_elements_and_dealloc()`] instead.
    pub(crate) fn forget_remaining_elements(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <IntoIter<T, A>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <IntoIter<T, A>>.own(t, self1) &*& self1.end == self1.ptr.as_ptr();
    {
        //@ open_points_to(self);
        //@ open <IntoIter<T, A>>.own(t, self0);
        // For the ZST case, it is crucial that we mutate `end` here, not `ptr`.
        // `ptr` must stay aligned, while `end` may be unaligned.
        self.end = self.ptr.as_ptr();
        /*@ {
        std::ptr::NonNull_Sized_as_ptr(self0.ptr);
        if std::mem::size_of::<T>() == 0 {
            assert array_at_lft(?k, self0.ptr.as_ptr(), ?len, ?elems);
            leak foreach(elems, own::<T>(t));
            leak array_at_lft(k, self0.ptr.as_ptr(), len, elems);
            close array_at_lft::<T>(k, self0.ptr.as_ptr(), 0, nil);
            close foreach(nil, own::<T>(t));
        } else {
            open IntoIter_non_zst_buf::<T, A>(t, self0.buf, self0.cap, ?alloc_id, self0.ptr, self0.end, ?adv, ?end_idx, ?elems);
            leak foreach(elems, own::<T>(t));
            array_at_lft_to_array_at_lft_::<T>(self0.ptr.as_ptr());
            array_at_lft__join::<T>(self0.buf.as_ptr() + adv);
            close array_at_lft::<T>(alloc_id.lft, self0.ptr.as_ptr(), 0, nil);
            close foreach(nil, own::<T>(t));
            close IntoIter_non_zst_buf::<T, A>(t, self0.buf, self0.cap, alloc_id, self0.ptr, self0.ptr.as_ptr(), adv, adv, nil);
        }
        close_points_to(self);
        close <IntoIter<T, A>>.own(t, *self);
        } @*/
    }

    /// Forgets to Drop the remaining elements and frees the backing allocation.
    /// Consuming version of [`Self::forget_remaining_elements()`].
    ///
    /// This can be used in place of `drop(self)` when `self` is known to be exhausted,
    /// to avoid producing a needless `drop_in_place::<[T]>()`.
    #[inline]
    pub(crate) fn forget_remaining_elements_and_dealloc(self)
    //@ req thread_token(?t) &*& t == currentThread &*& IntoIter_raw_buf::<T, A>(t, self);
    //@ ens thread_token(t);
    /*@
    safety_proof {
        IntoIter_own_to_raw_buf::<T, A>(_t, self);
        call();
    }
    @*/
    {
        let mut this = ManuallyDrop::new(self);
        // SAFETY: `this` is in ManuallyDrop, so it will not be double-freed.
        unsafe {
            this.dealloc_only();
        }
    }

    /// Frees the allocation, without checking or dropping anything else.
    ///
    /// The safe version of this method is [`Self::forget_remaining_elements_and_dealloc()`].
    /// This function exists only to share code between that method and the `impl Drop`.
    ///
    /// # Safety
    ///
    /// This function must only be called with an [`IntoIter`] that is not going to be dropped
    /// or otherwise used in any way, either because it is being forgotten or because its `Drop`
    /// is already executing; otherwise a double-free will occur, and possibly a read from freed
    /// memory if there are any remaining elements.
    #[inline]
    unsafe fn dealloc_only(&mut self)
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?self0 &*& IntoIter_raw_buf::<T, A>(t, self0);
    //@ ens thread_token(t) &*& (*self).buf |-> _ &*& (*self).cap |-> _ &*& (*self).alloc |-?-> _ &*& (*self).ptr |-> _ &*& (*self).end |-> _ &*& struct_IntoIter_padding(self);
    {
        //@ open_points_to(self);
        //@ open IntoIter_raw_buf::<T, A>(t, self0);
        //@ assert Allocator(t, self0.alloc, ?alloc_id);
        // SAFETY: our caller promises not to touch `*self` again.
        let alloc = unsafe { manually_drop_take__VeriFast_wrapper(&mut self.alloc) };
        /*@
        if std::mem::size_of::<T>() != 0 {
            std::alloc::Layout_inv(Layout::new::<T>());
            if self0.cap != 0 { raw_vec::mul_zero(self0.cap, std::mem::size_of::<T>()); }
        }
        @*/
        // SAFETY: We're using this to deallocate a preexisting `RawVec`.
        {
            let mut _rv = unsafe { RawVec::from_nonnull_in(self.buf, self.cap, alloc) };
            /*@ {
            assert RawVec(t, ?rv_val, alloc_id, self0.buf.as_ptr(), ?cap_);
            if std::mem::size_of::<T>() == 0 {
                close array_at_lft_::<u8>(alloc_id.lft, self0.buf.as_ptr() as *u8, 0, nil);
                u8s_at_lft__to_array_at_lft_::<T>(self0.buf.as_ptr(), cap_);
            }
            RawVec_to_own(rv_val);
            close_points_to(&_rv);
            } @*/
        }
        //@ assert points_to_::<RawVec<T, A>>(?rv_p, _);
        //@ open_points_to_(rv_p);
        //@ open_points_to_(&(*rv_p).inner);
    }

    #[cfg(not(no_global_oom_handling))]
    #[inline]
    pub(crate) fn into_vecdeque(self) -> VecDeque<T, A>
    //@ req thread_token(?t) &*& t == currentThread &*& <IntoIter<T, A>>.own(t, self);
    //@ ens thread_token(t) &*& <VecDeque<T, A>>.own(t, result);
    {
        //@ let self0 = self;
        // Keep our `Drop` impl from dropping the elements and the allocator
        let mut this = ManuallyDrop::new(self);
        //@ let this_p = &this as *IntoIter<T, A>;
        //@ let len0 = IntoIter_own_to_len::<T, A>(t, self0);
        //@ open IntoIter_own_len::<T, A>(t, self0, len0);
        //@ assert Allocator(t, self0.alloc, ?alloc_id);
        //@ std::ptr::NonNull_Sized_as_ptr(self0.buf);
        //@ std::ptr::NonNull_as_ptr_nonnull(self0.buf);
        //@ std::alloc::Layout_inv(Layout::new::<T>());

        //@ let r_buf = precreate_ref(&this);
        //@ init_ref_readonly(r_buf, 1/2);
        //@ open_points_to(r_buf);
        let buf = this.buf.as_ptr();
        //@ close_points_to(r_buf, 1/2);
        //@ end_ref_readonly(r_buf);
        let initialized = if T::IS_ZST || {
            //@ open_points_to(this_p);
            //@ let k_len = begin_lifetime();
            //@ close IntoIter_val_fbc::<T, A>(t, this_p, self0, alloc_id, len0)();
            //@ borrow(k_len, IntoIter_val_fbc::<T, A>(t, this_p, self0, alloc_id, len0));
            //@ IntoIter_share_val_fbc::<T, A>(k_len, t, this_p, self0, alloc_id, len0);
            //@ let this_r = precreate_ref(&this);
            //@ init_ref_IntoIter_share_(this_r as *IntoIter<T, A>);
            //@ open_frac_borrow(k_len, ref_initialized_(this_r as *IntoIter<T, A>), 1/2);
            //@ open [?f_r]ref_initialized_::<IntoIter<T, A>>(this_r as *IntoIter<T, A>)();
            let this_len_r = unsafe { exact_size_len_md__VeriFast_wrapper(&this) };
            //@ close [f_r]ref_initialized_::<IntoIter<T, A>>(this_r as *IntoIter<T, A>)();
            //@ close_frac_borrow(f_r, ref_initialized_(this_r as *IntoIter<T, A>));
            //@ end_lifetime(k_len);
            //@ borrow_end(k_len, IntoIter_val_fbc::<T, A>(t, this_p, self0, alloc_id, len0));
            //@ open IntoIter_val_fbc::<T, A>(t, this_p, self0, alloc_id, len0)();
            //@ close_points_to(this_p);
            this_len_r == 0
        } {
            //@ open_points_to(this_p);
            //@ let k_len2 = begin_lifetime();
            //@ close IntoIter_val_fbc::<T, A>(t, this_p, self0, alloc_id, len0)();
            //@ borrow(k_len2, IntoIter_val_fbc::<T, A>(t, this_p, self0, alloc_id, len0));
            //@ IntoIter_share_val_fbc::<T, A>(k_len2, t, this_p, self0, alloc_id, len0);
            //@ let this_r2 = precreate_ref(&this);
            //@ init_ref_IntoIter_share_(this_r2 as *IntoIter<T, A>);
            //@ open_frac_borrow(k_len2, ref_initialized_(this_r2 as *IntoIter<T, A>), 1/2);
            //@ open [?f_r2]ref_initialized_::<IntoIter<T, A>>(this_r2 as *IntoIter<T, A>)();
            let cur_len2 = unsafe { exact_size_len_md__VeriFast_wrapper(&this) };
            //@ close [f_r2]ref_initialized_::<IntoIter<T, A>>(this_r2 as *IntoIter<T, A>)();
            //@ close_frac_borrow(f_r2, ref_initialized_(this_r2 as *IntoIter<T, A>));
            //@ end_lifetime(k_len2);
            //@ borrow_end(k_len2, IntoIter_val_fbc::<T, A>(t, this_p, self0, alloc_id, len0));
            //@ open IntoIter_val_fbc::<T, A>(t, this_p, self0, alloc_id, len0)();
            //@ close_points_to(this_p);
            // All the pointers are the same for ZSTs, so it's fine to
            // say that they're all at the beginning of the "allocation".
            // For non-ZSTs, we have length 0, so we can choose the (empty)
            // range to be at the start of the buffer.
            //
            // Due to `0` ≤ `this.len()` ≤ `this.cap`, the range is well-formed,
            // and due to the argument above it spans exactly the elements of
            // this iterator. Because `init.start` = `0`, it follows that either
            // `init.start` < `cap` or `cap` = `init.start` = `0`; thus the range
            // satisfies the requirements of `from_contiguous_raw_parts_in`.
            0..cur_len2
        } else {
            // SAFETY: `this.ptr` and `this.end` are created via offsets of `this.buf`,
            // so they point to the same allocation. We have `this.buf` ≤ `this.ptr` ≤ `this.end`,
            // so this cannot wrap, and will produce a well-formed range that spans exactly
            // the elements of this iterator.
            //
            // Additionally, due to `end ≤ buf + cap`, we have `init.start` ≤ `init.end` ≤ `cap`.
            // Due to the length check above, `init.start < cap`, so the range satisfies the
            // requirements of `from_contiguous_raw_parts_in`.
            //@ open IntoIter_non_zst_buf::<T, A>(t, self0.buf, self0.cap, alloc_id, self0.ptr, self0.end, ?adv, ?end_idx, ?elems);
            //@ let r_ptr = precreate_ref(&this);
            //@ init_ref_readonly(r_ptr, 1/2);
            //@ open_points_to(r_ptr);
            let p_val = this.ptr;
            //@ close_points_to(r_ptr, 1/2);
            //@ end_ref_readonly(r_ptr);
            //@ let r_b2 = precreate_ref(&this);
            //@ init_ref_readonly(r_b2, 1/2);
            //@ open_points_to(r_b2);
            let b_val = this.buf;
            //@ close_points_to(r_b2, 1/2);
            //@ end_ref_readonly(r_b2);
            //@ close LiveAllocSubrange::<T>(alloc_id, self0.buf.as_ptr(), self0.cap, 0, adv, 1);
            let start = unsafe { non_null_offset_from_unsigned_alloc__VeriFast_wrapper(p_val, b_val) };
            //@ open LiveAllocSubrange::<T>(alloc_id, self0.buf.as_ptr(), self0.cap, 0, adv, 1);
            //@ let r_end = precreate_ref(&this);
            //@ init_ref_readonly(r_end, 1/2);
            //@ open_points_to(r_end);
            let e_val = this.end;
            //@ close_points_to(r_end, 1/2);
            //@ end_ref_readonly(r_end);
            //@ close LiveAllocSubrange::<T>(alloc_id, self0.buf.as_ptr(), self0.cap, 0, end_idx, 1);
            let end_i = unsafe { const_ptr_offset_from_unsigned_alloc__VeriFast_wrapper(e_val, buf) };
            //@ open LiveAllocSubrange::<T>(alloc_id, self0.buf.as_ptr(), self0.cap, 0, end_idx, 1);
            //@ close IntoIter_non_zst_buf::<T, A>(t, self0.buf, self0.cap, alloc_id, self0.ptr, self0.end, adv, end_idx, elems);
            start..end_i
        };

        //@ let r_cap = precreate_ref(&this);
        //@ init_ref_readonly(r_cap, 1/2);
        //@ open_points_to(r_cap);
        let cap = this.cap;
        //@ close_points_to(r_cap, 1/2);
        //@ end_ref_readonly(r_cap);
        //@ open_points_to(this_p);
        // SAFETY: `this` is forgotten afterwards, so we can move out the allocator.
        let alloc = unsafe { manually_drop_take__VeriFast_wrapper(&mut this.alloc) };

        /*@ {
        if std::mem::size_of::<T>() != 0 {
            open IntoIter_non_zst_buf::<T, A>(t, self0.buf, self0.cap, alloc_id, self0.ptr, self0.end, ?adv1, ?end1, ?elems1);
            if len0 == 0 {
                open array_at_lft::<T>(alloc_id.lft, self0.ptr.as_ptr(), 0, elems1);
                array_at_lft__join::<T>(self0.buf.as_ptr());
                close array_at_lft_::<T>(alloc_id.lft, self0.buf.as_ptr(), 0, nil);
                close array_at_lft::<T>(alloc_id.lft, self0.buf.as_ptr(), 0, nil);
            }
        }
        } @*/
        // SAFETY: This allocation originally came from a `Vec`, so it satisfies all
        // requirements for the `buf` pointer with capacity `cap` allocated in `alloc`.
        // Correctness of `initialized` was shown above.
        unsafe { VecDeque::from_contiguous_raw_parts_in(buf, initialized, cap, alloc) }
    }
}

#[stable(feature = "vec_intoiter_as_ref", since = "1.46.0")]
impl<T, A: Allocator> AsRef<[T]> for IntoIter<T, A> {
    fn as_ref(&self) -> &[T] {
        self.as_slice()
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T: Send, A: Allocator + Send> Send for IntoIter<T, A> {}
#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T: Sync, A: Allocator + Sync> Sync for IntoIter<T, A> {}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A: Allocator> Iterator for IntoIter<T, A> {
    type Item = T;

    #[inline]
    fn next(&mut self) -> Option<T>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <IntoIter<T, A>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <IntoIter<T, A>>.own(t, self1) &*& <std::option::Option<T>>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?self1 &*& <IntoIter<T, A>>.own(t, self1);
    {
        //@ assert lifetime_token(?flft);
        //@ open_points_to(self);
        //@ open <IntoIter<T, A>>.own(t, self0);
        //@ assert Allocator(t, self0.alloc, ?alloc_id);
        //@ std::alloc::Allocator_inv();
        //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
        //@ std::ptr::NonNull_Sized_as_ptr(self0.ptr);
        let ptr = if T::IS_ZST {
            if self.ptr.as_ptr() == self.end as *mut T {
                /*@ {
                close_points_to(self);
                close <IntoIter<T, A>>.own(t, *self);
                close <std::option::Option<T>>.own(t, None);
                } @*/
                return None;
            }
            // `ptr` has to stay where it is to remain aligned, so we reduce the length by 1 by
            // reducing the `end`.
            //@ wrapping_sub_usize_zero(self0.end as usize, self0.ptr.as_ptr() as usize);
            //@ wrapping_sub_usize_dec(self0.end as usize, self0.ptr.as_ptr() as usize);
            self.end = const_ptr_wrapping_byte_sub_1__VeriFast_wrapper(self.end);
            self.ptr
        } else {
            //@ open IntoIter_non_zst_buf::<T, A>(t, self0.buf, self0.cap, alloc_id, self0.ptr, self0.end, ?adv, ?end_idx, ?elems);
            //@ let ptr_r = precreate_ref(&(*self).ptr);
            //@ std::ptr::init_ref_NonNull(ptr_r, 1/2);
            //@ let end_r = precreate_ref(&(*self).end);
            //@ init_ref_readonly(end_r, 1/2);
            let is_eq = unsafe { ptr_eq_end__VeriFast_wrapper(&self.ptr, &self.end) };
            //@ std::ptr::end_ref_NonNull(ptr_r);
            //@ end_ref_readonly(end_r);
            if is_eq {
                /*@ {
                close IntoIter_non_zst_buf::<T, A>(t, self0.buf, self0.cap, alloc_id, self0.ptr, self0.end, adv, end_idx, elems);
                close_points_to(self);
                close <IntoIter<T, A>>.own(t, *self);
                close <std::option::Option<T>>.own(t, None);
                } @*/
                return None;
            }
            let old = self.ptr;
            // ignore-tidy-undocumented-unsafe
            //@ std::alloc::Layout_inv(Layout::new::<T>());
            //@ mul_mono_l(1, self0.cap, std::mem::size_of::<T>());
            //@ open array_at_lft::<T>(alloc_id.lft, self0.ptr.as_ptr(), end_idx - adv, elems);
            //@ open foreach(elems, own::<T>(t));
            //@ assert points_to_at_lft(alloc_id.lft, self0.ptr.as_ptr(), ?x0);
            //@ points_to_at_lft_inv(self0.ptr.as_ptr());
            //@ let q_add = lifetime_token_trade(flft, 1/4, alloc_id.lft);
            //@ close LiveSlot::<T>(self0.ptr.as_ptr(), alloc_id.lft, q_add, 1, some(x0));
            self.ptr = unsafe { non_null_add_1__VeriFast_wrapper(old) };
            //@ open LiveSlot::<T>(self0.ptr.as_ptr(), alloc_id.lft, q_add, 1, some(x0));
            //@ lifetime_token_trade_back(q_add, alloc_id.lft);
            old
        };
        //@ let q_alloc = lifetime_token_trade(flft, 1/2, alloc_id.lft);
        /*@ {
        if std::mem::size_of::<T>() == 0 {
            let old_len = std::num::wrapping_sub_usize(self0.end as usize, self0.ptr.as_ptr() as usize);
            open array_at_lft::<T>(alloc_id.lft, self0.ptr.as_ptr(), old_len, ?elems_z);
            open foreach(elems_z, own::<T>(t));
            assert points_to_at_lft(alloc_id.lft, self0.ptr.as_ptr(), ?xz);
            open_points_to_at_lft(self0.ptr.as_ptr(), q_alloc/2);
            open own::<T>(t)(xz);
        } else {
            assert points_to_at_lft(alloc_id.lft, self0.ptr.as_ptr(), ?xnz);
            open_points_to_at_lft(self0.ptr.as_ptr(), q_alloc/2);
            open own::<T>(t)(xnz);
        }
        } @*/
        // ignore-tidy-undocumented-unsafe
        let res = Some(unsafe { non_null_read__VeriFast_wrapper(ptr) });
        /*@ {
        close_points_to_at_lft_(self0.ptr.as_ptr());
        lifetime_token_trade_back(q_alloc, alloc_id.lft);
        if std::mem::size_of::<T>() == 0 {
            leak points_to_at_lft_(alloc_id.lft, self0.ptr.as_ptr(), _);
        } else {
            // Re-pack consumed prefix [0..adv+1)
            assert array_at_lft_(alloc_id.lft, self0.buf.as_ptr(), ?adv0, _);
            assert array_at_lft(alloc_id.lft, self0.ptr.as_ptr() + 1, ?rem0, ?elems_rest);
            close array_at_lft_::<T>(alloc_id.lft, self0.ptr.as_ptr() + 1, 0, nil);
            close array_at_lft_::<T>(alloc_id.lft, self0.ptr.as_ptr(), 1, _);
            array_at_lft__join::<T>(self0.buf.as_ptr());
            close IntoIter_non_zst_buf::<T, A>(t, self0.buf, self0.cap, alloc_id, (*self).ptr, self0.end, adv0 + 1, adv0 + 1 + rem0, elems_rest);
        }
        close_points_to(self);
        close <IntoIter<T, A>>.own(t, *self);
        close <std::option::Option<T>>.own(t, res);
        } @*/
        res
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>)
    //@ req thread_token(?t) &*& [_]IntoIter_share_::<T, A>(?k, t, self, ?ptr, ?len) &*& [?q]lifetime_token(k);
    //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& result.0 == len &*& result.1 == Some(len);
    /*@
    safety_proof {
        open <IntoIter<T, A>>.share(?k, _t, self);
        let r = call();
        close usize_own(_t, r.0);
        close <std::option::Option<usize>>.own(_t, r.1);
        close usize_own(_t, r.0);
        tuple_ext::close_tuple_2_own::<usize, std::option::Option<usize>>(_t, r);
    }
    @*/
    {
        //@ open IntoIter_share_::<T, A>(k, t, self, ptr, len);
        //@ assert [_]std::alloc::Allocator_share(k, t, &(*self).alloc, ?alloc_id);
        //@ assert [_]exists::<IntoIter<T, A>>(?v);
        //@ open_frac_borrow(k, IntoIter_shared_val::<T, A>(self, v), q/2);
        //@ open [?f]IntoIter_shared_val::<T, A>(self, v)();
        let exact = if T::IS_ZST {
            let end_a = const_ptr_addr__VeriFast_wrapper(self.end);
            let ptr_a = mut_ptr_addr__VeriFast_wrapper(self.ptr.as_ptr());
            end_a.wrapping_sub(ptr_a)
        } else {
            //@ let end_r = precreate_ref(&(*self).end);
            //@ init_ref_readonly(end_r, 1/2);
            // ignore-tidy-undocumented-unsafe
            let end_nn = unsafe { non_null_from_end__VeriFast_wrapper(&self.end) };
            //@ end_ref_readonly(end_r);
            //@ std::alloc::Layout_inv(Layout::new::<T>());
            //@ assert [_]exists::<usize>(?adv);
            //@ assert [_]exists::<Layout>(?allocLayout);
            //@ open_frac_borrow(k, IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout), q/2);
            //@ open [?fa]IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout)();
            //@ close LiveAllocSubrange::<T>(alloc_id, v.buf.as_ptr(), v.cap, adv, adv + len, fa);
            let d = unsafe { non_null_offset_from_unsigned_alloc__VeriFast_wrapper(end_nn, self.ptr) };
            //@ open LiveAllocSubrange::<T>(alloc_id, v.buf.as_ptr(), v.cap, adv, adv + len, fa);
            //@ close [fa]IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout)();
            //@ close_frac_borrow(fa, IntoIter_shared_alloc(alloc_id, v.buf.as_ptr() as *u8, v.cap, allocLayout));
            d
        };
        //@ close [f]IntoIter_shared_val::<T, A>(self, v)();
        //@ close_frac_borrow(f, IntoIter_shared_val::<T, A>(self, v));
        (exact, Some(exact))
    }

    #[inline]
    fn advance_by<'s>(/*@~mut@*/ self: &'s mut Self, n: usize) -> Result<(), NonZero<usize>>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <IntoIter<T, A>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <IntoIter<T, A>>.own(t, self1) &*& <std::result::Result<(), std::num::NonZero<usize>>>.own(t, result);
    /*@
    safety_proof {
        assert [?q]lifetime_token('s);
        open_full_borrow(q, 's, (<IntoIter<T, A>>.full_borrow_content)(_t, self));
        open_full_borrow_content::<IntoIter<T, A>>(_t, self);
        let r = call();
        close_full_borrow_content::<IntoIter<T, A>>(_t, self);
        close_full_borrow((<IntoIter<T, A>>.full_borrow_content)(_t, self));
        leak full_borrow('s, (<IntoIter<T, A>>.full_borrow_content)(_t, self));
    }
    @*/
    {
        //@ assert lifetime_token(?flft);
        //@ let self_p0 = self;
        //@ open_points_to(self_p0);
        //@ open <IntoIter<T, A>>.own(t, self0);
        //@ assert Allocator(t, self0.alloc, ?alloc_id);
        //@ std::alloc::Allocator_inv();
        //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
        /*@ {
        if std::mem::size_of::<T>() == 0 {
            close exists::<usize>(std::num::wrapping_sub_usize(self0.end as usize, self0.ptr.as_ptr() as usize));
        } else {
            open IntoIter_non_zst_buf::<T, A>(t, self0.buf, self0.cap, alloc_id, self0.ptr, self0.end, ?adv0, ?end0, ?elems0);
            close IntoIter_non_zst_buf::<T, A>(t, self0.buf, self0.cap, alloc_id, self0.ptr, self0.end, adv0, end0, elems0);
            close exists::<usize>(end0 - adv0);
        }
        } @*/
        //@ open exists::<usize>(?len0);
        //@ let k_len = begin_lifetime();
        //@ close IntoIter_val_fbc::<T, A>(t, self_p0, self0, alloc_id, len0)();
        //@ borrow(k_len, IntoIter_val_fbc::<T, A>(t, self_p0, self0, alloc_id, len0));
        //@ IntoIter_share_val_fbc::<T, A>(k_len, t, self_p0, self0, alloc_id, len0);
        let cur_len;
        unsafe {
            //@ let_lft 'a = flft;
            //@ let self_r = precreate_ref(&self);
            //@ init_ref_readonly(self_r, 1/2);
            cur_len = exact_size_len__VeriFast_wrapper/*@::<T, A, 'a, 's>@*/(&self);
            //@ end_ref_readonly(self_r);
        }
        //@ end_lifetime(k_len);
        //@ borrow_end(k_len, IntoIter_val_fbc::<T, A>(t, self_p0, self0, alloc_id, len0));
        //@ open IntoIter_val_fbc::<T, A>(t, self_p0, self0, alloc_id, len0)();
        let step_size = usize_min__VeriFast_wrapper(cur_len, n);
        let to_drop = self.ptr.as_ptr().cast_slice(step_size);
        if T::IS_ZST {
            // See `next` for why we sub `end` here.
            //@ wrapping_sub_usize_sub(self0.end as usize, self0.ptr.as_ptr() as usize, step_size);
            self.end = const_ptr_wrapping_byte_sub__VeriFast_wrapper(self.end, step_size);
            //@ assert array_at_lft(alloc_id.lft, self0.ptr.as_ptr(), std::num::wrapping_sub_usize(self0.end as usize, self0.ptr.as_ptr() as usize), ?elems_z);
            //@ array_at_lft_split::<T>(self0.ptr.as_ptr(), step_size);
            //@ foreach_split(elems_z, own::<T>(t), step_size);
            //@ close_slice_own_from_foreach::<T>(t, take(step_size, elems_z));
        } else {
            //@ open IntoIter_non_zst_buf::<T, A>(t, self0.buf, self0.cap, alloc_id, self0.ptr, self0.end, ?adv, ?end_idx, ?elems);
            //@ std::alloc::Layout_inv(Layout::new::<T>());
            //@ mul_mono_l(step_size, self0.cap, std::mem::size_of::<T>());
            //@ array_at_lft_split::<T>(self0.ptr.as_ptr(), step_size);
            //@ foreach_split(elems, own::<T>(t), step_size);
            //@ close_slice_own_from_foreach::<T>(t, take(step_size, elems));
            //@ if step_size == end_idx - adv { assert self0.ptr.as_ptr() + step_size == self0.end; } else { assert array_at_lft(alloc_id.lft, self0.ptr.as_ptr() + step_size, end_idx - adv - step_size, ?rest_e); open array_at_lft::<T>(alloc_id.lft, self0.ptr.as_ptr() + step_size, end_idx - adv - step_size, rest_e); assert points_to_at_lft(alloc_id.lft, self0.ptr.as_ptr() + step_size, ?xv); let q_nz = lifetime_token_trade(flft, 1/4, alloc_id.lft); open_points_to_at_lft(self0.ptr.as_ptr() + step_size, q_nz/2); points_to_limits(self0.ptr.as_ptr() + step_size); close_points_to_at_lft(self0.ptr.as_ptr() + step_size); lifetime_token_trade_back(q_nz, alloc_id.lft); close array_at_lft::<T>(alloc_id.lft, self0.ptr.as_ptr() + step_size, end_idx - adv - step_size, rest_e); }
            //@ let q_add = lifetime_token_trade(flft, 1/4, alloc_id.lft);
            //@ close LiveRange::<T>(self0.ptr.as_ptr(), step_size, alloc_id.lft, q_add, 1, take(step_size, elems));
            // SAFETY: the min() above ensures that step_size is in bounds
            self.ptr = unsafe { non_null_add__VeriFast_wrapper(self.ptr, step_size) };
            //@ open LiveRange::<T>(self0.ptr.as_ptr(), step_size, alloc_id.lft, q_add, 1, take(step_size, elems));
            //@ lifetime_token_trade_back(q_add, alloc_id.lft);
        }
        //@ let q_alloc = lifetime_token_trade(flft, 1/2, alloc_id.lft);
        //@ close_points_to_slice_at_lft(to_drop);
        //@ open_points_to_at_lft(to_drop, q_alloc/2);
        // SAFETY: the min() above ensures that step_size is in bounds
        unsafe {
            ptr::drop_in_place(to_drop);
        }
        //@ close_points_to_at_lft_(to_drop);
        //@ open_points_to_slice_at_lft_(to_drop);
        //@ lifetime_token_trade_back(q_alloc, alloc_id.lft);
        /*@ {
        let self_p = self;
        if std::mem::size_of::<T>() == 0 {
            leak array_at_lft_(alloc_id.lft, self0.ptr.as_ptr(), step_size, _);
        } else {
            assert array_at_lft_(alloc_id.lft, self0.buf.as_ptr(), ?adv1, _);
            if step_size == 0 {
                open array_at_lft_::<T>(alloc_id.lft, self0.ptr.as_ptr(), 0, _);
            } else {
                array_at_lft__join::<T>(self0.buf.as_ptr());
            }
            assert (*self_p).ptr |-> ?new_ptr &*& array_at_lft(alloc_id.lft, new_ptr.as_ptr(), ?rem1, ?elems1);
            close IntoIter_non_zst_buf::<T, A>(t, self0.buf, self0.cap, alloc_id, new_ptr, self0.end, adv1 + step_size, adv1 + step_size + rem1, elems1);
        }
        close_points_to(self_p);
        assert *self_p |-> ?self1;
        close <IntoIter<T, A>>.own(t, self1);
        } @*/
        unsafe { non_zero_rem__VeriFast_wrapper(n - step_size) }
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn last(mut self) -> Option<T> {
        self.next_back()
    }

    #[inline]
    fn next_chunk<const N: usize>(&mut self) -> Result<[T; N], core::array::IntoIter<T, N>> {
        let mut raw_ary = [const { MaybeUninit::uninit() }; N];

        let len = self.len();

        if T::IS_ZST {
            if len < N {
                self.forget_remaining_elements();
                // SAFETY: ZSTs can be conjured ex nihilo, only the amount has to be correct
                return Err(unsafe { array::IntoIter::new_unchecked(raw_ary, 0..len) });
            }

            self.end = self.end.wrapping_byte_sub(N);
            // SAFETY: ditto
            return Ok(unsafe { raw_ary.transpose().assume_init() });
        }

        if len < N {
            // SAFETY: `len` indicates that this many elements are available and we
            // just checked that it fits into the array.
            unsafe {
                ptr::copy_nonoverlapping(self.ptr.as_ptr(), raw_ary.as_mut_ptr() as *mut T, len);
                self.forget_remaining_elements();
                return Err(array::IntoIter::new_unchecked(raw_ary, 0..len));
            }
        }

        // SAFETY: `len` is larger than the array size. Copy a fixed amount here to fully initialize
        // the array.
        unsafe {
            ptr::copy_nonoverlapping(self.ptr.as_ptr(), raw_ary.as_mut_ptr() as *mut T, N);
            self.ptr = self.ptr.add(N);
            Ok(raw_ary.transpose().assume_init())
        }
    }

    #[inline]
    fn fold<B, F>(mut self, mut accum: B, mut f: F) -> B
    where
        F: FnMut(B, T) -> B,
    //@ req thread_token(?t) &*& t == currentThread &*& <IntoIter<T, A>>.own(t, self) &*& <B>.own(t, accum) &*& <F>.own(t, f);
    //@ ens thread_token(t) &*& <B>.own(t, result);
    {
        //@ assert lifetime_token(?flft);
        //@ close_points_to(&self);
        if T::IS_ZST {
            #[cfg_attr(
                all(kani, not(no_global_oom_handling)),
                safety::loop_invariant(super::verify_iter_spec::kani_into_iter_zst_inv(
                    self.ptr,
                    self.buf,
                    self.cap,
                    self.end,
                    on_entry(self.ptr),
                    on_entry(self.buf),
                    on_entry(self.cap),
                    on_entry(self.end),
                ))
            )]
            while {
                /*@ inv thread_token(t) &*& lifetime_token(flft) &*&
                    *(&self) |-> ?cur_it &*& <IntoIter<T, A>>.own(t, cur_it) &*&
                    <B>.own(t, accum) &*&
                    *(&f) |-> ?cur_f &*& <F>.own(t, cur_f); @*/
                //@ open_points_to(&self);
                let ptr_raw = self.ptr.as_ptr();
                let end_mut = const_ptr_cast_mut__VeriFast_wrapper(self.end);
                let cont = ptr_raw != end_mut;
                //@ close_points_to(&self);
                cont
            } {
                //@ open_points_to(&self);
                //@ open <IntoIter<T, A>>.own(t, cur_it);
                //@ assert Allocator(t, cur_it.alloc, ?alloc_id);
                //@ std::alloc::Allocator_inv();
                //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
                //@ std::ptr::NonNull_Sized_as_ptr(cur_it.ptr);
                //@ wrapping_sub_usize_zero(cur_it.end as usize, cur_it.ptr.as_ptr() as usize);
                //@ wrapping_sub_usize_dec(cur_it.end as usize, cur_it.ptr.as_ptr() as usize);
                //@ let old_len = std::num::wrapping_sub_usize(cur_it.end as usize, cur_it.ptr.as_ptr() as usize);
                //@ open array_at_lft::<T>(alloc_id.lft, cur_it.ptr.as_ptr(), old_len, ?elems);
                //@ open foreach(elems, own::<T>(t));
                //@ assert points_to_at_lft(alloc_id.lft, cur_it.ptr.as_ptr(), ?x0);
                //@ open own::<T>(t)(x0);
                //@ let q_alloc = lifetime_token_trade(flft, 1/2, alloc_id.lft);
                //@ open_points_to_at_lft(cur_it.ptr.as_ptr(), q_alloc/2);
                // SAFETY: we just checked that `self.ptr` is in bounds.
                let tmp = unsafe { non_null_read__VeriFast_wrapper(self.ptr) };
                //@ close_points_to_at_lft_(cur_it.ptr.as_ptr());
                //@ lifetime_token_trade_back(q_alloc, alloc_id.lft);
                //@ leak points_to_at_lft_(alloc_id.lft, cur_it.ptr.as_ptr(), _);
                // See `next` for why we subtract from `end` here.
                self.end = const_ptr_wrapping_byte_sub_1__VeriFast_wrapper(self.end);
                //@ close_points_to(&self);
                //@ close <IntoIter<T, A>>.own(t, *(&self));
                accum = call_fold__VeriFast_wrapper(&mut f, accum, tmp);
            }
        } else {
            // SAFETY: `self.end` can only be null if `T` is a ZST.
            #[cfg_attr(
                all(kani, not(no_global_oom_handling)),
                safety::loop_invariant(super::verify_iter_spec::kani_into_iter_non_zst_inv(
                    self.ptr,
                    self.buf,
                    self.cap,
                    self.end,
                    on_entry(self.ptr),
                    on_entry(self.buf),
                    on_entry(self.cap),
                    on_entry(self.end),
                ))
            )]
            while {
                /*@ inv thread_token(t) &*& lifetime_token(flft) &*&
                    *(&self) |-> ?cur_it &*& <IntoIter<T, A>>.own(t, cur_it) &*&
                    <B>.own(t, accum) &*&
                    *(&f) |-> ?cur_f &*& <F>.own(t, cur_f); @*/
                //@ open_points_to(&self);
                //@ open <IntoIter<T, A>>.own(t, cur_it);
                //@ assert Allocator(t, cur_it.alloc, ?alloc_id_c);
                //@ open IntoIter_non_zst_buf::<T, A>(t, cur_it.buf, cur_it.cap, alloc_id_c, cur_it.ptr, cur_it.end, ?adv_c, ?end_idx_c, ?elems_c);
                //@ let ptr_r = precreate_ref(&self.ptr);
                //@ std::ptr::init_ref_NonNull(ptr_r, 1/2);
                //@ let end_r = precreate_ref(&self.end);
                //@ init_ref_readonly(end_r, 1/2);
                let is_ne = unsafe { ptr_ne_end__VeriFast_wrapper(&self.ptr, &self.end) };
                //@ std::ptr::end_ref_NonNull(ptr_r);
                //@ end_ref_readonly(end_r);
                //@ close IntoIter_non_zst_buf::<T, A>(t, cur_it.buf, cur_it.cap, alloc_id_c, cur_it.ptr, cur_it.end, adv_c, end_idx_c, elems_c);
                //@ close_points_to(&self);
                //@ close <IntoIter<T, A>>.own(t, *(&self));
                is_ne
            } {
                //@ open_points_to(&self);
                //@ open <IntoIter<T, A>>.own(t, cur_it);
                //@ assert Allocator(t, cur_it.alloc, ?alloc_id);
                //@ std::alloc::Allocator_inv();
                //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
                //@ open IntoIter_non_zst_buf::<T, A>(t, cur_it.buf, cur_it.cap, alloc_id, cur_it.ptr, cur_it.end, ?adv, ?end_idx, ?elems);
                //@ std::alloc::Layout_inv(Layout::new::<T>());
                //@ mul_mono_l(1, cur_it.cap, std::mem::size_of::<T>());
                //@ open array_at_lft::<T>(alloc_id.lft, cur_it.ptr.as_ptr(), end_idx - adv, elems);
                //@ open foreach(elems, own::<T>(t));
                //@ assert points_to_at_lft(alloc_id.lft, cur_it.ptr.as_ptr(), ?x0);
                //@ points_to_at_lft_inv(cur_it.ptr.as_ptr());
                //@ open own::<T>(t)(x0);
                //@ let q_alloc = lifetime_token_trade(flft, 1/2, alloc_id.lft);
                //@ open_points_to_at_lft(cur_it.ptr.as_ptr(), q_alloc/2);
                // SAFETY: we just checked that `self.ptr` is in bounds.
                let tmp = unsafe { non_null_read__VeriFast_wrapper(self.ptr) };
                //@ close_points_to_at_lft_(cur_it.ptr.as_ptr());
                //@ close LiveSlot::<T>(cur_it.ptr.as_ptr(), alloc_id.lft, q_alloc, 1, none);
                // SAFETY: the maximum this can be is `self.end`.
                // Increment `self.ptr` first to avoid double dropping in the event of a panic.
                self.ptr = unsafe { non_null_add_1__VeriFast_wrapper(self.ptr) };
                //@ open LiveSlot::<T>(cur_it.ptr.as_ptr(), alloc_id.lft, q_alloc, 1, none);
                //@ lifetime_token_trade_back(q_alloc, alloc_id.lft);
                /*@ {
                close array_at_lft_::<T>(alloc_id.lft, cur_it.ptr.as_ptr() + 1, 0, nil);
                close array_at_lft_::<T>(alloc_id.lft, cur_it.ptr.as_ptr(), 1, _);
                array_at_lft__join::<T>(cur_it.buf.as_ptr());
                assert array_at_lft(alloc_id.lft, cur_it.ptr.as_ptr() + 1, end_idx - adv - 1, ?elems_rest);
                close IntoIter_non_zst_buf::<T, A>(t, cur_it.buf, cur_it.cap, alloc_id, self.ptr, cur_it.end, adv + 1, end_idx, elems_rest);
                close_points_to(&self);
                close <IntoIter<T, A>>.own(t, *(&self));
                } @*/
                accum = call_fold__VeriFast_wrapper(&mut f, accum, tmp);
            }
        }

        //@ open_points_to(&self);
        // There are in fact no remaining elements to forget, but by doing this we can avoid
        // potentially generating a needless loop to drop the elements that cannot exist at
        // this point.
        //@ IntoIter_own_to_raw_buf::<T, A>(t, cur_it);
        self.forget_remaining_elements_and_dealloc();
        //@ close_points_to(&self);

        accum
    }

    #[inline]
    fn try_fold<B, F, R>(&mut self, mut accum: B, mut f: F) -> R
    where
        Self: Sized,
        F: FnMut(B, T) -> R,
        R: core::ops::Try<Output = B>,
    {
        if T::IS_ZST {
            #[cfg_attr(
                all(kani, not(no_global_oom_handling)),
                safety::loop_invariant(super::verify_iter_spec::kani_into_iter_zst_inv(
                    self.ptr,
                    self.buf,
                    self.cap,
                    self.end,
                    on_entry(self.ptr),
                    on_entry(self.buf),
                    on_entry(self.cap),
                    on_entry(self.end),
                ))
            )]
            while self.ptr.as_ptr() != self.end.cast_mut() {
                // SAFETY: we just checked that `self.ptr` is in bounds.
                let tmp = unsafe { self.ptr.read() };
                // See `next` for why we subtract from `end` here.
                self.end = self.end.wrapping_byte_sub(1);
                accum = f(accum, tmp)?;
            }
        } else {
            // SAFETY: `self.end` can only be null if `T` is a ZST.
            #[cfg_attr(
                all(kani, not(no_global_oom_handling)),
                safety::loop_invariant(super::verify_iter_spec::kani_into_iter_non_zst_inv(
                    self.ptr,
                    self.buf,
                    self.cap,
                    self.end,
                    on_entry(self.ptr),
                    on_entry(self.buf),
                    on_entry(self.cap),
                    on_entry(self.end),
                ))
            )]
            while self.ptr != non_null!(self.end, T) {
                // SAFETY: we just checked that `self.ptr` is in bounds.
                let tmp = unsafe { self.ptr.read() };
                // SAFETY: the maximum this can be is `self.end`.
                // Increment `self.ptr` first to avoid double dropping in the event of a panic.
                self.ptr = unsafe { self.ptr.add(1) };
                accum = f(accum, tmp)?;
            }
        }
        R::from_output(accum)
    }
    #[requires(i < self.len())]
    #[cfg_attr(kani, kani::modifies(self))]
    unsafe fn __iterator_get_unchecked(&mut self, i: usize) -> T
    where
        Self: TrustedRandomAccessNoCoerce,
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& IntoIter_own_len::<T, A>(t, self0, ?len) &*& 0 <= i &*& i < len &*& is_dup_own_t::<T>(?dup, own::<T>(t));
    //@ ens thread_token(t) &*& *self |-> self0 &*& IntoIter_own_len::<T, A>(t, self0, len) &*& <T>.own(t, result) &*& is_dup_own_t::<T>(dup, own::<T>(t));
    {
        //@ assert lifetime_token(?flft);
        //@ open_points_to(self);
        //@ open IntoIter_own_len::<T, A>(t, self0, len);
        //@ assert Allocator(t, self0.alloc, ?alloc_id);
        //@ std::alloc::Allocator_inv();
        //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
        //@ let q_alloc = lifetime_token_trade(flft, 1/2, alloc_id.lft);
        /*@ {
        if std::mem::size_of::<T>() == 0 {
            assert array_at_lft(alloc_id.lft, self0.ptr.as_ptr(), len, ?elems_z);
            array_at_lft_split::<T>(self0.ptr.as_ptr(), i);
            foreach_split(elems_z, own::<T>(t), i);
            assert array_at_lft(alloc_id.lft, self0.ptr.as_ptr() + i, len - i, ?tail_z);
            open array_at_lft::<T>(alloc_id.lft, self0.ptr.as_ptr() + i, len - i, tail_z);
            assert points_to_at_lft(alloc_id.lft, self0.ptr.as_ptr() + i, ?vi_z);
            open_points_to_at_lft(self0.ptr.as_ptr() + i, q_alloc/2);
            close LiveAddRange::<T>(self0.ptr.as_ptr(), i, alloc_id.lft, q_alloc/2, 1, nil);
        } else {
            open IntoIter_non_zst_buf::<T, A>(t, self0.buf, self0.cap, alloc_id, self0.ptr, self0.end, ?adv, ?end_idx, ?elems);
            std::alloc::Layout_inv(Layout::new::<T>());
            mul_mono_l(i, self0.cap, std::mem::size_of::<T>());
            aligned_ptr_add::<T>(self0.buf.as_ptr(), adv + i);
            array_at_lft_split::<T>(self0.ptr.as_ptr(), i);
            foreach_split(elems, own::<T>(t), i);
            assert array_at_lft(alloc_id.lft, self0.ptr.as_ptr() + i, len - i, ?tail_e);
            open array_at_lft::<T>(alloc_id.lft, self0.ptr.as_ptr() + i, len - i, tail_e);
            assert points_to_at_lft(alloc_id.lft, self0.ptr.as_ptr() + i, ?vi);
            open_points_to_at_lft(self0.ptr.as_ptr() + i, q_alloc/2);
            points_to_limits(self0.ptr.as_ptr() + i);
            close LiveRange::<T>(self0.ptr.as_ptr(), i, alloc_id.lft, q_alloc/2, 1, take(i, elems));
            close LiveAddRange::<T>(self0.ptr.as_ptr(), i, alloc_id.lft, q_alloc/2, 1, take(i, elems));
        }
        } @*/
        // SAFETY: the caller must guarantee that `i` is in bounds of the
        // `Vec<T>`, so `i` cannot overflow an `isize`, and the `self.ptr.add(i)`
        // is guaranteed to pointer to an element of the `Vec<T>` and
        // thus guaranteed to be valid to dereference.
        //
        // Also note the implementation of `Self: TrustedRandomAccess` requires
        // that `T: Copy` so reading elements from the buffer doesn't invalidate
        // them for `Drop`.
        let p = unsafe { non_null_add_any__VeriFast_wrapper(self.ptr, i) };
        let val = unsafe { non_null_read_copy__VeriFast_wrapper(p) };
        /*@ {
        open LiveAddRange::<T>(self0.ptr.as_ptr(), i, alloc_id.lft, q_alloc/2, 1, ?head_any);
        if std::mem::size_of::<T>() == 0 {
            close_points_to_at_lft(self0.ptr.as_ptr() + i);
            lifetime_token_trade_back(q_alloc, alloc_id.lft);
            assert foreach(?tail_z, own::<T>(t));
            open foreach(tail_z, own::<T>(t));
            dup(val);
            open own::<T>(t)(val);
            close foreach(tail_z, own::<T>(t));
            close array_at_lft::<T>(alloc_id.lft, self0.ptr.as_ptr() + i, len - i, tail_z);
            array_at_lft_join::<T>(self0.ptr.as_ptr());
            assert foreach(?head_z, own::<T>(t));
            foreach_append(head_z, tail_z);
        } else {
            open LiveRange::<T>(self0.ptr.as_ptr(), i, alloc_id.lft, q_alloc/2, 1, ?head_e);
            close_points_to_at_lft(self0.ptr.as_ptr() + i);
            lifetime_token_trade_back(q_alloc, alloc_id.lft);
            assert foreach(?tail_e, own::<T>(t));
            open foreach(tail_e, own::<T>(t));
            dup(val);
            open own::<T>(t)(val);
            close foreach(tail_e, own::<T>(t));
            close array_at_lft::<T>(alloc_id.lft, self0.ptr.as_ptr() + i, len - i, tail_e);
            if i == 0 {
                open array_at_lft::<T>(alloc_id.lft, self0.ptr.as_ptr(), 0, head_e);
                open foreach(head_e, own::<T>(t));
            } else {
                array_at_lft_join::<T>(self0.ptr.as_ptr());
                foreach_append(head_e, tail_e);
            }
            assert array_at_lft_(alloc_id.lft, self0.buf.as_ptr(), ?adv, _);
            let end_idx = adv + len;
            close IntoIter_non_zst_buf::<T, A>(t, self0.buf, self0.cap, alloc_id, self0.ptr, self0.end, adv, end_idx, append(head_e, tail_e));
        }
        close_points_to(self);
        close IntoIter_own_len::<T, A>(t, self0, len);
        } @*/
        val
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A: Allocator> DoubleEndedIterator for IntoIter<T, A> {
    #[inline]
    fn next_back(&mut self) -> Option<T>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <IntoIter<T, A>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <IntoIter<T, A>>.own(t, self1) &*& <std::option::Option<T>>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?self1 &*& <IntoIter<T, A>>.own(t, self1);
    {
        //@ assert lifetime_token(?flft);
        //@ open_points_to(self);
        //@ open <IntoIter<T, A>>.own(t, self0);
        //@ assert Allocator(t, self0.alloc, ?alloc_id);
        //@ std::alloc::Allocator_inv();
        //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
        //@ std::ptr::NonNull_Sized_as_ptr(self0.ptr);
        if T::IS_ZST {
            if self.ptr.as_ptr() == self.end as *mut _ {
                /*@ {
                close_points_to(self);
                close <IntoIter<T, A>>.own(t, *self);
                close <std::option::Option<T>>.own(t, None);
                } @*/
                return None;
            }
            // See above for why 'ptr.offset' isn't used
            //@ wrapping_sub_usize_zero(self0.end as usize, self0.ptr.as_ptr() as usize);
            //@ wrapping_sub_usize_dec(self0.end as usize, self0.ptr.as_ptr() as usize);
            self.end = const_ptr_wrapping_byte_sub_1__VeriFast_wrapper(self.end);
            //@ let old_len = std::num::wrapping_sub_usize(self0.end as usize, self0.ptr.as_ptr() as usize);
            //@ open array_at_lft::<T>(alloc_id.lft, self0.ptr.as_ptr(), old_len, ?elems_z);
            //@ open foreach(elems_z, own::<T>(t));
            //@ assert points_to_at_lft(alloc_id.lft, self0.ptr.as_ptr(), ?xz);
            //@ open own::<T>(t)(xz);
            //@ let q_alloc = lifetime_token_trade(flft, 1/2, alloc_id.lft);
            //@ open_points_to_at_lft(self0.ptr.as_ptr(), q_alloc/2);
            // Note that even though this is next_back() we're reading from `self.ptr`, not
            // `self.end`. We track our length using the byte offset from `self.ptr` to `self.end`,
            // so the end pointer may not be suitably aligned for T.
            // ignore-tidy-undocumented-unsafe
            let res = Some(unsafe { ptr::read(self.ptr.as_ptr()) });
            /*@ {
            close_points_to_at_lft_(self0.ptr.as_ptr());
            lifetime_token_trade_back(q_alloc, alloc_id.lft);
            leak points_to_at_lft_(alloc_id.lft, self0.ptr.as_ptr(), _);
            close_points_to(self);
            close <IntoIter<T, A>>.own(t, *self);
            close <std::option::Option<T>>.own(t, Some(xz));
            } @*/
            res
        } else {
            //@ open IntoIter_non_zst_buf::<T, A>(t, self0.buf, self0.cap, alloc_id, self0.ptr, self0.end, ?adv, ?end_idx, ?elems);
            //@ let ptr_r = precreate_ref(&(*self).ptr);
            //@ std::ptr::init_ref_NonNull(ptr_r, 1/2);
            //@ let end_r = precreate_ref(&(*self).end);
            //@ init_ref_readonly(end_r, 1/2);
            let is_eq = unsafe { ptr_eq_end__VeriFast_wrapper(&self.ptr, &self.end) };
            //@ std::ptr::end_ref_NonNull(ptr_r);
            //@ end_ref_readonly(end_r);
            if is_eq {
                /*@ {
                close IntoIter_non_zst_buf::<T, A>(t, self0.buf, self0.cap, alloc_id, self0.ptr, self0.end, adv, end_idx, elems);
                close_points_to(self);
                close <IntoIter<T, A>>.own(t, *self);
                close <std::option::Option<T>>.own(t, None);
                } @*/
                return None;
            }
            // ignore-tidy-undocumented-unsafe
            unsafe {
                /*@ {
                let rem = end_idx - adv;
                list_split_last(elems);
                array_at_lft_split::<T>(self0.ptr.as_ptr(), rem - 1);
                open array_at_lft::<T>(alloc_id.lft, self0.ptr.as_ptr() + (rem - 1), 1, _);
                open array_at_lft::<T>(alloc_id.lft, self0.ptr.as_ptr() + rem, 0, _);
                assert points_to_at_lft(alloc_id.lft, self0.ptr.as_ptr() + (rem - 1), ?xlast);
                foreach_snoc_inv(take(rem - 1, elems), xlast, own::<T>(t));
                open own::<T>(t)(xlast);
                points_to_at_lft_inv(self0.ptr.as_ptr() + (rem - 1));
                std::alloc::Layout_inv(Layout::new::<T>());
                mul_mono_l(1, self0.cap, std::mem::size_of::<T>());
                } @*/
                self.end = self.end.sub(1);
                //@ let q_alloc = lifetime_token_trade(flft, 1/2, alloc_id.lft);
                //@ open_points_to_at_lft(self0.buf.as_ptr() + (end_idx - 1), q_alloc/2);
                let val = ptr::read(self.end);
                let res = Some(val);
                /*@ {
                                close_points_to_at_lft_(self0.buf.as_ptr() + (end_idx - 1));
                lifetime_token_trade_back(q_alloc, alloc_id.lft);
                close array_at_lft_::<T>(alloc_id.lft, self0.buf.as_ptr() + end_idx, 0, nil);
                close array_at_lft_::<T>(alloc_id.lft, self0.buf.as_ptr() + (end_idx - 1), 1, _);
                array_at_lft__join::<T>(self0.buf.as_ptr() + (end_idx - 1));
                close IntoIter_non_zst_buf::<T, A>(t, self0.buf, self0.cap, alloc_id, self0.ptr, (*self).end, adv, end_idx - 1, take(end_idx - adv - 1, elems));
                close_points_to(self);
                close <IntoIter<T, A>>.own(t, *self);
                close <std::option::Option<T>>.own(t, Some(val));
                } @*/
                res
            }
        }
    }

    #[inline]
    fn next_chunk_back<const N: usize>(&mut self) -> Result<[T; N], core::array::IntoIter<T, N>> {
        let mut raw_ary = [const { MaybeUninit::uninit() }; N];

        let len = self.len();

        if T::IS_ZST {
            if len < N {
                self.forget_remaining_elements();
                // SAFETY: ZSTs can be conjured ex nihilo, only the amount has to be correct
                return Err(unsafe { array::IntoIter::new_unchecked(raw_ary, N - len..N) });
            }

            self.end = self.end.wrapping_byte_sub(N);
            // SAFETY: ditto
            return Ok(unsafe { MaybeUninit::array_assume_init(raw_ary) });
        }

        if len < N {
            // SAFETY: `len` indicates that this many elements are available
            // and we just checked that it fits into the array.
            unsafe {
                ptr::copy_nonoverlapping(self.ptr.as_ptr(), raw_ary.as_mut_ptr() as *mut T, len);
                self.forget_remaining_elements();
                return Err(array::IntoIter::new_unchecked(raw_ary, 0..len));
            }
        }

        // SAFETY: `len` is larger than the array size. Copy a fixed amount here to fully initialize
        // the array.
        unsafe {
            ptr::copy_nonoverlapping(
                self.ptr.add(len - N).as_ptr(),
                raw_ary.as_mut_ptr() as *mut T,
                N,
            );
            self.end = self.end.sub(N);
            Ok(MaybeUninit::array_assume_init(raw_ary))
        }
    }

    #[inline]
    fn advance_back_by<'s>(/*@~mut@*/ self: &'s mut Self, n: usize) -> Result<(), NonZero<usize>>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <IntoIter<T, A>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <IntoIter<T, A>>.own(t, self1) &*& <std::result::Result<(), std::num::NonZero<usize>>>.own(t, result);
    /*@
    safety_proof {
        assert [?q]lifetime_token('s);
        open_full_borrow(q, 's, (<IntoIter<T, A>>.full_borrow_content)(_t, self));
        open_full_borrow_content::<IntoIter<T, A>>(_t, self);
        let r = call();
        close_full_borrow_content::<IntoIter<T, A>>(_t, self);
        close_full_borrow((<IntoIter<T, A>>.full_borrow_content)(_t, self));
        leak full_borrow('s, (<IntoIter<T, A>>.full_borrow_content)(_t, self));
    }
    @*/
    {
        //@ assert lifetime_token(?flft);
        //@ let self_p0 = self;
        //@ open_points_to(self_p0);
        //@ open <IntoIter<T, A>>.own(t, self0);
        //@ assert Allocator(t, self0.alloc, ?alloc_id);
        //@ std::alloc::Allocator_inv();
        //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
        /*@ {
        if std::mem::size_of::<T>() == 0 {
            close exists::<usize>(std::num::wrapping_sub_usize(self0.end as usize, self0.ptr.as_ptr() as usize));
        } else {
            open IntoIter_non_zst_buf::<T, A>(t, self0.buf, self0.cap, alloc_id, self0.ptr, self0.end, ?adv0, ?end0, ?elems0);
            close IntoIter_non_zst_buf::<T, A>(t, self0.buf, self0.cap, alloc_id, self0.ptr, self0.end, adv0, end0, elems0);
            close exists::<usize>(end0 - adv0);
        }
        } @*/
        //@ open exists::<usize>(?len0);
        //@ let k_len = begin_lifetime();
        //@ close IntoIter_val_fbc::<T, A>(t, self_p0, self0, alloc_id, len0)();
        //@ borrow(k_len, IntoIter_val_fbc::<T, A>(t, self_p0, self0, alloc_id, len0));
        //@ IntoIter_share_val_fbc::<T, A>(k_len, t, self_p0, self0, alloc_id, len0);
        let cur_len;
        unsafe {
            //@ let_lft 'a = flft;
            //@ let self_r = precreate_ref(&self);
            //@ init_ref_readonly(self_r, 1/2);
            cur_len = exact_size_len__VeriFast_wrapper/*@::<T, A, 'a, 's>@*/(&self);
            //@ end_ref_readonly(self_r);
        }
        //@ end_lifetime(k_len);
        //@ borrow_end(k_len, IntoIter_val_fbc::<T, A>(t, self_p0, self0, alloc_id, len0));
        //@ open IntoIter_val_fbc::<T, A>(t, self_p0, self0, alloc_id, len0)();
        let step_size = usize_min__VeriFast_wrapper(cur_len, n);
        if T::IS_ZST {
            // SAFETY: same as for advance_by()
            //@ wrapping_sub_usize_sub(self0.end as usize, self0.ptr.as_ptr() as usize, step_size);
            self.end = const_ptr_wrapping_byte_sub__VeriFast_wrapper(self.end, step_size);
        } else {
            //@ open IntoIter_non_zst_buf::<T, A>(t, self0.buf, self0.cap, alloc_id, self0.ptr, self0.end, ?adv, ?end_idx, ?elems);
            //@ std::alloc::Layout_inv(Layout::new::<T>());
            //@ mul_mono_l(step_size, self0.cap, std::mem::size_of::<T>());
            //@ mul_mono_l(1, std::mem::size_of::<T>(), self0.cap);
            //@ let keep_n = (end_idx - adv) - step_size;
            //@ array_at_lft_split::<T>(self0.ptr.as_ptr(), keep_n);
            //@ foreach_split(elems, own::<T>(t), keep_n);
            // SAFETY: same as for advance_by()
            self.end = unsafe { self.end.sub(step_size) };
        }
        let to_drop = if T::IS_ZST {
            // ZST may cause unalignment
            let d = unsafe { non_null_dangling__VeriFast_wrapper::<T>() }.as_ptr();
            //@ let old_len = std::num::wrapping_sub_usize(self0.end as usize, self0.ptr.as_ptr() as usize);
            //@ assert array_at_lft(alloc_id.lft, self0.ptr.as_ptr(), old_len, ?elems_z);
            //@ array_at_lft_split::<T>(self0.ptr.as_ptr(), step_size);
            //@ foreach_split(elems_z, own::<T>(t), step_size);
            //@ zst_array_at_lft_move::<T>(take(step_size, elems_z), alloc_id.lft, self0.ptr.as_ptr(), d, step_size);
            //@ close_slice_own_from_foreach::<T>(t, take(step_size, elems_z));
            d.cast_slice(step_size)
        } else {
            //@ assert array_at_lft(alloc_id.lft, self0.ptr.as_ptr(), ?keep1, ?keep_elems);
            //@ assert array_at_lft(alloc_id.lft, self0.ptr.as_ptr() + keep1, step_size, ?drop_elems);
            //@ close_slice_own_from_foreach::<T>(t, drop_elems);
            const_ptr_cast_t_mut__VeriFast_wrapper(self.end).cast_slice(step_size)
        };
        //@ let q_alloc = lifetime_token_trade(flft, 1/2, alloc_id.lft);
        //@ close_points_to_slice_at_lft(to_drop);
        //@ open_points_to_at_lft(to_drop, q_alloc/2);
        // SAFETY: same as for advance_by()
        unsafe {
            ptr::drop_in_place(to_drop);
        }
        //@ close_points_to_at_lft_(to_drop);
        //@ open_points_to_slice_at_lft_(to_drop);
        //@ lifetime_token_trade_back(q_alloc, alloc_id.lft);
        /*@ {
        let self_p = self;
        if std::mem::size_of::<T>() == 0 {
            leak array_at_lft_(alloc_id.lft, to_drop as *T, step_size, _);
            assert (*self_p).end |-> ?new_end;
            assert (new_end as usize) == std::num::wrapping_sub_usize(self0.end as usize, step_size);
            wrapping_sub_usize_sub(self0.end as usize, self0.ptr.as_ptr() as usize, step_size);
            assert array_at_lft(alloc_id.lft, ?p_rem, ?rem_z, ?rem_elems);
            zst_array_at_lft_move::<T>(rem_elems, alloc_id.lft, p_rem, self0.ptr.as_ptr(), rem_z);
            assert rem_z == std::num::wrapping_sub_usize(new_end as usize, self0.ptr.as_ptr() as usize);
        } else {
            assert array_at_lft_(alloc_id.lft, self0.buf.as_ptr(), ?adv1, _);
            assert array_at_lft(alloc_id.lft, self0.ptr.as_ptr(), ?keep2, ?keep_elems2);
            array_at_lft__join::<T>(self0.buf.as_ptr() + (adv1 + keep2));
            assert (*self_p).end |-> ?new_end;
            if keep2 == 0 {
                assert new_end == self0.ptr.as_ptr();
            } else {
                assert new_end != 0;
            }
            close IntoIter_non_zst_buf::<T, A>(t, self0.buf, self0.cap, alloc_id, self0.ptr, new_end, adv1, adv1 + keep2, keep_elems2);
        }
        close_points_to(self_p);
        assert *self_p |-> ?self1;
        close <IntoIter<T, A>>.own(t, self1);
        } @*/
        unsafe { non_zero_rem__VeriFast_wrapper(n - step_size) }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A: Allocator> ExactSizeIterator for IntoIter<T, A> {
    fn is_empty(&self) -> bool
    //@ req thread_token(?t) &*& [_]IntoIter_share_::<T, A>(?k, t, self, ?ptr, ?len) &*& [?q]lifetime_token(k);
    //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& result == (len == 0);
    /*@
    safety_proof {
        open <IntoIter<T, A>>.share(?k, _t, self);
        call();
    }
    @*/
    {
        //@ open IntoIter_share_::<T, A>(k, t, self, ptr, len);
        //@ assert [_]exists::<IntoIter<T, A>>(?v);
        //@ open_frac_borrow(k, IntoIter_shared_val::<T, A>(self, v), q);
        //@ open [?f]IntoIter_shared_val::<T, A>(self, v)();
        let res = if T::IS_ZST {
            //@ wrapping_sub_usize_zero(v.end as usize, v.ptr.as_ptr() as usize);
            self.ptr.as_ptr() == self.end as *mut _
        } else {
            //@ points_to_limits(&(*self).ptr);
            //@ points_to_limits(&(*self).end);
            //@ let ptr_r = precreate_ref(&(*self).ptr);
            //@ std::ptr::init_ref_NonNull(ptr_r, 1/2);
            //@ let end_r = precreate_ref(&(*self).end);
            //@ init_ref_readonly(end_r, 1/2);
            let r = unsafe { ptr_eq_end__VeriFast_wrapper(&self.ptr, &self.end) };
            //@ std::ptr::end_ref_NonNull(ptr_r);
            //@ end_ref_readonly(end_r);
            //@ std::alloc::Layout_inv(Layout::new::<T>());
            //@ assert (v.end as usize) == (v.ptr.as_ptr() as usize) + len * std::mem::size_of::<T>();
            //@ if len == 0 { match (v.ptr.as_ptr() as pointer) { pointer_ctor(prov, addr, meta) => {} } } else { mul_mono_l(1, len, std::mem::size_of::<T>()); }
            r
        };
        //@ close [f]IntoIter_shared_val::<T, A>(self, v)();
        //@ close_frac_borrow(f, IntoIter_shared_val::<T, A>(self, v));
        res
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl<T, A: Allocator> FusedIterator for IntoIter<T, A> {}

#[doc(hidden)]
#[unstable(issue = "none", feature = "trusted_fused")]
unsafe impl<T, A: Allocator> TrustedFused for IntoIter<T, A> {}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T, A: Allocator> TrustedLen for IntoIter<T, A> {}

#[stable(feature = "default_iters", since = "1.70.0")]
impl<T, A> Default for IntoIter<T, A>
where
    A: Allocator + Default,
{
    /// Creates an empty `vec::IntoIter`.
    ///
    /// ```
    /// # use std::vec;
    /// let iter: vec::IntoIter<u8> = Default::default();
    /// assert_eq!(iter.len(), 0);
    /// assert_eq!(iter.as_slice(), &[]);
    /// ```
    fn default() -> Self {
        super::Vec::new_in(Default::default()).into_iter()
    }
}

#[doc(hidden)]
#[unstable(issue = "none", feature = "std_internals")]
#[unsafe(rustc_allow_lifetime_dependent_specialization)]
trait NonDrop {}

// T: Copy as approximation for !Drop since get_unchecked does not advance self.ptr
// and thus we can't implement drop-handling
#[unstable(issue = "none", feature = "std_internals")]
impl<T: Copy> NonDrop for T {}

#[doc(hidden)]
#[unstable(issue = "none", feature = "std_internals")]
// TrustedRandomAccess (without NoCoerce) must not be implemented because
// subtypes/supertypes of `T` might not be `NonDrop`
unsafe impl<T, A: Allocator> TrustedRandomAccessNoCoerce for IntoIter<T, A>
where
    T: NonDrop,
{
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "vec_into_iter_clone", since = "1.8.0")]
impl<T: Clone, A: Allocator + Clone> Clone for IntoIter<T, A> {
    fn clone(&self) -> Self {
        self.as_slice().to_vec_in(self.alloc.deref().clone()).into_iter()
    }
}

// Verified remaining-element drop step of `IntoIter::drop` (inlined by
// `refinement-checker` into `Drop::drop` below), transitioning from
// `<IntoIter<T, A>>.own` to `IntoIter_raw_buf` (the exact precondition of
// `IntoIter::dealloc_only` invoked by `DropGuard::drop`).
unsafe fn drop_elements__VeriFast_wrapper<T, A: Allocator>(this: &mut IntoIter<T, A>)
//@ req thread_token(?t) &*& t == currentThread &*& *this |-> ?self0 &*& <IntoIter<T, A>>.own(t, self0);
//@ ens thread_token(t) &*& *this |-> ?self1 &*& IntoIter_raw_buf::<T, A>(t, self1);
{
    //@ assert lifetime_token(?flft);
    //@ let len = IntoIter_own_to_len::<T, A>(t, self0);
    let remaining = unsafe { as_raw_mut_slice_call__VeriFast_wrapper(this) };
    //@ assert *this |-> ?self1;
    //@ open_points_to(this);
    //@ open IntoIter_own_len::<T, A>(t, self1, len);
    //@ assert Allocator(t, self1.alloc, ?alloc_id);
    //@ std::alloc::Allocator_inv();
    //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
    /*@ {
    if std::mem::size_of::<T>() == 0 {
        assert array_at_lft(alloc_id.lft, self1.ptr.as_ptr(), len, ?elems_z);
        close_slice_own_from_foreach::<T>(t, elems_z);
    } else {
        open IntoIter_non_zst_buf::<T, A>(t, self1.buf, self1.cap, alloc_id, self1.ptr, self1.end, ?adv, ?end_idx, ?elems);
        close_slice_own_from_foreach::<T>(t, elems);
    }
    } @*/
    //@ let q_alloc = lifetime_token_trade(flft, 1/2, alloc_id.lft);
    //@ close_points_to_slice_at_lft(remaining);
    //@ open_points_to_at_lft(remaining, q_alloc/2);
    unsafe {
        ptr::drop_in_place(remaining);
    }
    //@ close_points_to_at_lft_(remaining);
    //@ open_points_to_slice_at_lft_(remaining);
    //@ lifetime_token_trade_back(q_alloc, alloc_id.lft);
    /*@ {
    if std::mem::size_of::<T>() == 0 {
        leak array_at_lft_(alloc_id.lft, self1.ptr.as_ptr(), len, _);
    } else {
        assert array_at_lft_(alloc_id.lft, self1.buf.as_ptr(), ?adv1, _);
        array_at_lft__join::<T>(self1.buf.as_ptr() + adv1);
        array_at_lft__join::<T>(self1.buf.as_ptr());
    }
    close_points_to(this);
    close IntoIter_raw_buf::<T, A>(t, self1);
    } @*/
}

// Verified sequential composition of `IntoIter::drop`'s two refinement-checked
// halves (`drop_elements__VeriFast_wrapper` in `IntoIter::drop` followed by
// `dealloc_only` in `DropGuard::drop`), proving normal-path drop safety
// end-to-end from `<IntoIter<T, A>>.full_borrow_content` with zero interface gap.
pub(crate) unsafe fn verify_into_iter_drop_composition__VeriFast_wrapper<T, A: Allocator>(this: &mut IntoIter<T, A>)
//@ req thread_token(?t) &*& t == currentThread &*& <IntoIter<T, A>>.full_borrow_content(t, this)();
//@ ens thread_token(t) &*& (*this).buf |-> _ &*& (*this).cap |-> _ &*& (*this).alloc |-?-> _ &*& (*this).ptr |-> _ &*& (*this).end |-> _ &*& struct_IntoIter_padding(this);
{
    //@ open <IntoIter<T, A>>.full_borrow_content(t, this)();
    unsafe {
        drop_elements__VeriFast_wrapper(this);
        this.dealloc_only();
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<#[may_dangle] T, A: Allocator> Drop for IntoIter<T, A> {
    fn drop(&mut self) {
        struct DropGuard<'a, T, A: Allocator>(&'a mut IntoIter<T, A>);

        impl<T, A: Allocator> Drop for DropGuard<'_, T, A> {
            fn drop(&mut self) {
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.0.dealloc_only();
                }
            }
        }

        let guard = DropGuard(self);
        // destroy the remaining elements
        // ignore-tidy-undocumented-unsafe
        unsafe {
            drop_elements__VeriFast_wrapper(guard.0);
        }
        // now `guard` will be dropped and do the rest
    }
}
// In addition to the SAFETY invariants of the following three unsafe traits
// also refer to the vec::in_place_collect module documentation to get an overview
#[unstable(issue = "none", feature = "inplace_iteration")]
#[doc(hidden)]
unsafe impl<T, A: Allocator> InPlaceIterable for IntoIter<T, A> {
    const EXPAND_BY: Option<NonZero<usize>> = NonZero::new(1);
    const MERGE_BY: Option<NonZero<usize>> = NonZero::new(1);
}

#[unstable(issue = "none", feature = "inplace_iteration")]
#[doc(hidden)]
unsafe impl<T, A: Allocator> SourceIter for IntoIter<T, A> {
    type Source = Self;

    #[inline]
    unsafe fn as_inner(&mut self) -> &mut Self::Source {
        self
    }
}

#[cfg(not(no_global_oom_handling))]
unsafe impl<T> AsVecIntoIter for IntoIter<T> {
    type Item = T;

    fn as_into_iter(&mut self) -> &mut IntoIter<Self::Item> {
        self
    }
}

/*@
lem wrapping_sub_max_eq_add_1(a: usize)
    req 0 <= a &*& a <= usize::MAX;
    ens std::num::wrapping_sub_usize(std::num::wrapping_sub_usize(a, usize::MAX), a) == 1;
{
}

lem dup_own_u8(t: thread_id_t, v: u8)
    req <u8>.own(t, v);
    ens <u8>.own(t, v) &*& <u8>.own(t, v);
{
    close u8_own(t, v);
}

lem dup_own_i32(t: thread_id_t, v: i32)
    req <i32>.own(t, v);
    ens <i32>.own(t, v) &*& <i32>.own(t, v);
{
    close i32_own(t, v);
}

lem dup_own_usize(t: thread_id_t, v: usize)
    req <usize>.own(t, v);
    ens <usize>.own(t, v) &*& <usize>.own(t, v);
{
    close usize_own(t, v);
}

lem dup_own_unit(t: thread_id_t, v: ())
    req <()>.own(t, v);
    ens <()>.own(t, v) &*& <()>.own(t, v);
{
    tuple_0_eq(v);
    close_tuple_0_own(t);
}

lem dup_own_raw_const_ptr<U>(t: thread_id_t, v: *const U)
    req <*const U>.own(t, v);
    ens <*const U>.own(t, v) &*& <*const U>.own(t, v);
{
    close raw_ptr_own::<U>()(t, v);
}

lem dup_own_raw_mut_ptr<U>(t: thread_id_t, v: *mut U)
    req <*mut U>.own(t, v);
    ens <*mut U>.own(t, v) &*& <*mut U>.own(t, v);
{
    close raw_ptr_own::<U>()(t, v);
}

lem dup_own_nonnull<U>(t: thread_id_t, v: NonNull<U>)
    req <NonNull<U>>.own(t, v);
    ens <NonNull<U>>.own(t, v) &*& <NonNull<U>>.own(t, v);
{
    std::ptr::close_NonNull_own::<U>(t, v);
}

lem dup_own_option<U>(t: thread_id_t, v: Option<U>)
    req std::option::Option_own::<U>(t, v) &*& is_dup_own_t::<U>(?dup, own::<U>(t));
    ens std::option::Option_own::<U>(t, v) &*& std::option::Option_own::<U>(t, v) &*& is_dup_own_t::<U>(dup, own::<U>(t));
{
    open std::option::Option_own::<U>(t, v);
    match v {
        Option::None => {
            close std::option::Option_own::<U>(t, v);
            close std::option::Option_own::<U>(t, v);
        }
        Option::Some(x) => {
            close own::<U>(t)(x);
            dup(x);
            open own::<U>(t)(x);
            open own::<U>(t)(x);
            close std::option::Option_own::<U>(t, v);
            close std::option::Option_own::<U>(t, v);
        }
    }
}
@*/

// Non-vacuity constructor: starts from an ordinary caller state (only `thread_token`,
// an owned `T`, and an owned allocator `A` — no `IntoIter` predicate in `req`), allocates
// a real 1-element buffer via verified `RawVec::with_capacity_in(1, alloc)`, writes `x0`,
// and establishes `IntoIter_own_len::<T, A>(t, result, 1)` (and hence `<IntoIter<T, A>>.own`)
// for both ZST and non-ZST `T` with zero `assume_correct` and zero `assume`.
pub(crate) fn make_into_iter_1__VeriFast_wrapper<T, A: Allocator>(x0: T, alloc: A) -> IntoIter<T, A>
//@ req thread_token(?t) &*& t == currentThread &*& <T>.own(t, x0) &*& <A>.own(t, alloc);
//@ ens thread_token(t) &*& IntoIter_own_len::<T, A>(t, result, 1);
/*@
safety_proof {
    let r = call();
    IntoIter_len_to_own::<T, A>(_t, r, 1);
}
@*/
{
    //@ assert lifetime_token(?flft);
    //@ std::alloc::open_Allocator_own::<A>(alloc);
    let /*@~mut@*/ rv = RawVec::<T, A>::with_capacity_in(1, alloc);
    //@ assert RawVec(t, ?rv0, ?alloc_id, ?ptr, ?cap);
    //@ raw_vec::RawVec_inv2::<T, A>();
    //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
    let buf: NonNull<T>;
    let cap_val: usize;
    {
        //@ let k0 = begin_lifetime();
        //@ close_points_to(&rv);
        //@ points_to_limits(&rv);
        //@ share_RawVec(k0, &rv);
        //@ let rv_ref0 = precreate_ref(&rv);
        //@ init_ref_RawVec_(rv_ref0);
        //@ open_frac_borrow(k0, ref_initialized_(rv_ref0), 1/2);
        //@ open [?f0]ref_initialized_::<RawVec<T, A>>(rv_ref0)();
        let r0: &RawVec<T, A> = &rv;
        buf = r0.non_null();
        cap_val = r0.capacity();
        //@ close [f0]ref_initialized_::<RawVec<T, A>>(rv_ref0)();
        //@ close_frac_borrow(f0, ref_initialized_(rv_ref0));
        //@ end_lifetime(k0);
        //@ end_share_RawVec(&rv);
    }
    //@ assert *(&rv) |-> ?rv1;
    let alloc_out: A;
    {
        //@ let k1 = begin_lifetime();
        //@ close mk_points_to::<RawVec<T, A>>(&rv, rv1)();
        //@ borrow(k1, mk_points_to::<RawVec<T, A>>(&rv, rv1));
        //@ full_borrow_into_frac(k1, mk_points_to::<RawVec<T, A>>(&rv, rv1));
        //@ close points_to_shared(k1, &rv, rv1);
        //@ leak points_to_shared(k1, &rv, rv1);
        //@ let rv_ref1 = precreate_ref(&rv);
        //@ init_ref_readonly_points_to_shared(rv_ref1);
        //@ open_frac_borrow(k1, ref_initialized_(rv_ref1), 1/2);
        //@ open [?f1]ref_initialized_::<RawVec<T, A>>(rv_ref1)();
        //@ close exists(true);
        let a_ref = rv.allocator();
        //@ open points_to_shared(k1, a_ref, rv1.alloc());
        //@ open_frac_borrow(k1, mk_points_to::<A>(a_ref, rv1.alloc()), 1/4);
        //@ open [?fa]mk_points_to::<A>(a_ref, rv1.alloc())();
        alloc_out = unsafe { ptr::read(a_ref as *const A) };
        //@ close [fa]mk_points_to::<A>(a_ref, rv1.alloc())();
        //@ close_frac_borrow(fa, mk_points_to::<A>(a_ref, rv1.alloc()));
        //@ close [f1]ref_initialized_::<RawVec<T, A>>(rv_ref1)();
        //@ close_frac_borrow(f1, ref_initialized_(rv_ref1));
        //@ end_lifetime(k1);
        //@ borrow_end(k1, mk_points_to::<RawVec<T, A>>(&rv, rv1));
        //@ open mk_points_to::<RawVec<T, A>>(&rv, rv1)();
    }
    //@ open_points_to(&rv);
    let _rv_md = ManuallyDrop::new(rv);
    //@ raw_vec::RawVec_into_raw_parts::<T, A>(rv1);
    //@ let q_alloc = lifetime_token_trade(flft, 1/2, alloc_id.lft);
    //@ open array_at_lft_::<T>(alloc_id.lft, ptr, cap, _);
    //@ open_points_to_at_lft_(ptr, q_alloc/2);
    unsafe {
        ptr::write(buf.as_ptr(), x0);
    }
    //@ close_points_to_at_lft(ptr);
    let end: *const T = if T::IS_ZST {
        //@ lifetime_token_trade_back(q_alloc, alloc_id.lft);
        //@ std::ptr::NonNull_Sized_as_ptr(buf);
        //@ wrapping_sub_max_eq_add_1(buf.as_ptr() as usize);
        const_ptr_wrapping_byte_sub__VeriFast_wrapper(buf.as_ptr(), usize::MAX)
    } else {
        //@ std::alloc::Layout_inv(Layout::new::<T>());
        //@ mul_mono_l(1, cap, std::mem::size_of::<T>());
        //@ points_to_at_lft_inv(ptr);
        //@ close LiveSlot::<T>(ptr, alloc_id.lft, q_alloc/2, 1, some(x0));
        let end_nn = unsafe { non_null_add_1__VeriFast_wrapper(buf) };
        //@ open LiveSlot::<T>(ptr, alloc_id.lft, q_alloc/2, 1, some(x0));
        //@ lifetime_token_trade_back(q_alloc, alloc_id.lft);
        //@ std::ptr::NonNull_Sized_as_ptr(end_nn);
        //@ std::ptr::NonNull_as_ptr_nonnull(end_nn);
        //@ match buf.as_ptr() as pointer { pointer_ctor(prov, addr, meta) => {} }
        end_nn.as_ptr()
    };
    let res = IntoIter {
        buf,
        phantom: PhantomData,
        cap: cap_val,
        alloc: ManuallyDrop::new(alloc_out),
        ptr: buf,
        end,
    };
    /*@ {
    close array_at_lft::<T>(alloc_id.lft, ptr + 1, 0, nil);
    close array_at_lft::<T>(alloc_id.lft, ptr, 1, [x0]);
    close own::<T>(t)(x0);
    close foreach(nil, own::<T>(t));
    close foreach([x0], own::<T>(t));
    if std::mem::size_of::<T>() == 0 {
        leak array_at_lft_(alloc_id.lft, ptr + 1, cap - 1, _);
    } else {
        close array_at_lft_::<T>(alloc_id.lft, ptr, 0, nil);
        close IntoIter_non_zst_buf::<T, A>(t, buf, cap_val, alloc_id, buf, end, 0, 1, [x0]);
    }
    close IntoIter_own_len::<T, A>(t, res, 1);
    } @*/
    res
}

// Non-vacuity client proof for shared-reference targets (`as_slice`, `size_hint`, `is_empty`)
// and drop composition (`drop_elements__VeriFast_wrapper` + `dealloc_only`), starting from
// ordinary caller state only (`<T>.own` and `<A>.own`).
fn client_into_iter_shared__VeriFast_wrapper<T, A: Allocator>(x0: T, alloc: A)
//@ req thread_token(?t) &*& t == currentThread &*& <T>.own(t, x0) &*& <A>.own(t, alloc);
//@ ens thread_token(t);
{
    let it_raw = make_into_iter_1__VeriFast_wrapper(x0, alloc);
    //@ IntoIter_len_to_own::<T, A>(t, it_raw, 1);
    let mut it = ManuallyDrop::new(it_raw);
    let it_ref = <ManuallyDrop<IntoIter<T, A>> as core::ops::DerefMut>::deref_mut(&mut it);
    {
        //@ let k = begin_lifetime();
        //@ close_full_borrow_content::<IntoIter<T, A>>(t, it_ref);
        //@ borrow(k, <IntoIter<T, A>>.full_borrow_content(t, it_ref));
        //@ produce_type_interp::<IntoIter<T, A>>();
        //@ share_full_borrow::<IntoIter<T, A>>(k, t, it_ref);
        //@ let r_pre = precreate_ref(it_ref);
        //@ init_ref_share::<IntoIter<T, A>>(k, t, r_pre);
        //@ leak type_interp::<IntoIter<T, A>>();
        //@ open_frac_borrow(k, ref_initialized_(r_pre), 1/2);
        //@ open [?fr]ref_initialized_::<IntoIter<T, A>>(r_pre)();
        {
            //@ let_lft 'a = k;
            //@ open <IntoIter<T, A>>.share('a, t, r_pre);
            let r: &IntoIter<T, A> = &*it_ref;
            let _s = r.as_slice/*@::<T, A, 'a>@*/();
            let _sh = r.size_hint();
            let _emp = r.is_empty();
        }
        //@ close [fr]ref_initialized_::<IntoIter<T, A>>(r_pre)();
        //@ close_frac_borrow(fr, ref_initialized_(r_pre));
        //@ end_lifetime(k);
        //@ borrow_end(k, <IntoIter<T, A>>.full_borrow_content(t, it_ref));
        //@ open_full_borrow_content::<IntoIter<T, A>>(t, it_ref);
    }
    //@ close_full_borrow_content::<IntoIter<T, A>>(t, it_ref);
    unsafe {
        verify_into_iter_drop_composition__VeriFast_wrapper(it_ref);
    }
}

// Non-vacuity client proof for mutable/consuming targets (`as_mut_slice`, `next`, `next_back`,
// `advance_by`, `advance_back_by`, `forget_remaining_elements`,
// `forget_remaining_elements_and_dealloc`, `forget_allocation_drop_remaining`, `into_vecdeque`,
// `fold`, `drop_elements__VeriFast_wrapper`, `dealloc_only`), starting from ordinary caller state.
fn client_into_iter_ops__VeriFast_wrapper<T, B, A: Allocator, F: FnMut(B, T) -> B>(
    x0: T,
    x1: T,
    x2: T,
    x3: T,
    a0: A,
    a1: A,
    a2: A,
    a3: A,
    init: B,
    f: F,
) -> B
//@ req thread_token(?t) &*& t == currentThread &*& <T>.own(t, x0) &*& <T>.own(t, x1) &*& <T>.own(t, x2) &*& <T>.own(t, x3) &*& <A>.own(t, a0) &*& <A>.own(t, a1) &*& <A>.own(t, a2) &*& <A>.own(t, a3) &*& <B>.own(t, init) &*& <F>.own(t, f);
//@ ens thread_token(t) &*& <B>.own(t, result);
{
    let it0_raw = make_into_iter_1__VeriFast_wrapper(x0, a0);
    //@ IntoIter_len_to_own::<T, A>(t, it0_raw, 1);
    let mut it0 = ManuallyDrop::new(it0_raw);
    {
        let r0_m = <ManuallyDrop<IntoIter<T, A>> as core::ops::DerefMut>::deref_mut(&mut it0);
        //@ let k = begin_lifetime();
        //@ close_full_borrow_content::<IntoIter<T, A>>(t, r0_m);
        //@ borrow(k, <IntoIter<T, A>>.full_borrow_content(t, r0_m));
        {
            //@ let_lft 'a = k;
            let _ms = r0_m.as_mut_slice/*@::<T, A, 'a>@*/();
            //@ leak full_borrow('a, _);
        }
        //@ end_lifetime(k);
        //@ borrow_end(k, <IntoIter<T, A>>.full_borrow_content(t, r0_m));
        //@ open_full_borrow_content::<IntoIter<T, A>>(t, r0_m);
    }
    let r0 = <ManuallyDrop<IntoIter<T, A>> as core::ops::DerefMut>::deref_mut(&mut it0);
    let o1 = r0.next();
    core::mem::drop(o1);
    let o2 = r0.next_back();
    core::mem::drop(o2);
    let _r1 = r0.advance_by(1);
    //@ leak <std::result::Result<(), std::num::NonZero<usize>>>.own(t, _);
    let _r2 = r0.advance_back_by(1);
    //@ leak <std::result::Result<(), std::num::NonZero<usize>>>.own(t, _);
    r0.forget_remaining_elements();
    let it0_val = unsafe { manually_drop_take__VeriFast_wrapper(&mut it0) };
    //@ IntoIter_own_to_raw_buf::<T, A>(t, it0_val);
    it0_val.forget_remaining_elements_and_dealloc();

    let it1_raw = make_into_iter_1__VeriFast_wrapper(x1, a1);
    //@ IntoIter_len_to_own::<T, A>(t, it1_raw, 1);
    let mut it1 = ManuallyDrop::new(it1_raw);
    let r1 = <ManuallyDrop<IntoIter<T, A>> as core::ops::DerefMut>::deref_mut(&mut it1);
    r1.forget_allocation_drop_remaining();
    unsafe {
        drop_elements__VeriFast_wrapper(r1);
        r1.dealloc_only();
    }

    let it2 = make_into_iter_1__VeriFast_wrapper(x2, a2);
    //@ IntoIter_len_to_own::<T, A>(t, it2, 1);
    let _vd = it2.into_vecdeque();
    //@ leak <VecDeque<T, A>>.own(t, _);

    let it3 = make_into_iter_1__VeriFast_wrapper(x3, a3);
    //@ IntoIter_len_to_own::<T, A>(t, it3, 1);
    it3.fold(init, f)
}

// Generic zero-`assume` non-vacuity harness: builds a real 1-element
// `IntoIter<T, A>` from ordinary caller state (`<T>.own`, `<A>.own`), calls
// `IntoIter::__iterator_get_unchecked(0)` with the caller's `dup_own_t<T>`
// witness, and runs the full drop composition.
pub(crate) unsafe fn verify_get_unchecked_for_copy__VeriFast_wrapper<T: Copy, A: Allocator>(
    x0: T,
    alloc: A,
) -> T
//@ req thread_token(?t) &*& t == currentThread &*& <T>.own(t, x0) &*& <A>.own(t, alloc) &*& is_dup_own_t::<T>(?dup, own::<T>(t));
//@ ens thread_token(t) &*& <T>.own(t, result) &*& is_dup_own_t::<T>(dup, own::<T>(t));
{
    let it_raw = make_into_iter_1__VeriFast_wrapper(x0, alloc);
    let mut it = ManuallyDrop::new(it_raw);
    let r = <ManuallyDrop<IntoIter<T, A>> as core::ops::DerefMut>::deref_mut(&mut it);
    let elem = unsafe { r.__iterator_get_unchecked(0) };
    //@ assert *r |-> ?it_end;
    //@ IntoIter_len_to_own::<T, A>(t, it_end, 1);
    //@ close_full_borrow_content::<IntoIter<T, A>>(t, r);
    unsafe {
        verify_into_iter_drop_composition__VeriFast_wrapper(r);
    }
    elem
}

// Non-vacuity client proof for `__iterator_get_unchecked` instantiated at `T = u8`
// (supplying real `dup_own_u8` with zero `assume`).
fn client_into_iter_get_unchecked_u8__VeriFast_wrapper<A: Allocator>(x0: u8, alloc: A) -> u8
//@ req thread_token(?t) &*& t == currentThread &*& <u8>.own(t, x0) &*& <A>.own(t, alloc);
//@ ens thread_token(t) &*& <u8>.own(t, result);
{
    //@ produce_lem_ptr_chunk dup_own_t<u8>(own::<u8>(t))(v_) { open own::<u8>(t)(v_); dup_own_u8(t, v_); close own::<u8>(t)(v_); close own::<u8>(t)(v_); };
    let elem = unsafe { verify_get_unchecked_for_copy__VeriFast_wrapper(x0, alloc) };
    //@ leak is_dup_own_t::<u8>(_, _);
    elem
}

// Non-vacuity client proof for `__iterator_get_unchecked` across primitive, niche
// (`Option<u8>`), and ZST (`()`) `Copy` types (`()`, `i32`, `usize`, `Option<u8>`),
// discharging `dup_own_t` with zero `assume`.
fn client_into_iter_get_unchecked_primitives__VeriFast_wrapper<A: Allocator>(
    i0: i32,
    n0: usize,
    opt0: Option<u8>,
    a0: A,
    a1: A,
    a2: A,
    a3: A,
) -> usize
//@ req thread_token(?t) &*& t == currentThread &*& <i32>.own(t, i0) &*& <usize>.own(t, n0) &*& <std::option::Option<u8>>.own(t, opt0) &*& <A>.own(t, a0) &*& <A>.own(t, a1) &*& <A>.own(t, a2) &*& <A>.own(t, a3);
//@ ens thread_token(t) &*& <usize>.own(t, result);
{
    // 1. Align-1 ZST `()`
    //@ close_tuple_0_own(t);
    //@ produce_lem_ptr_chunk dup_own_t<()>(own::<()>(t))(v_) { open own::<()>(t)(v_); dup_own_unit(t, v_); close own::<()>(t)(v_); close own::<()>(t)(v_); };
    let _eu = unsafe { verify_get_unchecked_for_copy__VeriFast_wrapper((), a0) };
    //@ leak is_dup_own_t::<()>(_, _);
    //@ open_tuple_0_own(t);

    // 2. Signed 32-bit primitive `i32`
    //@ produce_lem_ptr_chunk dup_own_t<i32>(own::<i32>(t))(v_) { open own::<i32>(t)(v_); dup_own_i32(t, v_); close own::<i32>(t)(v_); close own::<i32>(t)(v_); };
    let ei = unsafe { verify_get_unchecked_for_copy__VeriFast_wrapper(i0, a1) };
    //@ leak is_dup_own_t::<i32>(_, _);

    // 3. Niche/discriminant enum `Option<u8>` via generic `dup_own_option`
    //@ produce_lem_ptr_chunk dup_own_t<Option<u8>>(own::<Option<u8>>(t))(v_) { open own::<Option<u8>>(t)(v_); produce_lem_ptr_chunk dup_own_t<u8>(own::<u8>(t))(u_) { open own::<u8>(t)(u_); dup_own_u8(t, u_); close own::<u8>(t)(u_); close own::<u8>(t)(u_); } { dup_own_option::<u8>(t, v_); } close own::<Option<u8>>(t)(v_); close own::<Option<u8>>(t)(v_); };
    let eo = unsafe { verify_get_unchecked_for_copy__VeriFast_wrapper(opt0, a2) };
    //@ leak is_dup_own_t::<Option<u8>>(_, _);

    // 4. Word-sized primitive `usize`
    //@ produce_lem_ptr_chunk dup_own_t<usize>(own::<usize>(t))(v_) { open own::<usize>(t)(v_); dup_own_usize(t, v_); close own::<usize>(t)(v_); close own::<usize>(t)(v_); };
    let en = unsafe { verify_get_unchecked_for_copy__VeriFast_wrapper(n0, a3) };
    //@ leak is_dup_own_t::<usize>(_, _);

    //@ open i32_own(t, ei);
    //@ open std::option::Option_own::<u8>(t, eo);
    //@ match eo { Option::None => {} Option::Some(b_) => { open u8_own(t, b_); } }
    let _ = (ei, eo);
    en
}

// Polymorphic non-vacuity client proof for `__iterator_get_unchecked` over
// `*const U`, `*mut U`, `NonNull<U>`, and `Option<*const U>` for ANY element
// type `U` (including arbitrary `Drop`, ZST, and non-power-of-two `U`) and ANY
// allocator `A: Allocator`, discharging `dup_own_t` with zero `assume`.
fn client_into_iter_get_unchecked_poly_ptrs__VeriFast_wrapper<U, A: Allocator>(
    p_const: *const U,
    p_mut: *mut U,
    p_nn: NonNull<U>,
    a0: A,
    a1: A,
    a2: A,
    a3: A,
) -> NonNull<U>
//@ req thread_token(?t) &*& t == currentThread &*& <NonNull<U>>.own(t, p_nn) &*& <A>.own(t, a0) &*& <A>.own(t, a1) &*& <A>.own(t, a2) &*& <A>.own(t, a3);
//@ ens thread_token(t) &*& <NonNull<U>>.own(t, result);
{
    // 1. Polymorphic `*const U`
    //@ close raw_ptr_own::<U>()(t, p_const);
    //@ produce_lem_ptr_chunk dup_own_t<*const U>(own::<*const U>(t))(v_) { open own::<*const U>(t)(v_); dup_own_raw_const_ptr::<U>(t, v_); close own::<*const U>(t)(v_); close own::<*const U>(t)(v_); };
    let ec = unsafe { verify_get_unchecked_for_copy__VeriFast_wrapper(p_const, a0) };
    //@ leak is_dup_own_t::<*const U>(_, _);

    // 2. Polymorphic `*mut U`
    //@ close raw_ptr_own::<U>()(t, p_mut);
    //@ produce_lem_ptr_chunk dup_own_t<*mut U>(own::<*mut U>(t))(v_) { open own::<*mut U>(t)(v_); dup_own_raw_mut_ptr::<U>(t, v_); close own::<*mut U>(t)(v_); close own::<*mut U>(t)(v_); };
    let em = unsafe { verify_get_unchecked_for_copy__VeriFast_wrapper(p_mut, a1) };
    //@ leak is_dup_own_t::<*mut U>(_, _);

    // 3. Polymorphic `NonNull<U>` (niche pointer over arbitrary `U`)
    //@ produce_lem_ptr_chunk dup_own_t<NonNull<U>>(own::<NonNull<U>>(t))(v_) { open own::<NonNull<U>>(t)(v_); dup_own_nonnull::<U>(t, v_); close own::<NonNull<U>>(t)(v_); close own::<NonNull<U>>(t)(v_); };
    let enn = unsafe { verify_get_unchecked_for_copy__VeriFast_wrapper(p_nn, a2) };
    //@ leak is_dup_own_t::<NonNull<U>>(_, _);

    // 4. Polymorphic `Option<*const U>` via generic `dup_own_option`
    //@ dup_own_raw_const_ptr::<U>(t, ec);
    let opt_p = Some(ec);
    //@ close std::option::Option_own::<*const U>(t, opt_p);
    //@ produce_lem_ptr_chunk dup_own_t<Option<*const U>>(own::<Option<*const U>>(t))(v_) { open own::<Option<*const U>>(t)(v_); produce_lem_ptr_chunk dup_own_t<*const U>(own::<*const U>(t))(u_) { open own::<*const U>(t)(u_); dup_own_raw_const_ptr::<U>(t, u_); close own::<*const U>(t)(u_); close own::<*const U>(t)(u_); } { dup_own_option::<*const U>(t, v_); } close own::<Option<*const U>>(t)(v_); close own::<Option<*const U>>(t)(v_); };
    let eopt = unsafe { verify_get_unchecked_for_copy__VeriFast_wrapper(opt_p, a3) };
    //@ leak is_dup_own_t::<Option<*const U>>(_, _);
    //@ open std::option::Option_own::<*const U>(t, eopt);
    //@ match eopt { Option::None => {} Option::Some(q_) => { open raw_ptr_own::<U>()(t, q_); } }

    //@ open raw_ptr_own::<U>()(t, ec);
    //@ open raw_ptr_own::<U>()(t, em);
    let _ = (ec, em);
    enn
}
