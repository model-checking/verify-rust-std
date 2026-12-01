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

use safety::{loop_invariant, requires};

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
//@ use raw_vec::{RawVec, RawVec_to_own, RawVec_inv};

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
        array_at_lft(alloc_id.lft, it.ptr.as_ptr(), std::num::wrapping_sub_usize(it.end as usize, it.ptr.as_ptr() as usize), ?elems) &*&
        foreach(elems, own::<T>(t))
    } else {
        IntoIter_non_zst_buf::<T, A>(t, it.buf, it.cap, alloc_id, it.ptr, it.end, ?adv, ?end_idx, ?elems)
    };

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

pred_ctor IntoIter_shared_val<T, A>(l: *IntoIter<T, A>, v: IntoIter<T, A>)(;) =
    (*l).buf |-> v.buf &*&
    (*l).cap |-> v.cap &*&
    (*l).ptr |-> v.ptr &*&
    (*l).end |-> v.end &*&
    struct_IntoIter_padding::<T, A>(l);

pred_ctor IntoIter_shared_range<T>(alloc_lft: lifetime_t, ptr: *T, len: usize, elems: list<T>)(;) =
    array_at_lft::<T>(alloc_lft, ptr, len, elems);

pred IntoIter_share_<T, A>(k: lifetime_t, t: thread_id_t, l: *IntoIter<T, A>, len: usize) =
    [_]std::alloc::Allocator_share(k, t, &(*l).alloc, ?alloc_id) &*&
    lifetime_inclusion(lft_of_type::<A>(), alloc_id.lft) == true &*&
    [_]exists::<IntoIter<T, A>>(?v) &*&
    0 <= len &*& len <= usize::MAX &*&
    [_]frac_borrow(k, IntoIter_shared_val::<T, A>(l, v)) &*&
    pointer_within_limits(v.ptr.as_ptr()) == true &*&
    0 <= (v.end as usize) &*& (v.end as usize) <= usize::MAX &*&
    (v.end as pointer) == pointer_ctor((v.ptr.as_ptr() as pointer).provenance, v.end as usize, pointer_metadata_none) &*&
    if std::mem::size_of::<T>() == 0 {
        std::num::wrapping_sub_usize(v.end as usize, v.ptr.as_ptr() as usize) == len
    } else {
        v.end == v.ptr.as_ptr() + len &*&
        v.end != 0 &*& pointer_within_limits(v.end) == true &*&
        len * std::mem::size_of::<T>() <= isize::MAX &*&
        [_]exists::<list<T>>(?elems) &*&
        [_]frac_borrow(k, IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len, elems))
    };

pred<T, A> <IntoIter<T, A>>.share(k, t, l) =
    [_]IntoIter_share_::<T, A>(k, t, l, ?len);

lem IntoIter_share_mono<T, A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *IntoIter<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        lifetime_inclusion(k1, k) == true &*& [_]IntoIter_share::<T, A>(k, t, l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]IntoIter_share::<T, A>(k1, t, l);
{
    open IntoIter_share::<T, A>(k, t, l);
    open IntoIter_share_::<T, A>(k, t, l, ?len);
    std::alloc::Allocator_share_mono::<A>(k, k1, t, &(*l).alloc);
    assert [_]std::alloc::Allocator_share(k1, t, &(*l).alloc, ?alloc_id);
    assert [_]exists::<IntoIter<T, A>>(?v);
    frac_borrow_mono(k, k1, IntoIter_shared_val::<T, A>(l, v));
    if std::mem::size_of::<T>() != 0 {
        assert [_]exists::<list<T>>(?elems);
        frac_borrow_mono(k, k1, IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len, elems));
    }
    close IntoIter_share_::<T, A>(k1, t, l, len);
    leak IntoIter_share_::<T, A>(k1, t, l, len);
    close IntoIter_share::<T, A>(k1, t, l);
    leak IntoIter_share::<T, A>(k1, t, l);
}

lem IntoIter_share_full<T, A>(k: lifetime_t, t: thread_id_t, l: *IntoIter<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        full_borrow(k, IntoIter_full_borrow_content::<T, A>(t, l)) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        [_]IntoIter_share::<T, A>(k, t, l) &*& [q]lifetime_token(k);
{
    let klong = open_full_borrow_strong_m(k, IntoIter_full_borrow_content::<T, A>(t, l), q);
    open IntoIter_full_borrow_content::<T, A>(t, l)();
    assert *l |-> ?v;
    open_points_to(l);
    open <IntoIter<T, A>>.own(t, v);
    assert Allocator(t, v.alloc, ?alloc_id);
    std::alloc::Allocator_inv();
    std::alloc::close_Allocator_full_borrow_content_(t, &(*l).alloc);
    close IntoIter_shared_val::<T, A>(l, v)();
    if std::mem::size_of::<T>() == 0 {
        let len_z = std::num::wrapping_sub_usize(v.end as usize, v.ptr.as_ptr() as usize);
        assert array_at_lft(alloc_id.lft, v.ptr.as_ptr(), len_z, ?elems_z);
        close sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), IntoIter_shared_val::<T, A>(l, v))();
        {
            pred Ctx() =
                v.buf.as_ptr() as usize % std::mem::align_of::<T>() == 0 &*&
                pointer_within_limits(v.buf.as_ptr()) == true &*&
                0 <= (v.end as usize) &*& (v.end as usize) <= usize::MAX &*&
                (v.end as pointer) == pointer_ctor((v.ptr.as_ptr() as pointer).provenance, v.end as usize, pointer_metadata_none) &*&
                v.ptr == v.buf &*&
                array_at_lft(alloc_id.lft, v.ptr.as_ptr(), len_z, elems_z) &*&
                foreach(elems_z, own::<T>(t));
            produce_lem_ptr_chunk full_borrow_convert_strong(
                Ctx,
                sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), IntoIter_shared_val::<T, A>(l, v)),
                klong,
                IntoIter_full_borrow_content::<T, A>(t, l)
            )() {
                open Ctx();
                open sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), IntoIter_shared_val::<T, A>(l, v))();
                std::alloc::open_Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id);
                open IntoIter_shared_val::<T, A>(l, v)();
                assert (*l).alloc |-> ?a1;
                close <IntoIter<T, A>>.own(t, IntoIter::<T, A> { buf: v.buf, cap: v.cap, alloc: a1, ptr: v.ptr, end: v.end });
                close IntoIter_full_borrow_content::<T, A>(t, l)();
            } {
                close Ctx();
                close_full_borrow_strong_m(
                    klong,
                    IntoIter_full_borrow_content::<T, A>(t, l),
                    sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), IntoIter_shared_val::<T, A>(l, v))
                );
                full_borrow_split_m(klong, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), IntoIter_shared_val::<T, A>(l, v));
                full_borrow_mono(klong, k, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id));
                std::alloc::share_Allocator_full_borrow_content_m(k, t, &(*l).alloc, alloc_id);
                full_borrow_into_frac_m(klong, IntoIter_shared_val::<T, A>(l, v));
                frac_borrow_mono(klong, k, IntoIter_shared_val::<T, A>(l, v));
            }
        }
        close exists::<IntoIter<T, A>>(v);
        leak exists::<IntoIter<T, A>>(v);
        close IntoIter_share_::<T, A>(k, t, l, len_z);
        leak IntoIter_share_::<T, A>(k, t, l, len_z);
    } else {
        open IntoIter_non_zst_buf::<T, A>(t, v.buf, v.cap, alloc_id, v.ptr, v.end, ?adv, ?end_idx, ?elems);
        let len_nz = end_idx - adv;
        std::alloc::Layout_inv(Layout::new::<T>());
        mul_mono_l(len_nz, v.cap, std::mem::size_of::<T>());
        close IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len_nz, elems)();
        close sep(IntoIter_shared_val::<T, A>(l, v), IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len_nz, elems))();
        close sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len_nz, elems)))();
        {
            pred Ctx() =
                v.buf.as_ptr() as usize % std::mem::align_of::<T>() == 0 &*&
                pointer_within_limits(v.buf.as_ptr()) == true &*&
                0 <= (v.end as usize) &*& (v.end as usize) <= usize::MAX &*& pointer_within_limits(v.end) == true &*&
                (v.end as pointer) == pointer_ctor((v.ptr.as_ptr() as pointer).provenance, v.end as usize, pointer_metadata_none) &*&
                0 <= adv &*& adv <= end_idx &*& end_idx <= v.cap &*&
                v.cap * std::mem::size_of::<T>() <= isize::MAX &*&
                (if v.cap == 0 {
                    true
                } else {
                    Layout::new::<T>().repeat(v.cap) == some(pair(?allocLayout, ?stride)) &*&
                    alloc_block_in(alloc_id, v.buf.as_ptr() as *u8, allocLayout)
                }) &*&
                v.ptr.as_ptr() == v.buf.as_ptr() + adv &*&
                v.end == v.buf.as_ptr() + end_idx &*&
                v.end != 0 &*&
                array_at_lft_(alloc_id.lft, v.buf.as_ptr(), adv, _) &*&
                foreach(elems, own::<T>(t)) &*&
                array_at_lft_(alloc_id.lft, v.buf.as_ptr() + end_idx, v.cap - end_idx, _);
            produce_lem_ptr_chunk full_borrow_convert_strong(
                Ctx,
                sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len_nz, elems))),
                klong,
                IntoIter_full_borrow_content::<T, A>(t, l)
            )() {
                open Ctx();
                open sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len_nz, elems)))();
                open sep(IntoIter_shared_val::<T, A>(l, v), IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len_nz, elems))();
                std::alloc::open_Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id);
                open IntoIter_shared_val::<T, A>(l, v)();
                open IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len_nz, elems)();
                assert (*l).alloc |-> ?a1;
                close IntoIter_non_zst_buf::<T, A>(t, v.buf, v.cap, alloc_id, v.ptr, v.end, adv, end_idx, elems);
                close <IntoIter<T, A>>.own(t, IntoIter::<T, A> { buf: v.buf, cap: v.cap, alloc: a1, ptr: v.ptr, end: v.end });
                close IntoIter_full_borrow_content::<T, A>(t, l)();
            } {
                close Ctx();
                close_full_borrow_strong_m(
                    klong,
                    IntoIter_full_borrow_content::<T, A>(t, l),
                    sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len_nz, elems)))
                );
                full_borrow_split_m(klong, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len_nz, elems)));
                full_borrow_split_m(klong, IntoIter_shared_val::<T, A>(l, v), IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len_nz, elems));
                full_borrow_mono(klong, k, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id));
                std::alloc::share_Allocator_full_borrow_content_m(k, t, &(*l).alloc, alloc_id);
                full_borrow_into_frac_m(klong, IntoIter_shared_val::<T, A>(l, v));
                frac_borrow_mono(klong, k, IntoIter_shared_val::<T, A>(l, v));
                full_borrow_into_frac_m(klong, IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len_nz, elems));
                frac_borrow_mono(klong, k, IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len_nz, elems));
            }
        }
        close exists::<IntoIter<T, A>>(v);
        leak exists::<IntoIter<T, A>>(v);
        close exists::<list<T>>(elems);
        leak exists::<list<T>>(elems);
        close IntoIter_share_::<T, A>(k, t, l, len_nz);
        leak IntoIter_share_::<T, A>(k, t, l, len_nz);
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
        array_at_lft(alloc_id.lft, v.ptr.as_ptr(), len, ?elems) &*&
        foreach(elems, own::<T>(t))
    } else {
        IntoIter_non_zst_buf::<T, A>(t, v.buf, v.cap, alloc_id, v.ptr, v.end, ?adv, ?end_idx, ?elems) &*&
        len == end_idx - adv
    };

lem IntoIter_share_val_fbc<T, A>(k: lifetime_t, t: thread_id_t, l: *IntoIter<T, A>, v: IntoIter<T, A>, alloc_id: alloc_id_t, len: usize)
    nonghost_callers_only
    req full_borrow(k, IntoIter_val_fbc::<T, A>(t, l, v, alloc_id, len)) &*& [?q]lifetime_token(k);
    ens [_]IntoIter_share_::<T, A>(k, t, l, len) &*& [q]lifetime_token(k);
{
    let klong = open_full_borrow_strong(k, IntoIter_val_fbc::<T, A>(t, l, v, alloc_id, len), q);
    open IntoIter_val_fbc::<T, A>(t, l, v, alloc_id, len)();
    std::alloc::Allocator_inv();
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
        close IntoIter_share_::<T, A>(k, t, l, len);
        leak IntoIter_share_::<T, A>(k, t, l, len);
    } else {
        open IntoIter_non_zst_buf::<T, A>(t, v.buf, v.cap, alloc_id, v.ptr, v.end, ?adv, ?end_idx, ?elems);
        std::alloc::Layout_inv(Layout::new::<T>());
        mul_mono_l(len, v.cap, std::mem::size_of::<T>());
        close IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len, elems)();
        close sep(IntoIter_shared_val::<T, A>(l, v), IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len, elems))();
        close sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len, elems)))();
        {
            pred Ctx() =
                v.buf.as_ptr() as usize % std::mem::align_of::<T>() == 0 &*&
                pointer_within_limits(v.buf.as_ptr()) == true &*&
                0 <= (v.end as usize) &*& (v.end as usize) <= usize::MAX &*& pointer_within_limits(v.end) == true &*&
                (v.end as pointer) == pointer_ctor((v.ptr.as_ptr() as pointer).provenance, v.end as usize, pointer_metadata_none) &*&
                0 <= adv &*& adv <= end_idx &*& end_idx <= v.cap &*&
                len == end_idx - adv &*&
                v.cap * std::mem::size_of::<T>() <= isize::MAX &*&
                (if v.cap == 0 {
                    true
                } else {
                    Layout::new::<T>().repeat(v.cap) == some(pair(?allocLayout, ?stride)) &*&
                    alloc_block_in(alloc_id, v.buf.as_ptr() as *u8, allocLayout)
                }) &*&
                v.ptr.as_ptr() == v.buf.as_ptr() + adv &*&
                v.end == v.buf.as_ptr() + end_idx &*&
                v.end != 0 &*&
                array_at_lft_(alloc_id.lft, v.buf.as_ptr(), adv, _) &*&
                foreach(elems, own::<T>(t)) &*&
                array_at_lft_(alloc_id.lft, v.buf.as_ptr() + end_idx, v.cap - end_idx, _);
            produce_lem_ptr_chunk full_borrow_convert_strong(
                Ctx,
                sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len, elems))),
                klong,
                IntoIter_val_fbc::<T, A>(t, l, v, alloc_id, len)
            )() {
                open Ctx();
                open sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len, elems)))();
                open sep(IntoIter_shared_val::<T, A>(l, v), IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len, elems))();
                std::alloc::open_Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id);
                open IntoIter_shared_val::<T, A>(l, v)();
                open IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len, elems)();
                close IntoIter_non_zst_buf::<T, A>(t, v.buf, v.cap, alloc_id, v.ptr, v.end, adv, end_idx, elems);
                close IntoIter_val_fbc::<T, A>(t, l, v, alloc_id, len)();
            } {
                close Ctx();
                close_full_borrow_strong(
                    klong,
                    IntoIter_val_fbc::<T, A>(t, l, v, alloc_id, len),
                    sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len, elems)))
                );
                full_borrow_split(klong, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), sep(IntoIter_shared_val::<T, A>(l, v), IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len, elems)));
                full_borrow_split(klong, IntoIter_shared_val::<T, A>(l, v), IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len, elems));
                full_borrow_mono(klong, k, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id));
                std::alloc::share_Allocator_full_borrow_content_(k, t, &(*l).alloc, alloc_id);
                full_borrow_into_frac(klong, IntoIter_shared_val::<T, A>(l, v));
                frac_borrow_mono(klong, k, IntoIter_shared_val::<T, A>(l, v));
                full_borrow_into_frac(klong, IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len, elems));
                frac_borrow_mono(klong, k, IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len, elems));
            }
        }
        close exists::<IntoIter<T, A>>(v);
        leak exists::<IntoIter<T, A>>(v);
        close exists::<list<T>>(elems);
        leak exists::<list<T>>(elems);
        close IntoIter_share_::<T, A>(k, t, l, len);
        leak IntoIter_share_::<T, A>(k, t, l, len);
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
    open IntoIter_share_::<T, A>(k, t0, l, ?len);
    assume(is_Sync(typeid(A)) == true);
    std::alloc::Allocator_sync::<A>(t1);
    close IntoIter_share_::<T, A>(k, t1, l, len);
    leak IntoIter_share_::<T, A>(k, t1, l, len);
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
    open IntoIter_share_::<T, A>(k, t, x, ?len);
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
    close IntoIter_share_::<T, A>(k, t, p, len);
    leak IntoIter_share_::<T, A>(k, t, p, len);
    close IntoIter_share::<T, A>(k, t, p);
    leak IntoIter_share::<T, A>(k, t, p);
}

lem init_ref_IntoIter_share_<T, A>(p: *IntoIter<T, A>)
    nonghost_callers_only
    req ref_init_perm(p, ?x) &*& [_]IntoIter_share_::<T, A>(?k, ?t, x, ?len) &*& [?q]lifetime_token(k);
    ens [q]lifetime_token(k) &*& [_]IntoIter_share_::<T, A>(k, t, p, len) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open IntoIter_share_::<T, A>(k, t, x, len);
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
    close IntoIter_share_::<T, A>(k, t, p, len);
    leak IntoIter_share_::<T, A>(k, t, p, len);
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
    [_]IntoIter_share_::<T, A>(?k, t, p, ?len) &*&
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

fn call_try_fn__VeriFast_wrapper<B, T, R, F: FnMut(B, T) -> R>(f: &mut F, accum: B, item: T) -> R
//@ req thread_token(?t) &*& *f |-> ?f0 &*& <F>.own(t, f0) &*& <B>.own(t, accum) &*& <T>.own(t, item);
//@ ens thread_token(t) &*& *f |-> ?f1 &*& <F>.own(t, f1) &*& <R>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& *f |-> ?f1 &*& <F>.own(t, f1);
//@ assume_correct
{
    f(accum, item)
}

/*@
pred TryRes<Res>(t: thread_id_t, r_typeid: *_, res: Res);
@*/

unsafe fn try_branch__VeriFast_wrapper<B, R: core::ops::Try<Output = B>>(r: R) -> core::ops::ControlFlow<R::Residual, B>
//@ req thread_token(?t) &*& <R>.own(t, r);
/*@
ens thread_token(t) &*&
    match result {
        ControlFlow::Continue(b) => <B>.own(t, b),
        ControlFlow::Break(res) => TryRes(t, typeid(R), res)
    };
@*/
//@ assume_correct
{
    core::ops::Try::branch(r)
}

unsafe fn try_from_residual__VeriFast_wrapper<B, R: core::ops::Try<Output = B>>(res: R::Residual) -> R
//@ req thread_token(?t) &*& TryRes(t, typeid(R), res);
//@ ens thread_token(t) &*& <R>.own(t, result);
//@ assume_correct
{
    core::ops::FromResidual::from_residual(res)
}

fn try_from_output__VeriFast_wrapper<B, R: core::ops::Try<Output = B>>(b: B) -> R
//@ req thread_token(?t) &*& <B>.own(t, b);
//@ ens thread_token(t) &*& <R>.own(t, result);
//@ assume_correct
{
    R::from_output(b)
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

unsafe fn non_null_offset_from_unsigned__VeriFast_wrapper<T>(end: NonNull<T>, ptr: NonNull<T>) -> usize
/*@
req std::mem::size_of::<T>() > 0 &*&
    LiveRange::<T>(ptr.as_ptr(), ?len, ?k, ?q, ?f, ?elems) &*&
    end.as_ptr() == ptr.as_ptr() + len &*&
    0 <= len &*& len * std::mem::size_of::<T>() <= isize::MAX;
@*/
/*@
ens LiveRange::<T>(ptr.as_ptr(), len, k, q, f, elems) &*&
    result == len;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { end.offset_from_unsigned(ptr) }
}

// Verified check that `core::iter::ExactSizeIterator::len`'s default implementation
// (`let (lower, upper) = self.size_hint(); assert_eq!(upper, Some(lower)); lower`)
// computes the exact remaining length `len` exposed in `IntoIter_share_`.
fn verify_exact_size_len_from_size_hint__VeriFast_wrapper<T, A: Allocator>(it: &IntoIter<T, A>) -> usize
//@ req thread_token(?t) &*& [?q]lifetime_token(?k) &*& [_]IntoIter_share_::<T, A>(k, t, it, ?len);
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
    pub fn as_slice(&self) -> &[T] {
        // ignore-tidy-undocumented-unsafe
        unsafe { slice::from_raw_parts(self.ptr.as_ptr(), self.len()) }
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
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        // ignore-tidy-undocumented-unsafe
        unsafe { &mut *self.as_raw_mut_slice() }
    }

    /// Returns a reference to the underlying allocator.
    #[stable(feature = "vec_into_iter_allocator", since = "1.101.0")]
    #[inline]
    pub fn allocator(&self) -> &A {
        &self.alloc
    }

    fn as_raw_mut_slice(&mut self) -> *mut [T] {
        self.ptr.as_ptr().cast_slice(self.len())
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
    pub(super) fn forget_allocation_drop_remaining(&mut self) {
        let remaining = self.as_raw_mut_slice();

        // overwrite the individual fields instead of creating a new
        // struct and then overwriting &mut self.
        // this creates less assembly
        self.cap = 0;
        self.buf = RawVec::new().non_null();
        self.ptr = self.buf;
        self.end = self.buf.as_ptr();

        // Dropping the remaining elements can panic, so this needs to be
        // done only after updating the other fields.
        // ignore-tidy-undocumented-unsafe
        unsafe {
            ptr::drop_in_place(remaining);
        }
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
    //@ req thread_token(?t) &*& t == currentThread &*& <IntoIter<T, A>>.own(t, self);
    //@ ens thread_token(t);
    {
        //@ IntoIter_own_to_raw_buf::<T, A>(t, self);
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
    pub(crate) fn into_vecdeque(self) -> VecDeque<T, A> {
        // Keep our `Drop` impl from dropping the elements and the allocator
        let mut this = ManuallyDrop::new(self);

        let buf = this.buf.as_ptr();
        let initialized = if T::IS_ZST || this.len() == 0 {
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
            0..this.len()
        } else {
            // SAFETY: `this.ptr` and `this.end` are created via offsets of `this.buf`,
            // so they point to the same allocation. We have `this.buf` ≤ `this.ptr` ≤ `this.end`,
            // so this cannot wrap, and will produce a well-formed range that spans exactly
            // the elements of this iterator.
            //
            // Additionally, due to `end ≤ buf + cap`, we have `init.start` ≤ `init.end` ≤ `cap`.
            // Due to the length check above, `init.start < cap`, so the range satisfies the
            // requirements of `from_contiguous_raw_parts_in`.
            unsafe { this.ptr.offset_from_unsigned(this.buf)..this.end.offset_from_unsigned(buf) }
        };

        let cap = this.cap;
        // SAFETY: `this` is forgotten afterwards, so we can move out the allocator.
        let alloc = unsafe { ManuallyDrop::take(&mut this.alloc) };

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

// Loop-invariant predicates for `IntoIter::fold` and `IntoIter::try_fold`.
// Marked `#[inline(always)]` and written with pure intrinsics and `const { ... }`
// blocks rather than method calls (e.g. `NonNull::as_ptr` / `pointer::addr` /
// non-const `mem::size_of`) so Kani's loop-contract lowering evaluates them
// inline as side-effect-free CBMC expressions without emitting nondeterministic
// helper calls (https://github.com/model-checking/kani/issues/4796).
// `self.alloc` is untouched by either loop and is preserved across loop
// contracts (verified with both `TrackAlloc` and non-ZST `StatefulAlloc`).
#[cfg(kani)]
#[inline(always)]
fn kani_into_iter_zst_inv<T>(
    ptr: NonNull<T>,
    buf: NonNull<T>,
    cap: usize,
    end: *const T,
    entry_ptr: NonNull<T>,
    entry_buf: NonNull<T>,
    entry_cap: usize,
    entry_end: *const T,
) -> bool {
    // SAFETY: `NonNull<T>`, `*const T`, and `usize` have identical layout (thin pointer width);
    // these casts are side-effect-free re-interpretations for CBMC's loop-invariant evaluator.
    let (ptr_p, eptr_p, buf_p, ebuf_p, ptr_a, eptr_a, end_a, eend_a): (
        *const T,
        *const T,
        *const T,
        *const T,
        usize,
        usize,
        usize,
        usize,
    ) = unsafe {
        (
            core::intrinsics::transmute_unchecked(ptr),
            core::intrinsics::transmute_unchecked(entry_ptr),
            core::intrinsics::transmute_unchecked(buf),
            core::intrinsics::transmute_unchecked(entry_buf),
            core::intrinsics::transmute_unchecked(ptr),
            core::intrinsics::transmute_unchecked(entry_ptr),
            core::intrinsics::transmute_unchecked(end),
            core::intrinsics::transmute_unchecked(entry_end),
        )
    };
    ptr_p == eptr_p
        && buf_p == ebuf_p
        && cap == entry_cap
        && core::intrinsics::wrapping_sub(end_a, ptr_a)
            <= core::intrinsics::wrapping_sub(eend_a, eptr_a)
}

#[cfg(kani)]
#[inline(always)]
fn kani_into_iter_non_zst_inv<T>(
    ptr: NonNull<T>,
    buf: NonNull<T>,
    cap: usize,
    end: *const T,
    entry_ptr: NonNull<T>,
    entry_buf: NonNull<T>,
    entry_cap: usize,
    entry_end: *const T,
) -> bool {
    // SAFETY: `NonNull<T>`, `*const T`, `*const u8`, and `usize` have identical thin-pointer
    // layout; used to avoid method calls in CBMC loop-contract predicates (kani#4796).
    let (buf_p, ebuf_p, ptr_p, eptr_u8, ptr_a, eptr_a, end_a): (
        *const T,
        *const T,
        *const T,
        *const u8,
        usize,
        usize,
        usize,
    ) = unsafe {
        (
            core::intrinsics::transmute_unchecked(buf),
            core::intrinsics::transmute_unchecked(entry_buf),
            core::intrinsics::transmute_unchecked(ptr),
            core::intrinsics::transmute_unchecked(entry_ptr),
            core::intrinsics::transmute_unchecked(ptr),
            core::intrinsics::transmute_unchecked(entry_ptr),
            core::intrinsics::transmute_unchecked(end),
        )
    };
    let diff = core::intrinsics::wrapping_sub(ptr_a, eptr_a);
    let span = core::intrinsics::wrapping_sub(end_a, eptr_a);
    let sz = const { core::mem::size_of::<T>() };
    let aligned = if const { core::mem::size_of::<T>().is_power_of_two() } {
        (diff & core::intrinsics::wrapping_sub(sz, 1)) == 0
    } else {
        // Exact divisibility `diff % sz == 0` for any non-power-of-two `sz > 0` without a
        // 64-bit integer division circuit: write `sz = odd * 2^tz` and compute the modular
        // multiplicative inverse `odd_inv` (`odd * odd_inv == 1 mod 2^BITS`) at const time.
        // Then `sz | diff` iff `2^tz | diff` and `(diff >> tz) * odd_inv <= usize::MAX / sz`.
        let (tz, odd_inv, max_q) = const {
            let s = core::mem::size_of::<T>();
            if s == 0 {
                (0u32, 1usize, 0usize)
            } else {
                let tz = s.trailing_zeros();
                let odd = s >> tz;
                let mut inv: usize = 1;
                let mut i = 0;
                while i < 6 {
                    inv = inv.wrapping_mul(2usize.wrapping_sub(odd.wrapping_mul(inv)));
                    i += 1;
                }
                assert!(odd.wrapping_mul(inv) == 1);
                (tz, inv, usize::MAX / s)
            }
        };
        let low_mask = core::intrinsics::wrapping_sub(1usize << tz, 1);
        (diff & low_mask) == 0 && core::intrinsics::wrapping_mul(diff >> tz, odd_inv) <= max_q
    };
    // SAFETY: `arith_offset` is wrapping (non-UB) pointer arithmetic; short-circuiting after
    // `diff <= span && aligned` additionally guarantees `diff` stays within `[entry_ptr, end]`.
    buf_p == ebuf_p
        && cap == entry_cap
        && end == entry_end
        && diff <= span
        && aligned
        && ptr_p == unsafe { core::intrinsics::arith_offset(eptr_u8, diff as isize) as *const T }
}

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
    //@ req thread_token(?t) &*& [_]IntoIter_share_::<T, A>(?k, t, self, ?len) &*& [?q]lifetime_token(k);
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
        //@ assert lifetime_token(?flft);
        //@ open IntoIter_share_::<T, A>(k, t, self, len);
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
            //@ assert [_]exists::<list<T>>(?elems);
            //@ open_frac_borrow(k, IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len, elems), q/2);
            //@ open [?fr]IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len, elems)();
            //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
            //@ let q_alloc = lifetime_token_trade(flft, 1/2, alloc_id.lft);
            //@ close LiveRange::<T>(v.ptr.as_ptr(), len, alloc_id.lft, q_alloc, fr, elems);
            let d = unsafe { non_null_offset_from_unsigned__VeriFast_wrapper(end_nn, self.ptr) };
            //@ open LiveRange::<T>(v.ptr.as_ptr(), len, alloc_id.lft, q_alloc, fr, elems);
            //@ lifetime_token_trade_back(q_alloc, alloc_id.lft);
            //@ close [fr]IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len, elems)();
            //@ close_frac_borrow(fr, IntoIter_shared_range::<T>(alloc_id.lft, v.ptr.as_ptr(), len, elems));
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
            #[loop_invariant(kani_into_iter_zst_inv(
                self.ptr,
                self.buf,
                self.cap,
                self.end,
                on_entry(self.ptr),
                on_entry(self.buf),
                on_entry(self.cap),
                on_entry(self.end),
            ))]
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
            #[loop_invariant(kani_into_iter_non_zst_inv(
                self.ptr,
                self.buf,
                self.cap,
                self.end,
                on_entry(self.ptr),
                on_entry(self.buf),
                on_entry(self.cap),
                on_entry(self.end),
            ))]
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
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <IntoIter<T, A>>.own(t, self0) &*& <B>.own(t, accum) &*& <F>.own(t, f);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <IntoIter<T, A>>.own(t, self1) &*& <R>.own(t, result);
    {
        //@ assert lifetime_token(?flft);
        if T::IS_ZST {
            #[loop_invariant(kani_into_iter_zst_inv(
                self.ptr,
                self.buf,
                self.cap,
                self.end,
                on_entry(self.ptr),
                on_entry(self.buf),
                on_entry(self.cap),
                on_entry(self.end),
            ))]
            while {
                /*@ inv thread_token(t) &*& lifetime_token(flft) &*&
                    *self |-> ?cur_it &*& <IntoIter<T, A>>.own(t, cur_it) &*&
                    <B>.own(t, accum) &*&
                    *(&f) |-> ?cur_f &*& <F>.own(t, cur_f); @*/
                //@ open_points_to(self);
                let ptr_raw = self.ptr.as_ptr();
                let end_mut = const_ptr_cast_mut__VeriFast_wrapper(self.end);
                let cont = ptr_raw != end_mut;
                //@ close_points_to(self);
                cont
            } {
                //@ open_points_to(self);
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
                //@ close_points_to(self);
                //@ close <IntoIter<T, A>>.own(t, *self);
                let step = call_try_fn__VeriFast_wrapper(&mut f, accum, tmp);
                accum = match unsafe { try_branch__VeriFast_wrapper::<B, R>(step) } {
                    core::ops::ControlFlow::Continue(v) => v,
                    core::ops::ControlFlow::Break(res) => return unsafe { try_from_residual__VeriFast_wrapper::<B, R>(res) },
                };
            }
        } else {
            // SAFETY: `self.end` can only be null if `T` is a ZST.
            #[loop_invariant(kani_into_iter_non_zst_inv(
                self.ptr,
                self.buf,
                self.cap,
                self.end,
                on_entry(self.ptr),
                on_entry(self.buf),
                on_entry(self.cap),
                on_entry(self.end),
            ))]
            while {
                /*@ inv thread_token(t) &*& lifetime_token(flft) &*&
                    *self |-> ?cur_it &*& <IntoIter<T, A>>.own(t, cur_it) &*&
                    <B>.own(t, accum) &*&
                    *(&f) |-> ?cur_f &*& <F>.own(t, cur_f); @*/
                //@ open_points_to(self);
                //@ open <IntoIter<T, A>>.own(t, cur_it);
                //@ assert Allocator(t, cur_it.alloc, ?alloc_id_c);
                //@ open IntoIter_non_zst_buf::<T, A>(t, cur_it.buf, cur_it.cap, alloc_id_c, cur_it.ptr, cur_it.end, ?adv_c, ?end_idx_c, ?elems_c);
                //@ let ptr_r = precreate_ref(&(*self).ptr);
                //@ std::ptr::init_ref_NonNull(ptr_r, 1/2);
                //@ let end_r = precreate_ref(&(*self).end);
                //@ init_ref_readonly(end_r, 1/2);
                let is_ne = unsafe { ptr_ne_end__VeriFast_wrapper(&self.ptr, &self.end) };
                //@ std::ptr::end_ref_NonNull(ptr_r);
                //@ end_ref_readonly(end_r);
                //@ close IntoIter_non_zst_buf::<T, A>(t, cur_it.buf, cur_it.cap, alloc_id_c, cur_it.ptr, cur_it.end, adv_c, end_idx_c, elems_c);
                //@ close_points_to(self);
                //@ close <IntoIter<T, A>>.own(t, *self);
                is_ne
            } {
                //@ open_points_to(self);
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
                close IntoIter_non_zst_buf::<T, A>(t, cur_it.buf, cur_it.cap, alloc_id, (*self).ptr, cur_it.end, adv + 1, end_idx, elems_rest);
                close_points_to(self);
                close <IntoIter<T, A>>.own(t, *self);
                } @*/
                let step = call_try_fn__VeriFast_wrapper(&mut f, accum, tmp);
                accum = match unsafe { try_branch__VeriFast_wrapper::<B, R>(step) } {
                    core::ops::ControlFlow::Continue(v) => v,
                    core::ops::ControlFlow::Break(res) => return unsafe { try_from_residual__VeriFast_wrapper::<B, R>(res) },
                };
            }
        }
        try_from_output__VeriFast_wrapper::<B, R>(accum)
    }
    #[requires(i < self.len())]
    #[cfg_attr(kani, kani::modifies(self))]
    unsafe fn __iterator_get_unchecked(&mut self, i: usize) -> Self::Item
    where
        Self: TrustedRandomAccessNoCoerce,
    {
        // SAFETY: the caller must guarantee that `i` is in bounds of the
        // `Vec<T>`, so `i` cannot overflow an `isize`, and the `self.ptr.add(i)`
        // is guaranteed to pointer to an element of the `Vec<T>` and
        // thus guaranteed to be valid to dereference.
        //
        // Also note the implementation of `Self: TrustedRandomAccess` requires
        // that `T: Copy` so reading elements from the buffer doesn't invalidate
        // them for `Drop`.
        unsafe { self.ptr.add(i).read() }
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
    //@ req thread_token(?t) &*& [_]IntoIter_share_::<T, A>(?k, t, self, ?len) &*& [?q]lifetime_token(k);
    //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& result == (len == 0);
    /*@
    safety_proof {
        open <IntoIter<T, A>>.share(?k, _t, self);
        call();
    }
    @*/
    {
        //@ open IntoIter_share_::<T, A>(k, t, self, len);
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
            ptr::drop_in_place(guard.0.as_raw_mut_slice());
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
