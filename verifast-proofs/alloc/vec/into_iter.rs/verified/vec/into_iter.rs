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

macro non_null {
    (mut $place:expr, $t:ident) => {{
        #![allow(unused_unsafe)] // we're sometimes used within an unsafe block
        // ignore-tidy-undocumented-unsafe
        unsafe { &mut *((&raw mut $place) as *mut NonNull<$t>) }
    }},
    ($place:expr, $t:ident) => {{
        #![allow(unused_unsafe)] // we're sometimes used within an unsafe block
        // ignore-tidy-undocumented-unsafe
        unsafe { *((&raw const $place) as *const NonNull<$t>) }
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

// The representation invariant: `p` is the field `ptr`, `e` the field `end`, and `n` elements remain. If T is zero-sized,
// `end` is `ptr` moved by `n` bytes, with wrapping; otherwise it points one past the last element.
fix into_iter_inv<T>(p: *T, e: *T, n: usize) -> bool {
    0 <= n && n <= usize::MAX && slice_ptr_valid::<T>(p, n) && pointer_within_limits(p) && pointer_within_limits(p + n) &&
    if std::mem::size_of::<T>() == 0 { 0 <= e as usize && e as usize <= usize::MAX && p as usize <= usize::MAX && std::num::wrapping_sub_usize(e as usize, p as usize) == n } else { e == p + n }
}

lem into_iter_inv_facts<T>(p: *T, e: *T, n: usize)
    req into_iter_inv::<T>(p, e, n) == true;
    ens 0 <= std::mem::size_of::<T>() &*& 0 <= n &*& n <= usize::MAX &*& 0 <= n * std::mem::size_of::<T>() &*& n * std::mem::size_of::<T>() <= isize::MAX &*&
        p as usize != 0 &*& p as usize % std::mem::align_of::<T>() == 0 &*& pointer_within_limits(p) == true &*& pointer_within_limits(p + n) == true &*&
        (std::mem::size_of::<T>() == 0 || e == p + n && e as usize != 0);
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    mul_mono_l(0, n, std::mem::size_of::<T>());
}

// The number of remaining elements as a function of the fields `ptr` and `end`.
fix into_iter_len<T>(p: *T, e: *T) -> usize {
    if std::mem::size_of::<T>() == 0 { std::num::wrapping_sub_usize(e as usize, p as usize) } else { (e as usize - p as usize) / std::mem::size_of::<T>() }
}

lem into_iter_len_eq<T>(p: *T, e: *T, n: usize)
    req into_iter_inv::<T>(p, e, n) == true;
    ens into_iter_len::<T>(p, e) == n;
{
    into_iter_inv_facts::<T>(p, e, n);
    let s = std::mem::size_of::<T>();
    if s != 0 {
        assert n * s == s * n;
        div_rem_nonneg_unique(n * s, s, n, 0);
    }
}

// A zero-sized T: `ptr` and `end` at different addresses means at least one element.
lem into_iter_zst_nonempty<T>(p: *T, e: *T, n: usize)
    req into_iter_inv::<T>(p, e, n) == true &*& std::mem::size_of::<T>() == 0 &*& p as usize != e as usize;
    ens n != 0;
{}

// One element further is still aligned: the size of T is a multiple of its alignment.
lem ptr_add_one_aligned<T>(p: *T)
    req p as usize % std::mem::align_of::<T>() == 0 &*& 0 <= p as usize &*& 0 <= std::mem::size_of::<T>();
    ens (p + 1) as usize % std::mem::align_of::<T>() == 0;
{
    let a = std::mem::align_of::<T>();
    let s = std::mem::size_of::<T>();
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    size_align::<T>();
    div_rem_nonneg(p as usize, a);
    div_rem_nonneg(s, a);
    div_rem_nonneg_unique((p as usize) + s, a, (p as usize) / a + s / a, 0);
}

lem foreach_take_drop<t>(xs: list<t>, k: i32)
    req foreach(xs, ?p) &*& 0 <= k;
    ens foreach(take(k, xs), p) &*& foreach(drop(k, xs), p);
{
    open foreach(xs, p);
    match xs {
        nil => { close foreach(nil, p); close foreach(nil, p); }
        cons(x, xs0) => {
            if k == 0 {
                close foreach(nil, p);
                close foreach(xs, p);
            } else {
                foreach_take_drop(xs0, k - 1);
                close foreach(take(k, xs), p);
            }
        }
    }
}

// The remaining elements, each owned.
pred into_iter_elems<T>(t: thread_id_t, p: *T, n: usize) = array::<T>(p, n, ?vs) &*& foreach(vs, own::<T>(t));

// Owned elements at a type are owned elements at a supertype.
lem array_own_upcast<T0, T1>(t: thread_id_t, p: *T0)
    req array::<T0>(p, ?n, ?vs) &*& foreach(vs, own::<T0>(t)) &*& type_interp::<T0>() &*& type_interp::<T1>() &*& is_subtype_of::<T0, T1>() == true;
    ens array::<T1>(p as *T1, n, ?vs1) &*& foreach(vs1, own::<T1>(t)) &*& type_interp::<T0>() &*& type_interp::<T1>();
{
    open array::<T0>(p, n, vs);
    subtype_layout::<T0, T1>();
    open foreach(vs, own::<T0>(t));
    if n == 0 {
        close array::<T1>(p as *T1, 0, nil);
        close foreach(nil, own::<T1>(t));
    } else {
        assert *p |-> ?v;
        open own::<T0>(t)(v);
        own_mono::<T0, T1>(t, v);
        close own::<T1>(t)(upcast::<T0, T1>(v));
        points_to_upcast::<T0, T1>(p);
        array_own_upcast::<T0, T1>(t, p + 1);
        assert array::<T1>(_, _, ?vs1);
        close array::<T1>(p as *T1, n, cons(upcast::<T0, T1>(v), vs1));
        close foreach(cons(upcast::<T0, T1>(v), vs1), own::<T1>(t));
    }
}

lem into_iter_elems_upcast<T0, T1>(p: *T0)
    req type_interp::<T0>() &*& type_interp::<T1>() &*& is_subtype_of::<T0, T1>() == true &*& into_iter_elems::<T0>(?t, p, ?n);
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& into_iter_elems::<T1>(t, p as *T1, n);
{
    open into_iter_elems::<T0>(t, p, n);
    array_own_upcast::<T0, T1>(t, p);
    close into_iter_elems::<T1>(t, p as *T1, n);
}

// Owned elements sent to another thread.
lem into_iter_elems_send<T>(t0: thread_id_t, t1: thread_id_t)
    req foreach(?vs, own::<T>(t0)) &*& type_interp::<T>() &*& is_Send(typeid(T)) == true;
    ens foreach(vs, own::<T>(t1)) &*& type_interp::<T>();
{
    open foreach(vs, own::<T>(t0));
    match vs {
        nil => {}
        cons(v, vs0) => {
            open own::<T>(t0)(v);
            Send::send::<T>(t0, t1, v);
            close own::<T>(t1)(v);
            into_iter_elems_send::<T>(t0, t1);
        }
    }
    close foreach(vs, own::<T>(t1));
}

pred<T, A> <IntoIter<T, A>>.own(t, it) =
    into_iter_elems::<T>(t, it.ptr.as_ptr(), ?n) &*& into_iter_inv::<T>(it.ptr.as_ptr(), it.end, n) == true;

lem IntoIter_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& IntoIter_own::<T0, A0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& IntoIter_own::<T1, A1>(t, IntoIter::<T1, A1> { buf: upcast(v.buf), cap: upcast(v.cap), alloc: upcast(v.alloc), ptr: upcast(v.ptr), end: v.end as *_ });
{
    open IntoIter_own::<T0, A0>(t, v);
    assert into_iter_elems::<T0>(t, _, ?n);
    subtype_layout::<T0, T1>();
    std::ptr::NonNull_upcast::<T0, T1>(v.ptr);
    into_iter_elems_upcast::<T0, T1>(v.ptr.as_ptr());
    let v1 = IntoIter::<T1, A1> { buf: upcast(v.buf), cap: upcast(v.cap), alloc: upcast(v.alloc), ptr: upcast(v.ptr), end: v.end as *_ };
    close IntoIter_own::<T1, A1>(t, v1);
}

lem IntoIter_send<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Send(typeid(T)) == true &*& is_Send(typeid(A)) == true &*& IntoIter_own::<T, A>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<A>() &*& IntoIter_own::<T, A>(t1, v);
{
    open IntoIter_own::<T, A>(t0, v);
    open into_iter_elems::<T>(t0, ?p, ?n);
    into_iter_elems_send::<T>(t0, t1);
    close into_iter_elems::<T>(t1, p, n);
    close IntoIter_own::<T, A>(t1, v);
}

// A shared IntoIter: read access to its fields, which satisfy the invariant, and a share of each remaining element (for as_slice).
pred<T, A> <IntoIter<T, A>>.share(k, t, l) =
    [_]exists::<IntoIter<T, A>>(?it) &*& [_]frac_borrow(k, mk_points_to(l, it)) &*& [_]exists::<usize>(?n) &*& into_iter_inv::<T>(it.ptr.as_ptr(), it.end, n) == true &*&
    [_]array_share::<T>(k, t, it.ptr.as_ptr(), n);

lem IntoIter_array_share_mono<T>(k: lifetime_t, k1: lifetime_t, l: *T)
    req [_]array_share(k, ?t, l, ?length) &*& type_interp::<T>() &*& lifetime_inclusion(k1, k) == true;
    ens type_interp::<T>() &*& [_]array_share(k1, t, l, length);
{
    open array_share(k, t, l, length);
    if length != 0 {
        share_mono(k, k1, t, l);
        IntoIter_array_share_mono(k, k1, l + 1);
    }
    close array_share(k1, t, l, length);
    leak array_share(k1, t, l, length);
}

lem IntoIter_array_sync<T>(t1: thread_id_t, l: *T)
    req [_]array_share::<T>(?k, ?t, l, ?length) &*& type_interp::<T>() &*& is_Sync(typeid(T)) == true;
    ens type_interp::<T>() &*& [_]array_share(k, t1, l, length);
{
    open array_share(k, t, l, length);
    if length != 0 {
        Sync::sync::<T>(k, t, t1, l);
        IntoIter_array_sync(t1, l + 1);
    }
    close array_share(k, t1, l, length);
    leak array_share(k, t1, l, length);
}

lem IntoIter_array_share_upcast<T0, T1>(k: lifetime_t, t: thread_id_t, l: *T0)
    req [_]array_share::<T0>(k, t, l, ?length) &*& type_interp::<T0>() &*& type_interp::<T1>() &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& [_]array_share::<T1>(k, t, l as *T1, length);
{
    open array_share::<T0>(k, t, l, length);
    subtype_layout::<T0, T1>();
    if length != 0 {
        share_subtype::<T0, T1>(k, t, l);
        IntoIter_array_share_upcast::<T0, T1>(k, t, l + 1);
    }
    close array_share::<T1>(k, t, l as *T1, length);
    leak array_share::<T1>(k, t, l as *T1, length);
}

pred_ctor into_iter_elems_fbc<T>(t: thread_id_t, p: *T, n: usize)() = into_iter_elems::<T>(t, p, n);

// A full borrow of the elements gives a share of each, as for Vec (array_at_lft_share_full), for elements that are not at a lifetime.
lem into_iter_elems_share_full_m<T>(k: lifetime_t, t: thread_id_t, p: *T, length: usize)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, into_iter_elems_fbc::<T>(t, p, length)) &*& 0 <= length;
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]array_share(k, t, p, length);
{
    let n = length;
    let p1 = p;
    while true
        req type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& full_borrow(k, into_iter_elems_fbc::<T>(t, p1, n)) &*& 0 <= n;
        ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]array_share(k, t, old_p1, old_n);
        decreases n;
    {
        if n == 0 {
            leak full_borrow(_, _);
            close array_share(k, t, p1, n);
            leak array_share(k, t, p1, n);
            break;
        }
        let klong = open_full_borrow_strong_m(k, into_iter_elems_fbc::<T>(t, p1, n), q);
        open into_iter_elems_fbc::<T>(t, p1, n)();
        open into_iter_elems::<T>(t, p1, n);
        open array::<T>(p1, n, ?vs);
        open foreach(vs, own::<T>(t));
        assert *p1 |-> ?v;
        open own::<T>(t)(v);
        close_full_borrow_content::<T>(t, p1);
        close into_iter_elems::<T>(t, p1 + 1, n - 1);
        close into_iter_elems_fbc::<T>(t, p1 + 1, n - 1)();
        close sep(<T>.full_borrow_content(t, p1), into_iter_elems_fbc::<T>(t, p1 + 1, n - 1))();
        produce_lem_ptr_chunk full_borrow_convert_strong(True, sep(<T>.full_borrow_content(t, p1), into_iter_elems_fbc::<T>(t, p1 + 1, n - 1)), klong, into_iter_elems_fbc::<T>(t, p1, n))() {
            open sep(<T>.full_borrow_content(t, p1), into_iter_elems_fbc::<T>(t, p1 + 1, n - 1))();
            open_full_borrow_content::<T>(t, p1);
            open into_iter_elems_fbc::<T>(t, p1 + 1, n - 1)();
            open into_iter_elems::<T>(t, p1 + 1, n - 1);
            assert *p1 |-> ?v1 &*& array::<T>(p1 + 1, n - 1, ?vs1);
            close own::<T>(t)(v1);
            close foreach(cons(v1, vs1), own::<T>(t));
            close array::<T>(p1, n, cons(v1, vs1));
            close into_iter_elems::<T>(t, p1, n);
            close into_iter_elems_fbc::<T>(t, p1, n)();
        } {
            close_full_borrow_strong_m(klong, into_iter_elems_fbc::<T>(t, p1, n), sep(<T>.full_borrow_content(t, p1), into_iter_elems_fbc::<T>(t, p1 + 1, n - 1)));
            full_borrow_mono(klong, k, sep(<T>.full_borrow_content(t, p1), into_iter_elems_fbc::<T>(t, p1 + 1, n - 1)));
        }
        full_borrow_split_m(k, <T>.full_borrow_content(t, p1), into_iter_elems_fbc::<T>(t, p1 + 1, n - 1));
        p1 = p1 + 1;
        n = n - 1;
        recursive_call();
        share_full_borrow_m::<T>(k, t, old_p1);
        close array_share(k, t, old_p1, old_n);
        leak array_share(k, t, old_p1, old_n);
    }
}

// The same, for a function body (without the atomic mask).
lem into_iter_elems_share_full<T>(k: lifetime_t, t: thread_id_t, p: *T, length: usize)
    nonghost_callers_only
    req type_interp::<T>() &*& [?q]lifetime_token(k) &*& full_borrow(k, into_iter_elems_fbc::<T>(t, p, length)) &*& 0 <= length;
    ens type_interp::<T>() &*& [q]lifetime_token(k) &*& [_]array_share(k, t, p, length);
{
    let n = length;
    let p1 = p;
    while true
        req type_interp::<T>() &*& [q]lifetime_token(k) &*& full_borrow(k, into_iter_elems_fbc::<T>(t, p1, n)) &*& 0 <= n;
        ens type_interp::<T>() &*& [q]lifetime_token(k) &*& [_]array_share(k, t, old_p1, old_n);
        decreases n;
    {
        if n == 0 {
            leak full_borrow(_, _);
            close array_share(k, t, p1, n);
            leak array_share(k, t, p1, n);
            break;
        }
        let klong = open_full_borrow_strong(k, into_iter_elems_fbc::<T>(t, p1, n), q);
        open into_iter_elems_fbc::<T>(t, p1, n)();
        open into_iter_elems::<T>(t, p1, n);
        open array::<T>(p1, n, ?vs);
        open foreach(vs, own::<T>(t));
        assert *p1 |-> ?v;
        open own::<T>(t)(v);
        close_full_borrow_content::<T>(t, p1);
        close into_iter_elems::<T>(t, p1 + 1, n - 1);
        close into_iter_elems_fbc::<T>(t, p1 + 1, n - 1)();
        close sep(<T>.full_borrow_content(t, p1), into_iter_elems_fbc::<T>(t, p1 + 1, n - 1))();
        produce_lem_ptr_chunk full_borrow_convert_strong(True, sep(<T>.full_borrow_content(t, p1), into_iter_elems_fbc::<T>(t, p1 + 1, n - 1)), klong, into_iter_elems_fbc::<T>(t, p1, n))() {
            open sep(<T>.full_borrow_content(t, p1), into_iter_elems_fbc::<T>(t, p1 + 1, n - 1))();
            open_full_borrow_content::<T>(t, p1);
            open into_iter_elems_fbc::<T>(t, p1 + 1, n - 1)();
            open into_iter_elems::<T>(t, p1 + 1, n - 1);
            assert *p1 |-> ?v1 &*& array::<T>(p1 + 1, n - 1, ?vs1);
            close own::<T>(t)(v1);
            close foreach(cons(v1, vs1), own::<T>(t));
            close array::<T>(p1, n, cons(v1, vs1));
            close into_iter_elems::<T>(t, p1, n);
            close into_iter_elems_fbc::<T>(t, p1, n)();
        } {
            close_full_borrow_strong(klong, into_iter_elems_fbc::<T>(t, p1, n), sep(<T>.full_borrow_content(t, p1), into_iter_elems_fbc::<T>(t, p1 + 1, n - 1)));
            full_borrow_mono(klong, k, sep(<T>.full_borrow_content(t, p1), into_iter_elems_fbc::<T>(t, p1 + 1, n - 1)));
        }
        full_borrow_split(k, <T>.full_borrow_content(t, p1), into_iter_elems_fbc::<T>(t, p1 + 1, n - 1));
        p1 = p1 + 1;
        n = n - 1;
        recursive_call();
        share_full_borrow::<T>(k, t, old_p1);
        close array_share(k, t, old_p1, old_n);
        leak array_share(k, t, old_p1, old_n);
    }
}

lem IntoIter_share_mono<T, A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *IntoIter<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& lifetime_inclusion(k1, k) == true &*& [_]IntoIter_share::<T, A>(k, t, l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]IntoIter_share::<T, A>(k1, t, l);
{
    open IntoIter_share::<T, A>(k, t, l);
    assert [_]exists::<IntoIter<T, A>>(?it);
    frac_borrow_mono(k, k1, mk_points_to(l, it));
    IntoIter_array_share_mono::<T>(k, k1, it.ptr.as_ptr());
    close IntoIter_share::<T, A>(k1, t, l);
    leak IntoIter_share::<T, A>(k1, t, l);
}

lem IntoIter_share_full<T, A>(k: lifetime_t, t: thread_id_t, l: *IntoIter<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*& full_borrow(k, IntoIter_full_borrow_content::<T, A>(t, l)) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*& [_]IntoIter_share::<T, A>(k, t, l) &*& [q]lifetime_token(k);
{
    open_full_borrow_strong_m_(k, IntoIter_full_borrow_content::<T, A>(t, l));
    open IntoIter_full_borrow_content::<T, A>(t, l)();
    assert *l |-> ?it;
    open IntoIter_own::<T, A>(t, it);
    assert into_iter_elems::<T>(t, _, ?n);
    close mk_points_to::<IntoIter<T, A>>(l, it)();
    close into_iter_elems_fbc::<T>(t, it.ptr.as_ptr(), n)();
    close sep(mk_points_to(l, it), into_iter_elems_fbc::<T>(t, it.ptr.as_ptr(), n))();
    {
        pred Ctx() = into_iter_inv::<T>(it.ptr.as_ptr(), it.end, n) == true;
        close Ctx();
        produce_lem_ptr_chunk restore_full_borrow_(Ctx, sep(mk_points_to(l, it), into_iter_elems_fbc::<T>(t, it.ptr.as_ptr(), n)), IntoIter_full_borrow_content::<T, A>(t, l))() {
            open Ctx();
            open sep(mk_points_to(l, it), into_iter_elems_fbc::<T>(t, it.ptr.as_ptr(), n))();
            open mk_points_to::<IntoIter<T, A>>(l, it)();
            open into_iter_elems_fbc::<T>(t, it.ptr.as_ptr(), n)();
            close IntoIter_own::<T, A>(t, it);
            open_points_to(l);
            close IntoIter_full_borrow_content::<T, A>(t, l)();
        } {
            close_full_borrow_strong_m_();
        }
    }
    full_borrow_split_m(k, mk_points_to(l, it), into_iter_elems_fbc::<T>(t, it.ptr.as_ptr(), n));
    full_borrow_into_frac_m(k, mk_points_to(l, it));
    into_iter_elems_share_full_m::<T>(k, t, it.ptr.as_ptr(), n);
    close exists::<usize>(n);
    leak exists::<usize>(n);
    close exists::<IntoIter<T, A>>(it);
    leak exists::<IntoIter<T, A>>(it);
    close IntoIter_share::<T, A>(k, t, l);
    leak IntoIter_share::<T, A>(k, t, l);
}

lem IntoIter_sync<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Sync(typeid(T)) == true &*& is_Sync(typeid(A)) == true &*& [_]IntoIter_share::<T, A>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]IntoIter_share::<T, A>(k, t1, l);
{
    open IntoIter_share::<T, A>(k, t0, l);
    assert [_]exists::<IntoIter<T, A>>(?it);
    IntoIter_array_sync::<T>(t1, it.ptr.as_ptr());
    close IntoIter_share::<T, A>(k, t1, l);
    leak IntoIter_share::<T, A>(k, t1, l);
}

lem init_ref_IntoIter<T, A>(p: *IntoIter<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]IntoIter_share::<T, A>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]IntoIter_share::<T, A>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open IntoIter_share::<T, A>(k, t, x);
    assert [_]exists::<IntoIter<T, A>>(?it);
    open_frac_borrow_for_init_ref_lemma(mk_points_to(x, it), q);
    open [?fr]mk_points_to::<IntoIter<T, A>>(x, it)();
    init_ref_readonly(p, 1/2);
    close [fr/2]mk_points_to::<IntoIter<T, A>>(p, it)();
    {
        pred Ctx() = ref_readonly_end_token(p, x, fr/2) &*& [fr/2](*x |-> it);
        close Ctx();
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<IntoIter<T, A>>(Ctx, fr, mk_points_to(p, it), p, mk_points_to(x, it))() {
            open Ctx();
            open [fr/2]mk_points_to::<IntoIter<T, A>>(p, it)();
            end_ref_readonly(p);
            close [fr]mk_points_to::<IntoIter<T, A>>(x, it)();
        } {
            close_frac_borrow_for_init_ref_lemma::<IntoIter<T, A>>();
        }
    }
    close IntoIter_share::<T, A>(k, t, p);
    leak IntoIter_share::<T, A>(k, t, p);
}

// `&IntoIter` is covariant as IntoIter is.
lem IntoIter_share_upcast<T0, T1, A0, A1>(k: lifetime_t, t: thread_id_t, l: *IntoIter<T0, A0>)
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& [_]IntoIter_share::<T0, A0>(k, t, l) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true &*& is_subtype_of::<IntoIter<T0, A0>, IntoIter<T1, A1>>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& [_]IntoIter_share::<T1, A1>(k, t, l as *IntoIter<T1, A1>);
{
    open IntoIter_share::<T0, A0>(k, t, l);
    assert [_]exists::<IntoIter<T0, A0>>(?v);
    let l1 = l as *IntoIter<T1, A1>;
    let v1 = upcast::<IntoIter<T0, A0>, IntoIter<T1, A1>>(v);
    produce_lem_ptr_chunk implies_frac(mk_points_to(l, v), mk_points_to(l1, v1))() {
        open [?f]mk_points_to::<IntoIter<T0, A0>>(l, v)();
        points_to_upcast::<IntoIter<T0, A0>, IntoIter<T1, A1>>(l);
        close [f]mk_points_to::<IntoIter<T1, A1>>(l1, v1)();
    } {
        produce_lem_ptr_chunk implies_frac(mk_points_to(l1, v1), mk_points_to(l, v))() {
            open [?f]mk_points_to::<IntoIter<T1, A1>>(l1, v1)();
            points_to_downcast::<IntoIter<T0, A0>, IntoIter<T1, A1>>(l, v);
            close [f]mk_points_to::<IntoIter<T0, A0>>(l, v)();
        } {
            frac_borrow_implies(k, mk_points_to(l, v), mk_points_to(l1, v1));
        }
    }
    IntoIter_upcast::<T0, T1, A0, A1>(v);
    std::ptr::NonNull_upcast::<T0, T1>(v.ptr);
    subtype_layout::<T0, T1>();
    IntoIter_array_share_upcast::<T0, T1>(k, t, v.ptr.as_ptr());
    close exists::<IntoIter<T1, A1>>(v1);
    leak exists::<IntoIter<T1, A1>>(v1);
    close IntoIter_share::<T1, A1>(k, t, l1);
    leak IntoIter_share::<T1, A1>(k, t, l1);
}

// k elements further is still aligned, one element at a time (ptr_add_one_aligned). `xs` only gives the induction on k
// (lemmas may only recurse on an inductive value).
lem ptr_add_aligned<T, t>(p: *T, xs: list<t>)
    req p as usize % std::mem::align_of::<T>() == 0 &*& 0 <= p as usize &*& 0 <= std::mem::size_of::<T>();
    ens (p + length(xs)) as usize % std::mem::align_of::<T>() == 0;
{
    match xs {
        nil => {}
        cons(x0, xs0) => {
            ptr_add_aligned::<T, t>(p, xs0);
            let k0 = length(xs0);
            mul_mono_l(0, k0, std::mem::size_of::<T>());
            ptr_add_one_aligned::<T>(p + k0);
            assert (p + k0 + 1) as usize == (p + length(xs)) as usize;
        }
    }
}

// The invariant after the first s of the m elements (`vs`) are taken out, if T has a size: `ptr` moves s elements.
lem into_iter_inv_skip_front<T>(p: *T, e: *T, m: usize, s: usize, vs: list<T>)
    req into_iter_inv::<T>(p, e, m) == true &*& 0 <= s &*& s <= m &*& length(vs) == m &*& std::mem::size_of::<T>() != 0 &*& pointer_within_limits(p + s) == true;
    ens into_iter_inv::<T>(p + s, e, m - s) == true;
{
    into_iter_inv_facts::<T>(p, e, m);
    ptr_add_aligned::<T, T>(p, take(s, vs));
    mul_mono_l(0, s, std::mem::size_of::<T>());
    mul_mono_l(m - s, m, std::mem::size_of::<T>());
}

// The invariant after the last s of the m elements are taken out, if T has a size: `end` moves back s elements.
lem into_iter_inv_skip_back<T>(p: *T, e: *T, m: usize, s: usize)
    req into_iter_inv::<T>(p, e, m) == true &*& 0 <= s &*& s <= m &*& std::mem::size_of::<T>() != 0;
    ens into_iter_inv::<T>(p, e - s, m - s) == true &*& e - s == p + (m - s);
{
    into_iter_inv_facts::<T>(p, e, m);
    mul_mono_l(m - s, m, std::mem::size_of::<T>());
    mul_mono_l(0, m - s, std::mem::size_of::<T>());
}

// Zero-sized values in memory can be moved to any other aligned, non-null address: they have no bytes (to_u8s_, from_u8s_).
// An array of std::mem::MaybeUninit<T> is, at type T, places that hold what the MaybeUninits hold (open_MaybeUninit for each element).
lem mu_array_open<T>(p: *std::mem::MaybeUninit<T>)
    req array::<std::mem::MaybeUninit<T>>(p, ?n, ?ms);
    ens array_::<T>(p as *T, n, map(std::mem::MaybeUninit::inner, ms));
{
    open array::<std::mem::MaybeUninit<T>>(p, n, ms);
    if n == 0 {
        close array_::<T>(p as *T, 0, nil);
    } else {
        std::mem::open_MaybeUninit(p);
        mu_array_open::<T>(p + 1);
        close array_::<T>(p as *T, n, map(std::mem::MaybeUninit::inner, ms));
    }
}

// The elements written back as std::mem::MaybeUninit<T>: each holds its value, and those values are the elements.
lem mu_init_values<T>(vs: list<T>)
    req true;
    ens forall(map(std::mem::MaybeUninit::new_maybe_uninit, map(some, vs)), std::mem::MaybeUninit_is_init) == true &*&
        map(std::mem::MaybeUninit_value, map(std::mem::MaybeUninit::new_maybe_uninit, map(some, vs))) == vs &*&
        length(map(std::mem::MaybeUninit::new_maybe_uninit, map(some, vs))) == length(vs);
{
    match vs { nil => {} cons(v, vs0) => { mu_init_values::<T>(vs0); } }
}

// The first k of those, each with the ownership of its value, as array::IntoIter::new_unchecked asks for.
lem mu_init_own<T>(t: thread_id_t, vs: list<T>)
    req foreach(vs, own::<T>(t));
    ens foreach(map(std::mem::MaybeUninit::new_maybe_uninit, map(some, vs)), std::mem::MaybeUninit_init_own::<T>(t));
{
    open foreach(vs, own::<T>(t));
    match vs {
        nil => { close foreach(nil, std::mem::MaybeUninit_init_own::<T>(t)); }
        cons(v, vs0) => {
            mu_init_own::<T>(t, vs0);
            std::mem::MaybeUninit_inner_new_maybe_uninit::<T>(some(v));
            open own::<T>(t)(v);
            close std::mem::MaybeUninit_init_own::<T>(t)(std::mem::MaybeUninit::new_maybe_uninit(some(v)));
            close foreach(map(std::mem::MaybeUninit::new_maybe_uninit, map(some, vs)), std::mem::MaybeUninit_init_own::<T>(t));
        }
    }
}

// For a type of size 0, the std::mem::MaybeUninit<T> elements of q hold the values of the T elements of p: a value of such a type has
// no bytes, so its bytes are those of any other place of the type (of_u8s_ of no bytes), as in zst_array_move.
lem zst_mu_array_fill<T>(p: *T, q: *std::mem::MaybeUninit<T>)
    req array::<T>(p, ?n, ?vs) &*& array::<std::mem::MaybeUninit<T>>(q, n, ?ms) &*& std::mem::size_of::<T>() == 0 &*& p as usize != 0 &*& q as usize != 0;
    ens array::<T>(p, n, vs) &*& array::<std::mem::MaybeUninit<T>>(q, n, map(std::mem::MaybeUninit::new_maybe_uninit, map(some, vs)));
{
    open array::<T>(p, n, vs);
    open array::<std::mem::MaybeUninit<T>>(q, n, ms);
    if n == 0 {
        close array::<T>(p, 0, nil);
        close array::<std::mem::MaybeUninit<T>>(q, 0, nil);
    } else {
        assert *p |-> ?v;
        open points_to::<T>(p, v);
        to_u8s_(p);
        assert array_::<u8>(p as *u8, 0, ?bs);
        match bs { nil => {} cons(b, bs0) => { assert false; } }
        from_u8s_(p);
        close points_to::<T>(p, v);
        std::mem::open_MaybeUninit(q);
        to_u8s_(q as *T);
        assert array_::<u8>(q as *u8, 0, ?bs1);
        match bs1 { nil => {} cons(b, bs0) => { assert false; } }
        from_u8s_(q as *T);
        std::mem::close_MaybeUninit_(q);
        zst_mu_array_fill::<T>(p + 1, q + 1);
        close array::<T>(p, n, vs);
        close array::<std::mem::MaybeUninit<T>>(q, n, map(std::mem::MaybeUninit::new_maybe_uninit, map(some, vs)));
    }
}

lem take_append_mu<t>(xs: list<t>, ys: list<t>)
    req true;
    ens take(length(xs), append(xs, ys)) == xs &*& drop(0, append(xs, ys)) == append(xs, ys);
{
    match xs { nil => {} cons(x, xs0) => { take_append_mu(xs0, ys); } }
}

lem zst_array_move<T>(p: *T, q: *T)
    req array::<T>(p, ?n, ?vs) &*& std::mem::size_of::<T>() == 0 &*& q as usize % std::mem::align_of::<T>() == 0 &*& q as usize != 0 &*& pointer_within_limits(q) == true;
    ens array::<T>(q, n, vs);
{
    open array::<T>(p, n, vs);
    if n == 0 {
        close array::<T>(q, 0, nil);
    } else {
        assert *p |-> ?v;
        open points_to::<T>(p, v);
        to_u8s_(p);
        assert array_::<u8>(p as *u8, 0, ?bs);
        leak array_::<u8>(p as *u8, 0, bs);
        match bs { nil => {} cons(b, bs0) => { assert false; } }
        close array_::<u8>(q as *u8, 0, nil);
        from_u8s_(q);
        close points_to::<T>(q, v);
        zst_array_move::<T>(p + 1, q + 1);
        close array::<T>(q, n, vs);
    }
}

// The elements of an array, each lent to the lifetime k. The end tokens are dropped by the callers: what is dropped or moved
// out is not given back.
lem array_borrow_at_lft<T>(k: lifetime_t, p: *T)
    req array::<T>(p, ?n, ?vs);
    ens array_at_lft::<T>(k, p, n, vs);
{
    open array::<T>(p, n, vs);
    if n == 0 {
        close array_at_lft::<T>(k, p, 0, nil);
    } else {
        borrow_points_to_at_lft(k, p);
        leak points_to_at_lft_end_token(k, p);
        array_borrow_at_lft::<T>(k, p + 1);
        assert array_at_lft::<T>(k, p + 1, n - 1, ?vs0);
        close array_at_lft::<T>(k, p, n, vs);
    }
}

// A shared reference `p` to `*x` for the call `self.len()` in a fn with `&mut self` (len calls size_hint on it): `p` gets a
// share of IntoIter in which the value is `v`, so that size_hint's result is about `v`. Half of `*x`, and the elements, are lent
// to k. After k, end_len_share gives them back.
pred len_share_token<T, A>(k: lifetime_t, t: thread_id_t, p: *IntoIter<T, A>, x: *IntoIter<T, A>, v: IntoIter<T, A>, n: usize) =
    borrow_end_token(k, sep_(scaledp(1/2, mk_points_to(p, v)), ref_initialized_(p))) &*& ref_readonly_end_token(p, x, 1/2) &*&
    borrow_end_token(k, into_iter_elems_fbc::<T>(t, v.ptr.as_ptr(), n));

lem begin_len_share<T, A>(k: lifetime_t, t: thread_id_t, p: *IntoIter<T, A>, n: usize)
    nonghost_callers_only
    req type_interp::<T>() &*& [?q]lifetime_token(k) &*& ref_init_perm(p, ?x) &*& *x |-> ?v &*& into_iter_inv::<T>(v.ptr.as_ptr(), v.end, n) == true &*&
        into_iter_elems::<T>(t, v.ptr.as_ptr(), n);
    ens type_interp::<T>() &*& [q]lifetime_token(k) &*& [1/2](*x |-> v) &*& [_]IntoIter_share::<T, A>(k, t, p) &*& [_]frac_borrow(k, mk_points_to(p, v)) &*&
        [_]frac_borrow(k, ref_initialized_(p)) &*& len_share_token(k, t, p, x, v, n);
{
    close into_iter_elems_fbc::<T>(t, v.ptr.as_ptr(), n)();
    borrow(k, into_iter_elems_fbc::<T>(t, v.ptr.as_ptr(), n));
    into_iter_elems_share_full::<T>(k, t, v.ptr.as_ptr(), n);
    init_ref_readonly(p, 1/2);
    close [1/2]mk_points_to::<IntoIter<T, A>>(p, v)();
    close scaledp(1/2, mk_points_to(p, v))();
    close ref_initialized_::<IntoIter<T, A>>(p)();
    close sep_(scaledp(1/2, mk_points_to(p, v)), ref_initialized_(p))();
    borrow(k, sep_(scaledp(1/2, mk_points_to(p, v)), ref_initialized_(p)));
    full_borrow_into_frac(k, sep_(scaledp(1/2, mk_points_to(p, v)), ref_initialized_(p)));
    frac_borrow_split(k, scaledp(1/2, mk_points_to(p, v)), ref_initialized_(p));
    frac_borrow_implies_scaled(k, 1/2, mk_points_to(p, v));
    close exists::<IntoIter<T, A>>(v);
    leak exists::<IntoIter<T, A>>(v);
    close exists::<usize>(n);
    leak exists::<usize>(n);
    close IntoIter_share::<T, A>(k, t, p);
    leak IntoIter_share::<T, A>(k, t, p);
    close len_share_token(k, t, p, x, v, n);
}

lem end_len_share<T, A>(p: *IntoIter<T, A>)
    nonghost_callers_only
    req len_share_token::<T, A>(?k, ?t, p, ?x, ?v, ?n) &*& [_]lifetime_dead_token(k) &*& [1/2](*x |-> v);
    ens *x |-> v &*& into_iter_elems::<T>(t, v.ptr.as_ptr(), n);
{
    open len_share_token(k, t, p, x, v, n);
    borrow_end(k, into_iter_elems_fbc::<T>(t, v.ptr.as_ptr(), n));
    open into_iter_elems_fbc::<T>(t, v.ptr.as_ptr(), n)();
    borrow_end(k, sep_(scaledp(1/2, mk_points_to(p, v)), ref_initialized_(p)));
    open sep_(scaledp(1/2, mk_points_to(p, v)), ref_initialized_(p))();
    open scaledp(1/2, mk_points_to(p, v))();
    open [1/2]mk_points_to::<IntoIter<T, A>>(p, v)();
    open ref_initialized_::<IntoIter<T, A>>(p)();
    end_ref_readonly(p);
}

// A shared reference `p` to `*x`, made from a share of `*x` (as init_ref_IntoIter does), whose share has the same value `it`. As
// init_ref_Vec_ in the proof of Vec, for a fn body.
lem init_ref_IntoIter_value<T, A>(p: *IntoIter<T, A>, it: IntoIter<T, A>, n: usize)
    nonghost_callers_only
    req ref_init_perm(p, ?x) &*& [_]frac_borrow(?k, mk_points_to(x, it)) &*& into_iter_inv::<T>(it.ptr.as_ptr(), it.end, n) == true &*&
        [_]array_share::<T>(k, ?t, it.ptr.as_ptr(), n) &*& [?q]lifetime_token(k);
    ens [q]lifetime_token(k) &*& [_]IntoIter_share::<T, A>(k, t, p) &*& [_]frac_borrow(k, mk_points_to(p, it)) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open_frac_borrow_strong_(k, mk_points_to(x, it), q);
    open [?f]mk_points_to::<IntoIter<T, A>>(x, it)();
    init_ref_readonly(p, 1/2);
    close [f/2]mk_points_to::<IntoIter<T, A>>(p, it)();
    close scaledp(f/2, mk_points_to(p, it))();
    close ref_initialized_::<IntoIter<T, A>>(p)();
    close sep_(scaledp(f/2, mk_points_to(p, it)), ref_initialized_(p))();
    {
        pred Ctx() = ref_readonly_end_token(p, x, f/2) &*& [f/2](*x |-> it);
        close Ctx();
        produce_lem_ptr_chunk restore_frac_borrow(Ctx, sep_(scaledp(f/2, mk_points_to(p, it)), ref_initialized_(p)), f, mk_points_to(x, it))() {
            open Ctx();
            open sep_(scaledp(f/2, mk_points_to(p, it)), ref_initialized_(p))();
            open scaledp(f/2, mk_points_to(p, it))();
            open [f/2]mk_points_to::<IntoIter<T, A>>(p, it)();
            open ref_initialized_::<IntoIter<T, A>>(p)();
            end_ref_readonly(p);
            close [f]mk_points_to::<IntoIter<T, A>>(x, it)();
        } {
            close_frac_borrow_strong_();
        }
    }
    full_borrow_into_frac(k, sep_(scaledp(f/2, mk_points_to(p, it)), ref_initialized_(p)));
    frac_borrow_split(k, scaledp(f/2, mk_points_to(p, it)), ref_initialized_(p));
    frac_borrow_implies_scaled(k, f/2, mk_points_to(p, it));
    close exists::<IntoIter<T, A>>(it);
    leak exists::<IntoIter<T, A>>(it);
    close exists::<usize>(n);
    leak exists::<usize>(n);
    close IntoIter_share::<T, A>(k, t, p);
    leak IntoIter_share::<T, A>(k, t, p);
}

pred_ctor slice_ref_initialized_<T>(p: *T, n: i32)(;) = slice_ref_initialized::<T>(p, n);

// A new reference has the limits of the place it is made from: its provenance has the same origin (ref_origin_min_addr and
// ref_origin_max_addr), and it has the same address.
lem ref_origin_slice_ptr_valid<T>(p: *T, x: *T, n: usize)
    req ref_origin(p) == ref_origin(x) &*& (p as pointer).address == (x as pointer).address &*& slice_ptr_valid::<T>(x, n) == true;
    ens slice_ptr_valid::<T>(p, n) == true;
{
    let pp = (p as pointer).provenance;
    let px = (x as pointer).provenance;
    assert ptr_provenance_min_addr(ref_origin_provenance(pp)) == ptr_provenance_min_addr(pp);
    assert ptr_provenance_max_addr(ref_origin_provenance(pp)) == ptr_provenance_max_addr(pp);
    assert ptr_provenance_min_addr(ref_origin_provenance(px)) == ptr_provenance_min_addr(px);
    assert ptr_provenance_max_addr(ref_origin_provenance(px)) == ptr_provenance_max_addr(px);
    assert (ref_origin(p) as pointer).provenance == ref_origin_provenance(pp);
    assert (ref_origin(x) as pointer).provenance == ref_origin_provenance(px);
}

// A new shared slice `p` of the n elements at `x`: each element gets its share (init_ref_share), and the slice is set up for k.
lem init_slice_ref_share<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize)
    nonghost_callers_only
    req slice_ref_init_perm::<T>(p, ?x, n) &*& type_interp::<T>() &*& [_]array_share::<T>(k, t, x, n) &*& [?q]lifetime_token(k) &*& 0 <= n;
    ens type_interp::<T>() &*& [q]lifetime_token(k) &*& [_]array_share::<T>(k, t, p, n) &*& [_]frac_borrow(k, slice_ref_initialized_::<T>(p, n));
{
    open slice_ref_init_perm::<T>(p, x, n);
    open array_share::<T>(k, t, x, n);
    if n == 0 {
        close array_share::<T>(k, t, p, 0);
        leak array_share::<T>(k, t, p, 0);
        close slice_ref_initialized::<T>(p, 0);
        close slice_ref_initialized_::<T>(p, 0)();
        borrow(k, slice_ref_initialized_::<T>(p, 0));
        leak borrow_end_token(_, _);
        full_borrow_into_frac(k, slice_ref_initialized_::<T>(p, 0));
    } else {
        init_ref_share::<T>(k, t, p);
        init_slice_ref_share::<T>(k, t, p + 1, n - 1);
        close array_share::<T>(k, t, p, n);
        leak array_share::<T>(k, t, p, n);
        frac_borrow_sep(k, ref_initialized_::<T>(p), slice_ref_initialized_::<T>(p + 1, n - 1));
        produce_lem_ptr_chunk implies_frac(sep_(ref_initialized_::<T>(p), slice_ref_initialized_::<T>(p + 1, n - 1)), slice_ref_initialized_::<T>(p, n))() {
            open [?f1]sep_(ref_initialized_::<T>(p), slice_ref_initialized_::<T>(p + 1, n - 1))();
            open [f1]ref_initialized_::<T>(p)();
            open [f1]slice_ref_initialized_::<T>(p + 1, n - 1)();
            close [f1]slice_ref_initialized::<T>(p, n);
            close [f1]slice_ref_initialized_::<T>(p, n)();
        } {
            produce_lem_ptr_chunk implies_frac(slice_ref_initialized_::<T>(p, n), sep_(ref_initialized_::<T>(p), slice_ref_initialized_::<T>(p + 1, n - 1)))() {
                open [?f2]slice_ref_initialized_::<T>(p, n)();
                open [f2]slice_ref_initialized::<T>(p, n);
                close [f2]ref_initialized_::<T>(p)();
                close [f2]slice_ref_initialized_::<T>(p + 1, n - 1)();
                close [f2]sep_(ref_initialized_::<T>(p), slice_ref_initialized_::<T>(p + 1, n - 1))();
            } {
                frac_borrow_implies(k, sep_(ref_initialized_::<T>(p), slice_ref_initialized_::<T>(p + 1, n - 1)), slice_ref_initialized_::<T>(p, n));
            }
        }
    }
}

// What size_hint said about the value `w` behind `p` is about the value `v` that begin_len_share lent: both are read from `*p`
// during k.
lem len_share_value<T, A>(k: lifetime_t, p: *IntoIter<T, A>, v: IntoIter<T, A>, w: IntoIter<T, A>)
    nonghost_callers_only
    req [_]frac_borrow(k, mk_points_to(p, v)) &*& [_]frac_borrow(k, mk_points_to(p, w)) &*& [?q]lifetime_token(k);
    ens [q]lifetime_token(k) &*& w == v;
{
    let f1 = open_frac_borrow(k, mk_points_to(p, v), q/2);
    let f2 = open_frac_borrow(k, mk_points_to(p, w), q/2);
    open [f1]mk_points_to::<IntoIter<T, A>>(p, v)();
    open [f2]mk_points_to::<IntoIter<T, A>>(p, w)();
    close [f2]mk_points_to::<IntoIter<T, A>>(p, w)();
    close [f1]mk_points_to::<IntoIter<T, A>>(p, v)();
    close_frac_borrow(f2, mk_points_to(p, w));
    close_frac_borrow(f1, mk_points_to(p, v));
}

@*/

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
    pub fn as_slice(&self) -> &[T]
    //@ req thread_token(?t) &*& [?q]lifetime_token(?k) &*& [_]IntoIter_share::<T, A>(k, t, self);
    //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& [_](<[T]>.share(k, t, result));
    //@ on_unwind_ens false;
    {
        //@ open IntoIter_share::<T, A>(k, t, self);
        //@ assert [_]exists::<IntoIter<T, A>>(?it) &*& [_]exists::<usize>(?n);
        //@ into_iter_inv_facts::<T>(it.ptr.as_ptr(), it.end, n);
        //@ into_iter_len_eq::<T>(it.ptr.as_ptr(), it.end, n);
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_IntoIter_value::<T, A>(self_ref, it, n);
        //@ let ps = precreate_slice_ref::<T>(it.ptr.as_ptr(), n);
        //@ produce_type_interp::<T>();
        //@ init_slice_ref_share::<T>(k, t, ps, n);
        //@ leak type_interp::<T>();
        //@ let fp = open_frac_borrow(k, mk_points_to(self, it), q/2);
        //@ open [fp]mk_points_to::<IntoIter<T, A>>(self, it)();
        //@ open_points_to(self);
        //@ let fi = open_frac_borrow(k, ref_initialized_(self_ref), q/4);
        //@ open [fi]ref_initialized_::<IntoIter<T, A>>(self_ref)();
        //@ let fs = open_frac_borrow(k, slice_ref_initialized_::<T>(ps, n), q/8);
        //@ open [fs]slice_ref_initialized_::<T>(ps, n)();
        // ignore-tidy-undocumented-unsafe
        let r = unsafe { slice::from_raw_parts(self.ptr.as_ptr(), {
            let len = self.len();
            //@ close [fi]ref_initialized_::<IntoIter<T, A>>(self_ref)();
            //@ close_frac_borrow(fi, ref_initialized_(self_ref));
            //@ assert [_]exists::<IntoIter<T, A>>(?it2) &*& [_]frac_borrow(k, mk_points_to(self_ref, it2));
            //@ len_share_value::<T, A>(k, self_ref, it, it2);
            //@ leak <(usize, std::option::Option<usize>)>.own(t, _);
            len
        }) };
        //@ close [fs]slice_ref_initialized_::<T>(ps, n)();
        //@ close_frac_borrow(fs, slice_ref_initialized_::<T>(ps, n));
        //@ close_points_to(self, fp);
        //@ close [fp]mk_points_to::<IntoIter<T, A>>(self, it)();
        //@ close_frac_borrow(fp, mk_points_to(self, it));
        //@ ref_origin_slice_ptr_valid::<T>(ps, it.ptr.as_ptr(), n);
        //@ assert [?fa]array_share::<T>(k, t, ps, n);
        //@ close [fa]slice_share::<T>()(k, t, r);
        //@ leak [fa]slice_share::<T>()(k, t, r);
        r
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
    pub fn as_mut_slice(&mut self) -> &mut [T]
    //@ req thread_token(?t) &*& [?q]lifetime_token(?k) &*& full_borrow(k, <IntoIter<T, A>>.full_borrow_content(t, self));
    //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& full_borrow(k, <[T]>.full_borrow_content(t, result));
    //@ on_unwind_ens false;
    {
        //@ open_full_borrow_strong_(k, IntoIter_full_borrow_content::<T, A>(t, self));
        //@ open IntoIter_full_borrow_content::<T, A>(t, self)();
        //@ assert *self |-> ?self0;
        // ignore-tidy-undocumented-unsafe
        let r = unsafe { &mut *self.as_raw_mut_slice() };
        //@ assert *self |-> self0;
        //@ let m = r.len();
        //@ assert array::<T>(_, _, ?vs);
        /*@
        {
            pred Ctx() = *self |-> self0 &*& into_iter_inv::<T>(self0.ptr.as_ptr(), self0.end, m) == true;
            close Ctx();
            close slice_full_borrow_content::<T>(t, r)();
            produce_lem_ptr_chunk restore_full_borrow_(Ctx, slice_full_borrow_content::<T>(t, r), IntoIter_full_borrow_content::<T, A>(t, self))() {
                open Ctx();
                open slice_full_borrow_content::<T>(t, r)();
                close into_iter_elems::<T>(t, self0.ptr.as_ptr(), m);
                close <IntoIter<T, A>>.own(t, self0);
                open_points_to(self);
                close IntoIter_full_borrow_content::<T, A>(t, self)();
            } {
                close_full_borrow_strong_();
            }
        }
        @*/
        r
    }

    /// Returns a reference to the underlying allocator.
    #[stable(feature = "vec_into_iter_allocator", since = "1.101.0")]
    #[inline]
    pub fn allocator(&self) -> &A {
        &self.alloc
    }

    fn as_raw_mut_slice(&mut self) -> *mut [T]
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <IntoIter<T, A>>.own(t, self0);
    // The ownership of the remaining elements is given back outside `own`: a caller that makes `&mut *` of the result in
    // the same expression needs the elements there. With into_iter_inv they close `own` again.
    //@ ens thread_token(t) &*& *self |-> self0 &*& result as *T == self0.ptr.as_ptr() &*& result.len() == into_iter_len::<T>(self0.ptr.as_ptr(), self0.end) &*& array::<T>(result as *T, result.len(), ?vs) &*& foreach(vs, own::<T>(t)) &*& into_iter_inv::<T>(self0.ptr.as_ptr(), self0.end, result.len()) == true;
    //@ on_unwind_ens false;
    //@ safety_proof { let o = call(); match o { returning(r) => { close into_iter_elems::<T>(_t, r as *T, r.len()); close <IntoIter<T, A>>.own(_t, _v0_self); } unwinding => { } } }
    {
        //@ open <IntoIter<T, A>>.own(t, self0);
        //@ assert into_iter_elems::<T>(t, _, ?m);
        //@ into_iter_len_eq::<T>(self0.ptr.as_ptr(), self0.end, m);
        //@ let k = begin_lifetime();
        //@ let self_ref = precreate_ref(self);
        //@ produce_type_interp::<T>();
        //@ begin_len_share::<T, A>(k, t, self_ref, m);
        //@ let fi = open_frac_borrow(k, ref_initialized_(self_ref), 1/2);
        //@ open [fi]ref_initialized_::<IntoIter<T, A>>(self_ref)();
        //@ open_points_to(self);
        let r = self.ptr.as_ptr().cast_slice(self.len());
        //@ close_points_to(self, 1/2);
        //@ close [fi]ref_initialized_::<IntoIter<T, A>>(self_ref)();
        //@ close_frac_borrow(fi, ref_initialized_(self_ref));
        //@ assert [_]exists::<IntoIter<T, A>>(?it) &*& [_]frac_borrow(k, mk_points_to(self_ref, it));
        //@ len_share_value::<T, A>(k, self_ref, self0, it);
        //@ leak <(usize, std::option::Option<usize>)>.own(t, _);
        //@ end_lifetime(k);
        //@ end_len_share::<T, A>(self_ref);
        //@ leak type_interp::<T>();
        //@ open into_iter_elems::<T>(t, self0.ptr.as_ptr(), m);
        r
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
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& into_iter_inv::<T>(self0.ptr.as_ptr(), self0.end, into_iter_len::<T>(self0.ptr.as_ptr(), self0.end)) == true;
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& self1.ptr == self0.ptr &*& self1.end == self0.ptr.as_ptr() &*& <IntoIter<T, A>>.own(t, self1);
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open <IntoIter<T, A>>.own(_t, _v0_self);
        assert into_iter_elems::<T>(_t, _, ?n);
        into_iter_len_eq::<T>(_v0_self.ptr.as_ptr(), _v0_self.end, n);
        leak into_iter_elems::<T>(_t, _, n);
        call();
    }
    @*/
    {
        //@ into_iter_inv_facts::<T>(self0.ptr.as_ptr(), self0.end, into_iter_len::<T>(self0.ptr.as_ptr(), self0.end));
        //@ open_points_to(self);
        // For the ZST case, it is crucial that we mutate `end` here, not `ptr`.
        // `ptr` must stay aligned, while `end` may be unaligned.
        self.end = self.ptr.as_ptr();
        //@ close_points_to(self);
        //@ let sp = self;
        //@ assert points_to::<IntoIter<T, A>>(sp, ?self1);
        //@ close array::<T>(self0.ptr.as_ptr(), 0, nil);
        //@ close foreach(nil, own::<T>(t));
        //@ close into_iter_elems::<T>(t, self0.ptr.as_ptr(), 0);
        //@ close <IntoIter<T, A>>.own(t, self1);
    }

    /// Forgets to Drop the remaining elements and frees the backing allocation.
    /// Consuming version of [`Self::forget_remaining_elements()`].
    ///
    /// This can be used in place of `drop(self)` when `self` is known to be exhausted,
    /// to avoid producing a needless `drop_in_place::<[T]>()`.
    #[inline]
    pub(crate) fn forget_remaining_elements_and_dealloc(self) {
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
    unsafe fn dealloc_only(&mut self) {
        // SAFETY: our caller promises not to touch `*self` again.
        let alloc = unsafe { ManuallyDrop::take(&mut self.alloc) };
        // SAFETY: We're using this to deallocate a preexisting `RawVec`.
        let _ = unsafe { RawVec::from_nonnull_in(self.buf, self.cap, alloc) };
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

#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A: Allocator> Iterator for IntoIter<T, A> {
    type Item = T;

    #[inline]
    fn next(&mut self) -> Option<T>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <IntoIter<T, A>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <IntoIter<T, A>>.own(t, self1) &*& <std::option::Option<T>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ open <IntoIter<T, A>>.own(t, self0);
        //@ open into_iter_elems::<T>(t, self0.ptr.as_ptr(), ?n);
        //@ assert array::<T>(_, _, ?vs);
        //@ into_iter_inv_facts::<T>(self0.ptr.as_ptr(), self0.end, n);
        //@ open_points_to(self);
        let ptr = if T::IS_ZST {
            if self.ptr.as_ptr() == self.end as *mut T {
                //@ close_points_to(self);
                //@ close into_iter_elems::<T>(t, self0.ptr.as_ptr(), n);
                //@ close <IntoIter<T, A>>.own(t, self0);
                //@ close <std::option::Option<T>>.own(t, std::option::Option::None);
                return None;
            }
            // `ptr` has to stay where it is to remain aligned, so we reduce the length by 1 by
            // reducing the `end`.
            //@ into_iter_zst_nonempty::<T>(self0.ptr.as_ptr(), self0.end, n);
            self.end = self.end.wrapping_byte_sub(1);
            //@ ptr_wrapping_sub_u8_address(self0.end as *u8, 1);
            self.ptr
        } else {
            //@ std::ptr::ptr_place_to_NonNull::<T>(&(*self).end);
            //@ let pr = precreate_ref(&(*self).ptr);
            //@ std::ptr::init_ref_NonNull(pr, 1/2);
            if self.ptr == non_null!(self.end, T) {
                //@ std::ptr::end_ref_NonNull(pr);
                //@ std::ptr::NonNull_place_to_ptr::<T>(&(*self).end);
                //@ close_points_to(self);
                //@ close into_iter_elems::<T>(t, self0.ptr.as_ptr(), n);
                //@ close <IntoIter<T, A>>.own(t, self0);
                //@ close <std::option::Option<T>>.own(t, std::option::Option::None);
                return None;
            }
            //@ std::ptr::end_ref_NonNull(pr);
            //@ std::ptr::NonNull_place_to_ptr::<T>(&(*self).end);
            //@ assert n != 0;
            //@ mul_mono_l(1, n, std::mem::size_of::<T>());
            //@ ptr_add_one_aligned::<T>(self0.ptr.as_ptr());
            let old = self.ptr;
            // ignore-tidy-undocumented-unsafe
            self.ptr = unsafe { old.add(1) };
            old
        };
        //@ close_points_to(self);
        //@ assert *self |-> ?self1;
        //@ open array::<T>(ptr.as_ptr(), n, vs);
        //@ open foreach(vs, own::<T>(t));
        // ignore-tidy-undocumented-unsafe
        let r = unsafe { ptr.read() };
        //@ leak *ptr.as_ptr() |-> _;
        //@ assert self1.ptr.as_ptr() as usize != 0;
        //@ assert pointer_within_limits(self1.ptr.as_ptr()) == true;
        //@ assert pointer_within_limits(self1.ptr.as_ptr() + (n - 1)) == true;
        //@ assert self1.ptr.as_ptr() as usize % std::mem::align_of::<T>() == 0;
        //@ assert std::mem::size_of::<T>() == 0 || self1.end == self1.ptr.as_ptr() + (n - 1);
        //@ close into_iter_elems::<T>(t, self1.ptr.as_ptr(), n - 1);
        //@ close <IntoIter<T, A>>.own(t, self1);
        //@ open own::<T>(t)(r);
        //@ close <std::option::Option<T>>.own(t, std::option::Option::Some(r));
        Some(r)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>)
    //@ req thread_token(?t) &*& [_](<IntoIter<T, A>>.share)(?k, t, self) &*& [?q]lifetime_token(k);
    // The count is that of the fields of `*self`, which are held, unchanged, for the whole of the lifetime `k`.
    /*@
    ens thread_token(t) &*& [q]lifetime_token(k) &*& <(usize, std::option::Option<usize>)>.own(t, result) &*& result.1 == std::option::Option::Some(result.0) &*&
        [_]exists::<IntoIter<T, A>>(?it) &*& [_]frac_borrow(k, mk_points_to(self, it)) &*& result.0 == into_iter_len::<T>(it.ptr.as_ptr(), it.end);
    @*/
    //@ on_unwind_ens false;
    {
        //@ open <IntoIter<T, A>>.share(k, t, self);
        //@ assert [_]exists::<IntoIter<T, A>>(?it) &*& [_]exists::<usize>(?n);
        //@ into_iter_inv_facts::<T>(it.ptr.as_ptr(), it.end, n);
        //@ into_iter_len_eq::<T>(it.ptr.as_ptr(), it.end, n);
        //@ let fq = open_frac_borrow(k, mk_points_to::<IntoIter<T, A>>(self, it), q);
        //@ open [fq]mk_points_to::<IntoIter<T, A>>(self, it)();
        let exact = if T::IS_ZST {
            self.end.addr().wrapping_sub(self.ptr.as_ptr().addr())
        } else {
            //@ open_points_to(self);
            //@ points_to_limits(&(*self).end);
            //@ std::ptr::ptr_place_to_NonNull_frac::<T>(&(*self).end);
            // ignore-tidy-undocumented-unsafe
            unsafe { non_null!(self.end, T).offset_from_unsigned(self.ptr) }
        };
        //@ if std::mem::size_of::<T>() != 0 { std::ptr::NonNull_place_to_ptr_frac::<T>(&(*self).end); close_points_to(self, fq); }
        //@ close [fq]mk_points_to::<IntoIter<T, A>>(self, it)();
        //@ close_frac_borrow(fq, mk_points_to::<IntoIter<T, A>>(self, it));
        //@ close usize_own(t, exact);
        //@ close usize_own(t, exact);
        //@ close <std::option::Option<usize>>.own(t, std::option::Option::Some(exact));
        let r = (exact, Some(exact));
        //@ close_tuple_2_own::<usize, std::option::Option<usize>>(t, r);
        r
    }

    #[inline]
    fn advance_by(&mut self, n: usize) -> Result<(), NonZero<usize>>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <IntoIter<T, A>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <IntoIter<T, A>>.own(t, self1) &*& <std::result::Result<(), std::num::NonZero<usize>>>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?self1 &*& <IntoIter<T, A>>.own(t, self1);
    {
        //@ open <IntoIter<T, A>>.own(t, self0);
        //@ assert into_iter_elems::<T>(t, _, ?m);
        //@ into_iter_inv_facts::<T>(self0.ptr.as_ptr(), self0.end, m);
        //@ into_iter_len_eq::<T>(self0.ptr.as_ptr(), self0.end, m);
        //@ let k = begin_lifetime();
        //@ let self_ref = precreate_ref(self);
        //@ produce_type_interp::<T>();
        //@ begin_len_share::<T, A>(k, t, self_ref, m);
        //@ let fi = open_frac_borrow(k, ref_initialized_(self_ref), 1/2);
        //@ open [fi]ref_initialized_::<IntoIter<T, A>>(self_ref)();
        let step_size = self.len().min(n);
        //@ close [fi]ref_initialized_::<IntoIter<T, A>>(self_ref)();
        //@ close_frac_borrow(fi, ref_initialized_(self_ref));
        //@ assert [_]exists::<IntoIter<T, A>>(?it) &*& [_]frac_borrow(k, mk_points_to(self_ref, it));
        //@ len_share_value::<T, A>(k, self_ref, self0, it);
        //@ leak <(usize, std::option::Option<usize>)>.own(t, _);
        //@ end_lifetime(k);
        //@ end_len_share::<T, A>(self_ref);
        //@ leak type_interp::<T>();
        //@ open into_iter_elems::<T>(t, self0.ptr.as_ptr(), m);
        //@ assert array::<T>(_, _, ?vs);
        //@ assert step_size == if m < n { m } else { n };
        //@ open_points_to(self);
        let to_drop = self.ptr.as_ptr().cast_slice(step_size);
        //@ array_split(self0.ptr.as_ptr(), step_size);
        if T::IS_ZST {
            // See `next` for why we sub `end` here.
            self.end = self.end.wrapping_byte_sub(step_size);
            //@ ptr_wrapping_sub_u8_address(self0.end as *u8, step_size);
        } else {
            //@ mul_mono_l(step_size, m, std::mem::size_of::<T>());
            // SAFETY: the min() above ensures that step_size is in bounds
            self.ptr = unsafe { self.ptr.add(step_size) };
            //@ into_iter_inv_skip_front::<T>(self0.ptr.as_ptr(), self0.end, m, step_size, vs);
        }
        //@ close_points_to(self);
        //@ let sp = self;
        //@ assert points_to::<IntoIter<T, A>>(sp, ?self1);
        //@ assert std::mem::size_of::<T>() == 0 || self1.end == self1.ptr.as_ptr() + (m - step_size);
        //@ foreach_take_drop(vs, step_size);
        //@ close into_iter_elems::<T>(t, self1.ptr.as_ptr(), m - step_size);
        //@ close <IntoIter<T, A>>.own(t, self1);
        //@ let kd = begin_lifetime();
        //@ array_borrow_at_lft::<T>(kd, self0.ptr.as_ptr());
        //@ close_points_to_slice_at_lft(to_drop);
        //@ open_points_to_at_lft(to_drop, 1);
        //@ close <[T]>.own(t, slice_of_elems(take(step_size, vs)));
        // SAFETY: the min() above ensures that step_size is in bounds
        unsafe {
            //@ on_unwind { leak close_points_to_at_lft_token(_, _, _, _) &*& points_to_(to_drop, _); }
            ptr::drop_in_place(to_drop);
        }
        //@ leak close_points_to_at_lft_token(_, _, _, _) &*& points_to_(to_drop, _);
        let r = match NonZero::new(n - step_size) {
            None => Ok(()),
            Some(left) => Err(left),
        };
        /*@
        match r {
            Result::Ok(u) => { close_tuple_0_own(t); }
            Result::Err(nz) => { std::num::close_NonZero_usize_own(t, nz); }
        }
        @*/
        //@ close <std::result::Result<(), std::num::NonZero<usize>>>.own(t, r);
        r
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
    fn next_chunk<const N: usize>(&mut self) -> Result<[T; N], core::array::IntoIter<T, N>>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <IntoIter<T, A>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <IntoIter<T, A>>.own(t, self1) &*& <std::result::Result<[T; N], std::array::IntoIter<T, N>>>.own(t, result);
    //@ on_unwind_ens false;
    {
        let mut raw_ary = [const { MaybeUninit::uninit() }; N];
        //@ let ra = &raw_ary as *std::mem::MaybeUninit<T>;
        //@ assert array::<std::mem::MaybeUninit<T>>(ra, int_of_const(typeid(N)), ?ms0);
        //@ open <IntoIter<T, A>>.own(t, self0);
        //@ assert into_iter_elems::<T>(t, _, ?m);
        //@ into_iter_inv_facts::<T>(self0.ptr.as_ptr(), self0.end, m);
        //@ into_iter_len_eq::<T>(self0.ptr.as_ptr(), self0.end, m);
        //@ let k = begin_lifetime();
        //@ let self_ref = precreate_ref(self);
        //@ produce_type_interp::<T>();
        //@ begin_len_share::<T, A>(k, t, self_ref, m);
        //@ let fi = open_frac_borrow(k, ref_initialized_(self_ref), 1/2);
        //@ open [fi]ref_initialized_::<IntoIter<T, A>>(self_ref)();
        let len = self.len();
        //@ close [fi]ref_initialized_::<IntoIter<T, A>>(self_ref)();
        //@ close_frac_borrow(fi, ref_initialized_(self_ref));
        //@ assert [_]exists::<IntoIter<T, A>>(?it) &*& [_]frac_borrow(k, mk_points_to(self_ref, it));
        //@ len_share_value::<T, A>(k, self_ref, self0, it);
        //@ leak <(usize, std::option::Option<usize>)>.own(t, _);
        //@ end_lifetime(k);
        //@ end_len_share::<T, A>(self_ref);
        //@ leak type_interp::<T>();
        //@ open into_iter_elems::<T>(t, self0.ptr.as_ptr(), m);
        //@ assert array::<T>(_, _, ?vs) &*& foreach(vs, own::<T>(t));
        //@ assert len == m;
        //@ let p0 = self0.ptr.as_ptr();

        if T::IS_ZST {
            if len < N {
                //@ array_split(ra, len);
                //@ zst_mu_array_fill::<T>(p0, ra);
                //@ array_join(ra);
                //@ mu_init_own::<T>(t, vs);
                //@ mu_init_values::<T>(vs);
                //@ take_append_mu::<std::mem::MaybeUninit<T>>(map(std::mem::MaybeUninit::new_maybe_uninit, map(some, vs)), drop(len, ms0));
                //@ leak array::<T>(p0, m, vs);
                self.forget_remaining_elements();
                // SAFETY: ZSTs can be conjured ex nihilo, only the amount has to be correct
                let r = Err(unsafe { array::IntoIter::new_unchecked(raw_ary, 0..len) });
                //@ close <std::result::Result<[T; N], std::array::IntoIter<T, N>>>.own(t, r);
                return r;
            }

            //@ array_split(p0, int_of_const(typeid(N)));
            //@ zst_mu_array_fill::<T>(p0, ra);
            //@ leak array::<T>(p0, int_of_const(typeid(N)), _);
            //@ zst_array_move::<T>(p0 + int_of_const(typeid(N)), p0);
            //@ open_points_to(self);
            self.end = self.end.wrapping_byte_sub(N);
            //@ ptr_wrapping_sub_u8_address(self0.end as *u8, int_of_const(typeid(N)));
            //@ close_points_to(self);
            //@ let sp = self;
            //@ assert points_to::<IntoIter<T, A>>(sp, ?self1);
            //@ foreach_take_drop(vs, int_of_const(typeid(N)));
            //@ close into_iter_elems::<T>(t, self1.ptr.as_ptr(), m - int_of_const(typeid(N)));
            //@ close <IntoIter<T, A>>.own(t, self1);
            //@ mu_init_values::<T>(take(int_of_const(typeid(N)), vs));
            // SAFETY: ditto
            let r2 = Ok(unsafe { raw_ary.transpose().assume_init() });
            //@ Array_elems_Array_of_elems::<T, N>(take(int_of_const(typeid(N)), vs));
            //@ close Array_own::<T, N>()(t, Array_of_elems::<T, N>(take(int_of_const(typeid(N)), vs)));
            //@ close <std::result::Result<[T; N], std::array::IntoIter<T, N>>>.own(t, r2);
            return r2;
        }

        if len < N {
            // SAFETY: `len` indicates that this many elements are available and we
            // just checked that it fits into the array.
            unsafe {
                //@ open_points_to(self);
                let src: *const T = self.ptr.as_ptr();
                //@ close_points_to(self);
                //@ array_inv::<std::mem::MaybeUninit<T>>();
                let dst = raw_ary.as_mut_ptr() as *mut T;
                //@ mu_array_open::<T>(ra);
                //@ array__split(dst, len);
                ptr::copy_nonoverlapping(src, dst, len);
                //@ array_to_array_(dst);
                //@ std::mem::array__to_array_MaybeUninit(dst);
                //@ std::mem::array__to_array_MaybeUninit(dst + len);
                //@ array_join(ra);
                //@ mu_init_own::<T>(t, vs);
                //@ mu_init_values::<T>(vs);
                //@ take_append_mu::<std::mem::MaybeUninit<T>>(map(std::mem::MaybeUninit::new_maybe_uninit, map(some, vs)), map(std::mem::MaybeUninit::new_maybe_uninit, drop(len, map(std::mem::MaybeUninit::inner, ms0))));
                //@ leak array::<T>(p0, m, vs);
                self.forget_remaining_elements();
                let r3 = Err(array::IntoIter::new_unchecked(raw_ary, 0..len));
                //@ close <std::result::Result<[T; N], std::array::IntoIter<T, N>>>.own(t, r3);
                return r3;
            }
        }

        // SAFETY: `len` is larger than the array size. Copy a fixed amount here to fully initialize
        // the array.
        unsafe {
            //@ open_points_to(self);
            let src_n: *const T = self.ptr.as_ptr();
            //@ array_inv::<std::mem::MaybeUninit<T>>();
            let dst_n = raw_ary.as_mut_ptr() as *mut T;
            //@ mu_array_open::<T>(ra);
            //@ array_split(p0, int_of_const(typeid(N)));
            ptr::copy_nonoverlapping(src_n, dst_n, N);
            //@ array_to_array_(dst_n);
            //@ std::mem::array__to_array_MaybeUninit(dst_n);
            //@ leak array::<T>(p0, int_of_const(typeid(N)), _);
            //@ mul_mono_l(int_of_const(typeid(N)), m, std::mem::size_of::<T>());
            self.ptr = self.ptr.add(N);
            //@ into_iter_inv_skip_front::<T>(p0, self0.end, m, int_of_const(typeid(N)), vs);
            //@ close_points_to(self);
            //@ let sp = self;
            //@ assert points_to::<IntoIter<T, A>>(sp, ?self1);
            //@ foreach_take_drop(vs, int_of_const(typeid(N)));
            //@ close into_iter_elems::<T>(t, self1.ptr.as_ptr(), m - int_of_const(typeid(N)));
            //@ close <IntoIter<T, A>>.own(t, self1);
            //@ mu_init_values::<T>(take(int_of_const(typeid(N)), vs));
            let r4 = Ok(raw_ary.transpose().assume_init());
            //@ Array_elems_Array_of_elems::<T, N>(take(int_of_const(typeid(N)), vs));
            //@ close Array_own::<T, N>()(t, Array_of_elems::<T, N>(take(int_of_const(typeid(N)), vs)));
            //@ close <std::result::Result<[T; N], std::array::IntoIter<T, N>>>.own(t, r4);
            r4
        }
    }

    #[inline]
    fn fold<B, F>(mut self, mut accum: B, mut f: F) -> B
    where
        F: FnMut(B, Self::Item) -> B,
    {
        if T::IS_ZST {
            while self.ptr.as_ptr() != self.end.cast_mut() {
                // SAFETY: we just checked that `self.ptr` is in bounds.
                let tmp = unsafe { self.ptr.read() };
                // See `next` for why we subtract from `end` here.
                self.end = self.end.wrapping_byte_sub(1);
                accum = f(accum, tmp);
            }
        } else {
            // SAFETY: `self.end` can only be null if `T` is a ZST.
            while self.ptr != non_null!(self.end, T) {
                // SAFETY: we just checked that `self.ptr` is in bounds.
                let tmp = unsafe { self.ptr.read() };
                // SAFETY: the maximum this can be is `self.end`.
                // Increment `self.ptr` first to avoid double dropping in the event of a panic.
                self.ptr = unsafe { self.ptr.add(1) };
                accum = f(accum, tmp);
            }
        }

        // There are in fact no remaining elements to forget, but by doing this we can avoid
        // potentially generating a needless loop to drop the elements that cannot exist at
        // this point.
        self.forget_remaining_elements_and_dealloc();

        accum
    }

    #[inline]
    fn try_fold<B, F, R>(&mut self, mut accum: B, mut f: F) -> R
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> R,
        R: core::ops::Try<Output = B>,
    {
        if T::IS_ZST {
            while self.ptr.as_ptr() != self.end.cast_mut() {
                // SAFETY: we just checked that `self.ptr` is in bounds.
                let tmp = unsafe { self.ptr.read() };
                // See `next` for why we subtract from `end` here.
                self.end = self.end.wrapping_byte_sub(1);
                accum = f(accum, tmp)?;
            }
        } else {
            // SAFETY: `self.end` can only be null if `T` is a ZST.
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
    unsafe fn __iterator_get_unchecked(&mut self, i: usize) -> Self::Item
    where
        Self: TrustedRandomAccessNoCoerce,
    // Only element i is asked for (read access) and handed back unchanged; the result is its value. Ownership of that value is
    // not handed out: `Self: TrustedRandomAccessNoCoerce` holds only for `T: Copy`. The in-place collect loop
    // (vec/in_place_collect.rs) calls this after it has written over elements before i.
    //@ req *self |-> ?it &*& [?f](*(it.ptr.as_ptr() + i) |-> ?v) &*& 0 <= i &*& i * std::mem::size_of::<T>() <= isize::MAX;
    //@ ens *self |-> it &*& [f](*(it.ptr.as_ptr() + i) |-> v) &*& result == v;
    //@ on_unwind_ens false;
    {
        //@ points_to_limits(it.ptr.as_ptr() + i);
        //@ open_points_to(self);
        // SAFETY: the caller must guarantee that `i` is in bounds of the
        // `Vec<T>`, so `i` cannot overflow an `isize`, and the `self.ptr.add(i)`
        // is guaranteed to pointer to an element of the `Vec<T>` and
        // thus guaranteed to be valid to dereference.
        //
        // Also note the implementation of `Self: TrustedRandomAccess` requires
        // that `T: Copy` so reading elements from the buffer doesn't invalidate
        // them for `Drop`.
        unsafe { self.ptr.add(i).read() }
        //@ close_points_to(self);
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A: Allocator> DoubleEndedIterator for IntoIter<T, A> {
    #[inline]
    fn next_back(&mut self) -> Option<T>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <IntoIter<T, A>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <IntoIter<T, A>>.own(t, self1) &*& <std::option::Option<T>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ open <IntoIter<T, A>>.own(t, self0);
        //@ open into_iter_elems::<T>(t, self0.ptr.as_ptr(), ?n);
        //@ assert array::<T>(_, _, ?vs);
        //@ into_iter_inv_facts::<T>(self0.ptr.as_ptr(), self0.end, n);
        //@ open_points_to(self);
        if T::IS_ZST {
            if self.ptr.as_ptr() == self.end as *mut _ {
                //@ close_points_to(self);
                //@ close into_iter_elems::<T>(t, self0.ptr.as_ptr(), n);
                //@ close <IntoIter<T, A>>.own(t, self0);
                //@ close <std::option::Option<T>>.own(t, std::option::Option::None);
                return None;
            }
            //@ into_iter_zst_nonempty::<T>(self0.ptr.as_ptr(), self0.end, n);
            // See above for why 'ptr.offset' isn't used
            self.end = self.end.wrapping_byte_sub(1);
            //@ ptr_wrapping_sub_u8_address(self0.end as *u8, 1);
            //@ open array::<T>(self0.ptr.as_ptr(), n, vs);
            //@ open foreach(vs, own::<T>(t));
            // Note that even though this is next_back() we're reading from `self.ptr`, not
            // `self.end`. We track our length using the byte offset from `self.ptr` to `self.end`,
            // so the end pointer may not be suitably aligned for T.
            // ignore-tidy-undocumented-unsafe
            let r = unsafe { ptr::read(self.ptr.as_ptr()) };
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ leak *self0.ptr.as_ptr() |-> _;
            //@ close into_iter_elems::<T>(t, self1.ptr.as_ptr(), n - 1);
            //@ close <IntoIter<T, A>>.own(t, self1);
            //@ open own::<T>(t)(r);
            //@ close <std::option::Option<T>>.own(t, std::option::Option::Some(r));
            Some(r)
        } else {
            //@ std::ptr::ptr_place_to_NonNull::<T>(&(*self).end);
            //@ let pr = precreate_ref(&(*self).ptr);
            //@ std::ptr::init_ref_NonNull(pr, 1/2);
            if self.ptr == non_null!(self.end, T) {
                //@ std::ptr::end_ref_NonNull(pr);
                //@ std::ptr::NonNull_place_to_ptr::<T>(&(*self).end);
                //@ close_points_to(self);
                //@ close into_iter_elems::<T>(t, self0.ptr.as_ptr(), n);
                //@ close <IntoIter<T, A>>.own(t, self0);
                //@ close <std::option::Option<T>>.own(t, std::option::Option::None);
                return None;
            }
            //@ std::ptr::end_ref_NonNull(pr);
            //@ std::ptr::NonNull_place_to_ptr::<T>(&(*self).end);
            //@ assert n != 0;
            //@ mul_mono_l(1, n, std::mem::size_of::<T>());
            //@ array_split::<T>(self0.ptr.as_ptr(), n - 1);
            //@ foreach_take_drop(vs, n - 1);
            //@ open array::<T>(self0.ptr.as_ptr() + (n - 1), 1, drop(n - 1, vs));
            //@ open array::<T>(self0.ptr.as_ptr() + (n - 1) + 1, 0, _);
            //@ open foreach(drop(n - 1, vs), own::<T>(t));
            //@ open foreach(tail(drop(n - 1, vs)), own::<T>(t));
            // ignore-tidy-undocumented-unsafe
            let r = unsafe {
                self.end = self.end.sub(1);
                ptr::read(self.end)
            };
            //@ leak *(self0.ptr.as_ptr() + (n - 1)) |-> _;
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close into_iter_elems::<T>(t, self1.ptr.as_ptr(), n - 1);
            //@ close <IntoIter<T, A>>.own(t, self1);
            //@ let v = head(drop(n - 1, vs));
            //@ open own::<T>(t)(v);
            //@ close <std::option::Option<T>>.own(t, std::option::Option::Some(v));
            Some(r)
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
    fn advance_back_by(&mut self, n: usize) -> Result<(), NonZero<usize>>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <IntoIter<T, A>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <IntoIter<T, A>>.own(t, self1) &*& <std::result::Result<(), std::num::NonZero<usize>>>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?self1 &*& <IntoIter<T, A>>.own(t, self1);
    {
        //@ open <IntoIter<T, A>>.own(t, self0);
        //@ assert into_iter_elems::<T>(t, _, ?m);
        //@ into_iter_inv_facts::<T>(self0.ptr.as_ptr(), self0.end, m);
        //@ into_iter_len_eq::<T>(self0.ptr.as_ptr(), self0.end, m);
        //@ let k = begin_lifetime();
        //@ let self_ref = precreate_ref(self);
        //@ produce_type_interp::<T>();
        //@ begin_len_share::<T, A>(k, t, self_ref, m);
        //@ let fi = open_frac_borrow(k, ref_initialized_(self_ref), 1/2);
        //@ open [fi]ref_initialized_::<IntoIter<T, A>>(self_ref)();
        let step_size = self.len().min(n);
        //@ close [fi]ref_initialized_::<IntoIter<T, A>>(self_ref)();
        //@ close_frac_borrow(fi, ref_initialized_(self_ref));
        //@ assert [_]exists::<IntoIter<T, A>>(?it) &*& [_]frac_borrow(k, mk_points_to(self_ref, it));
        //@ len_share_value::<T, A>(k, self_ref, self0, it);
        //@ leak <(usize, std::option::Option<usize>)>.own(t, _);
        //@ end_lifetime(k);
        //@ end_len_share::<T, A>(self_ref);
        //@ leak type_interp::<T>();
        //@ open into_iter_elems::<T>(t, self0.ptr.as_ptr(), m);
        //@ assert array::<T>(_, _, ?vs);
        //@ assert step_size == if m < n { m } else { n };
        //@ open_points_to(self);
        //@ array_split(self0.ptr.as_ptr(), m - step_size);
        if T::IS_ZST {
            // SAFETY: same as for advance_by()
            self.end = self.end.wrapping_byte_sub(step_size);
            //@ ptr_wrapping_sub_u8_address(self0.end as *u8, step_size);
        } else {
            //@ mul_mono_l(m - step_size, m, std::mem::size_of::<T>());
            //@ mul_mono_l(step_size, m, std::mem::size_of::<T>());
            //@ mul_mono_l(1, std::mem::size_of::<T>(), step_size);
            // SAFETY: same as for advance_by()
            self.end = unsafe { self.end.sub(step_size) };
            //@ into_iter_inv_skip_back::<T>(self0.ptr.as_ptr(), self0.end, m, step_size);
        }
        let to_drop = if T::IS_ZST {
            // ZST may cause unalignment
            ptr::NonNull::<T>::dangling().as_ptr().cast_slice(step_size)
        } else {
            self.end.cast::<T>().cast_mut().cast_slice(step_size)
        };
        //@ close_points_to(self);
        //@ let sp = self;
        //@ assert points_to::<IntoIter<T, A>>(sp, ?self1);
        //@ assert self1.ptr == self0.ptr;
        //@ foreach_take_drop(vs, m - step_size);
        //@ close into_iter_elems::<T>(t, self1.ptr.as_ptr(), m - step_size);
        //@ close <IntoIter<T, A>>.own(t, self1);
        /*@
        if std::mem::size_of::<T>() == 0 {
            std::alloc::is_valid_layout_size_of_align_of::<T>();
            std::mem::Alignment_as_nonzero_usize_new(std::mem::align_of::<T>());
            div_rem_nonneg(std::mem::align_of::<T>(), std::mem::align_of::<T>());
            div_rem_nonneg_unique(std::mem::align_of::<T>(), std::mem::align_of::<T>(), 1, 0);
            zst_array_move::<T>(self0.ptr.as_ptr() + (m - step_size), to_drop as *T);
        }
        @*/
        //@ let kd = begin_lifetime();
        //@ array_borrow_at_lft::<T>(kd, to_drop as *T);
        //@ close_points_to_slice_at_lft(to_drop);
        //@ open_points_to_at_lft(to_drop, 1);
        //@ close <[T]>.own(t, slice_of_elems(drop(m - step_size, vs)));
        // SAFETY: same as for advance_by()
        unsafe {
            //@ on_unwind { leak close_points_to_at_lft_token(_, _, _, _) &*& points_to_(to_drop, _); }
            ptr::drop_in_place(to_drop);
        }
        //@ leak close_points_to_at_lft_token(_, _, _, _) &*& points_to_(to_drop, _);
        let r = match NonZero::new(n - step_size) {
            None => Ok(()),
            Some(left) => Err(left),
        };
        /*@
        match r {
            Result::Ok(u) => { close_tuple_0_own(t); }
            Result::Err(nz) => { std::num::close_NonZero_usize_own(t, nz); }
        }
        @*/
        //@ close <std::result::Result<(), std::num::NonZero<usize>>>.own(t, r);
        r
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A: Allocator> ExactSizeIterator for IntoIter<T, A> {
    fn is_empty(&self) -> bool {
        if T::IS_ZST {
            self.ptr.as_ptr() == self.end as *mut _
        } else {
            self.ptr == non_null!(self.end, T)
        }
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
