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

//@ use std::alloc::alloc_id_t;
//@ use std::option::Option;
//@ use vec::into_iter::IntoIter;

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
fix base_ptr<T, A>(v: IntoIter<T, A>) -> *T { v.buf.as_ptr() }
fix front_ptr<T, A>(v: IntoIter<T, A>) -> *T { v.ptr.as_ptr() }

// For a ZST, end encodes a length. Only ptr is used to read or drop T.
pred vec::into_iter::iter_range<T, A>(v: IntoIter<T, A>, front: usize, count: usize) =
    0 <= front &*& 0 <= count &*& front + count <= v.cap &*& v.cap <= usize::MAX &*&
    (v.end as pointer).metadata == pointer_metadata_none &*&
    if std::mem::size_of::<T>() == 0 {
        front == 0 &*& v.ptr == v.buf &*&
        0 <= v.end as usize &*& v.end as usize <= usize::MAX &*&
        count == std::num::wrapping_sub_usize(v.end as usize, front_ptr(v) as usize)
    } else {
        front_ptr(v) == base_ptr(v) + front &*& v.end == base_ptr(v) + (front + count) &*&
        pointer_within_limits(v.end) == true &*& v.cap * std::mem::size_of::<T>() <= isize::MAX
    };

pred vec::into_iter::iter_contents<T, A>(t: thread_id_t, v: IntoIter<T, A>, id: alloc_id_t, front: usize, values: list<T>) =
    vec::into_iter::iter_range(v, front, length(values)) &*&
    raw_vec::backing_allocation(t, v.alloc, id, base_ptr(v), v.cap) &*&
    raw_vec::spare_ranges(id, base_ptr(v), v.cap, front, front + length(values)) &*&
    array_at_lft(id.lft, front_ptr(v), length(values), values) &*&
    foreach(values, own(t));

// Empty element ranges do not establish alignment. Derive cursor alignment
// from the actual allocation base and Rust's element-size divisibility law.
lem iter_contents_aligned<T, A>(t: thread_id_t, v: IntoIter<T, A>, id: alloc_id_t, front: usize, values: list<T>)
    req vec::into_iter::iter_contents(t, v, id, front, values);
    ens vec::into_iter::iter_contents(t, v, id, front, values) &*&
        front_ptr(v) as usize % std::mem::align_of::<T>() == 0 &*&
        (std::mem::size_of::<T>() == 0 || v.end as usize % std::mem::align_of::<T>() == 0);
{
    open vec::into_iter::iter_contents(t, v, id, front, values);
    open vec::into_iter::iter_range(v, front, length(values));
    open raw_vec::backing_allocation(t, v.alloc, id, base_ptr(v), v.cap);
    open raw_vec::backing_block(id, base_ptr(v), v.cap);
    if std::mem::size_of::<T>() != 0 {
        vec::aligned_element_offset(base_ptr(v), front);
        vec::aligned_element_offset(base_ptr(v), front + length(values));
    }
    close raw_vec::backing_block(id, base_ptr(v), v.cap);
    close raw_vec::backing_allocation(t, v.alloc, id, base_ptr(v), v.cap);
    close vec::into_iter::iter_range(v, front, length(values));
    close vec::into_iter::iter_contents(t, v, id, front, values);
}

// Retiring an iterator after moving or dropping its elements needs the allocation
// and backing storage. Element destructor permissions are already gone.
pred iter_to_deallocate<T, A>(t: thread_id_t, v: IntoIter<T, A>, id: alloc_id_t, front: usize, count: usize) =
    vec::into_iter::iter_range(v, front, count) &*&
    raw_vec::backing_allocation(t, v.alloc, id, base_ptr(v), v.cap) &*&
    raw_vec::spare_ranges(id, base_ptr(v), v.cap, front, front + count) &*&
    array_at_lft_(id.lft, front_ptr(v), count, _);

pred<T, A> <vec::into_iter::IntoIter<T, A>>.own(t, v) = vec::into_iter::iter_contents(t, v, ?id, ?front, ?values);

pred_ctor iter_elements_at_lft<T>(k: lifetime_t, t: thread_id_t, p: *T, count: usize)() =
    array_at_lft(k, p, count, ?values) &*& foreach(values, own(t));

lem share_iter_elements<T>(k: lifetime_t, k0: lifetime_t, t: thread_id_t, p: *T, count: usize)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*&
        full_borrow(k, iter_elements_at_lft(k0, t, p, count)) &*& lifetime_inclusion(k, k0) == true;
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]array_share(k, t, p, count);
{
    let next = p;
    let remaining = count;
    while true
        req type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*&
            full_borrow(k, iter_elements_at_lft(k0, t, next, remaining));
        ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]array_share(k, t, old_next, old_remaining);
        decreases remaining;
    {
        let elements = iter_elements_at_lft(k0, t, next, remaining);
        if remaining == 0 {
            leak full_borrow(k, elements);
            close array_share(k, t, next, 0);
            leak array_share(k, t, next, 0);
            break;
        }
        let klong = open_full_borrow_strong_m(k, elements, q);
        open iter_elements_at_lft::<T>(k0, t, next, remaining)();
        assert array_at_lft(k0, next, remaining, ?values);
        vec::open_owned_head(k0, t, next, remaining, values);
        let first = full_borrow_content_at_lft::<T>(k0, t, next);
        let rest = iter_elements_at_lft::<T>(k0, t, next + 1, remaining - 1);
        close full_borrow_content_at_lft::<T>(k0, t, next)();
        close iter_elements_at_lft::<T>(k0, t, next + 1, remaining - 1)();
        close sep(first, rest)();
        produce_lem_ptr_chunk full_borrow_convert_strong(True, sep(first, rest), klong, elements)() {
            open sep(first, rest)();
            open full_borrow_content_at_lft::<T>(k0, t, next)();
            open iter_elements_at_lft::<T>(k0, t, next + 1, remaining - 1)();
            assert points_to_at_lft(k0, next, ?value);
            assert foreach(?tail_values, own(t));
            close own::<T>(t)(value);
            close foreach(cons(value, tail_values), own(t));
            close iter_elements_at_lft::<T>(k0, t, next, remaining)();
        } {
            close_full_borrow_strong_m(klong, elements, sep(first, rest));
            full_borrow_mono(klong, k, sep(first, rest));
        }
        full_borrow_split_m(k, first, rest);
        next = next + 1;
        remaining = remaining - 1;
        recursive_call();
        full_borrow_at_lft_to_full_borrow(k, k0, t, old_next);
        share_full_borrow_m(k, t, old_next);
        close array_share(k, t, old_next, old_remaining);
        leak array_share(k, t, old_next, old_remaining);
    }
}

lem iter_array_share_mono<T>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, p: *T, count: usize)
    req [_]array_share(k, t, p, count) &*& type_interp::<T>() &*& lifetime_inclusion(k1, k) == true;
    ens type_interp::<T>() &*& [_]array_share(k1, t, p, count);
{
    open array_share(k, t, p, count);
    if count != 0 {
        share_mono(k, k1, t, p);
        iter_array_share_mono(k, k1, t, p + 1, count - 1);
    }
    close array_share(k1, t, p, count);
    leak array_share(k1, t, p, count);
}

lem iter_array_sync<T>(k: lifetime_t, t: thread_id_t, t1: thread_id_t, p: *T, count: usize)
    req [_]array_share(k, t, p, count) &*& type_interp::<T>() &*& is_Sync(typeid(T)) == true;
    ens type_interp::<T>() &*& [_]array_share(k, t1, p, count);
{
    open array_share(k, t, p, count);
    if count != 0 {
        Sync::sync::<T>(k, t, t1, p);
        iter_array_sync(k, t, t1, p + 1, count - 1);
    }
    close array_share(k, t1, p, count);
    leak array_share(k, t1, p, count);
}

pred_ctor ch24_offset_extent<T>(id: alloc_id_t, base: *T, cap: usize)(;) =
    raw_vec::backing_block(id, base, cap);

pred<T, A> <vec::into_iter::IntoIter<T, A>>.share(k, t, l) =
    exists::<IntoIter<T, A>>(?v) &*&
    exists::<alloc_id_t>(?id) &*&
    [_]frac_borrow(k, mk_points_to(l, v)) &*&
    [_]frac_borrow(k, ch24_offset_extent(id, base_ptr(v), v.cap)) &*&
    [_]vec::into_iter::iter_range(v, ?front, ?count) &*&
    [_]array_share(k, t, front_ptr(v), count) &*&
    front_ptr(v) as usize % std::mem::align_of::<T>() == 0;

lem ch24_augmented_share_if_lifetimes<T, A>(k: lifetime_t, t: thread_id_t, l: *IntoIter<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        full_borrow(k, vec::into_iter::IntoIter_full_borrow_content::<T, A>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l &*&
        lifetime_inclusion(k, lft_of_type::<A>()) == true &*& lifetime_inclusion(k, lft_of_type::<T>()) == true;
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        [_]vec::into_iter::IntoIter_share::<T, A>(k, t, l) &*& [q]lifetime_token(k);
{
    let original = vec::into_iter::IntoIter_full_borrow_content::<T, A>(t, l);
    open_full_borrow_strong_m_(k, original);
    open vec::into_iter::IntoIter_full_borrow_content::<T, A>(t, l)();
    assert *l |-> ?v;
    open vec::into_iter::IntoIter_own::<T, A>(t, v);
    assert vec::into_iter::iter_contents(t, v, ?id, ?front, ?values);
    iter_contents_aligned(t, v, id, front, values);
    open vec::into_iter::iter_contents(t, v, id, front, values);
    let count = length(values);
    let p = front_ptr(v);
    vec::initialized_segment_aligned(id.lft, p, values);
    open raw_vec::backing_allocation(t, v.alloc, id, base_ptr(v), v.cap);
    std::alloc::Allocator_inv();
    let extent = ch24_offset_extent(id, base_ptr(v), v.cap);
    close ch24_offset_extent::<T>(id, base_ptr(v), v.cap)();
    lifetime_inclusion_trans(k, lft_of_type::<A>(), id.lft);
    let snapshot = mk_points_to(l, v);
    let elements = iter_elements_at_lft(id.lft, t, p, count);
    close mk_points_to::<IntoIter<T, A>>(l, v)();
    close iter_elements_at_lft::<T>(id.lft, t, p, count)();
    close sep(elements, extent)();
    close sep(snapshot, sep(elements, extent))();
    open vec::into_iter::iter_range(v, front, count);
    close vec::into_iter::iter_range(v, front, count);
    close vec::into_iter::iter_range(v, front, count);
    leak vec::into_iter::iter_range(v, front, count);
    {
        pred Remainder() =
            vec::into_iter::iter_range(v, front, count) &*&
            std::alloc::Allocator(t, v.alloc, id) &*&
            raw_vec::spare_ranges(id, base_ptr(v), v.cap, front, front + count);
        close Remainder();
        produce_lem_ptr_chunk restore_full_borrow_(Remainder, sep(snapshot, sep(elements, extent)), original)() {
            open Remainder();
            open sep(snapshot, sep(elements, extent))();
            open sep(elements, extent)();
            open ch24_offset_extent::<T>(id, base_ptr(v), v.cap)();
            close raw_vec::backing_allocation(t, v.alloc, id, base_ptr(v), v.cap);
            open iter_elements_at_lft::<T>(id.lft, t, p, count)();
            assert array_at_lft(id.lft, p, count, ?restored);
            close vec::into_iter::iter_contents(t, v, id, front, restored);
            close vec::into_iter::IntoIter_own::<T, A>(t, v);
            open mk_points_to::<IntoIter<T, A>>(l, v)();
            open_points_to(l);
            close vec::into_iter::IntoIter_full_borrow_content::<T, A>(t, l)();
        } {
            close_full_borrow_strong_m_();
        }
    }
    full_borrow_split_m(k, snapshot, sep(elements, extent));
    full_borrow_split_m(k, elements, extent);
    full_borrow_into_frac_m(k, extent);
    full_borrow_into_frac_m(k, snapshot);
    share_iter_elements(k, id.lft, t, p, count);
    close exists(v);
    close exists(id);
    close vec::into_iter::IntoIter_share::<T, A>(k, t, l);
    leak vec::into_iter::IntoIter_share::<T, A>(k, t, l);
}

lem vec::into_iter::IntoIter_share_full<T, A>(k: lifetime_t, t: thread_id_t, l: *IntoIter<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        full_borrow(k, vec::into_iter::IntoIter_full_borrow_content::<T, A>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        [_]vec::into_iter::IntoIter_share::<T, A>(k, t, l) &*& [q]lifetime_token(k);
{
    assume(lifetime_inclusion(k, lft_of_type::<T>()) && lifetime_inclusion(k, lft_of_type::<A>()));
    let original = vec::into_iter::IntoIter_full_borrow_content::<T, A>(t, l);
    open_full_borrow_strong_m_(k, original);
    open vec::into_iter::IntoIter_full_borrow_content::<T, A>(t, l)();
    assert *l |-> ?v;
    open vec::into_iter::IntoIter_own::<T, A>(t, v);
    assert vec::into_iter::iter_contents(t, v, ?id, ?front, ?values);
    iter_contents_aligned(t, v, id, front, values);
    open vec::into_iter::iter_contents(t, v, id, front, values);
    let count = length(values);
    let p = front_ptr(v);
    vec::initialized_segment_aligned(id.lft, p, values);
    open raw_vec::backing_allocation(t, v.alloc, id, base_ptr(v), v.cap);
    std::alloc::Allocator_inv();
    let extent = ch24_offset_extent(id, base_ptr(v), v.cap);
    close ch24_offset_extent::<T>(id, base_ptr(v), v.cap)();
    lifetime_inclusion_trans(k, lft_of_type::<A>(), id.lft);
    let snapshot = mk_points_to(l, v);
    let elements = iter_elements_at_lft(id.lft, t, p, count);
    close mk_points_to::<IntoIter<T, A>>(l, v)();
    close iter_elements_at_lft::<T>(id.lft, t, p, count)();
    close sep(elements, extent)();
    close sep(snapshot, sep(elements, extent))();
    open vec::into_iter::iter_range(v, front, count);
    close vec::into_iter::iter_range(v, front, count);
    close vec::into_iter::iter_range(v, front, count);
    leak vec::into_iter::iter_range(v, front, count);
    {
        pred Remainder() =
            vec::into_iter::iter_range(v, front, count) &*&
            std::alloc::Allocator(t, v.alloc, id) &*&
            raw_vec::spare_ranges(id, base_ptr(v), v.cap, front, front + count);
        close Remainder();
        produce_lem_ptr_chunk restore_full_borrow_(Remainder, sep(snapshot, sep(elements, extent)), original)() {
            open Remainder();
            open sep(snapshot, sep(elements, extent))();
            open sep(elements, extent)();
            open ch24_offset_extent::<T>(id, base_ptr(v), v.cap)();
            close raw_vec::backing_allocation(t, v.alloc, id, base_ptr(v), v.cap);
            open iter_elements_at_lft::<T>(id.lft, t, p, count)();
            assert array_at_lft(id.lft, p, count, ?restored);
            close vec::into_iter::iter_contents(t, v, id, front, restored);
            close vec::into_iter::IntoIter_own::<T, A>(t, v);
            open mk_points_to::<IntoIter<T, A>>(l, v)();
            open_points_to(l);
            close vec::into_iter::IntoIter_full_borrow_content::<T, A>(t, l)();
        } {
            close_full_borrow_strong_m_();
        }
    }
    full_borrow_split_m(k, snapshot, sep(elements, extent));
    full_borrow_split_m(k, elements, extent);
    full_borrow_into_frac_m(k, extent);
    full_borrow_into_frac_m(k, snapshot);
    share_iter_elements(k, id.lft, t, p, count);
    close exists(v);
    close exists(id);
    close vec::into_iter::IntoIter_share::<T, A>(k, t, l);
    leak vec::into_iter::IntoIter_share::<T, A>(k, t, l);
}

lem vec::into_iter::IntoIter_share_mono<T, A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *IntoIter<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        [_]vec::into_iter::IntoIter_share::<T, A>(k, t, l) &*& lifetime_inclusion(k1, k) == true;
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]vec::into_iter::IntoIter_share::<T, A>(k1, t, l);
{
    open vec::into_iter::IntoIter_share::<T, A>(k, t, l);
    assert [_]exists::<IntoIter<T, A>>(?v);
    assert [_]exists::<alloc_id_t>(?id);
    frac_borrow_mono(k, k1, mk_points_to(l, v));
    frac_borrow_mono(k, k1, ch24_offset_extent(id, base_ptr(v), v.cap));
    assert [_]array_share(k, t, front_ptr(v), ?count);
    iter_array_share_mono(k, k1, t, front_ptr(v), count);
    close exists(v);
    close exists(id);
    close vec::into_iter::IntoIter_share::<T, A>(k1, t, l);
    leak vec::into_iter::IntoIter_share::<T, A>(k1, t, l);
}

lem vec::into_iter::IntoIter_sync<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Sync(typeid(IntoIter<T, A>)) == true &*&
        [_]vec::into_iter::IntoIter_share::<T, A>(?k, ?t, ?l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]vec::into_iter::IntoIter_share::<T, A>(k, t1, l);
{
    open vec::into_iter::IntoIter_share::<T, A>(k, t, l);
    assert [_]exists::<IntoIter<T, A>>(?v);
    assert [_]array_share(k, t, front_ptr(v), ?count);
    iter_array_sync(k, t, t1, front_ptr(v), count);
    assert [_]exists::<alloc_id_t>(?id);
    close exists(v);
    close exists(id);
    close vec::into_iter::IntoIter_share::<T, A>(k, t1, l);
    leak vec::into_iter::IntoIter_share::<T, A>(k, t1, l);
}

lem vec::into_iter::init_ref_IntoIter<T, A>(l: *IntoIter<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& ref_init_perm(l, ?src) &*&
        [_]vec::into_iter::IntoIter_share::<T, A>(?k, ?t, src) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*&
        [_]vec::into_iter::IntoIter_share::<T, A>(k, t, l) &*& [_]frac_borrow(k, ref_initialized_(l));
{
    open vec::into_iter::IntoIter_share::<T, A>(k, t, src);
    assert [_]exists::<IntoIter<T, A>>(?v);
    let from = mk_points_to(src, v);
    let to = mk_points_to(l, v);
    open_frac_borrow_strong__m(k, from, q);
    open [?f]mk_points_to::<IntoIter<T, A>>(src, v)();
    init_ref_readonly(l, 1/2);
    close [f/2]mk_points_to::<IntoIter<T, A>>(l, v)();
    close scaledp(f/2, to)();
    close ref_initialized_::<IntoIter<T, A>>(l)();
    let combined = sep_(scaledp(f/2, to), ref_initialized_(l));
    close sep_(scaledp(f/2, to), ref_initialized_(l))();
    {
        pred Source() = ref_readonly_end_token(l, src, f/2) &*& [f/2](*src |-> v);
        close Source();
        produce_lem_ptr_chunk restore_frac_borrow(Source, combined, f, from)() {
            open Source();
            open sep_(scaledp(f/2, to), ref_initialized_(l))();
            open scaledp(f/2, to)();
            open [f/2]mk_points_to::<IntoIter<T, A>>(l, v)();
            open ref_initialized_::<IntoIter<T, A>>(l)();
            end_ref_readonly(l);
            close [f]mk_points_to::<IntoIter<T, A>>(src, v)();
        } {
            close_frac_borrow_strong__m();
        }
    }
    full_borrow_into_frac_m(k, combined);
    frac_borrow_split(k, scaledp(f/2, to), ref_initialized_(l));
    frac_borrow_implies_scaled(k, f/2, to);
    assert [_]exists::<alloc_id_t>(?id);
    close exists(v);
    close exists(id);
    close vec::into_iter::IntoIter_share::<T, A>(k, t, l);
    leak vec::into_iter::IntoIter_share::<T, A>(k, t, l);
}

lem vec::into_iter::IntoIter_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true &*&
        vec::into_iter::IntoIter_own::<T0, A0>(?t, ?v);
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        vec::into_iter::IntoIter_own::<T1, A1>(t, vec::into_iter::IntoIter::<T1, A1> {
            buf: upcast(v.buf), cap: v.cap, alloc: upcast(v.alloc), ptr: upcast(v.ptr), end: v.end as *T1
        });
{
    open vec::into_iter::IntoIter_own::<T0, A0>(t, v);
    open vec::into_iter::iter_contents(t, v, ?id, ?front, ?values);
    open vec::into_iter::iter_range(v, front, length(values));
    open raw_vec::backing_allocation(t, v.alloc, id, base_ptr(v), v.cap);
    open raw_vec::backing_block(id, base_ptr(v), v.cap);
    open raw_vec::spare_ranges(id, base_ptr(v), v.cap, front, front + length(values));
    raw_vec::subtype_layout::<T0, T1>();
    std::ptr::NonNull_upcast::<T0, T1>(v.buf);
    std::ptr::NonNull_upcast::<T0, T1>(v.ptr);
    let out = vec::into_iter::IntoIter::<T1, A1> {
        buf: upcast(v.buf), cap: v.cap, alloc: upcast(v.alloc), ptr: upcast(v.ptr), end: v.end as *T1
    };
    std::alloc::Allocator_upcast::<A0, A1>(v.alloc);
    vec::upcast_prefix::<T0, T1>(front_ptr(v), values, t);
    assert array_at_lft(id.lft, front_ptr(out), length(values), ?converted);
    if std::mem::size_of::<T0>() != 0 {
        let back = front + length(values);
        array_at_lft__to_u8s_at_lft_(base_ptr(v), front);
        u8s_at_lft__to_array_at_lft_(base_ptr(out), front);
        vec::aligned_element_offset(base_ptr(v), back);
        array_at_lft__to_u8s_at_lft_(base_ptr(v) + back, v.cap - back);
        u8s_at_lft__to_array_at_lft_(base_ptr(out) + back, v.cap - back);
    }
    close raw_vec::backing_block(id, base_ptr(out), out.cap);
    close raw_vec::backing_allocation(t, out.alloc, id, base_ptr(out), out.cap);
    close raw_vec::spare_ranges(id, base_ptr(out), out.cap, front, front + length(converted));
    close vec::into_iter::iter_range(out, front, length(converted));
    close vec::into_iter::iter_contents(t, out, id, front, converted);
    close vec::into_iter::IntoIter_own::<T1, A1>(t, out);
}

lem vec::into_iter::IntoIter_send<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        is_Send(typeid(vec::into_iter::IntoIter<T, A>)) == true &*& vec::into_iter::IntoIter_own::<T, A>(?t, ?v);
    ens type_interp::<T>() &*& type_interp::<A>() &*& vec::into_iter::IntoIter_own::<T, A>(t1, v);
{
    open vec::into_iter::IntoIter_own::<T, A>(t, v);
    open vec::into_iter::iter_contents(t, v, ?id, ?front, ?values);
    open raw_vec::backing_allocation(t, v.alloc, id, base_ptr(v), v.cap);
    std::alloc::Allocator_send(t1, v.alloc);
    vec::send_prefix(values, t, t1);
    close raw_vec::backing_allocation(t1, v.alloc, id, base_ptr(v), v.cap);
    close vec::into_iter::iter_contents(t1, v, id, front, values);
    close vec::into_iter::IntoIter_own::<T, A>(t1, v);
}

// Borrowing try_fold retains the same allocation and allocator on every return.
// A safe callback or Try call may consume its arguments and unwind, but gets
// no ownership of this receiver. Only an owned prefix may leave the iterator.
pred try_fold_recovery<T, A>(t: thread_id_t, receiver: *IntoIter<T, A>,
    entry: IntoIter<T, A>, id: alloc_id_t, first: usize, before: list<T>) =
    *receiver |-> ?current &*& current.buf == entry.buf &*&
    current.cap == entry.cap &*& current.alloc == entry.alloc &*&
    exists::<usize>(?consumed) &*& 0 <= consumed &*& consumed <= length(before) &*&
    vec::into_iter::iter_contents(t, current, id,
        if std::mem::size_of::<T>() == 0 { 0 } else { first + consumed },
        drop(consumed, before));

lem iter_range_equal<T, A>(v: IntoIter<T, A>, front: usize, count: usize)
    req [?f]vec::into_iter::iter_range(v, front, count);
    ens [f]vec::into_iter::iter_range(v, front, count) &*&
        (v.end as usize == front_ptr(v) as usize) == (count == 0);
{
    open [f]vec::into_iter::iter_range(v, front, count);
    std::ptr::NonNull_Sized_as_ptr(v.ptr);
    if std::mem::size_of::<T>() == 0 {
        std::ptr::NonNull_as_ptr_as_usize_nonzero(v.ptr);
    } else if count != 0 {
        std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
        mul_mono_l(1, count, std::mem::size_of::<T>());
    }
    close [f]vec::into_iter::iter_range(v, front, count);
}

lem iter_lifetime<T, A>(t: thread_id_t, alloc: A, id: alloc_id_t, p: *T, cap: usize)
    req raw_vec::backing_allocation(t, alloc, id, p, cap);
    ens raw_vec::backing_allocation(t, alloc, id, p, cap) &*& lifetime_inclusion(lft_of_type::<A>(), id.lft) == true &*&
        p as usize != 0 &*& p as usize % std::mem::align_of::<T>() == 0;
{
    open raw_vec::backing_allocation(t, alloc, id, p, cap);
    open raw_vec::backing_block(id, p, cap);
    std::alloc::Allocator_inv();
    close raw_vec::backing_block(id, p, cap);
    close raw_vec::backing_allocation(t, alloc, id, p, cap);
}

lem iter_element_layout<T>()
    req true;
    ens 0 <= std::mem::size_of::<T>() &*& std::mem::size_of::<T>() <= isize::MAX;
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    div_rem_nonneg(isize::MAX, std::mem::align_of::<T>());
}

// The caller keeps the old allocation after the drop glue consumes its
// elements. The slice storage is returned separately.
pred retired_allocation<T>(id: alloc_id_t, base: *T, cap: usize, front: usize, count: usize, p: *[T]) =
    raw_vec::backing_block(id, base, cap) &*& raw_vec::spare_ranges(id, base, cap, front, front + count) &*&
    p as *T == base + front &*& p.len() == count;

pred reset_iterator<T, A>(t: thread_id_t, p: *IntoIter<T, A>, alloc: A, id: alloc_id_t) =
    *p |-> ?v &*& vec::into_iter::iter_contents(t, v, id, 0, []) &*&
    v.alloc == alloc &*& v.cap == 0 &*&
    base_ptr(v) == std::mem::align_of::<T>() as *T &*& v.ptr == v.buf &*& v.end == base_ptr(v);

lem front_slot<T>(t: thread_id_t, k: lifetime_t, p: *T, values: list<T>)
    req array_at_lft(k, p, length(values), values) &*& foreach(values, own(t)) &*& 0 < length(values);
    ens points_to_at_lft(k, p, head(values)) &*& <T>.own(t, head(values)) &*&
        array_at_lft(k, p + 1, length(values) - 1, tail(values)) &*& foreach(tail(values), own(t)) &*&
        length(tail(values)) == length(values) - 1;
{
    drop_n_plus_one(0, values);
    vec::open_owned_head(k, t, p, length(values), values);
}

lem extend_prefix<T>(id: alloc_id_t, base: *T, front: usize, v: T)
    req array_at_lft_(id.lft, base, front, ?before) &*& points_to_at_lft(id.lft, base + front, v) &*&
        pointer_within_limits(base + (front + 1)) == true;
    ens array_at_lft_(id.lft, base, front + 1, append(before, [some(v)]));
{
    open points_to_at_lft(id.lft, base + front, v);
    close array_at_lft_::<T>(id.lft, base + (front + 1), 0, []);
    close array_at_lft_(id.lft, base + front, 1, [some(v)]);
    vec::join_spare_segments(id.lft, base, front, 1, before, [some(v)]);
}

lem extend_suffix<T>(id: alloc_id_t, base: *T, back: usize, cap: usize, v: T)
    req 0 < back &*& back <= cap &*& array_at_lft_(id.lft, base + back, cap - back, ?after) &*&
        points_to_at_lft(id.lft, base + (back - 1), v) &*&
        pointer_within_limits(base + (back - 1)) == true;
    ens array_at_lft_(id.lft, base + (back - 1), cap - back + 1, cons(some(v), after));
{
    open points_to_at_lft(id.lft, base + (back - 1), v);
    close array_at_lft_(id.lft, base + (back - 1), cap - back + 1, cons(some(v), after));
}

lem rebase_zst_segment<T>(k: lifetime_t, source: *T, destination: *T, values: list<T>)
    req array_at_lft(k, source, length(values), values) &*& std::mem::size_of::<T>() == 0 &*&
        pointer_within_limits(destination) == true &*& destination as usize % std::mem::align_of::<T>() == 0;
    ens array_at_lft(k, destination, length(values), values);
{
    let count = length(values);
    if count == 0 {
        open array_at_lft(k, source, count, values);
        close array_at_lft(k, destination, 0, []);
    } else {
        array_at_lft_to_array_at_lft_(source);
        array_at_lft__to_u8s_at_lft_(source, count);
        open array_at_lft_::<u8>(k, source as *u8, 0, _);
        close array_at_lft_::<u8>(k, destination as *u8, 0, []);
        u8s_at_lft__to_array_at_lft_(destination, count);
        array_at_lft__to_array_at_lft(destination, values);
    }
}

// Moving a ZST changes logical ownership even though no bytes move.
// This transports exactly the input list: no Copy assumption or duplication.
lem ch24_move_zst_segment<T>(k0: lifetime_t, k1: lifetime_t, t: thread_id_t,
    source: *T, destination: *T, values: list<T>)
    req array_at_lft(k0, source, length(values), values) &*& foreach(values, own(t)) &*&
        array_at_lft_(k1, destination, length(values), _) &*& std::mem::size_of::<T>() == 0 &*&
        destination as usize % std::mem::align_of::<T>() == 0;
    ens array_at_lft_(k0, source, length(values), map(some, values)) &*&
        array_at_lft(k1, destination, length(values), values) &*& foreach(values, own(t));
{
    let count = length(values);
    if count == 0 {
        open array_at_lft(k0, source, 0, values);
        open array_at_lft_(k1, destination, 0, _);
        close array_at_lft_::<T>(k0, source, 0, []);
        close array_at_lft::<T>(k1, destination, 0, []);
    } else {
        array_at_lft_to_array_at_lft_(source);
        array_at_lft__to_u8s_at_lft_(source, count);
        open array_at_lft_::<u8>(k0, source as *u8, 0, _);
        close array_at_lft_::<u8>(k0, source as *u8, 0, []);
        u8s_at_lft__to_array_at_lft_(source, count);
        array_at_lft__to_u8s_at_lft_(destination, count);
        open array_at_lft_::<u8>(k1, destination as *u8, 0, _);
        close array_at_lft_::<u8>(k1, destination as *u8, 0, []);
        u8s_at_lft__to_array_at_lft_(destination, count);
        array_at_lft__to_array_at_lft(destination, values);
    }
}

pred_ctor ch24_initialized_maybe_uninit<T>(t: thread_id_t)(m: std::mem::MaybeUninit<T>) =
    match m.inner() {
        none => false,
        some(v) => <T>.own(t, v)
    };

// The destination is the actual MaybeUninit element storage used by next_chunk.
// This consumes one existing T ownership per initialized destination slot.
lem ch24_move_zst_to_maybeuninit<T>(k: lifetime_t, t: thread_id_t,
    source: *T, destination: *std::mem::MaybeUninit<T>, values: list<T>)
    req array_at_lft(k, source, length(values), values) &*& foreach(values, own(t)) &*&
        array(destination, length(values), _) &*& std::mem::size_of::<T>() == 0;
    ens array_at_lft_(k, source, length(values), map(some, values)) &*&
        array(destination, length(values), map(std::mem::MaybeUninit::new, values)) &*&
        foreach(map(std::mem::MaybeUninit::new, values), ch24_initialized_maybe_uninit::<T>(t));
{
    open array_at_lft(k, source, length(values), values);
    open array(destination, length(values), _);
    open foreach(values, own(t));
    match values {
        nil => {
            close array_at_lft_::<T>(k, source, 0, []);
            close array::<std::mem::MaybeUninit<T>>(destination, 0, []);
            close foreach::<std::mem::MaybeUninit<T>>([], ch24_initialized_maybe_uninit::<T>(t));
        }
        cons(v, vs) => {
            open points_to_at_lft(k, source, v);
            to_u8s__at_lft(source);
            open array_at_lft_::<u8>(k, source as *u8, 0, _);
            close array_at_lft_::<u8>(k, source as *u8, 0, []);
            from_u8s__at_lft(source);
            std::mem::open_MaybeUninit(destination);
            to_u8s_(destination as *T);
            open array_::<u8>(destination as *u8, 0, _);
            close array_::<u8>(destination as *u8, 0, []);
            from_u8s_(destination as *T);
            close points_to(destination as *T, v);
            std::mem::close_MaybeUninit(destination);
            open own::<T>(t)(v);
            close ch24_initialized_maybe_uninit::<T>(t)(std::mem::MaybeUninit::new(v));
            ch24_move_zst_to_maybeuninit(k, t, source + 1, destination + 1, vs);
            close array_at_lft_(k, source, length(values), map(some, values));
            close array(destination, length(values), map(std::mem::MaybeUninit::new, values));
            close foreach(map(std::mem::MaybeUninit::new, values), ch24_initialized_maybe_uninit::<T>(t));
        }
    }
}

// Elementary MaybeUninit list/storage adapters adapted from C16 PR #837,
// copied.rs at 9eee70cf; no Copy-specific ZST lemmas are imported.
lem ch24_open_array_maybeuninit<T>(p: *std::mem::MaybeUninit<T>, n: usize)
    req array::<std::mem::MaybeUninit<T>>(p, n, ?elems);
    ens array_::<T>(p as *T, n, _);
{
    open array::<std::mem::MaybeUninit<T>>(p, n, elems);
    if n == 0 {
        close array_::<T>(p as *T, 0, nil);
    } else {
        std::mem::open_MaybeUninit::<T>(p);
        ch24_open_array_maybeuninit::<T>(p + 1, n - 1);
        close array_::<T>(p as *T, n, _);
    }
}

lem ch24_close_array_maybeuninit<T>(p: *std::mem::MaybeUninit<T>, n: usize)
    req array::<T>(p as *T, n, ?vs);
    ens array::<std::mem::MaybeUninit<T>>(p, n, map(std::mem::MaybeUninit::new, vs));
{
    open array::<T>(p as *T, n, vs);
    if n == 0 {
        close array::<std::mem::MaybeUninit<T>>(p, 0, nil);
    } else {
        std::mem::close_MaybeUninit::<T>(p);
        ch24_close_array_maybeuninit::<T>(p + 1, n - 1);
        close array::<std::mem::MaybeUninit<T>>(p, n, _);
    }
}

lem ch24_own_into_maybeuninit<T>(vs: list<T>, t: thread_id_t)
    req foreach(vs, own::<T>(t));
    ens foreach(map(std::mem::MaybeUninit::new, vs), ch24_initialized_maybe_uninit::<T>(t));
{
    open foreach(vs, own::<T>(t));
    match vs {
        nil => { close foreach(nil, ch24_initialized_maybe_uninit::<T>(t)); }
        cons(v, rest) => {
            open own::<T>(t)(v);
            close ch24_initialized_maybe_uninit::<T>(t)(std::mem::MaybeUninit::new(v));
            ch24_own_into_maybeuninit::<T>(rest, t);
            close foreach(map(std::mem::MaybeUninit::new, vs), ch24_initialized_maybe_uninit::<T>(t));
        }
    }
}


// Preserve the actual stack object while exposing Rust array alignment.
lem ch24_array_value_aligned<T, N>(p: *[T; N])
    req *p |-> ?value;
    ens *p |-> value &*& p as usize % std::mem::align_of::<T>() == 0;
{
    open points_to(p, value);
    to_u8s_(p);
    from_u8s_(p);
    close points_to(p, value);
}

// Stock storage conversions with explicit fractions to retain a witness.
lem ch24_array_to_value_fraction<T, N>(p: *[T; N], f: real)
    req [f](p as *T)[..int_of_const(typeid(N))] |-> ?values &*&
        (0 < int_of_const(typeid(N)) || p as usize % std::mem::align_of::<T>() == 0);
    ens [f](*p |-> Array_of_elems::<T, N>(values));
{
    array_to_Array::<T, N>(p);
}
lem ch24_value_to_array_fraction<T, N>(p: *[T; N], f: real)
    req [f](*p |-> ?value);
    ens [f](p as *T)[..int_of_const(typeid(N))] |-> Array_elems::<T, N>(value);
{
    Array_to_array::<T, N>(p);
}

// Derive the round trip from stock storage conversions and precision.
lem ch24_array_to_value<T, N>(p: *[T; N])
    req (p as *T)[..int_of_const(typeid(N))] |-> ?values &*&
        (0 < int_of_const(typeid(N)) || p as usize % std::mem::align_of::<T>() == 0);
    ens *p |-> ?value &*& Array_elems::<T, N>(value) == values;
{
    ch24_array_to_value_fraction::<T, N>(p, 1/2);
    ch24_value_to_array_fraction::<T, N>(p, 1/4);
    merge_fractions array(p as *T, int_of_const(typeid(N)), _);
    ch24_array_to_value_fraction::<T, N>(p, 3/4);
    merge_fractions points_to(p, _);
}

lem ch24_initialized_to_standard<T>(t: thread_id_t, ms: list<std::mem::MaybeUninit<T>>)
    req foreach(ms, ch24_initialized_maybe_uninit::<T>(t));
    ens foreach(ms, std::array::partial_array_initialized::<T>(t));
{
    open foreach(ms, ch24_initialized_maybe_uninit::<T>(t));
    match ms {
        nil => { close foreach(ms, std::array::partial_array_initialized::<T>(t)); }
        cons(m, rest) => {
            open ch24_initialized_maybe_uninit::<T>(t)(m);
            close std::array::partial_array_initialized::<T>(t)(m);
            ch24_initialized_to_standard(t, rest);
            close foreach(ms, std::array::partial_array_initialized::<T>(t));
        }
    }
}

lem join_unowned_buffer<T, A>(t: thread_id_t, v: IntoIter<T, A>, id: alloc_id_t, front: usize, count: usize)
    req iter_to_deallocate(t, v, id, front, count);
    ens raw_vec::backing_allocation(t, v.alloc, id, base_ptr(v), v.cap) &*&
        array_at_lft_(id.lft, base_ptr(v), if std::mem::size_of::<T>() == 0 { usize::MAX } else { v.cap }, _);
{
    open iter_to_deallocate(t, v, id, front, count);
    open vec::into_iter::iter_range(v, front, count);
    let base = base_ptr(v);
    let p = front_ptr(v);
    let size = std::mem::size_of::<T>();
    let end = front + count;
    assert array_at_lft_(id.lft, p, count, ?mid);
    open raw_vec::spare_ranges(id, base, v.cap, front, end);
    if size == 0 {
        iter_lifetime(t, v.alloc, id, base, v.cap);
        array_at_lft__to_u8s_at_lft_(base, count);
        u8s_at_lft__to_array_at_lft_(base, usize::MAX);
    } else {
        assert array_at_lft_(id.lft, base + end, v.cap - end, ?after);
        assert array_at_lft_(id.lft, base, front, ?before);
        vec::join_spare_segments(id.lft, p, count, v.cap - end, mid, after);
        vec::join_spare_segments(id.lft, base, front, v.cap - front, before, append(mid, after));
    }
}

lem empty_range_at_base<T, A>(t: thread_id_t, v: IntoIter<T, A>, id: alloc_id_t, front: usize)
    req vec::into_iter::iter_contents(t, v, id, front, []);
    ens vec::into_iter::iter_range(v, front, 0) &*& raw_vec::backing_allocation(t, v.alloc, id, base_ptr(v), v.cap) &*&
        raw_vec::spare_ranges(id, base_ptr(v), v.cap, 0, 0) &*& array_at_lft(id.lft, base_ptr(v), 0, []) &*&
        foreach::<T>([], own(t));
{
    open vec::into_iter::iter_contents(t, v, id, front, []);
    open [1]vec::into_iter::iter_range(v, front, 0);
    let base = base_ptr(v);
    let p = front_ptr(v);
    open array_at_lft(id.lft, p, 0, []);
    open raw_vec::spare_ranges(id, base, v.cap, front, front);
    iter_lifetime(t, v.alloc, id, base, v.cap);
    if std::mem::size_of::<T>() != 0 {
        assert array_at_lft_(id.lft, base, front, ?before);
        assert array_at_lft_(id.lft, p, v.cap - front, ?after);
        vec::join_spare_segments(id.lft, base, front, v.cap - front, before, after);
        close array_at_lft_::<T>(id.lft, base, 0, []);
        std::ptr::NonNull_Sized_as_ptr(v.buf);
        assert base + 0 == base;
    }
    close vec::into_iter::iter_range(v, front, 0);
    close array_at_lft::<T>(id.lft, base, 0, []);
    close raw_vec::spare_ranges(id, base, v.cap, 0, 0);
}
@*/

// ExactSizeIterator::len uses this implementation's size_hint and checks
// upper == Some(lower). The size_hint proof establishes that equality.
pub(super) unsafe fn iter_len__VeriFast_wrapper<T, A: Allocator>(iter: &IntoIter<T, A>) -> usize
//@ req [?f](*iter |-> ?v) &*& [?g]vec::into_iter::iter_range(v, ?front, ?count) &*& ref_initialized::<IntoIter<T, A>>(iter) &*& [?bf]raw_vec::backing_block(?backed_id, base_ptr(v), v.cap) &*& 0 < bf;
//@ ens [f](*iter |-> v) &*& [g]vec::into_iter::iter_range(v, front, count) &*& result == count &*& ref_initialized::<IntoIter<T, A>>(iter) &*& [bf]raw_vec::backing_block(backed_id, base_ptr(v), v.cap);
//@ on_unwind_ens false;
{
    //@ let ref_k = begin_lifetime();
    //@ let P = ref_initialized_::<IntoIter<T, A>>(iter);
    //@ close ref_initialized_::<IntoIter<T, A>>(iter)();
    //@ borrow(ref_k, P);
    //@ full_borrow_into_frac(ref_k, P);
    let n=iter.len();
    //@ end_lifetime(ref_k);
    //@ borrow_end(ref_k, P);
    //@ open ref_initialized_::<IntoIter<T, A>>(iter)();
    n
}

unsafe fn iter_len_mut__VeriFast_wrapper<'a, 'b, T, A: Allocator>(iter: (&'a &'b mut IntoIter<T, A>,)) -> usize
//@ req [?f](*iter.0 |-> ?inner) &*& *inner |-> ?v &*& [?g]vec::into_iter::iter_range(v, ?front, ?count) &*& ref_initialized(iter.0) &*& [?bf]raw_vec::backing_block(?backed_id, base_ptr(v), v.cap) &*& 0 < bf;
//@ ens [f](*iter.0 |-> inner) &*& *inner |-> v &*& [g]vec::into_iter::iter_range(v, front, count) &*& result == count &*& ref_initialized(iter.0) &*& [bf]raw_vec::backing_block(backed_id, base_ptr(v), v.cap);
//@ on_unwind_ens false;
{
    <&mut IntoIter<T, A> as ExactSizeIterator>::len/*@::<'a, 'b>@*/(iter.0)
}

/*@
pred ch24_offset_backing<T>(end: *const T, start: *const T, n: usize, blk_id: std::alloc::alloc_id_t, blk_base: *u8, blk_layout: std::alloc::Layout, backing_fraction: real) =
    if n == 0 {
        end as usize == start as usize
    } else {
        0 < backing_fraction &*& [backing_fraction]std::alloc::alloc_block_in(blk_id, blk_base, blk_layout) &*&
        (start as pointer).provenance == (blk_base as pointer).provenance &*&
        (end as pointer).provenance == (blk_base as pointer).provenance &*&
        blk_base as usize <= start as usize &*&
        end as usize <= blk_base as usize + blk_layout.size()
    };
@*/

unsafe fn offset_from_unsigned__VeriFast_wrapper<T>(end: *const T, start: *const T) -> usize
/*@
req exists::<usize>(?n) &*& 0 <= n &*& std::mem::size_of::<T>() > 0 &*&
    end == start + n &*& pointer_within_limits(start) == true &*& pointer_within_limits(end) == true &*&
    n * std::mem::size_of::<T>() <= isize::MAX &*& ch24_offset_backing(end, start, n, ?kept_id, ?kept_base, ?kept_layout, ?kept_fraction);
@*/
//@ ens result == n &*& ch24_offset_backing(end, start, n, kept_id, kept_base, kept_layout, kept_fraction);
//@ on_unwind_ens false;
{
    unsafe { end.offset_from_unsigned(start) }
}

fn pointer_address__VeriFast_wrapper<T>(p: *const T) -> usize
//@ req true;
//@ ens result == p as usize;
//@ on_unwind_ens false;
{
    p.addr()
}

fn mutable_pointer_address__VeriFast_wrapper<T>(p: *mut T) -> usize
//@ req true;
//@ ens result == p as usize;
//@ on_unwind_ens false;
{
    p.addr()
}

fn pointer_eq__VeriFast_wrapper<T>(left: *mut T, right: *mut T) -> bool
//@ req true;
//@ ens result == (left as usize == right as usize);
//@ on_unwind_ens false;
//@ assume_correct
{
    left == right
}

pub(super) fn pointer_ne__VeriFast_wrapper<T>(left: *mut T, right: *mut T) -> bool
//@ req true;
//@ ens result == (left as usize != right as usize);
//@ on_unwind_ens false;
//@ assume_correct
{
    left != right
}

fn cast_mut__VeriFast_wrapper<T>(p: *const T) -> *mut T
//@ req true;
//@ ens result == p;
//@ on_unwind_ens false;
{
    p.cast_mut()
}

fn same_type_cast__VeriFast_wrapper<T>(p: *const T) -> *const T
//@ req true;
//@ ens result == p;
//@ on_unwind_ens false;
{
    p.cast::<T>()
}

fn wrapping_byte_sub__VeriFast_wrapper<T>(end: *const T, count: usize) -> *const T
//@ req true;
//@ ens result as usize == std::num::wrapping_sub_usize(end as usize, count) &*& (result as pointer).metadata == pointer_metadata_none;
//@ on_unwind_ens false;
//@ assume_correct
{
    end.wrapping_byte_sub(count)
}

fn wrapping_byte_decrement__VeriFast_wrapper<T>(end: *const T) -> *const T
//@ req true;
//@ ens result as usize == std::num::wrapping_sub_usize(end as usize, 1) &*& (result as pointer).metadata == pointer_metadata_none;
//@ on_unwind_ens false;
//@ assume_correct
{
    end.wrapping_byte_sub(1)
}

unsafe fn non_null_add__VeriFast_wrapper<T>(p: NonNull<T>, n: usize) -> NonNull<T>
/*@
req 0 <= n &*& n * std::mem::size_of::<T>() <= isize::MAX &*&
    pointer_within_limits(p.as_ptr() + n) == true &*& (p.as_ptr() + n) as usize != 0;
@*/
//@ ens result.as_ptr() == p.as_ptr() + n;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { p.add(n) }
}

unsafe fn non_null_increment__VeriFast_wrapper<T>(p: NonNull<T>) -> NonNull<T>
/*@
req std::mem::size_of::<T>() <= isize::MAX &*&
    pointer_within_limits(p.as_ptr() + 1) == true &*& (p.as_ptr() + 1) as usize != 0;
@*/
//@ ens result.as_ptr() == p.as_ptr() + 1;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { p.add(1) }
}

unsafe fn non_null_read__VeriFast_wrapper<T>(p: NonNull<T>) -> T
//@ req [?f](*p.as_ptr() |-> ?value);
//@ ens [f](*p.as_ptr() |-> value) &*& result == value;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { p.read() }
}

unsafe fn take_manually_drop__VeriFast_wrapper<A>(slot: &mut ManuallyDrop<A>) -> A
//@ req *slot |-> ?alloc;
//@ ens *slot |-> alloc &*& result == alloc;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { ManuallyDrop::take(slot) }
}

unsafe fn non_null_offset__VeriFast_wrapper<T>(end: NonNull<T>, start: NonNull<T>) -> usize
/*@
req exists::<usize>(?n) &*& 0 <= n &*& std::mem::size_of::<T>() > 0 &*&
    end.as_ptr() == start.as_ptr() + n &*&
    pointer_within_limits(start.as_ptr()) == true &*& pointer_within_limits(end.as_ptr()) == true &*&
    n * std::mem::size_of::<T>() <= isize::MAX &*& ch24_offset_backing(end.as_ptr(), start.as_ptr(), n, ?kept_id, ?kept_base, ?kept_layout, ?kept_fraction);
@*/
//@ ens result == n &*& ch24_offset_backing(end.as_ptr(), start.as_ptr(), n, kept_id, kept_base, kept_layout, kept_fraction);
//@ on_unwind_ens false;
{
    unsafe { end.offset_from_unsigned(start) }
}

unsafe fn shared_slice__VeriFast_wrapper<'a, T>(p: *const T, count: usize) -> &'a [T]
/*@
req [?q]lifetime_token('a) &*& [_]array_share('a, currentThread, p, count) &*&
    p as usize != 0 &*& p as usize % std::mem::align_of::<T>() == 0 &*&
    count * std::mem::size_of::<T>() <= isize::MAX;
@*/
/*@
ens [q]lifetime_token('a) &*& [_](<[T]>.share)('a, currentThread, result) &*&
    result as *T == p &*& result.len() == count;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { slice::from_raw_parts(p, count) }
}

fn advance_result__VeriFast_wrapper(rest: usize) -> Result<(), NonZero<usize>>
//@ req true;
/*@
ens std::result::Result_own::<(), std::num::NonZero<usize>>(currentThread, result) &*& match result {
    Result::Ok(u) => rest == 0,
    Result::Err(n) => rest != 0 &*& n.get() == rest
};
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    NonZero::new(rest).map_or(Ok(()), Err)
}

fn exact_hint__VeriFast_wrapper(count: usize) -> (usize, Option<usize>)
//@ req true;
//@ ens <(usize, std::option::Option<usize>)>.own(currentThread, result) &*& result.0 == count &*& result.1 == std::option::Option::Some(count);
//@ on_unwind_ens false;
{
    //@ close usize_own(currentThread, count);
    //@ close usize_own(currentThread, count);
    //@ close std::option::Option_own::<usize>(currentThread, std::option::Option::Some(count));
    //@ std::marker::close_tuple_2_own::<usize, std::option::Option<usize>>(currentThread, std_tuple_2_::<usize, std::option::Option<usize>> { 0: count, 1: std::option::Option::Some(count) });
    (count, Some(count))
}

fn dangling__VeriFast_wrapper<T>() -> NonNull<T>
//@ req true;
//@ ens result.as_ptr() == std::mem::align_of::<T>() as *T;
//@ on_unwind_ens false;
/*@ safety_proof { let outcome = call(); assert outcome == returning(?p); std::ptr::close_NonNull_own::<T>(_t, p); } @*/
//@ assume_correct
{
    NonNull::dangling()
}

unsafe fn try_fold_element__VeriFast_wrapper<B, T, F, R>(f: &mut F, accum: B, elem: T) -> R
where F: FnMut(B, T) -> R,
/*@
req thread_token(currentThread) &*& *f |-> ?before &*& <F>.own(currentThread, before) &*&
    <B>.own(currentThread, accum) &*& <T>.own(currentThread, elem);
@*/
//@ ens thread_token(currentThread) &*& *f |-> ?after &*& <F>.own(currentThread, after) &*& <R>.own(currentThread, result);
//@ on_unwind_ens thread_token(currentThread) &*& *f |-> ?after &*& <F>.own(currentThread, after);
{
    //@ std::marker::close_tuple_2_own::<B, T>(currentThread, std_tuple_2_::<B, T> { 0: accum, 1: elem });
    f(accum, elem)
}

unsafe fn fold_element__VeriFast_wrapper<B, T, F: FnMut(B, T) -> B>(f: &mut F, accum: B, elem: T) -> B
/*@
req thread_token(currentThread) &*& *f |-> ?before &*& <F>.own(currentThread, before) &*&
    <B>.own(currentThread, accum) &*& <T>.own(currentThread, elem);
@*/
/*@
ens thread_token(currentThread) &*& *f |-> ?after &*& <F>.own(currentThread, after) &*&
    <B>.own(currentThread, result);
@*/
//@ on_unwind_ens thread_token(currentThread) &*& *f |-> ?after &*& <F>.own(currentThread, after);
{
    //@ std::marker::close_tuple_2_own::<B, T>(currentThread, std_tuple_2_::<B, T> { 0: accum, 1: elem });
    <F as FnMut<(B, T)>>::call_mut(f, (accum, elem))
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
    /*@
    req [?f](*self |-> ?v) &*& [?g]vec::into_iter::iter_range(v, ?front, ?len) &*&
        [?q]lifetime_token('a) &*& [_]array_share('a, currentThread, front_ptr(v), len) &*&
        front_ptr(v) as usize % std::mem::align_of::<T>() == 0 &*&
        [?bf]raw_vec::backing_block(?backed_id, base_ptr(v), v.cap) &*& 0 < bf;
    @*/
    /*@
    ens [f](*self |-> v) &*& [g]vec::into_iter::iter_range(v, front, len) &*& [q]lifetime_token('a) &*&
        [_](<[T]>.share)('a, currentThread, result) &*& result as *T == front_ptr(v) &*& result.len() == len &*&
        [bf]raw_vec::backing_block(backed_id, base_ptr(v), v.cap);
    @*/
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open vec::into_iter::IntoIter_share::<T, A>('a, _t, self);
        assert [_]exists::<IntoIter<T, A>>(?v);
        assert [_]exists::<std::alloc::alloc_id_t>(?id);
        assert [?q]lifetime_token('a);
        lifetime_token_inv('a);
        let snap = mk_points_to(self, v);
        let extent = ch24_offset_extent(id, base_ptr(v), v.cap);
        let f = open_frac_borrow('a, snap, q/2);
        open [f]mk_points_to::<IntoIter<T, A>>(self, v)();
        open_frac_borrow_strong_('a, extent, q/4);
        open [?bf]ch24_offset_extent::<T>(id, base_ptr(v), v.cap)();
        call();
        close [bf]ch24_offset_extent::<T>(id, base_ptr(v), v.cap)();
        close scaledp(bf, extent)();
        {
            pred Ctx() = true;
            close Ctx();
            produce_lem_ptr_chunk restore_frac_borrow(Ctx, scaledp(bf, extent), bf, extent)() {
                open Ctx();
                open scaledp(bf, extent)();
            } {
                close_frac_borrow_strong_();
            }
        }
        full_borrow_into_frac('a, scaledp(bf, extent));
        frac_borrow_implies_scaled('a, bf, extent);
        close [f]mk_points_to::<IntoIter<T, A>>(self, v)();
        close_frac_borrow(f, snap);
        merge_fractions lifetime_token('a);
    }
    @*/
    {
        //@ open_points_to(self);
        let p: *const T = self.ptr.as_ptr();
        //@ close_points_to(self, f);
        let self_ptr: *const Self = self;
        //@ let receiver = precreate_ref(self_ptr);
        //@ init_ref_readonly(receiver, 1/2);
        let count = unsafe { iter_len__VeriFast_wrapper(&*self_ptr) };
        //@ end_ref_readonly(receiver);
        //@ iter_element_layout::<T>();
        //@ open [g]vec::into_iter::iter_range(v, front, len);
        //@ if std::mem::size_of::<T>() > 0 { mul_mono_l(len, v.cap, std::mem::size_of::<T>()); }
        //@ close [g]vec::into_iter::iter_range(v, front, len);
        // ignore-tidy-undocumented-unsafe
        unsafe { shared_slice__VeriFast_wrapper/*@::<'a, T>@*/(p, count) }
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
    /*@
    req thread_token(currentThread) &*& [?q]lifetime_token('a) &*&
        lifetime_inclusion('a, lft_of_type::<A>()) == true &*&
        full_borrow('a, vec::into_iter::IntoIter_full_borrow_content::<T, A>(currentThread, self));
    @*/
    /*@
    ens thread_token(currentThread) &*& [q]lifetime_token('a) &*&
        full_borrow('a, slice_full_borrow_content(currentThread, result));
    @*/
    //@ on_unwind_ens false;
    {
        //@ let t = currentThread;
        //@ let original = vec::into_iter::IntoIter_full_borrow_content::<T, A>(t, self);
        //@ open_full_borrow_strong_('a, original);
        //@ open vec::into_iter::IntoIter_full_borrow_content::<T, A>(t, self)();
        //@ close_points_to(self);
        //@ assert *self |-> ?v;
        //@ open vec::into_iter::IntoIter_own::<T, A>(t, v);
        //@ open vec::into_iter::iter_contents(t, v, ?id, ?front, ?values);
        //@ iter_lifetime(t, v.alloc, id, base_ptr(v), v.cap);
        //@ lifetime_inclusion_trans('a, lft_of_type::<A>(), id.lft);
        //@ let count = length(values);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            //@ open raw_vec::backing_allocation(currentThread, v.alloc, id, base_ptr(v), v.cap);
            let raw = self.as_raw_mut_slice();
            //@ close raw_vec::backing_allocation(currentThread, v.alloc, id, base_ptr(v), v.cap);
            //@ std::ptr::NonNull_Sized_as_ptr(v.ptr);
            //@ assert strip_pointer_metadata(raw as pointer) as *T == front_ptr(v);
            //@ let elements = std::slice_full_borrow_content_at_lft::<T>(id.lft, t, raw);
            /*@
            {
                pred Remainder() =
                    *self |-> v &*& vec::into_iter::iter_range(v, front, count) &*&
                    raw_vec::backing_allocation(t, v.alloc, id, base_ptr(v), v.cap) &*&
                    raw_vec::spare_ranges(id, base_ptr(v), v.cap, front, front + count);
                close Remainder();
                close std::slice_full_borrow_content_at_lft::<T>(id.lft, t, raw)();
                produce_lem_ptr_chunk restore_full_borrow_(Remainder, elements, original)() {
                    open Remainder();
                    open std::slice_full_borrow_content_at_lft::<T>(id.lft, t, raw)();
                    assert array_at_lft(id.lft, front_ptr(v), count, ?updated);
                    close vec::into_iter::iter_contents(t, v, id, front, updated);
                    close vec::into_iter::IntoIter_own::<T, A>(t, v);
                    open_points_to(self);
                    close vec::into_iter::IntoIter_full_borrow_content::<T, A>(t, self)();
                } {
                    close_full_borrow_strong_();
                }
            }
            @*/
            //@ std::full_borrow_slice_at_lft_to_full_borrow('a, id.lft, t, raw);
            &mut *raw
        }
    }

    /// Returns a reference to the underlying allocator.
    #[stable(feature = "vec_into_iter_allocator", since = "1.101.0")]
    #[inline]
    pub fn allocator(&self) -> &A {
        &self.alloc
    }

    // The verifier has no generated safety contract for a raw slice result.
    unsafe fn as_raw_mut_slice<'a>(mut self: &'a mut Self) -> *mut [T]
    //@ req *self |-> ?v &*& [?g]vec::into_iter::iter_range(v, ?front, ?count) &*& [?bf]raw_vec::backing_block(?backed_id, base_ptr(v), v.cap) &*& 0 < bf;
    //@ ens *self |-> v &*& [g]vec::into_iter::iter_range(v, front, count) &*& result as *T == front_ptr(v) &*& result.len() == count &*& [bf]raw_vec::backing_block(backed_id, base_ptr(v), v.cap);
    //@ on_unwind_ens false;
    {
        //@ open_points_to(self);
        let ptr = self.ptr.as_ptr();
        //@ close_points_to(self);
        //@ let outer = precreate_ref(&self);
        //@ init_ref_readonly(outer, 1/2);
        let args = (&self,);
        let len = unsafe { iter_len_mut__VeriFast_wrapper/*@::<T, A, 'a, 'a>@*/(args) };
        //@ end_ref_readonly(outer);
        ptr.cast_slice(len)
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
    /*@
    req thread_token(currentThread) &*& *self |-> ?v &*&
        vec::into_iter::iter_contents(currentThread, v, ?id, ?front, ?values) &*&
        exists::<bool>(?strict) &*& exists::<real>(?credit) &*&
        if strict { [credit]lifetime_token(id.lft) } else { true };
    @*/
    /*@
    ens thread_token(currentThread) &*& reset_iterator(currentThread, self, v.alloc, id) &*&
        retired_allocation(id, base_ptr(v), v.cap, front, length(values), ?remaining) &*&
        if strict {
            close_points_to_at_lft_token(1, id.lft, remaining, credit) &*& *remaining |-> _
        } else {
            array_at_lft_(id.lft, remaining as *T, length(values), _)
        };
    @*/
    /*@
    on_unwind_ens thread_token(currentThread) &*& reset_iterator(currentThread, self, v.alloc, id) &*&
        retired_allocation(id, base_ptr(v), v.cap, front, length(values), ?remaining) &*&
        if strict {
            close_points_to_at_lft_token(1, id.lft, remaining, credit) &*& *remaining |-> _
        } else {
            array_at_lft_(id.lft, remaining as *T, length(values), _)
        };
    @*/
    /*@
    safety_proof {
        open vec::into_iter::IntoIter_own::<T, A>(_t, *self);
        close exists(false);
        close exists::<real>(0);
        call();
        open reset_iterator(_t, self, _, _);
        close vec::into_iter::IntoIter_own::<T, A>(_t, *self);
        assert retired_allocation(?id, _, _, _, ?count, ?remaining);
        leak retired_allocation(id, _, _, _, count, remaining);
        leak array_at_lft_(id.lft, remaining as *T, count, _);
    }
    @*/
    {
        //@ open exists(strict);
        //@ open exists(credit);
        //@ iter_contents_aligned(currentThread, v, id, front, values);
        //@ open vec::into_iter::iter_contents(currentThread, v, id, front, values);
        //@ open raw_vec::backing_allocation(currentThread, v.alloc, id, base_ptr(v), v.cap);
        let remaining = unsafe { self.as_raw_mut_slice() };
        //@ close raw_vec::backing_allocation(currentThread, v.alloc, id, base_ptr(v), v.cap);
        //@ open vec::into_iter::iter_range(v, front, length(values));

        // overwrite the individual fields instead of creating a new
        // struct and then overwriting &mut self.
        // this creates less assembly
        //@ open_points_to(self);
        self.cap = 0;
        {
            let empty = RawVec::new();
            //@ let empty_addr = &empty;
            //@ close_points_to(empty_addr, 1/2);
            //@ assert [1/2](*empty_addr |-> ?owned_empty);
            //@ assert raw_vec::RawVec(currentThread, owned_empty, ?empty_id, ?empty_ptr, ?empty_cap);
            //@ assert owned_empty.inner.cap.as_inner() == 0;
            //@ assert empty_cap * std::mem::size_of::<T>() == 0;
            //@ open raw_vec::RawVec(currentThread, owned_empty, empty_id, empty_ptr, empty_cap);
            //@ open raw_vec::RawVecInner(currentThread, owned_empty.inner, _, empty_id, ?inner_ptr, empty_cap);
            //@ close raw_vec::RawVecInner(currentThread, owned_empty.inner, std::alloc::Layout::new::<T>(), empty_id, inner_ptr, empty_cap);
            //@ close raw_vec::RawVec(currentThread, owned_empty, empty_id, empty_ptr, empty_cap);
            //@ let receiver = precreate_ref(&empty);
            //@ init_ref_readonly(receiver, 1/2);
            //@ close exists(true);
            let empty_buf = empty.non_null();
            //@ end_ref_readonly(receiver);
            //@ merge_fractions points_to::<raw_vec::RawVec<T, alloc::Global>>(empty_addr, _);
            //@ raw_vec::RawVec_to_own(owned_empty);
            self.buf = empty_buf;
        }/*@~complete_drop {
            { assert *empty_addr |-> _; }
            {
                assert (*empty_addr).inner |-> ?shell_after_drop;
                open <raw_vec::RawVecInner<alloc::Global>>.own(currentThread, shell_after_drop);
                open raw_vec::RawVecInner0(shell_after_drop, _, _, _);
                open <alloc::Global>.own(currentThread, shell_after_drop.alloc);
                close_points_to(empty_addr);
            }
        } @*/
        //@ open_points_to_(empty_addr);
        /*@ {
        // Only the zero-byte Global projection of the dead local shell remains
        // after generic storage splitting. No allocator or allocation resource
        // is discarded here; the separate old allocation remains framed.
        leak (*empty_addr).inner.alloc |-> ?retired_global_storage;
        } @*/
        self.ptr = self.buf;
        self.end = self.buf.as_ptr();
        /*@ {
        close_points_to(self);
        assert *self |-> ?reset;
        let p = base_ptr(reset);
        std::ptr::NonNull_Sized_as_ptr(reset.buf);
        assert p == std::mem::align_of::<T>() as *T;
        std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
        let align = std::mem::align_of::<T>();
        div_rem_nonneg_unique(align, align, 1, 0);
        open raw_vec::backing_allocation(currentThread, v.alloc, id, base_ptr(v), v.cap);
        std::alloc::Allocator_inv();
        close raw_vec::backing_block(id, p, 0);
        close raw_vec::backing_allocation(currentThread, reset.alloc, id, p, 0);
        if std::mem::size_of::<T>() != 0 {
            close array_at_lft_::<T>(id.lft, p, 0, []);
            close array_at_lft_::<T>(id.lft, p, 0, []);
        }
        close raw_vec::spare_ranges(id, p, 0, 0, 0);
        close array_at_lft::<T>(id.lft, p, 0, []);
        close foreach::<T>([], own(currentThread));
        close vec::into_iter::iter_range(reset, 0, 0);
        close vec::into_iter::iter_contents(currentThread, reset, id, 0, []);
        close reset_iterator(currentThread, self, v.alloc, id);
        close_points_to_slice_at_lft(remaining);
        if strict {
            open_points_to_at_lft(remaining, credit);
        } else {
            lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
            let loan = lifetime_token_trade(func_lft, 1/2, id.lft);
            open_points_to_at_lft(remaining, loan);
        }
        close <[T]>.own(currentThread, slice_of_elems(values));
        std::ptr::NonNull_Sized_as_ptr(v.buf);
        close retired_allocation(id, base_ptr(v), v.cap, front, length(values), remaining);
        } @*/

        // Dropping the remaining elements can panic, so this needs to be
        // done only after updating the other fields.
        // ignore-tidy-undocumented-unsafe
        unsafe {
            ptr::drop_in_place(remaining)/*@~unwind {
                if !strict {
                    assert close_points_to_at_lft_token(1, id.lft, remaining, ?loan);
                    close_points_to_at_lft_(remaining);
                    lifetime_token_trade_back(loan, id.lft);
                    open_points_to_slice_at_lft_(remaining);
                }
            } @*/;
        }
        /*@
        if !strict {
            assert close_points_to_at_lft_token(1, id.lft, remaining, ?loan);
            close_points_to_at_lft_(remaining);
            lifetime_token_trade_back(loan, id.lft);
            open_points_to_slice_at_lft_(remaining);
        }
        @*/
    }

    /// Forgets to Drop the remaining elements while still allowing the backing allocation to be freed.
    ///
    /// This method does not consume `self`, and leaves deallocation to `impl Drop for IntoIter`.
    /// If consuming `self` is possible, consider calling
    /// [`Self::forget_remaining_elements_and_dealloc()`] instead.
    pub(crate) fn forget_remaining_elements(&mut self)
    /*@
    req *self |-> ?v &*& iter_to_deallocate(currentThread, v, ?id, ?front, ?count);
    @*/
    /*@
    ens *self |-> ?w &*& vec::into_iter::iter_contents(currentThread, w, id, front, []) &*&
        w.buf == v.buf &*& w.ptr == v.ptr &*& w.cap == v.cap &*& w.alloc == v.alloc;
    @*/
    //@ on_unwind_ens false;
    /*@ safety_proof {
        assert *self |-> ?v0;
        open vec::into_iter::IntoIter_own::<T, A>(_t, v0);
        open vec::into_iter::iter_contents(_t, v0, ?id0, ?front0, ?values0);
        array_at_lft_to_array_at_lft_(front_ptr(v0));
        leak foreach(values0, own(_t));
        close iter_to_deallocate(_t, v0, id0, front0, length(values0));
        call();
        close vec::into_iter::IntoIter_own::<T, A>(_t, *self);
    } @*/
    {
        //@ open iter_to_deallocate(currentThread, v, id, front, count);
        //@ open vec::into_iter::iter_range(v, front, count);
        //@ open_points_to(self);
        // For the ZST case, it is crucial that we mutate `end` here, not `ptr`.
        // `ptr` must stay aligned, while `end` may be unaligned.
        self.end = self.ptr.as_ptr();
        //@ close_points_to(self);
        //@ std::ptr::NonNull_Sized_as_ptr(v.ptr);
        //@ let p = front_ptr(v);
        //@ let base = base_ptr(v);
        //@ open raw_vec::spare_ranges(id, base, v.cap, front, front + count);
        /*@ {
        if std::mem::size_of::<T>() == 0 {
            leak array_at_lft_(id.lft, p, count, _);
        } else {
            assert array_at_lft_(id.lft, p, count, ?moved_bytes);
            assert array_at_lft_(id.lft, base + (front + count), v.cap - front - count, ?tail);
            vec::join_spare_segments(id.lft, p, count, v.cap - front - count, moved_bytes, tail);
        }
        } @*/
        //@ close array_at_lft::<T>(id.lft, p, 0, []);
        //@ close foreach::<T>([], own(currentThread));
        //@ close raw_vec::spare_ranges(id, base, v.cap, front, front);
        //@ close vec::into_iter::iter_range(*self, front, 0);
        //@ close vec::into_iter::iter_contents(currentThread, *self, id, front, []);
    }

    /// Forgets to Drop the remaining elements and frees the backing allocation.
    /// Consuming version of [`Self::forget_remaining_elements()`].
    ///
    /// This can be used in place of `drop(self)` when `self` is known to be exhausted,
    /// to avoid producing a needless `drop_in_place::<[T]>()`.
    #[inline]
    pub(crate) fn forget_remaining_elements_and_dealloc(self)
    //@ req thread_token(currentThread) &*& iter_to_deallocate(currentThread, self, ?id, ?front, ?count);
    //@ ens thread_token(currentThread);
    //@ on_unwind_ens thread_token(currentThread);
    /*@
    safety_proof {
        open vec::into_iter::IntoIter_own::<T, A>(_t, self);
        open vec::into_iter::iter_contents(_t, self, ?id, ?front, ?values);
        array_at_lft_to_array_at_lft_(front_ptr(self));
        leak foreach(values, own(_t));
        close iter_to_deallocate(_t, self, id, front, length(values));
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
    //@ req thread_token(currentThread) &*& *self |-> ?v &*& iter_to_deallocate(currentThread, v, ?id, ?front, ?count);
    //@ ens thread_token(currentThread) &*& *self |-> v;
    //@ on_unwind_ens thread_token(currentThread) &*& *self |-> v;
    {
        //@ join_unowned_buffer(currentThread, v, id, front, count);
        //@ open raw_vec::backing_allocation(currentThread, v.alloc, id, base_ptr(v), v.cap);
        //@ open raw_vec::backing_block(id, base_ptr(v), v.cap);
        //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
        //@ if std::mem::size_of::<T>() > 0 && v.cap > 0 { mul_mono_l(1, std::mem::size_of::<T>(), v.cap); }
        //@ close raw_vec::backing_block(id, base_ptr(v), v.cap);
        //@ close raw_vec::backing_allocation(currentThread, v.alloc, id, base_ptr(v), v.cap);
        //@ open_points_to(self);
        // SAFETY: our caller promises not to touch `*self` again.
        let alloc = unsafe { take_manually_drop__VeriFast_wrapper(&mut self.alloc) };
        // SAFETY: We're using this to deallocate a preexisting `RawVec`.
        {
            let mut raw = unsafe { RawVec::from_nonnull_in(self.buf, self.cap, alloc) };
            //@ close_points_to(self);
            //@ let raw_addr = &raw;
            //@ close_points_to(raw_addr);
            //@ assert *raw_addr |-> ?raw_value;
            //@ raw_vec::raw_vec_from_backing(raw_value, v.cap);
            //@ raw_vec::RawVec_to_own(raw_value);
        }/*@~unwind open_points_to_(raw_addr); @*/
        //@ open_points_to_(raw_addr);
    }

    #[cfg(not(no_global_oom_handling))]
    #[inline]
    pub(crate) fn into_vecdeque(self) -> VecDeque<T, A>
    //@ req thread_token(currentThread) &*& vec::into_iter::iter_contents(currentThread, self, ?id, ?front, ?values);
    /*@
    ens thread_token(currentThread) &*& collections::vec_deque::contiguous_deque_own(currentThread, result) &*& result.len == length(values) &*&
        result.head.0 == (if std::mem::size_of::<T>() == 0 || values == [] { 0 } else { front });
    @*/
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open vec::into_iter::IntoIter_own::<T, A>(_t, self);
        let outcome = call();
        match outcome {
            returning(r) => { collections::vec_deque::into_deque_own(r); }
            unwinding => {}
        }
    }
    @*/
    {
        // Keep our `Drop` impl from dropping the elements and the allocator
        let mut this = ManuallyDrop::new(self);

        //@ open vec::into_iter::iter_contents(currentThread, self, id, front, values);
        //@ close_points_to(&this);
        //@ let buf_ref = precreate_ref(&this);
        //@ init_ref_readonly(buf_ref, 1/2);
        //@ open_points_to(buf_ref);
        let buf = this.buf.as_ptr();
        //@ close_points_to(buf_ref, 1/2);
        //@ end_ref_readonly(buf_ref);
        let initialized = if T::IS_ZST || {
            //@ let check_ref = precreate_ref(&this);
            //@ init_ref_readonly(check_ref, 1/2);
            //@ open raw_vec::backing_allocation(currentThread, self.alloc, id, base_ptr(self), self.cap);
            let count = unsafe { iter_len__VeriFast_wrapper(&this) };
            //@ close raw_vec::backing_allocation(currentThread, self.alloc, id, base_ptr(self), self.cap);
            //@ end_ref_readonly(check_ref);
            count == 0
        } {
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
            //@ let receiver = precreate_ref(&this);
            //@ init_ref_readonly(receiver, 1/2);
            //@ open raw_vec::backing_allocation(currentThread, self.alloc, id, base_ptr(self), self.cap);
            let len = unsafe { iter_len__VeriFast_wrapper(&this) };
            //@ close raw_vec::backing_allocation(currentThread, self.alloc, id, base_ptr(self), self.cap);
            //@ end_ref_readonly(receiver);
            0..len
        } else {
            // SAFETY: `this.ptr` and `this.end` are created via offsets of `this.buf`,
            // so they point to the same allocation. We have `this.buf` ≤ `this.ptr` ≤ `this.end`,
            // so this cannot wrap, and will produce a well-formed range that spans exactly
            // the elements of this iterator.
            //
            // Additionally, due to `end ≤ buf + cap`, we have `init.start` ≤ `init.end` ≤ `cap`.
            // Due to the length check above, `init.start < cap`, so the range satisfies the
            // requirements of `from_contiguous_raw_parts_in`.
            //@ assert values != [];
            unsafe {
                //@ open vec::into_iter::iter_range(self, front, length(values));
                //@ iter_element_layout::<T>();
                //@ let front_ref = precreate_ref(&this);
                //@ init_ref_readonly(front_ref, 1/2);
                //@ open_points_to(front_ref);
                let first = this.ptr;
                //@ close_points_to(front_ref, 1/2);
                //@ end_ref_readonly(front_ref);
                //@ let base_ref = precreate_ref(&this);
                //@ init_ref_readonly(base_ref, 1/2);
                //@ open_points_to(base_ref);
                let base = this.buf;
                //@ close_points_to(base_ref, 1/2);
                //@ end_ref_readonly(base_ref);
                //@ mul_mono_l(front, self.cap, std::mem::size_of::<T>());
                //@ close exists(front);
                //@ assert 0 < self.cap;
                //@ open raw_vec::backing_allocation(currentThread, self.alloc, id, base_ptr(self), self.cap);
                //@ open raw_vec::backing_block(id, base_ptr(self), self.cap);
                //@ std::alloc::Layout_repeat_some(std::alloc::Layout::new::<T>(), self.cap);
                //@ assert std::alloc::alloc_block_in(id, base_ptr(self) as *u8, ?first_layout);
                //@ std::ptr::NonNull_Sized_as_ptr(first);
                //@ std::ptr::NonNull_Sized_as_ptr(base);
                //@ assert base.as_ptr() == base_ptr(self);
                //@ assert first.as_ptr() == base_ptr(self) + front;
                //@ assert first_layout.size() == self.cap * std::mem::size_of::<T>();
                //@ mul_mono_l(front, self.cap, std::mem::size_of::<T>());
                //@ close ch24_offset_backing(first.as_ptr(), base.as_ptr(), front, id, base_ptr(self) as *u8, first_layout, 1);
                let start = non_null_offset__VeriFast_wrapper(first, base);
                //@ open ch24_offset_backing(first.as_ptr(), base.as_ptr(), front, id, base_ptr(self) as *u8, first_layout, 1);
                //@ close raw_vec::backing_block(id, base_ptr(self), self.cap);
                //@ close raw_vec::backing_allocation(currentThread, self.alloc, id, base_ptr(self), self.cap);
                //@ let end_ref = precreate_ref(&this);
                //@ init_ref_readonly(end_ref, 1/2);
                //@ open_points_to(end_ref);
                let last = this.end;
                //@ close_points_to(end_ref, 1/2);
                //@ end_ref_readonly(end_ref);
                //@ mul_mono_l(front + length(values), self.cap, std::mem::size_of::<T>());
                //@ close exists::<usize>(front + length(values));
                //@ assert 0 < length(values);
                //@ assert 0 < self.cap;
                //@ open raw_vec::backing_allocation(currentThread, self.alloc, id, base_ptr(self), self.cap);
                //@ open raw_vec::backing_block(id, base_ptr(self), self.cap);
                //@ std::alloc::Layout_repeat_some(std::alloc::Layout::new::<T>(), self.cap);
                //@ assert std::alloc::alloc_block_in(id, base_ptr(self) as *u8, ?live_layout);
                //@ assert buf == base_ptr(self);
                //@ assert last == self.end;
                //@ assert live_layout.size() == self.cap * std::mem::size_of::<T>();
                //@ std::ptr::NonNull_Sized_as_ptr(self.buf);
                //@ assert (last as pointer).provenance == (buf as pointer).provenance;
                //@ assert last as usize <= buf as usize + live_layout.size();
                //@ close ch24_offset_backing(last, buf, front + length(values), id, base_ptr(self) as *u8, live_layout, 1);
                let end = offset_from_unsigned__VeriFast_wrapper(last, buf);
                //@ open ch24_offset_backing(last, buf, front + length(values), id, base_ptr(self) as *u8, live_layout, 1);
                //@ close raw_vec::backing_block(id, base_ptr(self), self.cap);
                //@ close raw_vec::backing_allocation(currentThread, self.alloc, id, base_ptr(self), self.cap);
                //@ close vec::into_iter::iter_range(self, front, length(values));
                start..end
            }
        };

        //@ let cap_ref = precreate_ref(&this);
        //@ init_ref_readonly(cap_ref, 1/2);
        //@ open_points_to(cap_ref);
        let cap = this.cap;
        //@ close_points_to(cap_ref, 1/2);
        //@ end_ref_readonly(cap_ref);
        //@ open_points_to(&this);
        // SAFETY: `this` is forgotten afterwards, so we can move out the allocator.
        let alloc = unsafe { take_manually_drop__VeriFast_wrapper(&mut this.alloc) };
        //@ close_points_to(&this);
        /*@
        if length(values) == 0 && std::mem::size_of::<T>() != 0 {
            open array_at_lft(id.lft, front_ptr(self), 0, values);
            close array_at_lft::<T>(id.lft, front_ptr(self), 0, []);
            close vec::into_iter::iter_contents(currentThread, self, id, front, values);
            empty_range_at_base(currentThread, self, id, front);
        }
        @*/
        //@ open vec::into_iter::iter_range(self, front, length(values));
        //@ std::ptr::NonNull_Sized_as_ptr(self.buf);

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
    //@ req *self |-> ?v &*& vec::into_iter::iter_contents(currentThread, v, ?id, ?front, ?values);
    /*@
    ens *self |-> ?w &*&
        w.buf == v.buf &*& w.cap == v.cap &*& w.alloc == v.alloc &*&
        if length(values) == 0 {
            result == std::option::Option::None &*& vec::into_iter::iter_contents(currentThread, w, id, front, values)
        } else {
            result == std::option::Option::Some(head(values)) &*& <T>.own(currentThread, head(values)) &*&
            vec::into_iter::iter_contents(currentThread, w, id, if std::mem::size_of::<T>() == 0 { 0 } else { front + 1 }, tail(values))
        };
    @*/
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open vec::into_iter::IntoIter_own::<T, A>(_t, *self);
        let outcome = call();
        match outcome {
            returning(r) => {
                close vec::into_iter::IntoIter_own::<T, A>(_t, *self);
                close std::option::Option_own::<T>(_t, r);
            }
            unwinding => {}
        }
    }
    @*/
    {
        //@ open vec::into_iter::iter_contents(currentThread, v, id, front, values);
        //@ iter_range_equal(v, front, length(values));
        //@ open vec::into_iter::iter_range(v, front, length(values));
        //@ open_points_to(self);
        let ptr = if T::IS_ZST {
            if pointer_eq__VeriFast_wrapper(self.ptr.as_ptr(), self.end as *mut T) {
                //@ close_points_to(self);
                //@ close vec::into_iter::iter_range(v, front, length(values));
                //@ close vec::into_iter::iter_contents(currentThread, v, id, front, values);
                return None;
            }
            // `ptr` has to stay where it is to remain aligned, so we reduce the length by 1 by
            // reducing the `end`.
            self.end = wrapping_byte_decrement__VeriFast_wrapper(self.end);
            self.ptr
        } else {
            if pointer_eq__VeriFast_wrapper(self.ptr.as_ptr(), cast_mut__VeriFast_wrapper(self.end)) {
                //@ close_points_to(self);
                //@ close vec::into_iter::iter_range(v, front, length(values));
                //@ close vec::into_iter::iter_contents(currentThread, v, id, front, values);
                return None;
            }
            let old = self.ptr;
            // ignore-tidy-undocumented-unsafe
            //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
            //@ assert array_at_lft(id.lft, front_ptr(v), length(values), values);
            //@ array_at_lft_split(front_ptr(v), 1);
            //@ array_at_lft_join(front_ptr(v));
            self.ptr = unsafe { non_null_increment__VeriFast_wrapper(old) };
            old
        };
        //@ close_points_to(self);
        //@ let base = base_ptr(v);
        //@ let p = front_ptr(v);
        //@ let rest = tail(values);
        //@ iter_lifetime(currentThread, v.alloc, id, base, v.cap);
        //@ front_slot(currentThread, id.lft, p, values);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
        //@ let loan = lifetime_token_trade(func_lft, 1/2, id.lft);
        //@ open_points_to_at_lft(p, loan);
        // ignore-tidy-undocumented-unsafe
        let value = unsafe { non_null_read__VeriFast_wrapper(ptr) };
        //@ close_points_to_at_lft(p);
        //@ lifetime_token_trade_back(loan, id.lft);
        /*@ {
        let count = length(values);
        let front1 = if std::mem::size_of::<T>() == 0 { 0 } else { front + 1 };
        open raw_vec::spare_ranges(id, base, v.cap, front, front + count);
        if std::mem::size_of::<T>() == 0 {
            leak points_to_at_lft(id.lft, p, value);
        } else {
            extend_prefix(id, base, front, value);
        }
        close raw_vec::spare_ranges(id, base, v.cap, front1, front1 + count - 1);
        close vec::into_iter::iter_range(*self, front1, count - 1);
        close vec::into_iter::iter_contents(currentThread, *self, id, front1, rest);
        } @*/
        Some(value)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>)
    //@ req [?f](*self |-> ?v) &*& [?g]vec::into_iter::iter_range(v, ?front, ?count) &*& [?bf]raw_vec::backing_block(?backed_id, base_ptr(v), v.cap) &*& 0 < bf;
    //@ ens [f](*self |-> v) &*& [g]vec::into_iter::iter_range(v, front, count) &*& <(usize, std::option::Option<usize>)>.own(currentThread, result) &*& result.0 == count &*& result.1 == std::option::Option::Some(count) &*& [bf]raw_vec::backing_block(backed_id, base_ptr(v), v.cap);
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open vec::into_iter::IntoIter_share::<T, A>(?k, _t, self);
        assert [_]exists::<IntoIter<T, A>>(?v);
        assert [_]exists::<std::alloc::alloc_id_t>(?id);
        assert [?q]lifetime_token(k);
        let snap = mk_points_to(self, v);
        let extent = ch24_offset_extent(id, base_ptr(v), v.cap);
        let f = open_frac_borrow(k, snap, q/2);
        open [f]mk_points_to::<IntoIter<T, A>>(self, v)();
        open_frac_borrow_strong_(k, extent, q/2);
        open [?bf]ch24_offset_extent::<T>(id, base_ptr(v), v.cap)();
        let r = call();
        close [bf]ch24_offset_extent::<T>(id, base_ptr(v), v.cap)();
        close scaledp(bf, extent)();
        {
            pred Ctx() = true;
            close Ctx();
            produce_lem_ptr_chunk restore_frac_borrow(Ctx, scaledp(bf, extent), bf, extent)() {
                open Ctx();
                open scaledp(bf, extent)();
            } {
                close_frac_borrow_strong_();
            }
        }
        full_borrow_into_frac(k, scaledp(bf, extent));
        frac_borrow_implies_scaled(k, bf, extent);
        close [f]mk_points_to::<IntoIter<T, A>>(self, v)();
        close_frac_borrow(f, snap);
        merge_fractions lifetime_token(k);
    }
    @*/
    {
        //@ open [g]vec::into_iter::iter_range(v, front, count);
        //@ open_points_to(self);
        let exact = if T::IS_ZST {
            pointer_address__VeriFast_wrapper(self.end)
                .wrapping_sub(mutable_pointer_address__VeriFast_wrapper(self.ptr.as_ptr()))
        } else {
            // ignore-tidy-undocumented-unsafe
            //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
            //@ mul_mono_l(count, v.cap, std::mem::size_of::<T>());
            //@ close exists(count);
            /*@ {
                std::ptr::NonNull_Sized_as_ptr(v.ptr);
                std::ptr::NonNull_Sized_as_ptr(v.buf);
                if count == 0 {
                    close ch24_offset_backing(v.end, v.ptr.as_ptr(), count, backed_id, base_ptr(v) as *u8, std::alloc::Layout::new::<T>(), bf);
                } else {
                    assert 0 < v.cap;
                    open [bf]raw_vec::backing_block(backed_id, base_ptr(v), v.cap);
                    std::alloc::Layout_repeat_some(std::alloc::Layout::new::<T>(), v.cap);
                    assert [bf]std::alloc::alloc_block_in(backed_id, ?backed, ?layout);
                    assert backed == base_ptr(v) as *u8;
                    assert layout.size() == v.cap * std::mem::size_of::<T>();
                    mul_mono_l(0, front, std::mem::size_of::<T>());
                    mul_mono_l(front + count, v.cap, std::mem::size_of::<T>());
                    close ch24_offset_backing(v.end, v.ptr.as_ptr(), count, backed_id, base_ptr(v) as *u8, layout, bf);
                }
            } @*/
            let answer = unsafe { offset_from_unsigned__VeriFast_wrapper(self.end, self.ptr.as_ptr()) };
            /*@ {
                assert ch24_offset_backing(v.end, v.ptr.as_ptr(), count, backed_id, base_ptr(v) as *u8, ?layout, bf);
                open ch24_offset_backing(v.end, v.ptr.as_ptr(), count, backed_id, base_ptr(v) as *u8, layout, bf);
                if count != 0 {
                    close [bf]raw_vec::backing_block(backed_id, base_ptr(v), v.cap);
                }
            } @*/
            answer
        };
        //@ close_points_to(self, f);
        //@ close [g]vec::into_iter::iter_range(v, front, count);
        exact_hint__VeriFast_wrapper(exact)
    }

    #[inline]
    fn advance_by<'a>(mut self: &'a mut Self, n: usize) -> Result<(), NonZero<usize>>
    /*@
    req thread_token(currentThread) &*& *self |-> ?v &*& vec::into_iter::iter_contents(currentThread, v, ?id, ?front, ?values);
    @*/
    /*@
    ens thread_token(currentThread) &*& *self |-> ?w &*&
        w.buf == v.buf &*& w.cap == v.cap &*& w.alloc == v.alloc &*&
        exists::<usize>(?step) &*& step == (if n < length(values) { n } else { length(values) }) &*&
        vec::into_iter::iter_contents(currentThread, w, id, if std::mem::size_of::<T>() == 0 { 0 } else { front + step }, drop(step, values)) &*&
        std::result::Result_own::<(), std::num::NonZero<usize>>(currentThread, result) &*&
        match result {
            Result::Ok(u) => n == step,
            Result::Err(left) => n > step &*& left.get() == n - step
        };
    @*/
    /*@
    on_unwind_ens thread_token(currentThread) &*& *self |-> ?w &*&
        w.buf == v.buf &*& w.cap == v.cap &*& w.alloc == v.alloc &*&
        exists::<usize>(?step) &*& step == (if n < length(values) { n } else { length(values) }) &*&
        vec::into_iter::iter_contents(currentThread, w, id, if std::mem::size_of::<T>() == 0 { 0 } else { front + step }, drop(step, values));
    @*/
    /*@
    safety_proof {
        assert [?q]lifetime_token('a);
        open_full_borrow(q, 'a, vec::into_iter::IntoIter_full_borrow_content::<T, A>(_t, self));
        open vec::into_iter::IntoIter_full_borrow_content::<T, A>(_t, self)();
        open vec::into_iter::IntoIter_own::<T, A>(_t, *self);
        let r = call();
        open exists::<usize>(_);
        close vec::into_iter::IntoIter_own::<T, A>(_t, *self);
        open_points_to(self);
        close vec::into_iter::IntoIter_full_borrow_content::<T, A>(_t, self)();
        close_full_borrow(vec::into_iter::IntoIter_full_borrow_content::<T, A>(_t, self));
        leak full_borrow('a, vec::into_iter::IntoIter_full_borrow_content::<T, A>(_t, self));
    }
    @*/
    {
        //@ iter_contents_aligned(currentThread, v, id, front, values);
        //@ open vec::into_iter::iter_contents(currentThread, v, id, front, values);
        //@ let outer = precreate_ref(&self);
        //@ init_ref_readonly(outer, 1/2);
        let args = (&self,);
        //@ open raw_vec::backing_allocation(currentThread, v.alloc, id, base_ptr(v), v.cap);
        let step_size = unsafe { iter_len_mut__VeriFast_wrapper/*@::<T, A, 'a, 'a>@*/(args) }.min(n);
        //@ close raw_vec::backing_allocation(currentThread, v.alloc, id, base_ptr(v), v.cap);
        //@ end_ref_readonly(outer);
        //@ let count = length(values);
        //@ open vec::into_iter::iter_range(v, front, count);
        //@ open_points_to(self);
        let to_drop = self.ptr.as_ptr().cast_slice(step_size);
        //@ vec::split_owned_segment(id.lft, currentThread, front_ptr(v), count, step_size, values);
        //@ let size = std::mem::size_of::<T>();
        //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
        if T::IS_ZST {
            // See `next` for why we sub `end` here.
            self.end = wrapping_byte_sub__VeriFast_wrapper(self.end, step_size);
        } else {
            // SAFETY: the min() above ensures that step_size is in bounds
            //@ mul_mono_l(step_size, v.cap, size);
            //@ mul_mono_l(0, step_size, size);
            //@ std::ptr::NonNull_as_ptr_as_usize_nonzero(v.ptr);
            self.ptr = unsafe { non_null_add__VeriFast_wrapper(self.ptr, step_size) };
        }
        //@ close_points_to(self);
        //@ let receiver = self;
        //@ assert *receiver |-> ?advanced;
        //@ close vec::into_iter::iter_range(advanced, if size == 0 { 0 } else { front + step_size }, count - step_size);
        //@ let base = base_ptr(v);
        //@ iter_lifetime(currentThread, v.alloc, id, base, v.cap);
        //@ close_points_to_slice_at_lft(to_drop);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
        //@ let loan = lifetime_token_trade(func_lft, 1/2, id.lft);
        //@ open_points_to_at_lft(to_drop, loan);
        //@ close <[T]>.own(currentThread, slice_of_elems(take(step_size, values)));
        // SAFETY: the min() above ensures that step_size is in bounds
        unsafe {
            ptr::drop_in_place(to_drop)/*@~unwind {
         close_points_to_at_lft_(to_drop);
         lifetime_token_trade_back(loan, id.lft);
         open_points_to_slice_at_lft_(to_drop);
         {
        let front1 = if size == 0 { 0 } else { front + step_size };
        open raw_vec::spare_ranges(id, base, v.cap, front, front + count);
        if size == 0 {
            leak array_at_lft_(id.lft, front_ptr(v), step_size, _);
        } else {
            assert array_at_lft_(id.lft, base, front, ?prefix);
            assert array_at_lft_(id.lft, front_ptr(v), step_size, ?dropped);
            vec::join_spare_segments(id.lft, base, front, step_size, prefix, dropped);
        }
        close raw_vec::spare_ranges(id, base, v.cap, front1, front1 + count - step_size);
        close vec::into_iter::iter_contents(currentThread, *self, id, front1, drop(step_size, values));
        close exists(step_size);
        } 
            } @*/;
        }
        //@ close_points_to_at_lft_(to_drop);
        //@ lifetime_token_trade_back(loan, id.lft);
        //@ open_points_to_slice_at_lft_(to_drop);
        /*@ {
        let front1 = if size == 0 { 0 } else { front + step_size };
        open raw_vec::spare_ranges(id, base, v.cap, front, front + count);
        if size == 0 {
            leak array_at_lft_(id.lft, front_ptr(v), step_size, _);
        } else {
            assert array_at_lft_(id.lft, base, front, ?prefix);
            assert array_at_lft_(id.lft, front_ptr(v), step_size, ?dropped);
            vec::join_spare_segments(id.lft, base, front, step_size, prefix, dropped);
        }
        close raw_vec::spare_ranges(id, base, v.cap, front1, front1 + count - step_size);
        close vec::into_iter::iter_contents(currentThread, *self, id, front1, drop(step_size, values));
        close exists(step_size);
        } @*/
        advance_result__VeriFast_wrapper(n - step_size)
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
    fn next_chunk<'a, const N: usize>(mut self: &'a mut Self) -> Result<[T; N], core::array::IntoIter<T, N>>
    /*@
    req thread_token(currentThread) &*& *self |-> ?v &*&
        vec::into_iter::iter_contents(currentThread, v, ?id, ?front, ?values);
    @*/
    /*@
    ens thread_token(currentThread) &*& *self |-> ?w &*&
        w.buf == v.buf &*& w.cap == v.cap &*& w.alloc == v.alloc &*&
        vec::into_iter::iter_contents(currentThread, w, id,
            if std::mem::size_of::<T>() == 0 { 0 } else {
                front + if int_of_const(typeid(N)) <= length(values) { int_of_const(typeid(N)) } else { 0 }
            },
            drop(if int_of_const(typeid(N)) <= length(values) { int_of_const(typeid(N)) } else { length(values) }, values)) &*&
        <std::result::Result<[T; N], std::array::IntoIter<T, N>>>.own(currentThread, result) &*&
        match result {
            Result::Ok(array) => int_of_const(typeid(N)) <= length(values),
            Result::Err(partial) =>
                length(values) < int_of_const(typeid(N)) &*&
                std::array::IntoIter_start(partial) == 0 &*&
                std::array::IntoIter_end(partial) == length(values)
        };
    @*/
    //@ on_unwind_ens false;
    /*@ safety_proof {
        assert [?q]lifetime_token('a);
        open_full_borrow(q, 'a, vec::into_iter::IntoIter_full_borrow_content::<T, A>(_t, self));
        open vec::into_iter::IntoIter_full_borrow_content::<T, A>(_t, self)();
        open vec::into_iter::IntoIter_own::<T, A>(_t, *self);
        let output = call();
        close vec::into_iter::IntoIter_own::<T, A>(_t, *self);
        open_points_to(self);
        close vec::into_iter::IntoIter_full_borrow_content::<T, A>(_t, self)();
        close_full_borrow(vec::into_iter::IntoIter_full_borrow_content::<T, A>(_t, self));
        leak full_borrow('a, vec::into_iter::IntoIter_full_borrow_content::<T, A>(_t, self));
    } @*/
    {
        let mut raw_ary = [const { MaybeUninit::uninit() }; N];
        //@ ch24_array_value_aligned(&raw_ary);
        //@ let receiver = self;
        //@ iter_contents_aligned(currentThread, v, id, front, values);

        //@ open vec::into_iter::iter_contents(currentThread, v, id, front, values);
        //@ let outer = precreate_ref(&self);
        //@ init_ref_readonly(outer, 1/2);
        let len_args = (&self,);
        //@ open raw_vec::backing_allocation(currentThread, v.alloc, id, base_ptr(v), v.cap);
        let len = unsafe { iter_len_mut__VeriFast_wrapper/*@::<T, A, 'a, 'a>@*/(len_args) };
        //@ close raw_vec::backing_allocation(currentThread, v.alloc, id, base_ptr(v), v.cap);
        //@ end_ref_readonly(outer);
        //@ let count = length(values);
        //@ let n = int_of_const(typeid(N));
        //@ std::ptr::NonNull_Sized_as_ptr(v.ptr);
        //@ std::ptr::NonNull_Sized_as_ptr(v.buf);

        if T::IS_ZST {
            if len < N {
                //@ Array_to_array::<std::mem::MaybeUninit<T>, N>(&raw_ary);
                //@ array_split::<std::mem::MaybeUninit<T>>(&raw_ary as *std::mem::MaybeUninit<T>, len);
                //@ ch24_move_zst_to_maybeuninit(id.lft, currentThread, front_ptr(v), &raw_ary as *std::mem::MaybeUninit<T>, values);
                //@ assert array((&raw_ary as *std::mem::MaybeUninit<T>) + len, n - len, ?uninitialized_tail);
                //@ array_join::<std::mem::MaybeUninit<T>>(&raw_ary as *std::mem::MaybeUninit<T>);
                //@ assert array(&raw_ary as *std::mem::MaybeUninit<T>, n, ?array_values);
                //@ ch24_array_to_value::<std::mem::MaybeUninit<T>, N>(&raw_ary);
                //@ ch24_initialized_to_standard(currentThread, map(std::mem::MaybeUninit::new, values));
                //@ take_append_l(len, map(std::mem::MaybeUninit::new, values), uninitialized_tail);
                //@ open vec::into_iter::iter_range(v, front, count);
                //@ close vec::into_iter::iter_range(v, front, count);
                //@ drop_length(values);
                //@ close iter_to_deallocate(currentThread, v, id, front, count);
                self.forget_remaining_elements();
                // SAFETY: ZSTs can be conjured ex nihilo, only the amount has to be correct
                let chunk_err_zst = Err(unsafe { array::IntoIter::new_unchecked(raw_ary, 0..len) });
                //@ close <std::result::Result<[T; N], std::array::IntoIter<T, N>>>.own(currentThread, chunk_err_zst);
                return chunk_err_zst;
            }

            //@ Array_to_array::<std::mem::MaybeUninit<T>, N>(&raw_ary);
            //@ assert front_ptr(v) + n == front_ptr(v);
            //@ array_at_lft_split(front_ptr(v), n);
            //@ foreach_split(values, own(currentThread), n);
            //@ ch24_move_zst_to_maybeuninit(id.lft, currentThread, front_ptr(v), &raw_ary as *std::mem::MaybeUninit<T>, take(n, values));
            //@ leak array_at_lft_(id.lft, front_ptr(v), n, _);
            //@ ch24_array_to_value::<std::mem::MaybeUninit<T>, N>(&raw_ary);
            //@ ch24_initialized_to_standard(currentThread, map(std::mem::MaybeUninit::new, take(n, values)));
            //@ open vec::into_iter::iter_range(v, front, count);
            //@ open_points_to(receiver);
            self.end = wrapping_byte_sub__VeriFast_wrapper(self.end, N);
            //@ close_points_to(receiver);
            //@ assert *receiver |-> ?after_zst;
            //@ open raw_vec::spare_ranges(id, base_ptr(v), v.cap, front, front + count);
            //@ close raw_vec::spare_ranges(id, base_ptr(v), v.cap, 0, count - n);
            //@ close vec::into_iter::iter_range(after_zst, 0, count - n);
            //@ close vec::into_iter::iter_contents(currentThread, after_zst, id, 0, drop(n, values));
            // SAFETY: ditto
            let chunk_ok_zst = Ok(unsafe { raw_ary.transpose().assume_init() });
            //@ close <std::result::Result<[T; N], std::array::IntoIter<T, N>>>.own(currentThread, chunk_ok_zst);
            return chunk_ok_zst;
        }

        if len < N {
            // SAFETY: `len` indicates that this many elements are available and we
            // just checked that it fits into the array.
            unsafe {
                //@ open vec::into_iter::iter_range(v, front, count);
                //@ open_points_to(receiver);
                //@ iter_lifetime(currentThread, v.alloc, id, base_ptr(v), v.cap);
                //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
                //@ let loan = lifetime_token_trade(func_lft, 1/2, id.lft);
                //@ open_array_at_lft(front_ptr(v), loan);
                //@ Array_to_array::<std::mem::MaybeUninit<T>, N>(&raw_ary);
                //@ array_split::<std::mem::MaybeUninit<T>>(&raw_ary as *std::mem::MaybeUninit<T>, len);
                //@ assert array((&raw_ary as *std::mem::MaybeUninit<T>) + len, n - len, ?uninitialized_tail);
                //@ ch24_open_array_maybeuninit(&raw_ary as *std::mem::MaybeUninit<T>, len);
                ptr::copy_nonoverlapping(self.ptr.as_ptr(), raw_ary.as_mut_ptr() as *mut T, len);
                //@ close_array_at_lft(front_ptr(v));
                //@ lifetime_token_trade_back(loan, id.lft);
                //@ array_at_lft_to_array_at_lft_(front_ptr(v));
                //@ ch24_close_array_maybeuninit(&raw_ary as *std::mem::MaybeUninit<T>, len);
                //@ array_join::<std::mem::MaybeUninit<T>>(&raw_ary as *std::mem::MaybeUninit<T>);
                //@ ch24_array_to_value::<std::mem::MaybeUninit<T>, N>(&raw_ary);
                //@ ch24_own_into_maybeuninit(values, currentThread);
                //@ ch24_initialized_to_standard(currentThread, map(std::mem::MaybeUninit::new, values));
                //@ take_append_l(len, map(std::mem::MaybeUninit::new, values), uninitialized_tail);
                //@ close_points_to(receiver);
                //@ close vec::into_iter::iter_range(v, front, count);
                //@ drop_length(values);
                //@ close iter_to_deallocate(currentThread, v, id, front, count);
                self.forget_remaining_elements();
                let chunk_err_plain = Err(array::IntoIter::new_unchecked(raw_ary, 0..len));
                //@ close <std::result::Result<[T; N], std::array::IntoIter<T, N>>>.own(currentThread, chunk_err_plain);
                return chunk_err_plain;
            }
        }

        // SAFETY: `len` is larger than the array size. Copy a fixed amount here to fully initialize
        // the array.
        unsafe {
            //@ open vec::into_iter::iter_range(v, front, count);
            //@ open_points_to(receiver);
            //@ iter_lifetime(currentThread, v.alloc, id, base_ptr(v), v.cap);
            //@ array_at_lft_split(front_ptr(v), n);
            //@ foreach_split(values, own(currentThread), n);
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
            //@ let loan = lifetime_token_trade(func_lft, 1/2, id.lft);
            //@ open_array_at_lft(front_ptr(v), loan);
            //@ Array_to_array::<std::mem::MaybeUninit<T>, N>(&raw_ary);
            //@ ch24_open_array_maybeuninit(&raw_ary as *std::mem::MaybeUninit<T>, n);
            ptr::copy_nonoverlapping(self.ptr.as_ptr(), raw_ary.as_mut_ptr() as *mut T, N);
            //@ close_array_at_lft(front_ptr(v));
            //@ lifetime_token_trade_back(loan, id.lft);
            //@ array_at_lft_to_array_at_lft_(front_ptr(v));
            //@ ch24_close_array_maybeuninit(&raw_ary as *std::mem::MaybeUninit<T>, n);
            //@ ch24_array_to_value::<std::mem::MaybeUninit<T>, N>(&raw_ary);
            //@ ch24_own_into_maybeuninit(take(n, values), currentThread);
            //@ ch24_initialized_to_standard(currentThread, map(std::mem::MaybeUninit::new, take(n, values)));
            //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
            //@ mul_mono_l(n, v.cap, std::mem::size_of::<T>());
            //@ mul_mono_l(0, n, std::mem::size_of::<T>());
            //@ std::ptr::NonNull_as_ptr_as_usize_nonzero(v.ptr);
            self.ptr = non_null_add__VeriFast_wrapper(self.ptr, N);
            //@ close_points_to(receiver);
            //@ assert *receiver |-> ?after;
            //@ open raw_vec::spare_ranges(id, base_ptr(v), v.cap, front, front + count);
            //@ assert array_at_lft_(id.lft, base_ptr(v), front, ?before);
            //@ vec::join_spare_segments(id.lft, base_ptr(v), front, n, before, map(some, take(n, values)));
            //@ close raw_vec::spare_ranges(id, base_ptr(v), v.cap, front + n, front + count);
            //@ close vec::into_iter::iter_range(after, front + n, count - n);
            //@ close vec::into_iter::iter_contents(currentThread, after, id, front + n, drop(n, values));
            let chunk_ok_plain = Ok(raw_ary.transpose().assume_init());
            //@ close <std::result::Result<[T; N], std::array::IntoIter<T, N>>>.own(currentThread, chunk_ok_plain);
            chunk_ok_plain
        }
    }

    #[inline]
    fn fold<B, F>(self, mut accum: B, mut f: F) -> B
    where
        F: FnMut(B, T) -> B,
    /*@
    req thread_token(currentThread) &*& vec::into_iter::iter_contents(currentThread, self, ?id, ?front0, ?values0) &*&
        <B>.own(currentThread, accum) &*& <F>.own(currentThread, f);
    @*/
    //@ ens thread_token(currentThread) &*& <B>.own(currentThread, result);
    //@ on_unwind_ens thread_token(currentThread);
    /*@ safety_proof { open vec::into_iter::IntoIter_own::<T, A>(_t, self); call(); } @*/
    {
        let mut iter = self;
        //@ let iter_addr = &iter;
        //@ let accum_addr = &accum;
        //@ let callback_addr = &f;
        //@ close_points_to(iter_addr);
        //@ assert *iter_addr |-> ?initial;
        //@ assert initial == self;
        //@ assert [1/2]points_to_::<T>(?tmp_slot1, _) &*& [1/2]points_to_::<T>(?tmp_slot2, _);
        if T::IS_ZST {
            //@ open vec::into_iter::iter_contents(currentThread, self, id, front0, values0);
            //@ open vec::into_iter::iter_range(self, front0, length(values0));
            //@ close vec::into_iter::iter_range(self, 0, length(values0));
            //@ close vec::into_iter::iter_contents(currentThread, self, id, 0, values0);
            #[cfg_attr(
                all(kani, not(no_global_oom_handling)),
                safety::loop_invariant(verify::zst_cursor(iter.buf, iter.ptr))
            )]
            loop {
                /*@
                inv thread_token(currentThread) &*& lifetime_token(func_lft) &*&
                    *iter_addr |-> ?v &*& vec::into_iter::iter_contents(currentThread, v, ?cur_id, 0, ?values) &*&
                    *accum_addr |-> ?acc &*& <B>.own(currentThread, acc) &*& *callback_addr |-> ?callback &*& <F>.own(currentThread, callback) &*& [1/2]points_to_::<T>(tmp_slot1, _) &*& [1/2]points_to_::<T>(tmp_slot2, _);
                @*/
                //@ open vec::into_iter::iter_contents(currentThread, v, cur_id, 0, values);
                //@ iter_range_equal(v, 0, length(values));
                //@ open vec::into_iter::iter_range(v, 0, length(values));
                //@ open_points_to(iter_addr);
                if pointer_ne__VeriFast_wrapper(iter.ptr.as_ptr(), cast_mut__VeriFast_wrapper(iter.end)) {
                    //@ let p = front_ptr(v);
                    //@ iter_lifetime(currentThread, v.alloc, cur_id, base_ptr(v), v.cap);
                    //@ front_slot(currentThread, cur_id.lft, p, values);
                    //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), cur_id.lft);
                    //@ let loan = lifetime_token_trade(func_lft, 1/2, cur_id.lft);
                    //@ open_points_to_at_lft(p, loan);
                    // SAFETY: we just checked that `iter.ptr` is in bounds.
                    let tmp = unsafe { non_null_read__VeriFast_wrapper(iter.ptr) };
                    //@ close_points_to_at_lft(p);
                    //@ lifetime_token_trade_back(loan, cur_id.lft);
                    //@ leak points_to_at_lft(cur_id.lft, p, head(values));
                    // See `next` for why we subtract from `end` here.
                    iter.end = wrapping_byte_decrement__VeriFast_wrapper(iter.end);
                    //@ close_points_to(iter_addr);
                    //@ assert *iter_addr |-> ?after;
                    //@ open raw_vec::spare_ranges(cur_id, base_ptr(v), v.cap, 0, length(values));
                    //@ close raw_vec::spare_ranges(cur_id, base_ptr(v), v.cap, 0, length(values) - 1);
                    //@ close vec::into_iter::iter_range(after, 0, length(values) - 1);
                    //@ close vec::into_iter::iter_contents(currentThread, after, cur_id, 0, tail(values));
                    //@ close vec::into_iter::IntoIter_own::<T, A>(currentThread, after);
                    accum = unsafe { fold_element__VeriFast_wrapper(&mut f, accum, tmp) };
                    //@ open vec::into_iter::IntoIter_own::<T, A>(currentThread, after);
                    //@ open vec::into_iter::iter_contents(currentThread, after, ?next_id, ?next_front, ?next_values);
                    //@ open vec::into_iter::iter_range(after, next_front, length(next_values));
                    //@ close vec::into_iter::iter_range(after, 0, length(next_values));
                    //@ close vec::into_iter::iter_contents(currentThread, after, next_id, 0, next_values);
                } else {
                    //@ close_points_to(iter_addr);
                    //@ close vec::into_iter::iter_range(v, 0, length(values));
                    //@ close vec::into_iter::iter_contents(currentThread, v, cur_id, 0, values);
                    break;
                }
            }
        } else {
            // SAFETY: `iter.end` can only be null if `T` is a ZST.
            #[cfg_attr(
                all(kani, not(no_global_oom_handling)),
                safety::loop_invariant(verify::cursor_range(
                    iter.buf,
                    iter.ptr,
                    iter.end,
                    iter.cap,
                    on_entry((iter.buf, iter.ptr, iter.end, iter.cap)),
                ))
            )]
            loop {
                /*@
                inv thread_token(currentThread) &*& lifetime_token(func_lft) &*&
                    *iter_addr |-> ?v &*& vec::into_iter::iter_contents(currentThread, v, ?cur_id, ?front, ?values) &*&
                    *accum_addr |-> ?acc &*& <B>.own(currentThread, acc) &*& *callback_addr |-> ?callback &*& <F>.own(currentThread, callback) &*& [1/2]points_to_::<T>(tmp_slot1, _) &*& [1/2]points_to_::<T>(tmp_slot2, _);
                @*/
                //@ open vec::into_iter::iter_contents(currentThread, v, cur_id, front, values);
                //@ iter_range_equal(v, front, length(values));
                //@ open vec::into_iter::iter_range(v, front, length(values));
                //@ open_points_to(iter_addr);
                if pointer_ne__VeriFast_wrapper(iter.ptr.as_ptr(), cast_mut__VeriFast_wrapper(iter.end)) {
                    //@ let p = front_ptr(v);
                    //@ let base = base_ptr(v);
                    //@ iter_lifetime(currentThread, v.alloc, cur_id, base, v.cap);
                    //@ front_slot(currentThread, cur_id.lft, p, values);
                    //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), cur_id.lft);
                    //@ let loan = lifetime_token_trade(func_lft, 1/2, cur_id.lft);
                    //@ open_points_to_at_lft(p, loan);
                    // SAFETY: we just checked that `iter.ptr` is in bounds.
                    let tmp = unsafe { non_null_read__VeriFast_wrapper(iter.ptr) };
                    //@ close_points_to_at_lft(p);
                    //@ lifetime_token_trade_back(loan, cur_id.lft);
                    // SAFETY: the maximum this can be is `iter.end`.
                    // Increment `iter.ptr` first to avoid double dropping in the event of a panic.
                    //@ iter_element_layout::<T>();
                    iter.ptr = unsafe { non_null_increment__VeriFast_wrapper(iter.ptr) };
                    //@ close_points_to(iter_addr);
                    //@ assert *iter_addr |-> ?after;
                    //@ open raw_vec::spare_ranges(cur_id, base, v.cap, front, front + length(values));
                    //@ extend_prefix(cur_id, base, front, head(values));
                    //@ close raw_vec::spare_ranges(cur_id, base, v.cap, front + 1, front + length(values));
                    //@ close vec::into_iter::iter_range(after, front + 1, length(values) - 1);
                    //@ close vec::into_iter::iter_contents(currentThread, after, cur_id, front + 1, tail(values));
                    //@ close vec::into_iter::IntoIter_own::<T, A>(currentThread, after);
                    accum = unsafe { fold_element__VeriFast_wrapper(&mut f, accum, tmp) };
                    //@ open vec::into_iter::IntoIter_own::<T, A>(currentThread, after);
                } else {
                    //@ close_points_to(iter_addr);
                    //@ close vec::into_iter::iter_range(v, front, length(values));
                    //@ close vec::into_iter::iter_contents(currentThread, v, cur_id, front, values);
                    break;
                }
            }
        }

        // There are in fact no remaining elements to forget, but by doing this we can avoid
        // potentially generating a needless loop to drop the elements that cannot exist at
        // this point.
        //@ assert *iter_addr |-> ?exhausted;
        //@ open vec::into_iter::iter_contents(currentThread, exhausted, ?end_id, ?end_front, ?remaining);
        //@ assert length(remaining) == 0;
        //@ open array_at_lft(end_id.lft, front_ptr(exhausted), 0, remaining);
        //@ close array_at_lft_::<T>(end_id.lft, front_ptr(exhausted), 0, []);
        //@ open foreach::<T>([], own(currentThread));
        //@ close iter_to_deallocate(currentThread, exhausted, end_id, end_front, 0);
        //@ open_points_to(iter_addr);
        iter.forget_remaining_elements_and_dealloc();

        accum
    }

    #[inline]
    fn try_fold<'s, B, F, R>(&'s mut self, mut accum: B, mut f: F) -> R
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> R,
        R: core::ops::Try<Output = B>,
    /*@
    req thread_token(currentThread) &*& *self |-> ?entry &*&
        vec::into_iter::iter_contents(currentThread, entry, ?id, ?first, ?before) &*&
        <B>.own(currentThread, accum) &*& <F>.own(currentThread, f);
    @*/
    /*@
    ens thread_token(currentThread) &*&
        try_fold_recovery(currentThread, self, entry, id, first, before) &*&
        <R>.own(currentThread, result);
    @*/
    /*@
    on_unwind_ens thread_token(currentThread) &*&
        try_fold_recovery(currentThread, self, entry, id, first, before);
    @*/
    /*@
    safety_proof {
        let content = vec::into_iter::IntoIter_full_borrow_content::<T, A>(_t, self);
        assert [?receiver]lifetime_token('s);
        open_full_borrow(receiver, 's, content);
        open vec::into_iter::IntoIter_full_borrow_content::<T, A>(_t, self)();
        open vec::into_iter::IntoIter_own::<T, A>(_t, *self);
        call();
        open try_fold_recovery(_t, self, _, _, _, _);
        open exists::<usize>(_);
        close vec::into_iter::IntoIter_own::<T, A>(_t, *self);
        open_points_to(self);
        close vec::into_iter::IntoIter_full_borrow_content::<T, A>(_t, self)();
        close_full_borrow(content);
        leak full_borrow('s, content);
    }
    @*/
    {
        //@ let accum_addr = &accum;
        //@ let callback_addr = &f;
        //@ open vec::into_iter::iter_contents(currentThread, entry, id, first, before);
        //@ open vec::into_iter::iter_range(entry, first, length(before));
        //@ close vec::into_iter::iter_range(entry, first, length(before));
        //@ close vec::into_iter::iter_contents(currentThread, entry, id, first, before);
        //@ close exists::<usize>(0);
        //@ close try_fold_recovery(currentThread, self, entry, id, first, before);
        //@ assert [1/2]points_to_::<T>(?tmp_slot1, _) &*& [1/2]points_to_::<T>(?tmp_slot2, _);
        if T::IS_ZST {
            #[cfg_attr(
                all(kani, not(no_global_oom_handling)),
                safety::loop_invariant(verify::zst_cursor(self.buf, self.ptr))
            )]
            loop {
                /*@
                inv thread_token(currentThread) &*& lifetime_token(func_lft) &*&
                    try_fold_recovery(currentThread, self, entry, id, first, before) &*&
                    *accum_addr |-> ?acc &*& <B>.own(currentThread, acc) &*& *callback_addr |-> ?callback &*& <F>.own(currentThread, callback) &*&
                    [1/2]points_to_::<T>(tmp_slot1, _) &*& [1/2]points_to_::<T>(tmp_slot2, _);
                @*/
                //@ open try_fold_recovery(currentThread, self, entry, id, first, before);
                //@ open exists::<usize>(?consumed);
                //@ assert *self |-> ?v;
                //@ let values = drop(consumed, before);
                //@ open vec::into_iter::iter_contents(currentThread, v, id, 0, values);
                //@ iter_range_equal(v, 0, length(values));
                //@ open vec::into_iter::iter_range(v, 0, length(values));
                //@ open_points_to(self);
                if pointer_ne__VeriFast_wrapper(self.ptr.as_ptr(), cast_mut__VeriFast_wrapper(self.end)) {
                    //@ let p = front_ptr(v);
                    //@ iter_lifetime(currentThread, v.alloc, id, base_ptr(v), v.cap);
                    //@ front_slot(currentThread, id.lft, p, values);
                    //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
                    //@ let loan = lifetime_token_trade(func_lft, 1/2, id.lft);
                    //@ open_points_to_at_lft(p, loan);
                    // SAFETY: we just checked that `self.ptr` is in bounds.
                    let tmp = unsafe { non_null_read__VeriFast_wrapper(self.ptr) };
                    //@ close_points_to_at_lft(p);
                    //@ lifetime_token_trade_back(loan, id.lft);
                    //@ leak points_to_at_lft(id.lft, p, head(values));
                    // See `next` for why we subtract from `end` here.
                    self.end = wrapping_byte_decrement__VeriFast_wrapper(self.end);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?after;
                    //@ open raw_vec::spare_ranges(id, base_ptr(v), v.cap, 0, length(values));
                    //@ close raw_vec::spare_ranges(id, base_ptr(v), v.cap, 0, length(values) - 1);
                    //@ close vec::into_iter::iter_range(after, 0, length(values) - 1);
                    //@ close vec::into_iter::iter_contents(currentThread, after, id, 0, tail(values));
                    //@ drop_n_plus_one(consumed, before);
                    //@ close exists::<usize>(consumed + 1);
                    //@ close try_fold_recovery(currentThread, self, entry, id, first, before);
                    accum = unsafe { try_fold_element__VeriFast_wrapper(&mut f, accum, tmp) }?;
                } else {
                    //@ close_points_to(self);
                    //@ close vec::into_iter::iter_range(v, 0, length(values));
                    //@ close vec::into_iter::iter_contents(currentThread, v, id, 0, values);
                    //@ close exists::<usize>(consumed);
                    //@ close try_fold_recovery(currentThread, self, entry, id, first, before);
                    break;
                }
            }
        } else {
            // SAFETY: `self.end` can only be null if `T` is a ZST.
            #[cfg_attr(
                all(kani, not(no_global_oom_handling)),
                safety::loop_invariant(verify::cursor_range(
                    self.buf,
                    self.ptr,
                    self.end,
                    self.cap,
                    on_entry((self.buf, self.ptr, self.end, self.cap)),
                ))
            )]
            loop {
                /*@
                inv thread_token(currentThread) &*& lifetime_token(func_lft) &*&
                    try_fold_recovery(currentThread, self, entry, id, first, before) &*&
                    *accum_addr |-> ?acc &*& <B>.own(currentThread, acc) &*& *callback_addr |-> ?callback &*& <F>.own(currentThread, callback) &*&
                    [1/2]points_to_::<T>(tmp_slot1, _) &*& [1/2]points_to_::<T>(tmp_slot2, _);
                @*/
                //@ open try_fold_recovery(currentThread, self, entry, id, first, before);
                //@ open exists::<usize>(?consumed);
                //@ assert *self |-> ?v;
                //@ let values = drop(consumed, before);
                //@ let front = first + consumed;
                //@ open vec::into_iter::iter_contents(currentThread, v, id, front, values);
                //@ iter_range_equal(v, front, length(values));
                //@ open vec::into_iter::iter_range(v, front, length(values));
                //@ let guard_end_steps = front + length(values);
                //@ let guard_elem_size = std::mem::size_of::<T>();
                //@ iter_element_layout::<T>();
                //@ assert 0 < guard_elem_size;
                //@ mul_mono_l(0, guard_end_steps, guard_elem_size);
                //@ let guard_base = base_ptr(v);
                //@ assert 0 < guard_base as usize;
                //@ assert v.end as usize == guard_base as usize + guard_end_steps * guard_elem_size;
                //@ assert (v.end as pointer).metadata == pointer_metadata_none;
                //@ assert v.end as usize != 0;
                //@ open_points_to(self);
                if pointer_ne__VeriFast_wrapper(self.ptr.as_ptr(), cast_mut__VeriFast_wrapper(self.end)) {
                    //@ let p = front_ptr(v);
                    //@ let base = base_ptr(v);
                    //@ iter_lifetime(currentThread, v.alloc, id, base, v.cap);
                    //@ front_slot(currentThread, id.lft, p, values);
                    //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
                    //@ let loan = lifetime_token_trade(func_lft, 1/2, id.lft);
                    //@ open_points_to_at_lft(p, loan);
                    // SAFETY: we just checked that `self.ptr` is in bounds.
                    let tmp = unsafe { non_null_read__VeriFast_wrapper(self.ptr) };
                    //@ close_points_to_at_lft(p);
                    //@ lifetime_token_trade_back(loan, id.lft);
                    // SAFETY: the maximum this can be is `self.end`.
                    // Increment `self.ptr` first to avoid double dropping in the event of a panic.
                    //@ iter_element_layout::<T>();
                    self.ptr = unsafe { non_null_increment__VeriFast_wrapper(self.ptr) };
                    //@ close_points_to(self);
                    //@ assert *self |-> ?after;
                    //@ open raw_vec::spare_ranges(id, base, v.cap, front, front + length(values));
                    //@ extend_prefix(id, base, front, head(values));
                    //@ close raw_vec::spare_ranges(id, base, v.cap, front + 1, front + length(values));
                    //@ close vec::into_iter::iter_range(after, front + 1, length(values) - 1);
                    //@ close vec::into_iter::iter_contents(currentThread, after, id, front + 1, tail(values));
                    //@ drop_n_plus_one(consumed, before);
                    //@ close exists::<usize>(consumed + 1);
                    //@ close try_fold_recovery(currentThread, self, entry, id, first, before);
                    accum = unsafe { try_fold_element__VeriFast_wrapper(&mut f, accum, tmp) }?;
                } else {
                    //@ close_points_to(self);
                    //@ close vec::into_iter::iter_range(v, front, length(values));
                    //@ close vec::into_iter::iter_contents(currentThread, v, id, front, values);
                    //@ close exists::<usize>(consumed);
                    //@ close try_fold_recovery(currentThread, self, entry, id, first, before);
                    break;
                }
            }
        }
        // &mut self retains the allocation, including after residual conversion.
        R::from_output(accum)
    }

    #[requires(i < self.len())]
    #[cfg_attr(kani, kani::modifies(self))]
    unsafe fn __iterator_get_unchecked(&mut self, i: usize) -> T
    where
        Self: TrustedRandomAccessNoCoerce,
    /*@
    req *self |-> ?v &*& vec::into_iter::iter_contents(currentThread, v, ?id, ?front, ?values) &*&
        0 <= i &*& i < length(values) &*& <T>.own(currentThread, nth(i, values));
    @*/
    /*@
    ens *self |-> v &*& vec::into_iter::iter_contents(currentThread, v, id, front, values) &*&
        result == nth(i, values) &*& <T>.own(currentThread, result);
    @*/
    {
        // SAFETY: the caller must guarantee that `i` is in bounds of the
        // `Vec<T>`, so `i` cannot overflow an `isize`, and the `self.ptr.add(i)`
        // is guaranteed to pointer to an element of the `Vec<T>` and
        // thus guaranteed to be valid to dereference.
        //
        // Also note the implementation of `Self: TrustedRandomAccess` requires
        // that `T: Copy` so reading elements from the buffer doesn't invalidate
        // them for `Drop`.
        // The extra element-ownership witness models the Copy requirement of
        // this module's only NonDrop implementation.
        //@ open vec::into_iter::iter_contents(currentThread, v, id, front, values);
        //@ iter_lifetime(currentThread, v.alloc, id, base_ptr(v), v.cap);
        //@ open vec::into_iter::iter_range(v, front, length(values));
        //@ let p = front_ptr(v);
        //@ let k = id.lft;
        //@ array_at_lft_split(p, i);
        //@ drop_n_plus_one(i, values);
        //@ open array_at_lft(k, p + i, length(values) - i, drop(i, values));
        //@ points_to_at_lft_inv(p + i);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), k);
        //@ let loan = lifetime_token_trade(func_lft, 1/2, k);
        //@ open_points_to_at_lft(p + i, loan);
        //@ if std::mem::size_of::<T>() > 0 { mul_mono_l(i, v.cap, std::mem::size_of::<T>()); }
        //@ open_points_to(self);
        let value = unsafe { non_null_read__VeriFast_wrapper(non_null_add__VeriFast_wrapper(self.ptr, i)) };
        //@ close_points_to(self);
        //@ close_points_to_at_lft(p + i);
        //@ lifetime_token_trade_back(loan, k);
        //@ close array_at_lft(k, p + i, length(values) - i, drop(i, values));
        //@ vec::join_initialized_segments(k, p, i, length(values) - i, take(i, values), drop(i, values));
        //@ close vec::into_iter::iter_range(v, front, length(values));
        //@ close vec::into_iter::iter_contents(currentThread, v, id, front, values);
        value
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A: Allocator> DoubleEndedIterator for IntoIter<T, A> {
    #[inline]
    fn next_back(&mut self) -> Option<T>
    //@ req *self |-> ?v &*& vec::into_iter::iter_contents(currentThread, v, ?id, ?front, ?values);
    /*@
    ens *self |-> ?w &*& w.buf == v.buf &*& w.cap == v.cap &*& w.alloc == v.alloc &*&
        if length(values) == 0 {
            result == std::option::Option::None &*& vec::into_iter::iter_contents(currentThread, w, id, front, values)
        } else {
            result == std::option::Option::Some(nth(length(values) - 1, values)) &*& <T>.own(currentThread, nth(length(values) - 1, values)) &*&
            vec::into_iter::iter_contents(currentThread, w, id, front, take(length(values) - 1, values))
        };
    @*/
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open vec::into_iter::IntoIter_own::<T, A>(_t, *self);
        let outcome = call();
        match outcome {
            returning(r) => {
                close vec::into_iter::IntoIter_own::<T, A>(_t, *self);
                close std::option::Option_own::<T>(_t, r);
            }
            unwinding => {}
        }
    }
    @*/
    {
        //@ open vec::into_iter::iter_contents(currentThread, v, id, front, values);
        //@ iter_range_equal(v, front, length(values));
        //@ open vec::into_iter::iter_range(v, front, length(values));
        //@ open_points_to(self);
        let p =
        if T::IS_ZST {
            if pointer_eq__VeriFast_wrapper(self.ptr.as_ptr(), self.end as *mut _) {
                //@ close_points_to(self);
                //@ close vec::into_iter::iter_range(v, front, length(values));
                //@ close vec::into_iter::iter_contents(currentThread, v, id, front, values);
                return None;
            }
            // See above for why 'ptr.offset' isn't used
            self.end = wrapping_byte_decrement__VeriFast_wrapper(self.end);
            // Note that even though this is next_back() we're reading from `self.ptr`, not
            // `self.end`. We track our length using the byte offset from `self.ptr` to `self.end`,
            // so the end pointer may not be suitably aligned for T.
            // ignore-tidy-undocumented-unsafe
            self.ptr.as_ptr()
        } else {
            if pointer_eq__VeriFast_wrapper(self.ptr.as_ptr(), cast_mut__VeriFast_wrapper(self.end)) {
                //@ close_points_to(self);
                //@ close vec::into_iter::iter_range(v, front, length(values));
                //@ close vec::into_iter::iter_contents(currentThread, v, id, front, values);
                return None;
            }
            // ignore-tidy-undocumented-unsafe
            unsafe {
                //@ array_at_lft_split(front_ptr(v), length(values) - 1);
                self.end = self.end.sub(1);
                self.end
            }
        };
        //@ close_points_to(self);
        //@ let base = base_ptr(v);
        //@ let back = front + length(values);
        //@ let remain = length(values) - 1;
        //@ if std::mem::size_of::<T>() == 0 { array_at_lft_split(front_ptr(v), remain); }
        //@ foreach_split(values, own(currentThread), remain);
        //@ drop_n_plus_one(remain, values);
        //@ iter_lifetime(currentThread, v.alloc, id, base, v.cap);
        //@ front_slot(currentThread, id.lft, p as *T, drop(remain, values));
        //@ open array_at_lft(id.lft, p as *T + 1, 0, []);
        //@ open foreach::<T>([], own(currentThread));
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
        //@ let loan = lifetime_token_trade(func_lft, 1/2, id.lft);
        //@ open_points_to_at_lft(p as *T, loan);
        let value = unsafe { ptr::read(p) };
        //@ close_points_to_at_lft(p as *T);
        //@ lifetime_token_trade_back(loan, id.lft);
        /*@ {
        open raw_vec::spare_ranges(id, base, v.cap, front, back);
        if std::mem::size_of::<T>() == 0 {
            leak points_to_at_lft(id.lft, p as *T, value);
        } else {
            extend_suffix(id, base, back, v.cap, value);
        }
        close raw_vec::spare_ranges(id, base, v.cap, front, back - 1);
        close vec::into_iter::iter_range(*self, front, remain);
        close vec::into_iter::iter_contents(currentThread, *self, id, front, take(remain, values));
        } @*/
        Some(value)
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
    fn advance_back_by<'a>(mut self: &'a mut Self, n: usize) -> Result<(), NonZero<usize>>
    /*@
    req thread_token(currentThread) &*& *self |-> ?v &*& vec::into_iter::iter_contents(currentThread, v, ?id, ?front, ?values);
    @*/
    /*@
    ens thread_token(currentThread) &*& *self |-> ?w &*&
        w.buf == v.buf &*& w.cap == v.cap &*& w.alloc == v.alloc &*&
        exists::<usize>(?step) &*& step == (if n < length(values) { n } else { length(values) }) &*&
        vec::into_iter::iter_contents(currentThread, w, id, front, take(length(values) - step, values)) &*&
        std::result::Result_own::<(), std::num::NonZero<usize>>(currentThread, result) &*&
        match result {
            Result::Ok(u) => n == step,
            Result::Err(left) => n > step &*& left.get() == n - step
        };
    @*/
    /*@
    on_unwind_ens thread_token(currentThread) &*& *self |-> ?w &*&
        w.buf == v.buf &*& w.cap == v.cap &*& w.alloc == v.alloc &*&
        exists::<usize>(?step) &*& step == (if n < length(values) { n } else { length(values) }) &*&
        vec::into_iter::iter_contents(currentThread, w, id, front, take(length(values) - step, values));
    @*/
    /*@
    safety_proof {
        assert [?q]lifetime_token('a);
        open_full_borrow(q, 'a, vec::into_iter::IntoIter_full_borrow_content::<T, A>(_t, self));
        open vec::into_iter::IntoIter_full_borrow_content::<T, A>(_t, self)();
        open vec::into_iter::IntoIter_own::<T, A>(_t, *self);
        let r = call();
        open exists::<usize>(_);
        close vec::into_iter::IntoIter_own::<T, A>(_t, *self);
        open_points_to(self);
        close vec::into_iter::IntoIter_full_borrow_content::<T, A>(_t, self)();
        close_full_borrow(vec::into_iter::IntoIter_full_borrow_content::<T, A>(_t, self));
        leak full_borrow('a, vec::into_iter::IntoIter_full_borrow_content::<T, A>(_t, self));
    }
    @*/
    {
        //@ iter_contents_aligned(currentThread, v, id, front, values);
        //@ open vec::into_iter::iter_contents(currentThread, v, id, front, values);
        //@ let outer = precreate_ref(&self);
        //@ init_ref_readonly(outer, 1/2);
        let args = (&self,);
        //@ open raw_vec::backing_allocation(currentThread, v.alloc, id, base_ptr(v), v.cap);
        let step_size = unsafe { iter_len_mut__VeriFast_wrapper/*@::<T, A, 'a, 'a>@*/(args) }.min(n);
        //@ close raw_vec::backing_allocation(currentThread, v.alloc, id, base_ptr(v), v.cap);
        //@ end_ref_readonly(outer);
        //@ let count = length(values);
        //@ open vec::into_iter::iter_range(v, front, count);
        //@ let kept = count - step_size;
        //@ let dropped = drop(kept, values);
        //@ vec::split_owned_segment(id.lft, currentThread, front_ptr(v), count, kept, values);
        //@ open_points_to(self);
        if T::IS_ZST {
            // SAFETY: same as for advance_by()
            self.end = wrapping_byte_sub__VeriFast_wrapper(self.end, step_size);
        } else {
            // SAFETY: same as for advance_by()
            //@ iter_element_layout::<T>();
            //@ mul_mono_l(1, std::mem::size_of::<T>(), step_size);
            //@ mul_mono_l(step_size, v.cap, std::mem::size_of::<T>());
            self.end = unsafe { self.end.sub(step_size) };
        }
        let to_drop = if T::IS_ZST {
            // ZST may cause unalignment
            dangling__VeriFast_wrapper::<T>().as_ptr().cast_slice(step_size)
        } else {
            cast_mut__VeriFast_wrapper(same_type_cast__VeriFast_wrapper(self.end)).cast_slice(step_size)
        };
        //@ close_points_to(self);
        /*@
        if std::mem::size_of::<T>() == 0 {
            let dest = to_drop as *T;
            std::ptr::NonNull_Sized_as_ptr(v.ptr);
            assert front_ptr(v) + kept == front_ptr(v);
            length_drop(kept, values);
            std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
            let align = std::mem::align_of::<T>();
            div_rem_nonneg_unique(align, align, 1, 0);
            rebase_zst_segment(id.lft, front_ptr(v), dest, dropped);
        }
        @*/
        //@ let base = base_ptr(v);
        //@ iter_lifetime(currentThread, v.alloc, id, base, v.cap);
        /*@ if std::mem::size_of::<T>() != 0 {
            vec::aligned_element_offset(front_ptr(v), kept);
        } @*/
        //@ close_points_to_slice_at_lft(to_drop);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
        //@ let loan = lifetime_token_trade(func_lft, 1/2, id.lft);
        //@ open_points_to_at_lft(to_drop, loan);
        //@ close <[T]>.own(currentThread, slice_of_elems(dropped));
        // SAFETY: same as for advance_by()
        unsafe {
            ptr::drop_in_place(to_drop)/*@~unwind {
         close_points_to_at_lft_(to_drop);
         lifetime_token_trade_back(loan, id.lft);
         open_points_to_slice_at_lft_(to_drop);
         {
        let back = front + count;
        open raw_vec::spare_ranges(id, base, v.cap, front, back);
        if std::mem::size_of::<T>() == 0 {
            leak array_at_lft_(id.lft, to_drop as *T, step_size, _);
        } else {
            assert array_at_lft_(id.lft, to_drop as *T, step_size, ?released);
            assert array_at_lft_(id.lft, base + back, v.cap - back, ?suffix);
            vec::join_spare_segments(id.lft, to_drop as *T, step_size, v.cap - back, released, suffix);
        }
        close raw_vec::spare_ranges(id, base, v.cap, front, back - step_size);
        close vec::into_iter::iter_range(*self, front, kept);
        close vec::into_iter::iter_contents(currentThread, *self, id, front, take(kept, values));
        close exists(step_size);
        } 
            } @*/;
        }
        //@ close_points_to_at_lft_(to_drop);
        //@ lifetime_token_trade_back(loan, id.lft);
        //@ open_points_to_slice_at_lft_(to_drop);
        /*@ {
        let back = front + count;
        open raw_vec::spare_ranges(id, base, v.cap, front, back);
        if std::mem::size_of::<T>() == 0 {
            leak array_at_lft_(id.lft, to_drop as *T, step_size, _);
        } else {
            assert array_at_lft_(id.lft, to_drop as *T, step_size, ?released);
            assert array_at_lft_(id.lft, base + back, v.cap - back, ?suffix);
            vec::join_spare_segments(id.lft, to_drop as *T, step_size, v.cap - back, released, suffix);
        }
        close raw_vec::spare_ranges(id, base, v.cap, front, back - step_size);
        close vec::into_iter::iter_range(*self, front, kept);
        close vec::into_iter::iter_contents(currentThread, *self, id, front, take(kept, values));
        close exists(step_size);
        } @*/
        advance_result__VeriFast_wrapper(n - step_size)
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

struct IntoIterDropGuard<'a, T, A: Allocator>(*mut IntoIter<T, A>, PhantomData<&'a ()>);

/*@
pred_ctor drop_guard_slot<T, A>(p: *IntoIter<T, A>, v: IntoIter<T, A>)() = *p |-> v;

pred<'a, T, A> <vec::into_iter::IntoIterDropGuard<'a, T, A>>.own(t, g) =
    iter_to_deallocate(t, ?v, ?id, ?front, ?count) &*&
    full_borrow('a, drop_guard_slot(g.0, v));

lem vec::into_iter::IntoIterDropGuard_own_mono<'a0, 'a1, T, A>()
    req type_interp::<T>() &*& type_interp::<A>() &*&
        vec::into_iter::IntoIterDropGuard_own::<'a0, T, A>(?t, ?v) &*&
        lifetime_inclusion('a1, 'a0) == true;
    ens type_interp::<T>() &*& type_interp::<A>() &*&
        vec::into_iter::IntoIterDropGuard_own::<'a1, T, A>(t, vec::into_iter::IntoIterDropGuard::<'a1, T, A> { 0: v.0 });
{
    open vec::into_iter::IntoIterDropGuard_own::<'a0, T, A>(t, v);
    assert iter_to_deallocate(t, ?inner, _, _, _);
    full_borrow_mono('a0, 'a1, drop_guard_slot(v.0, inner));
    close vec::into_iter::IntoIterDropGuard_own::<'a1, T, A>(t, vec::into_iter::IntoIterDropGuard::<'a1, T, A> { 0: v.0 });
}
@*/

impl<'a, T, A: Allocator> Drop for IntoIterDropGuard<'a, T, A> {
    fn drop(&mut self)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        vec::into_iter::IntoIterDropGuard_full_borrow_content::<'a, T, A>(t, self)();
    @*/
    //@ ens thread_token(t) &*& (*self).0 |-> ?p;
    //@ on_unwind_ens thread_token(t) &*& (*self).0 |-> ?p;
    {
        //@ open vec::into_iter::IntoIterDropGuard_full_borrow_content::<'a, T, A>(t, self)();
        //@ open vec::into_iter::IntoIterDropGuard_own::<'a, T, A>(t, *self);
        //@ open_points_to(self);
        //@ let p = (*self).0;
        //@ assert iter_to_deallocate(t, ?v, _, _, _);
        //@ let loan = lifetime_token_trade(func_lft, 1/2, 'a);
        //@ open_full_borrow(loan, 'a, drop_guard_slot(p, v));
        //@ open drop_guard_slot::<T, A>(p, v)();
        // ignore-tidy-undocumented-unsafe
        unsafe {
            (*self.0).dealloc_only()/*@~unwind {
                close drop_guard_slot::<T, A>(p, v)();
                close_full_borrow(drop_guard_slot(p, v));
                lifetime_token_trade_back(loan, 'a);
                leak full_borrow('a, drop_guard_slot(p, v));
            } @*/;
        }
        //@ close drop_guard_slot::<T, A>(p, v)();
        //@ close_full_borrow(drop_guard_slot(p, v));
        //@ lifetime_token_trade_back(loan, 'a);
        //@ leak full_borrow('a, drop_guard_slot(p, v));
    }
}

unsafe fn drop_with_guard<'a, T, A: Allocator>(this: *mut IntoIter<T, A>)
/*@
req thread_token(currentThread) &*& [?qa]lifetime_token('a) &*& *this |-> ?v &*&
    vec::into_iter::iter_contents(currentThread, v, ?id, ?front, ?values);
@*/
/*@
ens thread_token(currentThread) &*& [qa]lifetime_token('a) &*&
    borrow_end_token('a, drop_guard_slot(this, v));
@*/
/*@
on_unwind_ens thread_token(currentThread) &*& [qa]lifetime_token('a) &*&
    borrow_end_token('a, drop_guard_slot(this, v));
@*/
{
    let guard: IntoIterDropGuard<'a, T, A> = IntoIterDropGuard(this, PhantomData);
    //@ iter_contents_aligned(currentThread, v, id, front, values);
    //@ open vec::into_iter::iter_contents(currentThread, v, id, front, values);
    // destroy the remaining elements
    // ignore-tidy-undocumented-unsafe
    unsafe {
        //@ open raw_vec::backing_allocation(currentThread, v.alloc, id, base_ptr(v), v.cap);
        let remaining = (*guard.0).as_raw_mut_slice();
        //@ close raw_vec::backing_allocation(currentThread, v.alloc, id, base_ptr(v), v.cap);
        //@ iter_lifetime(currentThread, v.alloc, id, base_ptr(v), v.cap);
        //@ close_points_to_slice_at_lft(remaining);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
        //@ let loan = lifetime_token_trade(func_lft, 1/2, id.lft);
        //@ open_points_to_at_lft(remaining, loan);
        //@ close <[T]>.own(currentThread, slice_of_elems(values));
        ptr::drop_in_place(remaining)/*@~unwind {
            close_points_to_at_lft_(remaining);
            lifetime_token_trade_back(loan, id.lft);
            open_points_to_slice_at_lft_(remaining);
            close iter_to_deallocate(currentThread, v, id, front, length(values));
            close drop_guard_slot::<T, A>(this, v)();
            borrow('a, drop_guard_slot(this, v));
            close vec::into_iter::IntoIterDropGuard_own::<'a, T, A>(currentThread, guard);
        } @*/;
        //@ close_points_to_at_lft_(remaining);
        //@ lifetime_token_trade_back(loan, id.lft);
        //@ open_points_to_slice_at_lft_(remaining);
    }
    //@ close iter_to_deallocate(currentThread, v, id, front, length(values));
    //@ close drop_guard_slot::<T, A>(this, v)();
    //@ borrow('a, drop_guard_slot(this, v));
    //@ close vec::into_iter::IntoIterDropGuard_own::<'a, T, A>(currentThread, guard);
    // now `guard` will be dropped and do the rest
}

// The strict-unwind profile checks this lifted wrapper and its cleanup helpers.
// Its outcome adapter recovers the fresh lifetime after lexical scope release.
// The generated Drop post retains field storage and ordinary field ownership;
// direct ManuallyDrop contents have already been consumed by the helper.
// Exact original nested-reference-guard source correspondence remains separate:
// native refinement currently stops at helper extraction, before alias comparison.
#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<#[may_dangle] T, A: Allocator> Drop for IntoIter<T, A> {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& t == currentThread &*& vec::into_iter::IntoIter_full_borrow_content::<T, A>(t, self)();
    /*@
    ens thread_token(t) &*& exists::<lifetime_t>(?finished) &*& exists::<IntoIter<T, A>>(?entry) &*&
        lifetime_token(finished) &*& borrow_end_token(finished, drop_guard_slot(self, entry));
    @*/
    /*@
    on_unwind_ens thread_token(t) &*& exists::<lifetime_t>(?finished) &*& exists::<IntoIter<T, A>>(?entry) &*&
        lifetime_token(finished) &*& borrow_end_token(finished, drop_guard_slot(self, entry));
    @*/
    /*@
    safety_proof {
        let outcome = call();
        match outcome {
            returning(result) => {
                open exists::<lifetime_t>(?finished);
                open exists::<IntoIter<T, A>>(?entry);
                end_lifetime(finished);
                borrow_end(finished, drop_guard_slot(self, entry));
                open drop_guard_slot::<T, A>(self, entry)();
                open_points_to(self);
                std::ptr::close_NonNull_own::<T>(_t, entry.buf);
                close usize_own(_t, entry.cap);
                std::ptr::close_NonNull_own::<T>(_t, entry.ptr);
            }
            unwinding => {
                open exists::<lifetime_t>(?finished);
                open exists::<IntoIter<T, A>>(?entry);
                end_lifetime(finished);
                borrow_end(finished, drop_guard_slot(self, entry));
                open drop_guard_slot::<T, A>(self, entry)();
                open_points_to(self);
                std::ptr::close_NonNull_own::<T>(_t, entry.buf);
                close usize_own(_t, entry.cap);
                std::ptr::close_NonNull_own::<T>(_t, entry.ptr);
            }
        }
    }
    @*/
    {
        //@ open vec::into_iter::IntoIter_full_borrow_content::<T, A>(t, self)();
        //@ assert *self |-> ?v;
        //@ open vec::into_iter::IntoIter_own::<T, A>(t, v);
        //@ let k = begin_lifetime();
        //@ close exists::<lifetime_t>(k);
        //@ close exists::<IntoIter<T, A>>(v);
        {
            //@ let_lft 'guard = k;
            //@ lft_of_typeid_of_lft(k);
            unsafe { drop_with_guard/*@::<T, A, 'guard>@*/(self) };
        }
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

#[cfg(kani)]
pub(super) mod verify {
    use core::cell::Cell;
    use core::clone::TrivialClone;
    use core::intrinsics::{arith_offset, transmute_unchecked, wrapping_sub};
    use core::mem::{align_of, size_of};
    use core::ops::ControlFlow;

    use super::*;
    use crate::alloc::{AllocError, Layout};
    use crate::vec::Vec;

    // Non-ZST symbolic allocation cap for CBMC's pointer model: CI runs Kani
    // with `--cbmc-args --object-bits 12`, leaving 52 offset bits (signed
    // offsets `< 2^51`). Capping non-ZST spans at `2^48` bytes matches 48-bit
    // x86-64 virtual addressing and leaves headroom for `2 * cap` growth and
    // alignment without pointer overflow, while keeping lengths symbolic.
    // ZST lengths are unconstrained up to `usize::MAX`.
    pub(in crate::vec) const MODEL_BYTES: usize = 1 << 48;

    #[inline(always)]
    pub(super) fn zst_cursor<T>(buf: NonNull<T>, ptr: NonNull<T>) -> bool {
        // SAFETY: NonNull<T> and a thin raw pointer have the same representation.
        let (buf, ptr): (*mut T, *mut T) =
            unsafe { (transmute_unchecked(buf), transmute_unchecked(ptr)) };
        let addr: usize = unsafe { transmute_unchecked(ptr) };
        ptr == buf && addr & const { align_of::<T>() - 1 } == 0
    }

    #[inline(always)]
    pub(super) fn cursor_range<T>(
        buf: NonNull<T>,
        ptr: NonNull<T>,
        end: *const T,
        cap: usize,
        (start_buf, start_ptr, start_end, start_cap): (NonNull<T>, NonNull<T>, *const T, usize),
    ) -> bool {
        // SAFETY: T is sized, so all three pointer representations are one word.
        let (buf, ptr): (*const T, *const T) =
            unsafe { (transmute_unchecked(buf), transmute_unchecked(ptr)) };
        let (base, front, back): (usize, usize, usize) = unsafe {
            (transmute_unchecked(buf), transmute_unchecked(ptr), transmute_unchecked(end))
        };
        let (start_buf, first): (*const T, usize) =
            unsafe { (transmute_unchecked(start_buf), transmute_unchecked(start_ptr)) };
        let size = const { size_of::<T>() };
        let front_bytes = wrapping_sub(front, base);
        let back_bytes = wrapping_sub(back, base);
        buf == start_buf
            && end == start_end
            && cap == start_cap
            && base != 0
            && base & const { align_of::<T>() - 1 } == 0
            && front >= base
            && front >= first
            && back >= front
            && cap <= const { if T::IS_ZST { 0 } else { (MODEL_BYTES - 1) / size_of::<T>() } }
            && back_bytes <= cap * size
            && stride::<T>(front_bytes)
            && stride::<T>(back_bytes)
            && ptr == unsafe { arith_offset(buf as *const u8, front_bytes as isize) } as *const T
            && end == unsafe { arith_offset(buf as *const u8, back_bytes as isize) } as *const T
    }

    #[inline(always)]
    fn stride<T>(bytes: usize) -> bool {
        if const { size_of::<T>().is_power_of_two() } {
            bytes & const { size_of::<T>().saturating_sub(1) } == 0
        } else if const { size_of::<T>() == 3 } {
            // This arm covers [u8; 3]. Since 2^16 = 1 (mod 3), fold the
            // offset down to a short remainder instead of dividing a full word.
            let sum = (bytes & 0xffff)
                + ((bytes >> 16) & 0xffff)
                + ((bytes >> 32) & 0xffff)
                + (bytes >> 48);
            (sum as u32) % 3 == 0
        } else {
            bytes % const { if T::IS_ZST { 1 } else { size_of::<T>() } } == 0
        }
    }

    // All implementations are inhabited, have no element destructor, and admit
    // a byte-filled background. The marker write preserves validity everywhere.
    pub(in crate::vec) unsafe trait Elem: Sized {
        const FILL: u8 = 0;

        unsafe fn write_marker(dst: *mut Self, marker: u8);
        fn marker(&self) -> u8;
    }

    macro_rules! element {
        ($ty:ty, $fill:literal, $make:expr, $read:expr) => {
            // SAFETY: The repeated fill byte denotes a value of this type.
            unsafe impl Elem for $ty {
                const FILL: u8 = $fill;

                unsafe fn write_marker(dst: *mut Self, marker: u8) {
                    // SAFETY: The caller supplies a writable slot and a valid marker byte.
                    unsafe { dst.write(($make)(marker)) };
                }

                fn marker(&self) -> u8 {
                    ($read)(self)
                }
            }
        };
    }

    pub(in crate::vec) type NonPow2 = [u8; 3];

    #[repr(C)]
    #[derive(Clone, Copy)]
    pub(in crate::vec) struct PaddedNiche(char, u8);

    #[repr(C, align(16))]
    #[derive(Clone, Copy)]
    pub(in crate::vec) struct LargeElem<const WORDS: usize = 127> {
        marker: u8,
        tail: MaybeUninit<[u128; WORDS]>,
    }

    #[repr(align(64))]
    #[derive(Clone, Copy)]
    pub(in crate::vec) struct AlignedZst;

    #[derive(Clone)]
    pub(in crate::vec) struct TrivialCloneElem(u8);

    // SAFETY: The derived Clone just copies the byte.
    unsafe impl TrivialClone for TrivialCloneElem {}

    element!(u8, 0, |x| x, |x: &u8| *x);
    element!(usize, 0, |x: u8| x as usize, |x: &usize| *x as u8);
    element!(NonPow2, 0, |x| [x, 0, 0], |x: &NonPow2| {
        assert!(x[1] == 0 && x[2] == 0);
        x[0]
    });
    element!(NonZero<u8>, 1, |x| NonZero::new(x).unwrap(), |x: &NonZero<u8>| x.get());
    element!(PaddedNiche, 0, |x| PaddedNiche('\u{10ffff}', x), |x: &PaddedNiche| {
        assert!(x.0 == if x.1 == 0 { '\0' } else { '\u{10ffff}' });
        x.1
    });
    element!(TrivialCloneElem, 1, TrivialCloneElem, |x: &TrivialCloneElem| x.0);
    element!((), 0, |_| (), |_: &()| 0);
    element!(AlignedZst, 0, |_| AlignedZst, |_: &AlignedZst| 0);

    // SAFETY: A zero marker and uninitialized-capable tail are both valid.
    unsafe impl<const WORDS: usize> Elem for LargeElem<WORDS> {
        unsafe fn write_marker(dst: *mut Self, marker: u8) {
            // SAFETY: Only the marker field of the writable slot is updated.
            unsafe { (&raw mut (*dst).marker).write(marker) };
        }

        fn marker(&self) -> u8 {
            self.marker
        }
    }

    fn model_count<T>() -> usize {
        let mask = const {
            if T::IS_ZST {
                usize::MAX
            } else {
                let values = 1 + (MODEL_BYTES - 1) / size_of::<T>();
                values.next_power_of_two() - 1
            }
        };
        // Remove only high bits that are already zero for every model input.
        kani::any::<usize>() & mask
    }

    #[derive(Clone, Copy)]
    pub(in crate::vec) struct Window {
        pub(in crate::vec) cap: usize,
        pub(in crate::vec) old_len: usize,
        pub(in crate::vec) front: usize,
        len: usize,
        span: usize,
    }

    impl Window {
        pub(in crate::vec) fn arbitrary<T>() -> Self {
            let cap = if T::IS_ZST { usize::MAX } else { model_count::<T>() };
            let old_len = model_count::<T>();
            let front = model_count::<T>();
            if !T::IS_ZST {
                kani::assume(cap <= (MODEL_BYTES - 1) / size_of::<T>());
            }
            kani::assume(old_len <= cap);
            kani::assume(front <= old_len);

            let len = model_count::<T>();
            kani::assume(len <= old_len.wrapping_sub(front));
            let span = if T::IS_ZST { len } else { len.wrapping_mul(size_of::<T>()) };
            if const { size_of::<T>() == 3 } {
                // span = 3 * len < MODEL_BYTES. The exact signed quotient
                // and zero remainder follow for every possible input.
                kani::assume((span as isize) % 3 == 0 && (span as isize) / 3 == len as isize);
            }
            Self { cap, old_len, front, len, span }
        }

        pub(in crate::vec) fn back(self) -> usize {
            self.front.wrapping_add(self.len)
        }

        pub(in crate::vec) fn len(self) -> usize {
            self.len
        }

        pub(in crate::vec) fn small_witness<T>(self) -> bool {
            // Guard the cover call, including Kani's implicit reachability check.
            T::IS_ZST || self.cap <= 16
        }
    }

    #[derive(Clone, Copy)]
    pub(in crate::vec) struct Marker {
        pub(in crate::vec) index: usize,
        pub(in crate::vec) value: u8,
    }

    impl Marker {
        pub(in crate::vec) fn arbitrary<T: Elem>(len: usize) -> Self {
            if T::IS_ZST || len == 0 {
                return Self { index: 0, value: T::FILL };
            }
            let index = model_count::<T>();
            let value = kani::any();
            kani::assume(index < len && value != T::FILL);
            kani::assume(T::FILL != 1 || value != 0);
            Self { index, value }
        }

        pub(in crate::vec) fn expected<T: Elem>(self, index: usize) -> u8 {
            if index == self.index { self.value } else { T::FILL }
        }
    }

    fn buffer<T, A: Allocator>(cap: usize, alloc: &A, fill: u8) -> NonNull<T> {
        if T::IS_ZST || cap == 0 {
            return NonNull::dangling();
        }

        let layout = Layout::array::<T>(cap).unwrap();
        if fill == 0 {
            alloc.allocate_zeroed(layout).unwrap().cast()
        } else {
            let block = alloc.allocate(layout).unwrap();
            // SAFETY: The allocation contains at least layout.size() writable bytes.
            unsafe { block.cast::<u8>().as_ptr().write_bytes(fill, layout.size()) };
            block.cast()
        }
    }

    // Model Vec::into_iter followed by consuming front and back elements.
    // The byte-filled storage makes every element of the original Vec valid.
    pub(in crate::vec) fn marked<T: Elem, A: Allocator>(
        window: Window,
        marker: Marker,
        alloc: A,
    ) -> IntoIter<T, A> {
        let buf = buffer::<T, _>(window.cap, &alloc, T::FILL);
        if !T::IS_ZST && window.len() != 0 {
            // SAFETY: The symbolic marker is in the initialized window.
            unsafe {
                T::write_marker(buf.as_ptr().add(window.front).add(marker.index), marker.value)
            };
        }
        // SAFETY: The allocated layout matches cap, all elements through old_len
        // are initialized and the skipped elements have no destructor.
        unsafe { from_allocation(buf, alloc, window) }
    }

    pub(in crate::vec) fn marked_vec<T: Elem, A: Allocator>(
        cap: usize,
        len: usize,
        marker: Marker,
        alloc: A,
    ) -> Vec<T, A> {
        let buf = buffer::<T, _>(cap, &alloc, T::FILL);
        if !T::IS_ZST && len != 0 {
            // SAFETY: The marker index is within the initialized prefix.
            unsafe { T::write_marker(buf.as_ptr().add(marker.index), marker.value) };
        }
        // SAFETY: The allocated layout matches cap and len elements are valid.
        unsafe { Vec::from_parts_in(buf, len, cap, alloc) }
    }

    unsafe fn from_allocation<T, A: Allocator>(
        buf: NonNull<T>,
        alloc: A,
        window: Window,
    ) -> IntoIter<T, A> {
        // SAFETY: The caller supplies a valid allocation and initialized elements.
        let v = unsafe { Vec::from_parts_in(buf, window.old_len, window.cap, alloc) };
        let mut iter = v.into_iter();
        if T::IS_ZST {
            // The ZST end stores an address, with no alignment or provenance
            // requirement. Encode the logical length in its full address word.
            let addr: usize = unsafe { transmute_unchecked(iter.ptr) };
            iter.end = unsafe { transmute_unchecked(addr.wrapping_add(window.span)) };
        } else {
            // SAFETY: Both cursors are within the original allocation or one past it.
            unsafe {
                iter.ptr = buf.add(window.front);
                iter.end = iter.ptr.as_ptr().wrapping_byte_add(window.span);
            }
        }
        iter
    }

    pub(in crate::vec) fn model<T: Elem, A: Allocator>(
        alloc: A,
    ) -> (IntoIter<T, A>, Window, Marker) {
        let window = Window::arbitrary::<T>();
        let marker = Marker::arbitrary::<T>(window.len());
        (marked(window, marker, alloc), window, marker)
    }

    pub(in crate::vec) struct OverAlloc;

    impl OverAlloc {
        fn rounded(layout: Layout) -> Result<Layout, AllocError> {
            // A minimum allocation gives real excess capacity while keeping
            // larger requests entirely symbolic.
            if layout.size() == 0 || layout.size() >= 8 {
                Ok(layout)
            } else {
                Layout::from_size_align(8, layout.align()).map_err(|_| AllocError)
            }
        }
    }

    // SAFETY: The returned block satisfies the requested alignment and size.
    // Every fitting size maps to the same backing layout.
    unsafe impl Allocator for OverAlloc {
        fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            Global.allocate(Self::rounded(layout)?)
        }

        fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            Global.allocate_zeroed(Self::rounded(layout)?)
        }

        unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
            // SAFETY: The fitting layout rounds to the exact one used with Global.
            unsafe { Global.deallocate(ptr, Self::rounded(layout).unwrap()) };
        }

        unsafe fn grow(
            &self,
            ptr: NonNull<u8>,
            old_layout: Layout,
            new_layout: Layout,
        ) -> Result<NonNull<[u8]>, AllocError> {
            let old_rounded = Self::rounded(old_layout)?;
            let new_rounded = Self::rounded(new_layout)?;
            if old_rounded == new_rounded {
                return Ok(NonNull::slice_from_raw_parts(ptr, new_rounded.size()));
            }
            // SAFETY: `ptr` was allocated with `old_rounded` and `new_rounded.size() >= old_rounded.size()`.
            unsafe { Global.grow(ptr, old_rounded, new_rounded) }
        }
    }

    #[derive(Default)]
    pub(in crate::vec) struct AllocState {
        live: Cell<Option<(NonNull<u8>, Layout)>>,
        frees: Cell<usize>,
        drops: Cell<usize>,
    }

    impl AllocState {
        pub(in crate::vec) fn allocator(&self) -> DropAlloc<'_> {
            DropAlloc(self)
        }

        pub(in crate::vec) fn check(&self, allocated: bool) {
            assert!(self.live.get().is_none());
            assert!(self.frees.get() == usize::from(allocated));
            assert!(self.drops.get() == 1);
        }
    }

    pub(in crate::vec) struct DropAlloc<'a>(&'a AllocState);

    impl DropAlloc<'_> {
        fn allocate_in(&self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
            if self.0.live.get().is_some() {
                return Err(AllocError);
            }
            let block =
                if zeroed { Global.allocate_zeroed(layout)? } else { Global.allocate(layout)? };
            self.0.live.set(Some((block.cast(), layout)));
            Ok(block)
        }

        fn check_layout(&self, ptr: NonNull<u8>, layout: Layout) {
            assert!(self.0.live.get() == Some((ptr, layout)));
        }
    }

    // SAFETY: Global supplies the storage. The fixture tracks one live block and
    // verifies the exact pointer and layout before forwarding a release.
    unsafe impl Allocator for DropAlloc<'_> {
        fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            self.allocate_in(layout, false)
        }

        fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            self.allocate_in(layout, true)
        }

        unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
            self.check_layout(ptr, layout);
            // SAFETY: This is the live block with the checked Global layout.
            unsafe { Global.deallocate(ptr, layout) };
            self.0.live.set(None);
            self.0.frees.set(self.0.frees.get().wrapping_add(1));
        }

        unsafe fn grow(
            &self,
            ptr: NonNull<u8>,
            old: Layout,
            new: Layout,
        ) -> Result<NonNull<[u8]>, AllocError> {
            self.check_layout(ptr, old);
            // SAFETY: This is the live Global allocation and the caller supplies a grow layout.
            let block = unsafe { Global.grow(ptr, old, new)? };
            self.0.live.set(Some((block.cast(), new)));
            Ok(block)
        }
    }

    impl Drop for DropAlloc<'_> {
        fn drop(&mut self) {
            self.0.drops.set(self.0.drops.get().wrapping_add(1));
        }
    }

    fn get_unchecked<T: Elem + Copy, A: Allocator>(alloc: A) {
        let (mut iter, window, marker) = model::<T, _>(alloc);
        let start = (iter.ptr, iter.end);
        let i: usize = kani::any();
        // SAFETY: The contract is responsible for restricting this unconstrained index.
        let element = unsafe { iter.__iterator_get_unchecked(i) };
        assert!((iter.ptr, iter.end) == start);
        assert!(i < window.len());
        if i == marker.index {
            assert!(element.marker() == marker.value);
        }
        if window.small_witness::<T>() {
            kani::cover(i == marker.index, "reads the marker");
            kani::cover(
                window.back() == window.cap && window.len() != 0 && i == window.len() - 1,
                "reads the last slot at full capacity",
            );
        }
        iter.forget_remaining_elements_and_dealloc();
    }

    #[kani::proof_for_contract(<IntoIter<[u8; 3]> as core::iter::Iterator>::__iterator_get_unchecked)]
    #[kani::solver(kissat)]
    fn check_get_unchecked_nonpow2() {
        let window = Window::arbitrary::<NonPow2>();
        let i: usize = kani::any();
        let value: u8 = kani::any();
        kani::assume(value != 0);
        // Use the first slot for out-of-range indices, so the target sees
        // the full symbolic index. With a full allocation, admitting i == len
        // would read one past the end.
        let marker = Marker { index: if i < window.len() { i } else { 0 }, value };
        let mut iter = marked::<NonPow2, _>(window, marker, Global);
        let start = (iter.ptr, iter.end);
        // SAFETY: The checked contract supplies the bound on i.
        let item = unsafe { iter.__iterator_get_unchecked(i) };
        assert!(i < window.len());
        assert!((iter.ptr, iter.end) == start);
        assert!(item == [value, 0, 0]);
        if window.small_witness::<NonPow2>() {
            kani::cover(i == marker.index, "reads the marker");
            kani::cover(
                window.back() == window.cap && i + 1 == window.len(),
                "reads the last slot at full capacity",
            );
        }
        iter.forget_remaining_elements_and_dealloc();
    }

    macro_rules! t7 {
        ($name:ident, $ty:ty, $alloc:ty, $value:expr) => {
            #[kani::proof_for_contract(<IntoIter<$ty, $alloc> as core::iter::Iterator>::__iterator_get_unchecked)]
            fn $name() {
                get_unchecked::<$ty, _>($value);
            }
        };
    }

    t7!(check_get_unchecked_u8, u8, Global, Global);
    t7!(check_get_unchecked_padded, PaddedNiche, Global, Global);
    t7!(check_get_unchecked_large, LargeElem, Global, Global);
    t7!(check_get_unchecked_overalloc, u8, OverAlloc, OverAlloc);

    macro_rules! t7_zst {
        ($name:ident, $ty:ty) => {
            #[kani::proof_for_contract(<IntoIter<$ty> as core::iter::Iterator>::__iterator_get_unchecked)]
            fn $name() {
                let (mut iter, window, _) = model::<$ty, _>(Global);
                let i: usize = kani::any();
                // SAFETY: Bounds are supplied by the checked contract.
                let _ = unsafe { iter.__iterator_get_unchecked(i) };
                assert!(i < window.len());
                assert!(iter.len() == window.len());
                kani::cover(window.len() == usize::MAX && i == usize::MAX - 1, "reads the last ZST at maximum length");
                drop(iter);
            }
        };
    }

    t7_zst!(check_get_unchecked_unit, ());
    t7_zst!(check_get_unchecked_aligned_zst, AlignedZst);

    #[kani::proof]
    fn check_get_unchecked_caller() {
        let (mut iter, window, marker) = model::<u8, _>(Global);
        let i: usize = kani::any();
        if i < iter.len() {
            // SAFETY: The index has just been checked against this iterator.
            let element = unsafe { iter.__iterator_get_unchecked(i) };
            assert!(element == marker.expected::<u8>(i));
            if window.small_witness::<u8>() {
                kani::cover(i == marker.index, "caller reaches the marker");
            }
        }
        drop(iter);
    }

    macro_rules! prove {
        ($check:ident; $($name:ident: $ty:ty),+ $(,)?) => {$(
            #[kani::proof]
            fn $name() {
                $check::<$ty, _>(Global);
            }
        )+};
    }

    fn views<T: Elem, A: Allocator>(alloc: A) {
        let (mut iter, window, marker) = model::<T, _>(alloc);
        let len = window.len();
        let data = iter.ptr.as_ptr();
        assert!(iter.size_hint() == (len, Some(len)));

        let view = iter.as_slice();
        assert!(view.as_ptr() == data && view.len() == len);
        if len > 0 {
            assert!(view[marker.index].marker() == marker.value);
        }

        let view = iter.as_mut_slice();
        assert!(view.as_mut_ptr() == data && view.len() == len);
        if len > 0 {
            let slot = &mut view[marker.index];
            assert!(slot.marker() == marker.value);
            if !T::IS_ZST {
                // SAFETY: A mutable reference provides an aligned, writable slot.
                unsafe { T::write_marker(slot, u8::MAX) };
                assert!(iter.as_slice()[marker.index].marker() == u8::MAX);
            }
        }
        if window.small_witness::<T>() {
            kani::cover(len == 0, "views of an empty iterator");
            kani::cover(
                window.front > 0 && window.back() < window.old_len && len > 0,
                "views after consuming from both ends",
            );
        }
        iter.forget_remaining_elements_and_dealloc();
    }

    prove!(views;
        check_slice_views_u8: u8, check_slice_views_usize: usize, check_slice_views_nonpow2: NonPow2,
        check_slice_views_nonzero: NonZero<u8>, check_slice_views_padded: PaddedNiche, check_slice_views_large: LargeElem,
        check_slice_views_unit: (), check_slice_views_aligned_zst: AlignedZst, check_slice_views_trivial_clone: TrivialCloneElem,
    );

    fn assert_cursors<T, A: Allocator>(
        iter: &IntoIter<T, A>,
        ptr: NonNull<T>,
        end: *const T,
        front: usize,
        back: usize,
    ) {
        if T::IS_ZST {
            assert!(iter.ptr == ptr);
            assert!(iter.end == end.wrapping_byte_sub(front + back));
        } else {
            assert!(iter.ptr.as_ptr() == ptr.as_ptr().wrapping_add(front));
            assert!(iter.end == end.wrapping_sub(back));
        }
    }

    fn assert_remaining<T, A: Allocator>(
        iter: &IntoIter<T, A>,
        start: NonNull<T>,
        end: *const T,
        len: usize,
        taken: usize,
    ) {
        if T::IS_ZST {
            // The cursor check uses the backend's pointer operation. Verify the
            // Rust address arithmetic separately: CBMC reserves object ID bits
            // and cannot faithfully represent all wrapping address updates.
            let end_after = end.addr().wrapping_sub(taken);
            assert!(end_after.wrapping_sub(start.as_ptr().addr()) == len - taken);
        } else if size_of::<T>() != 3 {
            assert!(iter.len() == len - taken);
        }
        // For stride three, the cursor check establishes the same result
        // without another division of the post-call byte span.
    }

    fn step<T: Elem, A: Allocator>(alloc: A) -> bool {
        let (mut iter, window, marker) = model::<T, _>(alloc);
        let (ptr, end) = (iter.ptr, iter.end);
        let len = window.len();
        let back = kani::any();
        let item = if back { iter.next_back() } else { iter.next() };

        if let Some(item) = item {
            assert!(len > 0);
            let i = if back { len - 1 } else { 0 };
            assert!(item.marker() == marker.expected::<T>(i));
            assert_cursors(&iter, ptr, end, usize::from(!back), usize::from(back));
            if window.small_witness::<T>() {
                kani::cover(!back && i == marker.index, "reads the front");
                kani::cover(back && i == marker.index, "reads the back");
            }
        } else {
            assert!(len == 0);
            assert_cursors(&iter, ptr, end, 0, 0);
        }
        assert_remaining(&iter, ptr, end, len, usize::from(len != 0));
        if window.small_witness::<T>() {
            kani::cover(len == 0, "steps an exhausted iterator");
        }
        iter.forget_remaining_elements_and_dealloc();
        !T::IS_ZST && window.cap != 0
    }

    prove!(step;
        check_iter_next_u8: u8, check_iter_next_usize: usize, check_iter_next_nonpow2: NonPow2,
        check_iter_next_nonzero: NonZero<u8>, check_iter_next_padded: PaddedNiche, check_iter_next_large: LargeElem,
        check_iter_next_unit: (), check_iter_next_aligned_zst: AlignedZst,
    );

    #[kani::proof]
    fn check_iter_next_drop_alloc() {
        let state = AllocState::default();
        let allocated = step::<u8, _>(state.allocator());
        state.check(allocated);
    }

    // Each proof has its own execution. Finite step and chunk proofs count
    // ownership transfers, and the loop instantiation checks the tag.
    static mut TRACKED_DROPS: usize = 0;

    trait DropEffect {
        fn on_drop(tag: &u8);
    }

    struct CountDrop;
    struct ObserveDrop;

    impl DropEffect for CountDrop {
        fn on_drop(tag: &u8) {
            assert!(*tag <= 1);
            if *tag != 0 {
                // SAFETY: Only the active proof accesses the counter.
                unsafe { TRACKED_DROPS = TRACKED_DROPS.wrapping_add(1) };
            }
        }
    }

    impl DropEffect for ObserveDrop {
        fn on_drop(tag: &u8) {
            // SAFETY: The reference supplies a live byte owned by this element.
            unsafe { core::ptr::read_volatile(tag) };
        }
    }

    #[repr(transparent)]
    struct DropTracker<Effect: DropEffect = CountDrop>(u8, PhantomData<Effect>);

    impl<Effect: DropEffect> Drop for DropTracker<Effect> {
        fn drop(&mut self) {
            Effect::on_drop(&self.0);
        }
    }

    fn tracked_drops() -> usize {
        // SAFETY: Only the active proof accesses the counter.
        unsafe { TRACKED_DROPS }
    }

    fn tracked<Effect: DropEffect>(window: Window, index: usize) -> IntoIter<DropTracker<Effect>> {
        // SAFETY: Only the active proof accesses the counter.
        unsafe { TRACKED_DROPS = 0 };
        let buf = buffer::<DropTracker<Effect>, _>(window.cap, &Global, 0);
        if window.len() != 0 {
            // SAFETY: The marked slot is in the remaining window.
            unsafe { buf.as_ptr().add(window.front).add(index).write(DropTracker(1, PhantomData)) };
        }
        // SAFETY: The slots contain a zero byte or the one watched value.
        // Skipped elements have no observable destruction.
        unsafe { from_allocation(buf, Global, window) }
    }

    #[kani::proof]
    fn check_iter_next_drop_tracker() {
        let window = Window::arbitrary::<DropTracker>();
        kani::assume(window.len() == 1);
        let mut iter = tracked::<CountDrop>(window, 0);
        let back: bool = kani::any();
        let item = if back { iter.next_back() } else { iter.next() };
        assert!(item.is_some());
        assert!(tracked_drops() == 0);
        drop(item);
        assert!(iter.is_empty());
        iter.forget_remaining_elements_and_dealloc();
        assert!(tracked_drops() == 1);
        if window.small_witness::<DropTracker>() {
            kani::cover(!back, "front transfers drop ownership");
            kani::cover(back, "back transfers drop ownership");
        }
    }

    fn advance<T: Elem, A: Allocator>(alloc: A) -> bool {
        let (mut iter, window, marker) = model::<T, _>(alloc);
        let len = window.len();
        let n: usize = kani::any();
        let from_back: bool = kani::any();
        let (ptr, end) = (iter.ptr, iter.end);
        let result = if from_back { iter.advance_back_by(n) } else { iter.advance_by(n) };
        let taken = n.min(len);
        let front = if from_back { 0 } else { taken };
        let back = if from_back { taken } else { 0 };
        assert!(result == NonZero::new(n - taken).map_or(Ok(()), Err));
        assert_cursors(&iter, ptr, end, front, back);
        assert_remaining(&iter, ptr, end, len, taken);

        if !T::IS_ZST && len != 0 && front <= marker.index && marker.index < len - back {
            if const { size_of::<T>() == 3 } {
                let marker_ptr = iter.ptr.as_ptr().wrapping_add(marker.index - front);
                // SAFETY: The cursor checks above keep the still-live marker
                // inside the original initialized allocation.
                assert!(unsafe { &*marker_ptr }.marker() == marker.value);
            } else {
                assert!(iter.as_slice()[marker.index - front].marker() == marker.value);
            }
        }
        if window.small_witness::<T>() {
            kani::cover(!from_back && n < len && n != 0, "partial advance at the front");
            kani::cover(from_back && n < len && n != 0, "partial advance at the back");
            kani::cover(n > len, "returns the unfulfilled distance");
        }

        if const { size_of::<T>() == 3 } {
            // The detached-allocation proof below starts with the original
            // symbolic span. Avoid composing two stride-three divisions.
            iter.forget_remaining_elements_and_dealloc();
            window.cap != 0
        } else {
            detach(iter, window)
        }
    }

    fn detach<T: Elem, A: Allocator>(mut iter: IntoIter<T, A>, window: Window) -> bool {
        // This path hands the allocation back to the caller. Free it using the
        // original layout, then drop the iterator with its new empty layout.
        let original_buf = iter.buf;
        iter.forget_allocation_drop_remaining();
        assert!(iter.buf == NonNull::dangling() && iter.cap == 0);
        assert!(iter.ptr == iter.buf && iter.end == iter.buf.as_ptr() && iter.is_empty());
        let allocated = !T::IS_ZST && window.cap != 0;
        if allocated {
            // SAFETY: The call just relinquished this live allocation to us.
            unsafe {
                iter.allocator()
                    .deallocate(original_buf.cast(), Layout::array::<T>(window.cap).unwrap())
            };
        }
        drop(iter);
        allocated
    }

    prove!(advance;
        check_advance_by_u8: u8, check_advance_by_usize: usize, check_advance_by_nonpow2: NonPow2,
        check_advance_by_nonzero: NonZero<u8>, check_advance_by_padded: PaddedNiche, check_advance_by_large: LargeElem,
        check_advance_by_unit: (), check_advance_by_aligned_zst: AlignedZst,
        check_advance_by_trivial_clone: TrivialCloneElem,
    );

    #[kani::proof]
    fn check_advance_by_overalloc() {
        advance::<u8, _>(OverAlloc);
    }

    #[kani::proof]
    fn check_advance_by_drop_alloc() {
        let state = AllocState::default();
        let allocated = advance::<u8, _>(state.allocator());
        state.check(allocated);
    }

    #[kani::proof]
    fn check_advance_by_nonpow2_forget() {
        let (iter, window, _) = model::<NonPow2, _>(Global);
        if window.small_witness::<NonPow2>() {
            kani::cover(
                window.front > 0 && window.len() != 0,
                "relinquishes a partially consumed three-byte allocation",
            );
        }
        detach(iter, window);
    }

    fn deque<T: Elem, A: Allocator>(alloc: A) -> bool {
        let (iter, window, marker) = model::<T, _>(alloc);
        let len = window.len();
        let expected = if len == 0 { iter.buf } else { iter.ptr };
        if const { size_of::<T>() == 3 } {
            // Unlike len(), the conversion divides both offsets from buf.
            let front_bytes = (window.front * 3) as isize;
            let back_bytes = front_bytes + window.span as isize;
            kani::assume(front_bytes % 3 == 0 && front_bytes / 3 == window.front as isize);
            kani::assume(back_bytes % 3 == 0 && back_bytes / 3 == window.back() as isize);
        }
        let result = iter.into_vecdeque();
        assert!(result.len() == len && result.capacity() == window.cap);
        let (first, second) = result.as_slices();
        assert!(second.is_empty() && first.len() == len);
        assert!(first.as_ptr() == expected.as_ptr());
        if len != 0 {
            assert!(first[marker.index].marker() == marker.value);
        }

        if window.small_witness::<T>() {
            kani::cover(len != 0, "transfers the remaining contiguous range");
            kani::cover(
                len == 0 && (T::IS_ZST || (window.front == window.cap && window.cap > 0)),
                "canonical empty range after exhaustion",
            );
        }
        drop(result);
        !T::IS_ZST && window.cap != 0
    }

    prove!(deque;
        check_into_vecdeque_u8: u8, check_into_vecdeque_nonpow2: NonPow2, check_into_vecdeque_large: LargeElem,
        check_into_vecdeque_unit: (), check_into_vecdeque_aligned_zst: AlignedZst,
    );

    #[kani::proof]
    fn check_into_vecdeque_drop_alloc() {
        let state = AllocState::default();
        let allocated = deque::<u8, _>(state.allocator());
        state.check(allocated);
    }

    #[kani::proof]
    fn check_next_chunk_nonpow2() {
        let window = Window::arbitrary::<NonPow2>();
        let len = window.len();
        let value: u8 = kani::any();
        kani::assume(value != 0);
        if window.small_witness::<NonPow2>() {
            kani::cover(len != 0, "copies one three-byte element");
            kani::cover(len == 0, "returns an empty partial chunk");
        }

        // With N=1, only the front element can be returned.
        let mut iter = marked::<NonPow2, _>(window, Marker { index: 0, value }, Global);
        let (ptr, end) = (iter.ptr, iter.end);
        let result = iter.next_chunk::<1>();
        match &result {
            Ok(items) => {
                assert!(len != 0 && items[0] == [value, 0, 0]);
                assert_cursors(&iter, ptr, end, 1, 0);
            }
            Err(items) => {
                assert!(len == 0 && items.is_empty());
                assert!(iter.is_empty());
            }
        }
        drop(result);
        iter.forget_remaining_elements_and_dealloc();
    }

    macro_rules! tracked_chunks {
        ($($name:ident: $n:literal, $len:literal);+ $(;)?) => {$(
            #[kani::proof]
            fn $name() {
                tracked_chunk::<$n, $len>();
            }
        )+};
    }

    tracked_chunks! {
        check_next_chunk_drop_0: 0, 0;
        check_next_chunk_drop_1: 1, 1;
        check_next_chunk_drop_1_empty: 1, 0;
        check_next_chunk_drop_4: 4, 4;
        check_next_chunk_drop_4_short_0: 4, 0;
        check_next_chunk_drop_4_short_1: 4, 1;
        check_next_chunk_drop_4_short_2: 4, 2;
        check_next_chunk_drop_4_short_3: 4, 3;
    }

    fn chunk<T: Elem, A: Allocator, const N: usize>(alloc: A) -> bool {
        let window = Window::arbitrary::<T>();
        let len = window.len();
        if window.small_witness::<T>() {
            kani::cover(len >= N, "returns a full chunk");
            kani::cover(
                if N == 0 { len == 0 } else { len < N },
                "handles empty input for N=0 or returns a partial chunk",
            );
        }
        check_chunk::<T, _, N>(window, alloc)
    }

    fn check_chunk<T: Elem, A: Allocator, const N: usize>(window: Window, alloc: A) -> bool {
        let len = window.len();
        let marker = Marker::arbitrary::<T>(len);
        let mut iter = marked::<T, _>(window, marker, alloc);
        let (ptr, end) = (iter.ptr, iter.end);
        let result = iter.next_chunk::<N>();
        let taken = len.min(N);
        match &result {
            Ok(items) => {
                assert!(len >= N && items.len() == taken);
                if marker.index < taken {
                    assert!(items[marker.index].marker() == marker.value);
                }
            }
            Err(items) => {
                assert!(len < N && items.len() == taken);
                if marker.index < taken {
                    assert!(items.as_slice()[marker.index].marker() == marker.value);
                }
            }
        }
        if len < N {
            assert!(iter.is_empty());
        } else {
            assert_cursors(&iter, ptr, end, taken, 0);
        }
        assert_remaining(&iter, ptr, end, len, taken);
        if !T::IS_ZST && len != 0 && taken <= marker.index {
            assert!(iter.as_slice()[marker.index - taken].marker() == marker.value);
        }

        drop(result);
        drop(iter);
        !T::IS_ZST && window.cap != 0
    }

    macro_rules! chunks {
        ($($name:ident: $ty:ty, $n:literal);+ $(;)?) => {$(
            #[kani::proof]
            fn $name() {
                chunk::<$ty, _, $n>(Global);
            }
        )+};
    }

    chunks! {
        check_next_chunk_u8_0: u8, 0; check_next_chunk_u8_1: u8, 1; check_next_chunk_u8_2: u8, 2;
        check_next_chunk_u8_4: u8, 4; check_next_chunk_u8_8: u8, 8;
        check_next_chunk_nonzero: NonZero<u8>, 4;
        check_next_chunk_padded: PaddedNiche, 1; check_next_chunk_large_0: LargeElem, 0;
        check_next_chunk_unit: (), 8;
        check_next_chunk_aligned_zst: AlignedZst, 4;
    }

    #[kani::proof]
    fn check_next_chunk_overalloc() {
        chunk::<u8, _, 4>(OverAlloc);
    }

    #[kani::proof]
    fn check_next_chunk_drop_alloc() {
        let state = AllocState::default();
        let allocated = chunk::<u8, _, 2>(state.allocator());
        state.check(allocated);
    }

    fn tracked_chunk<const N: usize, const ACTUAL: usize>() {
        let mut window = Window::arbitrary::<DropTracker>();
        // Expose the actual length of each partial array to the destructor.
        // All longer windows remain symbolic in the full-chunk proof.
        if const { ACTUAL < N } {
            kani::assume(ACTUAL <= window.old_len - window.front);
            window.len = ACTUAL;
            window.span = ACTUAL * size_of::<DropTracker>();
        } else {
            kani::assume(window.len() >= N);
        }
        let len = window.len();
        let index = if len == 0 { 0 } else { kani::any_where(|i: &usize| *i < len) };
        let mut iter = tracked::<CountDrop>(window, index);
        let result = iter.next_chunk::<N>();
        let taken = len.min(N);
        assert!(iter.len() == len - taken);
        assert!(tracked_drops() == 0);
        match result {
            Ok(items) => {
                assert!(len >= N);
                drop(items);
            }
            Err(mut items) if const { ACTUAL < N } => {
                assert!(len < N && items.len() == ACTUAL);
                // Run each owned element's destructor. The exhausted array
                // iterator has no allocation and no remaining elements.
                for _ in 0..ACTUAL {
                    drop(items.next().unwrap());
                }
                assert!(items.is_empty());
                core::mem::forget(items);
            }
            Err(items) => {
                // Reject an unexpected result before running its dynamic drop glue.
                core::mem::forget(items);
                panic!("a full chunk returned a partial array");
            }
        }
        assert!(tracked_drops() == usize::from(index < taken));

        // The watched value has exactly one owner. Unwatched values have
        // no observable destruction.
        if len != 0 && taken <= index {
            let remaining = &mut iter.as_mut_slice()[index - taken];
            assert!(remaining.0 == 1);
            // SAFETY: This slot is initialized and no slice destructor will run.
            unsafe { ptr::drop_in_place(remaining) };
        }
        iter.forget_remaining_elements_and_dealloc();
        assert!(tracked_drops() == usize::from(len != 0));
        if window.small_witness::<DropTracker>() {
            kani::cover(len == ACTUAL, "drops the full or partial chunk at the selected length");
            kani::cover(
                if ACTUAL < N { window.front != 0 } else { len > N },
                "handles an advanced partial chunk or retains the suffix",
            );
        }
    }

    fn fold<T: Elem, A: Allocator>(alloc: A) -> bool {
        let (iter, window, _) = model::<T, _>(alloc);
        iter.fold((), |(), _| ());
        if window.small_witness::<T>() {
            kani::cover(window.len() != 0, "fold consumes a nonempty window");
            kani::cover(window.len() == 0, "fold starts exhausted");
        }
        !T::IS_ZST && window.cap != 0
    }

    prove!(fold;
        check_fold_u8: u8, check_fold_nonzero: NonZero<u8>, check_fold_padded: PaddedNiche,
        check_fold_large: LargeElem, check_fold_unit: (), check_fold_aligned_zst: AlignedZst,
    );

    #[kani::proof]
    fn check_fold_drop_alloc() {
        let state = AllocState::default();
        let allocated = fold::<u8, _>(state.allocator());
        state.check(allocated);
    }

    #[kani::proof]
    fn check_fold_drop_tracker() {
        let window = Window::arbitrary::<DropTracker>();
        // The loop exercises the read-only destructor. The finite
        // step and chunk cases exercise counted ownership transfers.
        let iter = tracked::<ObserveDrop>(window, 0);
        iter.fold((), |(), element| {
            if window.small_witness::<DropTracker>() {
                kani::cover(element.0 == 1, "fold reaches the watched element");
            }
            drop(element);
        });
    }

    fn try_fold<T: Elem, A: Allocator>(alloc: A) -> bool {
        let (mut iter, window, marker) = model::<T, _>(alloc);
        let storage = iter.ptr;
        let stop: usize = kani::any();
        let result = iter.try_fold((), |(), _| {
            if kani::any() { ControlFlow::Break(stop) } else { ControlFlow::Continue(()) }
        });
        let remaining = iter.len();
        match result {
            ControlFlow::Continue(()) => assert!(remaining == 0),
            ControlFlow::Break(code) => {
                assert!(code == stop);
                if !T::IS_ZST {
                    assert!(remaining < window.len());
                }
            }
        }
        if T::IS_ZST {
            assert!(iter.ptr == storage);
        } else {
            let eaten = window.len() - remaining;
            if remaining != 0 && marker.index >= eaten {
                assert!(iter.as_slice()[marker.index - eaten].marker() == marker.value);
            }
        }
        if window.small_witness::<T>() {
            kani::cover(
                window.len() > 0 && result == ControlFlow::Continue(()),
                "try_fold consumes the window",
            );
            kani::cover(
                remaining != 0 && result == ControlFlow::Break(stop),
                "try_fold returns early with a nonempty window",
            );
        }
        drop(iter);
        !T::IS_ZST && window.cap != 0
    }

    fn try_fold_continue<T: Elem, A: Allocator>(alloc: A) -> bool {
        let (mut iter, window, _) = model::<T, _>(alloc);
        let result: ControlFlow<()> = iter.try_fold((), |(), _| ControlFlow::Continue(()));
        assert!(result == ControlFlow::Continue(()) && iter.is_empty());
        if window.small_witness::<T>() {
            kani::cover(window.len() != 0, "continues through a nonempty window");
            kani::cover(window.len() == 0, "continues through an empty window");
        }
        drop(iter);
        !T::IS_ZST && window.cap != 0
    }

    prove!(try_fold;
        check_try_fold_u8: u8, check_try_fold_padded: PaddedNiche,
    );
    prove!(try_fold_continue;
        check_try_fold_usize: usize, check_try_fold_nonzero: NonZero<u8>,
        check_try_fold_large: LargeElem, check_try_fold_unit: (), check_try_fold_aligned_zst: AlignedZst,
        check_try_fold_trivial_clone: TrivialCloneElem,
    );

    #[kani::proof]
    fn check_try_fold_overalloc() {
        try_fold_continue::<u8, _>(OverAlloc);
    }

    #[kani::proof]
    fn check_try_fold_drop_alloc() {
        let state = AllocState::default();
        let allocated = try_fold_continue::<u8, _>(state.allocator());
        state.check(allocated);
    }

    #[kani::proof]
    fn check_try_fold_option() {
        let (mut iter, window, _) = model::<u8, _>(Global);
        let output = iter.try_fold((), |(), _| if kani::any() { Some(()) } else { None });
        if output.is_some() {
            assert!(iter.is_empty());
        } else {
            assert!(iter.len() < window.len());
        }
        if window.small_witness::<u8>() {
            kani::cover(window.len() > 0 && output.is_some(), "Option continues");
            kani::cover(output.is_none() && !iter.is_empty(), "Option breaks");
        }
        drop(iter);
    }

    #[kani::proof]
    fn check_try_fold_result() {
        let (mut iter, window, _) = model::<AlignedZst, _>(Global);
        let error: usize = kani::any();
        let storage = iter.ptr;
        let output = iter.try_fold((), |(), _| if kani::any() { Ok(()) } else { Err(error) });
        assert!(iter.ptr == storage);
        if let Err(value) = output {
            assert!(value == error);
        } else {
            assert!(iter.is_empty());
        }
        kani::cover(
            window.len() == usize::MAX && output.is_ok(),
            "Result continues at maximum length",
        );
        kani::cover(output == Err(error) && !iter.is_empty(), "Result breaks");
        drop(iter);
    }

    #[kani::proof]
    fn check_try_fold_zst_break() {
        let (mut iter, window, _) = model::<AlignedZst, _>(Global);
        kani::assume(window.len() != 0);
        let orig_ptr = iter.ptr;
        let orig_end = iter.end;
        let result = iter.try_fold(0usize, |seen, _| ControlFlow::Break(seen + 1));
        assert!(result == ControlFlow::Break(1));
        assert!(iter.ptr == orig_ptr);
        assert!(iter.end == orig_end.wrapping_byte_sub(1));
        assert_remaining(&iter, orig_ptr, orig_end, window.len(), 1);
        kani::cover(window.len() == 1, "single ZST breaks and empties the iterator");
        kani::cover(window.len() == usize::MAX, "ZST breaks at maximum length after advancing end");
        if window.len() == 1 {
            assert!(iter.is_empty());
            assert!(iter.next().is_none());
        }
        drop(iter);
    }

    // Uses `ObserveDrop` rather than `CountDrop` because CBMC's loop-contract
    // assigns check rejects writes to `static mut TRACKED_DROPS` inside the
    // loop body; exact single-drop counting (`tracked_drops() == 1`) is checked
    // in `check_try_fold_drop_break` below by returning `Break(element)` out of
    // the loop before dropping with `CountDrop`.
    #[kani::proof]
    fn check_try_fold_drop_continue() {
        let window = Window::arbitrary::<DropTracker>();
        let mut iter = tracked::<ObserveDrop>(window, 0);
        let result: ControlFlow<()> = iter.try_fold((), |(), element| {
            if window.small_witness::<DropTracker>() {
                kani::cover(element.0 == 1, "continuing reaches the watched element");
            }
            drop(element);
            ControlFlow::Continue(())
        });
        assert!(result == ControlFlow::Continue(()) && iter.is_empty());
        // The callback destroyed every element. Release the empty allocation.
        iter.forget_remaining_elements_and_dealloc();
    }

    #[kani::proof]
    fn check_try_fold_drop_break() {
        let window = Window::arbitrary::<DropTracker>();
        kani::assume(window.len() > 1);
        let watch_first: bool = kani::any();
        let mut iter = tracked::<CountDrop>(window, usize::from(!watch_first));
        let result: ControlFlow<DropTracker<CountDrop>, ()> =
            iter.try_fold((), |(), element| ControlFlow::Break(element));
        let ControlFlow::Break(first) = result else { unreachable!() };
        assert!(tracked_drops() == 0);
        assert!(iter.len() == window.len() - 1);
        let second = iter.next().unwrap();
        assert!(tracked_drops() == 0);
        assert!(first.0 == u8::from(watch_first) && second.0 == u8::from(!watch_first));
        drop(first);
        assert!(tracked_drops() == usize::from(watch_first));
        drop(second);
        assert!(tracked_drops() == 1);
        iter.forget_remaining_elements_and_dealloc();
        assert!(tracked_drops() == 1);
        if window.small_witness::<DropTracker>() {
            kani::cover(watch_first, "break transfers and drops the watched first element once");
            kani::cover(!watch_first, "break retains and later drops the next owned element once");
        }
    }

    fn drop_iter<T: Elem, A: Allocator>(alloc: A) -> bool {
        let (iter, window, _) = model::<T, _>(alloc);
        drop(iter);
        if window.small_witness::<T>() {
            kani::cover(window.len() != 0, "drops a nonempty iterator");
            kani::cover(
                window.len() == 0 && (T::IS_ZST || window.cap > 0),
                "drops an exhausted iterator",
            );
        }
        !T::IS_ZST && window.cap != 0
    }

    prove!(drop_iter;
        check_into_iter_drop_u8: u8, check_into_iter_drop_usize: usize, check_into_iter_drop_nonpow2: NonPow2,
        check_into_iter_drop_nonzero: NonZero<u8>, check_into_iter_drop_padded: PaddedNiche, check_into_iter_drop_large: LargeElem,
        check_into_iter_drop_unit: (), check_into_iter_drop_aligned_zst: AlignedZst, check_into_iter_drop_trivial_clone: TrivialCloneElem,
    );

    #[kani::proof]
    fn check_into_iter_drop_overalloc() {
        drop_iter::<u8, _>(OverAlloc);
    }

    #[kani::proof]
    fn check_into_iter_drop_drop_alloc() {
        let state = AllocState::default();
        let allocated = drop_iter::<u8, _>(state.allocator());
        state.check(allocated);
    }
}

// Insert in vec/into_iter.rs. Every executable operation in this client is safe.
fn ch24_try_fold_caller<T, A: Allocator, B, F, R>(v: super::Vec<T, A>, accum: B, f: F)
where F: FnMut(B, T) -> R, R: core::ops::Try<Output = B>,
/*@
req thread_token(currentThread) &*& vec::Vec_own::<T, A>(currentThread, v) &*&
    <B>.own(currentThread, accum) &*& <F>.own(currentThread, f);
@*/
//@ ens thread_token(currentThread);
//@ on_unwind_ens thread_token(currentThread);
{
    let mut iter = super::ch24_safe_into_iter(v);
    //@ let receiver = &iter;
    //@ close_points_to(receiver);
    //@ assert *receiver |-> ?entry &*& vec::into_iter::iter_contents(currentThread, entry, ?id, 0, ?values);
    let result = iter.try_fold(accum, f)/*@~unwind {
        open try_fold_recovery(currentThread, receiver, entry, id, 0, values);
        open exists::<usize>(?consumed_on_unwind);
        close vec::into_iter::IntoIter_own::<T, A>(currentThread, *receiver);
    } @*/;
    //@ open try_fold_recovery(currentThread, receiver, entry, id, 0, values);
    //@ open exists::<usize>(?consumed);
    //@ assert *receiver |-> ?after;
    //@ assert after.buf == entry.buf &*& after.cap == entry.cap &*& after.alloc == entry.alloc;
    // The returned result is independently owned. The remaining iterator is reusable.
    let next = iter.next();
    //@ close std::option::Option_own::<T>(currentThread, next);
    //@ close vec::into_iter::IntoIter_own::<T, A>(currentThread, *receiver);
    //@ open_points_to(receiver);
    drop(next);
    drop(result);
    drop(iter);
}

// Insert in vec/into_iter.rs after caller_try_fold.rs. No unsafe executable operations.
struct Ch24SomeStep;
//@ use vec::into_iter::Ch24SomeStep;
//@ pred <vec::into_iter::Ch24SomeStep>.own(t, value) = true;
impl FnOnce<(u8, u8)> for Ch24SomeStep {
    type Output = Option<u8>;
    extern "rust-call" fn call_once(self, args: (u8, u8)) -> Option<u8> { Some(args.0) }
}
impl FnMut<(u8, u8)> for Ch24SomeStep {
    extern "rust-call" fn call_mut(&mut self, args: (u8, u8)) -> Option<u8> { Some(args.0) }
}
struct Ch24NoneStep;
//@ use vec::into_iter::Ch24NoneStep;
//@ pred <vec::into_iter::Ch24NoneStep>.own(t, value) = true;
impl FnOnce<(u8, u8)> for Ch24NoneStep {
    type Output = Option<u8>;
    extern "rust-call" fn call_once(self, _args: (u8, u8)) -> Option<u8> { None }
}
impl FnMut<(u8, u8)> for Ch24NoneStep {
    extern "rust-call" fn call_mut(&mut self, _args: (u8, u8)) -> Option<u8> { None }
}

fn ch24_nonempty_some_caller(v: super::Vec<u8, crate::alloc::Global>)
//@ req thread_token(currentThread) &*& vec::Vec_own::<u8, alloc::Global>(currentThread, v);
//@ ens thread_token(currentThread);
//@ on_unwind_ens thread_token(currentThread);
{
    //@ open_points_to(&v);
    if v.len < 1 {
        drop(v)/*@~unwind { close_points_to(&v, 1/2); } @*/;
        //@ close_points_to(&v, 1/2);
        return;
    }
    //@ assert v.len >= 1;
    //@ close u8_own(currentThread, 0);
    //@ close Ch24SomeStep_own(currentThread, Ch24SomeStep{});
    ch24_try_fold_caller(v, 0u8, Ch24SomeStep)/*@~unwind { close_points_to(&v, 1/2); } @*/;
    //@ close_points_to(&v, 1/2);
}

fn ch24_nonempty_none_caller(v: super::Vec<u8, crate::alloc::Global>)
//@ req thread_token(currentThread) &*& vec::Vec_own::<u8, alloc::Global>(currentThread, v);
//@ ens thread_token(currentThread);
//@ on_unwind_ens thread_token(currentThread);
{
    //@ open_points_to(&v);
    if v.len < 1 {
        drop(v)/*@~unwind { close_points_to(&v, 1/2); } @*/;
        //@ close_points_to(&v, 1/2);
        return;
    }
    //@ assert v.len >= 1;
    //@ close u8_own(currentThread, 0);
    //@ close Ch24NoneStep_own(currentThread, Ch24NoneStep{});
    ch24_try_fold_caller(v, 0u8, Ch24NoneStep)/*@~unwind { close_points_to(&v, 1/2); } @*/;
    //@ close_points_to(&v, 1/2);
}

// The continuation belongs to the method's defining module so the present
// translator resolves the actual specialized Iterator::next_chunk body.
pub(crate) fn ch24_next_chunk_safe_finish<T, A: Allocator, const N: usize>(input: IntoIter<T, A>)
//@ req thread_token(currentThread) &*& IntoIter_own::<T, A>(currentThread, input);
//@ ens thread_token(currentThread);
//@ on_unwind_ens thread_token(currentThread);
/*@ safety_proof { call(); } @*/
{
    let _requested = N;
    let mut iterator = input;
    //@ open IntoIter_own::<T, A>(currentThread, iterator);
    //@ close_points_to(&iterator);
    let chunk = <IntoIter<T, A> as Iterator>::next_chunk::<N>(&mut iterator);
    //@ close IntoIter_own::<T, A>(currentThread, *(&iterator));
    //@ open_points_to(&iterator);
    //@ open <std::result::Result<[T; N], std::array::IntoIter<T, N>>>.own(currentThread, chunk);
    match chunk {
        Ok(array) => drop(array),
        Err(partial) => drop(partial),
    }
    drop(iterator);
}

// Private checked proof implementations. The original Rust callers do not call
// these functions. Only compiler-certified verifier dispatch can use them.
unsafe fn ch24_len_shared_model<T, A: Allocator>(iter: &IntoIter<T, A>) -> usize
//@ req [?f](*iter |-> ?v) &*& [?g]vec::into_iter::iter_range(v, ?front, ?count) &*& [_]frac_borrow(?k, ref_initialized_(iter)) &*& [?q]lifetime_token(k) &*& [?bf]raw_vec::backing_block(?backed_id, base_ptr(v), v.cap) &*& 0 < bf;
//@ ens [f](*iter |-> v) &*& [g]vec::into_iter::iter_range(v, front, count) &*& [q]lifetime_token(k) &*& result == count &*& [bf]raw_vec::backing_block(backed_id, base_ptr(v), v.cap);
//@ on_unwind_ens false;
{
    let exact_hint = <IntoIter<T, A> as Iterator>::size_hint(iter);
    //@ assert <(usize, std::option::Option<usize>)>.own(currentThread, ?returned_hint);
    //@ assert returned_hint == exact_hint;
    // Only the proof owner of a pinned Copy, destructor-free tuple is affine.
    //@ leak <(usize, std::option::Option<usize>)>.own(currentThread, returned_hint);
    let (lower, upper) = exact_hint;
    let valid = match upper {
        Some(high) => high == lower,
        None => false,
    };
    if !valid {
        assert_eq!(upper, Some(lower));
    }
    lower
}

unsafe fn ch24_len_shared_from_ready<T, A: Allocator>(iter: &IntoIter<T, A>) -> usize
//@ req [?f](*iter |-> ?v) &*& [?g]vec::into_iter::iter_range(v, ?front, ?count) &*& ref_initialized::<IntoIter<T, A>>(iter) &*& [?bf]raw_vec::backing_block(?backed_id, base_ptr(v), v.cap) &*& 0 < bf;
//@ ens [f](*iter |-> v) &*& [g]vec::into_iter::iter_range(v, front, count) &*& ref_initialized::<IntoIter<T, A>>(iter) &*& result == count &*& [bf]raw_vec::backing_block(backed_id, base_ptr(v), v.cap);
//@ on_unwind_ens false;
{
    //@ let ref_k = begin_lifetime();
    //@ let P = ref_initialized_::<IntoIter<T, A>>(iter);
    //@ close ref_initialized_::<IntoIter<T, A>>(iter)();
    //@ borrow(ref_k, P);
    //@ full_borrow_into_frac(ref_k, P);
    let n=unsafe { ch24_len_shared_model(iter) };
    //@ end_lifetime(ref_k);
    //@ borrow_end(ref_k, P);
    //@ open ref_initialized_::<IntoIter<T, A>>(iter)();
    n
}

unsafe fn ch24_len_nested_model<'a, 'b, T, A: Allocator>(iter: &'a &'b mut IntoIter<T, A>) -> usize
//@ req [?f](*iter |-> ?inner) &*& *inner |-> ?v &*& [?g]vec::into_iter::iter_range(v, ?front, ?count) &*& ref_initialized(iter) &*& [?bf]raw_vec::backing_block(?backed_id, base_ptr(v), v.cap) &*& 0 < bf;
//@ ens [f](*iter |-> inner) &*& *inner |-> v &*& [g]vec::into_iter::iter_range(v, front, count) &*& ref_initialized(iter) &*& result == count &*& [bf]raw_vec::backing_block(backed_id, base_ptr(v), v.cap);
//@ on_unwind_ens false;
{
    //@ let view=precreate_ref(inner);
    //@ init_ref_readonly(view, 1/2);
    let n=(**iter).len();
    //@ end_ref_readonly(view);
    n
}

// Private proof implementation of the pinned method on its checked domain.
// Nonempty distances carry and return the actual backing allocation resource.
unsafe fn ch24_backed_offset_model<T>(end: *const T, start: *const T) -> usize
/*@
req exists::<usize>(?n) &*& 0 <= n &*& std::mem::size_of::<T>() > 0 &*&
    end == start + n &*& pointer_within_limits(start) == true &*& pointer_within_limits(end) == true &*&
    n * std::mem::size_of::<T>() <= isize::MAX &*& ch24_offset_backing(end, start, n, ?kept_id, ?kept_base, ?kept_layout, ?kept_fraction);
@*/
//@ ens result == n &*& ch24_offset_backing(end, start, n, kept_id, kept_base, kept_layout, kept_fraction);
//@ on_unwind_ens false;
{
    //@ let width = std::mem::size_of::<T>();
    //@ let distance = (end as usize) - (start as usize);
    //@ assert distance == n * width;
    //@ mul_mono_l(0, n, width);
    //@ assert 0 <= distance && distance <= isize::MAX;
    //@ open ch24_offset_backing(end, start, n, kept_id, kept_base, kept_layout, kept_fraction);
    /*@
    if n == 0 {
        assert end as usize == start as usize;
    } else {
        mul_mono_l(1, n, width);
        assert start as usize < end as usize;
        assert [kept_fraction]std::alloc::alloc_block_in(kept_id, kept_base, kept_layout);
        assert (start as pointer).provenance == (kept_base as pointer).provenance;
        assert (end as pointer).provenance == (kept_base as pointer).provenance;
        assert kept_base as usize <= start as usize;
        assert end as usize <= kept_base as usize + kept_layout.size();
    }
    @*/
    //@ close ch24_offset_backing(end, start, n, kept_id, kept_base, kept_layout, kept_fraction);
    //@ div_rem_nonneg_unique(distance, width, n, 0);
    //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
    //@ let alignment = std::mem::align_of::<T>();
    //@ is_power_of_2_pos(alignment);
    //@ div_rem_nonneg(isize::MAX, alignment);
    //@ assert width <= isize::MAX;
    (end.addr() - start.addr()) / core::mem::size_of::<T>()
}

unsafe fn ch24_offset_zero_without_block<T>(ptr: *const T) -> usize
//@ req std::mem::size_of::<T>() > 0 &*& pointer_within_limits(ptr) == true &*& exists::<std::alloc::alloc_id_t>(?id);
//@ ens result == 0;
//@ on_unwind_ens false;
{
    //@ open exists::<std::alloc::alloc_id_t>(id);
    //@ close exists::<usize>(0);
    //@ close ch24_offset_backing(ptr, ptr, 0, id, ptr as *u8, std::alloc::Layout::new::<T>(), 1);
    let zero = unsafe { offset_from_unsigned__VeriFast_wrapper(ptr, ptr) };
    //@ open ch24_offset_backing(ptr, ptr, 0, id, ptr as *u8, std::alloc::Layout::new::<T>(), 1);
    zero
}

unsafe fn ch24_backed_nonnull_offset_model<T>(end: NonNull<T>, start: NonNull<T>) -> usize
/*@
req exists::<usize>(?n) &*& 0 <= n &*& std::mem::size_of::<T>() > 0 &*&
    end.as_ptr() == start.as_ptr() + n &*& pointer_within_limits(start.as_ptr()) == true &*& pointer_within_limits(end.as_ptr()) == true &*&
    n * std::mem::size_of::<T>() <= isize::MAX &*& ch24_offset_backing(end.as_ptr(), start.as_ptr(), n, ?kept_id, ?kept_base, ?kept_layout, ?kept_fraction);
@*/
//@ ens result == n &*& ch24_offset_backing(end.as_ptr(), start.as_ptr(), n, kept_id, kept_base, kept_layout, kept_fraction);
//@ on_unwind_ens false;
{
    //@ std::ptr::NonNull_Sized_as_ptr(end);
    //@ std::ptr::NonNull_Sized_as_ptr(start);
    unsafe { (end.as_ptr() as *const T).offset_from_unsigned(start.as_ptr()) }
}


/*@
pred_ctor ch24_lent_block(id: std::alloc::alloc_id_t, base: *u8, layout: std::alloc::Layout)(;) =
    std::alloc::alloc_block_in(id, base, layout);

pred ch24_lent_interval<T>(k: lifetime_t, id: std::alloc::alloc_id_t, base: *u8, layout: std::alloc::Layout, start: *const T, end: *const T) =
    [_]frac_borrow(k, ch24_lent_block(id, base, layout)) &*&
    (start as pointer).provenance == (base as pointer).provenance &*&
    (end as pointer).provenance == (base as pointer).provenance &*&
    base as usize <= start as usize &*& end as usize <= base as usize + layout.size();
@*/

unsafe fn ch24_offset_from_lent_interval<T>(end: *const T, start: *const T) -> usize
/*@
req exists::<usize>(?n) &*& n > 0 &*& std::mem::size_of::<T>() > 0 &*&
    end == start + n &*& pointer_within_limits(start) == true &*& pointer_within_limits(end) == true &*&
    n * std::mem::size_of::<T>() <= isize::MAX &*&
    ch24_lent_interval(?k, ?id, ?base, ?layout, start, end) &*& [?q]lifetime_token(k);
@*/
//@ ens result == n &*& ch24_lent_interval(k, id, base, layout, start, end) &*& [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ open ch24_lent_interval(k, id, base, layout, start, end);
    //@ let lender = ch24_lent_block(id, base, layout);
    //@ open_frac_borrow_strong_(k, lender, q);
    //@ open [?f]ch24_lent_block(id, base, layout)();
    //@ close ch24_offset_backing(end, start, n, id, base, layout, f);
    let result = unsafe { offset_from_unsigned__VeriFast_wrapper(end, start) };
    //@ open ch24_offset_backing(end, start, n, id, base, layout, f);
    //@ close [f]ch24_lent_block(id, base, layout)();
    /*@ {
    close scaledp(f, lender)();
    {
        pred Ctx() = true;
        close Ctx();
        produce_lem_ptr_chunk restore_frac_borrow(Ctx, scaledp(f, lender), f, lender)() {
            open Ctx();
            open scaledp(f, lender)();
        } {
            close_frac_borrow_strong_();
        }
    }
    full_borrow_into_frac(k, scaledp(f, lender));
    frac_borrow_implies_scaled(k, f, lender);
    } @*/
    //@ close ch24_lent_interval(k, id, base, layout, start, end);
    result
}
