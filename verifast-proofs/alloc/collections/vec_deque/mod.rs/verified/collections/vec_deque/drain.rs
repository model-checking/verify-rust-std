use core::iter::FusedIterator;
use core::marker::PhantomData;
use core::mem::{self, SizedTypeProperties};
use core::ptr::NonNull;
use core::{fmt, ptr};

use super::VecDeque;
use super::index::WrappedIndex;
use crate::alloc::{Allocator, Global};

/// A draining iterator over the elements of a `VecDeque`.
///
/// This `struct` is created by the [`drain`] method on [`VecDeque`]. See its
/// documentation for more.
///
/// [`drain`]: VecDeque::drain
#[stable(feature = "drain", since = "1.6.0")]
pub struct Drain<
    'a,
    T: 'a,
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")] A: Allocator = Global,
> {
    // We can't just use a &mut VecDeque<T, A>, as that would make Drain invariant over T
    // and we want it to be covariant instead
    pub(super) deque: NonNull<VecDeque<T, A>>,
    // drain_start is stored in deque.len
    pub(super) drain_len: usize,
    // index into the logical array, not the physical one (always lies in [0..deque.len))
    pub(super) idx: usize,
    // number of elements after the drained range
    pub(super) tail_len: usize,
    pub(super) remaining: usize,
    // Needed to make Drain covariant over T
    _marker: PhantomData<&'a T>,
}

/*@
// The deque publishes the prefix. Its header and storage remain borrowed
// while the iterator owns only the unyielded window and the untouched tail.
fix drain_ring<T, A>(source: collections::vec_deque::VecDeque<T, A>, end: usize, slots: list<option<T>>) -> list<option<T>> {
    ring_segments(slots, deque_cap(source), source.head.0, end)
}

pred drain_values<T>(t: thread_id_t, slots: list<option<T>>, values: list<T>) =
    slots == map(some, values) &*& foreach(values, own::<T>(t));

pred drain_contents<T, A>(t: thread_id_t, drain_len: usize, idx: usize, tail_len: usize, remaining: usize, source: collections::vec_deque::VecDeque<T, A>, slots: list<option<T>>) =
    in_ring(source.head.0, deque_cap(source)) == true &*&
    (std::mem::size_of::<T>() == 0 || deque_cap(source) <= isize::MAX) &*&
    pointer_within_limits(deque_base(source)) == true &*&
    pointer_within_limits(deque_base(source) + deque_cap(source)) == true &*&
    length(slots) == deque_cap(source) &*& 0 <= source.len &*& deque_cap(source) <= usize::MAX &*&
    0 <= drain_len &*& 0 <= tail_len &*&
    source.len + drain_len + tail_len <= deque_cap(source) &*&
    source.len <= idx &*& 0 <= remaining &*& idx + remaining <= source.len + drain_len &*&
    drain_values(t, segment(drain_ring(source, source.len + drain_len + tail_len, slots), idx, remaining), _) &*&
    drain_values(t, drop(source.len + drain_len, drain_ring(source, source.len + drain_len + tail_len, slots)), _);

pred<'a, T, A> <collections::vec_deque::drain::Drain<'a, T, A>>.own(t, d) =
    exists::<collections::vec_deque::VecDeque<T, A>>(?source) &*& exists::<lifetime_t>(?storage) &*& exists::<list<option<T>>>(?slots) &*&
    lifetime_inclusion('a, storage) == true &*&
    full_borrow('a, mk_points_to::<collections::vec_deque::VecDeque<T, A>>(d.deque.as_ptr(), source)) &*&
    full_borrow('a, std::ptr::deque_frozen_slots(storage, deque_base(source), deque_cap(source), slots)) &*&
    drain_contents(t, d.drain_len, d.idx, d.tail_len, d.remaining, source, slots);

pred<'a, T, A> <collections::vec_deque::drain::Drain<'a, T, A>>.share(k, t, p) =
    exists::<collections::vec_deque::drain::Drain<'a, T, A>>(?d) &*& [_]frac_borrow(k, mk_points_to::<collections::vec_deque::drain::Drain<'a, T, A>>(p, d));

lem collections::vec_deque::drain::Drain_share_mono<'a, T, A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, p: *collections::vec_deque::drain::Drain<'a, T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& lifetime_inclusion(k1, k) == true &*& [_]collections::vec_deque::drain::Drain_share::<'a, T, A>(k, t, p);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]collections::vec_deque::drain::Drain_share::<'a, T, A>(k1, t, p);
{
    open collections::vec_deque::drain::Drain_share::<'a, T, A>(k, t, p);
    open exists::<collections::vec_deque::drain::Drain<'a, T, A>>(?d);
    frac_borrow_mono(k, k1, mk_points_to::<collections::vec_deque::drain::Drain<'a, T, A>>(p, d));
    close exists(d);
    close collections::vec_deque::drain::Drain_share::<'a, T, A>(k1, t, p);
    leak collections::vec_deque::drain::Drain_share::<'a, T, A>(k1, t, p);
}

lem collections::vec_deque::drain::Drain_sync<'a, T, A>(to: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Sync(typeid(T)) == true &*& is_Sync(typeid(A)) == true &*&
        [_]collections::vec_deque::drain::Drain_share::<'a, T, A>(?k, ?from, ?p);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]collections::vec_deque::drain::Drain_share::<'a, T, A>(k, to, p);
{
    open collections::vec_deque::drain::Drain_share::<'a, T, A>(k, from, p);
    open exists::<collections::vec_deque::drain::Drain<'a, T, A>>(?d);
    close exists(d);
    close collections::vec_deque::drain::Drain_share::<'a, T, A>(k, to, p);
    leak collections::vec_deque::drain::Drain_share::<'a, T, A>(k, to, p);
}

lem collections::vec_deque::drain::Drain_share_full<'a, T, A>(k: lifetime_t, t: thread_id_t, p: *collections::vec_deque::drain::Drain<'a, T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        full_borrow(k, <collections::vec_deque::drain::Drain<'a, T, A>>.full_borrow_content(t, p)) &*& [?q]lifetime_token(k) &*& ref_origin(p) == p;
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        [_]collections::vec_deque::drain::Drain_share::<'a, T, A>(k, t, p) &*& [q]lifetime_token(k);
{
    let whole = <collections::vec_deque::drain::Drain<'a, T, A>>.full_borrow_content(t, p);
    let inner = open_full_borrow_strong_m(k, whole, q);
    open collections::vec_deque::drain::Drain_full_borrow_content::<'a, T, A>(t, p)();
    close_points_to(p);
    assert *p |-> ?d;
    let header = mk_points_to::<collections::vec_deque::drain::Drain<'a, T, A>>(p, d);
    {
        pred Frame() = <collections::vec_deque::drain::Drain<'a, T, A>>.own(t, d);
        produce_lem_ptr_chunk full_borrow_convert_strong(Frame, header, inner, whole)() {
            open Frame();
            open mk_points_to::<collections::vec_deque::drain::Drain<'a, T, A>>(p, d)();
            open_points_to(p);
            close collections::vec_deque::drain::Drain_full_borrow_content::<'a, T, A>(t, p)();
        } {
            close Frame();
            close mk_points_to::<collections::vec_deque::drain::Drain<'a, T, A>>(p, d)();
            close_full_borrow_strong_m(inner, whole, header);
        }
    }
    full_borrow_mono(inner, k, header);
    full_borrow_into_frac_m(k, header);
    close exists(d);
    close collections::vec_deque::drain::Drain_share::<'a, T, A>(k, t, p);
    leak collections::vec_deque::drain::Drain_share::<'a, T, A>(k, t, p);
}

lem collections::vec_deque::drain::init_ref_Drain<'a, T, A>(p: *collections::vec_deque::drain::Drain<'a, T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?origin) &*&
        [_]collections::vec_deque::drain::Drain_share::<'a, T, A>(?k, ?t, origin) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*&
        [_]collections::vec_deque::drain::Drain_share::<'a, T, A>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p)) &*& [q]lifetime_token(k);
{
    open collections::vec_deque::drain::Drain_share::<'a, T, A>(k, t, origin);
    open exists::<collections::vec_deque::drain::Drain<'a, T, A>>(?d);
    deque_init_ref_snapshot(p, k, origin, d);
    close exists(d);
    close collections::vec_deque::drain::Drain_share::<'a, T, A>(k, t, p);
    leak collections::vec_deque::drain::Drain_share::<'a, T, A>(k, t, p);
}

lem collections::vec_deque::drain::Drain_send<'a, T, A>(to: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Send(typeid(T)) == true &*& is_Send(typeid(A)) == true &*&
        <collections::vec_deque::drain::Drain<'a, T, A>>.own(?from, ?d);
    ens type_interp::<T>() &*& type_interp::<A>() &*& <collections::vec_deque::drain::Drain<'a, T, A>>.own(to, d);
{
    open <collections::vec_deque::drain::Drain<'a, T, A>>.own(from, d);
    open drain_contents::<T, A>(from, d.drain_len, d.idx, d.tail_len, d.remaining, ?source, ?slots);
    open drain_values(from, _, ?remaining);
    open drain_values(from, _, ?tail);
    foreach_send(from, to, remaining);
    foreach_send(from, to, tail);
    close drain_values(to, map(some, remaining), remaining);
    close drain_values(to, map(some, tail), tail);
    close drain_contents::<T, A>(to, d.drain_len, d.idx, d.tail_len, d.remaining, source, slots);
    close <collections::vec_deque::drain::Drain<'a, T, A>>.own(to, d);
}

lem drain_map_segments<X, Y>(f: fix(X, Y), slots: list<X>, cap: usize, head: usize, len: usize)
    req length(slots) == cap &*& in_ring(head, cap) == true &*& 0 <= len &*& len <= cap;
    ens ring_segments(map(f, slots), cap, head, len) == map(f, ring_segments(slots, cap, head, len));
{
    cut_map(f, slots, head);
    length_drop(head, slots);
    if len <= cap - head {
        cut_map(f, drop(head, slots), len);
    } else {
        cut_map(f, slots, len - (cap - head));
        join_map(f, drop(head, slots), take(len - (cap - head), slots));
    }
}

lem drain_upcast_initialized<T0, T1>(values: list<T0>)
    req true;
    ens map::<option<T0>, option<T1>>(std::ptr::deque_slot_upcast, map(some, values)) == map(some, upcast_values::<T0, T1>(values));
{
    match values {
        nil => {}
        cons(v, rest) => { drain_upcast_initialized::<T0, T1>(rest); }
    }
}

// The model changes the typed view of the same frozen header. Its original
// allocator and prefix ownership stay with the restoration continuation.
lem drain_upcast_header<T0, T1, A0, A1>(source: collections::vec_deque::VecDeque<T0, A0>)
    req is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens is_subtype_of::<collections::vec_deque::VecDeque<T0, A0>, collections::vec_deque::VecDeque<T1, A1>>() == true &*&
        upcast::<collections::vec_deque::VecDeque<T0, A0>, collections::vec_deque::VecDeque<T1, A1>>(source) ==
            collections::vec_deque::VecDeque::<T1, A1> { head: upcast(source.head), len: upcast(source.len), buf: upcast(source.buf) };
{
    // collections::vec_deque::VecDeque has covariant fields and uses the corresponding structural upcast.
    assume(is_subtype_of::<collections::vec_deque::VecDeque<T0, A0>, collections::vec_deque::VecDeque<T1, A1>>() &&
        upcast::<collections::vec_deque::VecDeque<T0, A0>, collections::vec_deque::VecDeque<T1, A1>>(source) ==
            collections::vec_deque::VecDeque::<T1, A1> { head: upcast(source.head), len: upcast(source.len), buf: upcast(source.buf) });
}

lem collections::vec_deque::drain::Drain_own_mono<'a0, 'a1, T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true &*&
        <collections::vec_deque::drain::Drain<'a0, T0, A0>>.own(?t, ?d);
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        <collections::vec_deque::drain::Drain<'a1, T1, A1>>.own(t, collections::vec_deque::drain::Drain::<'a1, T1, A1> { deque: upcast(d.deque),
            drain_len: upcast(d.drain_len), idx: upcast(d.idx), tail_len: upcast(d.tail_len),
            remaining: upcast(d.remaining) });
{
    open <collections::vec_deque::drain::Drain<'a0, T0, A0>>.own(t, d);
    open exists::<collections::vec_deque::VecDeque<T0, A0>>(?source);
    open exists::<lifetime_t>(?storage);
    open exists::<list<option<T0>>>(?slots);
    open drain_contents::<T0, A0>(t, d.drain_len, d.idx, d.tail_len, d.remaining, source, slots);
    let end = source.len + d.drain_len + d.tail_len;
    let ring = drain_ring(source, end, slots);
    open drain_values(t, segment(ring, d.idx, d.remaining), ?live);
    open drain_values(t, drop(source.len + d.drain_len, ring), ?tail);

    drain_upcast_header::<T0, T1, A0, A1>(source);
    let new_source = upcast::<collections::vec_deque::VecDeque<T0, A0>, collections::vec_deque::VecDeque<T1, A1>>(source);
    raw_vec::subtype_layout::<T0, T1>();
    raw_vec::RawVec_upcast::<T0, T1, A0, A1>(source.buf);
    raw_vec::RawVecInner_upcast::<A0, A1>(source.buf.inner);
    std::ptr::NonNull_upcast::<u8, u8>(source.buf.inner.ptr);
    raw_vec::cap_upcast_preserves_value(source.buf.inner.cap);
    wrapped_index_upcast_identity(source.head);
    usize_upcast_identity(source.len);
    usize_upcast_identity(d.drain_len);
    usize_upcast_identity(d.idx);
    usize_upcast_identity(d.tail_len);
    usize_upcast_identity(d.remaining);

    std::ptr::NonNull_upcast::<collections::vec_deque::VecDeque<T0, A0>, collections::vec_deque::VecDeque<T1, A1>>(d.deque);
    std::ptr::deque_frozen_header_upcast::<collections::vec_deque::VecDeque<T0, A0>, collections::vec_deque::VecDeque<T1, A1>>('a0, d.deque.as_ptr(), source);
    std::ptr::deque_frozen_slots_upcast::<T0, T1>('a0, storage, deque_base(source), deque_cap(source), slots);
    let new_slots = map::<option<T0>, option<T1>>(std::ptr::deque_slot_upcast, slots);
    let widened = collections::vec_deque::drain::Drain::<'a1, T1, A1> { deque: upcast(d.deque), drain_len: upcast(d.drain_len),
        idx: upcast(d.idx), tail_len: upcast(d.tail_len), remaining: upcast(d.remaining) };

    lifetime_inclusion_trans('a1, 'a0, storage);
    full_borrow_mono('a0, 'a1, mk_points_to::<collections::vec_deque::VecDeque<T1, A1>>(widened.deque.as_ptr(), new_source));
    full_borrow_mono('a0, 'a1, std::ptr::deque_frozen_slots(storage, deque_base(new_source), deque_cap(new_source), new_slots));

    drain_map_segments::<option<T0>, option<T1>>(std::ptr::deque_slot_upcast, slots, deque_cap(source), source.head.0, end);
    deque_ring_length(slots, deque_cap(source), source.head.0, end);
    deque_map_length::<option<T0>, option<T1>>(std::ptr::deque_slot_upcast, slots);
    cut_map::<option<T0>, option<T1>>(std::ptr::deque_slot_upcast, ring, d.idx);
    length_drop(d.idx, ring);
    cut_map::<option<T0>, option<T1>>(std::ptr::deque_slot_upcast, drop(d.idx, ring), d.remaining);
    cut_map::<option<T0>, option<T1>>(std::ptr::deque_slot_upcast, ring, source.len + d.drain_len);
    drain_upcast_initialized::<T0, T1>(live);
    drain_upcast_initialized::<T0, T1>(tail);
    foreach_covariant::<T0, T1>(t, live);
    foreach_covariant::<T0, T1>(t, tail);
    close drain_values(t, _, upcast_values::<T0, T1>(live));
    close drain_values(t, _, upcast_values::<T0, T1>(tail));
    close drain_contents::<T1, A1>(t, widened.drain_len, widened.idx, widened.tail_len, widened.remaining, new_source, new_slots);
    close exists(new_source);
    close exists(storage);
    close exists(new_slots);
    close <collections::vec_deque::drain::Drain<'a1, T1, A1>>.own(t, widened);
}
@*/

unsafe fn deque_nonnull_from_mut__VeriFast_wrapper<T>(value: &mut T) -> NonNull<T>
//@ req true;
//@ ens result.as_ptr() == value;
//@ on_unwind_ens false;
//@ assume_correct
{
    NonNull::from(value)
}

unsafe fn drain_range_clone__VeriFast_wrapper(range: &core::ops::Range<usize>) -> core::ops::Range<usize>
//@ req [?f](*range |-> ?bounds);
//@ ens [f](*range |-> bounds) &*& result == bounds;
//@ on_unwind_ens false;
//@ assume_correct
{
    range.clone()
}

impl<'a, T, A: Allocator> Drain<'a, T, A> {
    pub(super) unsafe fn new(
        deque: &'a mut VecDeque<T, A>,
        drain_start: usize,
        drain_len: usize,
    ) -> Self
    /*@
    req thread_token(currentThread) &*&
        close_full_borrow_token_strong_('a, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(currentThread, deque), ?q) &*&
        *deque |-> ?input &*& <collections::vec_deque::VecDeque<T, A>>.own(currentThread, input) &*&
        lifetime_inclusion('a, lft_of_type::<A>()) == true &*& 0 <= drain_start &*& 0 <= drain_len &*&
        drain_start + drain_len <= input.len;
    @*/
    /*@
    ens thread_token(currentThread) &*& [q]lifetime_token('a) &*& <collections::vec_deque::drain::Drain<'a, T, A>>.own(currentThread, result);
    @*/
    //@ on_unwind_ens false;
    {
        //@ let t = currentThread;
        //@ let whole = <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, deque);
        //@ let before = input;
        //@ open_points_to(deque);
        let orig_len = mem::replace(&mut deque.len, drain_start);
        //@ close_points_to(deque);
        //@ assert *deque |-> ?source;
        let tail_len = orig_len - drain_start - drain_len;
        //@ points_to_limits(deque);
        let result = Drain {
            deque: unsafe { deque_nonnull_from_mut__VeriFast_wrapper(deque) },
            drain_len,
            idx: drain_start,
            tail_len,
            remaining: drain_len,
            _marker: PhantomData,
        };
        /*@ {
        open <collections::vec_deque::VecDeque<T, A>>.own(t, before);
        open buf_mem(t, before.buf, ?id, ?p, ?cap, ?bytes);
        open live_slots(t, cap, before.head.0, before.len, bytes, ?values);
        deque_raw_geometry::<T, A>();
        raw_vec::RawVec_inv2::<T, A>();
        let end = drain_start + drain_len;
        let size = std::mem::size_of::<T>();
        assert pointer_within_limits(p) == true;
        lifetime_inclusion_trans('a, lft_of_type::<A>(), id.lft);
        u8s_at_lft__to_array_at_lft_(p, cap);
        let slots = init_mask::<T>(bytes, cap);
        let ring = drain_ring(source, orig_len, slots);
        cut_map(some, values, drain_start);
        cut_map(some, drop(drain_start, values), drain_len);
        cut_map(some, values, end);
        deque_drop_drop(values, drain_start, drain_len);
        foreach_split(values, own::<T>(t), drain_start);
        foreach_split(drop(drain_start, values), own::<T>(t), drain_len);
        let header = mk_points_to::<collections::vec_deque::VecDeque<T, A>>(deque, source);
        let data = std::ptr::deque_frozen_slots(id.lft, p, cap, slots);
        {
            pred RestorePrefix() = raw_vec::RawVec(t, before.buf, id, p, cap) &*&
                foreach(take(drain_start, values), own::<T>(t));
            produce_lem_ptr_chunk restore_full_borrow_(RestorePrefix, sep(header, data), whole)() {
                open RestorePrefix();
                open sep(header, data)();
                open mk_points_to::<collections::vec_deque::VecDeque<T, A>>(deque, source)();
                open std::ptr::deque_frozen_slots::<T>(id.lft, p, cap, slots)();
                raw_vec::RawVec_inv2::<T, A>();
                array_at_lft__to_u8s_at_lft_(p, cap);
                assert array_at_lft_(id.lft, p as *u8, cap * size, ?at_end);
                close buf_mem(t, before.buf, id, p, cap, at_end);
                deque_keep_prefix(before, source, values);
                open_points_to(deque);
                close_points_to(&(*deque).head);
                close_points_to(&(*deque).buf);
                close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, deque)();
            } {
                close RestorePrefix();
                close mk_points_to::<collections::vec_deque::VecDeque<T, A>>(deque, source)();
                close std::ptr::deque_frozen_slots::<T>(id.lft, p, cap, slots)();
                close sep(header, data)();
                close_full_borrow_strong_();
            }
        }
        full_borrow_split('a, header, data);
        close drain_values(t, segment(ring, drain_start, drain_len), take(drain_len, drop(drain_start, values)));
        close drain_values(t, drop(end, ring), drop(end, values));
        close drain_contents::<T, A>(t, result.drain_len, result.idx, result.tail_len, result.remaining, source, slots);
        close exists(source);
        close exists(id.lft);
        close exists(slots);
        close <collections::vec_deque::drain::Drain<'a, T, A>>.own(t, result);
        } @*/
        result
    }

    // Only returns pointers to the slices, as that's all we need
    // to drop them. May only be called if `self.remaining != 0`.
    pub(super) unsafe fn as_slices(&self) -> (*mut [T], *mut [T])
    /*@
    req [?f](*self |-> ?d) &*& [?g](*d.deque.as_ptr() |-> ?source) &*&
        0 <= d.idx &*& 0 < d.remaining &*& d.idx + d.remaining <= deque_cap(source) &*&
        deque_cap(source) <= usize::MAX &*& in_ring(source.head.0, deque_cap(source)) == true &*&
        pointer_within_limits(deque_base(source)) == true &*&
        pointer_within_limits(deque_base(source) + deque_cap(source)) == true;
    @*/
    /*@
    ens [f](*self |-> d) &*& [g](*d.deque.as_ptr() |-> source) &*&
        result.0 as *T == deque_base(source) +
            slice_first_start(source.head.0, d.idx, d.idx + d.remaining, deque_cap(source)) &*&
        result.0.len() == first_run(slice_first_start(source.head.0, d.idx, d.idx + d.remaining, deque_cap(source)),
            d.remaining, deque_cap(source)) &*&
        result.1 as *T == deque_base(source) &*& result.1.len() == d.remaining - result.0.len();
    @*/
    //@ on_unwind_ens false;
    {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            //@ open_points_to(self);
            //@ let field = precreate_ref(&(*self).deque);
            //@ std::ptr::init_ref_NonNull(field, 1/2);
            let deque = self.deque.as_ref();
            //@ std::ptr::end_ref_NonNull(field);
            //@ close_points_to(self, f);

            // The unyielded window fits in the original capacity.
            let mut logical_remaining_range = self.idx..self.idx + self.remaining;

            // SAFETY: The window consists of the elements the iterator still owns.
            //@ let bounds = std::ops::Range::<usize> { start: d.idx, end: d.idx + d.remaining };
            //@ std::ops::deque_normalized_range_self(bounds);
            //@ let ranges_view = precreate_ref(deque);
            //@ init_ref_readonly(ranges_view, 1/2);
            let (a_range, b_range) =
                (&*(deque as *const VecDeque<T, A>)).slice_ranges({
                    //@ let bounds_view = precreate_ref(&logical_remaining_range);
                    //@ init_ref_readonly(bounds_view, 1/2);
                    let bounds_ref = &logical_remaining_range;
                    //@ assert bounds_ref == bounds_view;
                    //@ let call_scope = begin_lifetime();
                    //@ let initialized = ref_initialized_::<std::ops::Range<usize>>(bounds_ref);
                    //@ close ref_initialized_::<std::ops::Range<usize>>(bounds_ref)();
                    //@ borrow(call_scope, initialized);
                    //@ full_borrow_into_frac(call_scope, initialized);
                    let range = drain_range_clone__VeriFast_wrapper(bounds_ref);
                    //@ end_lifetime(call_scope);
                    //@ borrow_end(call_scope, initialized);
                    //@ open ref_initialized_::<std::ops::Range<usize>>(bounds_view)();
                    //@ end_ref_readonly(bounds_view);
                    //@ open_points_to(&logical_remaining_range);
                    //@ close usize_own(currentThread, range.start);
                    //@ close usize_own(currentThread, range.end);
                    //@ std::ops::close_deque_usize_range_own(currentThread, range);
                    range
                }, logical_remaining_range.end);
            //@ end_ref_readonly(ranges_view);
            //@ open exists::<std::ops::Range<usize>>(?normalized);
            //@ deque_pointer_zero(deque_base(source));
            //@ let first_view = precreate_ref(deque);
            //@ init_ref_readonly(first_view, 1/2);
            let first = (&*(deque as *const VecDeque<T, A>)).buffer_range(a_range);
            //@ end_ref_readonly(first_view);
            //@ let second_view = precreate_ref(deque);
            //@ init_ref_readonly(second_view, 1/2);
            let second = (&*(deque as *const VecDeque<T, A>)).buffer_range(b_range);
            //@ end_ref_readonly(second_view);
            (first, second)
        }
    }

    /// Returns a reference to the underlying allocator.
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    #[inline]
    pub fn allocator(&self) -> &A {
        // SAFETY: `deque` is valid for reads for the lifetime of the `Drain`.
        unsafe { self.deque.as_ref().allocator() }
    }
}

#[stable(feature = "collection_debug", since = "1.17.0")]
impl<T: fmt::Debug, A: Allocator> fmt::Debug for Drain<'_, T, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Drain")
            .field(&self.drain_len)
            .field(&self.idx)
            .field(&self.tail_len)
            .field(&self.remaining)
            .finish()
    }
}

#[stable(feature = "drain", since = "1.6.0")]
unsafe impl<T: Sync, A: Allocator + Sync> Sync for Drain<'_, T, A> {}
#[stable(feature = "drain", since = "1.6.0")]
unsafe impl<T: Send, A: Allocator + Send> Send for Drain<'_, T, A> {}

unsafe fn drain_drop_slice__VeriFast_wrapper<T>(slice: *mut [T])
//@ req thread_token(currentThread) &*& *slice |-> ?values &*& <[T]>.own(currentThread, values);
//@ ens thread_token(currentThread) &*& *slice |-> _;
//@ on_unwind_ens false;
{
    unsafe { ptr::drop_in_place(slice) };
}

unsafe fn drain_publish_zst__VeriFast_wrapper<T, A: Allocator>(
    source_deque: &mut VecDeque<T, A>, new_len: usize,
)
/*@
req *source_deque |-> ?d &*& buf_mem(currentThread, d.buf, ?id, ?p, ?cap, ?bytes) &*&
    std::mem::size_of::<T>() == 0 &*& in_ring(d.head.0, cap) == true &*&
    0 <= new_len &*& new_len <= cap &*& foreach(?values, own::<T>(currentThread)) &*&
    length(values) == new_len &*& map(some, values) == init_mask::<T>(nil, new_len);
@*/
//@ ens *source_deque |-> ?after &*& <collections::vec_deque::VecDeque<T, A>>.own(currentThread, after) &*& after.len == new_len;
//@ on_unwind_ens false;
{
    //@ open_points_to(source_deque);
    source_deque.len = new_len;
    //@ close_points_to(source_deque);
    //@ open buf_mem(currentThread, d.buf, id, p, cap, bytes);
    //@ raw_vec::RawVec_inv2::<T, A>();
    //@ open array_at_lft_(id.lft, p as *u8, 0, bytes);
    //@ close array_at_lft_(id.lft, p as *u8, 0, nil);
    //@ u8s_at_lft__to_array_at_lft_(p, cap);
    //@ deque_zst_segments(p, cap, d.head.0, new_len);
    //@ array_at_lft__to_u8s_at_lft_(p, cap);
    //@ assert array_at_lft_(id.lft, p as *u8, 0, ?final_bytes);
    //@ assert *source_deque |-> ?after;
    //@ close buf_mem(currentThread, after.buf, id, p, cap, final_bytes);
    //@ close live_slots(currentThread, cap, after.head.0, new_len, final_bytes, values);
    //@ close <collections::vec_deque::VecDeque<T, A>>.own(currentThread, after);
}

unsafe fn drain_publish_tail__VeriFast_wrapper<T, A: Allocator>(
    source_deque: &mut VecDeque<T, A>, drain_len: usize, head_len: usize, tail_len: usize, new_len: usize,
)
/*@
req *source_deque |-> ?d &*& buf_mem(currentThread, d.buf, ?id, ?p, ?cap, ?bytes) &*&
    std::mem::size_of::<T>() > 0 &*& in_ring(d.head.0, cap) == true &*& cap <= isize::MAX &*&
    0 <= head_len &*& 0 <= drain_len &*& 0 <= tail_len &*& head_len + drain_len + tail_len <= cap &*&
    new_len == head_len + tail_len &*&
    live_slots::<T>(currentThread, cap,
        if new_len == 0 { 0 } else if head_len < tail_len { wrap_once(d.head.0 + drain_len, cap) } else { d.head.0 },
        new_len, bytes, _);
@*/
//@ ens *source_deque |-> ?after &*& <collections::vec_deque::VecDeque<T, A>>.own(currentThread, after) &*& after.len == new_len;
//@ on_unwind_ens false;
{
    //@ open buf_mem(currentThread, d.buf, id, p, cap, bytes);
    //@ deque_raw_geometry::<T, A>();
    //@ close buf_mem(currentThread, d.buf, id, p, cap, bytes);
    if new_len == 0 {
        // Reset the head when the entire deque was drained.
        //@ open_points_to(source_deque);
        source_deque.head = WrappedIndex::zero();
        //@ close_points_to(source_deque);
    } else if head_len < tail_len {
        // The tail compaction selected this head.
        //@ let view = precreate_ref(source_deque);
        //@ init_ref_readonly(view, 1/2);
        let head = source_deque.to_wrapped_index(drain_len);
        //@ end_ref_readonly(view);
        //@ deque_wrap_add_index::<T>(cap, d.head.0, drain_len);
        //@ open_points_to(source_deque);
        source_deque.head = head;
        //@ close_points_to(source_deque);
    }
    //@ open_points_to(source_deque);
    source_deque.len = new_len;
    //@ close_points_to(source_deque);
    //@ assert *source_deque |-> ?after;
    //@ close <collections::vec_deque::VecDeque<T, A>>.own(currentThread, after);
}

#[stable(feature = "drain", since = "1.6.0")]
impl<T, A: Allocator> Drop for Drain<'_, T, A> {
    fn drop(&mut self) {
        struct DropGuard<'r, 'a, T, A: Allocator>(&'r mut Drain<'a, T, A>);

        let guard = DropGuard(self);

        if mem::needs_drop::<T>() && guard.0.remaining != 0 {
            // SAFETY: We just checked that `self.remaining != 0`.
            let (front, back) = unsafe { guard.0.as_slices() };
            // since idx is a logical index, we don't need to worry about wrapping.
            guard.0.idx += front.len();
            guard.0.remaining -= front.len();
            // SAFETY: This can't have been dropped before since
            // `idx` & `remaining` track what's been dropped.
            unsafe { drain_drop_slice__VeriFast_wrapper(front) };
            guard.0.remaining = 0;
            // SAFETY: Ditto.
            unsafe { drain_drop_slice__VeriFast_wrapper(back) };
        }

        // Dropping `guard` handles moving the remaining elements into place.
        impl<'r, 'a, T, A: Allocator> Drop for DropGuard<'r, 'a, T, A> {
            #[inline]
            fn drop(&mut self) {
                if mem::needs_drop::<T>() && self.0.remaining != 0 {
                    // SAFETY: We just checked that `self.remaining != 0`.
                    unsafe {
                        let (front, back) = self.0.as_slices();
                        drain_drop_slice__VeriFast_wrapper(front);
                        drain_drop_slice__VeriFast_wrapper(back);
                    }
                }

                // ignore-tidy-undocumented-unsafe
                let source_deque = unsafe { self.0.deque.as_mut() };

                let drain_len = self.0.drain_len;
                let head_len = source_deque.len; // #elements in front of the drain
                let tail_len = self.0.tail_len; // #elements behind the drain
                let new_len = head_len + tail_len;

                if T::IS_ZST {
                    // no need to copy around any memory if T is a ZST
                    unsafe { drain_publish_zst__VeriFast_wrapper(source_deque, new_len) };
                    return;
                }

                // Next, we will fill the hole left by the drain with as few writes as possible.
                // The code below handles the following control flow and reduces the amount of
                // branches under the assumption that `head_len == 0 || tail_len == 0`, i.e.
                // draining at the front or at the back of the dequeue is especially common.
                //
                // H = "head index" = `deque.head`
                // h = elements in front of the drain
                // d = elements in the drain
                // t = elements behind the drain
                //
                // Note that the buffer may wrap at any point and the wrapping is handled by
                // `wrap_copy` and `to_physical_idx`.
                //
                // Case 1: if `head_len == 0 && tail_len == 0`
                // Everything was drained, reset the head index back to 0.
                //             H
                // [ . . . . . d d d d . . . . . ]
                //   H
                // [ . . . . . . . . . . . . . . ]
                //
                // Case 2: else if `tail_len == 0`
                // Don't move data or the head index.
                //         H
                // [ . . . h h h h d d d d . . . ]
                //         H
                // [ . . . h h h h . . . . . . . ]
                //
                // Case 3: else if `head_len == 0`
                // Don't move data, but move the head index.
                //         H
                // [ . . . d d d d t t t t . . . ]
                //                 H
                // [ . . . . . . . t t t t . . . ]
                //
                // Case 4: else if `tail_len <= head_len`
                // Move data, but not the head index.
                //       H
                // [ . . h h h h d d d d t t . . ]
                //       H
                // [ . . h h h h t t . . . . . . ]
                //
                // Case 5: else
                // Move data and the head index.
                //       H
                // [ . . h h d d d d t t t t . . ]
                //               H
                // [ . . . . . . h h t t t t . . ]

                // When draining at the front (`.drain(..n)`) or at the back (`.drain(n..)`),
                // we don't need to copy any data. The number of elements copied would be 0.
                if head_len != 0 && tail_len != 0 {
                    // Marking this function as cold helps LLVM to eliminate it entirely if
                    // this branch is never taken.
                    // We use `#[cold]` instead of `#[inline(never)]`, because inlining this
                    // function into the general case (`.drain(n..m)`) is fine.
                    // See `tests/codegen-llvm/vecdeque-drain.rs` for a test.
                    include!("join_head_and_tail_wrapping.rs");
                }

                unsafe { drain_publish_tail__VeriFast_wrapper(source_deque, drain_len, head_len, tail_len, new_len) };
            }
        }
    }
}

/*@
fix drain_after_read<'a, T, A>(d: collections::vec_deque::drain::Drain<'a, T, A>, back: bool) -> collections::vec_deque::drain::Drain<'a, T, A> {
    collections::vec_deque::drain::Drain::<'a, T, A> { deque: d.deque, drain_len: d.drain_len, idx: if back { d.idx } else { d.idx + 1 },
        tail_len: d.tail_len, remaining: d.remaining - 1 }
}

lem drain_nth_some<T>(values: list<T>, i: usize)
    req 0 <= i &*& i < length(values);
    ens nth(i, map(some, values)) == some(nth(i, values));
{
    match values {
        nil => {}
        cons(value, rest) => { if i != 0 { drain_nth_some(rest, i - 1); } }
    }
}

lem drain_take_window<T>(t: thread_id_t, ring: list<option<T>>, start: usize, count: usize, back: bool)
    req 0 <= start &*& 0 < count &*& start + count <= length(ring) &*&
        drain_values(t, segment(ring, start, count), ?values);
    ens drain_values(t, segment(ring, if back { start } else { start + 1 }, count - 1), _) &*&
        nth(if back { start + count - 1 } else { start }, ring) == some(?v) &*& <T>.own(t, v);
{
    open drain_values(t, segment(ring, start, count), values);
    let rest = drop(start, ring);
    length_drop(start, ring);
    length_take(count, rest);
    deque_map_length(some, values);
    if back {
        foreach_split(values, own::<T>(t), count - 1);
        let end = drop(count - 1, values);
        length_drop(count - 1, values);
        match end {
            nil => {}
            cons(v, xs) => {
                match xs { nil => {} cons(first, more) => { length_nonnegative(more); } }
                open foreach(end, own::<T>(t));
                open foreach(nil, own::<T>(t));
                open own::<T>(t)(v);
                nth_drop(0, count - 1, values);
                nth_take(count - 1, count, rest);
                nth_drop(count - 1, start, ring);
                cut_map(some, values, count - 1);
                append_take_drop_n(rest, count);
                take_append_l(count - 1, take(count, rest), drop(count, rest));
                drain_nth_some(values, count - 1);
                close drain_values(t, segment(ring, start, count - 1), take(count - 1, values));
            }
        }
    } else {
        match values {
            nil => {}
            cons(v, tail) => {
                open foreach(values, own::<T>(t));
                open own::<T>(t)(v);
                nth_take(0, count, rest);
                nth_drop(0, start, ring);
                cut_map(some, values, 1);
                match rest { nil => {} cons(first, suffix) => {} }
                deque_drop_drop(ring, start, 1);
                close drain_values(t, segment(ring, start + 1, count - 1), tail);
            }
        }
    }
}

lem drain_extract<T, A>(t: thread_id_t, storage: lifetime_t, source: collections::vec_deque::VecDeque<T, A>,
                        slots: list<option<T>>, total: usize, index: usize, value: T)
    req std::ptr::deque_frozen_slots::<T>(storage, deque_base(source), deque_cap(source), slots)() &*&
        length(slots) == deque_cap(source) &*& in_ring(source.head.0, deque_cap(source)) == true &*&
        0 <= index &*& index < total &*& total <= deque_cap(source) &*&
        nth(index, drain_ring(source, total, slots)) == some(value);
    ens array_at_lft_(storage, deque_base(source), wrap_once(source.head.0 + index, deque_cap(source)), ?prefix) &*&
        points_to_at_lft(storage, deque_base(source) + wrap_once(source.head.0 + index, deque_cap(source)), value) &*&
        array_at_lft_(storage, deque_base(source) + (wrap_once(source.head.0 + index, deque_cap(source)) + 1),
            deque_cap(source) - wrap_once(source.head.0 + index, deque_cap(source)) - 1, ?suffix) &*&
        slots == append(prefix, cons(some(value), suffix));
{
    let p = deque_base(source);
    let cap = deque_cap(source);
    let offset = wrap_once(source.head.0 + index, cap);
    open std::ptr::deque_frozen_slots::<T>(storage, p, cap, slots)();
    deque_ring_nth(slots, cap, source.head.0, total, index);
    deque_split_slots(storage, p, cap, slots, offset);
    let rest = drop(offset, slots);
    deque_split_slots(storage, p + offset, cap - offset, rest, 1);
    open array_at_lft_(storage, p + offset, 1, take(1, rest));
    assert array_at_lft_(storage, p + offset + 1, 0, ?none);
    open array_at_lft_(storage, p + offset + 1, 0, none);
    nth_drop(0, offset, slots);
    assert nth(0, rest) == some(value);
    append_take_drop_n(rest, 1);
    append_take_drop_n(slots, offset);
    close points_to_at_lft(storage, p + offset, value);
}

lem drain_restore_slot<T>(storage: lifetime_t, p: *T, cap: usize, offset: usize, value: T)
    req 0 <= offset &*& offset < cap &*& array_at_lft_(storage, p, offset, ?prefix) &*&
        points_to_at_lft(storage, p + offset, value) &*&
        array_at_lft_(storage, p + (offset + 1), cap - offset - 1, ?suffix);
    ens std::ptr::deque_frozen_slots::<T>(storage, p, cap, append(prefix, cons(some(value), suffix)))();
{
    open points_to_at_lft(storage, p + offset, value);
    close array_at_lft_(storage, p + offset, cap - offset, cons(some(value), suffix));
    array_at_lft__join(p);
    close std::ptr::deque_frozen_slots::<T>(storage, p, cap, append(prefix, cons(some(value), suffix)))();
}
@*/

#[stable(feature = "drain", since = "1.6.0")]
impl<T, A: Allocator> Iterator for Drain<'_, T, A> {
    type Item = T;

    #[inline]
    fn next(&mut self) -> Option<T>
    /*@
    req thread_token(currentThread) &*& *self |-> ?d &*& collections::vec_deque::drain::Drain_own::<'_0, T, A>(currentThread, d);
    @*/
    /*@
    ens thread_token(currentThread) &*& *self |-> (if d.remaining == 0 { d } else { drain_after_read(d, false) }) &*&
        collections::vec_deque::drain::Drain_own::<'_0, T, A>(currentThread, if d.remaining == 0 { d } else { drain_after_read(d, false) }) &*&
        <std::option::Option<T>>.own(currentThread, result);
    @*/
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        //@ let t = currentThread;
        //@ open_points_to(self);
        if self.remaining == 0 {
            //@ close_points_to(self);
            //@ close <std::option::Option<T>>.own(t, std::option::Option::None);
            return None;
        }
        //@ close_points_to(self);
        //@ open collections::vec_deque::drain::Drain_own::<'_0, T, A>(t, d);
        //@ open exists::<collections::vec_deque::VecDeque<T, A>>(?source);
        //@ open exists::<lifetime_t>(?storage);
        //@ open exists::<list<option<T>>>(?slots);
        //@ open drain_contents::<T, A>(t, d.drain_len, d.idx, d.tail_len, d.remaining, source, slots);
        //@ let total = source.len + d.drain_len + d.tail_len;
        //@ let logical = d.idx;
        //@ let place = d.deque.as_ptr();
        //@ let p = deque_base(source);
        //@ let cap = deque_cap(source);
        //@ let off = wrap_once(source.head.0 + logical, cap);
        //@ let header = mk_points_to::<collections::vec_deque::VecDeque<T, A>>(place, source);
        //@ assert full_borrow(?k, header);
        //@ let q = lifetime_token_trade(func_lft, 1/2, k);
        //@ let data = std::ptr::deque_frozen_slots(storage, p, cap, slots);
        //@ open_full_borrow(q/2, k, header);
        //@ open mk_points_to::<collections::vec_deque::VecDeque<T, A>>(place, source)();
        //@ open_full_borrow(q/2, k, data);
        //@ deque_ring_length(slots, cap, source.head.0, total);
        //@ drain_take_window(t, drain_ring(source, total, slots), d.idx, d.remaining, false);
        //@ assert nth(logical, drain_ring(source, total, slots)) == some(?value);
        //@ drain_extract(t, storage, source, slots, total, logical, value);
        //@ lifetime_inclusion_trans(func_lft, k, storage);
        //@ let storage_token = lifetime_token_trade(func_lft, 1/2, storage);
        //@ open_points_to(self);
        // ignore-tidy-undocumented-unsafe
        let wrapped_idx = unsafe {
            //@ let field = precreate_ref(&(*self).deque);
            //@ std::ptr::init_ref_NonNull(field, 1/2);
            let deque = self.deque.as_ref();
            //@ std::ptr::end_ref_NonNull(field);
            //@ let view = precreate_ref(deque);
            //@ init_ref_readonly(view, 1/2);
            let index = (&*(deque as *const VecDeque<T, A>)).to_wrapped_index(self.idx);
            //@ end_ref_readonly(view);
            index
        };
        self.idx += 1;
        self.remaining -= 1;
        //@ close_points_to(self);
        //@ deque_wrap_add_index::<T>(cap, source.head.0, logical);
        //@ if std::mem::size_of::<T>() == 0 { deque_pointer_zero(p); } else {}
        //@ assert p + wrapped_idx.0 == p + off;
        //@ open_points_to(self);
        // ignore-tidy-undocumented-unsafe
        let result = Some(unsafe { self.deque.as_mut().buffer_read(wrapped_idx) });
        //@ close_points_to(self);
        //@ assert *self |-> ?after;
        //@ assert after == drain_after_read(d, false);
        /*@ {
        lifetime_token_trade_back(storage_token, storage);
        drain_restore_slot(storage, p, cap, off, value);
        close_full_borrow(data);
        close mk_points_to::<collections::vec_deque::VecDeque<T, A>>(place, source)();
        close_full_borrow(header);
        merge_fractions lifetime_token(k);
        lifetime_token_trade_back(q, k);
        merge_fractions lifetime_token(func_lft);
        close drain_contents::<T, A>(t, after.drain_len, after.idx, after.tail_len, after.remaining, source, slots);
        close exists(source);
        close exists(storage);
        close exists(slots);
        close collections::vec_deque::drain::Drain_own::<'_0, T, A>(t, after);
        close <std::option::Option<T>>.own(t, result);
        } @*/
        result
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>)
    //@ req [?f](*self |-> ?d);
    //@ ens [f](*self |-> d) &*& result.0 == d.remaining &*& result.1 == std::option::Option::Some(d.remaining);
    //@ on_unwind_ens false;
    /*@ safety_proof {
        open collections::vec_deque::drain::Drain_share::<'_0, T, A>(?k, _t, self);
        open exists(?d);
        assert [?q]lifetime_token(k);
        let f = open_frac_borrow(k, mk_points_to::<collections::vec_deque::drain::Drain<'_0, T, A>>(self, d), q);
        open [f]mk_points_to::<collections::vec_deque::drain::Drain<'_0, T, A>>(self, d)();
        let hint = call();
        close usize_own(_t, hint.0);
        close <std::option::Option<usize>>.own(_t, hint.1);
        close usize_own(_t, hint.0);
        std::ops::close_tuple_2_own(_t, hint);
        close [f]mk_points_to::<collections::vec_deque::drain::Drain<'_0, T, A>>(self, d)();
        close_frac_borrow(f, mk_points_to::<collections::vec_deque::drain::Drain<'_0, T, A>>(self, d));
    } @*/
    {
        let len = self.remaining;
        (len, Some(len))
    }
}

#[stable(feature = "drain", since = "1.6.0")]
impl<T, A: Allocator> DoubleEndedIterator for Drain<'_, T, A> {
    #[inline]
    fn next_back(&mut self) -> Option<T>
    /*@
    req thread_token(currentThread) &*& *self |-> ?d &*& collections::vec_deque::drain::Drain_own::<'_0, T, A>(currentThread, d);
    @*/
    /*@
    ens thread_token(currentThread) &*& *self |-> (if d.remaining == 0 { d } else { drain_after_read(d, true) }) &*&
        collections::vec_deque::drain::Drain_own::<'_0, T, A>(currentThread, if d.remaining == 0 { d } else { drain_after_read(d, true) }) &*&
        <std::option::Option<T>>.own(currentThread, result);
    @*/
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        //@ let t = currentThread;
        //@ open_points_to(self);
        if self.remaining == 0 {
            //@ close_points_to(self);
            //@ close <std::option::Option<T>>.own(t, std::option::Option::None);
            return None;
        }
        //@ close_points_to(self);
        //@ open collections::vec_deque::drain::Drain_own::<'_0, T, A>(t, d);
        //@ open exists::<collections::vec_deque::VecDeque<T, A>>(?source);
        //@ open exists::<lifetime_t>(?storage);
        //@ open exists::<list<option<T>>>(?slots);
        //@ open drain_contents::<T, A>(t, d.drain_len, d.idx, d.tail_len, d.remaining, source, slots);
        //@ let total = source.len + d.drain_len + d.tail_len;
        //@ let logical = d.idx + d.remaining - 1;
        //@ let place = d.deque.as_ptr();
        //@ let p = deque_base(source);
        //@ let cap = deque_cap(source);
        //@ let off = wrap_once(source.head.0 + logical, cap);
        //@ let header = mk_points_to::<collections::vec_deque::VecDeque<T, A>>(place, source);
        //@ assert full_borrow(?k, header);
        //@ let q = lifetime_token_trade(func_lft, 1/2, k);
        //@ let data = std::ptr::deque_frozen_slots(storage, p, cap, slots);
        //@ open_full_borrow(q/2, k, header);
        //@ open mk_points_to::<collections::vec_deque::VecDeque<T, A>>(place, source)();
        //@ open_full_borrow(q/2, k, data);
        //@ deque_ring_length(slots, cap, source.head.0, total);
        //@ drain_take_window(t, drain_ring(source, total, slots), d.idx, d.remaining, true);
        //@ assert nth(logical, drain_ring(source, total, slots)) == some(?value);
        //@ drain_extract(t, storage, source, slots, total, logical, value);
        //@ lifetime_inclusion_trans(func_lft, k, storage);
        //@ let storage_token = lifetime_token_trade(func_lft, 1/2, storage);
        //@ open_points_to(self);
        self.remaining -= 1;
        let wrapped_idx = unsafe {
            //@ let field = precreate_ref(&(*self).deque);
            //@ std::ptr::init_ref_NonNull(field, 1/2);
            let deque = self.deque.as_ref();
            //@ std::ptr::end_ref_NonNull(field);
            //@ let view = precreate_ref(deque);
            //@ init_ref_readonly(view, 1/2);
            let index = (&*(deque as *const VecDeque<T, A>)).to_wrapped_index(self.idx + self.remaining);
            //@ end_ref_readonly(view);
            index
        };
        //@ close_points_to(self);
        //@ deque_wrap_add_index::<T>(cap, source.head.0, logical);
        //@ if std::mem::size_of::<T>() == 0 { deque_pointer_zero(p); } else {}
        //@ assert p + wrapped_idx.0 == p + off;
        //@ open_points_to(self);
        // ignore-tidy-undocumented-unsafe
        let result = Some(unsafe { self.deque.as_mut().buffer_read(wrapped_idx) });
        //@ close_points_to(self);
        //@ assert *self |-> ?after;
        //@ assert after == drain_after_read(d, true);
        /*@ {
        lifetime_token_trade_back(storage_token, storage);
        drain_restore_slot(storage, p, cap, off, value);
        close_full_borrow(data);
        close mk_points_to::<collections::vec_deque::VecDeque<T, A>>(place, source)();
        close_full_borrow(header);
        merge_fractions lifetime_token(k);
        lifetime_token_trade_back(q, k);
        merge_fractions lifetime_token(func_lft);
        close drain_contents::<T, A>(t, after.drain_len, after.idx, after.tail_len, after.remaining, source, slots);
        close exists(source);
        close exists(storage);
        close exists(slots);
        close collections::vec_deque::drain::Drain_own::<'_0, T, A>(t, after);
        close <std::option::Option<T>>.own(t, result);
        } @*/
        result
    }
}

#[stable(feature = "drain", since = "1.6.0")]
impl<T, A: Allocator> ExactSizeIterator for Drain<'_, T, A> {}

#[stable(feature = "fused", since = "1.26.0")]
impl<T, A: Allocator> FusedIterator for Drain<'_, T, A> {}
