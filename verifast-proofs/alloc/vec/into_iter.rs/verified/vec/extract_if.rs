use core::ops::{Range, RangeBounds};
use core::{fmt, ptr, slice};

use super::Vec;
use crate::alloc::{Allocator, Global};
//@ use ghost_cells::*;

/// An iterator which uses a closure to determine if an element should be removed.
///
/// This struct is created by [`Vec::extract_if`].
/// See its documentation for more.
///
/// # Example
///
/// ```
/// let mut v = vec![0, 1, 2];
/// let iter: std::vec::ExtractIf<'_, _, _> = v.extract_if(.., |x| *x % 2 == 0);
/// ```
#[stable(feature = "extract_if", since = "1.87.0")]
#[must_use = "iterators are lazy and do nothing unless consumed; \
    use `retain_mut` or `extract_if().for_each(drop)` to remove and discard elements"]
pub struct ExtractIf<
    'a,
    T,
    F,
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")] A: Allocator = Global,
> {
    vec: &'a mut Vec<T, A>,
    /// The index of the item that will be inspected by the next call to `next`.
    idx: usize,
    /// Elements at and beyond this point will be retained. Must be equal or smaller than `old_len`.
    end: usize,
    /// The number of items that have been drained (removed) thus far.
    del: usize,
    /// The original length of `vec` prior to draining.
    old_len: usize,
    /// The filter test predicate.
    pred: F,
    _thread_traits: core::marker::PhantomData<*const ()>,
}

// Make the bounds of the derived thread traits explicit to VeriFast.
#[stable(feature = "extract_if", since = "1.87.0")]
unsafe impl<'a, T: Send, F: Send, A: Allocator + Send> Send for ExtractIf<'a, T, F, A> {}
#[stable(feature = "extract_if", since = "1.87.0")]
unsafe impl<'a, T: Sync, F: Sync, A: Allocator + Sync> Sync for ExtractIf<'a, T, F, A> {}

/*@
inductive extract_phase =
    scanning(usize, usize, usize, usize, usize)
  | restored;

fix extract_thread<T, A>(t: thread_id_t) -> thread_id_t {
    if is_Send(typeid(T)) && is_Send(typeid(A)) { default_tid } else { t }
}

pred extract_segments<T, A>(t: thread_id_t, v: vec::Vec<T, A>, start: usize, idx: usize,
                            del: usize, end: usize, old_len: usize) =
    v.len == 0 &*& 0 <= start &*& start <= idx - del &*& 0 <= del &*&
    idx - del <= idx &*& idx <= end &*& end <= old_len &*&
    raw_vec::RawVec(t, v.buf, ?id, ?base, ?cap) &*& old_len <= cap &*&
    base == v.buf.inner.ptr.as_ptr() as *T &*&
    array_at_lft(id.lft, base, idx - del, ?kept) &*& foreach(kept, own(t)) &*&
    array_at_lft_(id.lft, base + (idx - del), del, _) &*&
    array_at_lft(id.lft, base + idx, old_len - idx, ?unchecked) &*& foreach(unchecked, own(t)) &*&
    array_at_lft_(id.lft, base + old_len, cap - old_len, _);

pred_ctor extract_vec<T, A>(t: thread_id_t, vector: *vec::Vec<T, A>, phase: i32)() =
    type_interp::<T>() &*& type_interp::<A>() &*& [1/2]ghost_cell::<extract_phase>(phase, ?state) &*&
    match state {
        scanning(start, idx, del, end, old_len) =>
            *vector |-> ?v &*& extract_segments(t, v, start, idx, del, end, old_len),
        restored => vec::Vec_full_borrow_content::<T, A>(t, vector)()
    };

pred extract_epoch(k: lifetime_t) = lifetime_token(k);

pred extract_spare<T>(k: lifetime_t, p: *T, n: usize) =
    array_at_lft_(k, p, n, _);

// The current slot is lent to the predicate. Both halves of its lifetime
// token become available again when control leaves the scoped call.
pred extract_callback<T, A>(k: lifetime_t, q: real, t: thread_id_t,
                             vector: *vec::Vec<T, A>, idx: usize, del: usize, end: usize, old_len: usize,
                             v: vec::Vec<T, A>, phase: i32, start: usize, cap: usize, kept: list<T>,
                             epoch: lifetime_t, storage: lifetime_t, credit: real) =
    lifetime_inclusion(k, lft_of_type::<A>()) == true &*&
    type_interp::<T>() &*& type_interp::<A>() &*&
    ghost_cell::<extract_phase>(phase, scanning(start, idx, del, end, old_len)) &*&
    close_full_borrow_token(extract_vec::<T, A>(extract_thread::<T, A>(t), vector, phase), q / 2, k) &*&
    close_lifetime_trade_token(credit, storage, q / 2, k) &*&
    0 < credit &*& credit <= 1 &*&
    (if credit < 1 { [1 - credit]extract_epoch(epoch) } else { true }) &*&
    *vector |-> v &*& v.len == 0 &*& 0 <= start &*& start <= idx - del &*& 0 <= del &*&
    idx - del <= idx &*& idx < end &*& end <= old_len &*&
    raw_vec::RawVec(t, v.buf, ?id, ?base, cap) &*& old_len <= cap &*& storage == id.lft &*&
    base == v.buf.inner.ptr.as_ptr() as *T &*&
    array_at_lft(storage, base, idx - del, kept) &*& foreach(kept, own(t)) &*&
    array_at_lft_(storage, base + (idx - del), del, _) &*&
    borrow_end_token(lifetime_intersection(epoch, storage), full_borrow_content_at_lft::<T>(storage, t, base + idx)) &*&
    array_at_lft(storage, base + (idx + 1), old_len - idx - 1, ?unchecked) &*& foreach(unchecked, own(t)) &*&
    array_at_lft_(storage, base + old_len, cap - old_len, _);

pred<'a, T, F, A> <vec::extract_if::ExtractIf<'a, T, F, A>>.own(t, v) =
    lifetime_inclusion('a, lft_of_type::<A>()) == true &*&
    <F>.own(t, v.`pred`) &*&
    [1/2]ghost_cell::<extract_phase>(?phase, scanning(?start, v.idx, v.del, v.end, v.old_len)) &*&
    full_borrow('a, extract_vec::<T, A>(extract_thread::<T, A>(t), v.vec, phase));

lem vec::extract_if::ExtractIf_own_mono<'a0, 'a1, T, F0, F1, A>()
    req type_interp::<T>() &*& type_interp::<F0>() &*& type_interp::<F1>() &*& type_interp::<A>() &*&
        vec::extract_if::ExtractIf_own::<'a0, T, F0, A>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*&
        is_subtype_of::<F0, F1>() == true;
    ens type_interp::<T>() &*& type_interp::<F0>() &*& type_interp::<F1>() &*& type_interp::<A>() &*&
        vec::extract_if::ExtractIf_own::<'a1, T, F1, A>(t, vec::extract_if::ExtractIf::<'a1, T, F1, A> {
            vec: v.vec as *_, idx: v.idx, end: v.end, del: v.del,
            old_len: v.old_len, `pred`: upcast(v.`pred`)
        });
{
    open vec::extract_if::ExtractIf_own::<'a0, T, F0, A>(t, v);
    assert [1/2]ghost_cell(?phase, _);
    own_mono::<F0, F1>(t, v.`pred`);
    lifetime_inclusion_trans('a1, 'a0, lft_of_type::<A>());
    full_borrow_mono('a0, 'a1, extract_vec::<T, A>(extract_thread::<T, A>(t), v.vec, phase));
    let narrowed = vec::extract_if::ExtractIf::<'a1, T, F1, A> {
        vec: v.vec as *_, idx: v.idx, end: v.end, del: v.del,
        old_len: v.old_len, `pred`: upcast(v.`pred`)
    };
    close vec::extract_if::ExtractIf_own::<'a1, T, F1, A>(t, narrowed);
}

lem vec::extract_if::ExtractIf_send<'a, T, F, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<F>() &*& type_interp::<A>() &*&
        is_Send(typeid(vec::extract_if::ExtractIf<'a, T, F, A>)) == true &*&
        vec::extract_if::ExtractIf_own::<'a, T, F, A>(?t, ?v);
    ens type_interp::<T>() &*& type_interp::<F>() &*& type_interp::<A>() &*&
        vec::extract_if::ExtractIf_own::<'a, T, F, A>(t1, v);
{
    open vec::extract_if::ExtractIf_own::<'a, T, F, A>(t, v);
    Send::send::<F>(t, t1, v.`pred`);
    close vec::extract_if::ExtractIf_own::<'a, T, F, A>(t1, v);
}

lem transfer_extract_segments<T, A>(t: thread_id_t, to: thread_id_t, v: vec::Vec<T, A>,
                                    start: usize, idx: usize, del: usize, end: usize, old_len: usize)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        (t == to || is_Send(typeid(T)) && is_Send(typeid(A))) == true &*&
        extract_segments(t, v, start, idx, del, end, old_len);
    ens type_interp::<T>() &*& type_interp::<A>() &*& extract_segments(to, v, start, idx, del, end, old_len);
{
    if (t != to) {
        open extract_segments(t, v, start, idx, del, end, old_len);
        assert foreach(?kept, own::<T>(t)) &*& foreach(?unchecked, own::<T>(t));
        raw_vec::RawVec_send_::<T, A>(to);
        vec::send_prefix(kept, t, to);
        vec::send_prefix(unchecked, t, to);
        close extract_segments(to, v, start, idx, del, end, old_len);
    }
}

// If the iterator is forgotten, Vec has length zero. Its buffer remains
// allocated, including the bytes of elements whose destructors are skipped.
lem restore_forgotten_extract<T, A>(t: thread_id_t, vector: *vec::Vec<T, A>, phase: i32)
    req extract_vec::<T, A>(extract_thread::<T, A>(t), vector, phase)();
    ens vec::Vec_full_borrow_content::<T, A>(t, vector)();
{
    let owner = extract_thread::<T, A>(t);
    open extract_vec::<T, A>(owner, vector, phase)();
    assert [1/2]ghost_cell(phase, ?state);
    leak [1/2]ghost_cell(phase, state);
    match state {
        scanning(start, idx, del, end, old_len) => {
            assert *vector |-> ?v;
            open extract_segments(owner, v, start, idx, del, end, old_len);
            assert raw_vec::RawVec(owner, v.buf, ?id, ?p, ?cap);
            assert array_at_lft(id.lft, p, idx - del, ?kept);
            assert array_at_lft(id.lft, p + idx, old_len - idx, ?unchecked);
            leak foreach(kept, own(owner));
            leak foreach(unchecked, own(owner));
            array_at_lft_to_array_at_lft_(p + idx);
            array_at_lft_to_array_at_lft_(p);
            assert array_at_lft_(id.lft, p + (idx - del), del, ?holes);
            assert array_at_lft_(id.lft, p + old_len, cap - old_len, ?spare);
            vec::join_spare_segments(id.lft, p, idx - del, del, map(some, kept), holes);
            vec::join_spare_segments(id.lft, p, idx, old_len - idx, append(map(some, kept), holes), map(some, unchecked));
            vec::join_spare_segments(id.lft, p, old_len, cap - old_len, append(append(map(some, kept), holes), map(some, unchecked)), spare);
            close foreach([], own::<T>(owner));
            vec::from_raw_buffer(owner, v, id, p, cap, []);
            if (owner != t) { vec::send_vec_parts(owner, t, v); }
            open_points_to(vector);
            close_points_to(&(*vector).buf);
            close vec::Vec_full_borrow_content::<T, A>(t, vector)();
        }
        restored => {
            open vec::Vec_full_borrow_content::<T, A>(owner, vector)();
            open_points_to(&(*vector).buf);
            close_points_to(vector);
            assert *vector |-> ?v;
            if (owner != t) { vec::send_vec_parts(owner, t, v); }
            open_points_to(vector);
            close_points_to(&(*vector).buf);
            close vec::Vec_full_borrow_content::<T, A>(t, vector)();
        }
    }
    leak type_interp::<T>() &*& type_interp::<A>();
}

lem keep_extracted_slot<T>(t: thread_id_t, k: lifetime_t, base: *T, kept: list<T>, value: T)
    req array_at_lft(k, base, length(kept), kept) &*& foreach(kept, own(t)) &*&
        points_to_at_lft(k, base + length(kept), value) &*& <T>.own(t, value) &*&
        pointer_within_limits(base + (length(kept) + 1)) == true;
    ens array_at_lft(k, base, length(kept) + 1, append(kept, [value])) &*& foreach(append(kept, [value]), own(t));
{
    let slot = base + length(kept);
    close array_at_lft::<T>(k, slot + 1, 0, []);
    close array_at_lft(k, slot, 1, [value]);
    close own::<T>(t)(value);
    close foreach([], own::<T>(t));
    close foreach([value], own(t));
    vec::join_initialized_segments(k, base, length(kept), 1, kept, [value]);
    foreach_append(kept, [value]);
}

lem end_extract_callback<T>(t: thread_id_t, storage: lifetime_t, slot: *T, epoch: lifetime_t, credit: real)
    nonghost_callers_only
    req [credit / 2]lifetime_token(lifetime_intersection(epoch, storage)) &*&
        [credit / 2]lifetime_token(lifetime_intersection(epoch, storage)) &*&
        0 < credit &*& credit <= 1 &*&
        close_lifetime_trade_token(credit, storage, ?q, ?k) &*&
        (if credit < 1 { [1 - credit]extract_epoch(epoch) } else { true }) &*&
        borrow_end_token(lifetime_intersection(epoch, storage), full_borrow_content_at_lft::<T>(storage, t, slot));
    ens [q]lifetime_token(k) &*& points_to_at_lft(storage, slot, ?value) &*& <T>.own(t, value);
{
    merge_fractions lifetime_token(lifetime_intersection(epoch, storage));
    open_lifetime_intersection_token(credit, epoch, storage);
    lifetime_token_trade_back(credit, storage);
    if credit < 1 { open [1 - credit]extract_epoch(epoch); }
    merge_fractions lifetime_token(epoch);
    end_lifetime(epoch);
    close_lifetime_intersection_dead_token(epoch, storage);
    borrow_end(lifetime_intersection(epoch, storage), full_borrow_content_at_lft::<T>(storage, t, slot));
    open full_borrow_content_at_lft::<T>(storage, t, slot)();
}

lem restore_interrupted_extract<'a, T, F, A>(t: thread_id_t, q: real, v: vec::extract_if::ExtractIf<'a, T, F, A>)
    nonghost_callers_only
    req <F>.own(t, v.`pred`) &*&
        extract_callback('a, q, t, v.vec, v.idx, v.del, v.end, v.old_len, ?empty, ?phase, ?start, ?cap, ?kept,
            ?epoch, ?storage, ?credit) &*&
        [credit / 2]lifetime_token(lifetime_intersection(epoch, storage)) &*&
        [credit / 2]lifetime_token(lifetime_intersection(epoch, storage));
    ens [q]lifetime_token('a) &*& vec::extract_if::ExtractIf_own::<'a, T, F, A>(t, v);
{
    open extract_callback('a, q, t, v.vec, v.idx, v.del, v.end, v.old_len, empty, phase, start, cap, kept,
        epoch, storage, credit);
    assert raw_vec::RawVec(t, empty.buf, ?id, ?base, cap);
    let slot = base + v.idx;
    end_extract_callback(t, storage, slot, epoch, credit);
    assert points_to_at_lft(storage, slot, ?value);
    assert array_at_lft(storage, slot + 1, v.old_len - v.idx - 1, ?tail);
    close array_at_lft::<T>(storage, slot + 1, 0, []);
    close array_at_lft(storage, slot, 1, [value]);
    close own::<T>(t)(value);
    close foreach([], own::<T>(t));
    close foreach([value], own(t));
    vec::join_initialized_segments(storage, slot, 1, v.old_len - v.idx - 1, [value], tail);
    foreach_append([value], tail);
    close extract_segments(t, empty, start, v.idx, v.del, v.end, v.old_len);
    let owner = extract_thread::<T, A>(t);
    transfer_extract_segments(t, owner, empty, start, v.idx, v.del, v.end, v.old_len);
    let contents = extract_vec::<T, A>(owner, v.vec, phase);
    close extract_vec::<T, A>(owner, v.vec, phase)();
    close_full_borrow(contents);
    merge_fractions lifetime_token('a);
    close vec::extract_if::ExtractIf_own::<'a, T, F, A>(t, v);
}
@*/

unsafe fn bounded_extract_range__VeriFast_wrapper<R: RangeBounds<usize>>(range: R, old_len: usize) -> Range<usize>
//@ req thread_token(currentThread) &*& <R>.own(currentThread, range);
//@ ens thread_token(currentThread) &*& result.start <= result.end &*& result.end <= old_len;
//@ on_unwind_ens thread_token(currentThread);
//@ assume_correct
{
    slice::range(range, ..old_len)
}

unsafe fn call_extract_pred__VeriFast_wrapper<'slot, 'filter, T, F: FnMut(&'slot mut T) -> bool>(
    filter: &'filter mut F,
    element: &'slot mut T,
) -> bool
/*@
req thread_token(currentThread) &*& *filter |-> ?f &*& <F>.own(currentThread, f) &*&
    <&'slot mut T>.own(currentThread, element);
@*/
//@ ens thread_token(currentThread) &*& *filter |-> ?f1 &*& <F>.own(currentThread, f1) &*& bool_own(currentThread, result);
//@ on_unwind_ens thread_token(currentThread) &*& *filter |-> ?f1 &*& <F>.own(currentThread, f1);
{
    let args = (element,);
    //@ std::ch24_close_mut_ref_tuple::<'slot, T>(currentThread, args);
    <F as FnMut<(&'slot mut T,)>>::call_mut/*@::<F, (&'slot mut T,), 'filter>@*/(filter, args)
}

impl<'a, T, F, A: Allocator> ExtractIf<'a, T, F, A> {
    pub(super) unsafe fn new<R: RangeBounds<usize>>(vec: &'a mut Vec<T, A>, pred: F, range: R) -> Self
    /*@
    req thread_token(currentThread) &*& [?q]lifetime_token('a) &*&
        lifetime_inclusion('a, lft_of_type::<A>()) == true &*&
        full_borrow('a, vec::Vec_full_borrow_content::<T, A>(currentThread, vec)) &*&
        <F>.own(currentThread, `pred`) &*& <R>.own(currentThread, range);
    @*/
    /*@
    ens thread_token(currentThread) &*& [q]lifetime_token('a) &*&
        vec::extract_if::ExtractIf_own::<'a, T, F, A>(currentThread, result) &*& result.del == 0;
    @*/
    /*@
    on_unwind_ens thread_token(currentThread) &*& [q]lifetime_token('a) &*&
        full_borrow('a, vec::Vec_full_borrow_content::<T, A>(currentThread, vec));
    @*/
    {
        //@ let tid = currentThread;
        //@ let original = vec::Vec_full_borrow_content::<T, A>(tid, vec);
        //@ open_full_borrow_strong_('a, original);
        //@ open vec::Vec_full_borrow_content::<T, A>(tid, vec)();
        //@ assert *vec |-> ?before;
        //@ vec::into_raw_buffer(tid, before);
        //@ let receiver = precreate_ref(vec);
        //@ init_ref_readonly(receiver, 1/2);
        //@ open_points_to(receiver);
        let old_len = vec.len();
        //@ close_points_to(receiver, 1/2);
        //@ end_ref_readonly(receiver);
        let Range { start, end } = unsafe { bounded_extract_range__VeriFast_wrapper(range, old_len)/*@~unwind {
            assert raw_vec::RawVec(tid, before.buf, ?id, ?p, ?cap);
            assert foreach(?values, own::<T>(tid));
            vec::from_raw_buffer(tid, before, id, p, cap, values);
            open_points_to(vec);
            close_points_to(&(*vec).buf);
            close vec::Vec_full_borrow_content::<T, A>(tid, vec)();
            produce_lem_ptr_chunk restore_full_borrow_(True, original, original)() {} {
                close_full_borrow_strong_();
            }
        } @*/ };

        // Guard against the vec getting leaked (leak amplification)
        // SAFETY: Setting length to 0 is always okay.
        //@ assert raw_vec::RawVec(tid, before.buf, ?id, ?p, ?cap);
        //@ assert foreach(?items, own::<T>(tid));
        //@ array_at_lft__split(p, old_len);
        //@ vec::read_initialized_prefix(id.lft, p, old_len, items);
        //@ vec::split_owned_segment(id.lft, tid, p, old_len, start, items);
        //@ assert array_at_lft(id.lft, p + start, old_len - start, _);
        //@ close array_at_lft_::<T>(id.lft, p + start, 0, []);
        //@ open raw_vec::RawVec(tid, before.buf, id, p, cap);
        //@ open raw_vec::RawVecInner(tid, before.buf.inner, _, id, _, cap);
        //@ close raw_vec::raw_geometry(before.buf.inner, std::alloc::Layout::new::<T>());
        //@ close vec::initialized_growth::<T>(id.lft, tid, p, old_len, 0, []);
        unsafe {
            vec.set_len(0);
        }
        //@ assert *vec |-> ?empty;
        //@ open vec::initialized_growth::<T>(id.lft, tid, p, old_len, 0, []);
        //@ open raw_vec::raw_geometry(before.buf.inner, std::alloc::Layout::new::<T>());
        //@ close raw_vec::RawVecInner(tid, empty.buf.inner, std::alloc::Layout::new::<T>(), id, p as *u8, cap);
        //@ close raw_vec::RawVec(tid, empty.buf, id, p, cap);
        //@ close extract_segments(tid, empty, start, start, 0, end, old_len);
        //@ let owner = extract_thread::<T, A>(tid);
        //@ produce_type_interp::<T>();
        //@ produce_type_interp::<A>();
        //@ transfer_extract_segments(tid, owner, empty, start, start, 0, end, old_len);
        //@ let phase = create_ghost_cell::<extract_phase>(scanning(start, start, 0, end, old_len));
        //@ close extract_vec::<T, A>(owner, vec, phase)();
        /*@ produce_lem_ptr_chunk restore_full_borrow_(True, extract_vec::<T, A>(owner, vec, phase), original)() {
                restore_forgotten_extract::<T, A>(tid, vec, phase);
            } {
                close_full_borrow_strong_();
            }
        @*/
        let result = ExtractIf { vec, idx: start, del: 0, end, old_len, pred, _thread_traits: core::marker::PhantomData };
        //@ close vec::extract_if::ExtractIf_own::<'a, T, F, A>(tid, result);
        result
    }

    /// Returns a reference to the underlying allocator.
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    #[inline]
    pub fn allocator(&self) -> &A {
        self.vec.allocator()
    }
}

#[stable(feature = "extract_if", since = "1.87.0")]
impl<'a, T, F, A: Allocator> Iterator for ExtractIf<'a, T, F, A>
where
    F: FnMut(&mut T) -> bool,
{
    type Item = T;

    fn next<'s>(&'s mut self) -> Option<T>
    /*@
    req thread_token(currentThread) &*& [?q]lifetime_token('a) &*& *self |-> ?entry &*&
        vec::extract_if::ExtractIf_own::<'a, T, F, A>(currentThread, entry);
    @*/
    /*@
    ens thread_token(currentThread) &*& exists(false) &*& [q]lifetime_token('a) &*& *self |-> ?exit &*&
        vec::extract_if::ExtractIf_own::<'a, T, F, A>(currentThread, exit) &*&
        <std::option::Option<T>>.own(currentThread, result) &*&
        exit.del == entry.del + (if result == std::option::Option::None { 0 } else { 1 });
    @*/
    /*@
    on_unwind_ens thread_token(currentThread) &*& exists(true) &*& *self |-> ?exit &*&
        <F>.own(currentThread, exit.`pred`) &*&
        extract_callback::<T, A>('a, q, currentThread, exit.vec, exit.idx, exit.del, exit.end, exit.old_len,
            _, _, _, _, _, ?epoch, ?storage, ?credit) &*&
        [credit / 2]lifetime_token(lifetime_intersection(epoch, storage)) &*&
        [credit / 2]lifetime_token(lifetime_intersection(epoch, storage));
    @*/
    /*@
    safety_proof {
        let content = vec::extract_if::ExtractIf_full_borrow_content::<'a, T, F, A>(_t, self);
        assert [?receiver]lifetime_token('s);
        open_full_borrow(receiver, 's, content);
        open vec::extract_if::ExtractIf_full_borrow_content::<'a, T, F, A>(_t, self)();
        assert [?vector_credit]lifetime_token('a);
        call();
        open exists(?interrupted);
        if interrupted {
            restore_interrupted_extract::<'a, T, F, A>(_t, vector_credit, *self);
        }
        close vec::extract_if::ExtractIf_full_borrow_content::<'a, T, F, A>(_t, self)();
        close_full_borrow(content);
        leak full_borrow('s, content);
    }
    @*/
    {
        //@ open_points_to(self);
        while self.idx < self.end {
            /*@
            inv thread_token(currentThread) &*& lifetime_token(func_lft) &*& [q]lifetime_token('a) &*&
                struct_ExtractIf_padding(self) &*& (*self).vec |-> ?vector &*&
                (*self).idx |-> ?idx &*& (*self).end |-> ?end &*& (*self).del |-> ?del &*&
                (*self).old_len |-> ?old_len &*& (*self).`pred` |-> ?filter &*& idx < end &*& del == entry.del &*&
                vec::extract_if::ExtractIf_own::<'a, T, F, A>(currentThread,
                    vec::extract_if::ExtractIf::<'a, T, F, A> {
                        vec: vector, idx: idx, end: end, del: del, old_len: old_len, `pred`: filter
                    });
            @*/
            //@ let r = vec::extract_if::ExtractIf::<'a, T, F, A> { vec: vector, idx: idx, end: end, del: del, old_len: old_len, `pred`: filter };
            //@ open vec::extract_if::ExtractIf_own::<'a, T, F, A>(currentThread, r);
            //@ assert [1/2]ghost_cell(?phase, scanning(?start, idx, del, end, old_len));
            //@ let owner = extract_thread::<T, A>(currentThread);
            //@ let contents = extract_vec::<T, A>(owner, vector, phase);
            //@ open_full_borrow(q / 2, 'a, contents);
            //@ open extract_vec::<T, A>(owner, vector, phase)();
            //@ assert *vector |-> ?empty;
            //@ transfer_extract_segments(owner, currentThread, empty, start, idx, del, end, old_len);
            //@ open extract_segments(currentThread, empty, start, idx, del, end, old_len);
            //@ assert raw_vec::RawVec(currentThread, empty.buf, ?id, ?base, ?cap);
            //@ raw_vec::RawVec_inv2::<T, A>();
            //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
            //@ size_align::<T>();
            //@ std::alloc::Layout_repeat_some_size_aligned(std::alloc::Layout::new::<T>(), cap);
            //@ assert array_at_lft(id.lft, base, idx - del, ?kept);
            //@ assert array_at_lft(id.lft, base + idx, old_len - idx, ?unchecked);
            //@ let slot = base + idx;
            //@ vec::open_owned_head(id.lft, currentThread, slot, old_len - idx, unchecked);
            //@ mul_mono_l(idx, cap, std::mem::size_of::<T>());
            let i = self.idx;
            // SAFETY:
            //  We know that `i < self.end` from the if guard and that `self.end <= self.old_len` from
            //  the validity of `Self`. Therefore `i` points to an element within `vec`.
            //
            //  Additionally, the i-th element is valid because each element is visited at most once
            //  and it is the first time we access vec[i].
            //
            //  Note: we can't use `vec.get_unchecked_mut(i)` here since the precondition for that
            //  function is that i < vec.len(), but we've set vec's length to zero.
            //@ let tid = currentThread;
            //@ let epoch = begin_lifetime();
            //@ let callback_lft = lifetime_intersection(epoch, id.lft);
            //@ lifetime_intersection_symm(epoch, id.lft);
            //@ lifetime_inclusion_intersection(id.lft, epoch);
            //@ lifetime_inclusion_trans('a, lft_of_type::<A>(), id.lft);
            //@ let credit = lifetime_token_trade('a, q / 2, id.lft);
            //@ lifetime_token_inv(id.lft);
            //@ if credit < 1 { close [1 - credit]extract_epoch(epoch); }
            //@ close_lifetime_intersection_token(credit, epoch, id.lft);
            //@ let borrowed_slot = full_borrow_content_at_lft::<T>(id.lft, tid, slot);
            //@ close full_borrow_content_at_lft::<T>(id.lft, tid, slot)();
            //@ borrow(callback_lft, borrowed_slot);
            //@ full_borrow_at_lft_to_full_borrow(callback_lft, id.lft, tid, slot);
            let cur = unsafe { &mut *self.vec.as_mut_ptr().add(i) };
            let drained;
            {
                //@ let_lft 'callback = callback_lft;
                //@ close_ref_mut_own::<'callback, T>(tid, cur);
                //@ merge_fractions ghost_cell(phase, _);
                //@ close extract_callback::<T, A>('a, q, tid, vector, idx, del, end, old_len, empty, phase, start, cap, kept, epoch, id.lft, credit);
                //@ close exists(true);
                drained = unsafe { call_extract_pred__VeriFast_wrapper/*@::<'callback, T, F, 's>@*/(&mut self.pred, cur) };
            }
            //@ open exists(true);
            //@ open extract_callback::<T, A>('a, q, tid, vector, idx, del, end, old_len, empty, phase, start, cap, kept, epoch, id.lft, credit);
            //@ end_extract_callback(tid, id.lft, slot, epoch, credit);
            //@ assert points_to_at_lft(id.lft, slot, ?value);
            //@ leak bool_own(tid, drained);
            // Update the index *after* the predicate is called. If the index
            // is updated prior and the predicate panics, the element at this
            // index would be leaked.
            self.idx += 1;
            if drained {
                self.del += 1;
                // SAFETY: We never touch this element again after returning it.
                //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
                //@ let loan = lifetime_token_trade(func_lft, 1/2, id.lft);
                //@ open_points_to_at_lft(slot, loan);
                let item = unsafe { ptr::read(cur) };
                //@ close_points_to_at_lft(slot);
                //@ lifetime_token_trade_back(loan, id.lft);
                //@ assert array_at_lft_(id.lft, base + (idx - del), del, ?holes);
                //@ open points_to_at_lft(id.lft, slot, value);
                //@ close array_at_lft_::<T>(id.lft, slot + 1, 0, []);
                //@ close array_at_lft_(id.lft, slot, 1, [some(value)]);
                //@ vec::join_spare_segments(id.lft, base + (idx - del), del, 1, holes, [some(value)]);
                //@ ghost_cell_mutate(phase, scanning(start, idx + 1, del + 1, end, old_len));
                //@ close extract_segments(tid, empty, start, idx + 1, del + 1, end, old_len);
                //@ transfer_extract_segments(tid, owner, empty, start, idx + 1, del + 1, end, old_len);
                //@ close extract_vec::<T, A>(owner, vector, phase)();
                //@ close_full_borrow(contents);
                //@ merge_fractions lifetime_token('a);
                //@ close_points_to(self);
                //@ close vec::extract_if::ExtractIf_own::<'a, T, F, A>(tid, *self);
                //@ close <std::option::Option<T>>.own(tid, std::option::Option::Some(item));
                //@ close exists(false);
                return Some(item);
            } else if self.del > 0 {
                // SAFETY: `self.del` > 0, so the hole slot must not overlap with current element.
                // We use copy for move, and never touch this element again.
                unsafe {
                    //@ let first_hole = base + (idx - del);
                    //@ mul_mono_l(idx - del, cap, std::mem::size_of::<T>());
                    //@ close extract_spare(id.lft, base + old_len, cap - old_len);
                    //@ assert array_at_lft_(id.lft, first_hole, del, _);
                    //@ array_at_lft__split(first_hole, 1);
                    //@ close extract_spare(id.lft, first_hole + 1, del - 1);
                    //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
                    //@ let loan = lifetime_token_trade(func_lft, 1/4, id.lft);
                    //@ open_points_to_at_lft(slot, loan);
                    //@ let second_loan = lifetime_token_trade(func_lft, 1/4, id.lft);
                    //@ open_array_at_lft_(first_hole, second_loan);
                    let hole_slot = self.vec.as_mut_ptr().add(i - self.del);
                    //@ vec::aligned_element_offset(base, idx);
                    //@ vec::aligned_element_offset(base, idx - del);
                    /*@ if std::mem::size_of::<T>() != 0 {
                        if idx > 0 { mul_mono_l(1, idx, std::mem::size_of::<T>()); }
                        if idx - del > 0 { mul_mono_l(1, idx - del, std::mem::size_of::<T>()); }
                    } @*/
                    //@ close array::<T>(slot + 1, 0, []);
                    //@ close array(cur, 1, [value]);
                    ptr::copy_nonoverlapping(cur, hole_slot, 1);
                    //@ open array(cur, 1, [value]);
                    //@ open array::<T>(slot + 1, 0, []);
                    //@ close_array_at_lft(first_hole);
                    //@ lifetime_token_trade_back(second_loan, id.lft);
                    //@ open array_at_lft(id.lft, first_hole, 1, [value]);
                    //@ open array_at_lft::<T>(id.lft, first_hole + 1, 0, []);
                    //@ keep_extracted_slot(tid, id.lft, base, kept, value);
                    //@ close_points_to_at_lft(slot);
                    //@ lifetime_token_trade_back(loan, id.lft);
                    //@ open points_to_at_lft(id.lft, slot, value);
                    //@ close array_at_lft_::<T>(id.lft, slot + 1, 0, []);
                    //@ close array_at_lft_(id.lft, slot, 1, [some(value)]);
                    //@ open extract_spare(id.lft, first_hole + 1, del - 1);
                    //@ assert array_at_lft_(id.lft, first_hole + 1, del - 1, ?holes);
                    //@ vec::join_spare_segments(id.lft, first_hole + 1, del - 1, 1, holes, [some(value)]);
                    //@ open extract_spare(id.lft, base + old_len, cap - old_len);
                }
            }
            /*@ if del == 0 {
                keep_extracted_slot(tid, id.lft, base, kept, value);
                open array_at_lft_::<T>(id.lft, slot, 0, _);
                close array_at_lft_::<T>(id.lft, slot + 1, 0, []);
            } @*/
            //@ ghost_cell_mutate(phase, scanning(start, idx + 1, del, end, old_len));
            //@ close extract_segments(tid, empty, start, idx + 1, del, end, old_len);
            //@ transfer_extract_segments(tid, owner, empty, start, idx + 1, del, end, old_len);
            //@ close extract_vec::<T, A>(owner, vector, phase)();
            //@ close_full_borrow(contents);
            //@ merge_fractions lifetime_token('a);
            //@ close_points_to(self);
            //@ close vec::extract_if::ExtractIf_own::<'a, T, F, A>(tid, *self);
            //@ open_points_to(self);
        }
        //@ close_points_to(self);
        //@ close <std::option::Option<T>>.own(currentThread, std::option::Option::None);
        //@ close exists(false);
        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (0, Some(self.end - self.idx))
    }
}

#[stable(feature = "extract_if", since = "1.87.0")]
impl<'a, T, F, A: Allocator> Drop for ExtractIf<'a, T, F, A> {
    fn drop(&mut self)
    /*@
    req thread_token(currentThread) &*& [?q]lifetime_token('a) &*& *self |-> ?extractor &*&
        vec::extract_if::ExtractIf_own::<'a, T, F, A>(currentThread, extractor);
    @*/
    /*@
    ens thread_token(currentThread) &*& [q]lifetime_token('a) &*& *self |-> extractor &*&
        <F>.own(currentThread, extractor.`pred`) &*&
        full_borrow('a, vec::Vec_full_borrow_content::<T, A>(currentThread, extractor.vec));
    @*/
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open vec::extract_if::ExtractIf_full_borrow_content::<'a, T, F, A>(_t, self)();
        call();
        open_points_to(self);
        close usize_own(_t, (*self).idx);
        close usize_own(_t, (*self).end);
        close usize_own(_t, (*self).del);
        close usize_own(_t, (*self).old_len);
    }
    @*/
    {
        //@ let tid = currentThread;
        //@ let owner = extract_thread::<T, A>(tid);
        //@ open vec::extract_if::ExtractIf_own::<'a, T, F, A>(tid, extractor);
        //@ assert [1/2]ghost_cell(?phase, scanning(?start, extractor.idx, extractor.del, extractor.end, extractor.old_len));
        //@ let contents = extract_vec::<T, A>(owner, extractor.vec, phase);
        //@ open_full_borrow_strong_('a, contents);
        //@ open extract_vec::<T, A>(owner, extractor.vec, phase)();
        //@ assert *extractor.vec |-> ?empty;
        //@ transfer_extract_segments(owner, tid, empty, start, extractor.idx, extractor.del, extractor.end, extractor.old_len);
        //@ open extract_segments(tid, empty, start, extractor.idx, extractor.del, extractor.end, extractor.old_len);
        //@ assert raw_vec::RawVec(tid, empty.buf, ?id, ?base, ?cap);
        //@ raw_vec::RawVec_inv2::<T, A>();
        //@ let kept = extractor.idx - extractor.del;
        //@ let tail = extractor.old_len - extractor.idx;
        //@ let len = kept + tail;
        //@ assert array_at_lft(id.lft, base, kept, ?retained);
        //@ assert array_at_lft(id.lft, base + extractor.idx, tail, ?unchecked);
        //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
        //@ size_align::<T>();
        //@ std::alloc::Layout_repeat_some_size_aligned(std::alloc::Layout::new::<T>(), cap);
        //@ open_points_to(self);
        if self.del > 0 {
            // SAFETY: Trailing unchecked items must be valid since we never touch them.
            unsafe {
                //@ let receiver = precreate_ref(extractor.vec);
                //@ init_ref_readonly(receiver, 1/2);
                //@ close exists(true);
                //@ mul_mono_l(extractor.idx, cap, std::mem::size_of::<T>());
                let source = self.vec.as_ptr().add(self.idx);
                //@ end_ref_readonly(receiver);
                //@ mul_mono_l(kept, cap, std::mem::size_of::<T>());
                let destination = self.vec.as_mut_ptr().add(self.idx - self.del);
                //@ std::ptr::NonNull_Sized_as_ptr(empty.buf.inner.ptr);
                //@ let elem_size = std::mem::size_of::<T>();
                //@ assert 0 < base as usize;
                //@ mul_mono_l(0, extractor.idx, elem_size);
                //@ mul_mono_l(0, kept, elem_size);
                //@ assert source as usize == base as usize + extractor.idx * elem_size;
                //@ assert destination as usize == base as usize + kept * elem_size;
                //@ assert source != 0;
                //@ assert destination != 0;
                //@ close exists(id);
                //@ close exists(extractor.del);
                super::shift_left__VeriFast_wrapper::<T, A>(source, destination, self.old_len - self.idx);
            }
        }
        /*@ if extractor.del == 0 {
                open array_at_lft_::<T>(id.lft, base + kept, 0, _);
                close array_at_lft_::<T>(id.lft, base + len, 0, []);
        } @*/
        //@ assert array_at_lft_(id.lft, base + len, extractor.del, ?released);
        //@ assert array_at_lft_(id.lft, base + extractor.old_len, cap - extractor.old_len, ?spare);
        //@ vec::join_spare_segments(id.lft, base + len, extractor.del, cap - extractor.old_len, released, spare);
        //@ vec::join_initialized_segments(id.lft, base, kept, tail, retained, unchecked);
        //@ foreach_append(retained, unchecked);
        //@ let values = append(retained, unchecked);
        //@ open raw_vec::RawVec(tid, empty.buf, id, base, cap);
        //@ open raw_vec::RawVecInner(tid, empty.buf.inner, _, id, _, cap);
        //@ close raw_vec::raw_geometry(empty.buf.inner, std::alloc::Layout::new::<T>());
        /*@ if len == 0 {
            open array_at_lft(id.lft, base, 0, values);
            close array_at_lft::<T>(id.lft, base, 0, []);
        } @*/
        //@ close vec::initialized_growth(id.lft, tid, base, 0, len, values);
        // SAFETY: After filling holes, all items are in contiguous memory.
        unsafe {
            self.vec.set_len(self.old_len - self.del);
        }
        //@ close_points_to(self);
        //@ assert *extractor.vec |-> ?v;
        //@ open vec::initialized_growth(id.lft, tid, base, 0, len, values);
        //@ open raw_vec::raw_geometry(empty.buf.inner, std::alloc::Layout::new::<T>());
        //@ close raw_vec::RawVecInner(tid, v.buf.inner, std::alloc::Layout::new::<T>(), id, base as *u8, cap);
        //@ close raw_vec::RawVec(tid, v.buf, id, base, cap);
        //@ array_at_lft_to_array_at_lft_(base);
        //@ assert array_at_lft_(id.lft, base + len, cap - len, ?rest);
        //@ vec::join_spare_segments(id.lft, base, len, cap - len, map(some, values), rest);
        //@ take_append_l(len, map(some, values), rest);
        //@ vec::from_raw_buffer(tid, v, id, base, cap, values);
        //@ ghost_cell_mutate(phase, restored);
        //@ let restored_content = vec::Vec_full_borrow_content::<T, A>(tid, extractor.vec);
        //@ open_points_to(extractor.vec);
        //@ close_points_to(&(*extractor.vec).buf);
        //@ close vec::Vec_full_borrow_content::<T, A>(tid, extractor.vec)();
        /*@ {
            pred Restore() = [1/2]ghost_cell(phase, restored) &*& type_interp::<T>() &*& type_interp::<A>();
            close Restore();
            produce_lem_ptr_chunk restore_full_borrow_(Restore, restored_content, contents)() {
                open Restore();
                open vec::Vec_full_borrow_content::<T, A>(tid, extractor.vec)();
                open_points_to(&(*extractor.vec).buf);
                close_points_to(extractor.vec);
                assert *extractor.vec |-> ?after;
                if owner != tid { vec::send_vec_parts(tid, owner, after); }
                open_points_to(extractor.vec);
                close_points_to(&(*extractor.vec).buf);
                close vec::Vec_full_borrow_content::<T, A>(owner, extractor.vec)();
                close extract_vec::<T, A>(owner, extractor.vec, phase)();
            } {
                close_full_borrow_strong_();
            }
        } @*/
        //@ leak [1/2]ghost_cell(phase, restored);
    }
}

#[stable(feature = "extract_if", since = "1.87.0")]
impl<T, F, A> fmt::Debug for ExtractIf<'_, T, F, A>
where
    T: fmt::Debug,
    A: Allocator,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // We have to use pointer arithmetics here,
        // because the length of `self.vec` is temporarily set to 0.
        let start = self.vec.as_ptr();

        // SAFETY: we always keep first `self.idx - self.del` elements valid.
        let retained = unsafe { slice::from_raw_parts(start, self.idx - self.del) };

        let valid_tail =
            // SAFETY: we have not yet touched elements starting at `self.idx`.
            unsafe { slice::from_raw_parts(start.add(self.idx), self.old_len - self.idx) };

        let (remainder, skipped_tail) =
            // SAFETY: `end - idx <= old_len - idx`, because `end <= old_len`.
            // Also `idx <= end` by invariant.
            unsafe { valid_tail.split_at_unchecked(self.end - self.idx) };

        f.debug_struct("ExtractIf")
            .field("retained", &retained)
            .field("remainder", &remainder)
            .field("skipped_tail", &skipped_tail)
            .finish_non_exhaustive()
    }
}
