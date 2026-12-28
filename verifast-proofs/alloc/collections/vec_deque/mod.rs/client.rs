// Included in the staged Drain module so the client can use its private helpers.

unsafe fn push_replace_pop<T, A: Allocator>(
    deque: &mut VecDeque<T, A>,
    front: T,
    back: T,
    replacement: T,
) -> (Option<T>, Option<T>)
//@ req thread_token(currentThread) &*& *deque |-> ?before &*& <collections::vec_deque::VecDeque<T, A>>.own(currentThread, before) &*& <T>.own(currentThread, front) &*& <T>.own(currentThread, back) &*& <T>.own(currentThread, replacement);
//@ ens thread_token(currentThread) &*& *deque |-> ?after &*& <collections::vec_deque::VecDeque<T, A>>.own(currentThread, after) &*& <((std::option::Option<T>), (std::option::Option<T>))>.own(currentThread, result);
//@ on_unwind_ens false;
{
    deque.push_back(back);
    deque.push_front(front);

    //@ let k = begin_lifetime();
    //@ close_full_borrow_content::<collections::vec_deque::VecDeque<T, A>>(currentThread, deque);
    //@ borrow(k, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(currentThread, deque));
    {
        //@ let_lft 'loan = k;
        //@ close exists::<option<collections::vec_deque::VecDeque<T, A>>>(none);
        let item = deque.get_mut/*@::<T, A, 'loan>@*/(0);
        match item {
            Some(slot) => {
                //@ assert [?q]lifetime_token(k);
                //@ open_full_borrow(q, k, <T>.full_borrow_content(currentThread, slot));
                //@ open_full_borrow_content::<T>(currentThread, slot);
                *slot = replacement;
                //@ close_full_borrow_content::<T>(currentThread, slot);
                //@ close_full_borrow(<T>.full_borrow_content(currentThread, slot));
                //@ leak full_borrow(k, <T>.full_borrow_content(currentThread, slot));
            }
            None => drop(replacement),
        }
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(currentThread, deque));
    //@ open_full_borrow_content::<collections::vec_deque::VecDeque<T, A>>(currentThread, deque);

    let popped_front = deque.pop_front();
    let popped_back = deque.pop_back();
    //@ std::ops::close_tuple_2_own(currentThread, std_tuple_2_::<std::option::Option<T>, std::option::Option<T>> {0: popped_front, 1: popped_back});
    (popped_front, popped_back)
}

unsafe fn reserve_and_rotate<T, A: Allocator>(deque: &mut VecDeque<T, A>, extra: usize)
//@ req thread_token(currentThread) &*& *deque |-> ?before &*& <collections::vec_deque::VecDeque<T, A>>.own(currentThread, before);
//@ ens thread_token(currentThread) &*& *deque |-> ?after &*& <collections::vec_deque::VecDeque<T, A>>.own(currentThread, after);
//@ on_unwind_ens false;
{
    deque.reserve(extra);
    deque.reserve_exact(extra);
    let reserve = deque.try_reserve(extra);
    match reserve {
        Ok(()) => { /*@ assert *deque |-> ?d &*& d.len + extra <= deque_cap(d); @*/ }
        Err(error) => drop(error),
    }
    let exact = deque.try_reserve_exact(extra);
    match exact {
        Ok(()) => { /*@ assert *deque |-> ?exact_result &*& exact_result.len + extra <= deque_cap(exact_result); @*/ }
        Err(error) => drop(error),
    }
    //@ assert *deque |-> ?reserved &*& reserved.len == before.len;

    //@ let k = begin_lifetime();
    //@ close_full_borrow_content::<collections::vec_deque::VecDeque<T, A>>(currentThread, deque);
    //@ borrow(k, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(currentThread, deque));
    let rotation;
    {
        //@ let_lft 'loan = k;
        let slice = deque.make_contiguous/*@::<T, A, 'loan>@*/();
        rotation = if slice.len() > 1 { 1 } else { 0 };
        //@ leak full_borrow(k, <[T]>.full_borrow_content(currentThread, slice));
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(currentThread, deque));
    //@ open_full_borrow_content::<collections::vec_deque::VecDeque<T, A>>(currentThread, deque);

    //@ assert *deque |-> ?contiguous;
    deque.rotate_left(rotation);
    deque.rotate_right(rotation);
    //@ assert *deque |-> ?rotated &*& rotated.len == contiguous.len;
}

unsafe fn split_filter_trim<T, A: Allocator + Clone, F: FnMut(&mut T) -> bool>(
    deque: &mut VecDeque<T, A>,
    at: usize,
    keep: F,
)
//@ req thread_token(currentThread) &*& *deque |-> ?before &*& <collections::vec_deque::VecDeque<T, A>>.own(currentThread, before) &*& at <= before.len &*& <F>.own(currentThread, keep);
//@ ens thread_token(currentThread) &*& *deque |-> ?after &*& <collections::vec_deque::VecDeque<T, A>>.own(currentThread, after) &*& after.len <= at;
//@ on_unwind_ens false;
{
    let mut tail = deque.split_off(at);
    //@ close_points_to(&tail);
    //@ assert *deque |-> ?prefix &*& prefix.len == at;
    deque.append(&mut tail);
    //@ assert *deque |-> ?joined &*& joined.len == before.len;
    //@ assert tail |-> ?empty &*& empty.len == 0;
    //@ open_points_to(&tail);
    drop(tail);
    deque.retain_mut(keep);
    deque.truncate(at);
    deque.shrink_to(at);
}

unsafe fn wrapped_views(deque: &mut VecDeque<u8>) -> (usize, usize)
//@ req thread_token(currentThread) &*& *deque |-> ?before &*& <collections::vec_deque::VecDeque<u8, alloc::Global>>.own(currentThread, before) &*& deque_cap(before) - before.head.0 < before.len;
//@ ens thread_token(currentThread) &*& *deque |-> ?after &*& <collections::vec_deque::VecDeque<u8, alloc::Global>>.own(currentThread, after) &*& result.0 > 0 &*& result.1 > 0 &*& result.0 + result.1 == before.len;
//@ on_unwind_ens false;
{
    //@ open <collections::vec_deque::VecDeque<u8, alloc::Global>>.own(currentThread, before);
    //@ open buf_mem(currentThread, before.buf, ?id, ?p, ?cap, ?bytes);
    //@ deque_raw_geometry::<u8, alloc::Global>();
    //@ close buf_mem(currentThread, before.buf, id, p, cap, bytes);
    //@ close <collections::vec_deque::VecDeque<u8, alloc::Global>>.own(currentThread, before);
    //@ let view = precreate_ref(deque);
    //@ init_ref_readonly(view, 1/2);
    let (front, back) = deque.as_slices();
    //@ end_ref_readonly(view);
    let first = front.len();
    let second = back.len();

    //@ let k = begin_lifetime();
    //@ close_full_borrow_content::<collections::vec_deque::VecDeque<u8, alloc::Global>>(currentThread, deque);
    //@ borrow(k, <collections::vec_deque::VecDeque<u8, alloc::Global>>.full_borrow_content(currentThread, deque));
    {
        //@ let_lft 'a = k;
        //@ produce_type_interp::<collections::vec_deque::VecDeque<u8, alloc::Global>>();
        //@ share_full_borrow::<collections::vec_deque::VecDeque<u8, alloc::Global>>(k, currentThread, deque);
        //@ let shared = precreate_ref(deque);
        //@ init_ref_share(k, currentThread, shared);
        //@ let initialized = open_frac_borrow(k, ref_initialized_(shared), 1/2);
        //@ open [initialized]ref_initialized_::<collections::vec_deque::VecDeque<u8, alloc::Global>>(shared)();
        let borrowed = &*deque;
        //@ close [initialized]ref_initialized_::<collections::vec_deque::VecDeque<u8, alloc::Global>>(shared)();
        //@ close_frac_borrow(initialized, ref_initialized_(shared));
        //@ merge_fractions lifetime_token(k);
        unsafe { shared_range/*@::<'a>@*/(borrowed) };
        //@ leak type_interp::<collections::vec_deque::VecDeque<u8, alloc::Global>>();
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, <collections::vec_deque::VecDeque<u8, alloc::Global>>.full_borrow_content(currentThread, deque));
    //@ open_full_borrow_content::<collections::vec_deque::VecDeque<u8, alloc::Global>>(currentThread, deque);

    //@ let k_mut = begin_lifetime();
    //@ close_full_borrow_content::<collections::vec_deque::VecDeque<u8, alloc::Global>>(currentThread, deque);
    //@ borrow(k_mut, <collections::vec_deque::VecDeque<u8, alloc::Global>>.full_borrow_content(currentThread, deque));
    {
        //@ let_lft 'a = k_mut;
        unsafe { mutable_slices/*@::<'a>@*/(deque) };
    }
    //@ end_lifetime(k_mut);
    //@ borrow_end(k_mut, <collections::vec_deque::VecDeque<u8, alloc::Global>>.full_borrow_content(currentThread, deque));
    //@ open_full_borrow_content::<collections::vec_deque::VecDeque<u8, alloc::Global>>(currentThread, deque);

    //@ let k_range = begin_lifetime();
    //@ close_full_borrow_content::<collections::vec_deque::VecDeque<u8, alloc::Global>>(currentThread, deque);
    //@ borrow(k_range, <collections::vec_deque::VecDeque<u8, alloc::Global>>.full_borrow_content(currentThread, deque));
    {
        //@ let_lft 'a = k_range;
        unsafe { mutable_range/*@::<'a>@*/(deque) };
    }
    //@ end_lifetime(k_range);
    //@ borrow_end(k_range, <collections::vec_deque::VecDeque<u8, alloc::Global>>.full_borrow_content(currentThread, deque));
    //@ open_full_borrow_content::<collections::vec_deque::VecDeque<u8, alloc::Global>>(currentThread, deque);
    (first, second)
}

unsafe fn mutable_slices<'a>(deque: &'a mut VecDeque<u8>)
/*@
req thread_token(currentThread) &*& [?q]lifetime_token('a) &*&
    full_borrow('a, <collections::vec_deque::VecDeque<u8, alloc::Global>>.full_borrow_content(currentThread, deque));
@*/
//@ ens thread_token(currentThread) &*& [q]lifetime_token('a);
//@ on_unwind_ens false;
{
    //@ close exists(false);
    let slices = deque.as_mut_slices/*@::<u8, alloc::Global, 'a>@*/();
    drop/*@::<(&'a mut [u8], &'a mut [u8])>@*/(slices);
}

unsafe fn mutable_range<'a>(deque: &'a mut VecDeque<u8>)
/*@
req thread_token(currentThread) &*& [?q]lifetime_token('a) &*&
    full_borrow('a, <collections::vec_deque::VecDeque<u8, alloc::Global>>.full_borrow_content(currentThread, deque));
@*/
//@ ens thread_token(currentThread) &*& [q]lifetime_token('a);
//@ on_unwind_ens false;
{
    //@ close <std::ops::RangeFull>.own(currentThread, std::ops::RangeFull {});
    let iter = deque.range_mut/*@::<u8, alloc::Global, std::ops::RangeFull, 'a>@*/(..);
    drop(iter);
}

unsafe fn shared_range<'a>(deque: &'a VecDeque<u8>)
/*@
req thread_token(currentThread) &*& [?q]lifetime_token('a) &*&
    [_]collections::vec_deque::VecDeque_share::<u8, alloc::Global>('a, currentThread, deque);
@*/
//@ ens thread_token(currentThread) &*& [q]lifetime_token('a);
//@ on_unwind_ens false;
{
    //@ let range_view = precreate_ref(deque);
    //@ produce_type_interp::<collections::vec_deque::VecDeque<u8, alloc::Global>>();
    //@ init_ref_share('a, currentThread, range_view);
    //@ let initialized = open_frac_borrow('a, ref_initialized_(range_view), q/2);
    //@ open [initialized]ref_initialized_::<collections::vec_deque::VecDeque<u8, alloc::Global>>(range_view)();
    //@ close <std::ops::RangeFull>.own(currentThread, std::ops::RangeFull {});
    let iter = unsafe { (&*(deque as *const VecDeque<u8>)).range/*@::<u8, alloc::Global, std::ops::RangeFull, 'a>@*/(..) };
    drop(iter);
    //@ close [initialized]ref_initialized_::<collections::vec_deque::VecDeque<u8, alloc::Global>>(range_view)();
    //@ close_frac_borrow(initialized, ref_initialized_(range_view));
    //@ leak type_interp::<collections::vec_deque::VecDeque<u8, alloc::Global>>();
}

// The caller lends the header and a read-only borrow of its first live byte.
// as_slices identifies that byte in the returned shared view.
unsafe fn shared_byte<'a>(deque: &'a VecDeque<u8>) -> u8
/*@
req thread_token(currentThread) &*& [?q]lifetime_token('a) &*& [?f](*deque |-> ?d) &*&
    in_ring(d.head.0, deque_cap(d)) == true &*& 0 < d.len &*& d.len <= deque_cap(d) &*&
    deque_cap(d) <= usize::MAX &*& pointer_within_limits(deque_base(d)) == true &*&
    pointer_within_limits(deque_base(d) + deque_cap(d)) == true &*&
    [_]frac_borrow('a, u8_full_borrow_content(currentThread, deque_base(d) + d.head.0));
@*/
//@ ens thread_token(currentThread) &*& [q]lifetime_token('a) &*& [f](*deque |-> d);
//@ on_unwind_ens false;
{
    //@ let view = precreate_ref(deque);
    //@ init_ref_readonly(view, 1/2);
    let (front, _) = unsafe { (&*(deque as *const VecDeque<u8>)).as_slices() };
    //@ end_ref_readonly(view);
    let data = front as *const [u8] as *const u8;
    //@ let byte_fraction = open_frac_borrow('a, u8_full_borrow_content(currentThread, data), q);
    //@ open [byte_fraction]u8_full_borrow_content(currentThread, data)();
    let read = unsafe { *data };
    //@ close [byte_fraction]u8_full_borrow_content(currentThread, data)();
    //@ close_frac_borrow(byte_fraction, u8_full_borrow_content(currentThread, data));
    read
}

unsafe fn drain_ends<'a, T, A: Allocator>(deque: &'a mut VecDeque<T, A>) -> (Option<T>, Option<T>)
/*@
req thread_token(currentThread) &*& [?q]lifetime_token('a) &*&
    full_borrow('a, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(currentThread, deque));
@*/
//@ ens thread_token(currentThread) &*& [q]lifetime_token('a) &*& <(std::option::Option<T>, std::option::Option<T>)>.own(currentThread, result);
//@ on_unwind_ens false;
{
    let first;
    let last;
    {
        //@ close <std::ops::RangeFull>.own(currentThread, std::ops::RangeFull {});
        let mut drain = deque.drain/*@::<T, A, std::ops::RangeFull, 'a>@*/(..);
        //@ close_points_to(&drain);
        first = drain.next/*@::<'a, T, A, 'a>@*/();
        last = drain.next_back/*@::<'a, T, A, 'a>@*/();

        //@ let view = precreate_ref(&drain);
        //@ init_ref_readonly(view, 1/2);
        let (remaining, upper) = drain.size_hint/*@::<'a, T, A, 'a>@*/();
        //@ end_ref_readonly(view);
        //@ assert upper == std::option::Option::Some(remaining);
        if remaining != 0 {
            let (front, back) = unsafe { remaining_view/*@::<T, A, 'a, 'a>@*/(&mut drain) };
            //@ assert front + back == remaining;
        }
        //@ open_points_to(&drain);
        drop/*@::<collections::vec_deque::drain::Drain<'a, T, A>>@*/(drain);
    }
    //@ std::ops::close_tuple_2_own(currentThread, std_tuple_2_::<std::option::Option<T>, std::option::Option<T>> {0: first, 1: last});
    (first, last)
}

// Consume the disjoint drain and guard slices, then publish the compacted tail.
unsafe fn finish_drop<'a, T, A: Allocator>(
    drained: *mut [T],
    front: *mut [T],
    back: &'a mut [T],
    source: &mut VecDeque<T, A>,
    removed: usize,
    prefix: usize,
    tail: usize,
    len: usize,
)
/*@
req thread_token(currentThread) &*& *drained |-> ?drain_values &*& <[T]>.own(currentThread, drain_values) &*&
    *front |-> ?front_values &*& <[T]>.own(currentThread, front_values) &*&
    full_borrow('a, <[T]>.full_borrow_content(dropper_thread::<T>(currentThread), back)) &*&
    *source |-> ?d &*& buf_mem(currentThread, d.buf, ?id, ?p, ?cap, ?bytes) &*&
    std::mem::size_of::<T>() > 0 &*& in_ring(d.head.0, cap) == true &*& cap <= isize::MAX &*&
    0 <= prefix &*& 0 <= removed &*& 0 <= tail &*& prefix + removed + tail <= cap &*&
    len == prefix + tail &*& live_slots::<T>(currentThread, cap,
        if len == 0 { 0 } else if prefix < tail { wrap_once(d.head.0 + removed, cap) } else { d.head.0 },
        len, bytes, _);
@*/
/*@
ens thread_token(currentThread) &*& *drained |-> _ &*& *front |-> _ &*&
    *source |-> ?after &*& <collections::vec_deque::VecDeque<T, A>>.own(currentThread, after) &*& after.len == len;
@*/
//@ on_unwind_ens false;
{
    unsafe {
        drain_drop_slice__VeriFast_wrapper(drained);
        crate::collections::vec_deque::drop_with_back_guard__VeriFast_wrapper/*@::<T, 'a>@*/(front, back);
        drain_publish_tail__VeriFast_wrapper(source, removed, prefix, tail, len);
    }
}

unsafe fn remaining_view<'a, T, A: Allocator>(drain: &mut Drain<'a, T, A>) -> (usize, usize)
/*@
req thread_token(currentThread) &*& [?q]lifetime_token('a) &*& *drain |-> ?window &*&
    collections::vec_deque::drain::Drain_own::<'a, T, A>(currentThread, window) &*& window.remaining > 0;
@*/
/*@
ens thread_token(currentThread) &*& [q]lifetime_token('a) &*& *drain |-> window &*&
    collections::vec_deque::drain::Drain_own::<'a, T, A>(currentThread, window) &*& result.0 + result.1 == window.remaining;
@*/
//@ on_unwind_ens false;
{
    //@ assert *drain |-> window;
    //@ open collections::vec_deque::drain::Drain_own::<'a, T, A>(currentThread, window);
    //@ open exists::<collections::vec_deque::VecDeque<T, A>>(?source);
    //@ open exists::<lifetime_t>(?storage);
    //@ open exists::<list<option<T>>>(?slots);
    //@ open drain_contents(currentThread, window.drain_len, window.idx, window.tail_len, window.remaining, source, slots);
    //@ close drain_contents(currentThread, window.drain_len, window.idx, window.tail_len, window.remaining, source, slots);
    //@ let header = mk_points_to::<collections::vec_deque::VecDeque<T, A>>(window.deque.as_ptr(), source);
    //@ open_full_borrow(q/2, 'a, header);
    //@ open mk_points_to::<collections::vec_deque::VecDeque<T, A>>(window.deque.as_ptr(), source)();
    //@ let geometry_view = precreate_ref(drain);
    //@ init_ref_readonly(geometry_view, 1/2);
    let (front, back) = unsafe { drain.as_slices/*@::<'a, T, A, 'a>@*/() };
    //@ end_ref_readonly(geometry_view);
    //@ assert front.len() + back.len() == window.remaining;
    //@ close mk_points_to::<collections::vec_deque::VecDeque<T, A>>(window.deque.as_ptr(), source)();
    //@ close_full_borrow(header);
    //@ close exists::<list<option<T>>>(slots);
    //@ close exists::<lifetime_t>(storage);
    //@ close exists::<collections::vec_deque::VecDeque<T, A>>(source);
    //@ close collections::vec_deque::drain::Drain_own::<'a, T, A>(currentThread, window);
    (front.len(), back.len())
}
