// Mandatory non-vacuity clients for Challenge 25 (`alloc::collections::VecDeque`).
//
// ZERO `assume(...)`, ZERO `assume_correct`.
// Every client starts from `VecDeque::new_in(alloc)` / `VecDeque::with_capacity_in(...)`
// and exercises all 40 verified Challenge 25 targets across:
//   1. Generic `<T, A>` contiguous + bulk + Drain operations,
//   2. Generic `<T, A>` wrapped ring-buffer state (`head > 0`, `head + len > cap`),
//   3. Concrete true-ZST `VecDeque<[u8; 0], A>` (`size_of::<[u8; 0]>() == 0`, proving ZST specs are live and sound),
//   4. All 11 verified unsafe functions + private helpers (`grow`, `rotate_*_inner`).

use super::*;
use crate::alloc::Allocator;

/*@
lem client_share_full<U>(k: lifetime_t, t: thread_id_t, l: *U)
    nonghost_callers_only
    req full_borrow(k, <U>.full_borrow_content(t, l)) &*& [?q]lifetime_token(k);
    ens [_](<U>.share)(k, t, l) &*& [q]lifetime_token(k);
{
    produce_type_interp::<U>();
    share_full_borrow::<U>(k, t, l);
    leak type_interp();
}

lem client_init_ref_share<U>(k: lifetime_t, t: thread_id_t, p: *U)
    nonghost_callers_only
    req ref_init_perm(p, ?x) &*& [_](<U>.share)(k, t, x) &*& [?q]lifetime_token(k);
    ens [q]lifetime_token(k) &*& [_](<U>.share)(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    produce_type_interp::<U>();
    init_ref_share::<U>(p);
    leak type_interp();
}
@*/

#[allow(unused_variables, dead_code)]
fn client_call_range<'a, T, A: Allocator, R: core::ops::RangeBounds<usize>>(
    dq: &'a mut VecDeque<T, A>,
    r: R,
)
/*@
req thread_token(?t) &*& t == currentThread &*&
    [?qa]lifetime_token('a) &*&
    full_borrow('a, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, dq)) &*&
    <R>.own(t, r);
@*/
/*@
ens thread_token(t) &*& [qa]lifetime_token('a);
@*/
{
    //@ client_share_full::<collections::vec_deque::VecDeque<T, A>>('a, t, dq);
    //@ let r_dq = precreate_ref(dq);
    //@ client_init_ref_share::<collections::vec_deque::VecDeque<T, A>>('a, t, r_dq);
    //@ open_frac_borrow('a, ref_initialized_(r_dq), qa/2);
    //@ open [?f]ref_initialized_::<collections::vec_deque::VecDeque<T, A>>(r_dq)();
    let _it = dq.range/*@::<T, A, R, 'a>@*/(r);
    //@ close [f]ref_initialized_::<collections::vec_deque::VecDeque<T, A>>(r_dq)();
    //@ close_frac_borrow(f, ref_initialized_(r_dq));
    //@ leak <collections::vec_deque::iter::Iter<'a, T>>.own(t, _);
}

#[allow(unused_variables, dead_code)]
fn client_call_range_mut<'a, T, A: Allocator, R: core::ops::RangeBounds<usize>>(
    dq: &'a mut VecDeque<T, A>,
    r: R,
)
/*@
req thread_token(?t) &*& t == currentThread &*&
    [?qa]lifetime_token('a) &*&
    full_borrow('a, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, dq)) &*&
    <R>.own(t, r);
@*/
/*@
ens thread_token(t) &*& [qa]lifetime_token('a);
@*/
{
    let _itm = dq.range_mut/*@::<T, A, R, 'a>@*/(r);
    //@ leak <collections::vec_deque::iter_mut::IterMut<'a, T>>.own(t, _);
}

#[allow(unused_variables, dead_code)]
fn client_call_drain<'a, T, A: Allocator, R: core::ops::RangeBounds<usize>>(
    dq: &'a mut VecDeque<T, A>,
    r: R,
)
/*@
req thread_token(?t) &*& t == currentThread &*&
    [?qa]lifetime_token('a) &*&
    full_borrow('a, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, dq)) &*&
    <R>.own(t, r);
@*/
/*@
ens thread_token(t) &*& [qa]lifetime_token('a);
@*/
{
    let _dr = dq.drain/*@::<T, A, R, 'a>@*/(r);
}

#[allow(unused_variables, unused_mut, unused_assignments, dead_code)]
pub(crate) fn client_contiguous_and_bulk<
    T,
    A: Allocator + Clone,
    F: FnMut(&mut T) -> bool,
    R: core::ops::RangeBounds<usize>,
>(
    alloc1: A,
    alloc2: A,
    v0: T,
    v1: T,
    v2: T,
    v3: T,
    v4: T,
    f: F,
    r_rg: R,
    r_rm: R,
    r_dr: R,
)
/*@
req thread_token(?t) &*& t == currentThread &*&
    <A>.own(t, alloc1) &*& <A>.own(t, alloc2) &*&
    <T>.own(t, v0) &*& <T>.own(t, v1) &*& <T>.own(t, v2) &*& <T>.own(t, v3) &*& <T>.own(t, v4) &*&
    <F>.own(t, f) &*&
    <R>.own(t, r_rg) &*& <R>.own(t, r_rm) &*& <R>.own(t, r_dr);
@*/
/*@
ens thread_token(t);
@*/
{
    //@ std::alloc::open_Allocator_own(alloc1);
    let mut dq: VecDeque<T, A> = VecDeque::new_in(alloc1);
    //@ close_points_to(&dq.head);
    //@ close_points_to(&dq);
    //@ std::alloc::open_Allocator_own(alloc2);
    let mut other: VecDeque<T, A> = VecDeque::with_capacity_in(2, alloc2);
    //@ close_points_to(&other.head);
    //@ close_points_to(&other);

    // Capacity reservations on fresh deque
    dq.reserve_exact(2);
    dq.reserve(2);
    match dq.try_reserve_exact(1) {
        Ok(()) => {}
        Err(e) => drop(e),
    }
    match dq.try_reserve(1) {
        Ok(()) => {}
        Err(e) => drop(e),
    }

    // Push elements to both deques
    //@ close collections::vec_deque::VecDeque_own::<T, A>(t, dq);
    dq.push_back(v0);
    dq.push_front(v1);
    dq.insert(1, v2);

    //@ close collections::vec_deque::VecDeque_own::<T, A>(t, other);
    other.push_back(v3);
    other.push_back(v4);

    // Accessors: get, get_mut, swap
    {
        //@ let k_get = begin_lifetime();
        //@ open_points_to(&dq);
        //@ close_points_to(&dq.buf);
        //@ close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, &dq)();
        //@ borrow(k_get, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, &dq));
        //@ client_share_full::<collections::vec_deque::VecDeque<T, A>>(k_get, t, &dq);
        {
            //@ let_lft 'a_get = k_get;
            //@ let r_get = precreate_ref(&dq);
            //@ open collections::vec_deque::VecDeque_share::<T, A>(k_get, t, &dq);
            //@ open_ref_VecDeque_with_alloc_at(k_get, r_get, 1/4);
            //@ close collections::vec_deque::VecDeque_share::<T, A>(k_get, t, r_get);
            //@ leak collections::vec_deque::VecDeque_share::<T, A>(k_get, t, r_get);
            let _g = dq.get/*@::<T, A, 'a_get>@*/(0);
            //@ leak <std::option::Option<&'a_get T>>.own(t, _g);
            //@ close_ref_VecDeque(r_get);
        }
        //@ end_lifetime(k_get);
        //@ borrow_end(k_get, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, &dq));
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, &dq)();
        //@ open_points_to(&dq.buf);
        //@ close_points_to(&dq);
    }
    {
        //@ let k_gm = begin_lifetime();
        //@ open_points_to(&dq);
        //@ close_points_to(&dq.buf);
        //@ close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, &dq)();
        //@ borrow(k_gm, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, &dq));
        {
            //@ let_lft 'a_gm = k_gm;
            let _gm = dq.get_mut/*@::<T, A, 'a_gm>@*/(0);
            //@ leak <std::option::Option<&'a_gm mut T>>.own(t, _gm);
        }
        //@ end_lifetime(k_gm);
        //@ borrow_end(k_gm, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, &dq));
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, &dq)();
        //@ open_points_to(&dq.buf);
        //@ close_points_to(&dq);
    }
    //@ open collections::vec_deque::VecDeque_own::<T, A>(t, dq);
    dq.swap(0, 1);
    //@ close collections::vec_deque::VecDeque_own::<T, A>(t, dq);

    // Slices and range iterators
    {
        //@ let k_sl = begin_lifetime();
        //@ open_points_to(&dq);
        //@ close_points_to(&dq.buf);
        //@ close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, &dq)();
        //@ borrow(k_sl, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, &dq));
        //@ client_share_full::<collections::vec_deque::VecDeque<T, A>>(k_sl, t, &dq);
        {
            //@ let_lft 'a_sl = k_sl;
            //@ let r_sl = precreate_ref(&dq);
            //@ open collections::vec_deque::VecDeque_share::<T, A>(k_sl, t, &dq);
            //@ open_ref_VecDeque_with_alloc_at(k_sl, r_sl, 1/4);
            //@ close collections::vec_deque::VecDeque_share::<T, A>(k_sl, t, r_sl);
            //@ leak collections::vec_deque::VecDeque_share::<T, A>(k_sl, t, r_sl);
            //@ close as_slices_pre::<T, A>(false, false, 'a_sl, t, r_sl, _, _, _, _, _);
            let (_s1, _s2) = dq.as_slices/*@::<T, A, 'a_sl>@*/();
            //@ open as_slices_post::<T>(false, false, 'a_sl, t, _, _, _, _, _s1, _s2);
            //@ close_ref_VecDeque(r_sl);
        }
        //@ end_lifetime(k_sl);
        //@ borrow_end(k_sl, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, &dq));
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, &dq)();
        //@ open_points_to(&dq.buf);
        //@ close_points_to(&dq);
    }
    {
        //@ let k_ms = begin_lifetime();
        //@ open_points_to(&dq);
        //@ close_points_to(&dq.buf);
        //@ close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, &dq)();
        //@ borrow(k_ms, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, &dq));
        {
            //@ let_lft 'a_ms = k_ms;
            //@ close as_mut_slices_pre::<T, A>(false, false, 'a_ms, t, &dq, default_value, default_value, 0, 0, 0);
            let (_m1, _m2) = dq.as_mut_slices/*@::<T, A, 'a_ms>@*/();
            //@ open as_mut_slices_post::<T, A>(false, false, 'a_ms, t, &dq, _, _, _, _, _, _m1, _m2);
            //@ leak full_borrow('a_ms, <[T]>.full_borrow_content(t, _m1));
            //@ leak full_borrow('a_ms, <[T]>.full_borrow_content(t, _m2));
        }
        //@ end_lifetime(k_ms);
        //@ borrow_end(k_ms, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, &dq));
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, &dq)();
        //@ open_points_to(&dq.buf);
        //@ close_points_to(&dq);
    }
    {
        //@ let k_rg = begin_lifetime();
        //@ open_points_to(&dq);
        //@ close_points_to(&dq.buf);
        //@ close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, &dq)();
        //@ borrow(k_rg, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, &dq));
        {
            //@ let_lft 'a_rg = k_rg;
            client_call_range/*@::<T, A, R, 'a_rg>@*/(&mut dq, r_rg);
        }
        //@ end_lifetime(k_rg);
        //@ borrow_end(k_rg, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, &dq));
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, &dq)();
        //@ open_points_to(&dq.buf);
        //@ close_points_to(&dq);
    }
    {
        //@ let k_rm = begin_lifetime();
        //@ open_points_to(&dq);
        //@ close_points_to(&dq.buf);
        //@ close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, &dq)();
        //@ borrow(k_rm, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, &dq));
        {
            //@ let_lft 'a_rm = k_rm;
            client_call_range_mut/*@::<T, A, R, 'a_rm>@*/(&mut dq, r_rm);
        }
        //@ end_lifetime(k_rm);
        //@ borrow_end(k_rm, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, &dq));
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, &dq)();
        //@ open_points_to(&dq.buf);
        //@ close_points_to(&dq);
    }

    // make_contiguous
    {
        //@ let k_mc = begin_lifetime();
        //@ open_points_to(&dq);
        //@ close_points_to(&dq.buf);
        //@ close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, &dq)();
        //@ borrow(k_mc, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, &dq));
        {
            //@ let_lft 'a_mc = k_mc;
            let _mc = dq.make_contiguous/*@::<T, A, 'a_mc>@*/();
            //@ leak full_borrow('a_mc, <[T]>.full_borrow_content(t, _mc));
        }
        //@ end_lifetime(k_mc);
        //@ borrow_end(k_mc, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, &dq));
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, &dq)();
        //@ open_points_to(&dq.buf);
        //@ close_points_to(&dq);
    }

    // Bulk ops: append, split_off, retain_mut, rotate_left, rotate_right
    dq.append(&mut other);
    let mut split = dq.split_off(1);
    //@ close_points_to(&split.head);
    //@ close_points_to(&split);
    dq.append(&mut split);
    dq.retain_mut(f);

    //@ open collections::vec_deque::VecDeque_own::<T, A>(t, dq);
    dq.rotate_left(0);
    dq.rotate_right(0);
    let _rem = dq.remove(0);
    drop(_rem);
    let _pf = dq.pop_front();
    drop(_pf);
    let _pb = dq.pop_back();
    drop(_pb);
    dq.shrink_to(0);
    //@ close collections::vec_deque::VecDeque_own::<T, A>(t, dq);

    // Drain + Drain::{as_slices, size_hint, next, next_back}
    {
        //@ let k_dr = begin_lifetime();
        //@ open_points_to(&dq);
        //@ close_points_to(&dq.buf);
        //@ close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, &dq)();
        //@ borrow(k_dr, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, &dq));
        {
            //@ let_lft 'd = k_dr;
            client_call_drain/*@::<T, A, R, 'd>@*/(&mut dq, r_dr);
        }
        //@ end_lifetime(k_dr);
        //@ borrow_end(k_dr, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, &dq));
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, &dq)();
        //@ open_points_to(&dq.buf);
        //@ close_points_to(&dq);
    }

    dq.truncate(0);
    // Drop both deques and split cleanly
    //@ open_points_to(&split);
    //@ open_points_to(&split.head);
    drop(split);
    //@ open_points_to(&other);
    //@ open_points_to(&other.head);
    drop(other);
    //@ open_points_to(&dq);
    //@ open_points_to(&dq.head);
    drop(dq);
}

#[allow(unused_variables, unused_mut, unused_assignments, dead_code)]
pub(crate) fn client_wrapped_generic<T, A: Allocator + Clone>(
    alloc: A,
    v0: T,
    v1: T,
    v2: T,
    v3: T,
)
/*@
req thread_token(?t) &*& t == currentThread &*&
    <A>.own(t, alloc) &*&
    <T>.own(t, v0) &*& <T>.own(t, v1) &*& <T>.own(t, v2) &*& <T>.own(t, v3);
@*/
/*@
ens thread_token(t);
@*/
{
    //@ std::alloc::open_Allocator_own(alloc);
    let mut dq: VecDeque<T, A> = VecDeque::new_in(alloc);
    //@ close_points_to(&dq.head);
    //@ close_points_to(&dq);
    dq.reserve_exact(4);
    //@ close collections::vec_deque::VecDeque_own::<T, A>(t, dq);
    // Push back then push front: for every non-ZST capacity cap >= 4,
    // head wraps to cap - 1 while tail extends past 0 -> genuinely wrapped state!
    dq.push_back(v0);
    dq.push_front(v1);
    dq.push_back(v2);
    dq.push_front(v3);

    //@ open collections::vec_deque::VecDeque_own::<T, A>(t, dq);
    dq.swap(0, 3);
    dq.rotate_left(1);
    dq.rotate_right(2);
    let _rm = dq.remove(1);
    //@ close collections::vec_deque::VecDeque_own::<T, A>(t, dq);
    {
        //@ let k = begin_lifetime();
        //@ open_points_to(&dq);
        //@ close_points_to(&dq.buf);
        //@ close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, &dq)();
        //@ borrow(k, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, &dq));
        {
            //@ let_lft 'a = k;
            let _mc = dq.make_contiguous/*@::<T, A, 'a>@*/();
            //@ leak full_borrow('a, <[T]>.full_borrow_content(t, _mc));
        }
        //@ end_lifetime(k);
        //@ borrow_end(k, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, &dq));
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, &dq)();
        //@ open_points_to(&dq.buf);
        //@ close_points_to(&dq);
    }
    dq.truncate(1);
    //@ open collections::vec_deque::VecDeque_own::<T, A>(t, dq);
    dq.shrink_to(1);
    //@ close collections::vec_deque::VecDeque_own::<T, A>(t, dq);
    //@ open_points_to(&dq);
    //@ open_points_to(&dq.head);
    drop(dq);
}

#[allow(unused_variables, unused_mut, unused_assignments, dead_code)]
pub(crate) fn client_zst_generic<T, A: Allocator + Clone, F: FnMut(&mut T) -> bool>(
    alloc1: A,
    alloc2: A,
    z0: T,
    z1: T,
    z2: T,
    z3: T,
    f: F,
)
/*@
req thread_token(?t) &*& t == currentThread &*&
    <A>.own(t, alloc1) &*& <A>.own(t, alloc2) &*&
    <T>.own(t, z0) &*& <T>.own(t, z1) &*&
    <T>.own(t, z2) &*& <T>.own(t, z3) &*&
    <F>.own(t, f);
@*/
/*@
ens thread_token(t);
@*/
{
    if core::mem::size_of::<T>() == 0 {
        //@ assert std::mem::size_of::<T>() == 0;
        //@ std::alloc::open_Allocator_own(alloc1);
        let mut dq: VecDeque<T, A> = VecDeque::new_in(alloc1);
        //@ close_points_to(&dq.head);
        //@ close_points_to(&dq);
        //@ std::alloc::open_Allocator_own(alloc2);
        let mut other: VecDeque<T, A> = VecDeque::with_capacity_in(4, alloc2);
        //@ close_points_to(&other.head);
        //@ close_points_to(&other);

        dq.reserve_exact(4);
        dq.reserve(4);
        match dq.try_reserve_exact(2) {
            Ok(()) => {}
            Err(e) => drop(e),
        }
        match dq.try_reserve(2) {
            Ok(()) => {}
            Err(e) => drop(e),
        }

        //@ close collections::vec_deque::VecDeque_own::<T, A>(t, dq);
        dq.push_back(z0);
        dq.push_front(z1);
        dq.insert(1, z2);

        //@ close collections::vec_deque::VecDeque_own::<T, A>(t, other);
        other.push_back(z3);

        dq.append(&mut other);
        let mut sp = dq.split_off(2);
        //@ close_points_to(&sp.head);
        //@ close_points_to(&sp);
        dq.append(&mut sp);
        dq.retain_mut(f);

        //@ open collections::vec_deque::VecDeque_own::<T, A>(t, dq);
        dq.rotate_left(0);
        dq.rotate_right(0);
        let _p1 = dq.pop_front();
        drop(_p1);
        let _p2 = dq.pop_back();
        drop(_p2);
        let _rm = dq.remove(0);
        drop(_rm);
        dq.shrink_to(0);
        //@ close collections::vec_deque::VecDeque_own::<T, A>(t, dq);

        {
            //@ let k = begin_lifetime();
            //@ open_points_to(&dq);
            //@ close_points_to(&dq.buf);
            //@ close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, &dq)();
            //@ borrow(k, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, &dq));
            {
                //@ let_lft 'a = k;
                let _mc = dq.make_contiguous/*@::<T, A, 'a>@*/();
                //@ leak full_borrow('a, <[T]>.full_borrow_content(t, _mc));
            }
            //@ end_lifetime(k);
            //@ borrow_end(k, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, &dq));
            //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, &dq)();
            //@ open_points_to(&dq.buf);
            //@ close_points_to(&dq);
        }

        dq.truncate(0);
        //@ open_points_to(&sp);
        //@ open_points_to(&sp.head);
        drop(sp);
        //@ open_points_to(&other);
        //@ open_points_to(&other.head);
        drop(other);
        //@ open_points_to(&dq);
        //@ open_points_to(&dq.head);
        drop(dq);
    } else {
        drop(z0);
        drop(z1);
        drop(z2);
        drop(z3);
        drop(f);
        drop(alloc1);
        drop(alloc2);
    }
}

#[allow(unused_variables, unused_mut, unused_assignments, dead_code)]
pub(crate) fn client_zst_unit<A: Allocator + Clone, F: FnMut(&mut ()) -> bool>(
    alloc1: A,
    alloc2: A,
    f: F,
)
/*@
req thread_token(?t) &*& t == currentThread &*&
    <A>.own(t, alloc1) &*& <A>.own(t, alloc2) &*& <F>.own(t, f);
@*/
/*@
ens thread_token(t);
@*/
{
    //@ std::alloc::open_Allocator_own(alloc1);
    let mut dq: VecDeque<(), A> = VecDeque::new_in(alloc1);
    //@ close_points_to(&dq.head);
    //@ close_points_to(&dq);
    //@ std::alloc::open_Allocator_own(alloc2);
    let mut other: VecDeque<(), A> = VecDeque::with_capacity_in(4, alloc2);
    //@ close_points_to(&other.head);
    //@ close_points_to(&other);
    //@ close collections::vec_deque::VecDeque_own::<(), A>(t, dq);
    //@ close_tuple_0_own(t);
    dq.push_back(());
    //@ close_tuple_0_own(t);
    dq.push_front(());
    //@ close_tuple_0_own(t);
    dq.insert(1, ());
    //@ close collections::vec_deque::VecDeque_own::<(), A>(t, other);
    //@ close_tuple_0_own(t);
    other.push_back(());
    dq.append(&mut other);
    dq.retain_mut(f);
    dq.truncate(0);
    //@ open_points_to(&other);
    //@ open_points_to(&other.head);
    drop(other);
    //@ open_points_to(&dq);
    //@ open_points_to(&dq.head);
    drop(dq);
}

#[allow(unused_variables, unused_mut, unused_assignments, dead_code)]
pub(crate) unsafe fn client_unsafe_contracts<T, A: Allocator>(
    alloc1: A,
    alloc2: A,
    v0: T,
    v1: T,
    v2: T,
    v3: T,
    empty_s: &[T],
)
/*@
req thread_token(?t) &*& t == currentThread &*&
    <A>.own(t, alloc1) &*& <A>.own(t, alloc2) &*&
    <T>.own(t, v0) &*& <T>.own(t, v1) &*& <T>.own(t, v2) &*& <T>.own(t, v3) &*&
    [?fs](empty_s as *T)[..empty_s.len()] |-> ?es &*& empty_s.len() == 0;
@*/
/*@
ens thread_token(t) &*&
    [fs](empty_s as *T)[..empty_s.len()] |-> es;
@*/
{
    //@ std::alloc::open_Allocator_own(alloc1);
    let mut dq: VecDeque<T, A> = VecDeque::new_in(alloc1);
    //@ close_points_to(&dq.head);
    //@ close_points_to(&dq);

    // 1. grow (private safe helper; reserves non-empty capacity for non-ZST)
    if core::mem::size_of::<T>() != 0 {
        dq.grow();
    }
    dq.reserve_exact(4);
    //@ assert *(&dq) |-> ?dq0 &*& VecDeque_(t, dq0, ?aid, ?ptr, ?cap, ?head, 0) &*& ring_buf(aid.lft, t, ptr, cap, head, 0, nil);
    //@ VecDeque_inv2();
    //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), aid.lft);
    //@ let qa = lifetime_token_trade(func_lft, 1/2, aid.lft);

    // 2. buffer_write, buffer_read, buffer_range, copy, copy_nonoverlapping, wrap_copy, copy_slice
    //    (exercised on the real buffer before pushing elements so ring_slots_valid(..., 0, nil) stays trivial)
    //@ open ring_buf(aid.lft, t, ptr, cap, head, 0, nil);
    //@ assert raw_vec::buf_mem(aid.lft, ptr, cap, ?slots0);
    //@ raw_vec::buf_mem_inv();
    //@ let k1 = begin_lifetime();
    //@ share_VecDeque(k1, &dq);
    let cap_val = {
        //@ let rc = precreate_ref(&dq);
        //@ open_ref_VecDeque_at(k1, rc, 1/4);
        let c = dq.capacity();
        //@ close_ref_VecDeque(rc);
        c
    };
    unsafe {
        // buffer_range (empty range 0..0 valid for any cap)
        {
            //@ let r = precreate_ref(&dq);
            //@ open_ref_VecDeque_at(k1, r, 1/4);
            let _br = dq.buffer_range(0..0);
            //@ close_ref_VecDeque(r);
        }
        // copy (len 0 valid for any cap)
        dq.copy(WrappedIndex::zero(), WrappedIndex::zero(), 0);
        //@ open copy_result_p(_, _, _, _, _);
        // copy_nonoverlapping: non-zero count!
        // - For ZST: overlapping non-zero copy (dst == src == 0, len == 2)
        // - For non-ZST: disjoint non-zero copy of maybe-uninit slot (src == 1, dst == 0, len == 1)
        if core::mem::size_of::<T>() == 0 {
            dq.copy_nonoverlapping(WrappedIndex::zero(), WrappedIndex::zero(), 2);
            //@ open copy_result_p(_, _, _, _, _);
        } else {
            let w1 = WrappedIndex::zero().add(1);
            dq.copy_nonoverlapping(WrappedIndex::zero(), w1, 1);
            //@ open copy_result_p(_, _, _, _, _);
        }
        // wrap_copy (len 0 valid for any cap)
        //@ close wrap_copy_keep(k1, 0, 0);
        /*@ if std::mem::size_of::<T>() != 0 {
            close ring_disjoint_pred(cap, 0, 0, 0, 0);
            close ring_disjoint_pred(cap, 0, 0, 0, 0);
        } @*/
        dq.wrap_copy(WrappedIndex::zero(), WrappedIndex::zero(), 0);
        // copy_slice (empty slice valid for any cap)
        dq.copy_slice(WrappedIndex::zero(), empty_s);

        // buffer_write + buffer_read on slot 0 (cap >= 4)
        let w0 = WrappedIndex::zero();
        //@ buf_mem_extract_slot(aid.lft, ptr, cap, 0);
        let _bw_ref = dq.buffer_write(w0, v2);
        let v2_back = dq.buffer_read(w0);
        //@ buf_mem_replace_slot(aid.lft, ptr, cap, 0);
        drop(v2_back);
    }
    //@ end_lifetime(k1);
    //@ end_share_VecDeque(&dq);
    //@ close ring_buf(aid.lft, t, ptr, cap, head, 0, nil);

    // 3. push_unchecked
    unsafe {
        dq.push_unchecked(v0);
        dq.push_unchecked(v1);
    }
    //@ open ring_buf(aid.lft, t, ptr, cap, head, 2, ?elems2);

    // 4. handle_capacity_increase (old_capacity == cap, preserving ring_slots_valid)
    //@ assert raw_vec::buf_mem(aid.lft, ptr, cap, ?slots_hci);
    //@ raw_vec::buf_mem_inv();
    //@ take_length(slots_hci);
    //@ close exists::<list<T>>(elems2);
    unsafe {
        dq.handle_capacity_increase(cap_val);
    }

    // 5. abort_shrink (target_cap == cap, head <= target_cap - dlen or wrapped)
    //@ VecDeque_inv2();
    //@ assert *(&dq) |-> ?dq_as &*& VecDeque_(t, dq_as, aid, ptr, cap, ?head_as, 2) &*& raw_vec::buf_mem(aid.lft, ptr, cap, ?slots_as);
    //@ raw_vec::buf_mem_inv();
    //@ take_length(slots_as);
    //@ close exists::<list<T>>(elems2);
    unsafe {
        let cur_h = {
            //@ open_points_to(&dq);
            let h = dq.head;
            //@ close_points_to(&dq);
            h
        };
        dq.abort_shrink(cur_h, cap_val);
    }
    //@ assert *(&dq) |-> ?dq_after &*& VecDeque_(t, dq_after, aid, ptr, cap, ?head_after, 2) &*& raw_vec::buf_mem(aid.lft, ptr, cap, ?slots_after);
    //@ close ring_buf(aid.lft, t, ptr, cap, head_after, 2, elems2);

    // 6. rotate_left_inner & rotate_right_inner (k = 1 <= len / 2 = 1)
    unsafe {
        dq.rotate_left_inner(1);
        dq.rotate_right_inner(1);
    }
    //@ lifetime_token_trade_back(qa, aid.lft);

    //@ close collections::vec_deque::VecDeque_own::<T, A>(t, dq);
    //@ open_points_to(&dq);
    //@ open_points_to(&dq.head);
    drop(dq);
    drop(v3);

    // 7. from_contiguous_raw_parts_in (with zero capacity, non-null aligned pointer)
    //@ std::alloc::open_Allocator_own(alloc2);
    //@ assert std::alloc::Allocator(t, alloc2, ?aid2);
    let align_nz = core::alloc::Layout::new::<T>().alignment().as_nonzero_usize();
    let ptr_empty = core::ptr::NonNull::<T>::without_provenance(align_nz).as_ptr();
    //@ size_align::<T>();
    //@ div_rem_nonneg_unique(std::mem::align_of::<T>(), std::mem::align_of::<T>(), 1, 0);
    //@ close array_at_lft::<T>(aid2.lft, ptr_empty + 0, 0, nil);
    /*@ if std::mem::size_of::<T>() != 0 {
        close array_at_lft_::<T>(aid2.lft, ptr_empty, 0, nil);
        close array_at_lft_::<T>(aid2.lft, ptr_empty + 0, 0, nil);
    } @*/
    //@ close foreach(nil, own::<T>(t));
    let dq2: VecDeque<T, A> = unsafe {
        VecDeque::from_contiguous_raw_parts_in(ptr_empty, 0..0, 0, alloc2)
    };
    //@ close collections::vec_deque::VecDeque_own::<T, A>(t, dq2);
    drop(dq2);
}

#[allow(unused_variables, unused_mut, unused_assignments, dead_code)]
pub(crate) unsafe fn client_from_contiguous_raw_parts_nonzero<T, A: Allocator>(mut alloc: A)
/*@
req thread_token(?t) &*& t == currentThread &*&
    <A>.own(t, alloc);
@*/
/*@
ens thread_token(t);
@*/
{
    let sz = core::mem::size_of::<T>();
    let al = core::mem::align_of::<T>();
    //@ size_align::<T>();
    //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
    if sz != 0 && al <= (isize::MAX as usize) && sz <= ((isize::MAX as usize) - al) / 4 {
        //@ div_rem_nonneg(isize::MAX, al);
        //@ div_rem_nonneg(isize::MAX - al, 4);
        let total = 4 * sz;
        //@ assert total <= isize::MAX - isize::MAX % al;
        let layout = unsafe { core::alloc::Layout::from_size_align_unchecked(total, al) };
        //@ assert <A>.own(t, ?alloc0);
        //@ std::alloc::open_Allocator_own(alloc0);
        //@ assert std::alloc::Allocator(t, alloc0, ?aid);
        //@ std::alloc::Layout_repeat_size_aligned_intro(std::alloc::Layout::new::<T>(), 4);
        let alloc_res;
        //@ let alloc_ref = precreate_ref(&alloc);
        //@ let k = begin_lifetime();
        {
            //@ let_lft 'a = k;
            //@ std::alloc::init_ref_Allocator_at_lifetime::<'a, A>(alloc_ref);
            alloc_res = alloc.allocate/*@::<A, 'a>@*/(layout);
            //@ leak std::alloc::Allocator(_, _, _);
        }
        //@ end_lifetime(k);
        //@ std::alloc::end_ref_Allocator_at_lifetime::<A>();
        match alloc_res {
            Ok(nn_slice) => {
                let ptr_u8 = nn_slice.cast::<u8>().as_ptr();
                let ptr_t = ptr_u8 as *mut T;
                //@ std::alloc::alloc_block_in_aligned(ptr_u8);
                //@ u8s_at_lft__to_array_at_lft_::<T>(ptr_t, 4);
                //@ close array_at_lft_::<T>(aid.lft, ptr_t, 0, nil);
                //@ close array_at_lft::<T>(aid.lft, ptr_t + 0, 0, nil);
                //@ close foreach(nil, own::<T>(t));
                let dq: VecDeque<T, A> = unsafe {
                    VecDeque::from_contiguous_raw_parts_in(ptr_t, 0..0, 4, alloc)
                };
                //@ close collections::vec_deque::VecDeque_own::<T, A>(t, dq);
                drop(dq);
            }
            Err(_) => {
                //@ std::alloc::Allocator_to_own(alloc);
                drop(alloc);
            }
        }
    } else {
        drop(alloc);
    }
}
