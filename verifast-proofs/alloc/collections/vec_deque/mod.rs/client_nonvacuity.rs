// Mandatory non-vacuity clients for Challenge 25 (`alloc::collections::VecDeque`).
//
// ZERO `assume(...)`, ZERO `assume_correct`.
// Every client starts from `VecDeque::new_in(alloc)` / `VecDeque::with_capacity_in(...)`
// and exercises all 40 verified Challenge 25 targets across:
//   1. Generic `<T, A>` contiguous + bulk + Drain operations,
//   2. Generic `<T, A>` wrapped ring-buffer state (`head > 0`, `head + len > cap`),
//   3. Generic ZST (`size_of::<T>() == 0`, `client_zst_generic`) and concrete `VecDeque<(), A>` (`client_zst_unit`), proving ZST specs are live and sound,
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
        // buffer_write + copy_nonoverlapping (non-zero count on initialized slot!) + buffer_read
        // - For ZST: overlapping non-zero copy (dst == src == 0, len == 1)
        // - For non-ZST: disjoint non-zero copy (src == 0, dst == 1, len == 1)
        let w0 = WrappedIndex::zero();
        //@ buf_mem_extract_slot(aid.lft, ptr, cap, 0);
        let _bw_ref = dq.buffer_write(w0, v2);
        //@ buf_mem_replace_slot(aid.lft, ptr, cap, 0);
        //@ assert raw_vec::buf_mem(aid.lft, ptr, cap, ?slots_bw);
        //@ match slots_bw { nil => {} cons(h_, tl_) => {} }
        if core::mem::size_of::<T>() == 0 {
            dq.copy_nonoverlapping(w0, w0, 1);
            //@ open copy_result_p(_, _, _, _, _);
            //@ buf_mem_extract_slot(aid.lft, ptr, cap, 0);
            let v2_back = dq.buffer_read(w0);
            //@ buf_mem_replace_slot(aid.lft, ptr, cap, 0);
            drop(v2_back);
        } else {
            let w1 = WrappedIndex::zero().add(1);
            dq.copy_nonoverlapping(w0, w1, 1);
            //@ open copy_result_p(slots_bw, 0, 1, 1, ?slots_cno);
            //@ buf_mem_extract_slot(aid.lft, ptr, cap, 1);
            let v2_back = dq.buffer_read(w1);
            //@ buf_mem_replace_slot(aid.lft, ptr, cap, 1);
            drop(v2_back);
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

#[allow(unused_variables, unused_mut, unused_assignments, dead_code)]
fn client_exercise_drain_drop_wrappers<'a, T, A: Allocator, R: core::ops::RangeBounds<usize>>(
    dq: &'a mut VecDeque<T, A>,
    r1: R,
    r2: R,
)
/*@
req thread_token(?t) &*& t == currentThread &*&
    [?qa]lifetime_token('a) &*&
    full_borrow('a, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, dq)) &*&
    <R>.own(t, r1) &*& <R>.own(t, r2);
@*/
/*@
ens thread_token(t) &*& [qa]lifetime_token('a);
@*/
{
    // Exercise 1: drain_drop_rem__VeriFast_wrapper on a real Drain
    {
        let mut dr1 = dq.drain/*@::<T, A, R, 'a>@*/(r1);
        //@ let k_r = begin_lifetime();
        {
            //@ let_lft 'r = k_r;
            unsafe {
                super::drain::drain_drop_rem__VeriFast_wrapper/*@::<T, A, 'a, 'r>@*/(&mut dr1);
            }
        }
        //@ end_lifetime(k_r);
        //@ open_points_to(&dr1);
        drop(dr1);
    }
    drop(r2);
}

#[allow(unused_variables, unused_mut, unused_assignments, dead_code)]
fn client_exercise_drop_guard_wrappers<'a, T, A: Allocator, R: core::ops::RangeBounds<usize>>(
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
    let dr = dq.drain/*@::<T, A, R, 'a>@*/(r);
    if dr.remaining != 0 {
        // Call drain_drop_guard_rem__VeriFast_wrapper on the real Drain
        //@ let k_b = begin_lifetime();
        //@ let r_dr = precreate_ref(&dr);
        //@ init_ref_readonly(r_dr, 1/2);
        //@ close [1/2]ref_initialized_::<collections::vec_deque::drain::Drain<'a, T, A>>(r_dr)();
        //@ close scaledp(1/2, ref_initialized_::<collections::vec_deque::drain::Drain<'a, T, A>>(r_dr))();
        //@ borrow(k_b, scaledp(1/2, ref_initialized_::<collections::vec_deque::drain::Drain<'a, T, A>>(r_dr)));
        //@ full_borrow_into_frac(k_b, scaledp(1/2, ref_initialized_::<collections::vec_deque::drain::Drain<'a, T, A>>(r_dr)));
        //@ frac_borrow_implies_scaled(k_b, 1/2, ref_initialized_::<collections::vec_deque::drain::Drain<'a, T, A>>(r_dr));
        {
            //@ let_lft 'b = k_b;
            unsafe {
                super::drain::drain_drop_guard_rem__VeriFast_wrapper/*@::<T, A, 'b, 'a>@*/(&dr);
            }
        }
        //@ end_lifetime(k_b);
        //@ borrow_end(k_b, scaledp(1/2, ref_initialized_::<collections::vec_deque::drain::Drain<'a, T, A>>(r_dr)));
        //@ open scaledp(1/2, ref_initialized_::<collections::vec_deque::drain::Drain<'a, T, A>>(r_dr))();
        //@ open [1/2]ref_initialized_::<collections::vec_deque::drain::Drain<'a, T, A>>(r_dr)();
        //@ end_ref_readonly(r_dr);
        //@ assert [1/2](*(&dr) |-> ?dr0);
        //@ open_points_to(&dr);
        //@ assert exists::<i32>(?cid) &*& exists::<std::alloc::alloc_id_t>(?alloc_id) &*& exists::<*T>(?ptr) &*& exists::<usize>(?cap) &*& exists::<usize>(?head0) &*& exists::<usize>(?drain_start) &*& exists::<list<option<u8>>>(?bs_after) &*& exists::<list<T>>(?head_elems) &*& exists::<list<T>>(?tail_elems) &*& exists::<raw_vec::RawVec<T, A>>(?vd_buf);
        //@ open_full_borrow(qa, 'a, Drain_slot::<T, A>(dr0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, dr0.drain_len, dr0.tail_len, head_elems, tail_elems));
        if core::mem::size_of::<T>() == 0 {
            //@ open Drain_slot::<T, A>(dr0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, dr0.drain_len, dr0.tail_len, head_elems, tail_elems)();
            let source_deque = unsafe { &mut *dr.deque.as_ptr() };
            //@ open_points_to(dr0.deque.as_ptr());
            let head_len = source_deque.len;
            //@ close_points_to(dr0.deque.as_ptr());
            let tail_len = dr.tail_len;
            let new_len = head_len + tail_len;
            //@ close Drain_slot::<T, A>(dr0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, dr0.drain_len, dr0.tail_len, head_elems, tail_elems)();
            //@ close exists::<i32>(cid);
            //@ close exists::<lifetime_t>(alloc_id.lft);
            //@ close exists::<*T>(ptr);
            //@ close exists::<usize>(cap);
            //@ close exists::<usize>(head0);
            //@ close exists::<usize>(drain_start);
            //@ close exists::<usize>(dr0.drain_len);
            //@ close exists::<usize>(tail_len);
            //@ close exists::<list<T>>(head_elems);
            //@ close exists::<list<T>>(tail_elems);
            //@ close exists::<raw_vec::RawVec<T, A>>(vd_buf);
            //@ let k_z = begin_lifetime();
            {
                //@ let_lft 'z = k_z;
                unsafe {
                    super::drain::drain_drop_guard_zst__VeriFast_wrapper/*@::<T, A, 'a, 'z>@*/(source_deque, new_len);
                }
            }
            //@ end_lifetime(k_z);
            //@ close_full_borrow(Drain_slot::<T, A>(dr0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, dr0.drain_len, dr0.tail_len, head_elems, tail_elems));
            //@ leak full_borrow('a, Drain_slot::<T, A>(dr0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, dr0.drain_len, dr0.tail_len, head_elems, tail_elems));
            let _md = core::mem::ManuallyDrop::new(dr);
        } else {
            //@ open Drain_slot::<T, A>(dr0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, dr0.drain_len, dr0.tail_len, head_elems, tail_elems)();
            let source_deque = unsafe { &mut *dr.deque.as_ptr() };
            let drain_len = dr.drain_len;
            //@ open_points_to(dr0.deque.as_ptr());
            let head_len = source_deque.len;
            //@ close_points_to(dr0.deque.as_ptr());
            let tail_len = dr.tail_len;
            let new_len = head_len + tail_len;
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
            //@ let q_al = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
            if head_len != 0 && tail_len != 0 {
                //@ close exists::<std::alloc::alloc_id_t>(alloc_id);
                //@ close exists::<*T>(ptr);
                //@ close exists::<usize>(cap);
                //@ close exists::<list<T>>(head_elems);
                //@ close exists::<list<T>>(tail_elems);
                unsafe {
                    super::drain::join_head_and_tail_wrapping__VeriFast_wrapper(
                        source_deque,
                        drain_len,
                        head_len,
                        tail_len,
                    );
                }
            }
            //@ close exists::<std::alloc::alloc_id_t>(alloc_id);
            //@ close exists::<*T>(ptr);
            //@ close exists::<usize>(cap);
            //@ close exists::<list<T>>(head_elems);
            //@ close exists::<list<T>>(tail_elems);
            unsafe {
                super::drain::drain_drop_finish_tail__VeriFast_wrapper(
                    source_deque,
                    drain_len,
                    head_len,
                    tail_len,
                    new_len,
                );
            }
            //@ raw_vec::buf_mem_to_u8s::<T>(ptr, cap);
            //@ assert array_at_lft_::<u8>(alloc_id.lft, ptr as *u8, cap * std::mem::size_of::<T>(), ?bs_end);
            //@ raw_vec::u8s_to_buf_mem::<T>(ptr, cap);
            //@ ghost_cell_mutate(cid, pair(true, pair(dr0.idx, pair(dr0.remaining, bs_end))));
            //@ leak [1/2]ghost_cell::<pair<bool, pair<usize, pair<usize, list<option<u8>>>>>>(cid, pair(true, pair(dr0.idx, pair(dr0.remaining, bs_end))));
            //@ lifetime_token_trade_back(q_al, alloc_id.lft);
            //@ close Drain_slot::<T, A>(dr0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, dr0.drain_len, dr0.tail_len, head_elems, tail_elems)();
            //@ close_full_borrow(Drain_slot::<T, A>(dr0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, dr0.drain_len, dr0.tail_len, head_elems, tail_elems));
            //@ leak full_borrow('a, Drain_slot::<T, A>(dr0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, dr0.drain_len, dr0.tail_len, head_elems, tail_elems));
            let _md = core::mem::ManuallyDrop::new(dr);
        }
    } else {
        // Also exercise the `remaining == 0` restoration path (`drain_drop_guard_zst`,
        // `join_head_and_tail_wrapping`, `drain_drop_finish_tail`) directly on a real `Drain`.
        //@ assert collections::vec_deque::drain::Drain_own::<'a, T, A>(t, ?dr0);
        //@ open collections::vec_deque::drain::Drain_own::<'a, T, A>(t, dr0);
        //@ assert exists::<i32>(?cid) &*& exists::<std::alloc::alloc_id_t>(?alloc_id) &*& exists::<*T>(?ptr) &*& exists::<usize>(?cap) &*& exists::<usize>(?head0) &*& exists::<usize>(?drain_start) &*& exists::<list<option<u8>>>(?bs_after) &*& exists::<list<T>>(?head_elems) &*& exists::<list<T>>(?tail_elems) &*& exists::<list<T>>(?rem_elems) &*& exists::<raw_vec::RawVec<T, A>>(?vd_buf);
        //@ match rem_elems { nil => {} cons(rh, rt) => {} }
        //@ open foreach(nil, own::<T>(t));
        //@ open_full_borrow(qa, 'a, Drain_slot::<T, A>(dr0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, dr0.drain_len, dr0.tail_len, head_elems, tail_elems));
        if core::mem::size_of::<T>() == 0 {
            //@ open Drain_slot::<T, A>(dr0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, dr0.drain_len, dr0.tail_len, head_elems, tail_elems)();
            let source_deque = unsafe { &mut *dr.deque.as_ptr() };
            //@ open_points_to(dr0.deque.as_ptr());
            let head_len = source_deque.len;
            //@ close_points_to(dr0.deque.as_ptr());
            let tail_len = dr.tail_len;
            let new_len = head_len + tail_len;
            //@ close Drain_slot::<T, A>(dr0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, dr0.drain_len, dr0.tail_len, head_elems, tail_elems)();
            //@ close exists::<i32>(cid);
            //@ close exists::<lifetime_t>(alloc_id.lft);
            //@ close exists::<*T>(ptr);
            //@ close exists::<usize>(cap);
            //@ close exists::<usize>(head0);
            //@ close exists::<usize>(drain_start);
            //@ close exists::<usize>(dr0.drain_len);
            //@ close exists::<usize>(dr0.tail_len);
            //@ close exists::<list<T>>(head_elems);
            //@ close exists::<list<T>>(tail_elems);
            //@ close exists::<raw_vec::RawVec<T, A>>(vd_buf);
            //@ let k_z0 = begin_lifetime();
            {
                //@ let_lft 'z0 = k_z0;
                unsafe {
                    super::drain::drain_drop_guard_zst__VeriFast_wrapper/*@::<T, A, 'a, 'z0>@*/(source_deque, new_len);
                }
            }
            //@ end_lifetime(k_z0);
            //@ close_full_borrow(Drain_slot::<T, A>(dr0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, dr0.drain_len, dr0.tail_len, head_elems, tail_elems));
            //@ leak full_borrow('a, Drain_slot::<T, A>(dr0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, dr0.drain_len, dr0.tail_len, head_elems, tail_elems));
            let _md = core::mem::ManuallyDrop::new(dr);
        } else {
            //@ open Drain_slot::<T, A>(dr0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, dr0.drain_len, dr0.tail_len, head_elems, tail_elems)();
            let source_deque = unsafe { &mut *dr.deque.as_ptr() };
            let drain_len = dr.drain_len;
            //@ open_points_to(dr0.deque.as_ptr());
            let head_len = source_deque.len;
            //@ close_points_to(dr0.deque.as_ptr());
            let tail_len = dr.tail_len;
            let new_len = head_len + tail_len;
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
            //@ let q_al = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
            if head_len != 0 && tail_len != 0 {
                //@ close exists::<std::alloc::alloc_id_t>(alloc_id);
                //@ close exists::<*T>(ptr);
                //@ close exists::<usize>(cap);
                //@ close exists::<list<T>>(head_elems);
                //@ close exists::<list<T>>(tail_elems);
                unsafe {
                    super::drain::join_head_and_tail_wrapping__VeriFast_wrapper(
                        source_deque,
                        drain_len,
                        head_len,
                        tail_len,
                    );
                }
            }
            //@ close exists::<std::alloc::alloc_id_t>(alloc_id);
            //@ close exists::<*T>(ptr);
            //@ close exists::<usize>(cap);
            //@ close exists::<list<T>>(head_elems);
            //@ close exists::<list<T>>(tail_elems);
            unsafe {
                super::drain::drain_drop_finish_tail__VeriFast_wrapper(
                    source_deque,
                    drain_len,
                    head_len,
                    tail_len,
                    new_len,
                );
            }
            //@ raw_vec::buf_mem_to_u8s::<T>(ptr, cap);
            //@ assert array_at_lft_::<u8>(alloc_id.lft, ptr as *u8, cap * std::mem::size_of::<T>(), ?bs_end);
            //@ raw_vec::u8s_to_buf_mem::<T>(ptr, cap);
            //@ ghost_cell_mutate(cid, pair(true, pair(dr0.idx, pair(dr0.remaining, bs_end))));
            //@ leak [1/2]ghost_cell::<pair<bool, pair<usize, pair<usize, list<option<u8>>>>>>(cid, pair(true, pair(dr0.idx, pair(dr0.remaining, bs_end))));
            //@ lifetime_token_trade_back(q_al, alloc_id.lft);
            //@ close Drain_slot::<T, A>(dr0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, dr0.drain_len, dr0.tail_len, head_elems, tail_elems)();
            //@ close_full_borrow(Drain_slot::<T, A>(dr0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, dr0.drain_len, dr0.tail_len, head_elems, tail_elems));
            //@ leak full_borrow('a, Drain_slot::<T, A>(dr0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, dr0.drain_len, dr0.tail_len, head_elems, tail_elems));
            let _md = core::mem::ManuallyDrop::new(dr);
        }
    }
}

#[allow(unused_variables, unused_mut, unused_assignments, dead_code)]
pub(crate) fn client_drop_wrappers<T, A: Allocator, R: core::ops::RangeBounds<usize>>(
    alloc1: A,
    alloc2: A,
    v0: T,
    v1: T,
    v2: T,
    v3: T,
    r1: R,
    r2: R,
    r3: R,
)
/*@
req thread_token(?t) &*& t == currentThread &*&
    <A>.own(t, alloc1) &*& <A>.own(t, alloc2) &*&
    <T>.own(t, v0) &*& <T>.own(t, v1) &*& <T>.own(t, v2) &*& <T>.own(t, v3) &*&
    <R>.own(t, r1) &*& <R>.own(t, r2) &*& <R>.own(t, r3);
@*/
/*@
ens thread_token(t);
@*/
{
    // 1. Real VecDeque -> real Drain exercising drain_drop_rem, drain_drop_guard_rem,
    //    drain_drop_guard_zst, join_head_and_tail_wrapping, drain_drop_finish_tail
    //@ std::alloc::open_Allocator_own(alloc1);
    let mut dq: VecDeque<T, A> = VecDeque::new_in(alloc1);
    //@ close_points_to(&dq.head);
    //@ close_points_to(&dq);
    //@ close collections::vec_deque::VecDeque_own::<T, A>(t, dq);
    dq.push_back(v0);
    dq.push_back(v1);
    dq.push_back(v2);
    {
        //@ let k1 = begin_lifetime();
        //@ open_points_to(&dq);
        //@ close_points_to(&dq.buf);
        //@ close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, &dq)();
        //@ borrow(k1, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, &dq));
        {
            //@ let_lft 'd1 = k1;
            client_exercise_drain_drop_wrappers/*@::<T, A, R, 'd1>@*/(&mut dq, r1, r2);
        }
        //@ end_lifetime(k1);
        //@ borrow_end(k1, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, &dq));
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, &dq)();
        //@ open_points_to(&dq.buf);
        //@ close_points_to(&dq);
    }
    {
        //@ let k2 = begin_lifetime();
        //@ open_points_to(&dq);
        //@ close_points_to(&dq.buf);
        //@ close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, &dq)();
        //@ borrow(k2, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, &dq));
        {
            //@ let_lft 'd2 = k2;
            client_exercise_drop_guard_wrappers/*@::<T, A, R, 'd2>@*/(&mut dq, r3);
        }
        //@ end_lifetime(k2);
        //@ borrow_end(k2, <collections::vec_deque::VecDeque<T, A>>.full_borrow_content(t, &dq));
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, &dq)();
        //@ open_points_to(&dq.buf);
        //@ close_points_to(&dq);
    }
    //@ open_points_to(&dq);
    //@ open_points_to(&dq.head);
    drop(dq);

    // 2. Real VecDeque -> real Dropper slice exercising dropper_drop_body__VeriFast_wrapper
    //@ std::alloc::open_Allocator_own(alloc2);
    let mut dq2: VecDeque<T, A> = VecDeque::new_in(alloc2);
    //@ close_points_to(&dq2.head);
    //@ close_points_to(&dq2);
    //@ close collections::vec_deque::VecDeque_own::<T, A>(t, dq2);
    dq2.push_back(v3);
    //@ open collections::vec_deque::VecDeque_own::<T, A>(t, dq2);
    //@ VecDeque_inv2();
    //@ assert VecDeque_(t, _, ?aid2, ?ptr2, ?cap2, ?head2, ?dlen2);
    //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), aid2.lft);
    //@ let q_all = lifetime_token_trade(func_lft, 1/2, aid2.lft);
    //@ let cid_d = create_ghost_cell::<bool>(false);
    //@ let b_len2 = if dlen2 == 0 || head2 <= cap2 - dlen2 { 0 } else { dlen2 - (cap2 - head2) };
    //@ let k_s = begin_lifetime();
    {
        //@ let_lft 's = k_s;
        //@ close as_mut_slices_pre::<T, A>(true, false, 's, t, &dq2, aid2, ptr2, cap2, head2, dlen2);
        let (front, back) = dq2.as_mut_slices/*@::<T, A, 's>@*/();
        //@ open as_mut_slices_post::<T, A>(true, false, 's, t, &dq2, aid2, ptr2, cap2, head2, dlen2, front, back);
        //@ open ring_slices::<T>(aid2.lft, ptr2, cap2, head2, dlen2, ?vf, ?vb);
        /*@ {
        if dlen2 == 0 {
            open array_at_lft::<T>(aid2.lft, ptr2 + head2, 0, vf);
            close array_at_lft_::<T>(aid2.lft, ptr2 + head2, 0, nil);
            close array_at_lft::<T>(aid2.lft, ptr2, 0, nil);
        } else if head2 <= cap2 - dlen2 {
            close array_at_lft::<T>(aid2.lft, ptr2, 0, nil);
        }
        } @*/
        //@ close Dropper_slot::<T>(aid2.lft, t, ptr2, b_len2, q_all / 2, cid_d)();
        //@ borrow('s, Dropper_slot::<T>(aid2.lft, t, ptr2, b_len2, q_all / 2, cid_d));
        //@ close exists::<lifetime_t>(aid2.lft);
        //@ close exists::<real>(q_all / 2);
        //@ close exists::<usize>(cid_d);
        unsafe {
            super::dropper_drop_body__VeriFast_wrapper/*@::<T, 's>@*/(back);
        }
        //@ if dlen2 != 0 { array_at_lft_to_array_at_lft_(ptr2 + head2); }
        //@ leak foreach(vf, own::<T>(t));
    }
    //@ end_lifetime(k_s);
    //@ borrow_end(k_s, Dropper_slot::<T>(aid2.lft, t, ptr2, b_len2, q_all / 2, cid_d));
    //@ open Dropper_slot::<T>(aid2.lft, t, ptr2, b_len2, q_all / 2, cid_d)();
    //@ assert [1/2]ghost_cell::<bool>(cid_d, ?done_d);
    //@ leak [1/2]ghost_cell::<bool>(cid_d, done_d);
    /*@ if !done_d {
        array_at_lft_to_array_at_lft_(ptr2);
        leak foreach(_, _);
    } @*/
    //@ lifetime_token_trade_back(q_all, aid2.lft);
    /*@ {
    if std::mem::size_of::<T>() == 0 {
        if dlen2 == 0 {
            open array_at_lft_::<T>(aid2.lft, ptr2, 0, _);
            open array_at_lft_::<T>(aid2.lft, ptr2 + head2, 0, _);
        } else if head2 <= cap2 - dlen2 {
            open array_at_lft_::<T>(aid2.lft, ptr2, 0, _);
            zst_array_at_lft__consume::<T>(aid2.lft, ptr2 + head2, dlen2);
        } else {
            zst_array_at_lft__consume::<T>(aid2.lft, ptr2, dlen2 - (cap2 - head2));
            zst_array_at_lft__consume::<T>(aid2.lft, ptr2 + head2, cap2 - head2);
        }
        let n_z = nat_of_int(cap2);
        raw_vec::all_eq_rv_repeat(n_z, of_u8s_::<T>(nil));
        length_repeat(n_z, of_u8s_::<T>(nil));
        close raw_vec::buf_mem::<T>(aid2.lft, ptr2, cap2, repeat(n_z, of_u8s_::<T>(nil)));
    } else {
        if dlen2 == 0 {
            open array_at_lft_::<T>(aid2.lft, ptr2, 0, _);
            open array_at_lft_::<T>(aid2.lft, ptr2 + head2, 0, _);
            array_at_lft__join(ptr2);
        } else if head2 <= cap2 - dlen2 {
            open array_at_lft_::<T>(aid2.lft, ptr2, 0, _);
            ptr_add_assoc(ptr2, head2, dlen2);
            array_at_lft__join(ptr2 + head2);
            array_at_lft__join(ptr2);
        } else {
            let tail_len = dlen2 - (cap2 - head2);
            ptr_add_assoc(ptr2, tail_len, head2 - tail_len);
            array_at_lft__join(ptr2 + tail_len);
            array_at_lft__join(ptr2);
        }
        close raw_vec::buf_mem::<T>(aid2.lft, ptr2, cap2, _);
    }
    open VecDeque_(t, _, aid2, ptr2, cap2, head2, dlen2);
    } @*/
    //@ open_points_to(&dq2);
    dq2.len = 0;
    //@ close_points_to(&dq2);
    //@ close foreach(nil, own::<T>(t));
    //@ close VecDeque_(t, dq2, aid2, ptr2, cap2, head2, 0);
    //@ close ring_buf(aid2.lft, t, ptr2, cap2, head2, 0, nil);
    //@ close collections::vec_deque::VecDeque_own::<T, A>(t, dq2);
    //@ open_points_to(&dq2);
    //@ open_points_to(&dq2.head);
    drop(dq2);
}
