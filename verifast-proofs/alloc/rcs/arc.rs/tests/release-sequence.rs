#![no_std]
use core::sync::atomic::{self, AtomicUsize, Ordering::{Acquire, Relaxed, Release}};
/*@
pred_ctor payload(p: *u8)() = *p |-> 17;
pred_ctor mailbox(a: *std::sync::atomic::AtomicUsize, p: *u8, id: i32)() =
    exists::<usize>(?v) &*& (v == 0 || v == 1) &*&
    [1/2]ghost_cell::<usize>(id, ?used) &*& (used == 1 || used == 0 && v == 0) &*&
    std::sync::atomic::release_seq_era(a, _, _) &*& std::sync::atomic::word(a, v, if v == 1 { cons(payload(p), nil) } else { nil });
lem start(a: *std::sync::atomic::AtomicUsize, p: *u8) -> i32
    req std::sync::atomic::word(a, 0, nil) &*& std::sync::atomic::release_seq_era(a, _, _);
    ens [_]atomic_space(MaskTop, mailbox(a, p, result)) &*& [1/2]ghost_cell::<usize>(result, 0);
{
    let id = create_ghost_cell::<usize>(0);
    close exists::<usize>(0);
    close mailbox(a, p, id)();
    create_atomic_space(MaskTop, mailbox(a, p, id));
    leak atomic_space(MaskTop, mailbox(a, p, id));
    return id;
}
fix empty_tickets(r: std::sync::atomic::reply) -> list<std::sync::atomic::ticket> { nil }
fix published(v: usize, ms: list<pred()>, r: std::sync::atomic::reply) -> bool { true }
fix reclaim_out(p: *u8, v: usize, ms: list<pred()>, r: std::sync::atomic::reply) -> bool {
    ms == if v == 1 { cons(payload(p), nil) } else { nil } &&
    (v == 1 && r == std::sync::atomic::Wrote(1) || v == 0 && r == std::sync::atomic::Miss(0))
}
@*/
unsafe fn publish<'a>(a: &'a AtomicUsize, p: *mut u8)
/*@ req [?q]lifetime_token('a) &*& thread_token(?t) &*& [_]frac_borrow('a, ref_initialized_(a)) &*&
        exists::<i32>(?id) &*& [_]atomic_space(MaskTop, mailbox(a, p, id)) &*&
        [1/2]ghost_cell::<usize>(id, 0) &*& *p |-> 17; @*/
/*@ ens [q]lifetime_token('a) &*& thread_token(t); @*/
/*@ on_unwind_ens false; @*/
{
    /*@ {
        produce_lem_ptr_chunk std::sync::atomic::counter_ghop(
            a, std::sync::atomic::StoreRelease(1, payload(p)), MaskTop, mailbox(a, p, id),
            cons(std::sync::atomic::Ticket(id, 1/2, 0), nil), empty_tickets, published)() {
            open std::sync::atomic::tickets(_);
            open_atomic_space(MaskTop, mailbox(a, p, id));
            open mailbox(a, p, id)();
            open exists::<usize>(?v);
            merge_fractions ghost_cell::<usize>(id, _);
            ghost_cell_mutate::<usize>(id, 1);
            assert std::sync::atomic::is_counter_op(?op, _, _, _, _, _);
            close std::sync::atomic::history_word(a, _, _, none);
            op(none);
            open std::sync::atomic::changed(_, _, _, _, _);
            close exists::<usize>(1);
            close mailbox(a, p, id)();
            close_atomic_space(MaskTop);
            leak [1/2]ghost_cell::<usize>(id, 1);
        };
        close std::sync::atomic::tickets(nil);
        close std::sync::atomic::tickets(cons(std::sync::atomic::Ticket(id, 1/2, 0), nil));
        close payload(p)();
        close std::sync::atomic::deposit(payload(p));
        close std::sync::atomic::before(t, a, std::sync::atomic::StoreRelease(1, payload(p)), empty_tickets, published);
    } @*/
    //@ close std::sync::atomic::store_thread(t, a, 1, none);
    //@ close exists::<option<std::sync::atomic::unlock_read>>(none);
    a.store(1, Release);
    //@ open std::sync::atomic::stored_thread(t, a, _, none);
    //@ open std::sync::atomic::after(_, _, _, _, _, _);
    //@ open exists::<usize>(_);
    //@ open exists::<list<pred()>>(_);
    //@ open std::sync::atomic::tickets(nil);
}
unsafe fn take<'a>(a: &'a AtomicUsize, p: *mut u8) -> bool
/*@ req [?q]lifetime_token('a) &*& thread_token(?t) &*& [_]frac_borrow('a, ref_initialized_(a)) &*&
        exists::<i32>(?id) &*& [_]atomic_space(MaskTop, mailbox(a, p, id)); @*/
/*@ ens [q]lifetime_token('a) &*& thread_token(t) &*& if result { *p |-> 17 } else { true }; @*/
/*@ on_unwind_ens false; @*/
{
    /*@ {
        produce_lem_ptr_chunk std::sync::atomic::counter_ghop(
            a, std::sync::atomic::TakeRelaxed, MaskTop, mailbox(a, p, id), nil, empty_tickets, (reclaim_out)(p))() {
            open std::sync::atomic::tickets(nil);
            open_atomic_space(MaskTop, mailbox(a, p, id));
            open mailbox(a, p, id)();
            open exists::<usize>(?v);
            assert std::sync::atomic::is_counter_op(?op, _, _, _, _, _);
            close std::sync::atomic::history_word(a, _, _, none);
            op(none);
            open std::sync::atomic::changed(_, _, _, _, ?r);
            close exists::<usize>(0);
            close mailbox(a, p, id)();
            close_atomic_space(MaskTop);
            close std::sync::atomic::tickets(nil);
        };
        close std::sync::atomic::tickets(nil);
        close std::sync::atomic::before(t, a, std::sync::atomic::TakeRelaxed, empty_tickets, (reclaim_out)(p));
    } @*/
    //@ close exists::<option<std::sync::atomic::unlock_read>>(none);
    let res = a.compare_exchange(1, 0, Relaxed, Relaxed);
    //@ open std::sync::atomic::after(_, _, _, ?r, _, _);
    //@ open std::sync::atomic::cas_return(_, _);
    //@ open exists::<usize>(?v);
    //@ open exists::<list<pred()>>(?ms);
    //@ open std::sync::atomic::tickets(nil);
    if res.is_ok() {
        atomic::fence(Acquire);
        //@ open std::sync::atomic::delivered(_);
        //@ open std::sync::atomic::delivered(nil);
        //@ open payload(p)();
        unsafe { *p == 17 }
    } else {
        false
    }
}
