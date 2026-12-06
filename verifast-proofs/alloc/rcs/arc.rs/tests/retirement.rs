#![no_std]
use core::sync::atomic::{self, AtomicUsize, Ordering::{Acquire, Release}};

/*@
pred_ctor payload(p: *u8)() = *p |-> 37;
pred_ctor header(a: *std::sync::atomic::AtomicUsize, p: *u8, id: i32)() =
    [1/2]ghost_cell::<usize>(id, ?n) &*& std::sync::atomic::word(a, n, nil) &*&
    if n == 1 { payload(p)() } else { true };
fix last(v: usize, ms: list<pred()>, r: std::sync::atomic::reply) -> bool {
    v == 1 && ms == nil && r == std::sync::atomic::Wrote(1)
}
@*/
unsafe fn retire<'a>(a: &'a AtomicUsize, p: *mut u8) -> u8
/*@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, ref_initialized_(a)) &*&
        exists::<i32>(?id) &*& [1/2]ghost_cell::<usize>(id, 1) &*& [_]atomic_space(MaskTop, header(a, p, id)); @*/
/*@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *p |-> 37 &*& result == 37; @*/
/*@ on_unwind_ens false; @*/
{
    /*@ {
        let dec = std::sync::atomic::SubRetiring(True, payload(p));
        let xs = cons(std::sync::atomic::Ticket(id, 1/2, 1), nil);
        produce_lem_ptr_chunk std::sync::atomic::counter_ghop(a, dec, MaskTop, header(a, p, id), xs,
                std::sync::atomic::no_tickets, last)() {
            open std::sync::atomic::tickets(xs);
            open_atomic_space(MaskTop, header(a, p, id));
            open header(a, p, id)();
            merge_fractions ghost_cell::<usize>(id, _);
            assert std::sync::atomic::is_counter_op(?op, _, _, _, _, _);
            close std::sync::atomic::history_word(a, _, _, none);
            op(none);
            open std::sync::atomic::changed(_, _, _, _, _);
            ghost_cell_mutate::<usize>(id, 0);
            close header(a, p, id)();
            close_atomic_space(MaskTop);
            leak [1/2]ghost_cell::<usize>(id, 0);
        };
        close std::sync::atomic::tickets(nil);
        close std::sync::atomic::tickets(xs);
        close True();
        close std::sync::atomic::deposit(True);
        close std::sync::atomic::before(t, a, dec, std::sync::atomic::no_tickets, last);
    } @*/
    let old = a.fetch_sub(1, Release);
    //@ open std::sync::atomic::after(_, _, _, _, _, _);
    //@ open exists::<usize>(_);
    //@ open exists::<list<pred()>>(_);
    //@ open std::sync::atomic::tickets(nil);
    //@ assert old == 1;
    atomic::fence(Acquire);
    //@ open std::sync::atomic::delivered(_);
    //@ open payload(p)();
    //@ leak std::sync::atomic::delivered(_);
    unsafe { *p }
}
