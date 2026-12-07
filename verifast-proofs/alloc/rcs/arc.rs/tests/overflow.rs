#![no_std]
#![feature(abort_immediate)]
use core::sync::atomic::{AtomicUsize, Ordering::Relaxed};

/*@
pred_ctor counted(a: *std::sync::atomic::AtomicUsize, id: i32)() =
    [1/2]ghost_cell::<usize>(id, ?v) &*& std::sync::atomic::word(a, v, nil);
fix empty_out(r: std::sync::atomic::reply) -> list<std::sync::atomic::ticket> { nil }
fix incremented(n: usize, v: usize, ms: list<pred()>, r: std::sync::atomic::reply) -> bool {
    v == n && r == std::sync::atomic::Wrote(n)
}
@*/
unsafe fn increment<'a>(a: &'a AtomicUsize) -> usize
/*@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, ref_initialized_(a)) &*&
        exists::<i32>(?id) &*& [1/2]ghost_cell::<usize>(id, ?n) &*&
        0 <= n &*& n <= isize::MAX + 1 &*& [_]atomic_space(MaskTop, counted(a, id)); @*/
/*@ ens thread_token(t) &*& [q]lifetime_token('a) &*&
        result == n &*& result <= isize::MAX; @*/
/*@ on_unwind_ens false; @*/
{
    /*@ {
        produce_lem_ptr_chunk std::sync::atomic::increment_ghop(t, a, none,
                MaskTop, counted(a, id), cons(std::sync::atomic::Ticket(id, 1/2, n), nil),
                empty_out, (incremented)(n))() {
            open std::sync::atomic::tickets(_);
            open_atomic_space(MaskTop, counted(a, id));
            open counted(a, id)();
            merge_fractions ghost_cell::<usize>(id, _);
            close std::sync::atomic::abort_window(a, 0);
            assert std::sync::atomic::is_increment_op(?op, _, _, _, _);
            close std::sync::atomic::history_word(a, _, _, none);
            op(none);
            open std::sync::atomic::abort_window(a, 0);
            if n > isize::MAX { leak std::sync::atomic::in_flight_increment(a, t); }
            ghost_cell_mutate::<usize>(id, std::sync::atomic::add_one(n));
            close counted(a, id)();
            close_atomic_space(MaskTop);
            leak [1/2]ghost_cell::<usize>(id, _);
        };
        close std::sync::atomic::tickets(nil);
        close std::sync::atomic::tickets(cons(std::sync::atomic::Ticket(id, 1/2, n), nil));
        close std::sync::atomic::before(t, a, std::sync::atomic::AddRelaxed, empty_out, (incremented)(n));
    } @*/
    let old = a.fetch_add(1, Relaxed);
    //@ open std::sync::atomic::after(_, _, _, _, _, _);
    //@ open exists::<usize>(_);
    //@ open exists::<list<pred()>>(_);
    //@ open std::sync::atomic::tickets(nil);
    if old > isize::MAX as usize {
        core::process::abort_immediate();
    }
    old
}
