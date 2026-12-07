#![no_std]
use core::sync::atomic::{AtomicUsize, Ordering::{Acquire, Relaxed}};

/*@
pred_ctor zero_counter(a: *std::sync::atomic::AtomicUsize)() = std::sync::atomic::word(a, 0, nil);
fix empty(r: std::sync::atomic::reply) -> list<std::sync::atomic::ticket> { nil }
fix zero_result(v: usize, ms: list<pred()>, r: std::sync::atomic::reply) -> bool {
    v == 0 && ms == nil && (r == std::sync::atomic::Wrote(0) || r == std::sync::atomic::Miss(0))
}
@*/
unsafe fn try_zero<'a>(a: &'a AtomicUsize) -> Result<usize, usize>
/*@ req [?q]lifetime_token('a) &*& thread_token(?t) &*& [_]frac_borrow('a, ref_initialized_(a)) &*&
        [_]atomic_space(MaskTop, zero_counter(a)); @*/
/*@ ens [q]lifetime_token('a) &*& thread_token(t) &*&
        (result == std::result::Result::Ok(0) || result == std::result::Result::Err(0)); @*/
/*@ on_unwind_ens false; @*/
{
    /*@ {
        produce_lem_ptr_chunk std::sync::atomic::counter_ghop(a,
                std::sync::atomic::CasAcquire(0, 0, true), MaskTop, zero_counter(a), nil, empty, zero_result)() {
            open_atomic_space(MaskTop, zero_counter(a));
            open zero_counter(a)();
            assert std::sync::atomic::is_counter_op(?op, _, _, _, _, _);
            close std::sync::atomic::history_word(a, _, _, none);
            op(none);
            open std::sync::atomic::changed(_, _, _, _, _);
            close zero_counter(a)();
            close_atomic_space(MaskTop);
        };
        close std::sync::atomic::tickets(nil);
        close std::sync::atomic::before(t, a, std::sync::atomic::CasAcquire(0, 0, true), empty, zero_result);
    } @*/
    /*@ assert std::sync::atomic::before(?thread, ?site, std::sync::atomic::CasAcquire(0, 0, true), ?out, ?post); @*/
    /*@ close exists::<bool>(false); @*/
    /*@ close std::sync::atomic::weak_before(thread, site, 0, 0, std::sync::atomic::CasAcquire(0, 0, true), out, post); @*/
    let result = a.compare_exchange_weak(0, 0, Acquire, Relaxed);
    //@ open std::sync::atomic::after(_, _, _, ?r, _, _);
    //@ open std::sync::atomic::cas_return(_, _);
    //@ open exists::<usize>(?v);
    //@ open exists::<list<pred()>>(?ms);
    //@ open std::sync::atomic::tickets(nil);
    //@ if r == std::sync::atomic::Wrote(v) { open std::sync::atomic::delivered(nil); }
    result
}
