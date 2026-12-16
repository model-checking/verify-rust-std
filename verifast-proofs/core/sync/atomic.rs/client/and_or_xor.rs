
// A second small client, not part of the library: it shows that `atomic_and`, `atomic_or` and `atomic_xor` can be called the way
// `AtomicBool::fetch_and`, `fetch_or` and `fetch_xor` call them, on the byte of a bool, which has to stay 0 or 1. `verify.sh` adds it,
// with `after_panic.rs`, to the end of a copy of `verified/sync/atomic.rs`.
//
// The caller proves that the operation keeps the invariant `is_bit` with the three rules `atomic_and_value_bit`, `atomic_or_value_bit`
// and `atomic_xor_value_bit` (approved by Tony on 2026-12-07 at 23:31, in VeriFast's `bin/rust/std/lib.rsspec`). Callers that would
// break the byte, use the wrong rule, or prove nothing are refused: see `../atomic.rs-negative/mutants/C-*.patch`.

/*@

fix is_bit(v: u8) -> bool { v == 0 || v == 1 }

@*/

// As in AtomicBool::fetch_and, fetch_or and fetch_xor: `val as u8` on the bool's byte.
unsafe fn bool_fetch_and(b: *mut u8, val: bool, order: Ordering) -> bool
//@ req [?f]std::intrinsics::atomic_points_to::<u8>(b, 1, is_bit);
//@ ens [f]std::intrinsics::atomic_points_to::<u8>(b, 1, is_bit);
//@ on_unwind_ens false;
{
    /*@
    produce_lem_ptr_chunk std::intrinsics::atomic_op_keeps<u8, u8>(std::intrinsics::atomic_and_value, is_bit, if val { 1 } else { 0 })(old) {
        std::intrinsics::atomic_and_value_bit(old, if val { 1 } else { 0 });
    };
    @*/
    //@ leak std::intrinsics::is_atomic_op_keeps::<u8, u8>(_, _, _, _);
    unsafe { atomic_and(b, val as u8, order) != 0 }
}

unsafe fn bool_fetch_or(b: *mut u8, val: bool, order: Ordering) -> bool
//@ req [?f]std::intrinsics::atomic_points_to::<u8>(b, 1, is_bit);
//@ ens [f]std::intrinsics::atomic_points_to::<u8>(b, 1, is_bit);
//@ on_unwind_ens false;
{
    /*@
    produce_lem_ptr_chunk std::intrinsics::atomic_op_keeps<u8, u8>(std::intrinsics::atomic_or_value, is_bit, if val { 1 } else { 0 })(old) {
        std::intrinsics::atomic_or_value_bit(old, if val { 1 } else { 0 });
    };
    @*/
    //@ leak std::intrinsics::is_atomic_op_keeps::<u8, u8>(_, _, _, _);
    unsafe { atomic_or(b, val as u8, order) != 0 }
}

unsafe fn bool_fetch_xor(b: *mut u8, val: bool, order: Ordering) -> bool
//@ req [?f]std::intrinsics::atomic_points_to::<u8>(b, 1, is_bit);
//@ ens [f]std::intrinsics::atomic_points_to::<u8>(b, 1, is_bit);
//@ on_unwind_ens false;
{
    /*@
    produce_lem_ptr_chunk std::intrinsics::atomic_op_keeps<u8, u8>(std::intrinsics::atomic_xor_value, is_bit, if val { 1 } else { 0 })(old) {
        std::intrinsics::atomic_xor_value_bit(old, if val { 1 } else { 0 });
    };
    @*/
    //@ leak std::intrinsics::is_atomic_op_keeps::<u8, u8>(_, _, _, _);
    unsafe { atomic_xor(b, val as u8, order) != 0 }
}

// The whole way: an ordinary bool becomes an atomic byte, the three operations run on it, and it is an ordinary bool again, whose
// value is a valid bool (reading it is allowed).
unsafe fn bool_round_trip(p: *mut bool) -> bool
//@ req *p |-> ?v;
//@ ens *p |-> _;
//@ on_unwind_ens false;
{
    //@ points_to_bool_to_u8(p);
    //@ let b = p as *u8;
    //@ std::intrinsics::atomic_align_of_u8();
    //@ div_rem_nonneg(b as usize, 1);
    /*@
    {
        pred Pre() = *b |-> ?w &*& w == 0 || w == 1;
        pred Post() = std::intrinsics::atomic_points_to::<u8>(b, 1, is_bit);
        produce_lem_ptr_chunk atomic_block(Pre, Post)() {
            open Pre();
            std::intrinsics::close_atomic_points_to_m::<u8>(b, is_bit);
            close Post();
        } {
            close Pre();
            perform_atomically();
            open Post();
        }
    }
    @*/
    bool_fetch_and(p as *mut u8, true, SeqCst);
    bool_fetch_or(p as *mut u8, false, Relaxed);
    bool_fetch_xor(p as *mut u8, true, AcqRel);
    //@ std::intrinsics::open_atomic_points_to(b);
    //@ points_to_u8_to_bool(b);
    *p
}

// Integers and raw pointers, as before: every value is allowed, and nothing more has to be proved.
unsafe fn int_and_or_xor<T: Copy, U: Copy>(p: *mut T, val: U) -> T
//@ req [?f]std::intrinsics::atomic_points_to(p, 1, std::intrinsics::atomic_inv_true);
//@ ens [f]std::intrinsics::atomic_points_to(p, 1, std::intrinsics::atomic_inv_true);
//@ on_unwind_ens false;
{
    unsafe {
        atomic_or(p, val, Release);
        atomic_xor(p, val, Acquire);
        atomic_and(p, val, SeqCst)
    }
}
