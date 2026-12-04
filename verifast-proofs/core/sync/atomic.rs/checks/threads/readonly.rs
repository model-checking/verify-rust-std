#![no_std]
#![allow(dead_code)]
extern crate platform;

use core::sync::atomic::{AtomicBool, AtomicU32, Ordering};
use platform::threading::{fork_joinable, join, Thread};

/*@
pred_ctor returned_lft(k: lifetime_t, q: real)() = [q]lifetime_token(k);

pred_ctor transfer_bool_ro(k: lifetime_t, q: real, p: *bool, val: bool)(arg: *std::sync::atomic::Atomic<bool>, post: pred()) =
    [q]lifetime_token(k) &*& [_]std::sync::atomic::ro_bool_borrow(k, ref_origin(arg), 1/2, val) &*&
    [_]frac_borrow(k, ref_initialized_(arg)) &*& ref_origin(arg) as *bool == p &*& post == returned_lft(k, q);

pred_ctor transfer_plain_u8(k: lifetime_t, q: real, p: *u8, val: bool)(arg: *u8, post: pred()) =
    arg == p &*& [q]lifetime_token(k) &*& [_]std::sync::atomic::ro_bool_borrow(k, p as *bool, 1/2, val) &*&
    post == returned_lft(k, q);

pred_ctor transfer_u32_ro(k: lifetime_t, q: real, p: *u32, val: u32)(arg: *std::sync::atomic::Atomic<u32>, post: pred()) =
    [q]lifetime_token(k) &*& [_]std::sync::atomic::ro_u32_borrow(k, ref_origin(arg), 1/2, val) &*&
    [_]frac_borrow(k, ref_initialized_(arg)) &*& ref_origin(arg) as *u32 == p &*& post == returned_lft(k, q);

pred_ctor transfer_plain_u32(k: lifetime_t, q: real, p: *u32, val: u32)(arg: *u32, post: pred()) =
    arg == p &*& [q]lifetime_token(k) &*& [_]std::sync::atomic::ro_u32_borrow(k, p, 1/2, val) &*&
    post == returned_lft(k, q);
@*/

unsafe fn ro_bool_worker_true<'a>(slot: &'a AtomicBool)
//@ req [?q]lifetime_token('a) &*& [_]std::sync::atomic::ro_bool_borrow('a, ref_origin(slot), 1/2, true) &*& [_]frac_borrow('a, ref_initialized_(slot));
//@ ens [q]lifetime_token('a);
//@ on_unwind_ens false;
{
    let _seen = slot.load(Ordering::Relaxed);
    // CH7_RO_BOOL_WORKER_A
    let strong = slot.compare_exchange(false, false, Ordering::Relaxed, Ordering::Relaxed);
    //@ open std::result::Result_own::<bool, bool>(currentThread, strong);
    /*@ match strong {
        Result::Ok(v) => {}
        Result::Err(v) => { open bool_own(currentThread, v); assert v == true; }
    } @*/
    let weak = slot.compare_exchange_weak(false, true, Ordering::Relaxed, Ordering::Relaxed);
    //@ open std::result::Result_own::<bool, bool>(currentThread, weak);
    /*@ match weak {
        Result::Ok(v) => {}
        Result::Err(v) => { open bool_own(currentThread, v); assert v == true; }
    } @*/
}

unsafe fn ro_bool_worker_false<'a>(slot: &'a AtomicBool)
//@ req [?q]lifetime_token('a) &*& [_]std::sync::atomic::ro_bool_borrow('a, ref_origin(slot), 1/2, false) &*& [_]frac_borrow('a, ref_initialized_(slot));
//@ ens [q]lifetime_token('a);
//@ on_unwind_ens false;
{
    let _seen = slot.load(Ordering::Relaxed);
    let strong = slot.compare_exchange(true, true, Ordering::Relaxed, Ordering::Relaxed);
    //@ open std::result::Result_own::<bool, bool>(currentThread, strong);
    /*@ match strong {
        Result::Ok(v) => {}
        Result::Err(v) => { open bool_own(currentThread, v); assert v == false; }
    } @*/
    let weak = slot.compare_exchange_weak(true, false, Ordering::Relaxed, Ordering::Relaxed);
    //@ open std::result::Result_own::<bool, bool>(currentThread, weak);
    /*@ match weak {
        Result::Ok(v) => {}
        Result::Err(v) => { open bool_own(currentThread, v); assert v == false; }
    } @*/
}

unsafe fn ro_plain_u8_worker(ptr: *const u8)
//@ req [?q]lifetime_token(?k) &*& [_]std::sync::atomic::ro_bool_borrow(k, ptr as *bool, 1/2, ?val);
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ open std::sync::atomic::ro_bool_borrow(k, ptr as *bool, 1/2, val);
    //@ let fp = open_frac_borrow(k, std::sync::atomic::ro_bool_content(ptr as *bool, 1/2, val), q);
    //@ open [fp]std::sync::atomic::ro_bool_content(ptr as *bool, 1/2, val)();
    let _plain = unsafe { *ptr };
    // CH7_RO_BOOL_WORKER_B
    //@ close [fp]std::sync::atomic::ro_bool_content(ptr as *bool, 1/2, val)();
    //@ close_frac_borrow(fp, std::sync::atomic::ro_bool_content(ptr as *bool, 1/2, val));
}

unsafe fn ro_u32_worker_zero<'a>(slot: &'a AtomicU32)
//@ req [?q]lifetime_token('a) &*& [_]std::sync::atomic::ro_u32_borrow('a, ref_origin(slot), 1/2, 0) &*& [_]frac_borrow('a, ref_initialized_(slot));
//@ ens [q]lifetime_token('a);
//@ on_unwind_ens false;
{
    let _seen = slot.load(Ordering::Relaxed);
    // CH7_RO_U32_WORKER_A
    let strong = slot.compare_exchange(1, 0, Ordering::Relaxed, Ordering::Relaxed);
    //@ open std::result::Result_own::<u32, u32>(currentThread, strong);
    /*@ match strong {
        Result::Ok(v) => {}
        Result::Err(v) => { open u32_own(currentThread, v); assert v == 0; }
    } @*/
    let weak = slot.compare_exchange_weak(1, 2, Ordering::Relaxed, Ordering::Relaxed);
    //@ open std::result::Result_own::<u32, u32>(currentThread, weak);
    /*@ match weak {
        Result::Ok(v) => {}
        Result::Err(v) => { open u32_own(currentThread, v); assert v == 0; }
    } @*/
}

unsafe fn ro_u32_worker_nonzero<'a>(slot: &'a AtomicU32)
//@ req [?q]lifetime_token('a) &*& [_]std::sync::atomic::ro_u32_borrow('a, ref_origin(slot), 1/2, ?val) &*& val != 0 &*& [_]frac_borrow('a, ref_initialized_(slot));
//@ ens [q]lifetime_token('a);
//@ on_unwind_ens false;
{
    let _seen = slot.load(Ordering::Relaxed);
    let strong = slot.compare_exchange(0, 0, Ordering::Relaxed, Ordering::Relaxed);
    //@ open std::result::Result_own::<u32, u32>(currentThread, strong);
    /*@ match strong {
        Result::Ok(v) => {}
        Result::Err(v) => { open u32_own(currentThread, v); assert v == val; }
    } @*/
    let weak = slot.compare_exchange_weak(0, 2, Ordering::Relaxed, Ordering::Relaxed);
    //@ open std::result::Result_own::<u32, u32>(currentThread, weak);
    /*@ match weak {
        Result::Ok(v) => {}
        Result::Err(v) => { open u32_own(currentThread, v); assert v == val; }
    } @*/
}

unsafe fn ro_plain_u32_worker(ptr: *const u32)
//@ req [?q]lifetime_token(?k) &*& [_]std::sync::atomic::ro_u32_borrow(k, ptr, 1/2, ?val);
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ open std::sync::atomic::ro_u32_borrow(k, ptr, 1/2, val);
    //@ let fp = open_frac_borrow(k, std::sync::atomic::ro_u32_content(ptr, 1/2, val), q);
    //@ open [fp]std::sync::atomic::ro_u32_content(ptr, 1/2, val)();
    let _plain = unsafe { *ptr };
    // CH7_RO_U32_WORKER_B
    //@ close [fp]std::sync::atomic::ro_u32_content(ptr, 1/2, val)();
    //@ close_frac_borrow(fp, std::sync::atomic::ro_u32_content(ptr, 1/2, val));
}

#[allow(improper_ctypes_definitions)]
unsafe extern "C" fn fork_ro_bool<'a>(run: unsafe fn(&'a AtomicBool), data: &'a AtomicBool) -> Thread
//@ req [_]platform::threading::is_thread_run_joinable::<&'a std::sync::atomic::Atomic<bool>>(run, ?pre) &*& pre(data, ?post) &*& [_]frac_borrow('a, ref_initialized_(data)) &*& [?s]lifetime_token('a);
//@ ens platform::threading::Thread(result, post) &*& [s]lifetime_token('a);
//@ on_unwind_ens false;
{
    unsafe { fork_joinable(run, data) }
}

#[allow(improper_ctypes_definitions)]
unsafe extern "C" fn fork_plain_u8(run: unsafe fn(*const u8), data: *const u8) -> Thread
//@ req [_]platform::threading::is_thread_run_joinable::<*u8>(run, ?pre) &*& pre(data, ?post);
//@ ens platform::threading::Thread(result, post);
//@ on_unwind_ens false;
{
    unsafe { fork_joinable(run, data) }
}

#[allow(improper_ctypes_definitions)]
unsafe extern "C" fn fork_ro_u32<'a>(run: unsafe fn(&'a AtomicU32), data: &'a AtomicU32) -> Thread
//@ req [_]platform::threading::is_thread_run_joinable::<&'a std::sync::atomic::Atomic<u32>>(run, ?pre) &*& pre(data, ?post) &*& [_]frac_borrow('a, ref_initialized_(data)) &*& [?s]lifetime_token('a);
//@ ens platform::threading::Thread(result, post) &*& [s]lifetime_token('a);
//@ on_unwind_ens false;
{
    unsafe { fork_joinable(run, data) }
}

#[allow(improper_ctypes_definitions)]
unsafe extern "C" fn fork_plain_u32(run: unsafe fn(*const u32), data: *const u32) -> Thread
//@ req [_]platform::threading::is_thread_run_joinable::<*u32>(run, ?pre) &*& pre(data, ?post);
//@ ens platform::threading::Thread(result, post);
//@ on_unwind_ens false;
{
    unsafe { fork_joinable(run, data) }
}

#[allow(improper_ctypes_definitions)]
unsafe extern "C" fn join_ro(thread: Thread)
//@ req platform::threading::Thread(thread, ?post);
//@ ens post();
//@ on_unwind_ens false;
{
    unsafe { join(thread) }
}

// Worker A runs AtomicBool::{load, compare_exchange, compare_exchange_weak} (guaranteed failing)
// while Worker B concurrently reads the exact same byte non-atomically.
// Both draw from a single writable stack slot split via prepare_bool_readonly.
pub unsafe fn bool_readonly_pair(initial: bool) -> (bool, bool)
//@ req true;
//@ ens result.0 == initial &*& result.1 == !initial;
//@ on_unwind_ens false;
{
    let mut storage = initial;
    let p = &raw mut storage;
    let byte = p.cast::<u8>() as *const u8;
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ close writable_bool_slot(p, initial)();
    //@ let k = begin_lifetime();
    //@ borrow(k, writable_bool_slot(p, initial));
    //@ prepare_bool_readonly(p, k, 1/2, initial);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicBool::from_ptr/*@::<'a>@*/(p) };
        let a = if initial {
            /*@
            produce_fn_ptr_chunk platform::threading::thread_run_joinable<&'a std::sync::atomic::Atomic<bool>>(ro_bool_worker_true)(transfer_bool_ro(k, 1/8, p, true))(arg) {
                open transfer_bool_ro(k, 1/8, p, true)(arg, ?post);
                call();
                close returned_lft(k, 1/8)();
            }
            @*/
            //@ close transfer_bool_ro(k, 1/8, p, true)(view, returned_lft(k, 1/8));
            unsafe { fork_ro_bool/*@::<'a>@*/(ro_bool_worker_true, view) }
        } else {
            /*@
            produce_fn_ptr_chunk platform::threading::thread_run_joinable<&'a std::sync::atomic::Atomic<bool>>(ro_bool_worker_false)(transfer_bool_ro(k, 1/8, p, false))(arg) {
                open transfer_bool_ro(k, 1/8, p, false)(arg, ?post);
                call();
                close returned_lft(k, 1/8)();
            }
            @*/
            //@ close transfer_bool_ro(k, 1/8, p, false)(view, returned_lft(k, 1/8));
            unsafe { fork_ro_bool/*@::<'a>@*/(ro_bool_worker_false, view) }
        };
        /*@
        produce_fn_ptr_chunk platform::threading::thread_run_joinable<*u8>(ro_plain_u8_worker)(transfer_plain_u8(k, 1/8, byte, initial))(arg) {
            open transfer_plain_u8(k, 1/8, byte, initial)(arg, ?post);
            call();
            close returned_lft(k, 1/8)();
        }
        @*/
        //@ close transfer_plain_u8(k, 1/8, byte, initial)(byte, returned_lft(k, 1/8));
        let b = unsafe { fork_plain_u8(ro_plain_u8_worker, byte) };
        unsafe { join_ro(b) };
        //@ open returned_lft(k, 1/8)();
        // CH7_RO_BOOL_A_OUTSTANDING
        unsafe { join_ro(a) };
        //@ open returned_lft(k, 1/8)();
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, writable_bool_slot(p, initial));
    //@ open writable_bool_slot(p, initial)();
    let plain = unsafe { *p };
    unsafe { *p = !initial };
    (plain, unsafe { *p })
}

// Worker A runs AtomicU32::{load, compare_exchange, compare_exchange_weak} (guaranteed failing)
// while Worker B concurrently reads the exact same word non-atomically.
// Both draw from a single writable stack slot split via prepare_u32_readonly.
pub unsafe fn u32_readonly_pair(initial: u32) -> (u32, u32)
//@ req std::intrinsics::atomic_align_of::<u32>() == std::mem::align_of::<u32>();
//@ ens result.0 == initial &*& result.1 == 99;
//@ on_unwind_ens false;
{
    let mut storage = initial;
    let p = &raw mut storage;
    let cp = p as *const u32;
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ close writable_u32_slot(p, initial)();
    //@ let k = begin_lifetime();
    //@ borrow(k, writable_u32_slot(p, initial));
    //@ prepare_u32_readonly(p, k, 1/2, initial);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicU32::from_ptr/*@::<'a>@*/(p) };
        let a = if initial == 0 {
            /*@
            produce_fn_ptr_chunk platform::threading::thread_run_joinable<&'a std::sync::atomic::Atomic<u32>>(ro_u32_worker_zero)(transfer_u32_ro(k, 1/8, p, 0))(arg) {
                open transfer_u32_ro(k, 1/8, p, 0)(arg, ?post);
                call();
                close returned_lft(k, 1/8)();
            }
            @*/
            //@ close transfer_u32_ro(k, 1/8, p, 0)(view, returned_lft(k, 1/8));
            unsafe { fork_ro_u32/*@::<'a>@*/(ro_u32_worker_zero, view) }
        } else {
            /*@
            produce_fn_ptr_chunk platform::threading::thread_run_joinable<&'a std::sync::atomic::Atomic<u32>>(ro_u32_worker_nonzero)(transfer_u32_ro(k, 1/8, p, initial))(arg) {
                open transfer_u32_ro(k, 1/8, p, initial)(arg, ?post);
                call();
                close returned_lft(k, 1/8)();
            }
            @*/
            //@ close transfer_u32_ro(k, 1/8, p, initial)(view, returned_lft(k, 1/8));
            unsafe { fork_ro_u32/*@::<'a>@*/(ro_u32_worker_nonzero, view) }
        };
        /*@
        produce_fn_ptr_chunk platform::threading::thread_run_joinable<*u32>(ro_plain_u32_worker)(transfer_plain_u32(k, 1/8, cp, initial))(arg) {
            open transfer_plain_u32(k, 1/8, cp, initial)(arg, ?post);
            call();
            close returned_lft(k, 1/8)();
        }
        @*/
        //@ close transfer_plain_u32(k, 1/8, cp, initial)(cp, returned_lft(k, 1/8));
        let b = unsafe { fork_plain_u32(ro_plain_u32_worker, cp) };
        unsafe { join_ro(b) };
        //@ open returned_lft(k, 1/8)();
        // CH7_RO_U32_A_OUTSTANDING
        unsafe { join_ro(a) };
        //@ open returned_lft(k, 1/8)();
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, writable_u32_slot(p, initial));
    //@ open writable_u32_slot(p, initial)();
    let plain = unsafe { *p };
    unsafe { *p = 99 };
    (plain, unsafe { *p })
}

/*@
pred keep_u8(p: *u8, f: real, v: u8) = [f](*p |-> v);
pred keep_u32(p: *u32, f: real, v: u32) = [f](*p |-> v);
pred_ctor writable_bool_slot(slot: *bool, value: bool)(;) =
    *slot |-> value;

lem prepare_bool_readonly(slot: *bool, k: lifetime_t, af: real, value: bool)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& 0 < af &*& af < 1 &*& full_borrow(k, writable_bool_slot(slot, value));
    ens [q]lifetime_token(k) &*& [_]std::sync::atomic::ro_bool_borrow(k, slot, af, value);
{
    let long = open_full_borrow_strong(k, writable_bool_slot(slot, value), q);
    open writable_bool_slot(slot, value)();
    {
        pred Pre() = 0 < af &*& af < 1 &*& *slot |-> value;
        pred Post() = std::sync::atomic::ro_bool_content(slot, af, value)();
        close Pre();
        produce_lem_ptr_chunk atomic_block(Pre, Post)() {
            open Pre();
            points_to_limits(slot);
            points_to_bool_to_u8(slot);
            if value {} else {}
            close keep_u8(slot as *u8, 1 - af, if value { 1 } else { 0 });
            std::intrinsics::atomic_align_of_u8();
            div_rem_nonneg(slot as usize, 1);
            std::intrinsics::close_atomic_points_to_m(slot as *u8, (std::sync::atomic::is_bool_byte)(if value { 1 } else { 0 }));
            open keep_u8(slot as *u8, 1 - af, if value { 1 } else { 0 });
            close std::sync::atomic::ro_bool_content(slot, af, value)();
            close Post();
        } { perform_atomically(); }
        open Post();
    }
    {
        pred Ctx() = 0 < af &*& af < 1;
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, std::sync::atomic::ro_bool_content(slot, af, value), long, writable_bool_slot(slot, value))() {
            open Ctx();
            open std::sync::atomic::ro_bool_content(slot, af, value)();
            std::intrinsics::open_atomic_points_to(slot as *u8);
            if value {} else {}
            merge_fractions points_to::<u8>(slot as *u8, _);
            points_to_u8_to_bool(slot as *u8);
            close writable_bool_slot(slot, value)();
        } {
            close Ctx();
            close_full_borrow_strong(long, writable_bool_slot(slot, value), std::sync::atomic::ro_bool_content(slot, af, value));
            full_borrow_mono(long, k, std::sync::atomic::ro_bool_content(slot, af, value));
        }
    }
    full_borrow_into_frac(k, std::sync::atomic::ro_bool_content(slot, af, value));
    close std::sync::atomic::ro_bool_borrow(k, slot, af, value);
    leak std::sync::atomic::ro_bool_borrow(k, slot, af, value);
}

pred_ctor writable_u32_slot(slot: *u32, value: u32)(;) =
    *slot |-> value;

lem prepare_u32_readonly(slot: *u32, k: lifetime_t, af: real, value: u32)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& 0 < af &*& af < 1 &*& full_borrow(k, writable_u32_slot(slot, value)) &*&
        slot as usize % std::intrinsics::atomic_align_of::<u32>() == 0;
    ens [q]lifetime_token(k) &*& [_]std::sync::atomic::ro_u32_borrow(k, slot, af, value);
{
    let long = open_full_borrow_strong(k, writable_u32_slot(slot, value), q);
    open writable_u32_slot(slot, value)();
    {
        pred Pre() = 0 < af &*& af < 1 &*& *slot |-> value &*&
            slot as usize % std::intrinsics::atomic_align_of::<u32>() == 0;
        pred Post() = std::sync::atomic::ro_u32_content(slot, af, value)();
        close Pre();
        produce_lem_ptr_chunk atomic_block(Pre, Post)() {
            open Pre();
            points_to_limits(slot);
            close keep_u32(slot, 1 - af, value);
            std::intrinsics::close_atomic_points_to_m(slot, (std::sync::atomic::is_u32_val)(value));
            open keep_u32(slot, 1 - af, value);
            close std::sync::atomic::ro_u32_content(slot, af, value)();
            close Post();
        } { perform_atomically(); }
        open Post();
    }
    {
        pred Ctx() = 0 < af &*& af < 1;
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, std::sync::atomic::ro_u32_content(slot, af, value), long, writable_u32_slot(slot, value))() {
            open Ctx();
            open std::sync::atomic::ro_u32_content(slot, af, value)();
            std::intrinsics::open_atomic_points_to(slot);
            merge_fractions points_to::<u32>(slot, _);
            close writable_u32_slot(slot, value)();
        } {
            close Ctx();
            close_full_borrow_strong(long, writable_u32_slot(slot, value), std::sync::atomic::ro_u32_content(slot, af, value));
            full_borrow_mono(long, k, std::sync::atomic::ro_u32_content(slot, af, value));
        }
    }
    full_borrow_into_frac(k, std::sync::atomic::ro_u32_content(slot, af, value));
    close std::sync::atomic::ro_u32_borrow(k, slot, af, value);
    leak std::sync::atomic::ro_u32_borrow(k, slot, af, value);
}
@*/
