#![no_std]
#![allow(dead_code)]
extern crate platform;

use core::sync::atomic::{AtomicBool, Ordering};
use platform::threading::{fork_joinable, join, Thread};

/*@
pred_ctor returned(k: lifetime_t, q: real)() = [q]lifetime_token(k);
pred_ctor transfer(k: lifetime_t, q: real, p: *bool)(arg: *std::sync::atomic::Atomic<bool>, post: pred()) =
    [q]lifetime_token(k) &*& [_]frac_borrow(k, std::sync::atomic::bool_slot_content(ref_origin(arg))) &*&
    [_]frac_borrow(k, ref_initialized_(arg)) &*& ref_origin(arg) as *bool == p &*& post == returned(k, q);
@*/

unsafe fn write_true<'a>(slot: &'a AtomicBool)
//@ req [?q]lifetime_token('a) &*& [_]frac_borrow('a, std::sync::atomic::bool_slot_content(ref_origin(slot))) &*& [_]frac_borrow('a, ref_initialized_(slot));
//@ ens [q]lifetime_token('a);
//@ on_unwind_ens false;
{
    slot.store(true, Ordering::Relaxed);
    let _ = slot.fetch_nand(true, Ordering::Relaxed);
}

unsafe fn write_false<'a>(slot: &'a AtomicBool)
//@ req [?q]lifetime_token('a) &*& [_]frac_borrow('a, std::sync::atomic::bool_slot_content(ref_origin(slot))) &*& [_]frac_borrow('a, ref_initialized_(slot));
//@ ens [q]lifetime_token('a);
//@ on_unwind_ens false;
{
    let _ = slot.fetch_and(false, Ordering::Relaxed);
}

unsafe fn read_value<'a>(slot: &'a AtomicBool)
//@ req [?q]lifetime_token('a) &*& [_]frac_borrow('a, std::sync::atomic::bool_slot_content(ref_origin(slot))) &*& [_]frac_borrow('a, ref_initialized_(slot));
//@ ens [q]lifetime_token('a);
//@ on_unwind_ens false;
{
    let _value = slot.load(Ordering::Relaxed);
}

#[allow(improper_ctypes_definitions)]
unsafe extern "C" fn fork_bool<'a>(run: unsafe fn(&'a AtomicBool), data: &'a AtomicBool) -> Thread
//@ req [_]platform::threading::is_thread_run_joinable::<&'a std::sync::atomic::Atomic<bool>>(run, ?pre) &*& pre(data, ?post) &*& [_]frac_borrow('a, ref_initialized_(data)) &*& [?s]lifetime_token('a);
//@ ens platform::threading::Thread(result, post) &*& [s]lifetime_token('a);
//@ on_unwind_ens false;
{
    unsafe { fork_joinable(run, data) }
}

#[allow(improper_ctypes_definitions)]
unsafe extern "C" fn join_bool(thread: Thread)
//@ req platform::threading::Thread(thread, ?post);
//@ ens post();
//@ on_unwind_ens false;
{
    unsafe { join(thread) }
}

#[repr(C)]
struct Fields { value: bool, spare: u8 }

const _: () = assert!(core::mem::offset_of!(Fields, spare) == 1);

// Mode 0 runs two writers, mode 1 runs a writer and a reader, and the
// remaining modes run two readers. All modes send the very same reference.
pub unsafe fn bool_pair(mode: u8, initial: bool) -> (bool, u8)
//@ req true;
//@ ens (result.1 == 0 || result.1 == 1) &*& (result.0 == (result.1 == 1));
//@ on_unwind_ens false;
{
    let mut fields = Fields { value: initial, spare: 73 };
    let base = &raw mut fields;
    let p = &raw mut fields.value;
    let spare = &raw mut fields.spare;
    let byte = p.cast::<u8>();
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ close ordinary_bool(p)();
    //@ let k = begin_lifetime();
    //@ borrow(k, ordinary_bool(p));
    //@ prepare_bool(p, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicBool::from_ptr/*@::<'a>@*/(p) };
        let a = if mode < 2 {
            /*@
            produce_fn_ptr_chunk platform::threading::thread_run_joinable<&'a std::sync::atomic::Atomic<bool>>(write_true)(transfer(k, 1/8, p))(arg) {
                open transfer(k, 1/8, p)(arg, ?post);
                call();
                close returned(k, 1/8)();
            }
            @*/
            //@ close transfer(k, 1/8, p)(view, returned(k, 1/8));
            unsafe { fork_bool/*@::<'a>@*/(write_true, view) }
        } else {
            /*@
            produce_fn_ptr_chunk platform::threading::thread_run_joinable<&'a std::sync::atomic::Atomic<bool>>(read_value)(transfer(k, 1/8, p))(arg) {
                open transfer(k, 1/8, p)(arg, ?post);
                call();
                close returned(k, 1/8)();
            }
            @*/
            //@ close transfer(k, 1/8, p)(view, returned(k, 1/8));
            unsafe { fork_bool/*@::<'a>@*/(read_value, view) }
        };
        let b = if mode == 0 {
            /*@
            produce_fn_ptr_chunk platform::threading::thread_run_joinable<&'a std::sync::atomic::Atomic<bool>>(write_false)(transfer(k, 1/8, p))(arg) {
                open transfer(k, 1/8, p)(arg, ?post);
                call();
                close returned(k, 1/8)();
            }
            @*/
            //@ close transfer(k, 1/8, p)(view, returned(k, 1/8));
            unsafe { fork_bool/*@::<'a>@*/(write_false, view) }
        } else {
            /*@
            produce_fn_ptr_chunk platform::threading::thread_run_joinable<&'a std::sync::atomic::Atomic<bool>>(read_value)(transfer(k, 1/8, p))(arg) {
                open transfer(k, 1/8, p)(arg, ?post);
                call();
                close returned(k, 1/8)();
            }
            @*/
            //@ close transfer(k, 1/8, p)(view, returned(k, 1/8));
            unsafe { fork_bool/*@::<'a>@*/(read_value, view) }
        };
        unsafe { join_bool(a) };
        //@ open returned(k, 1/8)();
        // CH7_B_OUTSTANDING
        let separate = unsafe { *spare };
        //@ assert separate == 73;
        unsafe { *spare = 85 };
        unsafe { join_bool(b) };
        //@ open returned(k, 1/8)();
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, ordinary_bool(p));
    //@ open ordinary_bool(p)();
    let recovered = unsafe { *p };
    //@ points_to_bool_to_u8(p);
    let encoding = unsafe { *byte };
    //@ if recovered {} else {}
    //@ assert encoding == if recovered { 1 } else { 0 };
    //@ points_to_u8_to_bool(byte);
    unsafe { *p = initial };
    //@ close Fields_value_(base, _);
    //@ close Fields_spare_(base, _);
    (recovered, encoding)
}
/*@
pred_ctor ordinary_bool(slot: *bool)(;) = *slot |-> ?value;

lem prepare_bool(slot: *bool, k: lifetime_t)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& full_borrow(k, ordinary_bool(slot));
    ens [q]lifetime_token(k) &*& [_]frac_borrow(k, std::sync::atomic::bool_slot_content(slot));
{
    let long = open_full_borrow_strong(k, ordinary_bool(slot), q);
    open ordinary_bool(slot)();
    {
        pred Pre() = *slot |-> ?value;
        pred Post() = std::sync::atomic::bool_slot_content(slot)();
        close Pre();
        produce_lem_ptr_chunk atomic_block(Pre, Post)() {
            open Pre();
            assert *slot |-> ?value;
            points_to_limits(slot);
            points_to_bool_to_u8(slot);
            if value {} else {}
            std::intrinsics::atomic_align_of_u8();
            div_rem_nonneg(slot as usize, 1);
            std::intrinsics::close_atomic_points_to_m(slot as *u8, std::sync::atomic::valid_bool_byte);
            close std::sync::atomic::bool_slot_content(slot)();
            close Post();
        } { perform_atomically(); }
        open Post();
    }
    {
        pred Ctx() = true;
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, std::sync::atomic::bool_slot_content(slot), long, ordinary_bool(slot))() {
            open Ctx();
            open std::sync::atomic::bool_slot_content(slot)();
            std::intrinsics::open_atomic_points_to(slot as *u8);
            points_to_u8_to_bool(slot as *u8);
            close ordinary_bool(slot)();
        } {
            close Ctx();
            close_full_borrow_strong(long, ordinary_bool(slot), std::sync::atomic::bool_slot_content(slot));
            full_borrow_mono(long, k, std::sync::atomic::bool_slot_content(slot));
        }
    }
    full_borrow_into_frac(k, std::sync::atomic::bool_slot_content(slot));
}
@*/
