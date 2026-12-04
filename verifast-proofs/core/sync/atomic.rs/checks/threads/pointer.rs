#![no_std]
#![allow(dead_code)]
extern crate platform;

use core::sync::atomic::{AtomicPtr, Ordering};
use platform::threading::{fork_joinable, join, Thread};

/*@
pred_ctor returned(k: lifetime_t, q: real)() = [q]lifetime_token(k);

pred_ctor transfer(k: lifetime_t, q: real, slot: **u8)(arg: *std::sync::atomic::Atomic<*u8>, post: pred()) =
    [q]lifetime_token(k) &*& [_]frac_borrow(k, std::sync::atomic::thread_pointer_content::<u8>(ref_origin(arg))) &*&
    [_]frac_borrow(k, ref_initialized_(arg)) &*& ref_origin(arg) as pointer == slot as pointer &*& post == returned(k, q);
@*/

unsafe fn compare_null<'a>(slot: &'a AtomicPtr<u8>)
//@ req [?q]lifetime_token('a) &*& [_]frac_borrow('a, std::sync::atomic::thread_pointer_content::<u8>(ref_origin(slot))) &*& [_]frac_borrow('a, ref_initialized_(slot));
//@ ens [q]lifetime_token('a);
//@ on_unwind_ens false;
{
    let _ = slot.swap(0 as *mut u8, Ordering::Relaxed);
    let value = slot as *const AtomicPtr<u8> as *mut u8;
    let outcome = slot.compare_exchange(0 as *mut u8, value, Ordering::Relaxed, Ordering::Relaxed);
    //@ open std::result::Result_own::<*u8, *u8>(currentThread, outcome);
    /*@ match outcome {
        Result::Ok(v) => { open raw_ptr_own::<u8>()(currentThread, v); }
        Result::Err(v) => { open raw_ptr_own::<u8>()(currentThread, v); }
    } @*/
}

unsafe fn compare_own_address<'a>(slot: &'a AtomicPtr<u8>)
//@ req [?q]lifetime_token('a) &*& [_]frac_borrow('a, std::sync::atomic::thread_pointer_content::<u8>(ref_origin(slot))) &*& [_]frac_borrow('a, ref_initialized_(slot));
//@ ens [q]lifetime_token('a);
//@ on_unwind_ens false;
{
    let value = slot as *const AtomicPtr<u8> as *mut u8;
    let outcome = slot.compare_exchange_weak(value, 0 as *mut u8, Ordering::Relaxed, Ordering::Relaxed);
    //@ open std::result::Result_own::<*u8, *u8>(currentThread, outcome);
    /*@ match outcome {
        Result::Ok(v) => { open raw_ptr_own::<u8>()(currentThread, v); }
        Result::Err(v) => { open raw_ptr_own::<u8>()(currentThread, v); }
    } @*/
}

#[allow(improper_ctypes_definitions)]
unsafe extern "C" fn fork_pointer<'a>(run: unsafe fn(&'a AtomicPtr<u8>), data: &'a AtomicPtr<u8>) -> Thread
//@ req [_]platform::threading::is_thread_run_joinable::<&'a std::sync::atomic::Atomic<*u8>>(run, ?pre) &*& pre(data, ?post) &*& [_]frac_borrow('a, ref_initialized_(data)) &*& [?s]lifetime_token('a);
//@ ens platform::threading::Thread(result, post) &*& [s]lifetime_token('a);
//@ on_unwind_ens false;
{
    unsafe { fork_joinable(run, data) }
}

#[allow(improper_ctypes_definitions)]
unsafe extern "C" fn join_pointer(thread: Thread)
//@ req platform::threading::Thread(thread, ?post);
//@ ens post();
//@ on_unwind_ens false;
{
    unsafe { join(thread) }
}

#[repr(C)]
struct Fields { value: *mut u8, spare: u8 }
const _: () = {
    assert!(core::mem::size_of::<AtomicPtr<u8>>() == core::mem::size_of::<*mut u8>());
    assert!(core::mem::align_of::<AtomicPtr<u8>>() == core::mem::align_of::<*mut u8>());
    assert!(core::mem::offset_of!(Fields, spare) == core::mem::size_of::<*mut u8>());
};

pub unsafe fn pointer_pair(initial: *mut u8) -> (bool, bool)
//@ req std::intrinsics::atomic_align_of::<*u8>() == std::mem::align_of::<*u8>();
//@ ens result.1 == true;
//@ on_unwind_ens false;
{
    let mut fields = Fields { value: initial, spare: 73 };
    let base = &raw mut fields;
    let p = &raw mut fields.value;
    let spare = &raw mut fields.spare;
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ close ordinary_slot::<u8>(p)();
    //@ let k = begin_lifetime();
    //@ borrow(k, ordinary_slot::<u8>(p));
    //@ prepare_slot(p, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicPtr::<u8>::from_ptr/*@::<_, 'a>@*/(p) };
        /*@
        produce_fn_ptr_chunk platform::threading::thread_run_joinable<&'a std::sync::atomic::Atomic<*u8>>(compare_null)(transfer(k, 1/8, p))(arg) {
            open transfer(k, 1/8, p)(arg, ?post);
            call();
            close returned(k, 1/8)();
        }
        @*/
        //@ close transfer(k, 1/8, p)(view, returned(k, 1/8));
        let a = unsafe { fork_pointer/*@::<'a>@*/(compare_null, view) };
        /*@
        produce_fn_ptr_chunk platform::threading::thread_run_joinable<&'a std::sync::atomic::Atomic<*u8>>(compare_own_address)(transfer(k, 1/8, p))(arg) {
            open transfer(k, 1/8, p)(arg, ?post);
            call();
            close returned(k, 1/8)();
        }
        @*/
        //@ close transfer(k, 1/8, p)(view, returned(k, 1/8));
        let b = unsafe { fork_pointer/*@::<'a>@*/(compare_own_address, view) };
        unsafe { join_pointer(a) };
        //@ open returned(k, 1/8)();
        // CH7_B_OUTSTANDING
        let separate = unsafe { *spare };
        //@ assert separate == 73;
        unsafe { *spare = 85 };
        unsafe { join_pointer(b) };
        //@ open returned(k, 1/8)();
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, ordinary_slot::<u8>(p));
    //@ open ordinary_slot::<u8>(p)();
    let observed = unsafe { *p };
    let worker_value = observed == initial || observed == 0 as *mut u8 || observed == p as *mut u8;
    unsafe { *p = initial };
    let recovered = unsafe { *p };
    //@ close Fields_value_(base, _);
    //@ close Fields_spare_(base, _);
    (worker_value, recovered == initial)
}
/*@
pred_ctor ordinary_slot<T>(slot: **T)(;) = *slot |-> ?value;

lem prepare_slot<T: ?Sized>(slot: **T, k: lifetime_t)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& full_borrow(k, ordinary_slot::<T>(slot)) &*&
        slot as usize % std::intrinsics::atomic_align_of::<*T>() == 0;
    ens [q]lifetime_token(k) &*& [_]frac_borrow(k, std::sync::atomic::thread_pointer_content::<T>(slot));
{
    let long = open_full_borrow_strong(k, ordinary_slot::<T>(slot), q);
    open ordinary_slot::<T>(slot)();
    {
        pred Pre() = *slot |-> ?value;
        pred Post() = std::sync::atomic::thread_pointer_content::<T>(slot)();
        close Pre();
        produce_lem_ptr_chunk atomic_block(Pre, Post)() {
            open Pre();
            std::intrinsics::close_atomic_points_to_m(slot, std::sync::atomic::accepts_pointer);
            close std::sync::atomic::thread_pointer_content::<T>(slot)();
            close Post();
        } { perform_atomically(); }
        open Post();
    }
    {
        pred Ctx() = true;
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, std::sync::atomic::thread_pointer_content::<T>(slot), long, ordinary_slot::<T>(slot))() {
            open Ctx();
            open std::sync::atomic::thread_pointer_content::<T>(slot)();
            std::intrinsics::open_atomic_points_to(slot);
            close ordinary_slot::<T>(slot)();
        } {
            close Ctx();
            close_full_borrow_strong(long, ordinary_slot::<T>(slot), std::sync::atomic::thread_pointer_content::<T>(slot));
            full_borrow_mono(long, k, std::sync::atomic::thread_pointer_content::<T>(slot));
        }
    }
    full_borrow_into_frac(k, std::sync::atomic::thread_pointer_content::<T>(slot));
}

@*/
