#![no_std]
#![allow(dead_code)]
extern crate platform;
use core::sync::atomic::{AtomicU8, AtomicU16, Ordering};
use platform::threading::{fork_joinable, join, Thread};

/*@
pred_ctor returned(k: lifetime_t, q: real)() = [q]lifetime_token(k);
pred_ctor transfer<T>(k: lifetime_t, q: real, p: *T)(arg: *std::sync::atomic::Atomic<T>, post: pred()) =
    [q]lifetime_token(k) &*& [_]frac_borrow(k, std::sync::atomic::unsigned_content::<T>(ref_origin(arg))) &*&
    [_]frac_borrow(k, ref_initialized_(arg)) &*& ref_origin(arg) as *T == p &*& post == returned(k, q);
@*/

unsafe fn store16<'a>(slot: &'a AtomicU16)
//@ req [?q]lifetime_token('a) &*& [_]frac_borrow('a, std::sync::atomic::unsigned_content::<u16>(ref_origin(slot))) &*& [_]frac_borrow('a, ref_initialized_(slot));
//@ ens [q]lifetime_token('a);
//@ on_unwind_ens false;
{
    slot.store(0x3e57, Ordering::Relaxed);
}

unsafe fn load16<'a>(slot: &'a AtomicU16)
//@ req [?q]lifetime_token('a) &*& [_]frac_borrow('a, std::sync::atomic::unsigned_content::<u16>(ref_origin(slot))) &*& [_]frac_borrow('a, ref_initialized_(slot));
//@ ens [q]lifetime_token('a);
//@ on_unwind_ens false;
{
    let _ = slot.load(Ordering::Relaxed);
}

unsafe fn store8<'a>(slot: &'a AtomicU8)
//@ req [?q]lifetime_token('a) &*& [_]frac_borrow('a, std::sync::atomic::unsigned_content::<u8>(ref_origin(slot))) &*& [_]frac_borrow('a, ref_initialized_(slot));
//@ ens [q]lifetime_token('a);
//@ on_unwind_ens false;
{
    slot.store(0xa6, Ordering::Relaxed);
}

unsafe fn load8<'a>(slot: &'a AtomicU8)
//@ req [?q]lifetime_token('a) &*& [_]frac_borrow('a, std::sync::atomic::unsigned_content::<u8>(ref_origin(slot))) &*& [_]frac_borrow('a, ref_initialized_(slot));
//@ ens [q]lifetime_token('a);
//@ on_unwind_ens false;
{
    let _ = slot.load(Ordering::Relaxed);
}

#[allow(improper_ctypes_definitions)]
unsafe extern "C" fn fork16<'a>(run: unsafe fn(&'a AtomicU16), data: &'a AtomicU16) -> Thread
//@ req [_]platform::threading::is_thread_run_joinable::<&'a std::sync::atomic::Atomic<u16>>(run, ?pre) &*& pre(data, ?post) &*& [_]frac_borrow('a, ref_initialized_(data)) &*& [?s]lifetime_token('a);
//@ ens platform::threading::Thread(result, post) &*& [s]lifetime_token('a);
//@ on_unwind_ens false;
{
    unsafe { fork_joinable(run, data) }
}

#[allow(improper_ctypes_definitions)]
unsafe extern "C" fn fork8<'a>(run: unsafe fn(&'a AtomicU8), data: &'a AtomicU8) -> Thread
//@ req [_]platform::threading::is_thread_run_joinable::<&'a std::sync::atomic::Atomic<u8>>(run, ?pre) &*& pre(data, ?post) &*& [_]frac_borrow('a, ref_initialized_(data)) &*& [?s]lifetime_token('a);
//@ ens platform::threading::Thread(result, post) &*& [s]lifetime_token('a);
//@ on_unwind_ens false;
{
    unsafe { fork_joinable(run, data) }
}

#[allow(improper_ctypes_definitions)]
unsafe extern "C" fn join_width(thread: Thread)
//@ req platform::threading::Thread(thread, ?post);
//@ ens post();
//@ on_unwind_ens false;
{
    unsafe { join(thread) }
}

#[repr(C)]
struct Fields { wide: u16, next: u8, spare: u8 }

const _: () = {
    assert!(core::mem::size_of::<Fields>() == 4);
    assert!(core::mem::offset_of!(Fields, next) == 2);
};

// Mode 0 stores to disjoint fields. Mode 1 reads the adjacent byte while
// updating the wide field. Other modes give both readers the same U16.
pub unsafe fn width_pair(mode: u8, initial: u16, byte: u8) -> (u16, u8)
//@ req std::intrinsics::atomic_align_of::<u16>() == std::mem::align_of::<u16>();
//@ ens true;
//@ on_unwind_ens false;
{
    let mut storage = Fields { wide: initial, next: byte, spare: 42 };
    let base = &raw mut storage;
    let wide = &raw mut storage.wide;
    let next = &raw mut storage.next;
    let spare = &raw mut storage.spare;
    //@ to_u8s_(wide);
    //@ from_u8s_(wide);
    //@ points_to_limits(wide);
    //@ points_to_limits(next);
    //@ std::intrinsics::atomic_align_of_u8();
    //@ div_rem_nonneg(next as usize, 1);
    //@ let k = begin_lifetime();
    //@ close ordinary::<u16>(wide)();
    //@ borrow(k, ordinary::<u16>(wide));
    //@ prepare_unsigned(wide, k);
    //@ close ordinary::<u8>(next)();
    //@ borrow(k, ordinary::<u8>(next));
    //@ prepare_unsigned(next, k);
    {
        //@ let_lft 'a = k;
        let half = unsafe { AtomicU16::from_ptr/*@::<'a>@*/(wide) };
        let narrow = unsafe { AtomicU8::from_ptr/*@::<'a>@*/(next) };
        let a = if mode < 2 {
            /*@
            produce_fn_ptr_chunk platform::threading::thread_run_joinable<&'a std::sync::atomic::Atomic<u16>>(store16)(transfer::<u16>(k, 1/8, wide))(arg) {
                open transfer::<u16>(k, 1/8, wide)(arg, ?post);
                call();
                close returned(k, 1/8)();
            }
            @*/
            //@ close transfer::<u16>(k, 1/8, wide)(half, returned(k, 1/8));
            unsafe { fork16/*@::<'a>@*/(store16, half) }
        } else {
            /*@
            produce_fn_ptr_chunk platform::threading::thread_run_joinable<&'a std::sync::atomic::Atomic<u16>>(load16)(transfer::<u16>(k, 1/8, wide))(arg) {
                open transfer::<u16>(k, 1/8, wide)(arg, ?post);
                call();
                close returned(k, 1/8)();
            }
            @*/
            //@ close transfer::<u16>(k, 1/8, wide)(half, returned(k, 1/8));
            unsafe { fork16/*@::<'a>@*/(load16, half) }
        };
        let b = if mode == 0 {
            /*@
            produce_fn_ptr_chunk platform::threading::thread_run_joinable<&'a std::sync::atomic::Atomic<u8>>(store8)(transfer::<u8>(k, 1/8, next))(arg) {
                open transfer::<u8>(k, 1/8, next)(arg, ?post);
                call();
                close returned(k, 1/8)();
            }
            @*/
            //@ close transfer::<u8>(k, 1/8, next)(narrow, returned(k, 1/8));
            unsafe { fork8/*@::<'a>@*/(store8, narrow) }
        } else if mode == 1 {
            /*@
            produce_fn_ptr_chunk platform::threading::thread_run_joinable<&'a std::sync::atomic::Atomic<u8>>(load8)(transfer::<u8>(k, 1/8, next))(arg) {
                open transfer::<u8>(k, 1/8, next)(arg, ?post);
                call();
                close returned(k, 1/8)();
            }
            @*/
            //@ close transfer::<u8>(k, 1/8, next)(narrow, returned(k, 1/8));
            unsafe { fork8/*@::<'a>@*/(load8, narrow) }
        } else {
            /*@
            produce_fn_ptr_chunk platform::threading::thread_run_joinable<&'a std::sync::atomic::Atomic<u16>>(load16)(transfer::<u16>(k, 1/8, wide))(arg) {
                open transfer::<u16>(k, 1/8, wide)(arg, ?post);
                call();
                close returned(k, 1/8)();
            }
            @*/
            //@ close transfer::<u16>(k, 1/8, wide)(half, returned(k, 1/8));
            unsafe { fork16/*@::<'a>@*/(load16, half) }
        };
        unsafe { join_width(a) };
        //@ open returned(k, 1/8)();
        // CH7_B_OUTSTANDING
        let kept = unsafe { *spare };
        //@ assert kept == 42;
        unsafe { join_width(b) };
        //@ open returned(k, 1/8)();
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, ordinary::<u8>(next));
    //@ borrow_end(k, ordinary::<u16>(wide));
    //@ open ordinary::<u8>(next)();
    //@ open ordinary::<u16>(wide)();
    let old = unsafe { (*wide, *next) };
    unsafe { *next = 7; *wide = 23; }
    //@ close Fields_wide_(base, _);
    //@ close Fields_next_(base, _);
    //@ close Fields_spare_(base, _);
    old
}
/*@
pred_ctor ordinary<T>(p: *T)(;) = *p |-> ?v;
lem prepare_unsigned<T>(p: *T, k: lifetime_t)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& full_borrow(k, ordinary::<T>(p)) &*&
        p as usize % std::intrinsics::atomic_align_of::<T>() == 0;
    ens [q]lifetime_token(k) &*& [_]frac_borrow(k, std::sync::atomic::unsigned_content::<T>(p));
{
    let long = open_full_borrow_strong(k, ordinary::<T>(p), q);
    open ordinary::<T>(p)();
    {
        pred Pre() = *p |-> ?v;
        pred Post() = std::sync::atomic::unsigned_content::<T>(p)();
        close Pre();
        produce_lem_ptr_chunk atomic_block(Pre, Post)() {
            open Pre();
            std::intrinsics::close_atomic_points_to_m(p, std::sync::atomic::accepts_unsigned);
            close std::sync::atomic::unsigned_content::<T>(p)();
            close Post();
        } { perform_atomically(); }
        open Post();
    }
    {
        pred Ctx() = true;
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, std::sync::atomic::unsigned_content::<T>(p), long, ordinary::<T>(p))() {
            open Ctx();
            open std::sync::atomic::unsigned_content::<T>(p)();
            std::intrinsics::open_atomic_points_to(p);
            close ordinary::<T>(p)();
        } {
            close Ctx();
            close_full_borrow_strong(long, ordinary::<T>(p), std::sync::atomic::unsigned_content::<T>(p));
            full_borrow_mono(long, k, std::sync::atomic::unsigned_content::<T>(p));
        }
    }
    full_borrow_into_frac(k, std::sync::atomic::unsigned_content::<T>(p));
}
@*/
