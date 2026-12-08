// === file: u32.rs ===
#![no_std]
#![allow(dead_code)]
extern crate platform;
use core::sync::atomic::{AtomicU32, Ordering};
use platform::threading::{fork_joinable, join, Thread};

/*@
pred_ctor returned(k: lifetime_t, q: real)() = [q]lifetime_token(k);
pred_ctor transfer(k: lifetime_t, q: real, p: *u32)(arg: *std::sync::atomic::Atomic<u32>, post: pred()) =
    [q]lifetime_token(k) &*& [_]frac_borrow(k, std::sync::atomic::U32_atomic_content(ref_origin(arg))) &*&
    [_]frac_borrow(k, ref_initialized_(arg)) &*& ref_origin(arg) as *u32 == p &*& post == returned(k, q);
@*/


unsafe fn second_store<'work>(atomic: &'work AtomicU32)
//@ req [?q]lifetime_token('work) &*& [_]frac_borrow('work, std::sync::atomic::U32_atomic_content(ref_origin(atomic))) &*& [_]frac_borrow('work, ref_initialized_(atomic));
//@ ens [q]lifetime_token('work);
//@ on_unwind_ens false;
{
    let _ = atomic.fetch_add(7, Ordering::Relaxed);
    let _ = atomic.fetch_sub(7, Ordering::AcqRel);
}

unsafe fn second_load<'work>(atomic: &'work AtomicU32)
//@ req [?q]lifetime_token('work) &*& [_]frac_borrow('work, std::sync::atomic::U32_atomic_content(ref_origin(atomic))) &*& [_]frac_borrow('work, ref_initialized_(atomic));
//@ ens [q]lifetime_token('work);
//@ on_unwind_ens false;
{
    let _observed = atomic.load(Ordering::Relaxed);
}

#[allow(improper_ctypes_definitions)]
unsafe extern "C" fn fork_boundary<'a>(run: unsafe fn(&'a AtomicU32), data: &'a AtomicU32) -> Thread
//@ req [_]platform::threading::is_thread_run_joinable::<&'a std::sync::atomic::Atomic<u32>>(run, ?pre) &*& pre(data, ?post) &*& [_]frac_borrow('a, ref_initialized_(data)) &*& [?s]lifetime_token('a);
//@ ens platform::threading::Thread(result, post) &*& [s]lifetime_token('a);
//@ on_unwind_ens false;
{
    unsafe { fork_joinable(run, data) }
}

#[allow(improper_ctypes_definitions)]
unsafe extern "C" fn join_boundary(thread: Thread)
//@ req platform::threading::Thread(thread, ?post);
//@ ens post();
//@ on_unwind_ens false;
{
    unsafe { join(thread) }
}

#[repr(C)]
struct Neighbors {
    word: u32,
    other: u32,
}

pub unsafe fn borrowed_pair(read_in_b: bool, initial: u32)
//@ req std::intrinsics::atomic_align_of::<u32>() == std::mem::align_of::<u32>();
//@ ens true;
//@ on_unwind_ens false;
{
    let mut pair = Neighbors { word: initial, other: 42 };
    let base = &raw mut pair;
    let p = &raw mut pair.word;
    let other = &raw mut pair.other;
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ points_to_limits(p);
    let _byte = unsafe { p.cast::<u8>().add(1) };
    //@ close ordinary_word(p)();
    //@ let k = begin_lifetime();
    //@ borrow(k, ordinary_word(p));
    //@ prepare_word(p, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicU32::from_ptr/*@::<'a>@*/(p) };
        /*@
        produce_fn_ptr_chunk platform::threading::thread_run_joinable<&'a std::sync::atomic::Atomic<u32>>(first_retry)(transfer(k, 1/8, p))(arg) {
            open transfer(k, 1/8, p)(arg, ?post);
            call();
            close returned(k, 1/8)();
        }
        @*/
        //@ close transfer(k, 1/8, p)(view, returned(k, 1/8));
        let a = unsafe { fork_boundary/*@::<'a>@*/(first_retry, view) };
        let b = if read_in_b {
            /*@
            produce_fn_ptr_chunk platform::threading::thread_run_joinable<&'a std::sync::atomic::Atomic<u32>>(second_load)(transfer(k, 1/8, p))(arg) {
                open transfer(k, 1/8, p)(arg, ?post);
                call();
                close returned(k, 1/8)();
            }
            @*/
            //@ close transfer(k, 1/8, p)(view, returned(k, 1/8));
            unsafe { fork_boundary/*@::<'a>@*/(second_load, view) }
        } else {
            /*@
            produce_fn_ptr_chunk platform::threading::thread_run_joinable<&'a std::sync::atomic::Atomic<u32>>(second_store)(transfer(k, 1/8, p))(arg) {
                open transfer(k, 1/8, p)(arg, ?post);
                call();
                close returned(k, 1/8)();
            }
            @*/
            //@ close transfer(k, 1/8, p)(view, returned(k, 1/8));
            unsafe { fork_boundary/*@::<'a>@*/(second_store, view) }
        };
        unsafe { join_boundary(a) };
        //@ open returned(k, 1/8)();
        // CH7_B_OUTSTANDING
        let previous = unsafe { *other };
        //@ assert previous == 42;
        unsafe { other.write(31) };
        let after = unsafe { *other };
        //@ assert after == 31;
        unsafe { join_boundary(b) };
        //@ open returned(k, 1/8)();
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, ordinary_word(p));
    //@ open ordinary_word(p)();
    let _restored = unsafe { *p };
    unsafe { p.write(30) };
    let updated = unsafe { *p };
    //@ assert updated == 30;
    //@ close Neighbors_word_(base, _);
    //@ close Neighbors_other_(base, _);
}
// These functions are compiled alongside the real typed thread entries.
// Every Ordering here is passed through the checked production interface.
unsafe fn read_order(index: u32) -> Ordering
//@ req true;
//@ ens result != std::sync::atomic::Ordering::Release &*& result != std::sync::atomic::Ordering::AcqRel;
//@ on_unwind_ens false;
{
    match index % 3 {
        0 => Ordering::Relaxed,
        1 => Ordering::Acquire,
        _ => Ordering::SeqCst,
    }
}

unsafe fn write_order(index: u32) -> Ordering
//@ req true;
//@ ens result != std::sync::atomic::Ordering::Acquire &*& result != std::sync::atomic::Ordering::AcqRel;
//@ on_unwind_ens false;
{
    match index % 3 {
        0 => Ordering::Relaxed,
        1 => Ordering::Release,
        _ => Ordering::SeqCst,
    }
}

unsafe fn modify_order(index: u32) -> Ordering
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    match index % 5 {
        0 => Ordering::Relaxed,
        1 => Ordering::Release,
        2 => Ordering::Acquire,
        3 => Ordering::AcqRel,
        _ => Ordering::SeqCst,
    }
}

unsafe fn retry_cas<'work>(
    atomic: &'work AtomicU32, expected: u32, new: u32, success: Ordering, failure: Ordering,
) -> u32
//@ req [?q]lifetime_token('work) &*& [_]frac_borrow('work, std::sync::atomic::U32_atomic_content(ref_origin(atomic))) &*& [_]frac_borrow('work, ref_initialized_(atomic)) &*& failure != std::sync::atomic::Ordering::Release &*& failure != std::sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token('work);
//@ on_unwind_ens false;
{
    let mut current = expected;
    loop {
        //@ inv [q]lifetime_token('work) &*& [_]frac_borrow('work, std::sync::atomic::U32_atomic_content(ref_origin(atomic))) &*& [_]frac_borrow('work, ref_initialized_(atomic)) &*& failure != std::sync::atomic::Ordering::Release &*& failure != std::sync::atomic::Ordering::AcqRel;
        let outcome = atomic.compare_exchange_weak(current, new, success, failure);
        //@ open std::result::Result_own::<u32, u32>(currentThread, outcome);
        match outcome {
            Ok(old) => {
                //@ open u32_own(currentThread, old);
                //@ assert old == current;
                return old;
            }
            Err(seen) => {
                //@ open u32_own(currentThread, seen);
                current = seen;
            }
        }
    }
}

unsafe fn first_retry<'work>(atomic: &'work AtomicU32)
//@ req [?q]lifetime_token('work) &*& [_]frac_borrow('work, std::sync::atomic::U32_atomic_content(ref_origin(atomic))) &*& [_]frac_borrow('work, ref_initialized_(atomic));
//@ ens [q]lifetime_token('work);
//@ on_unwind_ens false;
{
    let seed = atomic.load(Ordering::Acquire);
    let success = unsafe { modify_order(seed) };
    let failure = unsafe { read_order(seed / 5) };
    let write = unsafe { write_order(seed / 15) };
    atomic.store(seed, write);
    let before = atomic.load(failure);
    let expected = atomic.swap(seed, success);
    let strong = atomic.compare_exchange(expected, before, success, failure);
    //@ open std::result::Result_own::<u32, u32>(currentThread, strong);
    /*@ match strong {
        Result::Ok(seen) => { open u32_own(currentThread, seen); assert seen == expected; }
        Result::Err(seen) => { open u32_own(currentThread, seen); assert seen != expected; }
    } @*/
    let _old = unsafe { retry_cas/*@::<'work>@*/(atomic, expected, before, success, failure) };
}
/*@
pred_ctor ordinary_word(p: *u32)(;) = *p |-> ?v;

lem prepare_word(p: *u32, k: lifetime_t)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& full_borrow(k, ordinary_word(p)) &*&
        p as usize % std::intrinsics::atomic_align_of::<u32>() == 0;
    ens [q]lifetime_token(k) &*& [_]frac_borrow(k, std::sync::atomic::U32_atomic_content(p));
{
    let long = open_full_borrow_strong(k, ordinary_word(p), q);
    open ordinary_word(p)();
    {
        pred Pre() = *p |-> ?v;
        pred Post() = std::sync::atomic::U32_atomic_content(p)();
        close Pre();
        produce_lem_ptr_chunk atomic_block(Pre, Post)() {
            open Pre();
            std::intrinsics::close_atomic_points_to_m(p, std::sync::atomic::accepts_word);
            close std::sync::atomic::U32_atomic_content(p)();
            close Post();
        } { perform_atomically(); }
        open Post();
    }
    {
        pred Ctx() = true;
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, std::sync::atomic::U32_atomic_content(p), long, ordinary_word(p))() {
            open Ctx();
            open std::sync::atomic::U32_atomic_content(p)();
            std::intrinsics::open_atomic_points_to(p);
            close ordinary_word(p)();
        } {
            close Ctx();
            close_full_borrow_strong(long, ordinary_word(p), std::sync::atomic::U32_atomic_content(p));
            full_borrow_mono(long, k, std::sync::atomic::U32_atomic_content(p));
        }
    }
    full_borrow_into_frac(k, std::sync::atomic::U32_atomic_content(p));
}
@*/

/*@
lem word_excludes_byte(p: *u32, i: usize)
    req *p |-> ?v &*& 0 <= i &*& i < 4 &*& [?g]points_to_::<u8>((p as *u8) + i, ?extra) &*& 0 < g;
    ens false;
{
    to_u8s_(p);
    let base = p as *u8;
    array__split(base, i);
    open array_(base + i, 4 - i, _);
    merge_fractions points_to_::<u8>(base + i, _);
    points_to__limits(base + i);
}
lem word_excludes_overlapping_access<T>(p: *u32, other: *T, i: usize, j: usize)
    req *p |-> ?v &*& [?g]points_to_(other, ?other_value) &*& 0 < g &*&
        0 <= i &*& i < 4 &*& 0 <= j &*& j < std::mem::size_of::<T>() &*&
        (p as *u8) + i == (other as *u8) + j;
    ens false;
{
    to_u8s_(other);
    let base = other as *u8;
    array__split(base, j);
    open [g]array_(base + j, std::mem::size_of::<T>() - j, _);
    word_excludes_byte(p, i);
}
pred ordinary_common_byte<T>(p: *u32, other: *T, i: usize, j: usize) =
    [?g]points_to_(other, ?value) &*& 0 < g &*&
    0 <= i &*& i < 4 &*& 0 <= j &*& j < std::mem::size_of::<T>() &*&
    (p as *u8) + i == (other as *u8) + j;

pred opened_production_word(p: *u32, k: lifetime_t, q: real, f: real) =
    [f]std::intrinsics::atomic_points_to::<u32>(p, 1, std::sync::atomic::accepts_word) &*&
    close_frac_borrow_token(f, std::sync::atomic::U32_atomic_content(p), q, k);

lem production_closed_excludes_overlap<T>(p: *u32, k: lifetime_t, other: *T, i: usize, j: usize)
    nonghost_callers_only
    req lifetime_token(k) &*& borrow_end_token(k, ordinary_word(p)) &*& ordinary_common_byte(p, other, i, j);
    ens false;
{
    end_lifetime(k);
    borrow_end(k, ordinary_word(p));
    open ordinary_word(p)();
    open ordinary_common_byte(p, other, i, j);
    word_excludes_overlapping_access(p, other, i, j);
}

lem production_open_excludes_overlap<T>(p: *u32, k: lifetime_t, q: real, other: *T, i: usize, j: usize)
    nonghost_callers_only
    req 0 < q &*& q < 1 &*& [1-q]lifetime_token(k) &*& opened_production_word(p, k, q, ?f) &*&
        borrow_end_token(k, ordinary_word(p)) &*& ordinary_common_byte(p, other, i, j);
    ens false;
{
    open opened_production_word(p, k, q, f);
    close [f]std::sync::atomic::U32_atomic_content(p)();
    close_frac_borrow(f, std::sync::atomic::U32_atomic_content(p));
    production_closed_excludes_overlap(p, k, other, i, j);
}

lem production_two_open_exclude_overlap<T>(p: *u32, k: lifetime_t, qa: real, qb: real, other: *T, i: usize, j: usize)
    nonghost_callers_only
    req 0 < qa &*& 0 < qb &*& qa+qb < 1 &*& [1-qa-qb]lifetime_token(k) &*&
        opened_production_word(p, k, qa, ?fa) &*& opened_production_word(p, k, qb, ?fb) &*&
        borrow_end_token(k, ordinary_word(p)) &*& ordinary_common_byte(p, other, i, j);
    ens false;
{
    open opened_production_word(p, k, qa, fa);
    close [fa]std::sync::atomic::U32_atomic_content(p)();
    close_frac_borrow(fa, std::sync::atomic::U32_atomic_content(p));
    production_open_excludes_overlap(p, k, qb, other, i, j);
}
@*/
// === file: boolean.rs ===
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
// === file: pointer.rs ===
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
// === file: width.rs ===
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
// === file: readonly.rs ===
#![no_std]
#![allow(dead_code)]
extern crate platform;

use core::sync::atomic::{AtomicBool, AtomicI64, AtomicPtr, AtomicU32, Ordering};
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
    [q]lifetime_token(k) &*& [_]std::sync::atomic::ro_int_borrow::<u32>(k, ref_origin(arg) as *u32, 1/2, val) &*&
    [_]frac_borrow(k, ref_initialized_(arg)) &*& ref_origin(arg) as *u32 == p &*& post == returned_lft(k, q);

pred_ctor transfer_plain_u32(k: lifetime_t, q: real, p: *u32, val: u32)(arg: *u32, post: pred()) =
    arg == p &*& [q]lifetime_token(k) &*& [_]std::sync::atomic::ro_int_borrow::<u32>(k, p, 1/2, val) &*&
    post == returned_lft(k, q);

pred_ctor transfer_i64_ro(k: lifetime_t, q: real, p: *i64, val: i64)(arg: *std::sync::atomic::Atomic<i64>, post: pred()) =
    [q]lifetime_token(k) &*& [_]std::sync::atomic::ro_int_borrow::<i64>(k, ref_origin(arg) as *i64, 1/2, val) &*&
    [_]frac_borrow(k, ref_initialized_(arg)) &*& ref_origin(arg) as *i64 == p &*& post == returned_lft(k, q);

pred_ctor transfer_plain_i64(k: lifetime_t, q: real, p: *i64, val: i64)(arg: *i64, post: pred()) =
    arg == p &*& [q]lifetime_token(k) &*& [_]std::sync::atomic::ro_int_borrow::<i64>(k, p, 1/2, val) &*&
    post == returned_lft(k, q);

pred_ctor transfer_ptr_ro(k: lifetime_t, q: real, p: **u8, val: *u8)(arg: *std::sync::atomic::Atomic<*u8>, post: pred()) =
    [q]lifetime_token(k) &*& [_]std::sync::atomic::ro_ptr_thread_borrow::<u8>(k, ref_origin(arg) as **u8, 1/2, val) &*&
    [_]frac_borrow(k, ref_initialized_(arg)) &*& ref_origin(arg) as **u8 == p &*& post == returned_lft(k, q);

pred_ctor transfer_plain_ptr(k: lifetime_t, q: real, p: **u8, val: *u8)(arg: **u8, post: pred()) =
    arg == p &*& [q]lifetime_token(k) &*& [_]std::sync::atomic::ro_ptr_thread_borrow::<u8>(k, p, 1/2, val) &*&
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
//@ req [?q]lifetime_token('a) &*& [_]std::sync::atomic::ro_int_borrow::<u32>('a, ref_origin(slot) as *u32, 1/2, 0) &*& [_]frac_borrow('a, ref_initialized_(slot));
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
//@ req [?q]lifetime_token('a) &*& [_]std::sync::atomic::ro_int_borrow::<u32>('a, ref_origin(slot) as *u32, 1/2, ?val) &*& val != 0 &*& [_]frac_borrow('a, ref_initialized_(slot));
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
//@ req [?q]lifetime_token(?k) &*& [_]std::sync::atomic::ro_int_borrow::<u32>(k, ptr, 1/2, ?val);
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ open std::sync::atomic::ro_int_borrow::<u32>(k, ptr, 1/2, val);
    //@ let fp = open_frac_borrow(k, std::sync::atomic::ro_int_content::<u32>(ptr, 1/2, val), q);
    //@ open_ro_int_content::<u32>(fp, ptr, 1/2, val);
    let _plain = unsafe { *ptr };
    // CH7_RO_U32_WORKER_B
    //@ close_ro_int_content::<u32>(fp, ptr, 1/2, val);
    //@ close_frac_borrow(fp, std::sync::atomic::ro_int_content::<u32>(ptr, 1/2, val));
}

unsafe fn ro_i64_worker_zero<'a>(slot: &'a AtomicI64)
//@ req [?q]lifetime_token('a) &*& [_]std::sync::atomic::ro_int_borrow::<i64>('a, ref_origin(slot) as *i64, 1/2, 0) &*& [_]frac_borrow('a, ref_initialized_(slot));
//@ ens [q]lifetime_token('a);
//@ on_unwind_ens false;
{
    let _seen = slot.load(Ordering::Relaxed);
    // CH7_RO_I64_WORKER_A
    let strong = slot.compare_exchange(-1, 0, Ordering::Relaxed, Ordering::Relaxed);
    //@ open std::result::Result_own::<i64, i64>(currentThread, strong);
    /*@ match strong {
        Result::Ok(v) => {}
        Result::Err(v) => { open i64_own(currentThread, v); assert v == 0; }
    } @*/
    let weak = slot.compare_exchange_weak(-1, -2, Ordering::Relaxed, Ordering::Relaxed);
    //@ open std::result::Result_own::<i64, i64>(currentThread, weak);
    /*@ match weak {
        Result::Ok(v) => {}
        Result::Err(v) => { open i64_own(currentThread, v); assert v == 0; }
    } @*/
}

unsafe fn ro_i64_worker_nonzero<'a>(slot: &'a AtomicI64)
//@ req [?q]lifetime_token('a) &*& [_]std::sync::atomic::ro_int_borrow::<i64>('a, ref_origin(slot) as *i64, 1/2, ?val) &*& val != 0 &*& [_]frac_borrow('a, ref_initialized_(slot));
//@ ens [q]lifetime_token('a);
//@ on_unwind_ens false;
{
    let _seen = slot.load(Ordering::Relaxed);
    let strong = slot.compare_exchange(0, 0, Ordering::Relaxed, Ordering::Relaxed);
    //@ open std::result::Result_own::<i64, i64>(currentThread, strong);
    /*@ match strong {
        Result::Ok(v) => {}
        Result::Err(v) => { open i64_own(currentThread, v); assert v == val; }
    } @*/
    let weak = slot.compare_exchange_weak(0, -2, Ordering::Relaxed, Ordering::Relaxed);
    //@ open std::result::Result_own::<i64, i64>(currentThread, weak);
    /*@ match weak {
        Result::Ok(v) => {}
        Result::Err(v) => { open i64_own(currentThread, v); assert v == val; }
    } @*/
}

unsafe fn ro_plain_i64_worker(ptr: *const i64)
//@ req [?q]lifetime_token(?k) &*& [_]std::sync::atomic::ro_int_borrow::<i64>(k, ptr, 1/2, ?val);
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ open std::sync::atomic::ro_int_borrow::<i64>(k, ptr, 1/2, val);
    //@ let fp = open_frac_borrow(k, std::sync::atomic::ro_int_content::<i64>(ptr, 1/2, val), q);
    //@ open_ro_int_content::<i64>(fp, ptr, 1/2, val);
    let _plain = unsafe { *ptr };
    // CH7_RO_I64_WORKER_B
    //@ close_ro_int_content::<i64>(fp, ptr, 1/2, val);
    //@ close_frac_borrow(fp, std::sync::atomic::ro_int_content::<i64>(ptr, 1/2, val));
}

unsafe fn ro_ptr_worker_null<'a>(slot: &'a AtomicPtr<u8>)
//@ req [?q]lifetime_token('a) &*& [_]std::sync::atomic::ro_ptr_thread_borrow::<u8>('a, ref_origin(slot) as **u8, 1/2, ?val) &*& val as usize == 0 &*& [_]frac_borrow('a, ref_initialized_(slot));
//@ ens [q]lifetime_token('a);
//@ on_unwind_ens false;
{
    let _seen = slot.load(Ordering::Relaxed);
    // CH7_RO_PTR_WORKER_A
    let nonzero = 1usize as *mut u8;
    let strong = slot.compare_exchange(nonzero, 0 as *mut u8, Ordering::Relaxed, Ordering::Relaxed);
    //@ open std::result::Result_own::<*u8, *u8>(currentThread, strong);
    /*@ match strong {
        Result::Ok(v) => {}
        Result::Err(v) => { open raw_ptr_own::<u8>()(currentThread, v); assert v as usize == 0; }
    } @*/
    let weak = slot.compare_exchange_weak(nonzero, nonzero, Ordering::Relaxed, Ordering::Relaxed);
    //@ open std::result::Result_own::<*u8, *u8>(currentThread, weak);
    /*@ match weak {
        Result::Ok(v) => {}
        Result::Err(v) => { open raw_ptr_own::<u8>()(currentThread, v); assert v as usize == 0; }
    } @*/
}

unsafe fn ro_ptr_worker_nonnull<'a>(slot: &'a AtomicPtr<u8>)
//@ req [?q]lifetime_token('a) &*& [_]std::sync::atomic::ro_ptr_thread_borrow::<u8>('a, ref_origin(slot) as **u8, 1/2, ?val) &*& val as usize != 0 &*& [_]frac_borrow('a, ref_initialized_(slot));
//@ ens [q]lifetime_token('a);
//@ on_unwind_ens false;
{
    let _seen = slot.load(Ordering::Relaxed);
    let strong = slot.compare_exchange(0 as *mut u8, 0 as *mut u8, Ordering::Relaxed, Ordering::Relaxed);
    //@ open std::result::Result_own::<*u8, *u8>(currentThread, strong);
    /*@ match strong {
        Result::Ok(v) => {}
        Result::Err(v) => { open raw_ptr_own::<u8>()(currentThread, v); assert v as usize == val as usize; }
    } @*/
    let weak = slot.compare_exchange_weak(0 as *mut u8, 1usize as *mut u8, Ordering::Relaxed, Ordering::Relaxed);
    //@ open std::result::Result_own::<*u8, *u8>(currentThread, weak);
    /*@ match weak {
        Result::Ok(v) => {}
        Result::Err(v) => { open raw_ptr_own::<u8>()(currentThread, v); assert v as usize == val as usize; }
    } @*/
}

unsafe fn ro_plain_ptr_worker(ptr: *const *mut u8)
//@ req [?q]lifetime_token(?k) &*& [_]std::sync::atomic::ro_ptr_thread_borrow::<u8>(k, ptr, 1/2, ?val);
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ open std::sync::atomic::ro_ptr_thread_borrow::<u8>(k, ptr, 1/2, val);
    //@ let fp = open_frac_borrow(k, std::sync::atomic::ro_ptr_thread_content::<u8>(ptr, 1/2, val), q);
    //@ open_ro_ptr_thread_content::<u8>(fp, ptr, 1/2, val);
    let _plain = unsafe { *ptr };
    // CH7_RO_PTR_WORKER_B
    //@ close_ro_ptr_thread_content::<u8>(fp, ptr, 1/2, val);
    //@ close_frac_borrow(fp, std::sync::atomic::ro_ptr_thread_content::<u8>(ptr, 1/2, val));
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
unsafe extern "C" fn fork_ro_i64<'a>(run: unsafe fn(&'a AtomicI64), data: &'a AtomicI64) -> Thread
//@ req [_]platform::threading::is_thread_run_joinable::<&'a std::sync::atomic::Atomic<i64>>(run, ?pre) &*& pre(data, ?post) &*& [_]frac_borrow('a, ref_initialized_(data)) &*& [?s]lifetime_token('a);
//@ ens platform::threading::Thread(result, post) &*& [s]lifetime_token('a);
//@ on_unwind_ens false;
{
    unsafe { fork_joinable(run, data) }
}

#[allow(improper_ctypes_definitions)]
unsafe extern "C" fn fork_plain_i64(run: unsafe fn(*const i64), data: *const i64) -> Thread
//@ req [_]platform::threading::is_thread_run_joinable::<*i64>(run, ?pre) &*& pre(data, ?post);
//@ ens platform::threading::Thread(result, post);
//@ on_unwind_ens false;
{
    unsafe { fork_joinable(run, data) }
}

#[allow(improper_ctypes_definitions)]
unsafe extern "C" fn fork_ro_ptr<'a>(run: unsafe fn(&'a AtomicPtr<u8>), data: &'a AtomicPtr<u8>) -> Thread
//@ req [_]platform::threading::is_thread_run_joinable::<&'a std::sync::atomic::Atomic<*u8>>(run, ?pre) &*& pre(data, ?post) &*& [_]frac_borrow('a, ref_initialized_(data)) &*& [?s]lifetime_token('a);
//@ ens platform::threading::Thread(result, post) &*& [s]lifetime_token('a);
//@ on_unwind_ens false;
{
    unsafe { fork_joinable(run, data) }
}

#[allow(improper_ctypes_definitions)]
unsafe extern "C" fn fork_plain_ptr(run: unsafe fn(*const *mut u8), data: *const *mut u8) -> Thread
//@ req [_]platform::threading::is_thread_run_joinable::<**u8>(run, ?pre) &*& pre(data, ?post);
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

// Worker A runs AtomicI64::{load, compare_exchange, compare_exchange_weak} (guaranteed failing)
// while Worker B concurrently reads the exact same signed 64-bit slot non-atomically.
pub unsafe fn i64_readonly_pair(initial: i64) -> (i64, i64)
//@ req std::intrinsics::atomic_align_of::<i64>() == std::mem::align_of::<i64>();
//@ ens result.0 == initial &*& result.1 == -99;
//@ on_unwind_ens false;
{
    let mut storage = initial;
    let p = &raw mut storage;
    let cp = p as *const i64;
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ let k = begin_lifetime();
    //@ start_int_readonly::<i64>(p, k, 1/2, initial);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicI64::from_ptr/*@::<'a>@*/(p) };
        let a = if initial == 0 {
            /*@
            produce_fn_ptr_chunk platform::threading::thread_run_joinable<&'a std::sync::atomic::Atomic<i64>>(ro_i64_worker_zero)(transfer_i64_ro(k, 1/8, p, 0))(arg) {
                open transfer_i64_ro(k, 1/8, p, 0)(arg, ?post);
                call();
                close returned_lft(k, 1/8)();
            }
            @*/
            //@ close transfer_i64_ro(k, 1/8, p, 0)(view, returned_lft(k, 1/8));
            unsafe { fork_ro_i64/*@::<'a>@*/(ro_i64_worker_zero, view) }
        } else {
            /*@
            produce_fn_ptr_chunk platform::threading::thread_run_joinable<&'a std::sync::atomic::Atomic<i64>>(ro_i64_worker_nonzero)(transfer_i64_ro(k, 1/8, p, initial))(arg) {
                open transfer_i64_ro(k, 1/8, p, initial)(arg, ?post);
                call();
                close returned_lft(k, 1/8)();
            }
            @*/
            //@ close transfer_i64_ro(k, 1/8, p, initial)(view, returned_lft(k, 1/8));
            unsafe { fork_ro_i64/*@::<'a>@*/(ro_i64_worker_nonzero, view) }
        };
        /*@
        produce_fn_ptr_chunk platform::threading::thread_run_joinable<*i64>(ro_plain_i64_worker)(transfer_plain_i64(k, 1/8, cp, initial))(arg) {
            open transfer_plain_i64(k, 1/8, cp, initial)(arg, ?post);
            call();
            close returned_lft(k, 1/8)();
        }
        @*/
        //@ close transfer_plain_i64(k, 1/8, cp, initial)(cp, returned_lft(k, 1/8));
        let b = unsafe { fork_plain_i64(ro_plain_i64_worker, cp) };
        unsafe { join_ro(b) };
        //@ open returned_lft(k, 1/8)();
        // CH7_RO_I64_A_OUTSTANDING
        unsafe { join_ro(a) };
        //@ open returned_lft(k, 1/8)();
    }
    //@ finish_int_readonly::<i64>(p, k, initial);
    let plain = unsafe { *p };
    unsafe { *p = -99 };
    (plain, unsafe { *p })
}

// Worker A runs AtomicPtr<u8>::{load, compare_exchange, compare_exchange_weak} (guaranteed failing by address)
// while Worker B concurrently reads the exact same pointer slot non-atomically.
pub unsafe fn ptr_readonly_pair(initial: *mut u8, after: *mut u8) -> (*mut u8, *mut u8)
//@ req std::intrinsics::atomic_align_of::<*u8>() == std::mem::align_of::<*u8>();
//@ ens result.0 == initial &*& result.1 == after;
//@ on_unwind_ens false;
{
    let mut storage = initial;
    let p = &raw mut storage;
    let cp = p as *const *mut u8;
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ let k = begin_lifetime();
    //@ start_ptr_readonly::<u8>(p, k, 1/2, initial);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicPtr::<u8>::from_ptr/*@::<_, 'a>@*/(p) };
        let a = if (initial as usize) == 0 {
            /*@
            produce_fn_ptr_chunk platform::threading::thread_run_joinable<&'a std::sync::atomic::Atomic<*u8>>(ro_ptr_worker_null)(transfer_ptr_ro(k, 1/8, p, initial))(arg) {
                open transfer_ptr_ro(k, 1/8, p, initial)(arg, ?post);
                call();
                close returned_lft(k, 1/8)();
            }
            @*/
            //@ close transfer_ptr_ro(k, 1/8, p, initial)(view, returned_lft(k, 1/8));
            unsafe { fork_ro_ptr/*@::<'a>@*/(ro_ptr_worker_null, view) }
        } else {
            /*@
            produce_fn_ptr_chunk platform::threading::thread_run_joinable<&'a std::sync::atomic::Atomic<*u8>>(ro_ptr_worker_nonnull)(transfer_ptr_ro(k, 1/8, p, initial))(arg) {
                open transfer_ptr_ro(k, 1/8, p, initial)(arg, ?post);
                call();
                close returned_lft(k, 1/8)();
            }
            @*/
            //@ close transfer_ptr_ro(k, 1/8, p, initial)(view, returned_lft(k, 1/8));
            unsafe { fork_ro_ptr/*@::<'a>@*/(ro_ptr_worker_nonnull, view) }
        };
        /*@
        produce_fn_ptr_chunk platform::threading::thread_run_joinable<**u8>(ro_plain_ptr_worker)(transfer_plain_ptr(k, 1/8, cp, initial))(arg) {
            open transfer_plain_ptr(k, 1/8, cp, initial)(arg, ?post);
            call();
            close returned_lft(k, 1/8)();
        }
        @*/
        //@ close transfer_plain_ptr(k, 1/8, cp, initial)(cp, returned_lft(k, 1/8));
        let b = unsafe { fork_plain_ptr(ro_plain_ptr_worker, cp) };
        unsafe { join_ro(b) };
        //@ open returned_lft(k, 1/8)();
        // CH7_RO_PTR_A_OUTSTANDING
        unsafe { join_ro(a) };
        //@ open returned_lft(k, 1/8)();
    }
    //@ finish_ptr_readonly::<u8>(p, k, initial);
    let plain = unsafe { *p };
    unsafe { *p = after };
    (plain, unsafe { *p })
}

/*@
pred keep_u8(p: *u8, f: real, v: u8) = [f](*p |-> v);
pred keep_u32(p: *u32, f: real, v: u32) = [f](*p |-> v);
pred keep_val<T>(p: *T, f: real, v: T) = [f](*p |-> v);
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

lem open_ro_int_content<T>(f: real, p: *_, af: real, val: T)
    req [f]std::sync::atomic::ro_int_content::<T>(p, af, val)();
    ens 0 < af &*& af <= 1 &*& [f]std::intrinsics::atomic_points_to::<T>(p as *T, af, (std::sync::atomic::is_int_val)(val)) &*&
        (if af < 1 { [f * (1 - af)](*(p as *T) |-> val) } else { true });
{
    open [f]std::sync::atomic::ro_int_content::<T>(p, af, val)();
}

lem close_ro_int_content<T>(f: real, p: *_, af: real, val: T)
    req 0 < af &*& af <= 1 &*& [f]std::intrinsics::atomic_points_to::<T>(p as *T, af, (std::sync::atomic::is_int_val)(val)) &*&
        (if af < 1 { [f * (1 - af)](*(p as *T) |-> val) } else { true });
    ens [f]std::sync::atomic::ro_int_content::<T>(p, af, val)();
{
    close [f]std::sync::atomic::ro_int_content::<T>(p, af, val)();
}

lem open_ro_ptr_thread_content<T: ?Sized>(f: real, p: *_, af: real, val: *T)
    req [f]std::sync::atomic::ro_ptr_thread_content::<T>(p, af, val)();
    ens 0 < af &*& af <= 1 &*& [f]std::intrinsics::atomic_points_to::<*T>(p as **T, af, (std::sync::atomic::is_ptr_addr)(val)) &*&
        (if af < 1 { [f * (1 - af)](*(p as **T) |-> val) } else { true });
{
    open [f]std::sync::atomic::ro_ptr_thread_content::<T>(p, af, val)();
}

lem close_ro_ptr_thread_content<T: ?Sized>(f: real, p: *_, af: real, val: *T)
    req 0 < af &*& af <= 1 &*& [f]std::intrinsics::atomic_points_to::<*T>(p as **T, af, (std::sync::atomic::is_ptr_addr)(val)) &*&
        (if af < 1 { [f * (1 - af)](*(p as **T) |-> val) } else { true });
    ens [f]std::sync::atomic::ro_ptr_thread_content::<T>(p, af, val)();
{
    close [f]std::sync::atomic::ro_ptr_thread_content::<T>(p, af, val)();
}

pred_ctor writable_u32_slot(slot: *u32, value: u32)(;) =
    *slot |-> value;

lem prepare_u32_readonly(slot: *u32, k: lifetime_t, af: real, value: u32)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& 0 < af &*& af < 1 &*& full_borrow(k, writable_u32_slot(slot, value)) &*&
        slot as usize % std::intrinsics::atomic_align_of::<u32>() == 0;
    ens [q]lifetime_token(k) &*& [_]std::sync::atomic::ro_int_borrow::<u32>(k, slot, af, value);
{
    let long = open_full_borrow_strong(k, writable_u32_slot(slot, value), q);
    open writable_u32_slot(slot, value)();
    {
        pred Pre() = 0 < af &*& af < 1 &*& *slot |-> value &*&
            slot as usize % std::intrinsics::atomic_align_of::<u32>() == 0;
        pred Post() = (std::sync::atomic::ro_int_content::<u32>(slot, af, value))();
        close Pre();
        produce_lem_ptr_chunk atomic_block(Pre, Post)() {
            open Pre();
            points_to_limits(slot);
            close keep_u32(slot, 1 - af, value);
            std::intrinsics::close_atomic_points_to_m(slot, (std::sync::atomic::is_int_val)(value));
            open keep_u32(slot, 1 - af, value);
            close_ro_int_content::<u32>(1, slot, af, value);
            close Post();
        } { perform_atomically(); }
        open Post();
    }
    {
        pred Ctx() = 0 < af &*& af < 1;
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, std::sync::atomic::ro_int_content::<u32>(slot, af, value), long, writable_u32_slot(slot, value))() {
            open Ctx();
            open_ro_int_content::<u32>(1, slot, af, value);
            std::intrinsics::open_atomic_points_to(slot);
            merge_fractions points_to::<u32>(slot, _);
            close writable_u32_slot(slot, value)();
        } {
            close Ctx();
            close_full_borrow_strong(long, writable_u32_slot(slot, value), std::sync::atomic::ro_int_content::<u32>(slot, af, value));
            full_borrow_mono(long, k, std::sync::atomic::ro_int_content::<u32>(slot, af, value));
        }
    }
    full_borrow_into_frac(k, std::sync::atomic::ro_int_content::<u32>(slot, af, value));
    close std::sync::atomic::ro_int_borrow::<u32>(k, slot, af, value);
    leak std::sync::atomic::ro_int_borrow::<u32>(k, slot, af, value);
}

pred_ctor writable_int_slot<T>(slot: *T, value: T)(;) =
    *slot |-> value;

lem prepare_int_readonly<T>(slot: *T, k: lifetime_t, af: real, value: T)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& 0 < af &*& af < 1 &*& full_borrow(k, writable_int_slot::<T>(slot, value)) &*&
        slot as usize % std::intrinsics::atomic_align_of::<T>() == 0;
    ens [q]lifetime_token(k) &*& [_]std::sync::atomic::ro_int_borrow::<T>(k, slot, af, value);
{
    let long = open_full_borrow_strong(k, writable_int_slot::<T>(slot, value), q);
    open writable_int_slot::<T>(slot, value)();
    {
        pred Pre() = 0 < af &*& af < 1 &*& *slot |-> value &*&
            slot as usize % std::intrinsics::atomic_align_of::<T>() == 0;
        pred Post() = std::sync::atomic::ro_int_content::<T>(slot, af, value)();
        close Pre();
        produce_lem_ptr_chunk atomic_block(Pre, Post)() {
            open Pre();
            points_to_limits(slot);
            close keep_val::<T>(slot, 1 - af, value);
            std::intrinsics::close_atomic_points_to_m(slot, (std::sync::atomic::is_int_val)(value));
            open keep_val::<T>(slot, 1 - af, value);
            close std::sync::atomic::ro_int_content::<T>(slot, af, value)();
            close Post();
        } { perform_atomically(); }
        open Post();
    }
    {
        pred Ctx() = 0 < af &*& af < 1;
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, std::sync::atomic::ro_int_content::<T>(slot, af, value), long, writable_int_slot::<T>(slot, value))() {
            open Ctx();
            open std::sync::atomic::ro_int_content::<T>(slot, af, value)();
            std::intrinsics::open_atomic_points_to(slot);
            merge_fractions points_to::<T>(slot, _);
            close writable_int_slot::<T>(slot, value)();
        } {
            close Ctx();
            close_full_borrow_strong(long, writable_int_slot::<T>(slot, value), std::sync::atomic::ro_int_content::<T>(slot, af, value));
            full_borrow_mono(long, k, std::sync::atomic::ro_int_content::<T>(slot, af, value));
        }
    }
    full_borrow_into_frac(k, std::sync::atomic::ro_int_content::<T>(slot, af, value));
    close std::sync::atomic::ro_int_borrow::<T>(k, slot, af, value);
    leak std::sync::atomic::ro_int_borrow::<T>(k, slot, af, value);
}

lem start_int_readonly<T>(slot: *T, k: lifetime_t, af: real, value: T)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& 0 < af &*& af < 1 &*& *slot |-> value &*&
        slot as usize % std::intrinsics::atomic_align_of::<T>() == 0;
    ens [q]lifetime_token(k) &*& [_]std::sync::atomic::ro_int_borrow::<T>(k, slot, af, value) &*&
        borrow_end_token(k, writable_int_slot::<T>(slot, value));
{
    close writable_int_slot::<T>(slot, value)();
    borrow(k, writable_int_slot::<T>(slot, value));
    prepare_int_readonly::<T>(slot, k, af, value);
}

lem finish_int_readonly<T>(slot: *T, k: lifetime_t, value: T)
    nonghost_callers_only
    req lifetime_token(k) &*& borrow_end_token(k, writable_int_slot::<T>(slot, value));
    ens *slot |-> value;
{
    end_lifetime(k);
    borrow_end(k, writable_int_slot::<T>(slot, value));
    open writable_int_slot::<T>(slot, value)();
}

pred_ctor writable_ptr_slot<T>(slot: **T, value: *T)(;) =
    *slot |-> value;

lem prepare_ptr_readonly<T: ?Sized>(slot: **T, k: lifetime_t, af: real, value: *T)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& 0 < af &*& af < 1 &*& full_borrow(k, writable_ptr_slot::<T>(slot, value)) &*&
        slot as usize % std::intrinsics::atomic_align_of::<*T>() == 0;
    ens [q]lifetime_token(k) &*& [_]std::sync::atomic::ro_ptr_thread_borrow::<T>(k, slot, af, value);
{
    let long = open_full_borrow_strong(k, writable_ptr_slot::<T>(slot, value), q);
    open writable_ptr_slot::<T>(slot, value)();
    {
        pred Pre() = 0 < af &*& af < 1 &*& *slot |-> value &*&
            slot as usize % std::intrinsics::atomic_align_of::<*T>() == 0;
        pred Post() = std::sync::atomic::ro_ptr_thread_content::<T>(slot, af, value)();
        close Pre();
        produce_lem_ptr_chunk atomic_block(Pre, Post)() {
            open Pre();
            points_to_limits(slot);
            close keep_val::<*T>(slot, 1 - af, value);
            std::intrinsics::close_atomic_points_to_m(slot, (std::sync::atomic::is_ptr_addr)(value));
            open keep_val::<*T>(slot, 1 - af, value);
            close std::sync::atomic::ro_ptr_thread_content::<T>(slot, af, value)();
            close Post();
        } { perform_atomically(); }
        open Post();
    }
    {
        pred Ctx() = 0 < af &*& af < 1;
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, std::sync::atomic::ro_ptr_thread_content::<T>(slot, af, value), long, writable_ptr_slot::<T>(slot, value))() {
            open Ctx();
            open std::sync::atomic::ro_ptr_thread_content::<T>(slot, af, value)();
            std::intrinsics::open_atomic_points_to(slot);
            merge_fractions points_to::<*T>(slot, _);
            close writable_ptr_slot::<T>(slot, value)();
        } {
            close Ctx();
            close_full_borrow_strong(long, writable_ptr_slot::<T>(slot, value), std::sync::atomic::ro_ptr_thread_content::<T>(slot, af, value));
            full_borrow_mono(long, k, std::sync::atomic::ro_ptr_thread_content::<T>(slot, af, value));
        }
    }
    full_borrow_into_frac(k, std::sync::atomic::ro_ptr_thread_content::<T>(slot, af, value));
    close std::sync::atomic::ro_ptr_thread_borrow::<T>(k, slot, af, value);
    leak std::sync::atomic::ro_ptr_thread_borrow::<T>(k, slot, af, value);
}

lem start_ptr_readonly<T: ?Sized>(slot: **T, k: lifetime_t, af: real, value: *T)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& 0 < af &*& af < 1 &*& *slot |-> value &*&
        slot as usize % std::intrinsics::atomic_align_of::<*T>() == 0;
    ens [q]lifetime_token(k) &*& [_]std::sync::atomic::ro_ptr_thread_borrow::<T>(k, slot, af, value) &*&
        borrow_end_token(k, writable_ptr_slot::<T>(slot, value));
{
    close writable_ptr_slot::<T>(slot, value)();
    borrow(k, writable_ptr_slot::<T>(slot, value));
    prepare_ptr_readonly::<T>(slot, k, af, value);
}

lem finish_ptr_readonly<T: ?Sized>(slot: **T, k: lifetime_t, value: *T)
    nonghost_callers_only
    req lifetime_token(k) &*& borrow_end_token(k, writable_ptr_slot::<T>(slot, value));
    ens *slot |-> value;
{
    end_lifetime(k);
    borrow_end(k, writable_ptr_slot::<T>(slot, value));
    open writable_ptr_slot::<T>(slot, value)();
}
@*/
// === file: runtime.rs ===
mod boolean;
mod pointer;
mod readonly;
#[path = "u32.rs"] mod word;
mod width;

fn main() {
    for initial in [0, 41, u32::MAX] {
        for read in [false, true] {
            unsafe { word::borrowed_pair(read, initial) };
        }
        assert_eq!(unsafe { readonly::u32_readonly_pair(initial) }, (initial, 99));
    }
    for initial in [i64::MIN, -7, 0, 42, i64::MAX] {
        assert_eq!(unsafe { readonly::i64_readonly_pair(initial) }, (initial, -99));
    }
    for initial in [false, true] {
        for mode in 0..3 {
            let (value, byte) = unsafe { boolean::bool_pair(mode, initial) };
            assert_eq!(byte, value as u8);
            if mode == 2 { assert_eq!(value, initial); }
        }
        assert_eq!(unsafe { readonly::bool_readonly_pair(initial) }, (initial, !initial));
    }
    let mut byte = 5u8;
    let mut after_byte = 9u8;
    let after_ptr = &raw mut after_byte;
    for ptr in [std::ptr::null_mut(), &raw mut byte] {
        assert!(unsafe { pointer::pointer_pair(ptr) }.1);
        assert_eq!(unsafe { readonly::ptr_readonly_pair(ptr, after_ptr) }, (ptr, after_ptr));
    }
    for (half, byte) in [(0, 0), (65535, 255), (0x3142, 0x27)] {
        for (mode, expected) in [(0, (0x3e57, 0xa6)), (1, (0x3e57, byte)), (2, (half, byte))] {
            assert_eq!(unsafe { width::width_pair(mode, half, byte) }, expected);
        }
    }
    println!("POSIX worker pairs passed");
}
