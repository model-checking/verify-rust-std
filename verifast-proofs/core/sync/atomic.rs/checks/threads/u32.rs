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
