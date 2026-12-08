// === file: bool-storage.gh ===
/*@
pred_ctor ordinary_bool(slot: *bool)(;) = *slot |-> ?value;

lem prepare_bool(slot: *bool, k: lifetime_t)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& full_borrow(k, ordinary_bool(slot));
    ens [q]lifetime_token(k) &*& [_]frac_borrow(k, sync::atomic::bool_slot_content(slot));
{
    let long = open_full_borrow_strong(k, ordinary_bool(slot), q);
    open ordinary_bool(slot)();
    {
        pred Pre() = *slot |-> ?value;
        pred Post() = sync::atomic::bool_slot_content(slot)();
        close Pre();
        produce_lem_ptr_chunk atomic_block(Pre, Post)() {
            open Pre();
            assert *slot |-> ?value;
            points_to_limits(slot);
            points_to_bool_to_u8(slot);
            if value {} else {}
            std::intrinsics::atomic_align_of_u8();
            div_rem_nonneg(slot as usize, 1);
            std::intrinsics::close_atomic_points_to_m(slot as *u8, sync::atomic::valid_bool_byte);
            close sync::atomic::bool_slot_content(slot)();
            close Post();
        } { perform_atomically(); }
        open Post();
    }
    {
        pred Ctx() = true;
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, sync::atomic::bool_slot_content(slot), long, ordinary_bool(slot))() {
            open Ctx();
            open sync::atomic::bool_slot_content(slot)();
            std::intrinsics::open_atomic_points_to(slot as *u8);
            points_to_u8_to_bool(slot as *u8);
            close ordinary_bool(slot)();
        } {
            close Ctx();
            close_full_borrow_strong(long, ordinary_bool(slot), sync::atomic::bool_slot_content(slot));
            full_borrow_mono(long, k, sync::atomic::bool_slot_content(slot));
        }
    }
    full_borrow_into_frac(k, sync::atomic::bool_slot_content(slot));
}
@*/
// === file: bool.rs ===
use crate::sync::atomic::AtomicBool;


unsafe fn bool_round_trip(initial: bool, replacement: bool) -> bool
//@ req true;
//@ ens result == replacement;
//@ on_unwind_ens false;
{
    let mut storage = initial;
    let slot = &raw mut storage;
    //@ to_u8s_(slot);
    //@ from_u8s_(slot);
    //@ close ordinary_bool(slot)();
    //@ let k = begin_lifetime();
    //@ borrow(k, ordinary_bool(slot));
    //@ prepare_bool(slot, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicBool::from_ptr/*@::<'a>@*/(slot) };
        let address = view.as_ptr();
        //@ assert address as pointer == slot as pointer;
        //@ open sync::atomic::Atomic_share::<bool>('a, currentThread, view);
        //@ let f = open_frac_borrow(k, sync::atomic::bool_slot_content(slot), 1/4);
        //@ open [f]sync::atomic::bool_slot_content(slot)();
        //@ close [f]sync::atomic::bool_slot_content(slot)();
        //@ close_frac_borrow(f, sync::atomic::bool_slot_content(slot));
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, ordinary_bool(slot));
    //@ open ordinary_bool(slot)();
    let recovered = unsafe { *slot };
    //@ points_to_bool_to_u8(slot);
    let byte = unsafe { *slot.cast::<u8>() };
    //@ if recovered {} else {}
    //@ assert byte == if recovered { 1 } else { 0 };
    //@ points_to_u8_to_bool(slot as *u8);
    unsafe { *slot = replacement };
    unsafe { *slot }
}

// Rustc evaluates the two XOR entries on the entire valid byte domain.
// The production XOR(true) and swap(true) call edges are checked in MIR.
const XOR_FALSE_TRUE: u8 = 0u8 ^ 1;
const XOR_TRUE_TRUE: u8 = 1u8 ^ 1;
const _: () = assert!(!(0u8 & 0u8) == 255);

unsafe fn nand_byte(old: u8, argument: u8) -> u8
//@ req sync::atomic::valid_bool_byte(old) == true &*& sync::atomic::valid_bool_byte(argument) == true;
//@ ens sync::atomic::valid_bool_byte(result) == true &*& (result == 1) == !(old == 1 && argument == 1);
//@ on_unwind_ens false;
{
    if argument == 1 {
        if old == 0 { XOR_FALSE_TRUE } else { XOR_TRUE_TRUE }
    } else {
        1
    }
}
// === file: bool-access.rs ===
// This module also contains the checked ordinary_bool and prepare_bool lemmas.
unsafe fn borrowed_bool_access(initial: bool, replacement: bool)
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    use crate::sync::atomic::Ordering;
    let mut value = initial;
    let slot = &raw mut value;
    //@ to_u8s_(slot);
    //@ from_u8s_(slot);
    //@ let k = begin_lifetime();
    //@ close ordinary_bool(slot)();
    //@ borrow(k, ordinary_bool(slot));
    //@ prepare_bool(slot, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicBool::from_ptr/*@::<'a>@*/(slot) };
        //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Relaxed);
        view.store(replacement, Ordering::Relaxed);
        //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Acquire);
        let _ = view.load(Ordering::Acquire);
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, ordinary_bool(slot));
    //@ open ordinary_bool(slot)();
    let recovered = unsafe { *slot };
    //@ points_to_bool_to_u8(slot);
    let byte = unsafe { *slot.cast::<u8>() };
    //@ if recovered {} else {}
    //@ assert byte == if recovered { 1 } else { 0 };
    //@ points_to_u8_to_bool(slot as *u8);
    unsafe { *slot = replacement };
}
unsafe fn shared_bool_view<'a>(ptr: *mut bool) -> &'a AtomicBool
//@ req [?q]lifetime_token('a) &*& [_]frac_borrow('a, sync::atomic::bool_slot_content(ptr)) &*& ref_origin(ptr) == ptr;
//@ ens [q]lifetime_token('a) &*& [_]frac_borrow('a, sync::atomic::bool_slot_content(ref_origin(result))) &*& [_]frac_borrow('a, ref_initialized_(result)) &*& ref_origin(result) as pointer == ptr as pointer;
//@ on_unwind_ens false;
{
    let result = unsafe { AtomicBool::from_ptr/*@::<'a>@*/(ptr) };
    //@ open sync::atomic::Atomic_share::<bool>('a, currentThread, result);
    result
}

unsafe fn shared_bool_store(receiver: &AtomicBool, val: bool, order: crate::sync::atomic::Ordering)
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, sync::atomic::bool_slot_content(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& order != sync::atomic::Ordering::Acquire &*& order != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<bool>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<bool>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    receiver.store(val, order)
}

unsafe fn shared_bool_load(receiver: &AtomicBool, order: crate::sync::atomic::Ordering) -> bool
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, sync::atomic::bool_slot_content(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& order != sync::atomic::Ordering::Release &*& order != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<bool>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<bool>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    receiver.load(order)
}
// === file: bool-rmw.rs ===
// The enclosing proof module supplies ordinary_bool, prepare_bool and AtomicBool.
unsafe fn borrowed_bool_rmw(initial: bool, operand: bool, order: crate::sync::atomic::Ordering) -> (bool, u8)
//@ req true;
//@ ens result.1 == if result.0 { 1 } else { 0 };
//@ on_unwind_ens false;
{
    let mut value = initial;
    let slot = &raw mut value;
    let byte = slot.cast::<u8>();
    //@ to_u8s_(slot);
    //@ from_u8s_(slot);
    //@ let k = begin_lifetime();
    //@ close ordinary_bool(slot)();
    //@ borrow(k, ordinary_bool(slot));
    //@ prepare_bool(slot, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicBool::from_ptr/*@::<'a>@*/(slot) };
        //@ close sync::atomic::Ordering_own(currentThread, order);
        let old = view.swap(operand, order);
        //@ close sync::atomic::Ordering_own(currentThread, order);
        let previous = view.fetch_and(old, order);
        //@ close sync::atomic::Ordering_own(currentThread, order);
        let previous = view.fetch_or(previous, order);
        //@ close sync::atomic::Ordering_own(currentThread, order);
        let previous = view.fetch_xor(previous, order);
        //@ close sync::atomic::Ordering_own(currentThread, order);
        let _ = view.fetch_nand(previous, order);
        //@ close sync::atomic::Ordering_own(currentThread, order);
        let _ = view.fetch_not(order);
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, ordinary_bool(slot));
    //@ open ordinary_bool(slot)();
    let recovered = unsafe { *slot };
    //@ points_to_bool_to_u8(slot);
    let encoded = unsafe { *byte };
    //@ if recovered {} else {}
    //@ points_to_u8_to_bool(byte);
    (recovered, encoded)
}

macro_rules! byte_row {
    ($old:expr, $arg:expr) => {{
        const AND: u8 = $old & $arg;
        const OR: u8 = $old | $arg;
        const XOR: u8 = $old ^ $arg;
        const NAND: u8 = !($old & $arg);
        (AND, OR, XOR, NAND)
    }};
}

// Each value comes from the fixed Rust compiler's byte arithmetic.
unsafe fn byte_results(old: u8, arg: u8) -> (u8, u8, u8, u8)
//@ req sync::atomic::valid_bool_byte(old) == true &*& sync::atomic::valid_bool_byte(arg) == true;
//@ ens result.0 == sync::atomic::bool_byte_after(sync::atomic::byte_and, old, arg) &*& result.1 == sync::atomic::bool_byte_after(sync::atomic::byte_or, old, arg) &*& result.2 == sync::atomic::bool_byte_after(sync::atomic::byte_xor, old, arg) &*& result.3 == sync::atomic::bool_byte_after(sync::atomic::byte_nand, old, arg);
//@ on_unwind_ens false;
{
    if old == 0 {
        if arg == 0 { byte_row!(0u8, 0u8) } else { byte_row!(0u8, 1u8) }
    } else if arg == 0 {
        byte_row!(1u8, 0u8)
    } else {
        byte_row!(1u8, 1u8)
    }
}
unsafe fn shared_bool_nand(receiver: &AtomicBool, val: bool, order: crate::sync::atomic::Ordering) -> bool
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, sync::atomic::bool_slot_content(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver));
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<bool>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<bool>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    receiver.fetch_nand(val, order)
}

unsafe fn shared_bool_and(receiver: &AtomicBool, val: bool, order: crate::sync::atomic::Ordering) -> bool
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, sync::atomic::bool_slot_content(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver));
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<bool>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<bool>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    receiver.fetch_and(val, order)
}
// === file: bool_cas_byte_client.rs ===
// A client of the two real unsafe helpers. The production Bool public bodies
// and their target-dependent accesses are independently tracked in the compiler receipts.
use super::{AtomicBool, Ordering, atomic_compare_exchange, atomic_compare_exchange_weak};

unsafe fn strong_byte(view: &AtomicBool, expected: bool, next: bool, success: Ordering, failure: Ordering) -> Result<u8, u8>
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::Atomic_share::<bool>(k, currentThread, view) &*& thread_token(currentThread);
//@ ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& result::Result_own::<u8,u8>(currentThread, result) &*& match result { Result::Ok(v) => sync::atomic::valid_bool_byte(v) == true &*& (v != 0) == expected, Result::Err(v) => sync::atomic::valid_bool_byte(v) == true &*& (v != 0) != expected };
//@ on_unwind_ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& (failure == sync::atomic::Ordering::Release || failure == sync::atomic::Ordering::AcqRel);
{
    //@ sync::atomic::begin_bool_access(view, k, currentThread, q/2, failure != sync::atomic::Ordering::Release && failure != sync::atomic::Ordering::AcqRel);
    //@ if expected {} else {}
    //@ if next {} else {}
    //@ vf_on_normal_return(sync::atomic::end_bool_access(view));
    unsafe { atomic_compare_exchange(view.as_ptr().cast::<u8>(), expected as u8, next as u8, success, failure) }
}

unsafe fn weak_byte(view: &AtomicBool, expected: bool, next: bool, success: Ordering, failure: Ordering) -> Result<u8, u8>
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::Atomic_share::<bool>(k, currentThread, view) &*& thread_token(currentThread);
//@ ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& result::Result_own::<u8,u8>(currentThread, result) &*& match result { Result::Ok(v) => sync::atomic::valid_bool_byte(v) == true &*& (v != 0) == expected, Result::Err(v) => sync::atomic::valid_bool_byte(v) == true };
//@ on_unwind_ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& (failure == sync::atomic::Ordering::Release || failure == sync::atomic::Ordering::AcqRel);
{
    //@ sync::atomic::begin_bool_access(view, k, currentThread, q/2, failure != sync::atomic::Ordering::Release && failure != sync::atomic::Ordering::AcqRel);
    //@ if expected {} else {}
    //@ if next {} else {}
    //@ vf_on_normal_return(sync::atomic::end_bool_access(view));
    unsafe { atomic_compare_exchange_weak(view.as_ptr().cast::<u8>(), expected as u8, next as u8, success, failure) }
}

unsafe fn recovered(initial: bool, expected: bool, next: bool, after: bool) -> (Result<u8,u8>, Result<u8,u8>, bool)
//@ req thread_token(currentThread);
//@ ens thread_token(currentThread) &*& result::Result_own::<u8,u8>(currentThread, result.0) &*& result::Result_own::<u8,u8>(currentThread, result.1) &*& result.2 == after;
//@ on_unwind_ens false;
{
    let mut value = initial;
    let p = &raw mut value;
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ close ordinary_bool(p)();
    //@ let k = begin_lifetime();
    //@ borrow(k, ordinary_bool(p));
    //@ prepare_bool(p, k);
    let strong;
    let weak;
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicBool::from_ptr/*@::<'a>@*/(p) };
        strong = unsafe { strong_byte(view, expected, next, Ordering::Relaxed, Ordering::Relaxed) };
        weak = unsafe { weak_byte(view, expected, next, Ordering::Relaxed, Ordering::Relaxed) };
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, ordinary_bool(p));
    //@ open ordinary_bool(p)();
    let old = unsafe { *p };
    //@ points_to_bool_to_u8(p);
    let byte = unsafe { *p.cast::<u8>() };
    //@ if old {} else {}
    //@ assert byte == if old { 1 } else { 0 };
    //@ points_to_u8_to_bool(p as *u8);
    unsafe { *p = after };
    (strong, weak, unsafe { *p })
}
