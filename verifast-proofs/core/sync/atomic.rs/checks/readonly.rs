// Read-only fractional borrow witnesses for AtomicBool and AtomicU32.
// Models concurrent atomic loads and guaranteed-failing compare_exchange(_weak)
// alongside ordinary non-atomic reads on native 8-bit CAS targets.
use super::{
    AtomicBool, AtomicU32, Ordering, atomic_compare_exchange, atomic_compare_exchange_weak,
    atomic_store,
};

/*@
pred keep_u8(p: *u8, f: real, v: u8) = [f](*p |-> v);
pred keep_u32(p: *u32, f: real, v: u32) = [f](*p |-> v);
pred_ctor writable_bool_slot(slot: *bool, value: bool)(;) =
    *slot |-> value;

lem prepare_bool_readonly(slot: *bool, k: lifetime_t, af: real, value: bool)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& 0 < af &*& af < 1 &*& full_borrow(k, writable_bool_slot(slot, value));
    ens [q]lifetime_token(k) &*& [_]sync::atomic::ro_bool_borrow(k, slot, af, value);
{
    let long = open_full_borrow_strong(k, writable_bool_slot(slot, value), q);
    open writable_bool_slot(slot, value)();
    {
        pred Pre() = 0 < af &*& af < 1 &*& *slot |-> value;
        pred Post() = sync::atomic::ro_bool_content(slot, af, value)();
        close Pre();
        produce_lem_ptr_chunk atomic_block(Pre, Post)() {
            open Pre();
            points_to_limits(slot);
            points_to_bool_to_u8(slot);
            if value {} else {}
            close keep_u8(slot as *u8, 1 - af, if value { 1 } else { 0 });
            std::intrinsics::atomic_align_of_u8();
            div_rem_nonneg(slot as usize, 1);
            std::intrinsics::close_atomic_points_to_m(slot as *u8, (sync::atomic::is_bool_byte)(if value { 1 } else { 0 }));
            open keep_u8(slot as *u8, 1 - af, if value { 1 } else { 0 });
            close sync::atomic::ro_bool_content(slot, af, value)();
            close Post();
        } { perform_atomically(); }
        open Post();
    }
    {
        pred Ctx() = 0 < af &*& af < 1;
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, sync::atomic::ro_bool_content(slot, af, value), long, writable_bool_slot(slot, value))() {
            open Ctx();
            open sync::atomic::ro_bool_content(slot, af, value)();
            std::intrinsics::open_atomic_points_to(slot as *u8);
            if value {} else {}
            merge_fractions points_to::<u8>(slot as *u8, _);
            points_to_u8_to_bool(slot as *u8);
            close writable_bool_slot(slot, value)();
        } {
            close Ctx();
            close_full_borrow_strong(long, writable_bool_slot(slot, value), sync::atomic::ro_bool_content(slot, af, value));
            full_borrow_mono(long, k, sync::atomic::ro_bool_content(slot, af, value));
        }
    }
    full_borrow_into_frac(k, sync::atomic::ro_bool_content(slot, af, value));
    close sync::atomic::ro_bool_borrow(k, slot, af, value);
    leak sync::atomic::ro_bool_borrow(k, slot, af, value);
}

pred_ctor writable_u32_slot(slot: *u32, value: u32)(;) =
    *slot |-> value;

lem prepare_u32_readonly(slot: *u32, k: lifetime_t, af: real, value: u32)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& 0 < af &*& af < 1 &*& full_borrow(k, writable_u32_slot(slot, value)) &*&
        slot as usize % std::intrinsics::atomic_align_of::<u32>() == 0;
    ens [q]lifetime_token(k) &*& [_]sync::atomic::ro_u32_borrow(k, slot, af, value);
{
    let long = open_full_borrow_strong(k, writable_u32_slot(slot, value), q);
    open writable_u32_slot(slot, value)();
    {
        pred Pre() = 0 < af &*& af < 1 &*& *slot |-> value &*&
            slot as usize % std::intrinsics::atomic_align_of::<u32>() == 0;
        pred Post() = sync::atomic::ro_u32_content(slot, af, value)();
        close Pre();
        produce_lem_ptr_chunk atomic_block(Pre, Post)() {
            open Pre();
            points_to_limits(slot);
            close keep_u32(slot, 1 - af, value);
            std::intrinsics::close_atomic_points_to_m(slot, (sync::atomic::is_u32_val)(value));
            open keep_u32(slot, 1 - af, value);
            close sync::atomic::ro_u32_content(slot, af, value)();
            close Post();
        } { perform_atomically(); }
        open Post();
    }
    {
        pred Ctx() = 0 < af &*& af < 1;
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, sync::atomic::ro_u32_content(slot, af, value), long, writable_u32_slot(slot, value))() {
            open Ctx();
            open sync::atomic::ro_u32_content(slot, af, value)();
            std::intrinsics::open_atomic_points_to(slot);
            merge_fractions points_to::<u32>(slot, _);
            close writable_u32_slot(slot, value)();
        } {
            close Ctx();
            close_full_borrow_strong(long, writable_u32_slot(slot, value), sync::atomic::ro_u32_content(slot, af, value));
            full_borrow_mono(long, k, sync::atomic::ro_u32_content(slot, af, value));
        }
    }
    full_borrow_into_frac(k, sync::atomic::ro_u32_content(slot, af, value));
    close sync::atomic::ro_u32_borrow(k, slot, af, value);
    leak sync::atomic::ro_u32_borrow(k, slot, af, value);
}
@*/

unsafe fn ro_bool_from_ptr<'a>(ptr: *mut bool) -> &'a AtomicBool
//@ req [?q]lifetime_token('a) &*& [_]sync::atomic::ro_bool_borrow('a, ptr, ?af, ?val) &*& ref_origin(ptr) == ptr;
//@ ens [q]lifetime_token('a) &*& [_]sync::atomic::ro_bool_borrow('a, ref_origin(result), af, val) &*& [_]frac_borrow('a, ref_initialized_(result)) &*& ref_origin(result) as pointer == ptr as pointer;
//@ on_unwind_ens false;
{
    let view = unsafe { AtomicBool::from_ptr/*@::<'a>@*/(ptr) };
    view
}

unsafe fn ro_bool_load(receiver: &AtomicBool, order: Ordering) -> bool
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::ro_bool_borrow(k, ref_origin(receiver), ?af, ?val) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& order != sync::atomic::Ordering::Release &*& order != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ close sync::atomic::Atomic_share::<bool>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<bool>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    receiver.load(order)
}

unsafe fn ro_bool_store(receiver: &AtomicBool, val: bool, order: Ordering)
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, sync::atomic::rw_bool_content(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& order != sync::atomic::Ordering::Acquire &*& order != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ let f = open_frac_borrow(k, sync::atomic::rw_bool_content(ref_origin(receiver)), q/2);
    //@ open [f]sync::atomic::rw_bool_content(ref_origin(receiver))();
    //@ close sync::atomic::ordering_access(ref_origin(receiver) as *u8, true, f, 1, sync::atomic::valid_bool_byte);
    //@ if val {} else {}
    unsafe {
        atomic_store::<_, /* VOLATILE */ false>(receiver.as_ptr().cast::<u8>(), val as u8, order);
    }
    //@ close [f]sync::atomic::rw_bool_content(ref_origin(receiver))();
    //@ close_frac_borrow(f, sync::atomic::rw_bool_content(ref_origin(receiver)));
}

unsafe fn ro_bool_compare_exchange(
    receiver: &AtomicBool,
    current: bool,
    new: bool,
    success: Ordering,
    failure: Ordering,
) -> Result<bool, bool>
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::ro_bool_borrow(k, ref_origin(receiver), ?af, ?actual) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& (if af == 1 { new == actual || current != actual } else { current != actual }) &*& failure != sync::atomic::Ordering::Release &*& failure != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k) &*& result::Result_own::<bool, bool>(currentThread, result) &*& match result { Result::Ok(v) => af == 1 &*& v == actual &*& v == current, Result::Err(v) => v == actual &*& v != current };
//@ on_unwind_ens false;
{
    //@ open sync::atomic::ro_bool_borrow(k, ref_origin(receiver), af, actual);
    //@ let f = open_frac_borrow(k, sync::atomic::ro_bool_content(ref_origin(receiver), af, actual), q/2);
    //@ open [f]sync::atomic::ro_bool_content(ref_origin(receiver), af, actual)();
    //@ if actual {} else {}
    //@ if current {} else {}
    //@ if new {} else {}
    //@ close sync::atomic::ordering_access(ref_origin(receiver) as *u8, true, f, af, (sync::atomic::is_bool_byte)(if actual { 1 } else { 0 }));
    let raw = unsafe {
        atomic_compare_exchange(receiver.as_ptr().cast::<u8>(), current as u8, new as u8, success, failure)
    };
    //@ close [f]sync::atomic::ro_bool_content(ref_origin(receiver), af, actual)();
    //@ close_frac_borrow(f, sync::atomic::ro_bool_content(ref_origin(receiver), af, actual));
    //@ open result::Result_own::<u8, u8>(currentThread, raw);
    /*@ match raw {
        Result::Ok(v) => {
            open u8_own(currentThread, v);
            close bool_own(currentThread, v != 0);
            close result::Result_own::<bool, bool>(currentThread, result::Result::Ok(v != 0));
        }
        Result::Err(v) => {
            open u8_own(currentThread, v);
            close bool_own(currentThread, v != 0);
            close result::Result_own::<bool, bool>(currentThread, result::Result::Err(v != 0));
        }
    } @*/
    match raw {
        Ok(x) => Ok(x != 0),
        Err(x) => Err(x != 0),
    }
}

unsafe fn ro_bool_compare_exchange_weak(
    receiver: &AtomicBool,
    current: bool,
    new: bool,
    success: Ordering,
    failure: Ordering,
) -> Result<bool, bool>
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::ro_bool_borrow(k, ref_origin(receiver), ?af, ?actual) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& (if af == 1 { new == actual || current != actual } else { current != actual }) &*& failure != sync::atomic::Ordering::Release &*& failure != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k) &*& result::Result_own::<bool, bool>(currentThread, result) &*& match result { Result::Ok(v) => af == 1 &*& v == actual &*& v == current, Result::Err(v) => v == actual };
//@ on_unwind_ens false;
{
    //@ open sync::atomic::ro_bool_borrow(k, ref_origin(receiver), af, actual);
    //@ let f = open_frac_borrow(k, sync::atomic::ro_bool_content(ref_origin(receiver), af, actual), q/2);
    //@ open [f]sync::atomic::ro_bool_content(ref_origin(receiver), af, actual)();
    //@ if actual {} else {}
    //@ if current {} else {}
    //@ if new {} else {}
    //@ close sync::atomic::ordering_access(ref_origin(receiver) as *u8, true, f, af, (sync::atomic::is_bool_byte)(if actual { 1 } else { 0 }));
    let raw = unsafe {
        atomic_compare_exchange_weak(receiver.as_ptr().cast::<u8>(), current as u8, new as u8, success, failure)
    };
    //@ close [f]sync::atomic::ro_bool_content(ref_origin(receiver), af, actual)();
    //@ close_frac_borrow(f, sync::atomic::ro_bool_content(ref_origin(receiver), af, actual));
    //@ open result::Result_own::<u8, u8>(currentThread, raw);
    /*@ match raw {
        Result::Ok(v) => {
            open u8_own(currentThread, v);
            close bool_own(currentThread, v != 0);
            close result::Result_own::<bool, bool>(currentThread, result::Result::Ok(v != 0));
        }
        Result::Err(v) => {
            open u8_own(currentThread, v);
            close bool_own(currentThread, v != 0);
            close result::Result_own::<bool, bool>(currentThread, result::Result::Err(v != 0));
        }
    } @*/
    match raw {
        Ok(x) => Ok(x != 0),
        Err(x) => Err(x != 0),
    }
}

unsafe fn ro_u32_from_ptr<'a>(ptr: *mut u32) -> &'a AtomicU32
//@ req [?q]lifetime_token('a) &*& [_]sync::atomic::ro_u32_borrow('a, ptr, ?af, ?val) &*& ref_origin(ptr) == ptr;
//@ ens [q]lifetime_token('a) &*& [_]sync::atomic::ro_u32_borrow('a, ref_origin(result), af, val) &*& [_]frac_borrow('a, ref_initialized_(result)) &*& ref_origin(result) as *_ == ptr as *_;
//@ on_unwind_ens false;
{
    let view = unsafe { AtomicU32::from_ptr/*@::<'a>@*/(ptr) };
    view
}

unsafe fn ro_u32_load(receiver: &AtomicU32, order: Ordering) -> u32
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::ro_u32_borrow(k, ref_origin(receiver), ?af, ?val) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& order != sync::atomic::Ordering::Release &*& order != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ close sync::atomic::Atomic_share::<u32>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<u32>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    receiver.load(order)
}

unsafe fn ro_u32_store(receiver: &AtomicU32, val: u32, order: Ordering)
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, sync::atomic::rw_u32_content(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& order != sync::atomic::Ordering::Acquire &*& order != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ let f = open_frac_borrow(k, sync::atomic::rw_u32_content(ref_origin(receiver)), q/2);
    //@ open [f]sync::atomic::rw_u32_content(ref_origin(receiver))();
    //@ close sync::atomic::ordering_access(ref_origin(receiver) as *u32, true, f, 1, sync::atomic::accepts_word);
    unsafe {
        atomic_store::<_, /* VOLATILE */ false>(receiver.as_ptr(), val, order);
    }
    //@ close [f]sync::atomic::rw_u32_content(ref_origin(receiver))();
    //@ close_frac_borrow(f, sync::atomic::rw_u32_content(ref_origin(receiver)));
}

unsafe fn ro_u32_compare_exchange(
    receiver: &AtomicU32,
    current: u32,
    new: u32,
    success: Ordering,
    failure: Ordering,
) -> Result<u32, u32>
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::ro_u32_borrow(k, ref_origin(receiver), ?af, ?actual) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& (if af == 1 { new == actual || current != actual } else { current != actual }) &*& failure != sync::atomic::Ordering::Release &*& failure != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k) &*& result::Result_own::<u32, u32>(currentThread, result) &*& match result { Result::Ok(v) => af == 1 &*& v == actual &*& v == current, Result::Err(v) => v == actual &*& v != current };
//@ on_unwind_ens false;
{
    //@ open sync::atomic::ro_u32_borrow(k, ref_origin(receiver), af, actual);
    //@ let f = open_frac_borrow(k, sync::atomic::ro_u32_content(ref_origin(receiver), af, actual), q/2);
    //@ open [f]sync::atomic::ro_u32_content(ref_origin(receiver), af, actual)();
    //@ close sync::atomic::ordering_access(ref_origin(receiver) as *u32, true, f, af, (sync::atomic::is_u32_val)(actual));
    let out = unsafe {
        atomic_compare_exchange(receiver.as_ptr(), current, new, success, failure)
    };
    //@ close [f]sync::atomic::ro_u32_content(ref_origin(receiver), af, actual)();
    //@ close_frac_borrow(f, sync::atomic::ro_u32_content(ref_origin(receiver), af, actual));
    out
}

unsafe fn ro_u32_compare_exchange_weak(
    receiver: &AtomicU32,
    current: u32,
    new: u32,
    success: Ordering,
    failure: Ordering,
) -> Result<u32, u32>
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::ro_u32_borrow(k, ref_origin(receiver), ?af, ?actual) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& (if af == 1 { new == actual || current != actual } else { current != actual }) &*& failure != sync::atomic::Ordering::Release &*& failure != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k) &*& result::Result_own::<u32, u32>(currentThread, result) &*& match result { Result::Ok(v) => af == 1 &*& v == actual &*& v == current, Result::Err(v) => v == actual };
//@ on_unwind_ens false;
{
    //@ open sync::atomic::ro_u32_borrow(k, ref_origin(receiver), af, actual);
    //@ let f = open_frac_borrow(k, sync::atomic::ro_u32_content(ref_origin(receiver), af, actual), q/2);
    //@ open [f]sync::atomic::ro_u32_content(ref_origin(receiver), af, actual)();
    //@ close sync::atomic::ordering_access(ref_origin(receiver) as *u32, true, f, af, (sync::atomic::is_u32_val)(actual));
    let out = unsafe {
        atomic_compare_exchange_weak(receiver.as_ptr(), current, new, success, failure)
    };
    //@ close [f]sync::atomic::ro_u32_content(ref_origin(receiver), af, actual)();
    //@ close_frac_borrow(f, sync::atomic::ro_u32_content(ref_origin(receiver), af, actual));
    out
}

unsafe fn ro_bool_local_round_trip(initial: bool, next: bool, after: bool) -> (bool, bool)
//@ req true;
//@ ens result.0 == initial &*& result.1 == after;
//@ on_unwind_ens false;
{
    let mut value = initial;
    let p = &raw mut value;
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ close writable_bool_slot(p, initial)();
    //@ let k = begin_lifetime();
    //@ borrow(k, writable_bool_slot(p, initial));
    //@ prepare_bool_readonly(p, k, 1/2, initial);
    let plain;
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicBool::from_ptr/*@::<'a>@*/(p) };
        // CH7_RO_BOOL_LIVE
        //@ open sync::atomic::ro_bool_borrow(k, p, 1/2, initial);
        //@ let fp = open_frac_borrow(k, sync::atomic::ro_bool_content(p, 1/2, initial), 1/4);
        //@ open [fp]sync::atomic::ro_bool_content(p, 1/2, initial)();
        //@ if initial {} else {}
        plain = unsafe { *p.cast::<u8>() != 0 };
        //@ close [fp]sync::atomic::ro_bool_content(p, 1/2, initial)();
        //@ close_frac_borrow(fp, sync::atomic::ro_bool_content(p, 1/2, initial));
        //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Relaxed);
        let _loaded = view.load(Ordering::Relaxed);
        let strong = unsafe { ro_bool_compare_exchange(view, !initial, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<bool, bool>(currentThread, strong);
        /*@ match strong { Result::Ok(v) => {} Result::Err(v) => { open bool_own(currentThread, v); assert v == initial; } } @*/
        let weak = unsafe { ro_bool_compare_exchange_weak(view, !initial, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<bool, bool>(currentThread, weak);
        /*@ match weak { Result::Ok(v) => {} Result::Err(v) => { open bool_own(currentThread, v); assert v == initial; } } @*/
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, writable_bool_slot(p, initial));
    //@ open writable_bool_slot(p, initial)();
    unsafe { *p = after };
    (plain, unsafe { *p })
}

unsafe fn ro_u32_local_round_trip(initial: u32, next: u32, after: u32) -> (u32, u32)
//@ req std::intrinsics::atomic_align_of::<u32>() == std::mem::align_of::<u32>();
//@ ens result.0 == initial &*& result.1 == after;
//@ on_unwind_ens false;
{
    let mut value = initial;
    let p = &raw mut value;
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ close writable_u32_slot(p, initial)();
    //@ let k = begin_lifetime();
    //@ borrow(k, writable_u32_slot(p, initial));
    //@ prepare_u32_readonly(p, k, 1/2, initial);
    let mismatch = if initial == 0 { 1 } else { 0 };
    let plain;
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicU32::from_ptr/*@::<'a>@*/(p) };
        // CH7_RO_U32_LIVE
        //@ open sync::atomic::ro_u32_borrow(k, p, 1/2, initial);
        //@ let fp = open_frac_borrow(k, sync::atomic::ro_u32_content(p, 1/2, initial), 1/4);
        //@ open [fp]sync::atomic::ro_u32_content(p, 1/2, initial)();
        plain = unsafe { *p };
        //@ close [fp]sync::atomic::ro_u32_content(p, 1/2, initial)();
        //@ close_frac_borrow(fp, sync::atomic::ro_u32_content(p, 1/2, initial));
        //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Relaxed);
        let _loaded = view.load(Ordering::Relaxed);
        let strong = unsafe { ro_u32_compare_exchange(view, mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<u32, u32>(currentThread, strong);
        /*@ match strong { Result::Ok(v) => {} Result::Err(v) => { open u32_own(currentThread, v); assert v == initial; } } @*/
        let weak = unsafe { ro_u32_compare_exchange_weak(view, mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<u32, u32>(currentThread, weak);
        /*@ match weak { Result::Ok(v) => {} Result::Err(v) => { open u32_own(currentThread, v); assert v == initial; } } @*/
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, writable_u32_slot(p, initial));
    //@ open writable_u32_slot(p, initial)();
    unsafe { *p = after };
    (plain, unsafe { *p })
}
