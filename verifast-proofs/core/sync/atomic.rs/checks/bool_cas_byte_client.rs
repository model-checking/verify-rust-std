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
