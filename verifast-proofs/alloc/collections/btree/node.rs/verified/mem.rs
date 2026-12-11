use core::{intrinsics, mem, ptr};
//@ pred <btree::mem::replace::PanicGuard>.own(t, v) = true;

/// This replaces the value behind the `v` unique reference by calling the
/// relevant function.
///
/// If a panic occurs in the `change` closure, the entire process will be aborted.
#[allow(dead_code)] // keep as illustration and for future use
#[inline]
pub(super) fn take_mut<T>(v: &mut T, change: impl FnOnce(T) -> T) /*@ req thread_token(?t) &*& t == currentThread &*& *v |-> ?before &*& <T>.own(t, before) &*& <ImplFnOnce>.own(t, change); @*//*@ ens thread_token(t) &*& *v |-> ?after &*& <T>.own(t, after) &*& <()>.own(t, result); @*//*@ on_unwind_ens thread_token(t) &*& *v |-> ?after &*& <T>.own(t, after) &*& false; @*//*@ safety_proof { call(); open_tuple_0_own(currentThread); } @*/{//~allow_dead_code
    replace(v, |value| /*@ req thread_token(?t) &*& t == currentThread &*& <ImplFnOnce>.own(t, closure_env.0) &*& <T>.own(t, value); @*//*@ ens thread_token(t) &*& <T>.own(t, result.0); @*//*@ on_unwind_ens thread_token(t); @*//*@ safety_proof { let outcome = call(); match outcome { returning(r) => { close_tuple_0_own(currentThread); tuple_0_eq(r.1); close_tuple_2_own(currentThread, r.0, r.1); } unwinding => {} } } @*/(change(value), ()))
}

/// This replaces the value behind the `v` unique reference by calling the
/// relevant function, and returns a result obtained along the way.
///
/// If a panic occurs in the `change` closure, the entire process will be aborted.
#[inline]
pub(super) fn replace<T, R>(v: &mut T, change: impl FnOnce(T) -> (T, R)) -> R /*@ req thread_token(?t) &*& t == currentThread &*& *v |-> ?before &*& <T>.own(t, before) &*& <ImplFnOnce>.own(t, change); @*//*@ ens thread_token(t) &*& *v |-> ?after &*& <T>.own(t, after) &*& <R>.own(t, result); @*//*@ on_unwind_ens thread_token(t) &*& *v |-> ?after &*& <T>.own(t, after) &*& false; @*/{//~allow_dead_code
    struct PanicGuard;
    impl Drop for PanicGuard {
        fn drop(&mut self) /*@ req true; @*//*@ ens false; @*//*@ on_unwind_ens false; @*/{
            intrinsics::abort_immediate()
        }
    }
    let guard = PanicGuard;
    //@ close_points_to(&guard);
    //@ close replace::PanicGuard_own(t, guard);
    // SAFETY: v is valid for reads and we write a new value before returning.
    let value = unsafe { ptr::read(v) };
    //@ close_tuple_1_own(t, value);
    let (new_value, ret) = change(value);
    //@ open_tuple_2_own(t, new_value, ret);
    // SAFETY: new_value is T and v is valid for writes.
    unsafe {
        ptr::write(v, new_value);
    }
    mem::forget(guard);
    //@ open_points_to(&guard);
    ret
}//~allow_dead_code
