use core::{intrinsics, mem, ptr};
//@ pred <btree::mem::replace::PanicGuard>.own(t, v) = true;
/*@
pred take_mut_cap<T, ImplFnOnce>(t: thread_id_t, change: ImplFnOnce, info: pair<pair<pred((T,)), pred(T)>, pair<pred(), pred()>>) =
    match info { pair(pp, uo) => match pp { pair(pre, post) => match uo { pair(unwind, on_drop) =>
        std::ops::fn_once_spec::<ImplFnOnce, (T,), T>(t, change, pre, post, unwind, on_drop)
    } } };

pred_ctor take_mut_pre<T>(t: thread_id_t, info: pair<pair<pred((T,)), pred(T)>, pair<pred(), pred()>>)(args: (T,)) =
    match info { pair(pp, uo) => match pp { pair(pre, post) => pre(args) } };

pred_ctor take_mut_post<T>(t: thread_id_t, info: pair<pair<pred((T,)), pred(T)>, pair<pred(), pred()>>)(res: (T, ())) =
    match info { pair(pp, uo) => match pp { pair(pre, post) => match uo { pair(unwind, on_drop) =>
        std::ops::fn_once_outcome::<T>(post, unwind, some(res.0)) &*& res.1 == std_tuple_0_ {}
    } } };

pred_ctor take_mut_unwind<T>(t: thread_id_t, info: pair<pair<pred((T,)), pred(T)>, pair<pred(), pred()>>)() =
    match info { pair(pp, uo) => match pp { pair(pre, post) => match uo { pair(unwind, on_drop) =>
        std::ops::fn_once_outcome::<T>(post, unwind, none)
    } } };

pred_ctor take_mut_drop<T>(t: thread_id_t, info: pair<pair<pred((T,)), pred(T)>, pair<pred(), pred()>>)() =
    match info { pair(pp, uo) => match uo { pair(unwind, on_drop) => on_drop() } };

lem take_mut_drop_lem<T, ImplFnOnce: ?Sized>(t: thread_id_t, info: pair<pair<pred((T,)), pred(T)>, pair<pred(), pred()>>, change: ImplFnOnce)
    req take_mut_cap::<T, ImplFnOnce>(t, change, info);
    ens <ImplFnOnce>.own(t, change) &*& take_mut_drop::<T>(t, info)();
{
    open take_mut_cap::<T, ImplFnOnce>(t, change, info);
    std::ops::fn_once_drop::<ImplFnOnce, (T,), T>(t, change);
    close take_mut_drop::<T>(t, info)();
}
@*/

/// This replaces the value behind the `v` unique reference by calling the
/// relevant function.
///
/// If a panic occurs in the `change` closure, the entire process will be aborted.
#[allow(dead_code)] // keep as illustration and for future use
#[inline]
pub(super) fn take_mut<T>(v: &mut T, change: impl FnOnce(T) -> T) /*@ req thread_token(?t) &*& t == currentThread &*& *v |-> ?before &*& std::ops::fn_once_spec::<ImplFnOnce, (T,), T>(t, change, ?pre, ?post, ?unwind, ?on_drop) &*& pre(std_tuple_1_::<T> { 0: before }); @*//*@ ens thread_token(t) &*& *v |-> ?after &*& take_mut_post::<T>(t, pair(pair(pre, post), pair(unwind, on_drop)))(std_tuple_2_::<T, ()> { 0: after, 1: result }); @*//*@ on_unwind_ens false; @*//*@ safety_proof { assert *v |-> ?before; std::ops::fn_once_from_own::<ImplFnOnce, (T,), T>(currentThread, change); close_tuple_1_own(currentThread, before); close std::ops::fn_once_own_pre::<(T,)>(currentThread)(std_tuple_1_::<T> { 0: before }); let info = pair(pair(std::ops::fn_once_own_pre::<(T,)>(currentThread), std::ops::fn_once_own_post::<T>(currentThread)), pair(std::ops::fn_once_true, std::ops::fn_once_true)); let outcome = call(); match outcome { returning(r) => { open take_mut_post::<T>(currentThread, info)(_); open std::ops::fn_once_outcome::<T>(_, _, some(_)); open std::ops::fn_once_own_post::<T>(currentThread)(_); } unwinding => {} } } @*/{//~allow_dead_code
    //@ let info = pair(pair(pre, post), pair(unwind, on_drop));
    //@ close take_mut_cap::<T, ImplFnOnce>(t, change, info);
    //@ close take_mut_pre::<T>(t, info)(std_tuple_1_::<T> { 0: before });
    replace(v, |value| /*@ fn_once_contract take_mut_cap, take_mut_pre<T>, take_mut_post<T>, take_mut_unwind<T>, take_mut_drop<T>, take_mut_drop_lem; @*//*@ req thread_token(?t) &*& t == currentThread &*& std::ops::fn_once_spec::<ImplFnOnce, (T,), T>(t, closure_env.0, ?pre0, ?post0, ?unwind0, ?on_drop0) &*& pre0(std_tuple_1_::<T> { 0: value }); @*//*@ ens thread_token(t) &*& std::ops::fn_once_outcome::<T>(post0, unwind0, some(result.0)) &*& result.1 == std_tuple_0_ {}; @*//*@ on_unwind_ens thread_token(t) &*& std::ops::fn_once_outcome::<T>(post0, unwind0, none); @*/(change(value), ()))
}//~allow_dead_code

/// This replaces the value behind the `v` unique reference by calling the
/// relevant function, and returns a result obtained along the way.
///
/// If a panic occurs in the `change` closure, the entire process will be aborted.
#[inline]
pub(super) fn replace<T, R>(v: &mut T, change: impl FnOnce(T) -> (T, R)) -> R /*@ req thread_token(?t) &*& t == currentThread &*& *v |-> ?before &*& std::ops::fn_once_spec::<ImplFnOnce, (T,), (T, R)>(t, change, ?pre, ?post, ?unwind, ?on_drop) &*& pre(std_tuple_1_::<T> { 0: before }); @*//*@ ens thread_token(t) &*& *v |-> ?after &*& post(std_tuple_2_::<T, R> { 0: after, 1: result }); @*//*@ on_unwind_ens false; @*/{//~allow_dead_code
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
    //@ close exists::<std::ptr::read_mode<T>>(std::ptr::read_raw);
    let value = unsafe { ptr::read(v) };
    let (new_value, ret) = change(value);
    //@ open std::ops::fn_once_outcome::<(T, R)>(post, unwind, some(_));
    // SAFETY: new_value is T and v is valid for writes.
    unsafe {
        ptr::write(v, new_value);
    }
    mem::forget(guard);
    //@ open_points_to(&guard);
    ret
}//~allow_dead_code
