
// A small client, not part of the library: it shows that the four functions that can panic change nothing when they do, and that
// the slot can be used again afterwards. `verify.sh` adds it to the end of a copy of `verified/sync/atomic.rs` (three of the four
// functions are private), because the refinement checker accepts no function there that `original/` does not have.
//
// `only_value(v0)` is the invariant "the value is v0", so a slot with this invariant holds exactly v0. Each `..._changes_nothing`
// passes any new value, also one that is not v0, and its slot holds v0 after the panic. No call can return.
//
// The panic is modelled, not caught: VeriFast has no contract for `catch_unwind`. The precondition of `use_after_panic` is the
// `on_unwind_ens` of the functions above it (`exists(v0)` only gives v0 its name).

/*@

fix only_value<T>(v0: T, v: T) -> bool { v == v0 }

@*/

unsafe fn store_panic_changes_nothing<T: Copy>(dst: *mut T, val: T, order: Ordering)
//@ req thread_token(?t) &*& exists::<T>(?v0) &*& std::intrinsics::atomic_access(dst, false, (only_value)(v0)) &*& (order == Ordering::Acquire || order == Ordering::AcqRel);
//@ ens false;
//@ on_unwind_ens thread_token(t) &*& std::intrinsics::atomic_access(dst, false, (only_value)(v0));
{
    //@ open exists(v0);
    unsafe { atomic_store::<T, false>(dst, val, order) }
}

unsafe fn load_panic_changes_nothing<T: Copy>(dst: *mut T, order: Ordering) -> T
//@ req thread_token(?t) &*& exists::<T>(?v0) &*& std::intrinsics::atomic_access(dst, false, (only_value)(v0)) &*& (order == Ordering::Release || order == Ordering::AcqRel);
//@ ens false;
//@ on_unwind_ens thread_token(t) &*& std::intrinsics::atomic_access(dst, false, (only_value)(v0));
{
    //@ open exists(v0);
    unsafe { atomic_load::<T, false>(dst, order) }
}

unsafe fn compare_exchange_panic_changes_nothing<T: Copy>(dst: *mut T, old: T, new: T, success: Ordering, failure: Ordering) -> Result<T, T>
//@ req thread_token(?t) &*& exists::<T>(?v0) &*& std::intrinsics::atomic_points_to(dst, 1, (only_value)(v0)) &*& (failure == Ordering::Release || failure == Ordering::AcqRel);
//@ ens false;
//@ on_unwind_ens thread_token(t) &*& std::intrinsics::atomic_points_to(dst, 1, (only_value)(v0));
{
    //@ open exists(v0);
    unsafe { atomic_compare_exchange(dst, old, new, success, failure) }
}

unsafe fn compare_exchange_weak_panic_changes_nothing<T: Copy>(dst: *mut T, old: T, new: T, success: Ordering, failure: Ordering) -> Result<T, T>
//@ req thread_token(?t) &*& exists::<T>(?v0) &*& std::intrinsics::atomic_points_to(dst, 1, (only_value)(v0)) &*& (failure == Ordering::Release || failure == Ordering::AcqRel);
//@ ens false;
//@ on_unwind_ens thread_token(t) &*& std::intrinsics::atomic_points_to(dst, 1, (only_value)(v0));
{
    //@ open exists(v0);
    unsafe { atomic_compare_exchange_weak(dst, old, new, success, failure) }
}

// After the panic, the slot can be read atomically (the value is still v0), and then be turned back into ordinary memory and written.
unsafe fn use_after_panic<T: Copy>(dst: *mut T, val: T) -> T
//@ req exists::<T>(?v0) &*& thread_token(?t) &*& std::intrinsics::atomic_points_to(dst, 1, (only_value)(v0));
//@ ens thread_token(t) &*& *dst |-> val &*& result == v0;
//@ on_unwind_ens false;
{
    //@ open exists(v0);
    //@ close std::intrinsics::atomic_access(dst, false, (only_value)(v0));
    unsafe {
        let before = atomic_load::<T, false>(dst, Ordering::SeqCst);
        //@ open std::intrinsics::atomic_access(dst, false, (only_value)(v0));
        //@ std::intrinsics::open_atomic_points_to(dst);
        *dst = val;
        before
    }
}
