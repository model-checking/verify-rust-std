// This module already imports Ordering and the checked pointer-slot model.
unsafe fn pointer_orders<P>(initial: *mut P, write: *mut P, after: *mut P, store: Ordering, load: Ordering) -> *mut P
//@ req pointer_layout(initial) == true &*& store != sync::atomic::Ordering::Acquire &*& store != sync::atomic::Ordering::AcqRel &*& load != sync::atomic::Ordering::Release &*& load != sync::atomic::Ordering::AcqRel;
//@ ens result == after;
//@ on_unwind_ens false;
{
    let mut value = initial;
    let slot = &raw mut value;
    unsafe { crate::intrinsics::ch7_pointer_shape::<P, *mut P, ()>(slot) };
    //@ to_u8s_(slot);
    //@ from_u8s_(slot);
    //@ close ordinary_slot::<P>(slot)();
    //@ let k = begin_lifetime();
    //@ borrow(k, ordinary_slot::<P>(slot));
    //@ prepare_slot(slot, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicPtr::<P>::from_ptr/*@::<_, 'a>@*/(slot) };
        //@ close sync::atomic::Ordering_own(currentThread, store);
        view.store(write, store);
        //@ close sync::atomic::Ordering_own(currentThread, load);
        let _value = view.load(load);
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, ordinary_slot::<P>(slot));
    //@ open ordinary_slot::<P>(slot)();
    let _value = unsafe { *slot };
    unsafe { *slot = after };
    unsafe { *slot }
}

unsafe fn shared_store<P>(view: &AtomicPtr<P>, val: *mut P, order: Ordering)
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::Atomic_share::<*P>(k, currentThread, view) &*& thread_token(currentThread);
//@ ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& order != sync::atomic::Ordering::Acquire &*& order != sync::atomic::Ordering::AcqRel;
//@ on_unwind_ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& (order == sync::atomic::Ordering::Acquire || order == sync::atomic::Ordering::AcqRel);
{
    //@ open sync::atomic::Atomic_share::<*P>(k, currentThread, view);
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<*P>(k, currentThread, view);
    //@ leak sync::atomic::Atomic_share::<*P>(k, currentThread, view);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    view.store(val, order)
}

unsafe fn shared_load<P>(view: &AtomicPtr<P>, order: Ordering) -> *mut P
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::Atomic_share::<*P>(k, currentThread, view) &*& thread_token(currentThread);
//@ ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& order != sync::atomic::Ordering::Release &*& order != sync::atomic::Ordering::AcqRel;
//@ on_unwind_ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& (order == sync::atomic::Ordering::Release || order == sync::atomic::Ordering::AcqRel);
{
    //@ open sync::atomic::Atomic_share::<*P>(k, currentThread, view);
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<*P>(k, currentThread, view);
    //@ leak sync::atomic::Atomic_share::<*P>(k, currentThread, view);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    view.load(order)
}
// An external caller's expectations for all Ordering inputs and both exits.
unsafe fn shared_strong<P>(view: &AtomicPtr<P>, expected: *mut P, new: *mut P, success: Ordering, failure: Ordering) -> Result<*mut P, *mut P>
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::Atomic_share::<*P>(k, currentThread, view) &*& thread_token(currentThread);
//@ ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& failure != sync::atomic::Ordering::Release &*& failure != sync::atomic::Ordering::AcqRel &*& result::Result_own::<*P, *P>(currentThread, result) &*& match result { Result::Ok(v) => v as usize == expected as usize, Result::Err(v) => v as usize != expected as usize };
//@ on_unwind_ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& (failure == sync::atomic::Ordering::Release || failure == sync::atomic::Ordering::AcqRel);
{
    //@ open sync::atomic::Atomic_share::<*P>(k, currentThread, view);
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<*P>(k, currentThread, view);
    //@ leak sync::atomic::Atomic_share::<*P>(k, currentThread, view);
    //@ close sync::atomic::Ordering_own(currentThread, success);
    //@ close sync::atomic::Ordering_own(currentThread, failure);
    view.compare_exchange(expected, new, success, failure)
}

unsafe fn shared_weak<P>(view: &AtomicPtr<P>, expected: *mut P, new: *mut P, success: Ordering, failure: Ordering) -> Result<*mut P, *mut P>
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::Atomic_share::<*P>(k, currentThread, view) &*& thread_token(currentThread);
//@ ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& failure != sync::atomic::Ordering::Release &*& failure != sync::atomic::Ordering::AcqRel &*& result::Result_own::<*P, *P>(currentThread, result) &*& match result { Result::Ok(v) => v as usize == expected as usize, Result::Err(v) => true };
//@ on_unwind_ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& (failure == sync::atomic::Ordering::Release || failure == sync::atomic::Ordering::AcqRel);
{
    //@ open sync::atomic::Atomic_share::<*P>(k, currentThread, view);
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<*P>(k, currentThread, view);
    //@ leak sync::atomic::Atomic_share::<*P>(k, currentThread, view);
    //@ close sync::atomic::Ordering_own(currentThread, success);
    //@ close sync::atomic::Ordering_own(currentThread, failure);
    view.compare_exchange_weak(expected, new, success, failure)
}

/*@
lem discard_pointer_result<P: ?Sized>(t: thread_id_t, value: result::Result<*P, *P>)
    req result::Result_own::<*P, *P>(t, value);
    ens true;
{
    open result::Result_own::<*P, *P>(t, value);
    match value {
        Result::Ok(v) => { open raw_ptr_own::<P>()(t, v); }
        Result::Err(v) => { open raw_ptr_own::<P>()(t, v); }
    }
}
@*/

unsafe fn compare_borrowed<P>(initial: *mut P, expected: *mut P, next: *mut P, after: *mut P, success: Ordering, failure: Ordering) -> *mut P
//@ req pointer_layout(initial) == true &*& failure != sync::atomic::Ordering::Release &*& failure != sync::atomic::Ordering::AcqRel;
//@ ens result as pointer == after as pointer;
//@ on_unwind_ens false;
{
    let mut value = initial;
    let slot = &raw mut value;
    unsafe { crate::intrinsics::ch7_pointer_shape::<P, *mut P, ()>(slot) };
    //@ to_u8s_(slot);
    //@ from_u8s_(slot);
    //@ close ordinary_slot::<P>(slot)();
    //@ let k = begin_lifetime();
    //@ borrow(k, ordinary_slot::<P>(slot));
    //@ prepare_slot(slot, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicPtr::<P>::from_ptr/*@::<_, 'a>@*/(slot) };
        //@ close sync::atomic::Ordering_own(currentThread, success);
        //@ close sync::atomic::Ordering_own(currentThread, failure);
        let first = view.compare_exchange(expected, next, success, failure);
        //@ discard_pointer_result(currentThread, first);
        //@ close sync::atomic::Ordering_own(currentThread, success);
        //@ close sync::atomic::Ordering_own(currentThread, failure);
        let second = view.compare_exchange_weak(expected, next, success, failure);
        //@ discard_pointer_result(currentThread, second);
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, ordinary_slot::<P>(slot));
    //@ open ordinary_slot::<P>(slot)();
    let _observed = unsafe { *slot };
    unsafe { *slot = after };
    unsafe { *slot }
}
/*@
pred_ctor thread_pointer_content<T>(slot: *_)(;) =
    std::intrinsics::atomic_points_to::<*T>(slot as **T, 1, sync::atomic::accepts_pointer);

lem certify_thread_borrow<T: ?Sized>(slot: *_, k: lifetime_t)
    nonghost_callers_only
    req [_]frac_borrow(k, thread_pointer_content::<T>(slot)) &*& sync::atomic::thin_raw_slot_type::<*T>() == true;
    ens [_]frac_borrow(k, sync::atomic::pointer_slot_content::<T>(slot));
{
    produce_lem_ptr_chunk implies_frac(thread_pointer_content::<T>(slot), sync::atomic::pointer_slot_content::<T>(slot))() {
        open [?f]thread_pointer_content::<T>(slot)();
        close [f]sync::atomic::pointer_slot_content::<T>(slot)();
    } {
        produce_lem_ptr_chunk implies_frac(sync::atomic::pointer_slot_content::<T>(slot), thread_pointer_content::<T>(slot))() {
            open [?f]sync::atomic::pointer_slot_content::<T>(slot)();
            close [f]thread_pointer_content::<T>(slot)();
        } {
            frac_borrow_implies(k, thread_pointer_content::<T>(slot), sync::atomic::pointer_slot_content::<T>(slot));
        }
    }
}
@*/

unsafe fn thread_pointer_view<'a, T>(ptr: *mut *mut T) -> &'a AtomicPtr<T>
//@ req [?q]lifetime_token('a) &*& [_]frac_borrow('a, thread_pointer_content::<T>(ptr)) &*& ref_origin(ptr) == ptr;
//@ ens [q]lifetime_token('a) &*& [_]frac_borrow('a, thread_pointer_content::<T>(ref_origin(result))) &*& [_]frac_borrow('a, ref_initialized_(result)) &*& ref_origin(result) as pointer == ptr as pointer;
//@ on_unwind_ens false;
{
    unsafe { crate::intrinsics::ch7_pointer_shape::<T, *mut T, ()>(ptr) };
    //@ certify_thread_borrow::<T>(ptr, 'a);
    let result = unsafe { AtomicPtr::<T>::from_ptr/*@::<_, 'a>@*/(ptr) };
    //@ open sync::atomic::Atomic_share::<*T>('a, currentThread, result);
    result
}

unsafe fn thread_pointer_swap<T>(receiver: &AtomicPtr<T>, val: *mut T, order: Ordering) -> *mut T
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, thread_pointer_content::<T>(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver));
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    unsafe { crate::intrinsics::ch7_pointer_shape::<T, *mut T, ()>(val as *mut *mut T) };
    //@ certify_thread_borrow::<T>(ref_origin(receiver), k);
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<*T>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<*T>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    receiver.swap(val, order)
}
unsafe fn thread_pointer_compare_exchange<T>(receiver: &AtomicPtr<T>, current: *mut T, new: *mut T, success: Ordering, failure: Ordering) -> Result<*mut T, *mut T>
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, thread_pointer_content::<T>(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& success == sync::atomic::Ordering::Relaxed &*& failure == sync::atomic::Ordering::Relaxed;
//@ ens [q]lifetime_token(k) &*& result::Result_own::<*T, *T>(currentThread, result);
//@ on_unwind_ens false;
{
    unsafe { crate::intrinsics::ch7_pointer_shape::<T, *mut T, ()>(current as *mut *mut T) };
    //@ certify_thread_borrow::<T>(ref_origin(receiver), k);
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<*T>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<*T>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, success);
    //@ close sync::atomic::Ordering_own(currentThread, failure);
    receiver.compare_exchange(current, new, success, failure)
}

unsafe fn thread_pointer_compare_exchange_weak<T>(receiver: &AtomicPtr<T>, current: *mut T, new: *mut T, success: Ordering, failure: Ordering) -> Result<*mut T, *mut T>
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, thread_pointer_content::<T>(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& success == sync::atomic::Ordering::Relaxed &*& failure == sync::atomic::Ordering::Relaxed;
//@ ens [q]lifetime_token(k) &*& result::Result_own::<*T, *T>(currentThread, result);
//@ on_unwind_ens false;
{
    unsafe { crate::intrinsics::ch7_pointer_shape::<T, *mut T, ()>(current as *mut *mut T) };
    //@ certify_thread_borrow::<T>(ref_origin(receiver), k);
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<*T>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<*T>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, success);
    //@ close sync::atomic::Ordering_own(currentThread, failure);
    receiver.compare_exchange_weak(current, new, success, failure)
}
