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
