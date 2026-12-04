// This caller is appended to the verified ordinary-slot borrow client.
//@ fix null_address_only<P>(value: *P) -> bool { value as usize == 0 }

unsafe fn admit_pointer_operand<P>(slot: *mut *mut P)
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    unsafe { crate::intrinsics::ch7_pointer_shape::<P, *mut P, ()>(slot) };
    //@ close sync::atomic::raw_rmw_pointer_invariant::<P>()(sync::atomic::accepts_pointer);
    //@ leak sync::atomic::raw_rmw_pointer_invariant::<P>()(sync::atomic::accepts_pointer);
    //@ close sync::atomic::pointer_usize_domain::<*P, usize>(sync::atomic::accepts_pointer);
    //@ open sync::atomic::pointer_usize_domain::<*P, usize>(sync::atomic::accepts_pointer);
}

unsafe fn update_address<P>(initial: *mut P, operand: usize, after: *mut P, order: Ordering) -> *mut P
//@ req pointer_layout(initial) == true;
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
        //@ close sync::atomic::Ordering_own(currentThread, order);
        let _ = view.fetch_byte_add(operand, order);
        //@ close sync::atomic::Ordering_own(currentThread, order);
        let _ = view.fetch_byte_sub(operand, order);
        //@ close sync::atomic::Ordering_own(currentThread, order);
        let _ = view.fetch_or(operand, order);
        //@ close sync::atomic::Ordering_own(currentThread, order);
        let _ = view.fetch_and(operand, order);
        //@ close sync::atomic::Ordering_own(currentThread, order);
        let _ = view.fetch_xor(operand, order);
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, ordinary_slot::<P>(slot));
    //@ open ordinary_slot::<P>(slot)();
    let _previous = unsafe { *slot };
    unsafe { *slot = after };
    unsafe { *slot }
}
