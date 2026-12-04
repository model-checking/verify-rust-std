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
