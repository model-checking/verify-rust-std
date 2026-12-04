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
