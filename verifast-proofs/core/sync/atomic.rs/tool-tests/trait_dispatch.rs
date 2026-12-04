#![no_std]

trait Kind {
    unsafe fn value() -> u8 { 1 }
}

struct Item;

impl Kind for Item {
    unsafe fn value() -> u8
    //@ req true;
    //@ ens result == 2;
    //@ on_unwind_ens false;
    { 2 }
}

pub unsafe fn concrete_value() -> u8
//@ req true;
//@ ens result == 2;
//@ on_unwind_ens false;
{ unsafe { <Item as Kind>::value() } }
