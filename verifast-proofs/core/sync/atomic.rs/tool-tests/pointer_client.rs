#![no_std]
extern crate slot_flags;
pub unsafe fn mut_client() -> u8
//@ req true;
//@ ens result == 17;
//@ on_unwind_ens false;
{ unsafe { slot_flags::Slot::<*mut u8>::tag() } }
pub unsafe fn const_client() -> u8
//@ req true;
//@ ens result == 29;
//@ on_unwind_ens false;
{ unsafe { slot_flags::Slot::<*const u8>::tag() } }
