#![no_std]
pub struct Slot<T>(T);
impl<T> Slot<*mut T> {
    pub unsafe fn tag() -> u8
    //@ req true;
    //@ ens result == 17;
    //@ on_unwind_ens false;
    { 17 }
}
impl<T> Slot<*const T> {
    pub unsafe fn tag() -> u8
    //@ req true;
    //@ ens result == 29;
    //@ on_unwind_ens false;
    { 29 }
}
