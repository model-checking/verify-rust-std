#![no_std]

unsafe fn inspect<T: Copy>(_: T)
//@ req typeid(T) == typeid(u8);
//@ ens true;
//@ on_unwind_ens false;
{}

unsafe fn count<const N: usize>(value: usize) -> usize
//@ req value == int_of_const(typeid(N));
//@ ens result == int_of_const(typeid(N));
//@ on_unwind_ens false;
{ value }

pub unsafe fn projection_client() -> usize
//@ req true;
//@ ens result == 1;
//@ on_unwind_ens false;
{
    unsafe { inspect::<u8>(0) };
    unsafe { count::<1>(1) }
}

pub unsafe fn borrow_bytes(buffer: *const u8, length: usize)
//@ req [?f]buffer[..length] |-> ?bytes;
//@ ens [f]buffer[..length] |-> bytes;
//@ on_unwind_ens false;
{}

#[cfg(test)]
#[test]
fn rust_value() {
    assert_eq!(unsafe { projection_client() }, 1);
}
