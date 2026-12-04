#![no_std]

use layout_provider::Bytes;

pub unsafe fn client<const N: usize>(p: *const Bytes<N>) -> *const Bytes<N>
//@ req true;
//@ ens result == p;
//@ on_unwind_ens false;
{
    #[cfg(opaque_result)]
    let _factory = layout_provider::opaque_value::<*mut u8>;
    p
}
