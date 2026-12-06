#![no_std]
pub fn data_address<T: ?Sized>(p: *const T) -> usize
/*@ req true; @*/
/*@ ens result == (p as pointer).address; @*/
/*@ on_unwind_ens false; @*/
{ p.cast::<u8>().addr() }

pub fn data_pointer<T: ?Sized>(p: *const T) -> *const u8
/*@ req true; @*/
/*@ ens result as pointer == strip_pointer_metadata(p as pointer); @*/
/*@ on_unwind_ens false; @*/
{ p.cast::<u8>() }
