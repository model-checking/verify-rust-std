#![allow(dead_code)]
#![feature(core_intrinsics)]
#![feature(slice_ptr_get)]
#![feature(ptr_cast_slice)]
use core::intrinsics::unchecked_sub;
use core::ops;

pub const unsafe fn source_slice_ptr_as_ptr<T>(value:*const [T])->*const T
//@ req true;
//@ ens result == value as *T;
//@ on_unwind_ens false;
{
    value as *const T
}

pub unsafe fn source_range_get_unchecked(index:ops::Range<usize>, slice:*const str, checks_enabled:bool)->*const str
/*@
req [?f](slice as *u8)[..slice.len()] |-> ?bs &*& 0 <= index.start &*& index.start <= index.end &*& index.end <= slice.len();
@*/
/*@
ens [f](slice as *u8)[..slice.len()] |-> bs &*& result as *u8 == slice as *u8 + index.start &*& result.len() == index.end-index.start;
@*/
//@ on_unwind_ens false;
{
    let slice = slice as *const [u8];
    if checks_enabled {
        let start = index.start;
        let end = index.end;
        let len = slice.len();
        assert!(end >= start && end <= len);
    }
    unsafe {
        let new_len = unchecked_sub(index.end, index.start);
        source_slice_ptr_as_ptr(slice).add(index.start).cast_slice(new_len) as *const str
    }
}

fn main() {}
