#![allow(dead_code)]
#![feature(core_intrinsics)]
#![feature(slice_ptr_get)]
#![feature(ptr_cast_slice)]
use core::intrinsics::unchecked_sub;
use core::ops;

pub const unsafe fn source_slice_ptr_as_ptr<T>(value:*const [T])->*const T
 
 
 
{
    value as *const T
}

pub unsafe fn source_range_get_unchecked(index:ops::Range<usize>, slice:*const str, checks_enabled:bool)->*const str
 
 
 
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

 

 
pub unsafe fn source_str_get_unchecked(value:&str,index:ops::Range<usize>,checks_enabled:bool)->&str
 
 
 
{
 unsafe { &*source_range_get_unchecked(index,value,checks_enabled) }
}

fn main() {}
