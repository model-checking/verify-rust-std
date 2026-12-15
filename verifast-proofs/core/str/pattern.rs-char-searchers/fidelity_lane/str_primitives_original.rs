#![allow(dead_code)]
use core::mem;

pub const unsafe fn source_str_as_bytes(value: &str) -> &[u8]
 
 
 
{
    unsafe { mem::transmute(value) }
}

pub const unsafe fn source_str_len(value: &str) -> usize
 
 
 
{
    source_str_as_bytes(value).len()
}

pub const unsafe fn source_str_is_empty(value: &str) -> bool
 
 
 
{
    source_str_len(value) == 0
}
fn main() {}
