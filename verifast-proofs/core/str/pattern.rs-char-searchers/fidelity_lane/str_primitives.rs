#![allow(dead_code)]
use core::mem;

pub const unsafe fn source_str_as_bytes(value: &str) -> &[u8]
//@ req true;
//@ ens result as *u8 == value as *u8 &*& result.len() == value.len();
//@ on_unwind_ens false;
{
    unsafe { mem::transmute(value) }
}

pub const unsafe fn source_str_len(value: &str) -> usize
//@ req true;
//@ ens result == value.len();
//@ on_unwind_ens false;
{
    source_str_as_bytes(value).len()
}

pub const unsafe fn source_str_is_empty(value: &str) -> bool
//@ req true;
//@ ens result == (value.len() == 0);
//@ on_unwind_ens false;
{
    source_str_len(value) == 0
}
fn main() {}
