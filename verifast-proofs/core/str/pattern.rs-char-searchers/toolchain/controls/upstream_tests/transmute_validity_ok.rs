// Transmutes that the checks for G259 must not refuse.
#![allow(dead_code)]
use std::mem::ManuallyDrop;
use std::ptr::NonNull;

unsafe fn u32_to_char(a: u32) -> char
//@ req is_unicode_scalar_value(a as char) == true;
//@ ens result as u32 == a;
{
    std::mem::transmute::<u32, char>(a)
}

unsafe fn checked(a: u32) -> char
//@ req true;
//@ ens true;
{
    if a < 0xD800 || 0xE000 <= a && a <= 0x10FFFF { std::mem::transmute::<u32, char>(a) } else { 'x' }
}

unsafe fn constant() -> char
//@ req true;
//@ ens result as u32 == 0x10FFFF;
{
    std::mem::transmute::<u32, char>(0x10FFFF)
}

unsafe fn char_to_u32(a: char) -> u32
//@ req true;
//@ ens result == a as u32;
{
    std::mem::transmute::<char, u32>(a)
}

unsafe fn usize_to_raw_ptr(a: usize) -> *const u8
//@ req true;
//@ ens true;
{
    std::mem::transmute::<usize, *const u8>(a)
}

unsafe fn ref_to_raw_ptr<'a>(p: &'a u8) -> *const u8
//@ req true;
//@ ens result == p;
{
    std::mem::transmute::<&'a u8, *const u8>(p)
}

unsafe fn same_type<T>(x: T) -> T
//@ req true;
//@ ens result == x;
{
    std::mem::transmute::<T, T>(x)
}

enum E<T> { A(T), B }

unsafe fn same_enum(x: E<char>) -> E<char>
//@ req true;
//@ ens result == x;
{
    std::mem::transmute::<E<char>, E<char>>(x)
}

unsafe fn wrapper(x: ManuallyDrop<char>) -> char
//@ req true;
//@ ens result == x;
{
    std::mem::transmute::<ManuallyDrop<char>, char>(x)
}

unsafe fn raw_ptr_to_fn_ptr(p: *const u8) -> unsafe fn()
//@ req p as usize != 0;
//@ ens result as *u8 == p;
{
    std::mem::transmute::<*const u8, unsafe fn()>(p)
}

unsafe fn fn_ptr_to_fn_ptr(f: unsafe fn(u8)) -> unsafe fn(u16)
//@ req true;
//@ ens true;
{
    std::mem::transmute::<unsafe fn(u8), unsafe fn(u16)>(f)
}

unsafe fn raw_ptr_to_nonnull(p: *const u8) -> NonNull<u8>
//@ req p as usize != 0;
//@ ens result.as_ptr() == p;
{
    std::mem::transmute::<*const u8, NonNull<u8>>(p)
}

// Nor those for G376
unsafe fn raw_ptr_to_u64(p: *const u8) -> u64
//@ req true;
//@ ens result == p as usize;
{
    std::mem::transmute::<*const u8, u64>(p)
}

unsafe fn slice_to_str(p: *const [u8]) -> *const str
//@ req true;
//@ ens result.len() == p.len() &*& result as *u8 == p as *u8;
{
    std::mem::transmute::<*const [u8], *const str>(p)
}

unsafe fn other_elements(p: *const [u16]) -> *const [u8]
//@ req true;
//@ ens result.len() == p.len();
{
    std::mem::transmute::<*const [u16], *const [u8]>(p)
}

unsafe fn slice_ref_to_raw_ptr<'a>(p: &'a [u8]) -> *const [u8]
//@ req true;
//@ ens result == p;
{
    std::mem::transmute::<&'a [u8], *const [u8]>(p)
}

fn main() {}
