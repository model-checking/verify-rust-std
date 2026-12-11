// SOUNDNESS (G259). It is undefined behavior to make an invalid value, such as a char that is not a Unicode scalar value. rustc relies on
// that. But a transmute was translated as a cast, which does not check it. All of these were accepted.
#![allow(dead_code)]

unsafe fn u32_to_char(a: u32) -> char
//@ req true;
//@ ens result as u32 == a;
{
    std::mem::transmute::<u32, char>(a) //~should_fail
}

unsafe fn surrogate() -> char
//@ req true;
//@ ens true;
{
    std::mem::transmute::<u32, char>(0xD800) //~should_fail
}

unsafe fn i32_to_char(a: i32) -> char
//@ req true;
//@ ens true;
{
    std::mem::transmute::<i32, char>(a) //~should_fail
}

unsafe fn raw_ptr_to_fn_ptr(p: *const u8) -> unsafe fn()
//@ req true;
//@ ens true;
{
    std::mem::transmute::<*const u8, unsafe fn()>(p) //~should_fail
}

// Types that contain such types
#[repr(C)]
enum E<T> { A(T), B }

unsafe fn char_in_enum(a: E<u32>) -> E<char>
//@ req true;
//@ ens true;
{
    std::mem::transmute::<E<u32>, E<char>>(a) //~should_fail
}

struct S<T> { x: T }

unsafe fn fn_ptr_in_enum(a: E<*const u8>) -> E<unsafe fn()>
//@ req true;
//@ ens true;
{
    std::mem::transmute::<E<*const u8>, E<unsafe fn()>>(a) //~should_fail
}

unsafe fn fn_ptr_in_struct(a: S<*const u8>) -> S<unsafe fn()>
//@ req true;
//@ ens true;
{
    std::mem::transmute::<S<*const u8>, S<unsafe fn()>>(a) //~should_fail
}

unsafe fn fn_ptr_in_tuple(a: (*const u8, usize)) -> (unsafe fn(), usize)
//@ req true;
//@ ens true;
{
    std::mem::transmute::<(*const u8, usize), (unsafe fn(), usize)>(a) //~should_fail
}

fn main() {}
