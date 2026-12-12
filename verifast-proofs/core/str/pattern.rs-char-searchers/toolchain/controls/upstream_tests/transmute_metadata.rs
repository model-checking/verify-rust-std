// SOUNDNESS (G376). The bytes of a pointer to a slice or str are its address and its length. VeriFast took a transmute of one to a u128 for the address alone, so
// it accepted the first three.
#![allow(dead_code)]
use std::mem::MaybeUninit;
use std::ptr::NonNull;

// A safe fn. If p has a length other than 0, j is not 0, and the write is out of bounds.
pub fn run(p: *const [u8]) {
    let mut b: u8 = 0;
    let q: *mut u8 = &raw mut b;
    let x: u128 = unsafe { std::mem::transmute::<*const [u8], u128>(p) }; //~should_fail
    let i: u128 = x / 0x1_0000_0000_0000_0000;
    let j: usize = i as usize;
    //@ div_rem_nonneg_unique(x, 0x1_0000_0000_0000_0000, 0, x);
    unsafe { *q.add(j) = 1; }
}

unsafe fn slice_to_u128(p: *const [u8]) -> u128
//@ req true;
//@ ens result == p as *u8 as usize;
{
    std::mem::transmute::<*const [u8], u128>(p) //~should_fail
}

unsafe fn str_to_u128(p: *const str) -> u128
//@ req true;
//@ ens result == p as *u8 as usize;
{
    std::mem::transmute::<*const str, u128>(p) //~should_fail
}

// The others were refused before too, but because of the types in VeriFast.
unsafe fn ref_to_u128<'a>(p: &'a [u8]) -> u128
//@ req true;
//@ ens true;
{
    std::mem::transmute::<&'a [u8], u128>(p) //~should_fail
}

unsafe fn slice_to_i128(p: *const [u8]) -> i128
//@ req true;
//@ ens true;
{
    std::mem::transmute::<*const [u8], i128>(p) //~should_fail
}

unsafe fn slice_to_array(p: *const [u8]) -> [usize; 2]
//@ req true;
//@ ens true;
{
    std::mem::transmute::<*const [u8], [usize; 2]>(p) //~should_fail
}

unsafe fn slice_to_tuple(p: *const [u8]) -> (usize, usize)
//@ req true;
//@ ens true;
{
    std::mem::transmute::<*const [u8], (usize, usize)>(p) //~should_fail
}

struct S { a: usize, b: usize }

unsafe fn slice_to_struct(p: *const [u8]) -> S
//@ req true;
//@ ens true;
{
    std::mem::transmute::<*const [u8], S>(p) //~should_fail
}

unsafe fn slice_to_maybe_uninit(p: *const [u8]) -> MaybeUninit<u128>
//@ req true;
//@ ens true;
{
    std::mem::transmute::<*const [u8], MaybeUninit<u128>>(p) //~should_fail
}

unsafe fn nonnull_to_u128(p: NonNull<[u8]>) -> u128
//@ req true;
//@ ens true;
{
    std::mem::transmute::<NonNull<[u8]>, u128>(p) //~should_fail
}

unsafe fn inside_arrays(p: [*const [u8]; 2]) -> [u128; 2]
//@ req true;
//@ ens true;
{
    std::mem::transmute::<[*const [u8]; 2], [u128; 2]>(p) //~should_fail
}

// The opposite direction
unsafe fn u128_to_slice(a: u128) -> *const [u8]
//@ req true;
//@ ens true;
{
    std::mem::transmute::<u128, *const [u8]>(a) //~should_fail
}

unsafe fn array_to_slice(a: [usize; 2]) -> *const [u8]
//@ req true;
//@ ens true;
{
    std::mem::transmute::<[usize; 2], *const [u8]>(a) //~should_fail
}

fn main() {}
