#![no_std]
#![allow(ambiguous_wide_pointer_comparisons)]

#[cfg(thin)]
type Pointee = u8;
#[cfg(not(thin))]
type Pointee = [u8];
#[cfg(mutable)]
type Raw = *mut Pointee;
#[cfg(not(mutable))]
type Raw = *const Pointee;

pub unsafe fn compare(a: Raw, b: Raw) -> bool
//@ req (a as pointer).address == (b as pointer).address;
//@ ens result == false;
//@ on_unwind_ens false;
{ a < b }

#[cfg(all(test, not(thin)))]
#[test]
fn same_address_different_lengths() {
    let mut bytes = [0u8; 2];
    let base = bytes.as_mut_ptr();
    let a: Raw = core::ptr::slice_from_raw_parts_mut(base, 1);
    let b: Raw = core::ptr::slice_from_raw_parts_mut(base, 2);
    assert!(core::ptr::addr_eq(a, b));
    assert!(unsafe { compare(a, b) });
    assert!(a != b && a <= b && b > a && b >= a);
}
