#![no_std]

use core::ptr::NonNull;

unsafe fn tagged_address<'a, 'b, T: ?Sized>(pointer: &'b NonNull<T>) -> *const T
/*@ req [?q](*pointer |-> ?v) &*& [_]frac_borrow('b, ref_initialized_(pointer)) &*& [?token]lifetime_token('b) &*&
        [?live]lifetime_token('a) &*& ref_precreated_token(v.as_ptr(), ?tag) &*& [?f]ref_initialized(tag) &*&
        [_](<T>.share)('a, ?t, tag); @*/
/*@ ens [q](*pointer |-> v) &*& [token]lifetime_token('b) &*& [live]lifetime_token('a) &*& result == tag &*& ref_origin(result) == ref_origin(v.as_ptr()) &*& [f]ref_initialized(result); @*/
/*@ on_unwind_ens false; @*/
{
    /*@ close std::ptr::nonnull_read('a, t, tag, false); @*/
    let address = unsafe { pointer.as_ref/*@::<T, 'a, 'b>@*/() as *const T };
    /*@ open std::ptr::nonnull_read('a, t, tag, false); @*/
    address
}
