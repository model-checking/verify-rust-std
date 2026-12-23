// verifast_options{skip_specless_fns}

// Crate root for verifying the functions of core that call the intrinsics of library/core/src/intrinsics/mod.rs (Challenge 2),
// or the functions of library/core/src/ptr/mod.rs that wrap them.
//
// Each function below is a copy of one of core's methods: the body is core's, unchanged (verify.sh compares it with the library).
// core's methods are inherent methods of `*const T`, `*mut T` and `NonNull<T>`, which a crate other than core cannot define,
// so each copy is the method of a local trait (ConstPtr, MutPtr, NonNullPtr) implemented for that type, with the same name,
// parameters and body. A call in a body resolves as in core: an inherent method of core's type comes before a trait method, and
// the free functions `copy`, `copy_nonoverlapping` and `write_bytes` are core's `ptr::` functions, as in core/src/ptr/.
//
// Nothing in this crate is assumed. The intrinsic `ptr_offset_from`, the functions `ptr::copy`, `ptr::copy_nonoverlapping`
// and `ptr::write_bytes`, and the mapping of `<*const T>::offset_from` to `ptr_offset_from` are VeriFast's (std/lib.rsspec
// and the MIR translator, see README.md).

#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![feature(core_intrinsics)]

use core::intrinsics;
use core::ptr::{self, NonNull, copy, copy_nonoverlapping, write_bytes};

/// The methods of `impl<T: PointeeSized> *const T` (library/core/src/ptr/const_ptr.rs) that are verified here.
pub trait ConstPtr<T> {
    unsafe fn offset_from(self, origin: *const T) -> isize
    where
        T: Sized;
    unsafe fn copy_to(self, dest: *mut T, count: usize)
    where
        T: Sized;
    unsafe fn copy_to_nonoverlapping(self, dest: *mut T, count: usize)
    where
        T: Sized;
}

/// The methods of `impl<T: PointeeSized> *mut T` (library/core/src/ptr/mut_ptr.rs) that are verified here.
pub trait MutPtr<T> {
    unsafe fn offset_from(self, origin: *const T) -> isize
    where
        T: Sized;
    unsafe fn copy_to(self, dest: *mut T, count: usize)
    where
        T: Sized;
    unsafe fn copy_to_nonoverlapping(self, dest: *mut T, count: usize)
    where
        T: Sized;
    unsafe fn copy_from(self, src: *const T, count: usize)
    where
        T: Sized;
    unsafe fn copy_from_nonoverlapping(self, src: *const T, count: usize)
    where
        T: Sized;
    unsafe fn write_bytes(self, val: u8, count: usize)
    where
        T: Sized;
}

/// The methods of `impl<T: PointeeSized> NonNull<T>` (library/core/src/ptr/non_null.rs) that are verified here.
pub trait NonNullPtr<T> {
    unsafe fn offset_from(self, origin: NonNull<T>) -> isize
    where
        T: Sized;
    unsafe fn copy_to(self, dest: NonNull<T>, count: usize)
    where
        T: Sized;
    unsafe fn copy_to_nonoverlapping(self, dest: NonNull<T>, count: usize)
    where
        T: Sized;
    unsafe fn copy_from(self, src: NonNull<T>, count: usize)
    where
        T: Sized;
    unsafe fn copy_from_nonoverlapping(self, src: NonNull<T>, count: usize)
    where
        T: Sized;
    unsafe fn write_bytes(self, val: u8, count: usize)
    where
        T: Sized;
}

impl<T> ConstPtr<T> for *const T {
    // As wide as core's body: for a zero-sized T it panics, whatever the pointers are. Otherwise the conditions are those of
    // the intrinsic `ptr_offset_from`.
    unsafe fn offset_from(self, origin: *const T) -> isize
    where
        T: Sized,
    /*@
    req std::mem::size_of::<T>() == 0 ||
        (self as pointer).provenance == (origin as pointer).provenance &&
        pointer_within_limits(self) && pointer_within_limits(origin) &&
        (self as usize - origin as usize) % std::mem::size_of::<T>() == 0 &&
        isize::MIN <= self as usize - origin as usize && self as usize - origin as usize <= isize::MAX;
    @*/
    //@ ens 0 < std::mem::size_of::<T>() &*& result == (self as usize - origin as usize) / std::mem::size_of::<T>();
    //@ on_unwind_ens std::mem::size_of::<T>() == 0;
    {
        //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
        //@ is_power_of_2_pos(std::mem::align_of::<T>());
        //@ div_rem_nonneg(isize::MAX, std::mem::align_of::<T>());
        let pointee_size = size_of::<T>();
        assert!(0 < pointee_size && pointee_size <= isize::MAX as usize);
        // SAFETY: the caller must uphold the safety contract for `ptr_offset_from`.
        unsafe { intrinsics::ptr_offset_from(self, origin) }
    }

    unsafe fn copy_to(self, dest: *mut T, count: usize)
    where
        T: Sized,
    /*@
    req exists::<option<isize>>(?offset_opt) &*&
        std::mem::align_of::<T>() == 1 || self as usize % std::mem::align_of::<T>() == 0 && dest as usize % std::mem::align_of::<T>() == 0 &*&
        match offset_opt {
            none =>
                [?f](self as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs &*& (dest as *u8)[..count * std::mem::size_of::<T>()] |-> _ &*&
                ens [f](self as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs &*& (dest as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs,
            some(offset) =>
                dest == self + offset &*&
                if offset == 0 {
                    (dest as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs &*&
                    ens (dest as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs
                } else if offset > 0 {
                    offset <= count &*&
                    (self as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs &*& ((self + count) as *u8)[..offset * std::mem::size_of::<T>()] |-> _ &*&
                    ens (self as *u8)[..offset * std::mem::size_of::<T>()] |-?-> take(offset * std::mem::size_of::<T>(), bs) &*&
                        (dest as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs
                } else {
                    -offset <= count &*&
                    (self as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs &*& (dest as *u8)[..-offset * std::mem::size_of::<T>()] |-> _ &*&
                    ens ((dest + count) as *u8)[..-offset * std::mem::size_of::<T>()] |-?-> drop((count + offset) * std::mem::size_of::<T>(), bs) &*&
                        (dest as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs
                }
        };
    @*/
    // Not a claim: the postcondition is the `ens` in each case of the precondition above. VeriFast's syntax needs an `ens` clause
    // here, but when the precondition has an `ens` in it, VeriFast neither checks this one nor gives it to a caller.
    //@ ens true;
    //@ on_unwind_ens false;
    {
        // SAFETY: the caller must uphold the safety contract for `copy`.
        unsafe { copy(self, dest, count) }
    }

    unsafe fn copy_to_nonoverlapping(self, dest: *mut T, count: usize)
    where
        T: Sized,
    //@ req [?f]self[..count] |-> ?vs &*& dest[..count] |-> _ &*& count != 0 || std::mem::align_of::<T>() == 1 || self as usize % std::mem::align_of::<T>() == 0 && dest as usize % std::mem::align_of::<T>() == 0;
    //@ ens [f]self[..count] |-> vs &*& dest[..count] |-> vs;
    //@ on_unwind_ens false;
    {
        // SAFETY: the caller must uphold the safety contract for `copy_nonoverlapping`.
        unsafe { copy_nonoverlapping(self, dest, count) }
    }
}

impl<T> MutPtr<T> for *mut T {
    // The body calls core's `<*const T>::offset_from`, which VeriFast reads as the intrinsic `ptr_offset_from`; so the
    // conditions are that intrinsic's, with a T that is not zero-sized. NARROWER than core: for a zero-sized T, core's method
    // panics, and this contract does not cover that case (see README.md, "Scope").
    unsafe fn offset_from(self, origin: *const T) -> isize
    where
        T: Sized,
    /*@
    req 0 < std::mem::size_of::<T>() &*&
        (self as pointer).provenance == (origin as pointer).provenance &*&
        pointer_within_limits(self) == true &*& pointer_within_limits(origin) == true &*&
        (self as usize - origin as usize) % std::mem::size_of::<T>() == 0 &*&
        isize::MIN <= self as usize - origin as usize &*& self as usize - origin as usize <= isize::MAX;
    @*/
    //@ ens result == (self as usize - origin as usize) / std::mem::size_of::<T>();
    //@ on_unwind_ens false;
    {
        // SAFETY: the caller must uphold the safety contract for `offset_from`.
        unsafe { (self as *const T).offset_from(origin) }
    }

    unsafe fn copy_to(self, dest: *mut T, count: usize)
    where
        T: Sized,
    /*@
    req exists::<option<isize>>(?offset_opt) &*&
        std::mem::align_of::<T>() == 1 || self as usize % std::mem::align_of::<T>() == 0 && dest as usize % std::mem::align_of::<T>() == 0 &*&
        match offset_opt {
            none =>
                [?f](self as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs &*& (dest as *u8)[..count * std::mem::size_of::<T>()] |-> _ &*&
                ens [f](self as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs &*& (dest as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs,
            some(offset) =>
                dest == self + offset &*&
                if offset == 0 {
                    (dest as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs &*&
                    ens (dest as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs
                } else if offset > 0 {
                    offset <= count &*&
                    (self as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs &*& ((self + count) as *u8)[..offset * std::mem::size_of::<T>()] |-> _ &*&
                    ens (self as *u8)[..offset * std::mem::size_of::<T>()] |-?-> take(offset * std::mem::size_of::<T>(), bs) &*&
                        (dest as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs
                } else {
                    -offset <= count &*&
                    (self as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs &*& (dest as *u8)[..-offset * std::mem::size_of::<T>()] |-> _ &*&
                    ens ((dest + count) as *u8)[..-offset * std::mem::size_of::<T>()] |-?-> drop((count + offset) * std::mem::size_of::<T>(), bs) &*&
                        (dest as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs
                }
        };
    @*/
    // Not a claim: the postcondition is the `ens` in each case of the precondition above. VeriFast's syntax needs an `ens` clause
    // here, but when the precondition has an `ens` in it, VeriFast neither checks this one nor gives it to a caller.
    //@ ens true;
    //@ on_unwind_ens false;
    {
        // SAFETY: the caller must uphold the safety contract for `copy`.
        unsafe { copy(self, dest, count) }
    }

    unsafe fn copy_to_nonoverlapping(self, dest: *mut T, count: usize)
    where
        T: Sized,
    //@ req [?f]self[..count] |-> ?vs &*& dest[..count] |-> _ &*& count != 0 || std::mem::align_of::<T>() == 1 || self as usize % std::mem::align_of::<T>() == 0 && dest as usize % std::mem::align_of::<T>() == 0;
    //@ ens [f]self[..count] |-> vs &*& dest[..count] |-> vs;
    //@ on_unwind_ens false;
    {
        // SAFETY: the caller must uphold the safety contract for `copy_nonoverlapping`.
        unsafe { copy_nonoverlapping(self, dest, count) }
    }

    unsafe fn copy_from(self, src: *const T, count: usize)
    where
        T: Sized,
    /*@
    req exists::<option<isize>>(?offset_opt) &*&
        std::mem::align_of::<T>() == 1 || src as usize % std::mem::align_of::<T>() == 0 && self as usize % std::mem::align_of::<T>() == 0 &*&
        match offset_opt {
            none =>
                [?f](src as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs &*& (self as *u8)[..count * std::mem::size_of::<T>()] |-> _ &*&
                ens [f](src as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs &*& (self as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs,
            some(offset) =>
                self == src + offset &*&
                if offset == 0 {
                    (self as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs &*&
                    ens (self as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs
                } else if offset > 0 {
                    offset <= count &*&
                    (src as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs &*& ((src + count) as *u8)[..offset * std::mem::size_of::<T>()] |-> _ &*&
                    ens (src as *u8)[..offset * std::mem::size_of::<T>()] |-?-> take(offset * std::mem::size_of::<T>(), bs) &*&
                        (self as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs
                } else {
                    -offset <= count &*&
                    (src as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs &*& (self as *u8)[..-offset * std::mem::size_of::<T>()] |-> _ &*&
                    ens ((self + count) as *u8)[..-offset * std::mem::size_of::<T>()] |-?-> drop((count + offset) * std::mem::size_of::<T>(), bs) &*&
                        (self as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs
                }
        };
    @*/
    // Not a claim: the postcondition is the `ens` in each case of the precondition above. VeriFast's syntax needs an `ens` clause
    // here, but when the precondition has an `ens` in it, VeriFast neither checks this one nor gives it to a caller.
    //@ ens true;
    //@ on_unwind_ens false;
    {
        // SAFETY: the caller must uphold the safety contract for `copy`.
        unsafe { copy(src, self, count) }
    }

    unsafe fn copy_from_nonoverlapping(self, src: *const T, count: usize)
    where
        T: Sized,
    //@ req [?f]src[..count] |-> ?vs &*& self[..count] |-> _ &*& count != 0 || std::mem::align_of::<T>() == 1 || src as usize % std::mem::align_of::<T>() == 0 && self as usize % std::mem::align_of::<T>() == 0;
    //@ ens [f]src[..count] |-> vs &*& self[..count] |-> vs;
    //@ on_unwind_ens false;
    {
        // SAFETY: the caller must uphold the safety contract for `copy_nonoverlapping`.
        unsafe { copy_nonoverlapping(src, self, count) }
    }

    unsafe fn write_bytes(self, val: u8, count: usize)
    where
        T: Sized,
    //@ req self[..count] |-> _ &*& (self as usize % std::mem::align_of::<T>()) == 0;
    //@ ens (self as *u8)[..count * std::mem::size_of::<T>()] |-> repeat(nat_of_int(count * std::mem::size_of::<T>()), val);
    //@ on_unwind_ens false;
    {
        // SAFETY: the caller must uphold the safety contract for `write_bytes`.
        unsafe { write_bytes(self, val, count) }
    }
}

impl<T> NonNullPtr<T> for NonNull<T> {
    // The body calls core's `<*mut T>::offset_from`, which VeriFast reads as the intrinsic `ptr_offset_from`. NARROWER than core,
    // as for `<*mut T>::offset_from`: a zero-sized T is not covered.
    unsafe fn offset_from(self, origin: NonNull<T>) -> isize
    where
        T: Sized,
    /*@
    req 0 < std::mem::size_of::<T>() &*&
        (self.as_ptr() as pointer).provenance == (origin.as_ptr() as pointer).provenance &*&
        pointer_within_limits(self.as_ptr()) == true &*& pointer_within_limits(origin.as_ptr()) == true &*&
        (self.as_ptr() as usize - origin.as_ptr() as usize) % std::mem::size_of::<T>() == 0 &*&
        isize::MIN <= self.as_ptr() as usize - origin.as_ptr() as usize &*& self.as_ptr() as usize - origin.as_ptr() as usize <= isize::MAX;
    @*/
    //@ ens result == (self.as_ptr() as usize - origin.as_ptr() as usize) / std::mem::size_of::<T>();
    //@ on_unwind_ens false;
    {
        // SAFETY: the caller must uphold the safety contract for `offset_from`.
        unsafe { self.as_ptr().offset_from(origin.as_ptr()) }
    }

    unsafe fn copy_to(self, dest: NonNull<T>, count: usize)
    where
        T: Sized,
    /*@
    req exists::<option<isize>>(?offset_opt) &*&
        std::mem::align_of::<T>() == 1 || self.as_ptr() as usize % std::mem::align_of::<T>() == 0 && dest.as_ptr() as usize % std::mem::align_of::<T>() == 0 &*&
        match offset_opt {
            none =>
                [?f](self.as_ptr() as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs &*& (dest.as_ptr() as *u8)[..count * std::mem::size_of::<T>()] |-> _ &*&
                ens [f](self.as_ptr() as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs &*& (dest.as_ptr() as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs,
            some(offset) =>
                dest.as_ptr() == self.as_ptr() + offset &*&
                if offset == 0 {
                    (dest.as_ptr() as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs &*&
                    ens (dest.as_ptr() as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs
                } else if offset > 0 {
                    offset <= count &*&
                    (self.as_ptr() as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs &*& ((self.as_ptr() + count) as *u8)[..offset * std::mem::size_of::<T>()] |-> _ &*&
                    ens (self.as_ptr() as *u8)[..offset * std::mem::size_of::<T>()] |-?-> take(offset * std::mem::size_of::<T>(), bs) &*&
                        (dest.as_ptr() as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs
                } else {
                    -offset <= count &*&
                    (self.as_ptr() as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs &*& (dest.as_ptr() as *u8)[..-offset * std::mem::size_of::<T>()] |-> _ &*&
                    ens ((dest.as_ptr() + count) as *u8)[..-offset * std::mem::size_of::<T>()] |-?-> drop((count + offset) * std::mem::size_of::<T>(), bs) &*&
                        (dest.as_ptr() as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs
                }
        };
    @*/
    // Not a claim: the postcondition is the `ens` in each case of the precondition above. VeriFast's syntax needs an `ens` clause
    // here, but when the precondition has an `ens` in it, VeriFast neither checks this one nor gives it to a caller.
    //@ ens true;
    //@ on_unwind_ens false;
    {
        // SAFETY: the caller must uphold the safety contract for `copy`.
        unsafe { ptr::copy(self.as_ptr(), dest.as_ptr(), count) }
    }

    unsafe fn copy_to_nonoverlapping(self, dest: NonNull<T>, count: usize)
    where
        T: Sized,
    //@ req [?f]self.as_ptr()[..count] |-> ?vs &*& dest.as_ptr()[..count] |-> _ &*& count != 0 || std::mem::align_of::<T>() == 1 || self.as_ptr() as usize % std::mem::align_of::<T>() == 0 && dest.as_ptr() as usize % std::mem::align_of::<T>() == 0;
    //@ ens [f]self.as_ptr()[..count] |-> vs &*& dest.as_ptr()[..count] |-> vs;
    //@ on_unwind_ens false;
    {
        // SAFETY: the caller must uphold the safety contract for `copy_nonoverlapping`.
        unsafe { ptr::copy_nonoverlapping(self.as_ptr(), dest.as_ptr(), count) }
    }

    unsafe fn copy_from(self, src: NonNull<T>, count: usize)
    where
        T: Sized,
    /*@
    req exists::<option<isize>>(?offset_opt) &*&
        std::mem::align_of::<T>() == 1 || src.as_ptr() as usize % std::mem::align_of::<T>() == 0 && self.as_ptr() as usize % std::mem::align_of::<T>() == 0 &*&
        match offset_opt {
            none =>
                [?f](src.as_ptr() as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs &*& (self.as_ptr() as *u8)[..count * std::mem::size_of::<T>()] |-> _ &*&
                ens [f](src.as_ptr() as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs &*& (self.as_ptr() as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs,
            some(offset) =>
                self.as_ptr() == src.as_ptr() + offset &*&
                if offset == 0 {
                    (self.as_ptr() as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs &*&
                    ens (self.as_ptr() as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs
                } else if offset > 0 {
                    offset <= count &*&
                    (src.as_ptr() as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs &*& ((src.as_ptr() + count) as *u8)[..offset * std::mem::size_of::<T>()] |-> _ &*&
                    ens (src.as_ptr() as *u8)[..offset * std::mem::size_of::<T>()] |-?-> take(offset * std::mem::size_of::<T>(), bs) &*&
                        (self.as_ptr() as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs
                } else {
                    -offset <= count &*&
                    (src.as_ptr() as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs &*& (self.as_ptr() as *u8)[..-offset * std::mem::size_of::<T>()] |-> _ &*&
                    ens ((self.as_ptr() + count) as *u8)[..-offset * std::mem::size_of::<T>()] |-?-> drop((count + offset) * std::mem::size_of::<T>(), bs) &*&
                        (self.as_ptr() as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs
                }
        };
    @*/
    // Not a claim: the postcondition is the `ens` in each case of the precondition above. VeriFast's syntax needs an `ens` clause
    // here, but when the precondition has an `ens` in it, VeriFast neither checks this one nor gives it to a caller.
    //@ ens true;
    //@ on_unwind_ens false;
    {
        // SAFETY: the caller must uphold the safety contract for `copy`.
        unsafe { ptr::copy(src.as_ptr(), self.as_ptr(), count) }
    }

    unsafe fn copy_from_nonoverlapping(self, src: NonNull<T>, count: usize)
    where
        T: Sized,
    //@ req [?f]src.as_ptr()[..count] |-> ?vs &*& self.as_ptr()[..count] |-> _ &*& count != 0 || std::mem::align_of::<T>() == 1 || src.as_ptr() as usize % std::mem::align_of::<T>() == 0 && self.as_ptr() as usize % std::mem::align_of::<T>() == 0;
    //@ ens [f]src.as_ptr()[..count] |-> vs &*& self.as_ptr()[..count] |-> vs;
    //@ on_unwind_ens false;
    {
        // SAFETY: the caller must uphold the safety contract for `copy_nonoverlapping`.
        unsafe { ptr::copy_nonoverlapping(src.as_ptr(), self.as_ptr(), count) }
    }

    unsafe fn write_bytes(self, val: u8, count: usize)
    where
        T: Sized,
    //@ req self.as_ptr()[..count] |-> _ &*& (self.as_ptr() as usize % std::mem::align_of::<T>()) == 0;
    //@ ens (self.as_ptr() as *u8)[..count * std::mem::size_of::<T>()] |-> repeat(nat_of_int(count * std::mem::size_of::<T>()), val);
    //@ on_unwind_ens false;
    {
        // SAFETY: the caller must uphold the safety contract for `write_bytes`.
        unsafe { ptr::write_bytes(self.as_ptr(), val, count) }
    }
}
