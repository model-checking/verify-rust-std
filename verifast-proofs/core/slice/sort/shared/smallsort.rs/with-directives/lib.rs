#![no_std]
#![allow(dead_code)]
#![allow(internal_features)]
#![allow(incomplete_features)]
#![feature(specialization)]
#![feature(rustc_attrs)]
#![feature(core_intrinsics)]
#![feature(freeze)]

extern crate core as std;

pub use core::hint;
pub use core::mem;
pub use core::ptr;

pub mod intrinsics {
    pub use core::intrinsics::*;
    #[inline(always)]
    pub fn abort_immediate() -> ! {
        core::intrinsics::abort()
    }
    #[inline(always)]
    pub unsafe fn assume(b: bool) {
        if !b {
            unsafe { core::hint::unreachable_unchecked() }
        }
    }
}

pub mod slice {
    #[inline(always)]
    pub unsafe fn from_raw_parts_mut<'a, T>(data: *mut T, len: usize) -> &'a mut [T] {
        unsafe { core::slice::from_raw_parts_mut(data, len) }
    }

    #[inline(always)]
    pub unsafe fn from_raw_parts<'a, T>(data: *const T, len: usize) -> &'a [T] {
        unsafe { core::slice::from_raw_parts(data, len) }
    }

    pub mod sort {
        pub mod shared {
            use core::marker::Freeze;

            #[unsafe(rustc_allow_lifetime_dependent_specialization)]
            pub(crate) trait FreezeMarker {}

            impl<T: Freeze> FreezeMarker for T {}

            pub(crate) mod smallsort;
        }
    }
}
