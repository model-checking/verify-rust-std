// verifast_options{skip_specless_fns}

#![no_std]
#![allow(dead_code)]
#![allow(unused_mut)]
#![allow(internal_features)]
#![allow(incomplete_features)]
#![allow(unexpected_cfgs)]
#![allow(unconditional_recursion)]
#![feature(abort_immediate)]
#![feature(core_intrinsics)]
#![feature(freeze)]
#![feature(rustc_attrs)]
#![feature(specialization)]

pub use core::{hint, mem, ptr};

pub mod intrinsics {
    pub use core::intrinsics::*;

    #[inline(always)]
    pub fn abort_immediate() -> !
    //@ req true;
    //@ ens false;
    //@ on_unwind_ens false;
    //@ assume_correct
    {
        core::process::abort_immediate()
    }
}

pub mod slice {
    pub use core::slice::from_raw_parts_mut;

    #[inline(always)]
    pub unsafe fn from_raw_parts<'a, T>(data: *const T, len: usize) -> &'a [T]
    //@ req [?f](data as *mut T)[..len] |-> ?vs &*& data != 0 &*& data as usize % std::mem::align_of::<T>() == 0 &*& len * std::mem::size_of::<T>() <= isize::MAX;
    //@ ens [f](data as *mut T)[..len] |-> vs &*& strip_pointer_metadata(result as pointer) as *T == data &*& result.len() == len;
    //@ on_unwind_ens false;
    //@ assume_correct
    {
        unsafe { core::slice::from_raw_parts(data, len) }
    }

    pub mod sort {
        pub mod shared {
            #[unsafe(rustc_allow_lifetime_dependent_specialization)]
            pub(crate) trait FreezeMarker {}

            impl<T: core::marker::Freeze> FreezeMarker for T {}
        }
    }
}

pub mod smallsort;
