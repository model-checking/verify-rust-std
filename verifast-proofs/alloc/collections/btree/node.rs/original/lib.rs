#![no_std]
#![allow(internal_features)]
#![allow(incomplete_features)]
#![feature(allocator_api)]
#![feature(core_intrinsics)]
#![feature(rustc_attrs)]
#![feature(dropck_eyepatch)]
#![feature(box_into_inner)]
#![feature(new_zeroed_alloc)]
#![feature(slice_ptr_get)]
#![feature(maybe_uninit_slice)]
#![feature(maybe_uninit_array_assume_init)]
#![feature(ptr_as_uninit)]
#![feature(array_ptr_get)]
#![feature(const_option_ops)]
#![feature(const_trait_impl)]

extern crate alloc as std;

pub mod alloc {
    pub use std::alloc::{Allocator, Global, Layout};

    pub trait AllocatorClone: Allocator + Clone {}
    impl<A: Allocator + Clone> AllocatorClone for A {}
}

pub use std::boxed as boxed;

pub mod btree {
    pub mod borrow;
    pub mod mem {
        use core::{intrinsics, mem, ptr};

        #[inline]
        pub fn take_mut<T>(v: &mut T, change: impl FnOnce(T) -> T) {
            replace(v, |value| (change(value), ()))
        }

        pub(crate) struct PanicGuard;
        impl Drop for PanicGuard {
            fn drop(&mut self) {
                intrinsics::abort()
            }
        }

        #[inline]
        pub fn replace<T, R>(v: &mut T, change: impl FnOnce(T) -> (T, R)) -> R {
            let guard = PanicGuard;
            let value = unsafe { ptr::read(v) };
            let (new_value, ret) = change(value);
            unsafe {
                ptr::write(v, new_value);
            }
            mem::forget(guard);
            ret
        }
    }
    pub mod node;
}
