// verifast_options{skip_specless_fns}

#![no_std]
#![allow(internal_features)]
#![allow(incomplete_features)]
#![feature(allocator_ext)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![feature(slice_range)]

#![stable(feature = "rust1", since = "1.0.0")]

extern crate alloc as std;

#[stable(feature = "rust1", since = "1.0.0")]
pub use std::alloc as alloc;

use crate::alloc::{Allocator, Global};

#[stable(feature = "rust1", since = "1.0.0")]
pub struct Vec<T, A: Allocator = Global> {
    ptr: *mut T,
    cap: usize,
    len: usize,
    alloc: A,
}

#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T: Send, A: Allocator + Send> Send for Vec<T, A> {}

impl<T, A: Allocator> Vec<T, A> {
    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub fn as_ptr(&self) -> *const T {
        self.ptr
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub fn as_mut_ptr(&mut self) -> *mut T {
        self.ptr
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub unsafe fn set_len(&mut self, new_len: usize) {
        self.len = new_len;
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub fn allocator(&self) -> &A {
        &self.alloc
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
pub mod extract_if;
