// verifast_options{skip_specless_fns ignore_unwind_paths}

#![allow(dead_code)]
#![no_std]
#![allow(internal_features)]
#![allow(incomplete_features)]
#![feature(allocator_api)]
#![feature(allocator_ext)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![feature(dropck_eyepatch)]
#![feature(specialization)]
#![feature(extend_one)]
#![feature(exact_size_is_empty)]
#![feature(hasher_prefixfree_extras)]
#![feature(box_into_inner)]
#![feature(try_trait_v2)]
#![feature(optimize_attribute)]
#![feature(temporary_niche_types)]
#![feature(ptr_internals)]
#![feature(try_reserve_kind)]
#![feature(ptr_alignment_type)]
#![feature(ptr_cast_slice)]
#![feature(const_closures)]
#![feature(const_result_trait_fn)]
#![feature(sized_type_properties)]
#![feature(std_internals)]
#![feature(alloc_layout_extra)]
#![feature(const_alloc_error)]
#![feature(const_cmp)]
#![feature(const_convert)]
#![feature(const_destruct)]
#![feature(const_heap)]
#![feature(const_option_ops)]
#![feature(const_trait_impl)]
#![feature(const_try)]
#![feature(nonnull_provenance)]
#![feature(panic_internals)]
#![feature(slice_range)]

#![stable(feature = "rust1", since = "1.0.0")]

extern crate alloc as std;

#[stable(feature = "rust1", since = "1.0.0")]
pub use std::alloc as alloc;
#[stable(feature = "rust1", since = "1.0.0")]
pub use std::boxed as boxed;
#[stable(feature = "rust1", since = "1.0.0")]
pub use std::collections as collections;

pub mod raw_vec;
#[stable(feature = "rust1", since = "1.0.0")]
pub mod extract_if;

use crate::alloc::{Allocator, Global};
use crate::raw_vec::RawVec;

#[stable(feature = "rust1", since = "1.0.0")]
pub struct Vec<T, #[stable(feature = "allocator_api", since = "1.100.0")] A: Allocator = Global> {
    buf: RawVec<T, A>,
    len: usize,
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
        self.buf.ptr()
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub fn as_mut_ptr(&mut self) -> *mut T {
        self.buf.ptr()
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub unsafe fn set_len(&mut self, new_len: usize) {
        self.len = new_len;
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub fn allocator(&self) -> &A {
        self.buf.allocator()
    }
}
