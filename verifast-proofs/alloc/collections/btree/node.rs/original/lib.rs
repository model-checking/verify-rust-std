#![feature(allocator_ext, core_intrinsics, slice_ptr_get)]
#![allow(dead_code, internal_features, unexpected_cfgs)]
extern crate self as core;
pub use std::{marker, mem, num, ptr, slice};
pub mod intrinsics {
    pub use std::intrinsics::*;
    pub use std::intrinsics::abort as abort_immediate;
}
mod alloc { pub use std::alloc::{Allocator, AllocatorClone, Layout}; }
mod boxed { pub use std::boxed::Box; }
#[path = "."]
mod btree {
    mod borrow;
    mod mem;
    mod node;
}
