// Crate wrapper for library/alloc/src/collections/btree/node.rs (verify-rust-std 5963c85a).
// It supplies only what `crate::` and `super::` name inside node.rs.

#![allow(internal_features)]
#![allow(incomplete_features)]
#![allow(dead_code)]
#![allow(unused_imports)]
#![allow(unused_unsafe)]
#![allow(unsafe_op_in_unsafe_fn)]
#![feature(allocator_api)]
#![feature(core_intrinsics)]
#![feature(rustc_attrs)]
#![feature(maybe_uninit_slice)]
#![feature(slice_ptr_get)]

pub use std::alloc as alloc;
pub use std::boxed as boxed;

pub mod btree {
    mod mem;
    pub mod node;
}

fn main() {}
