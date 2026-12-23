// The crate around library/alloc/src/collections/binary_heap/mod.rs: alloc's own Vec, slice and alloc modules, and two
// stand-ins (collections/mod.rs and vec/mod.rs) for the parts of alloc that binary_heap/mod.rs names with `crate::`.

#![allow(dead_code)]
#![no_std]
#![allow(internal_features)]
#![allow(incomplete_features)]
#![feature(allocator_ext)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![feature(specialization)]
#![feature(min_specialization)]
#![feature(trusted_len)]
#![feature(trusted_fused)]
#![feature(inplace_iteration)]
#![feature(exact_size_is_empty)]
#![feature(extend_one)]

#![stable(feature = "rust1", since = "1.0.0")]

#[macro_use]
extern crate alloc as std;

#[stable(feature = "rust1", since = "1.0.0")]
pub use std::alloc as alloc;
#[stable(feature = "rust1", since = "1.0.0")]
pub use std::slice as slice;
#[stable(feature = "rust1", since = "1.0.0")]
pub mod collections;
#[stable(feature = "rust1", since = "1.0.0")]
pub mod vec;
