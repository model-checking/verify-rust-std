#![register_tool(lint)]
#![allow(internal_features, incomplete_features)]
#![feature(register_tool, arbitrary_self_types_pointers, core_intrinsics, staged_api, rustc_attrs, cfg_target_has_atomic, decl_macro, impl_restriction, deprecated_suggestion, const_trait_impl, const_atomic, const_convert, const_cmp, const_default, generic_atomic, atomic_volatile)]
#![stable(feature = "rust1", since = "1.0.0")]
#[stable(feature = "rust1", since = "1.0.0")]
pub use std::{cell, fmt, hint, intrinsics, mem, ptr};
#[path = "../base/atomic.rs"]
pub mod atomic;

#[path = "../shared/atomic_intrinsics.rs"]
mod atomic_intrinsics;

const _: () = {
    assert!(std::mem::size_of::<atomic::AtomicBool>() == std::mem::size_of::<bool>());
    assert!(std::mem::align_of::<atomic::AtomicBool>() == std::mem::size_of::<bool>());
    assert!(std::mem::size_of::<atomic::AtomicI8>() == std::mem::size_of::<i8>());
    assert!(std::mem::align_of::<atomic::AtomicI8>() == std::mem::size_of::<i8>());
    assert!(std::mem::size_of::<atomic::AtomicU8>() == std::mem::size_of::<u8>());
    assert!(std::mem::align_of::<atomic::AtomicU8>() == std::mem::size_of::<u8>());
    assert!(std::mem::size_of::<atomic::AtomicI16>() == std::mem::size_of::<i16>());
    assert!(std::mem::align_of::<atomic::AtomicI16>() == std::mem::size_of::<i16>());
    assert!(std::mem::size_of::<atomic::AtomicU16>() == std::mem::size_of::<u16>());
    assert!(std::mem::align_of::<atomic::AtomicU16>() == std::mem::size_of::<u16>());
    assert!(std::mem::size_of::<atomic::AtomicI32>() == std::mem::size_of::<i32>());
    assert!(std::mem::align_of::<atomic::AtomicI32>() == std::mem::size_of::<i32>());
    assert!(std::mem::size_of::<atomic::AtomicU32>() == std::mem::size_of::<u32>());
    assert!(std::mem::align_of::<atomic::AtomicU32>() == std::mem::size_of::<u32>());
    assert!(std::mem::size_of::<atomic::AtomicI64>() == std::mem::size_of::<i64>());
    assert!(std::mem::align_of::<atomic::AtomicI64>() == std::mem::size_of::<i64>());
    assert!(std::mem::size_of::<atomic::AtomicU64>() == std::mem::size_of::<u64>());
    assert!(std::mem::align_of::<atomic::AtomicU64>() == std::mem::size_of::<u64>());
    assert!(std::mem::size_of::<atomic::AtomicI128>() == std::mem::size_of::<i128>());
    assert!(std::mem::align_of::<atomic::AtomicI128>() == std::mem::size_of::<i128>());
    assert!(std::mem::size_of::<atomic::AtomicU128>() == std::mem::size_of::<u128>());
    assert!(std::mem::align_of::<atomic::AtomicU128>() == std::mem::size_of::<u128>());
    assert!(std::mem::size_of::<atomic::AtomicIsize>() == std::mem::size_of::<isize>());
    assert!(std::mem::align_of::<atomic::AtomicIsize>() == std::mem::size_of::<isize>());
    assert!(std::mem::size_of::<atomic::AtomicUsize>() == std::mem::size_of::<usize>());
    assert!(std::mem::align_of::<atomic::AtomicUsize>() == std::mem::size_of::<usize>());
    assert!(std::mem::size_of::<[u8; 0]>() == 0);
    assert!(std::mem::size_of::<atomic::AtomicPtr<[u8; 0]>>() == std::mem::size_of::<*mut [u8; 0]>());
    assert!(std::mem::align_of::<atomic::AtomicPtr<[u8; 0]>>() == std::mem::size_of::<*mut [u8; 0]>());
    assert!(std::mem::size_of::<[u8; 1]>() == 1);
    assert!(std::mem::size_of::<atomic::AtomicPtr<[u8; 1]>>() == std::mem::size_of::<*mut [u8; 1]>());
    assert!(std::mem::align_of::<atomic::AtomicPtr<[u8; 1]>>() == std::mem::size_of::<*mut [u8; 1]>());
    assert!(std::mem::size_of::<[u8; 2]>() == 2);
    assert!(std::mem::size_of::<atomic::AtomicPtr<[u8; 2]>>() == std::mem::size_of::<*mut [u8; 2]>());
    assert!(std::mem::align_of::<atomic::AtomicPtr<[u8; 2]>>() == std::mem::size_of::<*mut [u8; 2]>());
    assert!(std::mem::size_of::<[u8; 3]>() == 3);
    assert!(std::mem::size_of::<atomic::AtomicPtr<[u8; 3]>>() == std::mem::size_of::<*mut [u8; 3]>());
    assert!(std::mem::align_of::<atomic::AtomicPtr<[u8; 3]>>() == std::mem::size_of::<*mut [u8; 3]>());
    assert!(std::mem::size_of::<[u8; 4]>() == 4);
    assert!(std::mem::size_of::<atomic::AtomicPtr<[u8; 4]>>() == std::mem::size_of::<*mut [u8; 4]>());
    assert!(std::mem::align_of::<atomic::AtomicPtr<[u8; 4]>>() == std::mem::size_of::<*mut [u8; 4]>());
};
