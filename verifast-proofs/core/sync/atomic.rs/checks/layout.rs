#![no_core]
#![feature(no_core)]
#![cfg_attr(target_has_atomic = "128", feature(integer_atomics))]

extern crate core;
use core::assert;

use core::mem::{align_of, size_of};
use core::sync::atomic::*;

macro_rules! slot {
    ($atomic:ty, $ordinary:ty, $bytes:expr) => {
        const _: () = {
            assert!(size_of::<$ordinary>() == $bytes);
            assert!(size_of::<$atomic>() == $bytes);
            assert!(align_of::<$atomic>() == align_of::<$ordinary>());
        };
    };
}

slot!(AtomicBool, bool, 1);
slot!(AtomicI8, i8, 1);
slot!(AtomicU8, u8, 1);
slot!(AtomicI16, i16, 2);
slot!(AtomicU16, u16, 2);
slot!(AtomicI32, i32, 4);
slot!(AtomicU32, u32, 4);
slot!(AtomicI64, i64, 8);
slot!(AtomicU64, u64, 8);
slot!(AtomicIsize, isize, 8);
slot!(AtomicUsize, usize, 8);
slot!(AtomicPtr<u8>, *mut u8, 8);
#[cfg(target_has_atomic = "128")]
slot!(AtomicI128, i128, 16);
#[cfg(target_has_atomic = "128")]
slot!(AtomicU128, u128, 16);

const _: () = {
    assert!(Ordering::Relaxed as u8 == 0);
    assert!(Ordering::Release as u8 == 1);
    assert!(Ordering::Acquire as u8 == 2);
    assert!(Ordering::AcqRel as u8 == 3);
    assert!(Ordering::SeqCst as u8 == 4);
};
