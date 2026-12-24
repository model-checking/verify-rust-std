#![no_std]
#![allow(internal_features)]
#![allow(unused_macros)]
#![allow(dead_code)]
#![feature(core_intrinsics)]

use core::hint;

mod num {
    pub use core::num::NonZero;
    use core::intrinsics;

    pub mod imp {

pub mod int_log10 {
//! These functions compute the integer logarithm of their type, assuming
//! that someone has already checked that the value is strictly positive.

use crate::num::NonZero;

// 0 < val <= u8::MAX
#[inline]
const fn u8_impl(val: u8) -> u32 {
    let val = val as u32;

    // For better performance, avoid branches by assembling the solution
    // in the bits above the low 8 bits.

    // Adding c1 to val gives 10 in the top bits for val < 10, 11 for val >= 10
    const C1: u32 = 0b11_00000000 - 10; // 758
    // Adding c2 to val gives 01 in the top bits for val < 100, 10 for val >= 100
    const C2: u32 = 0b10_00000000 - 100; // 412

    // Value of top bits:
    //            +c1  +c2  1&2
    //     0..=9   10   01   00 = 0
    //   10..=99   11   01   01 = 1
    // 100..=255   11   10   10 = 2
    ((val + C1) & (val + C2)) >> 8
}

// 0 < val < 100_000
#[inline]
const fn less_than_5(val: u32) -> u32 {
    // Similar to u8, when adding one of these constants to val,
    // we get two possible bit patterns above the low 17 bits,
    // depending on whether val is below or above the threshold.
    const C1: u32 = 0b011_00000000000000000 - 10; // 393206
    const C2: u32 = 0b100_00000000000000000 - 100; // 524188
    const C3: u32 = 0b111_00000000000000000 - 1000; // 916504
    const C4: u32 = 0b100_00000000000000000 - 10000; // 514288

    // Value of top bits:
    //                +c1  +c2  1&2  +c3  +c4  3&4   ^
    //         0..=9  010  011  010  110  011  010  000 = 0
    //       10..=99  011  011  011  110  011  010  001 = 1
    //     100..=999  011  100  000  110  011  010  010 = 2
    //   1000..=9999  011  100  000  111  011  011  011 = 3
    // 10000..=99999  011  100  000  111  100  100  100 = 4
    (((val + C1) & (val + C2)) ^ ((val + C3) & (val + C4))) >> 17
}

// 0 < val <= u16::MAX
#[inline]
const fn u16_impl(val: u16) -> u32 {
    less_than_5(val as u32)
}

// 0 < val <= u32::MAX
#[inline]
const fn u32_impl(mut val: u32) -> u32 {
    let mut log = 0;
    if val >= 100_000 {
        val /= 100_000;
        log += 5;
    }
    log + less_than_5(val)
}

// 0 < val <= u64::MAX
#[inline]
const fn u64_impl(mut val: u64) -> u32 {
    let mut log = 0;
    if val >= 10_000_000_000 {
        val /= 10_000_000_000;
        log += 10;
    }
    if val >= 100_000 {
        val /= 100_000;
        log += 5;
    }
    log + less_than_5(val as u32)
}

// 0 < val <= u128::MAX
#[inline]
const fn u128_impl(mut val: u128) -> u32 {
    let mut log = 0;
    if val >= 100_000_000_000_000_000_000_000_000_000_000 {
        val /= 100_000_000_000_000_000_000_000_000_000_000;
        log += 32;
        return log + u32_impl(val as u32);
    }
    if val >= 10_000_000_000_000_000 {
        val /= 10_000_000_000_000_000;
        log += 16;
    }
    log + u64_impl(val as u64)
}

macro_rules! define_unsigned_ilog10 {
    ($($ty:ident => $impl_fn:ident,)*) => {$(
        #[inline]
        pub(in crate::num) const fn $ty(val: NonZero<$ty>) -> u32 {
            let result = $impl_fn(val.get());

            // SAFETY: Integer logarithm is monotonic non-decreasing, so the computed `result` cannot
            // exceed the value produced for the maximum input.
            unsafe { crate::hint::assert_unchecked(result <= const { $impl_fn($ty::MAX) }) };

            result
        }
    )*};
}

#[inline]
pub(in crate::num) const fn u8(val: NonZero<u8>) -> u32 {
    let result = u8_impl(val.get());

    // SAFETY: Integer logarithm is monotonic non-decreasing, so the computed `result` cannot
    // exceed the value produced for the maximum input.
    unsafe { crate::hint::assert_unchecked(result <= const { u8_impl(u8::MAX) }) };

    result
}

#[inline]
pub(in crate::num) const fn u16(val: NonZero<u16>) -> u32 {
    let result = u16_impl(val.get());

    // SAFETY: Integer logarithm is monotonic non-decreasing, so the computed `result` cannot
    // exceed the value produced for the maximum input.
    unsafe { crate::hint::assert_unchecked(result <= const { u16_impl(u16::MAX) }) };

    result
}

#[inline]
pub(in crate::num) const fn u32(val: NonZero<u32>) -> u32 {
    let result = u32_impl(val.get());

    // SAFETY: Integer logarithm is monotonic non-decreasing, so the computed `result` cannot
    // exceed the value produced for the maximum input.
    unsafe { crate::hint::assert_unchecked(result <= const { u32_impl(u32::MAX) }) };

    result
}

#[inline]
pub(in crate::num) const fn u64(val: NonZero<u64>) -> u32 {
    let result = u64_impl(val.get());

    // SAFETY: Integer logarithm is monotonic non-decreasing, so the computed `result` cannot
    // exceed the value produced for the maximum input.
    unsafe { crate::hint::assert_unchecked(result <= const { u64_impl(u64::MAX) }) };

    result
}

#[inline]
pub(in crate::num) const fn u128(val: NonZero<u128>) -> u32 {
    let result = u128_impl(val.get());

    // SAFETY: Integer logarithm is monotonic non-decreasing, so the computed `result` cannot
    // exceed the value produced for the maximum input.
    unsafe { crate::hint::assert_unchecked(result <= const { u128_impl(u128::MAX) }) };

    result
}


#[inline]
pub(in crate::num) const fn usize(val: NonZero<usize>) -> u32 {
    #[cfg(target_pointer_width = "16")]
    let impl_fn = u16;

    #[cfg(target_pointer_width = "32")]
    let impl_fn = u32;

    #[cfg(target_pointer_width = "64")]
    let impl_fn = u64;

    // SAFETY: We have selected the correct `impl_fn`, so the converting `val` to the argument is
    // safe.
    impl_fn(unsafe { NonZero::new_unchecked(val.get() as _) })
}

macro_rules! define_signed_ilog10 {
    ($($ty:ident => $impl_fn:ident,)*) => {$(
        // 0 < val <= $ty::MAX
        #[inline]
        pub(in crate::num) const fn $ty(val: $ty) -> Option<u32> {
            if val > 0 {
                let result = $impl_fn(val.cast_unsigned());

                // SAFETY: Integer logarithm is monotonic non-decreasing, so the computed `result`
                // cannot exceed the value produced for the maximum input.
                unsafe {
                    crate::hint::assert_unchecked(result <= const { $impl_fn($ty::MAX.cast_unsigned()) });
                }

                Some(result)
            } else {
                None
            }
        }
    )*};
}

// 0 < val <= i8::MAX
#[inline]
pub(in crate::num) const fn i8(val: i8) -> Option<u32> {
    if val > 0 {
        let result = u8_impl(val.cast_unsigned());

        // SAFETY: Integer logarithm is monotonic non-decreasing, so the computed `result`
        // cannot exceed the value produced for the maximum input.
        unsafe {
            crate::hint::assert_unchecked(result <= const { u8_impl(i8::MAX.cast_unsigned()) });
        }

        Some(result)
    } else {
        None
    }
}

// 0 < val <= i16::MAX
#[inline]
pub(in crate::num) const fn i16(val: i16) -> Option<u32> {
    if val > 0 {
        let result = u16_impl(val.cast_unsigned());

        // SAFETY: Integer logarithm is monotonic non-decreasing, so the computed `result`
        // cannot exceed the value produced for the maximum input.
        unsafe {
            crate::hint::assert_unchecked(result <= const { u16_impl(i16::MAX.cast_unsigned()) });
        }

        Some(result)
    } else {
        None
    }
}

// 0 < val <= i32::MAX
#[inline]
pub(in crate::num) const fn i32(val: i32) -> Option<u32> {
    if val > 0 {
        let result = u32_impl(val.cast_unsigned());

        // SAFETY: Integer logarithm is monotonic non-decreasing, so the computed `result`
        // cannot exceed the value produced for the maximum input.
        unsafe {
            crate::hint::assert_unchecked(result <= const { u32_impl(i32::MAX.cast_unsigned()) });
        }

        Some(result)
    } else {
        None
    }
}

// 0 < val <= i64::MAX
#[inline]
pub(in crate::num) const fn i64(val: i64) -> Option<u32> {
    if val > 0 {
        let result = u64_impl(val.cast_unsigned());

        // SAFETY: Integer logarithm is monotonic non-decreasing, so the computed `result`
        // cannot exceed the value produced for the maximum input.
        unsafe {
            crate::hint::assert_unchecked(result <= const { u64_impl(i64::MAX.cast_unsigned()) });
        }

        Some(result)
    } else {
        None
    }
}

// 0 < val <= i128::MAX
#[inline]
pub(in crate::num) const fn i128(val: i128) -> Option<u32> {
    if val > 0 {
        let result = u128_impl(val.cast_unsigned());

        // SAFETY: Integer logarithm is monotonic non-decreasing, so the computed `result`
        // cannot exceed the value produced for the maximum input.
        unsafe {
            crate::hint::assert_unchecked(result <= const { u128_impl(i128::MAX.cast_unsigned()) });
        }

        Some(result)
    } else {
        None
    }
}


/// Instantiate this panic logic once, rather than for all the ilog methods
/// on every single primitive type.
#[cold]
#[track_caller]
pub(in crate::num) const fn panic_for_nonpositive_argument() -> ! {
    panic!("argument of integer logarithm must be positive")
}
}
    }

    /// The method `ilog10` of `impl NonZero<$Int>` (library/core/src/num/nonzero.rs, unsigned types).
    pub trait NonZeroIlog10 {
        fn ilog10(self) -> u32;
    }

    impl NonZeroIlog10 for NonZero<u8> {
        fn ilog10(self) -> u32 {
            imp::int_log10::u8(self)
        }
    }

    impl NonZeroIlog10 for NonZero<u16> {
        fn ilog10(self) -> u32 {
            imp::int_log10::u16(self)
        }
    }

    impl NonZeroIlog10 for NonZero<u32> {
        fn ilog10(self) -> u32 {
            imp::int_log10::u32(self)
        }
    }

    impl NonZeroIlog10 for NonZero<u64> {
        fn ilog10(self) -> u32 {
            imp::int_log10::u64(self)
        }
    }

    impl NonZeroIlog10 for NonZero<u128> {
        fn ilog10(self) -> u32 {
            imp::int_log10::u128(self)
        }
    }

    impl NonZeroIlog10 for NonZero<usize> {
        fn ilog10(self) -> u32 {
            imp::int_log10::usize(self)
        }
    }


    /// The method `checked_ilog10` of the signed integer types (library/core/src/num/int_macros.rs).
    pub trait SignedCheckedIlog10 {
        fn checked_ilog10(self) -> Option<u32>;
    }

    impl SignedCheckedIlog10 for i8 {
        fn checked_ilog10(self) -> Option<u32> {
            imp::int_log10::i8(self as i8)
        }
    }

    impl SignedCheckedIlog10 for i16 {
        fn checked_ilog10(self) -> Option<u32> {
            imp::int_log10::i16(self as i16)
        }
    }

    impl SignedCheckedIlog10 for i32 {
        fn checked_ilog10(self) -> Option<u32> {
            imp::int_log10::i32(self as i32)
        }
    }

    impl SignedCheckedIlog10 for i64 {
        fn checked_ilog10(self) -> Option<u32> {
            imp::int_log10::i64(self as i64)
        }
    }

    impl SignedCheckedIlog10 for i128 {
        fn checked_ilog10(self) -> Option<u32> {
            imp::int_log10::i128(self as i128)
        }
    }

    impl SignedCheckedIlog10 for isize {
        fn checked_ilog10(self) -> Option<u32> {
            imp::int_log10::i64(self as i64)
        }
    }


    /// The method `ilog10` of the signed integer types (library/core/src/num/int_macros.rs).
    pub trait SignedIlog10 {
        fn ilog10(self) -> u32;
    }

    impl SignedIlog10 for i8 {
        fn ilog10(self) -> u32 {
            if let Some(log) = self.checked_ilog10() {
                log
            } else {
                imp::int_log10::panic_for_nonpositive_argument()
            }
        }
    }

    impl SignedIlog10 for i16 {
        fn ilog10(self) -> u32 {
            if let Some(log) = self.checked_ilog10() {
                log
            } else {
                imp::int_log10::panic_for_nonpositive_argument()
            }
        }
    }

    impl SignedIlog10 for i32 {
        fn ilog10(self) -> u32 {
            if let Some(log) = self.checked_ilog10() {
                log
            } else {
                imp::int_log10::panic_for_nonpositive_argument()
            }
        }
    }

    impl SignedIlog10 for i64 {
        fn ilog10(self) -> u32 {
            if let Some(log) = self.checked_ilog10() {
                log
            } else {
                imp::int_log10::panic_for_nonpositive_argument()
            }
        }
    }

    impl SignedIlog10 for i128 {
        fn ilog10(self) -> u32 {
            if let Some(log) = self.checked_ilog10() {
                log
            } else {
                imp::int_log10::panic_for_nonpositive_argument()
            }
        }
    }

    impl SignedIlog10 for isize {
        fn ilog10(self) -> u32 {
            if let Some(log) = self.checked_ilog10() {
                log
            } else {
                imp::int_log10::panic_for_nonpositive_argument()
            }
        }
    }


    /// The method `ilog10` of the unsigned integer types (library/core/src/num/uint_macros.rs).
    pub trait UnsignedIlog10 {
        fn ilog10(self) -> u32;
    }

    impl UnsignedIlog10 for u8 {
        fn ilog10(self) -> u32 {
            if let Some(log) = self.checked_ilog10() {
                log
            } else {
                imp::int_log10::panic_for_nonpositive_argument()
            }
        }
    }

    impl UnsignedIlog10 for u16 {
        fn ilog10(self) -> u32 {
            if let Some(log) = self.checked_ilog10() {
                log
            } else {
                imp::int_log10::panic_for_nonpositive_argument()
            }
        }
    }

    impl UnsignedIlog10 for u32 {
        fn ilog10(self) -> u32 {
            if let Some(log) = self.checked_ilog10() {
                log
            } else {
                imp::int_log10::panic_for_nonpositive_argument()
            }
        }
    }

    impl UnsignedIlog10 for u64 {
        fn ilog10(self) -> u32 {
            if let Some(log) = self.checked_ilog10() {
                log
            } else {
                imp::int_log10::panic_for_nonpositive_argument()
            }
        }
    }

    impl UnsignedIlog10 for u128 {
        fn ilog10(self) -> u32 {
            if let Some(log) = self.checked_ilog10() {
                log
            } else {
                imp::int_log10::panic_for_nonpositive_argument()
            }
        }
    }

    impl UnsignedIlog10 for usize {
        fn ilog10(self) -> u32 {
            if let Some(log) = self.checked_ilog10() {
                log
            } else {
                imp::int_log10::panic_for_nonpositive_argument()
            }
        }
    }


    /// The method `ilog2` of `impl NonZero<$Int>` (library/core/src/num/nonzero.rs, unsigned types).
    pub trait NonZeroIlog2 {
        fn ilog2(self) -> u32;
    }

    impl NonZeroIlog2 for NonZero<u8> {
        fn ilog2(self) -> u32 {
            Self::BITS - 1 - self.leading_zeros()
        }
    }

    impl NonZeroIlog2 for NonZero<u16> {
        fn ilog2(self) -> u32 {
            Self::BITS - 1 - self.leading_zeros()
        }
    }

    impl NonZeroIlog2 for NonZero<u32> {
        fn ilog2(self) -> u32 {
            Self::BITS - 1 - self.leading_zeros()
        }
    }

    impl NonZeroIlog2 for NonZero<u64> {
        fn ilog2(self) -> u32 {
            Self::BITS - 1 - self.leading_zeros()
        }
    }

    impl NonZeroIlog2 for NonZero<u128> {
        fn ilog2(self) -> u32 {
            Self::BITS - 1 - self.leading_zeros()
        }
    }

    impl NonZeroIlog2 for NonZero<usize> {
        fn ilog2(self) -> u32 {
            Self::BITS - 1 - self.leading_zeros()
        }
    }


    /// The method `checked_ilog2` of the signed integer types (library/core/src/num/int_macros.rs).
    pub trait SignedCheckedIlog2 {
        fn checked_ilog2(self) -> Option<u32>;
    }

    impl SignedCheckedIlog2 for i8 {
        fn checked_ilog2(self) -> Option<u32> {
            if self <= 0 {
                None
            } else {
                // SAFETY: We just checked that this number is positive
                let log = (Self::BITS - 1) - unsafe { intrinsics::ctlz_nonzero(self) as u32 };
                Some(log)
            }
        }
    }

    impl SignedCheckedIlog2 for i16 {
        fn checked_ilog2(self) -> Option<u32> {
            if self <= 0 {
                None
            } else {
                // SAFETY: We just checked that this number is positive
                let log = (Self::BITS - 1) - unsafe { intrinsics::ctlz_nonzero(self) as u32 };
                Some(log)
            }
        }
    }

    impl SignedCheckedIlog2 for i32 {
        fn checked_ilog2(self) -> Option<u32> {
            if self <= 0 {
                None
            } else {
                // SAFETY: We just checked that this number is positive
                let log = (Self::BITS - 1) - unsafe { intrinsics::ctlz_nonzero(self) as u32 };
                Some(log)
            }
        }
    }

    impl SignedCheckedIlog2 for i64 {
        fn checked_ilog2(self) -> Option<u32> {
            if self <= 0 {
                None
            } else {
                // SAFETY: We just checked that this number is positive
                let log = (Self::BITS - 1) - unsafe { intrinsics::ctlz_nonzero(self) as u32 };
                Some(log)
            }
        }
    }

    impl SignedCheckedIlog2 for i128 {
        fn checked_ilog2(self) -> Option<u32> {
            if self <= 0 {
                None
            } else {
                // SAFETY: We just checked that this number is positive
                let log = (Self::BITS - 1) - unsafe { intrinsics::ctlz_nonzero(self) as u32 };
                Some(log)
            }
        }
    }

    impl SignedCheckedIlog2 for isize {
        fn checked_ilog2(self) -> Option<u32> {
            if self <= 0 {
                None
            } else {
                // SAFETY: We just checked that this number is positive
                let log = (Self::BITS - 1) - unsafe { intrinsics::ctlz_nonzero(self) as u32 };
                Some(log)
            }
        }
    }


    /// The method `ilog2` of the signed integer types (library/core/src/num/int_macros.rs).
    pub trait SignedIlog2 {
        fn ilog2(self) -> u32;
    }

    impl SignedIlog2 for i8 {
        fn ilog2(self) -> u32 {
            if let Some(log) = self.checked_ilog2() {
                log
            } else {
                imp::int_log10::panic_for_nonpositive_argument()
            }
        }
    }

    impl SignedIlog2 for i16 {
        fn ilog2(self) -> u32 {
            if let Some(log) = self.checked_ilog2() {
                log
            } else {
                imp::int_log10::panic_for_nonpositive_argument()
            }
        }
    }

    impl SignedIlog2 for i32 {
        fn ilog2(self) -> u32 {
            if let Some(log) = self.checked_ilog2() {
                log
            } else {
                imp::int_log10::panic_for_nonpositive_argument()
            }
        }
    }

    impl SignedIlog2 for i64 {
        fn ilog2(self) -> u32 {
            if let Some(log) = self.checked_ilog2() {
                log
            } else {
                imp::int_log10::panic_for_nonpositive_argument()
            }
        }
    }

    impl SignedIlog2 for i128 {
        fn ilog2(self) -> u32 {
            if let Some(log) = self.checked_ilog2() {
                log
            } else {
                imp::int_log10::panic_for_nonpositive_argument()
            }
        }
    }

    impl SignedIlog2 for isize {
        fn ilog2(self) -> u32 {
            if let Some(log) = self.checked_ilog2() {
                log
            } else {
                imp::int_log10::panic_for_nonpositive_argument()
            }
        }
    }


    /// The method `ilog2` of the unsigned integer types (library/core/src/num/uint_macros.rs).
    pub trait UnsignedIlog2 {
        fn ilog2(self) -> u32;
    }

    impl UnsignedIlog2 for u8 {
        fn ilog2(self) -> u32 {
            if let Some(log) = self.checked_ilog2() {
                log
            } else {
                imp::int_log10::panic_for_nonpositive_argument()
            }
        }
    }

    impl UnsignedIlog2 for u16 {
        fn ilog2(self) -> u32 {
            if let Some(log) = self.checked_ilog2() {
                log
            } else {
                imp::int_log10::panic_for_nonpositive_argument()
            }
        }
    }

    impl UnsignedIlog2 for u32 {
        fn ilog2(self) -> u32 {
            if let Some(log) = self.checked_ilog2() {
                log
            } else {
                imp::int_log10::panic_for_nonpositive_argument()
            }
        }
    }

    impl UnsignedIlog2 for u64 {
        fn ilog2(self) -> u32 {
            if let Some(log) = self.checked_ilog2() {
                log
            } else {
                imp::int_log10::panic_for_nonpositive_argument()
            }
        }
    }

    impl UnsignedIlog2 for u128 {
        fn ilog2(self) -> u32 {
            if let Some(log) = self.checked_ilog2() {
                log
            } else {
                imp::int_log10::panic_for_nonpositive_argument()
            }
        }
    }

    impl UnsignedIlog2 for usize {
        fn ilog2(self) -> u32 {
            if let Some(log) = self.checked_ilog2() {
                log
            } else {
                imp::int_log10::panic_for_nonpositive_argument()
            }
        }
    }

}

use core::num::NonZero;

/// The method `checked_ilog10` of the unsigned integer types (library/core/src/num/uint_macros.rs).
pub trait UnsignedCheckedIlog10 {
    fn checked_ilog10(self) -> Option<u32>;
}

impl UnsignedCheckedIlog10 for u8 {
    fn checked_ilog10(self) -> Option<u32> {
        match NonZero::new(self) {
            Some(x) => Some(x.ilog10()),
            None => None,
        }
    }
}

impl UnsignedCheckedIlog10 for u16 {
    fn checked_ilog10(self) -> Option<u32> {
        match NonZero::new(self) {
            Some(x) => Some(x.ilog10()),
            None => None,
        }
    }
}

impl UnsignedCheckedIlog10 for u32 {
    fn checked_ilog10(self) -> Option<u32> {
        match NonZero::new(self) {
            Some(x) => Some(x.ilog10()),
            None => None,
        }
    }
}

impl UnsignedCheckedIlog10 for u64 {
    fn checked_ilog10(self) -> Option<u32> {
        match NonZero::new(self) {
            Some(x) => Some(x.ilog10()),
            None => None,
        }
    }
}

impl UnsignedCheckedIlog10 for u128 {
    fn checked_ilog10(self) -> Option<u32> {
        match NonZero::new(self) {
            Some(x) => Some(x.ilog10()),
            None => None,
        }
    }
}

impl UnsignedCheckedIlog10 for usize {
    fn checked_ilog10(self) -> Option<u32> {
        match NonZero::new(self) {
            Some(x) => Some(x.ilog10()),
            None => None,
        }
    }
}


/// The method `checked_ilog2` of the unsigned integer types (library/core/src/num/uint_macros.rs).
pub trait UnsignedCheckedIlog2 {
    fn checked_ilog2(self) -> Option<u32>;
}

impl UnsignedCheckedIlog2 for u8 {
    fn checked_ilog2(self) -> Option<u32> {
        match NonZero::new(self) {
            Some(x) => Some(x.ilog2()),
            None => None,
        }
    }
}

impl UnsignedCheckedIlog2 for u16 {
    fn checked_ilog2(self) -> Option<u32> {
        match NonZero::new(self) {
            Some(x) => Some(x.ilog2()),
            None => None,
        }
    }
}

impl UnsignedCheckedIlog2 for u32 {
    fn checked_ilog2(self) -> Option<u32> {
        match NonZero::new(self) {
            Some(x) => Some(x.ilog2()),
            None => None,
        }
    }
}

impl UnsignedCheckedIlog2 for u64 {
    fn checked_ilog2(self) -> Option<u32> {
        match NonZero::new(self) {
            Some(x) => Some(x.ilog2()),
            None => None,
        }
    }
}

impl UnsignedCheckedIlog2 for u128 {
    fn checked_ilog2(self) -> Option<u32> {
        match NonZero::new(self) {
            Some(x) => Some(x.ilog2()),
            None => None,
        }
    }
}

impl UnsignedCheckedIlog2 for usize {
    fn checked_ilog2(self) -> Option<u32> {
        match NonZero::new(self) {
            Some(x) => Some(x.ilog2()),
            None => None,
        }
    }
}

