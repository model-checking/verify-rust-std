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

define_unsigned_ilog10! {
    u8 => u8_impl,
    u16 => u16_impl,
    u32 => u32_impl,
    u64 => u64_impl,
    u128 => u128_impl,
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

define_signed_ilog10! {
    i8 => u8_impl,
    i16 => u16_impl,
    i32 => u32_impl,
    i64 => u64_impl,
    i128 => u128_impl,
}

/// Instantiate this panic logic once, rather than for all the ilog methods
/// on every single primitive type.
#[cold]
#[track_caller]
pub(in crate::num) const fn panic_for_nonpositive_argument() -> ! {
    panic!("argument of integer logarithm must be positive")
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    #![allow(missing_docs)]

    use crate::kani;
    use crate::num::NonZero;

    const POW10: [u128; 39] = [
        1,
        10,
        100,
        1_000,
        10_000,
        100_000,
        1_000_000,
        10_000_000,
        100_000_000,
        1_000_000_000,
        10_000_000_000,
        100_000_000_000,
        1_000_000_000_000,
        10_000_000_000_000,
        100_000_000_000_000,
        1_000_000_000_000_000,
        10_000_000_000_000_000,
        100_000_000_000_000_000,
        1_000_000_000_000_000_000,
        10_000_000_000_000_000_000,
        100_000_000_000_000_000_000,
        1_000_000_000_000_000_000_000,
        10_000_000_000_000_000_000_000,
        100_000_000_000_000_000_000_000,
        1_000_000_000_000_000_000_000_000,
        10_000_000_000_000_000_000_000_000,
        100_000_000_000_000_000_000_000_000,
        1_000_000_000_000_000_000_000_000_000,
        10_000_000_000_000_000_000_000_000_000,
        100_000_000_000_000_000_000_000_000_000,
        1_000_000_000_000_000_000_000_000_000_000,
        10_000_000_000_000_000_000_000_000_000_000,
        100_000_000_000_000_000_000_000_000_000_000,
        1_000_000_000_000_000_000_000_000_000_000_000,
        10_000_000_000_000_000_000_000_000_000_000_000,
        100_000_000_000_000_000_000_000_000_000_000_000,
        1_000_000_000_000_000_000_000_000_000_000_000_000,
        10_000_000_000_000_000_000_000_000_000_000_000_000,
        100_000_000_000_000_000_000_000_000_000_000_000_000,
    ];

    // Non-circular mathematical upper bounds: floor(log10(T::MAX)).
    #[cfg(target_pointer_width = "16")]
    const USIZE_MAX_ILOG10: u32 = 4;
    #[cfg(target_pointer_width = "32")]
    const USIZE_MAX_ILOG10: u32 = 9;
    #[cfg(target_pointer_width = "64")]
    const USIZE_MAX_ILOG10: u32 = 19;

    #[cfg(target_pointer_width = "16")]
    const ISIZE_MAX_ILOG10: u32 = 4;
    #[cfg(target_pointer_width = "32")]
    const ISIZE_MAX_ILOG10: u32 = 9;
    #[cfg(target_pointer_width = "64")]
    const ISIZE_MAX_ILOG10: u32 = 18;

    #[inline(always)]
    fn check_ilog10_spec(val: u128, r: u32, max_r: u32) {
        assert!(r <= max_r);
        assert!(POW10[r as usize] <= val);
        if r < 38 {
            assert!(val < POW10[r as usize + 1]);
        }
    }

    #[inline(always)]
    fn check_ilog2_spec(val: u128, r: u32, bits: u32) {
        assert!(r < bits);
        assert!((1u128 << r) <= val);
        if r + 1 < bits {
            assert!(val < (1u128 << (r + 1)));
        }
    }

    #[kani::proof]
    pub fn verify_ilog_helpers_u8_lt5() {
        let v8: u8 = kani::any();
        if v8 > 0 {
            check_ilog10_spec(v8 as u128, super::u8_impl(v8), 2);
        }
        kani::cover(v8 == 1, "u8_impl min positive");
        kani::cover(v8 == 9, "u8_impl upper 0");
        kani::cover(v8 == 10, "u8_impl lower 1");
        kani::cover(v8 == 99, "u8_impl upper 1");
        kani::cover(v8 == 100, "u8_impl lower 2");
        kani::cover(v8 == u8::MAX, "u8_impl max");

        let lt5: u32 = kani::any();
        if lt5 > 0 && lt5 < 100_000 {
            check_ilog10_spec(lt5 as u128, super::less_than_5(lt5), 4);
        }
        kani::cover(lt5 == 1, "less_than_5 min positive");
        kani::cover(lt5 == 9, "less_than_5 upper 0");
        kani::cover(lt5 == 10, "less_than_5 lower 1");
        kani::cover(lt5 == 99, "less_than_5 upper 1");
        kani::cover(lt5 == 100, "less_than_5 lower 2");
        kani::cover(lt5 == 999, "less_than_5 upper 2");
        kani::cover(lt5 == 1_000, "less_than_5 lower 3");
        kani::cover(lt5 == 9_999, "less_than_5 upper 3");
        kani::cover(lt5 == 10_000, "less_than_5 lower 4");
        kani::cover(lt5 == 99_999, "less_than_5 max");
    }

    #[kani::proof]
    pub fn verify_ilog_helper_u16() {
        let v16: u16 = kani::any();
        if v16 > 0 {
            check_ilog10_spec(v16 as u128, super::u16_impl(v16), 4);
        }
        kani::cover(v16 == 1, "u16_impl min positive");
        kani::cover(v16 == 9_999, "u16_impl upper 3");
        kani::cover(v16 == 10_000, "u16_impl lower 4");
        kani::cover(v16 == u16::MAX, "u16_impl max");
    }

    #[kani::proof]
    pub fn verify_ilog_helper_u32() {
        let v32: u32 = kani::any();
        if v32 > 0 {
            check_ilog10_spec(v32 as u128, super::u32_impl(v32), 9);
        }
        kani::cover(v32 == 1, "u32_impl min positive");
        kani::cover(v32 == 99_999, "u32_impl below div branch");
        kani::cover(v32 == 100_000, "u32_impl enters div branch");
        kani::cover(v32 == 1_000_000_000, "u32_impl 10^9");
        kani::cover(v32 == u32::MAX, "u32_impl max");
    }

    #[kani::proof]
    pub fn verify_ilog_helper_u64() {
        let v64: u64 = kani::any();
        if v64 > 0 {
            check_ilog10_spec(v64 as u128, super::u64_impl(v64), 19);
        }
        kani::cover(v64 == 1, "u64_impl min positive");
        kani::cover(v64 == 99_999, "u64_impl below both branches");
        kani::cover(v64 == 100_000, "u64_impl enters 10^5 branch");
        kani::cover(v64 == 9_999_999_999, "u64_impl below 10^10 branch");
        kani::cover(v64 == 10_000_000_000, "u64_impl enters 10^10 branch");
        kani::cover(v64 == u64::MAX, "u64_impl max");
    }

    #[kani::proof]
    pub fn verify_ilog_helper_u128() {
        let v128: u128 = kani::any();
        if v128 > 0 {
            check_ilog10_spec(v128, super::u128_impl(v128), 38);
        }
        kani::cover(v128 == 1, "u128_impl min positive");
        kani::cover(v128 == 9_999_999_999_999_999, "u128_impl below 10^16 branch");
        kani::cover(v128 == 10_000_000_000_000_000, "u128_impl enters 10^16 branch");
        kani::cover(
            v128 == 99_999_999_999_999_999_999_999_999_999_999,
            "u128_impl below 10^32 branch",
        );
        kani::cover(
            v128 == 100_000_000_000_000_000_000_000_000_000_000,
            "u128_impl enters 10^32 branch",
        );
        kani::cover(v128 == u128::MAX, "u128_impl max");
    }

    #[kani::proof]
    pub fn verify_ilog_wrap_u8() {
        let v: u8 = kani::any();
        if let Some(nz) = NonZero::new(v) {
            check_ilog10_spec(v as u128, super::u8(nz), 2);
        }
    }

    #[kani::proof]
    pub fn verify_ilog_wrap_u16() {
        let v: u16 = kani::any();
        if let Some(nz) = NonZero::new(v) {
            check_ilog10_spec(v as u128, super::u16(nz), 4);
        }
    }

    #[kani::proof]
    pub fn verify_ilog_wrap_u32() {
        let v: u32 = kani::any();
        if let Some(nz) = NonZero::new(v) {
            check_ilog10_spec(v as u128, super::u32(nz), 9);
        }
    }

    #[kani::proof]
    pub fn verify_ilog_wrap_u64() {
        let v: u64 = kani::any();
        if let Some(nz) = NonZero::new(v) {
            check_ilog10_spec(v as u128, super::u64(nz), 19);
        }
    }

    #[kani::proof]
    pub fn verify_ilog_wrap_u128() {
        let v: u128 = kani::any();
        if let Some(nz) = NonZero::new(v) {
            check_ilog10_spec(v, super::u128(nz), 38);
        }
    }

    /// Pointer-width soundness for `super::usize`:
    /// `super::usize` selects `super::u16` on 16-bit targets, `super::u32` on 32-bit targets,
    /// and `super::u64` on 64-bit targets. Therefore `val.get() as _` is an exact, lossless
    /// identity-width cast that preserves `!= 0`, so `NonZero::new_unchecked` is sound on
    /// 16-, 32-, and 64-bit targets. The `u16`, `u32`, and `u64` wrappers are independently
    /// verified above.
    #[kani::proof]
    pub fn verify_ilog_wrap_usize() {
        let v: usize = kani::any();
        if let Some(nz) = NonZero::new(v) {
            check_ilog10_spec(v as u128, super::usize(nz), USIZE_MAX_ILOG10);
        }
    }

    #[kani::proof]
    pub fn verify_ilog_wrap_i8() {
        let v: i8 = kani::any();
        match super::i8(v) {
            Some(r) => {
                assert!(v > 0);
                check_ilog10_spec(v as u128, r, 2);
            }
            None => assert!(v <= 0),
        }
    }

    #[kani::proof]
    pub fn verify_ilog_wrap_i16() {
        let v: i16 = kani::any();
        match super::i16(v) {
            Some(r) => {
                assert!(v > 0);
                check_ilog10_spec(v as u128, r, 4);
            }
            None => assert!(v <= 0),
        }
    }

    #[kani::proof]
    pub fn verify_ilog_wrap_i32() {
        let v: i32 = kani::any();
        match super::i32(v) {
            Some(r) => {
                assert!(v > 0);
                check_ilog10_spec(v as u128, r, 9);
            }
            None => assert!(v <= 0),
        }
    }

    #[kani::proof]
    pub fn verify_ilog_wrap_i64() {
        let v: i64 = kani::any();
        match super::i64(v) {
            Some(r) => {
                assert!(v > 0);
                check_ilog10_spec(v as u128, r, 18);
            }
            None => assert!(v <= 0),
        }
    }

    #[kani::proof]
    pub fn verify_ilog_wrap_i128() {
        let v: i128 = kani::any();
        match super::i128(v) {
            Some(r) => {
                assert!(v > 0);
                check_ilog10_spec(v as u128, r, 38);
            }
            None => assert!(v <= 0),
        }
    }

    macro_rules! unsigned_public_harnesses {
        ($($ty:ident, $bits:expr, $max10:expr, $fn_logs:ident, $fn_p2:ident, $fn_p10:ident;)*) => {$(
            #[kani::proof]
            pub fn $fn_logs() {
                let v: $ty = kani::any();
                match v.checked_ilog2() {
                    Some(r) => {
                        assert!(v > 0);
                        check_ilog2_spec(v as u128, r, $bits);
                        assert_eq!(v.ilog2(), r);
                    }
                    None => assert!(v == 0),
                }
                match v.checked_ilog10() {
                    Some(r) => {
                        assert!(v > 0);
                        check_ilog10_spec(v as u128, r, $max10);
                        assert_eq!(v.ilog10(), r);
                    }
                    None => assert!(v == 0),
                }
                if let Some(nz) = NonZero::new(v) {
                    check_ilog2_spec(v as u128, nz.ilog2(), $bits);
                    check_ilog10_spec(v as u128, nz.ilog10(), $max10);
                }
                kani::cover(v == 0, "zero input checked");
                kani::cover(v > 0, "positive input checked");
            }

            #[kani::proof]
            #[kani::should_panic]
            pub fn $fn_p2() {
                let z: $ty = 0;
                let _ = z.ilog2();
            }

            #[kani::proof]
            #[kani::should_panic]
            pub fn $fn_p10() {
                let z: $ty = 0;
                let _ = z.ilog10();
            }
        )*};
    }

    unsigned_public_harnesses! {
        u8, u8::BITS, 2, verify_ilog_pub_u8_logs, verify_ilog_pub_u8_ilog2_zero, verify_ilog_pub_u8_ilog10_zero;
        u16, u16::BITS, 4, verify_ilog_pub_u16_logs, verify_ilog_pub_u16_ilog2_zero, verify_ilog_pub_u16_ilog10_zero;
        u32, u32::BITS, 9, verify_ilog_pub_u32_logs, verify_ilog_pub_u32_ilog2_zero, verify_ilog_pub_u32_ilog10_zero;
        u64, u64::BITS, 19, verify_ilog_pub_u64_logs, verify_ilog_pub_u64_ilog2_zero, verify_ilog_pub_u64_ilog10_zero;
        u128, u128::BITS, 38, verify_ilog_pub_u128_logs, verify_ilog_pub_u128_ilog2_zero, verify_ilog_pub_u128_ilog10_zero;
        usize, usize::BITS, USIZE_MAX_ILOG10, verify_ilog_pub_usize_logs, verify_ilog_pub_usize_ilog2_zero, verify_ilog_pub_usize_ilog10_zero;
    }

    macro_rules! signed_public_harnesses {
        ($($ty:ident, $bits:expr, $max10:expr, $fn_logs:ident, $fn_p2_0:ident, $fn_p2_m1:ident, $fn_p2_min:ident, $fn_p10_0:ident, $fn_p10_m1:ident, $fn_p10_min:ident;)*) => {$(
            #[kani::proof]
            pub fn $fn_logs() {
                let v: $ty = kani::any();
                match v.checked_ilog2() {
                    Some(r) => {
                        assert!(v > 0);
                        check_ilog2_spec(v as u128, r, $bits - 1);
                        assert_eq!(v.ilog2(), r);
                    }
                    None => assert!(v <= 0),
                }
                match v.checked_ilog10() {
                    Some(r) => {
                        assert!(v > 0);
                        check_ilog10_spec(v as u128, r, $max10);
                        assert_eq!(v.ilog10(), r);
                    }
                    None => assert!(v <= 0),
                }
                kani::cover(v == $ty::MIN, "signed MIN checked");
                kani::cover(v == -1, "signed -1 checked");
                kani::cover(v == 0, "signed 0 checked");
                kani::cover(v == 1, "signed 1 checked");
                kani::cover(v == $ty::MAX, "signed MAX checked");
            }

            // Concrete boundary panic checks covering 0, -1, and MIN separately
            // (avoids existential-only false positives with symbolic `should_panic`).
            #[kani::proof]
            #[kani::should_panic]
            pub fn $fn_p2_0() {
                let _ = (0 as $ty).ilog2();
            }

            #[kani::proof]
            #[kani::should_panic]
            pub fn $fn_p2_m1() {
                let _ = (-1 as $ty).ilog2();
            }

            #[kani::proof]
            #[kani::should_panic]
            pub fn $fn_p2_min() {
                let _ = $ty::MIN.ilog2();
            }

            #[kani::proof]
            #[kani::should_panic]
            pub fn $fn_p10_0() {
                let _ = (0 as $ty).ilog10();
            }

            #[kani::proof]
            #[kani::should_panic]
            pub fn $fn_p10_m1() {
                let _ = (-1 as $ty).ilog10();
            }

            #[kani::proof]
            #[kani::should_panic]
            pub fn $fn_p10_min() {
                let _ = $ty::MIN.ilog10();
            }
        )*};
    }

    signed_public_harnesses! {
        i8, i8::BITS, 2, verify_ilog_pub_i8_logs,
            verify_ilog_pub_i8_ilog2_zero, verify_ilog_pub_i8_ilog2_neg1, verify_ilog_pub_i8_ilog2_min,
            verify_ilog_pub_i8_ilog10_zero, verify_ilog_pub_i8_ilog10_neg1, verify_ilog_pub_i8_ilog10_min;
        i16, i16::BITS, 4, verify_ilog_pub_i16_logs,
            verify_ilog_pub_i16_ilog2_zero, verify_ilog_pub_i16_ilog2_neg1, verify_ilog_pub_i16_ilog2_min,
            verify_ilog_pub_i16_ilog10_zero, verify_ilog_pub_i16_ilog10_neg1, verify_ilog_pub_i16_ilog10_min;
        i32, i32::BITS, 9, verify_ilog_pub_i32_logs,
            verify_ilog_pub_i32_ilog2_zero, verify_ilog_pub_i32_ilog2_neg1, verify_ilog_pub_i32_ilog2_min,
            verify_ilog_pub_i32_ilog10_zero, verify_ilog_pub_i32_ilog10_neg1, verify_ilog_pub_i32_ilog10_min;
        i64, i64::BITS, 18, verify_ilog_pub_i64_logs,
            verify_ilog_pub_i64_ilog2_zero, verify_ilog_pub_i64_ilog2_neg1, verify_ilog_pub_i64_ilog2_min,
            verify_ilog_pub_i64_ilog10_zero, verify_ilog_pub_i64_ilog10_neg1, verify_ilog_pub_i64_ilog10_min;
        i128, i128::BITS, 38, verify_ilog_pub_i128_logs,
            verify_ilog_pub_i128_ilog2_zero, verify_ilog_pub_i128_ilog2_neg1, verify_ilog_pub_i128_ilog2_min,
            verify_ilog_pub_i128_ilog10_zero, verify_ilog_pub_i128_ilog10_neg1, verify_ilog_pub_i128_ilog10_min;
        isize, isize::BITS, ISIZE_MAX_ILOG10, verify_ilog_pub_isize_logs,
            verify_ilog_pub_isize_ilog2_zero, verify_ilog_pub_isize_ilog2_neg1, verify_ilog_pub_isize_ilog2_min,
            verify_ilog_pub_isize_ilog10_zero, verify_ilog_pub_isize_ilog10_neg1, verify_ilog_pub_isize_ilog10_min;
    }
}
