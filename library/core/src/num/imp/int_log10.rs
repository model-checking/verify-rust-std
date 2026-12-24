//! These functions compute the integer logarithm of their type, assuming
//! that someone has already checked that the value is strictly positive.

use safety::{ensures, requires};

#[cfg(kani)]
use crate::kani;
use crate::num::NonZero;

// 0 < val <= u8::MAX
#[inline]
#[requires(val > 0)]
#[ensures(|log: &u32| is_floor_log(val as u128, 10, *log))]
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
#[requires(0 < val && val < 100_000)]
#[ensures(|log: &u32| is_floor_log(val as u128, 10, *log))]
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
#[requires(val > 0)]
#[ensures(|log: &u32| is_floor_log(val as u128, 10, *log))]
const fn u16_impl(val: u16) -> u32 {
    less_than_5(val as u32)
}

// 0 < val <= u32::MAX
#[inline]
#[requires(val > 0)]
#[ensures(|log: &u32| is_floor_log(old(val) as u128, 10, *log))]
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
#[requires(val > 0)]
#[ensures(|log: &u32| is_floor_log(old(val) as u128, 10, *log))]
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
#[requires(val > 0)]
#[ensures(|log: &u32| is_floor_log(old(val) as u128, 10, *log))]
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
        #[ensures(|log: &u32| is_floor_log(val.get() as u128, 10, *log))]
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
#[ensures(|log: &u32| is_floor_log(val.get() as u128, 10, *log))]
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
        #[ensures(|log: &Option<u32>| match *log {
            Some(log) => val > 0 && is_floor_log(val as u128, 10, log),
            None => val <= 0,
        })]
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

/// Whether `log` is the integer logarithm of `value` in `base` (2 or 10): the greatest `r` with
/// `base^r <= value`. The powers are listed rather than computed, so the specification itself
/// cannot overflow.
#[cfg(kani)]
pub(in crate::num) const fn is_floor_log(value: u128, base: u128, log: u32) -> bool {
    const POWERS_OF_TEN: [u128; 39] = {
        let mut powers = [1u128; 39];
        let mut i = 1;
        while i < powers.len() {
            powers[i] = powers[i - 1] * 10;
            i += 1;
        }
        powers
    };
    let r = log as usize;
    if base == 10 {
        r < POWERS_OF_TEN.len()
            && POWERS_OF_TEN[r] <= value
            && (r + 1 == POWERS_OF_TEN.len() || value < POWERS_OF_TEN[r + 1])
    } else {
        base == 2
            && log < u128::BITS
            && (1u128 << log) <= value
            && (log + 1 == u128::BITS || value < 1u128 << (log + 1))
    }
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify_ilog {
    use super::*;

    macro_rules! floor_log_contract {
        ($($function:ident => $harness:ident,)*) => {$(
            #[kani::proof_for_contract(super::$function)]
            fn $harness() {
                let _ = $function(kani::any());
            }
        )*};
    }

    floor_log_contract! {
        u8_impl => u8_impl_floor_log,
        less_than_5 => less_than_5_floor_log,
        u16_impl => u16_impl_floor_log,
        u32_impl => u32_impl_floor_log,
        u64_impl => u64_impl_floor_log,
        u128_impl => u128_impl_floor_log,
        u8 => u8_floor_log,
        u16 => u16_floor_log,
        u32 => u32_floor_log,
        u64 => u64_floor_log,
        u128 => u128_floor_log,
        usize => usize_floor_log,
        i8 => i8_floor_log,
        i16 => i16_floor_log,
        i32 => i32_floor_log,
        i64 => i64_floor_log,
        i128 => i128_floor_log,
    }

    // `usize` picks `u16` or `u32` on 16- and 32-bit targets, where `val.get() as _` keeps every
    // bit; CI is 64-bit, so these check those branches' `new_unchecked` and result on such values.
    macro_rules! narrow_usize {
        ($($narrow:ident => $harness:ident,)*) => {$(
            #[kani::proof]
            fn $harness() {
                let val: NonZero<usize> = kani::any();
                kani::assume(val.get() <= $narrow::MAX as usize);
                let log = $narrow(unsafe { NonZero::new_unchecked(val.get() as $narrow) });
                kani::assert(
                    is_floor_log(val.get() as u128, 10, log),
                    "the narrow usize branch returns the integer logarithm",
                );
            }
        )*};
    }

    narrow_usize! {
        u16 => usize_as_u16_floor_log,
        u32 => usize_as_u32_floor_log,
    }
}
