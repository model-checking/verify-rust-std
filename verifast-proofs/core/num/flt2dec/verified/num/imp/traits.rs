//! Numeric traits used for internal implementations.

#![doc(hidden)]
#![unstable(
    feature = "num_internals",
    reason = "internal routines only exposed for testing",
    issue = "none"
)]

use crate::num::FpCategory;
use crate::{f64, fmt, ops};

/// Lossy `as` casting between two types.
pub trait CastInto<T: Copy>: Copy {
    fn cast(self) -> T;
    //@ req thread_token(?t) &*& t == currentThread &*& <Self>.own(t, self);
    //@ ens thread_token(t) &*& <T>.own(t, result);
    //@ on_unwind_ens thread_token(t);
}

/// Collection of traits that allow us to be generic over integer size.
pub trait Int:
    Sized
    + Clone
    + Copy
    + fmt::Debug
    + ops::Shr<u32, Output = Self>
    + ops::Shl<u32, Output = Self>
    + ops::BitAnd<Output = Self>
    + ops::BitOr<Output = Self>
    + PartialEq
    + CastInto<i16>
{
    const ZERO: Self;
    const ONE: Self;
}

macro_rules! int {
    ($($ty:ty),+) => {
        $(
            impl CastInto<i16> for $ty {
                fn cast(self) -> i16
                //@ req thread_token(?t) &*& t == currentThread &*& <Self>.own(t, self);
                //@ ens thread_token(t) &*& <i16>.own(t, result);
                //@ on_unwind_ens thread_token(t);
                {
                    //@ close i16_own(t, self as i16);
                    self as i16
                }
            }

            impl Int for $ty {
                const ZERO: Self = 0;
                const ONE: Self = 1;
            }
        )+
    }
}

int!(u16, u32, u64);

/// A helper trait to avoid duplicating basically all the conversion code for IEEE floats.
#[doc(hidden)]
pub trait Float:
    Sized
    + ops::Div<Output = Self>
    + ops::Neg<Output = Self>
    + ops::Mul<Output = Self>
    + ops::Add<Output = Self>
    + fmt::Debug
    + PartialEq
    + PartialOrd
    + Default
    + Clone
    + Copy
{
    /// The unsigned integer with the same size as the float
    type Int: Int + Into<u64>;

    /* general constants */

    const INFINITY: Self;
    const NEG_INFINITY: Self;
    const NAN: Self;
    const NEG_NAN: Self;

    /// Bit width of the float
    const BITS: u32;

    /// The number of bits in the significand, *including* the hidden bit.
    const SIG_TOTAL_BITS: u32;

    const EXP_MASK: Self::Int;
    const SIG_MASK: Self::Int;

    /// The number of bits in the significand, *excluding* the hidden bit.
    const SIG_BITS: u32 = Self::SIG_TOTAL_BITS - 1;

    /// Number of bits in the exponent.
    const EXP_BITS: u32 = Self::BITS - Self::SIG_BITS - 1;

    /// The saturated (maximum bitpattern) value of the exponent, i.e. the infinite
    /// representation.
    ///
    /// This shifted fully right, use `EXP_MASK` for the shifted value.
    const EXP_SAT: u32 = (1 << Self::EXP_BITS) - 1;

    /// Signed version of `EXP_SAT` since we convert a lot.
    const INFINITE_POWER: i32 = Self::EXP_SAT as i32;

    /// The exponent bias value. This is also the maximum value of the exponent.
    const EXP_BIAS: u32 = Self::EXP_SAT >> 1;

    /// Minimum exponent value of normal values.
    const EXP_MIN: i32 = -(Self::EXP_BIAS as i32 - 1);

    /// Round-to-even only happens for negative values of q
    /// when q ≥ −4 in the 64-bit case and when q ≥ −17 in
    /// the 32-bit case.
    ///
    /// When q ≥ 0,we have that 5^q ≤ 2m+1. In the 64-bit case,we
    /// have 5^q ≤ 2m+1 ≤ 2^54 or q ≤ 23. In the 32-bit case,we have
    /// 5^q ≤ 2m+1 ≤ 2^25 or q ≤ 10.
    ///
    /// When q < 0, we have w ≥ (2m+1)×5^−q. We must have that w < 2^64
    /// so (2m+1)×5^−q < 2^64. We have that 2m+1 > 2^53 (64-bit case)
    /// or 2m+1 > 2^24 (32-bit case). Hence,we must have 2^53×5^−q < 2^64
    /// (64-bit) and 2^24×5^−q < 2^64 (32-bit). Hence we have 5^−q < 2^11
    /// or q ≥ −4 (64-bit case) and 5^−q < 2^40 or q ≥ −17 (32-bit case).
    ///
    /// Thus we have that we only need to round ties to even when
    /// we have that q ∈ [−4,23](in the 64-bit case) or q∈[−17,10]
    /// (in the 32-bit case). In both cases,the power of five(5^|q|)
    /// fits in a 64-bit word.
    const MIN_EXPONENT_ROUND_TO_EVEN: i32;
    const MAX_EXPONENT_ROUND_TO_EVEN: i32;

    /// Largest decimal exponent for a non-infinite value.
    ///
    /// This is the max exponent in binary converted to the max exponent in decimal. Allows fast
    /// pathing anything larger than `10^LARGEST_POWER_OF_TEN`, which will round to infinity.
    const LARGEST_POWER_OF_TEN: i32 = {
        let largest_pow2 = Self::EXP_BIAS + 1;
        pow2_to_pow10(largest_pow2 as i64) as i32
    };

    /// Smallest decimal exponent for a non-zero value. This allows for fast pathing anything
    /// smaller than `10^SMALLEST_POWER_OF_TEN`, which will round to zero.
    ///
    /// The smallest power of ten is represented by `⌊log10(2^-n / (2^64 - 1))⌋`, where `n` is
    /// the smallest power of two. The `2^64 - 1)` denominator comes from the number of values
    /// that are representable by the intermediate storage format. I don't actually know _why_
    /// the storage format is relevant here.
    ///
    /// The values may be calculated using the formula. Unfortunately we cannot calculate them at
    /// compile time since intermediates exceed the range of an `f64`.
    const SMALLEST_POWER_OF_TEN: i32;

    /// Returns the category that this number falls into.
    fn classify(self) -> FpCategory;
    //@ req thread_token(?t) &*& t == currentThread &*& <Self>.own(t, self);
    //@ ens thread_token(t) &*& <std::num::FpCategory>.own(t, result);
    //@ on_unwind_ens thread_token(t);

    /// Transmute to the integer representation
    fn to_bits(self) -> Self::Int;
    //@ req thread_token(?t) &*& t == currentThread &*& <Self>.own(t, self);
    //@ ens thread_token(t) &*& < <Self as Float>::Int>.own(t, result);
    //@ on_unwind_ens thread_token(t);
}

/// Items that ideally would be on `Float`, but don't apply to all float types because they
/// rely on the mantissa fitting into a `u64` (which isn't true for `f128`).
#[doc(hidden)]
pub trait FloatExt: Float {
    /// Performs a raw transmutation from an integer.
    fn from_u64_bits(v: u64) -> Self;

    /// Returns the mantissa, exponent and sign as integers.
    ///
    /// This returns `(m, p, s)` such that `s * m * 2^p` represents the original float. For 0, the
    /// exponent will be `-(EXP_BIAS + SIG_BITS)`, which is the minimum subnormal power. For
    /// infinity or NaN, the exponent will be `EXP_SAT - EXP_BIAS - SIG_BITS`.
    ///
    /// If subnormal, the mantissa will be shifted one bit to the left. Otherwise, it is returned
    /// with the explicit bit set but otherwise unshifted
    ///
    /// `s` is only ever +/-1.
    fn integer_decode(self) -> (u64, i16, i8)
    //@ req thread_token(?t) &*& t == currentThread &*& <Self>.own(t, self);
    //@ ens thread_token(t) &*& <(u64, i16, i8)>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        let bits = self.to_bits();
        // `bits` is used three times. It is of a Copy type (`Self::Int: Int`, and `Int: Copy`), so its ownership can be duplicated.
        //@ own_Copy_dup::< <Self as Float>::Int>(t, bits);
        let sign: i8 = if int_eq__VeriFast_wrapper(shr__VeriFast_wrapper(bits, Self::BITS - 1), Self::Int::ZERO) { 1 } else { -1 };
        //@ own_Copy_dup::< <Self as Float>::Int>(t, bits);
        let mut exponent: i16 = shr__VeriFast_wrapper(and__VeriFast_wrapper(bits, Self::EXP_MASK), Self::SIG_BITS).cast();
        // `|` with `<<` is one wrapper, which drops its first operand if the `<<` panics.
        let mantissa = if exponent == 0 {
            shl__VeriFast_wrapper(and__VeriFast_wrapper(bits, Self::SIG_MASK), 1)
        } else {
            or_shl__VeriFast_wrapper(and__VeriFast_wrapper(bits, Self::SIG_MASK), Self::Int::ONE, Self::SIG_BITS)
        };
        // Exponent bias + mantissa shift
        exponent -= (Self::EXP_BIAS + Self::SIG_BITS) as i16;
        let result = (mantissa.into(), exponent, sign);
        //@ close i16_own(t, result.1);
        //@ close i8_own(t, result.2);
        //@ close_tuple_3_own::<u64, i16, i8>(t, result);
        result
    }
}

// Operations of `FloatExt::integer_decode`'s default body, one each. They have no unsafe code. The refinement checker inlines them
// (`__VeriFast_wrapper`), so what is checked is the original sequence of operations. Each names an operand that is a temporary in
// the original, so that the proof can close its own (the `u32` of a shift) or share it for `==`.
fn shr__VeriFast_wrapper<I: ops::Shr<u32, Output = I>>(x: I, n: u32) -> I
//@ req thread_token(?t) &*& t == currentThread &*& <I>.own(t, x);
//@ ens thread_token(t) &*& <I>.own(t, result);
//@ on_unwind_ens thread_token(t);
{
    //@ close u32_own(t, n);
    x >> n
}

fn shl__VeriFast_wrapper<I: ops::Shl<u32, Output = I>>(x: I, n: u32) -> I
//@ req thread_token(?t) &*& t == currentThread &*& <I>.own(t, x);
//@ ens thread_token(t) &*& <I>.own(t, result);
//@ on_unwind_ens thread_token(t);
{
    //@ close u32_own(t, n);
    x << n
}

fn and__VeriFast_wrapper<I: ops::BitAnd<Output = I>>(x: I, y: I) -> I
//@ req thread_token(?t) &*& t == currentThread &*& <I>.own(t, x) &*& <I>.own(t, y);
//@ ens thread_token(t) &*& <I>.own(t, result);
//@ on_unwind_ens thread_token(t);
{
    x & y
}

// `x | (one << n)`. If the `<<` panics, x is dropped (I need not be Copy), which takes its ownership.
fn or_shl__VeriFast_wrapper<I: ops::BitOr<Output = I> + ops::Shl<u32, Output = I>>(x: I, one: I, n: u32) -> I
//@ req thread_token(?t) &*& t == currentThread &*& <I>.own(t, x) &*& <I>.own(t, one);
//@ ens thread_token(t) &*& <I>.own(t, result);
//@ on_unwind_ens thread_token(t);
{
    //@ close u32_own(t, n);
    x | (one << n)
}

// `mut`: VeriFast keeps x and y in memory, so that their borrows can be tracked (an immutable local of a Copy type is not in memory
// before `&x`). The body never mutates them, so the refinement checker treats them as not `mut` (ignore_unneeded_mut_of_params).
// `Copy`: x and y are not dropped.
fn int_eq__VeriFast_wrapper<I: PartialEq + Copy>(mut x: I, mut y: I) -> bool
//@ req thread_token(?t) &*& t == currentThread &*& <I>.own(t, x) &*& <I>.own(t, y);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    // `&x` and `&y` are new shared references (create_ref), each shared for a lifetime of its own.
    //@ let k1 = begin_lifetime();
    //@ let k2 = begin_lifetime();
    //@ produce_type_interp::<I>();
    //@ close_full_borrow_content::<I>(t, &x);
    //@ borrow(k1, <I>.full_borrow_content(t, &x));
    //@ share_full_borrow::<I>(k1, t, &x);
    //@ close_full_borrow_content::<I>(t, &y);
    //@ borrow(k2, <I>.full_borrow_content(t, &y));
    //@ share_full_borrow::<I>(k2, t, &y);
    //@ let px = precreate_ref(&x);
    //@ init_ref_share::<I>(k1, t, px);
    //@ let py = precreate_ref(&y);
    //@ init_ref_share::<I>(k2, t, py);
    //@ leak type_interp::<I>();
    //@ let fx = open_frac_borrow(k1, ref_initialized_(px), 1/2);
    //@ open [fx]ref_initialized_::<I>(px)();
    //@ let fy = open_frac_borrow(k2, ref_initialized_(py), 1/2);
    //@ open [fy]ref_initialized_::<I>(py)();
    let r;
    {
        //@ let_lft 'a = k1;
        {
            //@ let_lft 'b = k2;
            // After a panic in `eq`, the loans end and x and y are back; their ownership is given up. Below: `x == y`, written as the call it
            // stands for, so that the lifetimes can be named (refinement checker: the same MIR).
            /*@
            on_unwind {
                close [fx]ref_initialized_::<I>(px)();
                close_frac_borrow(fx, ref_initialized_(px));
                close [fy]ref_initialized_::<I>(py)();
                close_frac_borrow(fy, ref_initialized_(py));
                end_lifetime(k1);
                end_lifetime(k2);
                borrow_end(k1, <I>.full_borrow_content(t, &x));
                open_full_borrow_content::<I>(t, &x);
                borrow_end(k2, <I>.full_borrow_content(t, &y));
                open_full_borrow_content::<I>(t, &y);
                leak <I>.own(t, _) &*& <I>.own(t, _);
            }
            @*/
            r = <I as PartialEq>::eq/*@::<I, I, 'a, 'b>@*/(&x, &y);
        }
    }
    //@ close [fx]ref_initialized_::<I>(px)();
    //@ close_frac_borrow(fx, ref_initialized_(px));
    //@ close [fy]ref_initialized_::<I>(py)();
    //@ close_frac_borrow(fy, ref_initialized_(py));
    //@ end_lifetime(k1);
    //@ end_lifetime(k2);
    //@ borrow_end(k1, <I>.full_borrow_content(t, &x));
    //@ open_full_borrow_content::<I>(t, &x);
    //@ borrow_end(k2, <I>.full_borrow_content(t, &y));
    //@ open_full_borrow_content::<I>(t, &y);
    //@ leak <I>.own(t, _) &*& <I>.own(t, _);
    r
}

/// Solve for `b` in `10^b = 2^a`
const fn pow2_to_pow10(a: i64) -> i64 {
    let res = (a as f64) / f64::consts::LOG2_10;
    res as i64
}

#[cfg(target_has_reliable_f16)]
impl Float for f16 {
    type Int = u16;

    const INFINITY: Self = Self::INFINITY;
    const NEG_INFINITY: Self = Self::NEG_INFINITY;
    const NAN: Self = Self::NAN;
    const NEG_NAN: Self = -Self::NAN;

    const BITS: u32 = 16;
    const SIG_TOTAL_BITS: u32 = Self::MANTISSA_DIGITS;
    const EXP_MASK: Self::Int = Self::EXPONENT_MASK;
    const SIG_MASK: Self::Int = Self::MANTISSA_MASK;

    const MIN_EXPONENT_ROUND_TO_EVEN: i32 = -22;
    const MAX_EXPONENT_ROUND_TO_EVEN: i32 = 5;
    const SMALLEST_POWER_OF_TEN: i32 = -27;

    fn to_bits(self) -> Self::Int
    //@ req thread_token(?t) &*& t == currentThread &*& <f16>.own(t, self);
    //@ ens thread_token(t) &*& < <f16 as Float>::Int>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        self.to_bits()
    }

    fn classify(self) -> FpCategory
    //@ req thread_token(?t) &*& t == currentThread &*& <f16>.own(t, self);
    //@ ens thread_token(t) &*& <std::num::FpCategory>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        self.classify()
    }
}

#[cfg(target_has_reliable_f16)]
impl FloatExt for f16 {
    #[inline]
    fn from_u64_bits(v: u64) -> Self {
        Self::from_bits((v & 0xFFFF) as u16)
    }
}

impl Float for f32 {
    type Int = u32;

    const INFINITY: Self = f32::INFINITY;
    const NEG_INFINITY: Self = f32::NEG_INFINITY;
    const NAN: Self = f32::NAN;
    const NEG_NAN: Self = -f32::NAN;

    const BITS: u32 = 32;
    const SIG_TOTAL_BITS: u32 = Self::MANTISSA_DIGITS;
    const EXP_MASK: Self::Int = Self::EXPONENT_MASK;
    const SIG_MASK: Self::Int = Self::MANTISSA_MASK;

    const MIN_EXPONENT_ROUND_TO_EVEN: i32 = -17;
    const MAX_EXPONENT_ROUND_TO_EVEN: i32 = 10;
    const SMALLEST_POWER_OF_TEN: i32 = -65;

    fn to_bits(self) -> Self::Int
    //@ req thread_token(?t) &*& t == currentThread &*& <f32>.own(t, self);
    //@ ens thread_token(t) &*& < <f32 as Float>::Int>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        self.to_bits()
    }

    fn classify(self) -> FpCategory
    //@ req thread_token(?t) &*& t == currentThread &*& <f32>.own(t, self);
    //@ ens thread_token(t) &*& <std::num::FpCategory>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        self.classify()
    }
}

impl FloatExt for f32 {
    #[inline]
    fn from_u64_bits(v: u64) -> Self {
        f32::from_bits((v & 0xFFFFFFFF) as u32)
    }
}

impl Float for f64 {
    type Int = u64;

    const INFINITY: Self = Self::INFINITY;
    const NEG_INFINITY: Self = Self::NEG_INFINITY;
    const NAN: Self = Self::NAN;
    const NEG_NAN: Self = -Self::NAN;

    const BITS: u32 = 64;
    const SIG_TOTAL_BITS: u32 = Self::MANTISSA_DIGITS;
    const EXP_MASK: Self::Int = Self::EXPONENT_MASK;
    const SIG_MASK: Self::Int = Self::MANTISSA_MASK;

    const MIN_EXPONENT_ROUND_TO_EVEN: i32 = -4;
    const MAX_EXPONENT_ROUND_TO_EVEN: i32 = 23;
    const SMALLEST_POWER_OF_TEN: i32 = -342;

    fn to_bits(self) -> Self::Int
    //@ req thread_token(?t) &*& t == currentThread &*& <f64>.own(t, self);
    //@ ens thread_token(t) &*& < <f64 as Float>::Int>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        self.to_bits()
    }

    fn classify(self) -> FpCategory
    //@ req thread_token(?t) &*& t == currentThread &*& <f64>.own(t, self);
    //@ ens thread_token(t) &*& <std::num::FpCategory>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        self.classify()
    }
}

impl FloatExt for f64 {
    #[inline]
    fn from_u64_bits(v: u64) -> Self {
        f64::from_bits(v)
    }
}
