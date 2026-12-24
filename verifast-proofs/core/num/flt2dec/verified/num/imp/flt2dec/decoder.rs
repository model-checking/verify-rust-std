//! Decodes a floating-point value into individual parts and error ranges.

use crate::num::FpCategory;
use crate::num::imp::FloatExt;

/// Decoded unsigned finite value, such that:
///
/// - The original value equals to `mant * 2^exp`.
///
/// - Any number from `(mant - minus) * 2^exp` to `(mant + plus) * 2^exp` will
///   round to the original value. The range is inclusive only when
///   `inclusive` is `true`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Decoded {
    /// The scaled mantissa.
    pub mant: u64,
    /// The lower error range.
    pub minus: u64,
    /// The upper error range.
    pub plus: u64,
    /// The shared exponent in base 2.
    pub exp: i16,
    /// True when the error range is inclusive.
    ///
    /// In IEEE 754, this is true when the original mantissa was even.
    pub inclusive: bool,
}

/// Decoded unsigned value.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum FullDecoded {
    /// Not-a-number.
    Nan,
    /// Infinities, either positive or negative.
    Infinite,
    /// Zero, either positive or negative.
    Zero,
    /// Finite numbers with further decoded fields.
    Finite(Decoded),
}

/// A floating point type which can be `decode`d.
pub trait DecodableFloat: FloatExt + Copy {
    /// The minimum positive normalized value.
    fn min_pos_norm_value() -> Self;
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t) &*& <Self>.own(t, result);
    //@ on_unwind_ens thread_token(t);
}

#[cfg(target_has_reliable_f16)]
impl DecodableFloat for f16 {
    fn min_pos_norm_value() -> Self
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t) &*& <f16>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        f16::MIN_POSITIVE
    }
}

impl DecodableFloat for f32 {
    fn min_pos_norm_value() -> Self
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t) &*& <f32>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        f32::MIN_POSITIVE
    }
}

impl DecodableFloat for f64 {
    fn min_pos_norm_value() -> Self
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t) &*& <f64>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        f64::MIN_POSITIVE
    }
}

/// Returns a sign (true when negative) and `FullDecoded` value
/// from given floating point number.
pub fn decode<T: DecodableFloat>(v: T) -> (/*negative?*/ bool, FullDecoded)
//@ req thread_token(?t) &*& t == currentThread &*& <T>.own(t, v);
//@ ens thread_token(t) &*& <(bool, FullDecoded)>.own(t, result);
//@ on_unwind_ens thread_token(t);
{
    // `v` is used twice. T is Copy (`DecodableFloat: FloatExt + Copy`), so its ownership can be duplicated.
    //@ own_Copy_dup::<T>(t, v);
    // After a panic in integer_decode, the ownership of `v` for classify is left.
    //@ on_unwind { leak <T>.own(t, v); }
    let (mant, exp, sign) = v.integer_decode();
    //@ leak <(u64, i16, i8)>.own(t, _);
    let even = (mant & 1) == 0;
    let decoded = match v.classify() {
        FpCategory::Nan => {
            //@ leak <std::num::FpCategory>.own(t, _);
            FullDecoded::Nan
        }
        FpCategory::Infinite => {
            //@ leak <std::num::FpCategory>.own(t, _);
            FullDecoded::Infinite
        }
        FpCategory::Zero => {
            //@ leak <std::num::FpCategory>.own(t, _);
            FullDecoded::Zero
        }
        FpCategory::Subnormal => {
            //@ leak <std::num::FpCategory>.own(t, _);
            // neighbors: (mant - 2, exp) -- (mant, exp) -- (mant + 2, exp)
            // Float::integer_decode always preserves the exponent,
            // so the mantissa is scaled for subnormals.
            FullDecoded::Finite(Decoded { mant, minus: 1, plus: 1, exp, inclusive: even })
        }
        FpCategory::Normal => {
            //@ leak <std::num::FpCategory>.own(t, _);
            let minnorm = <T as DecodableFloat>::min_pos_norm_value().integer_decode();
            //@ leak <(u64, i16, i8)>.own(t, _);
            if mant == minnorm.0 {
                // neighbors: (maxmant, exp - 1) -- (minnormmant, exp) -- (minnormmant + 1, exp)
                // where maxmant = minnormmant * 2 - 1
                FullDecoded::Finite(Decoded {
                    mant: mant << 2,
                    minus: 1,
                    plus: 2,
                    exp: exp - 2,
                    inclusive: even,
                })
            } else {
                // neighbors: (mant - 1, exp) -- (mant, exp) -- (mant + 1, exp)
                FullDecoded::Finite(Decoded {
                    mant: mant << 1,
                    minus: 1,
                    plus: 1,
                    exp: exp - 1,
                    inclusive: even,
                })
            }
        }
    };
    let result = (sign < 0, decoded);
    /*@
    match decoded {
        FullDecoded::Finite(d) => {
            close u64_own(t, d.mant);
            close u64_own(t, d.minus);
            close u64_own(t, d.plus);
            close i16_own(t, d.exp);
            close bool_own(t, d.inclusive);
            close <Decoded>.own(t, d);
        }
        FullDecoded::Nan => {}
        FullDecoded::Infinite => {}
        FullDecoded::Zero => {}
    }
    @*/
    //@ close <FullDecoded>.own(t, decoded);
    //@ close bool_own(t, result.0);
    //@ close_tuple_2_own::<bool, FullDecoded>(t, result);
    result
}
