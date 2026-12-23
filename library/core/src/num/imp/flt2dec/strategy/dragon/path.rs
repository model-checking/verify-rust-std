use super::estimate_scaling_factor;
use crate::kani;

// Exact interval proof for the synthetic path, in units of 10^383.
// The bounds are scaled by D. No floating point, no assumed path decisions.
#[kani::proof]
#[kani::unwind(128)]
fn synthetic_path() {
    const D: u64 = 10_000_000_000;
    let mant = 15u64;
    let plus = 11u64;
    let exp = -1276i64;
    assert!(estimate_scaling_factor(mant + plus, exp as i16) == -383);

    // 2^1276 / 10^383 = (64/100) * (1024/1000)^127.
    // Round outwards after every multiplication.
    let mut lo = 64 * D / 100;
    let mut hi = lo;
    for _ in 0..127 {
        lo = lo * 1024 / 1000;
        hi = (hi * 1024 + 999) / 1000;
    }
    assert!(lo <= hi);
    // Initial fixup does not multiply by ten. First quotient is 1.
    let m = mant * D;
    let p = plus * D;
    assert!(m + p > hi);
    assert!(hi <= m && m < 2 * lo);
    // R1 = M - S. Neither down nor up, with inclusive rounding.
    let r1_lo = m - hi;
    let r1_hi = m - lo;
    assert!(r1_lo > D && r1_hi + p < lo);

    // Actual second digit is also 1. Show that adding the new
    // upper margin crosses S, and the integer result still fits.
    assert!(10 * r1_lo >= hi && 10 * r1_hi < 2 * lo);
    let r2_lo = 10 * r1_lo - hi;
    let r2_hi = 10 * r1_hi - lo;
    let rescaled = 10 * p;
    assert!(r2_lo + rescaled > hi);
    assert!(rescaled >= 8 * hi); // >= 2^1279 in original units
    assert!(r2_hi + rescaled < 16 * lo); // < 2^1280
    kani::cover(true, "second margin needs bit 1280 and the sum fits");
}
