use super::estimate_scaling_factor;
use crate::kani;

// Kani induction over high parts. Unit U = 2^(B-2), where
// B = max(64, -e, e+55). See KANI.md for the lifting argument.
const MAX_S: u64 = 4; // S < 5U
const ENTRY: u64 = 49; // M+P < 50U

#[kani::proof]
#[kani::unwind(32)]
fn power_certificate() {
    let mut ten = 1u128;
    let mut twelve = 1u128;
    let mut five = 1u128;
    for _ in 0..31 {
        ten *= 10;
        twelve *= 12;
        five *= 5;
    }
    assert!(ten < 1u128 << 103);
    assert!(twelve > 1u128 << 109);
    assert!(five > 1u128 << (62 + 9));
}

#[kani::proof]
fn estimator_envelope() {
    let e = kani::any::<i16>() as i64;
    let x: u64 = kani::any();
    kani::assume((-1076..=970).contains(&e));
    kani::assume(x > 0 && x <= (1u64 << 55));
    let b = 64 - (x - 1).leading_zeros() as i64;
    let k = estimate_scaling_factor(x, e as i16) as i64;
    let bits = 64i64.max(-e).max(e + 55);
    assert!((-511..=511).contains(&k));
    assert!((64..=1076).contains(&bits));
    // Exponents after raising both sides to the 31st power.
    assert!(31 * (b + e.max(0) - bits) + 103 * (-k).max(0) <= 109);
    assert!(31 * ((-e).max(0) - bits) + 103 * k.max(0) <= 9);
    kani::cover(e == -1075 && x == 3, "smallest subnormal shortest");
    kani::cover(e == 970 && x == (1u64 << 55), "upper endpoints");
}

fn times_ten(high: u64) -> u64 {
    let tail_carry: u64 = kani::any();
    kani::assume(tail_carry <= 9);
    high * 10 + tail_carry
}

#[kani::proof]
fn initial_sites() {
    let s: u64 = kani::any();
    let x: u64 = kani::any(); // floor(xF/U)
    kani::assume(s <= MAX_S && x < 48);
    // Exact: repeated division cannot increase S. Addition carries at most one.
    let quotient: u64 = kani::any();
    kani::assume(quotient <= s);
    let exact = quotient + x + kani::any::<bool>() as u64;
    assert!(exact < 64);
    assert!(x <= ENTRY);
    if kani::any::<bool>() {
        kani::assume(x <= s); // fixup multiplies only when M+P <= S
        assert!(times_ten(x) <= ENTRY);
        kani::cover(x == s && s == MAX_S, "fixup boundary");
    }
}

#[kani::proof]
#[kani::unwind(5)]
fn loop_induction() {
    // Track the high part of the JOINT sum M+P, not the sum of high parts.
    let s: u64 = kani::any();
    let mut sum: u64 = kani::any();
    kani::assume(s <= MAX_S && sum <= ENTRY);
    let before = sum;
    for shift in [3, 2, 1, 0] {
        if kani::any::<bool>() {
            // A successful subtraction removes a nonnegative quantity.
            // The dropped low digits account for scale carry and borrow.
            let carry: u64 = kani::any();
            kani::assume(carry < (1 << shift));
            let delta = (s << shift) + carry + kani::any::<bool>() as u64;
            kani::assume(delta <= sum);
            sum -= delta;
        }
    }
    assert!(sum <= before && sum < 64);
    kani::cover(before == ENTRY && sum == ENTRY, "loop upper boundary");
    // Continuing implies R+P <= S, even with exclusive rounding.
    kani::assume(sum <= s);
    let next = times_ten(sum);
    assert!(next <= ENTRY);
    kani::cover(next == ENTRY, "maximal abstract rescale");
}

#[kani::proof]
fn storage() {
    let bits: u32 = kani::any();
    kani::assume((64..=1076).contains(&bits));
    let w = if kani::any::<bool>() { 32u32 } else { 64 };
    let limit = (bits + 4).div_ceil(w);
    let old: u32 = kani::any();
    let significant: u32 = kani::any();
    kani::assume(old <= limit && significant <= bits + 4);
    let length = old.max(significant.div_ceil(w));
    assert!(length <= limit && limit <= 1080u32.div_ceil(w));
    assert!(limit <= (bits + 16).div_ceil(w) + 1);
    assert!(limit < 1280 / w);
}

// For a variable cut U=2^q, represent the q low bits as digits in
// base 2^32 with a possibly shorter top digit. Check one digit of
// 10*tail + incoming, including the carry bound at the final cut.
#[kani::proof]
fn decimal_carry() {
    let width: u32 = kani::any();
    kani::assume(width > 0 && width <= 32);
    let radix = 1u64 << width;
    let digit: u32 = kani::any();
    let incoming: u8 = kani::any();
    kani::assume((digit as u64) < radix && incoming <= 9);
    let z = 10 * digit as u64 + incoming as u64;
    let out = z >> width;
    assert!(out <= 9);
    assert!(out * radix + (z & (radix - 1)) == z);
    kani::cover(out == 9, "carry nine possible");
}
