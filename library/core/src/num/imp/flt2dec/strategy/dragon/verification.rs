//! Kani checks for Dragon. No arithmetic stubs.
use super::{Big, Decoded, Digit, MAX_SIG_DIGITS, MaybeUninit, format_exact, format_shortest};
use crate::kani;

pub(super) enum Site {
    Initial,
    Loop,
    Exact,
}

pub(super) fn check_sum(sum: &Big, d: &Decoded, site: Site) {
    // Direct calls can contain arbitrary records. Do not assume that a
    // Decoded has the range of a finite built-in float.
    if !(-1076..=970).contains(&d.exp) || d.mant as u128 + d.plus as u128 > 1u128 << 55 {
        return;
    }
    let e = i32::from(d.exp);
    let bits = 64.max(-e).max(e + 55) as usize;
    let width = Digit::BITS as usize;
    let len = (bits + 4).div_ceil(width);
    assert!(sum.digits().len() <= len);
    // Only two limbs can intersect the six bits above the cut.
    let cut = bits - 2;
    let at = cut / width;
    let word = |i| sum.digits().get(i).copied().unwrap_or(0) as u128;
    let high = (word(at) | (word(at + 1) << width)) >> (cut % width);
    let bound = match site {
        Site::Initial => 47,
        Site::Loop => 49,
        Site::Exact => 52,
    };
    assert!(high <= bound);
}

// Keep k constant for the CI solver. The first call straddles the
// tie at 15 + 1 == 16. The second requires a loop rescale.
fn small_input() -> Decoded {
    Decoded {
        mant: 15,
        minus: 1,
        plus: 1,
        exp: -4,
        inclusive: true,
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn shortest_sites() {
    let mut buf = [MaybeUninit::uninit(); MAX_SIG_DIGITS];
    // Split on both tie modes before scaling to keep the loop tractable.
    match kani::any::<u8>() {
        0 => {
            let d = Decoded {
                inclusive: false,
                ..small_input()
            };
            let (digits, k) = format_shortest(&d, &mut buf);
            assert!(digits.len() == 1 && digits[0] == b'9' && k == 0);
            kani::cover(k == 0, "initial fixup rescales");
        }
        1 => {
            let d = Decoded {
                inclusive: true,
                ..small_input()
            };
            let (digits, k) = format_shortest(&d, &mut buf);
            assert!(digits.len() == 1 && digits[0] == b'1' && k == 1);
            kani::cover(k == 1, "initial fixup increments exponent");
        }
        2 => {
            let d = Decoded {
                mant: 19,
                inclusive: false,
                ..small_input()
            };
            let (digits, k) = format_shortest(&d, &mut buf);
            assert!(digits.len() == 2 && digits[0] == b'1' && digits[1] == b'2' && k == 1);
            kani::cover(digits.len() == 2, "exclusive second iteration");
        }
        _ => {
            let d = Decoded {
                mant: 19,
                ..small_input()
            };
            let (digits, k) = format_shortest(&d, &mut buf);
            assert!(digits.len() == 2 && digits[0] == b'1' && digits[1] == b'2' && k == 1);
            kani::cover(digits.len() == 2, "inclusive second iteration");
        }
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn exact_site() {
    let d = small_input();
    // Split on length before doing the division so the solver sees
    // a constant divisor and buffer size on each path.
    match kani::any::<u8>() {
        0 => {
            let (digits, k) = format_exact(&d, &mut [], -1);
            assert!(digits.is_empty() && k == 1);
            kani::cover(k == 1, "nonzero quotient");
        }
        1 => {
            let mut buf = [MaybeUninit::uninit(); 1];
            let (digits, k) = format_exact(&d, &mut buf, -1);
            assert!(digits.len() == 1 && k == 0);
            kani::cover(k == 0, "one byte");
        }
        _ => {
            let mut buf = [MaybeUninit::uninit(); 2];
            let (digits, k) = format_exact(&d, &mut buf, -1);
            assert!(digits.len() == 1 && k == 0);
            kani::cover(k == 0, "zero quotient and rescale");
        }
    }
}

// Force the division loop before the exact addition. The quotient
// floor(2^35 / (2 * 10^10)) is one, so the comparison is an equality.
#[kani::proof]
#[kani::unwind(4)]
fn exact_long() {
    let d = Decoded {
        mant: (1u64 << 35) - 1,
        exp: -35,
        ..small_input()
    };
    let mut buf = [MaybeUninit::uninit(); 10];
    let (digits, k) = format_exact(&d, &mut buf, 2);
    assert!(digits.is_empty() && k == 1);
    kani::cover(k == 1, "quotient after repeated division");
}

// The full-width input is outside the ordinary float envelope. Check the
// actual second addition inside the loop as well as the returned digits.
pub(super) fn last_bit_input(d: &Decoded) -> bool {
    d.exp == -1276 && d.mant == 15 && d.minus == 1 && d.plus == 11 && d.inclusive
}

#[kani::proof]
#[cfg_attr(target_pointer_width = "64", kani::unwind(22))]
#[cfg_attr(not(target_pointer_width = "64"), kani::unwind(42))]
fn last_bit() {
    let mut buf = [MaybeUninit::uninit(); 32];
    let d = Decoded {
        mant: 15,
        minus: 1,
        plus: 11,
        exp: -1276,
        inclusive: true,
    };
    assert!(last_bit_input(&d));
    let (digits, _) = format_shortest(&d, &mut buf);
    assert!(digits.len() == 2);
    kani::cover(digits.len() == 2, "synthetic shortest returned two digits");
}

// Check the production quotient selection for a symbolic one-limb scale.
// Four comparisons suffice because 0 <= mant < 10*scale.
#[kani::proof]
#[kani::unwind(3)]
fn quotient_digit() {
    let s: Digit = kani::any();
    let m: Digit = kani::any();
    kani::assume(s > 0 && s <= Digit::MAX / 10);
    kani::assume(m < 10 * s);
    let mut mant = Big::from_small(m);
    let (digit, rem) = super::div_rem_upto_16(
        &mut mant,
        &Big::from_small(s),
        &Big::from_small(2 * s),
        &Big::from_small(4 * s),
        &Big::from_small(8 * s),
    );
    assert!(digit < 10);
    assert!(rem.digits()[0] < s);
    kani::cover(digit == 9, "largest decimal digit");
}
