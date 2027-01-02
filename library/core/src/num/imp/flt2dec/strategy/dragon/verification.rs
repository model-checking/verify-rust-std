//! Whole calls with the real arithmetic on valid inputs. No stubs and no
//! induction, so these must also be free of panics.
use super::{Decoded, MAX_SIG_DIGITS, MaybeUninit, format_exact, format_shortest};
use crate::kani;

// Keep k constant for the CI solver. The first call straddles the
// tie at 15 + 1 == 16. The second requires a loop rescale.
fn small_input() -> Decoded {
    Decoded { mant: 15, minus: 1, plus: 1, exp: -4, inclusive: true }
}

#[kani::proof]
#[kani::unwind(4)]
fn shortest_sites() {
    let mut buf = [MaybeUninit::uninit(); MAX_SIG_DIGITS];
    // Split on both tie modes before scaling to keep the loop tractable.
    match kani::any::<u8>() {
        0 => {
            let d = Decoded { inclusive: false, ..small_input() };
            let (digits, k) = format_shortest(&d, &mut buf);
            assert!(digits.len() == 1 && digits[0] == b'9' && k == 0);
            kani::cover(k == 0, "initial fixup rescales");
        }
        1 => {
            let d = Decoded { inclusive: true, ..small_input() };
            let (digits, k) = format_shortest(&d, &mut buf);
            assert!(digits.len() == 1 && digits[0] == b'1' && k == 1);
            kani::cover(k == 1, "initial fixup increments exponent");
        }
        2 => {
            let d = Decoded { mant: 19, inclusive: false, ..small_input() };
            let (digits, k) = format_shortest(&d, &mut buf);
            assert!(digits.len() == 2 && digits[0] == b'1' && digits[1] == b'2' && k == 1);
            kani::cover(digits.len() == 2, "exclusive second iteration");
        }
        _ => {
            let d = Decoded { mant: 19, ..small_input() };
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
    let d = Decoded { mant: (1u64 << 35) - 1, exp: -35, ..small_input() };
    let mut buf = [MaybeUninit::uninit(); 10];
    let (digits, k) = format_exact(&d, &mut buf, 2);
    assert!(digits.is_empty() && k == 1);
    kani::cover(k == 1, "quotient after repeated division");
}
