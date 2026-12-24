//! One arbitrary digit step, including both exit branches. The arithmetic
//! projections expose every ordering and zero test independently.
use super::{Big, Decoded, Digit, MaybeUninit, Ordering};
use crate::kani;
use crate::num::imp::bignum::Big64x20;
use crate::num::imp::flt2dec;
pub(super) use crate::num::imp::flt2dec::initialized::require;

pub(super) fn induction() -> bool {
    false
}
fn enabled() -> bool {
    true
}

pub(super) fn start(i: &mut usize, bound: usize) -> usize {
    require(0, *i);
    if induction() {
        *i = kani::any();
        kani::assume(*i < bound);
    }
    *i
}

pub(super) fn back_edge(written: usize, next: usize) {
    require(written, next);
    if induction() {
        // The next step is covered by start with an arbitrary index.
        kani::assume(false);
    }
}

fn mul(x: &mut Big, _: Digit) -> &mut Big {
    x
}
fn shift(x: &mut Big, _: usize) -> &mut Big {
    x
}
fn pair<'a>(x: &'a mut Big, _: &Big) -> &'a mut Big {
    x
}
fn zero(_: &Big) -> bool {
    kani::any()
}
fn cmp(_: &Big, _: &Big) -> Ordering {
    match kani::any::<u8>() {
        0 => Ordering::Less,
        1 => Ordering::Equal,
        _ => Ordering::Greater,
    }
}
fn carry(_: &mut [u8]) -> Option<u8> {
    kani::any()
}
// The zero_suffix harness checks the iterator implementation separately.
fn fill(buf: &mut [MaybeUninit<u8>]) {
    flt2dec::scratch::paint(buf, b'0');
}

fn input() -> Decoded {
    Decoded {
        mant: kani::any(),
        minus: kani::any(),
        plus: kani::any(),
        exp: kani::any(),
        inclusive: kani::any(),
    }
}

macro_rules! step {
    ($name:ident, $target:ident $(, $arg:expr)?) => {
        #[kani::proof]
        #[kani::should_panic]
        #[kani::unwind(4)]
        #[kani::stub(induction, enabled)]
        #[kani::stub(super::mul_pow10, shift)]
        #[kani::stub(super::div_2pow10, shift)]
        #[kani::stub(Big64x20::mul_small, mul)]
        #[kani::stub(Big64x20::mul_pow2, shift)]
        #[kani::stub(Big64x20::add, pair)]
        #[kani::stub(Big64x20::sub, pair)]
        #[kani::stub(Big64x20::is_zero, zero)]
        #[kani::stub(<Big64x20 as crate::cmp::Ord>::cmp, cmp)]
        #[kani::stub(flt2dec::round_up, carry)]
        #[kani::stub(super::fill_zeroes, fill)]
        fn $name() {
            flt2dec::scratch::with_buffer(|buf| {
                let (digits, _) = super::$target(&input(), buf $(, $arg)?);
                kani::cover(digits.len() == 828, "full scratch prefix");
                kani::cover(digits.len() > 828, "long direct call");
                kani::cover(digits.len() == 1, "one digit");
            });
        }
    };
}

step!(shortest, format_shortest);
step!(exact, format_exact, kani::any());

#[kani::proof]
#[kani::unwind(34)]
fn zero_suffix() {
    let mut buf = [MaybeUninit::new(0u8); 32];
    let n: usize = kani::any();
    kani::assume(n <= buf.len());
    super::fill_zeroes(&mut buf[..n]);
    let i: usize = kani::any();
    kani::assume(i < buf.len());
    // SAFETY: the entire array was initialized to the sentinel.
    let byte = unsafe { buf[i].assume_init() };
    assert!(byte == if i < n { b'0' } else { 0 });
    kani::cover(n == 32 && i == 31, "last zero");
}

// IterMut is the iterator used by the production for-loop. A nonempty
// suffix yields precisely its first byte and leaves the strictly shorter
// adjacent suffix. Check the production store on that cell.
#[kani::proof]
#[kani::unwind(3)]
fn zero_step() {
    flt2dec::scratch::with_buffer(|buf| {
        let n = buf.len();
        flt2dec::scratch::paint(buf, 0);
        let start = buf.as_mut_ptr();
        let mut iter = (&mut buf[..n]).into_iter();
        match iter.next() {
            None => {
                assert!(n == 0);
                kani::cover(n == 0, "empty suffix");
            }
            Some(c) => {
                assert!(n > 0 && crate::ptr::eq(c, start));
                super::fill_zeroes(crate::slice::from_mut(c));
                // SAFETY: the array was initialized before the store.
                assert!(unsafe { c.assume_init() } == b'0');
                let tail = iter.into_slice();
                assert!(tail.len() == n - 1);
                assert!(tail.as_ptr() == start.wrapping_add(1));
                kani::cover(n == flt2dec::scratch::MAX, "largest allocation");
            }
        }
    });
}
