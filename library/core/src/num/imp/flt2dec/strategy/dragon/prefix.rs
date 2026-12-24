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

// Shortest includes the full buffer at the next store. Exact gets only
// i < len from Range. Beyond exact_digits' 20 digits the argument uses
// Range and IterMut semantics (range_step and zero_step).
pub(super) fn start(i: &mut usize, bound: usize) -> usize {
    flt2dec::initialized::check(0, *i);
    if induction() {
        *i = kani::any();
        kani::assume(*i <= bound);
    }
    *i
}

pub(super) fn back_edge(written: usize, next: usize, bound: usize) {
    // Establish the initialized prefix required by the next step before
    // cutting this path. The next step needs no other digit history.
    flt2dec::initialized::check(written, next);
    flt2dec::initialized::check(bound, next);
    if induction() {
        // The next step is covered by start with an arbitrary index.
        kani::assume(false);
    }
}

// The arbitrary digit boundary chosen by start also covers the first
// iteration of every nonempty suffix with written == i.
//
// SAFETY: the caller just initialized c at base + written with ASCII zero.
pub(super) unsafe fn zero_cell(
    c: &MaybeUninit<u8>,
    base: *const MaybeUninit<u8>,
    written: &mut usize,
    len: usize,
) {
    // SAFETY: check the address and store even under should_panic.
    unsafe {
        crate::hint::assert_unchecked(
            *written < len && crate::ptr::eq(c, base.wrapping_add(*written)),
        );
        crate::hint::assert_unchecked(c.assume_init() == b'0');
    }
    *written = flt2dec::initialized::after(*written, *written, 1);
    if induction() && *written < len {
        // The next suffix starts at the checked prefix boundary. On the
        // last cell let next() run and check the prefix at the return.
        kani::assume(false);
    }
    if *written == len {
        reached(Event::LastZero);
    }
}

// Points that the step harnesses must reach. They substitute covers for
// this hook. One hook keeps the number of stub attributes within the
// compiler's expansion limit.
pub(super) enum Event {
    Store { full: bool },
    Carry { empty: bool },
    LastZero,
    ZeroReturn { after_digits: bool },
    Round(Ordering),
}
pub(super) fn reached(_: Event) {}

// bignum.rs contains no unsafe code. mul, shift and pair preserve the
// receiver identity of the arithmetic operations, including the power
// helpers. Their numeric effects are immaterial here because every later
// observation (zero or cmp below) is independently arbitrary.
fn mul(x: &mut Big, _: Digit) -> &mut Big {
    x
}
fn shift(x: &mut Big, _: usize) -> &mut Big {
    x
}
fn pair<'a>(x: &'a mut Big, _: &Big) -> &'a mut Big {
    x
}
// Both outcomes are possible regardless of the discarded arithmetic.
fn zero(_: &Big) -> bool {
    kani::any()
}
// Include every ordering even when inconsistent with earlier comparisons.
fn cmp(_: &Big, _: &Big) -> Ordering {
    match kani::any::<u8>() {
        0 => Ordering::Less,
        1 => Ordering::Equal,
        _ => Ordering::Greater,
    }
}
// round_up makes safe writes inside an initialized slice. Neither formatter
// inspects the changed bytes again for control flow. Allow any Option<u8>.
fn carry(digits: &mut [u8]) -> Option<u8> {
    flt2dec::initialized::check_slice(digits);
    kani::any()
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

fn cover_shortest(event: Event) {
    match event {
        Event::Store { full } => kani::cover(full, "full buffer at shortest store"),
        Event::Carry { .. } => kani::cover(true, "shortest carry store"),
        _ => {}
    }
}
fn cover_exact(event: Event) {
    match event {
        Event::Carry { empty } => {
            kani::cover(empty, "exact carry into empty prefix");
            kani::cover(!empty, "exact carry after digits");
        }
        Event::LastZero => kani::cover(true, "last zero cell"),
        Event::ZeroReturn { after_digits } => {
            kani::cover(after_digits, "zero return after digit prefix")
        }
        Event::Round(order) => kani::cover(order == Ordering::Equal, "odd tie"),
        Event::Store { .. } => {}
    }
}

// The paint byte is arbitrary independently of the digit and carry choices.
// Both digit slots are untouched at step entry. Both carry slots are beyond
// the digit prefix and the slice passed to round_up. Even the exact tie test
// reads only the preceding digit. Thus one repeated byte admits a mismatch
// at each intended slot if a store lands elsewhere.

// These steps cover builds with overflow checks and debug assertions.
// Without them, wrapping changes digits, branches and len (including
// (k - limit) as usize in dragon.rs). Stores and subslices remain bounds-checked,
// and the cursor advances only after a store.
macro_rules! step {
    ($name:ident, $target:ident, $cover:ident $(, $arg:expr)?) => {
        #[kani::proof]
        #[kani::should_panic]
        #[kani::unwind(4)]
        #[kani::stub(induction, enabled)]
        #[kani::stub(reached, $cover)]
        #[kani::stub(super::mul_pow10, shift)]
        #[kani::stub(super::div_2pow10, shift)]
        #[kani::stub(Big64x20::mul_small, mul)]
        #[kani::stub(Big64x20::mul_pow2, shift)]
        #[kani::stub(Big64x20::add, pair)]
        #[kani::stub(Big64x20::sub, pair)]
        #[kani::stub(Big64x20::is_zero, zero)]
        #[kani::stub(<Big64x20 as crate::cmp::Ord>::cmp, cmp)]
        #[kani::stub(flt2dec::round_up, carry)]
        fn $name() {
            flt2dec::scratch::with_buffer(|buf| {
                let start = buf.as_ptr().cast();
                let capacity = buf.len();
                let (digits, _) = super::$target(&input(), buf $(, $arg)?);
                flt2dec::initialized::check_return(start, capacity, digits);
                kani::cover(digits.len() == 828, "full scratch prefix");
                kani::cover(digits.len() > 828, "long direct call");
                kani::cover(digits.len() == 1, "one digit");
            });
        }
    };
}

step!(shortest, format_shortest, cover_shortest);
step!(exact, format_exact, cover_exact, kani::any());

#[kani::proof]
fn range_step() {
    let len: usize = kani::any();
    assert!((len..len).next().is_none());
    let i: usize = kani::any();
    kani::assume(i < len);
    let mut range = i..len;
    assert!(range.next() == Some(i));
    assert!(range == (i + 1..len));
}

// Every quotient digit is zero and the remainder compares below scale.
fn less(_: &Big, _: &Big) -> Ordering {
    Ordering::Less
}

fn never_zero(_: &Big) -> bool {
    false
}

// The real loops without induction. digits runs the real Range to exhaustion,
// zeroes starts the real fill after any number of digits.
macro_rules! real_loops {
    ($name:ident, $zero:ident, $max:literal, $unwind:literal) => {
        #[kani::proof]
        #[kani::unwind($unwind)]
        #[kani::stub(super::mul_pow10, shift)]
        #[kani::stub(super::div_2pow10, shift)]
        #[kani::stub(Big64x20::mul_small, mul)]
        #[kani::stub(Big64x20::mul_pow2, shift)]
        #[kani::stub(Big64x20::add, pair)]
        #[kani::stub(Big64x20::sub, pair)]
        #[kani::stub(Big64x20::is_zero, $zero)]
        #[kani::stub(<Big64x20 as crate::cmp::Ord>::cmp, less)]
        #[kani::stub(flt2dec::round_up, carry)]
        fn $name() {
            let mut buf = [MaybeUninit::uninit(); $max];
            let n: usize = kani::any();
            kani::assume(n <= buf.len());
            let d = Decoded { mant: 15, minus: 1, plus: 1, exp: -4, inclusive: true };
            let start = buf.as_ptr().cast();
            let (digits, _) = super::format_exact(&d, &mut buf[..n], -32);
            flt2dec::initialized::check_return(start, n, digits);
            assert!(digits.len() == n);
            kani::cover(n == $max, "longest run");
        }
    };
}

real_loops!(exact_digits, never_zero, 20, 22);
real_loops!(exact_zeroes, zero, 8, 10);

// Only the supplementary zero_suffix harness forces is_zero to return true.
// The exact harness keeps the result arbitrary at every digit boundary.
fn always_zero(_: &Big) -> bool {
    true
}

#[kani::proof]
#[kani::unwind(34)]
#[kani::stub(super::mul_pow10, shift)]
#[kani::stub(super::div_2pow10, shift)]
#[kani::stub(Big64x20::mul_small, mul)]
#[kani::stub(Big64x20::mul_pow2, shift)]
#[kani::stub(Big64x20::add, pair)]
#[kani::stub(Big64x20::sub, pair)]
#[kani::stub(Big64x20::is_zero, always_zero)]
#[kani::stub(<Big64x20 as crate::cmp::Ord>::cmp, cmp)]
#[kani::stub(flt2dec::round_up, carry)]
fn zero_suffix() {
    let mut buf = [MaybeUninit::new(0u8); 32];
    let n: usize = kani::any();
    kani::assume(n <= buf.len());
    let d = Decoded { mant: 15, minus: 1, plus: 1, exp: -4, inclusive: true };
    // The estimated exponent is zero, so either fixup leaves room for all n digits.
    let (digits, _) = super::format_exact(&d, &mut buf[..n], -32);
    assert!(digits.len() == n);
    for i in 0..buf.len() {
        // SAFETY: the entire array was initialized to the sentinel.
        let byte = unsafe { buf[i].assume_init() };
        assert!(byte == if i < n { b'0' } else { 0 });
    }
    kani::cover(n == 32, "last zero");
}

// IterMut links step k to step k+1: the first cell is at the start and
// the remaining iterator covers the adjacent suffix one cell shorter.
// The remaining manual argument uses Rust's for desugaring to identify
// that iterator with the first step starting at the next digit boundary.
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
                *c = MaybeUninit::new(b'0');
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

// Exercise real rposition and fill at symbolic heap lengths. Bound only
// the reverse scan to eight trailing nines, including all-nines inputs
// through length eight. The carry stub above does not depend on this bound.
#[kani::proof]
#[kani::unwind(11)]
fn round_up_digits() {
    flt2dec::scratch::with_buffer(|buf| {
        let n = buf.len();
        let nines: usize = kani::any();
        kani::assume(nines <= n && nines <= 8);
        let prefix = n - nines;
        flt2dec::scratch::paint(buf, b'9');
        if prefix > 0 {
            buf[prefix - 1] = MaybeUninit::new(b'4');
        }
        // SAFETY: paint initialized the whole allocation.
        let digits = unsafe { buf.assume_init_mut() };
        let carry = flt2dec::round_up(digits);
        if n == 0 {
            assert!(carry == Some(b'1'));
            return;
        }
        let j: usize = kani::any();
        kani::assume(j < n);
        if prefix == 0 {
            assert!(carry == Some(b'0'));
            assert!(digits[j] == if j == 0 { b'1' } else { b'0' });
            kani::cover(n == 8, "all nines carry");
        } else {
            assert!(carry.is_none());
            let expected = if j < prefix - 1 {
                b'9'
            } else if j == prefix - 1 {
                b'5'
            } else {
                b'0'
            };
            assert!(digits[j] == expected);
            kani::cover(n > 828 && nines == 8, "long prefix with trailing nines");
        }
    });
}
