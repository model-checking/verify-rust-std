//! The formatters never use the incoming Part values. A nonempty Copy,
//! Zero or Num is distinguishable from an untouched slot. Check an arbitrary
//! returned position, so even a hole in the middle of the prefix is visible.
use super::*;
use crate::kani;

const MAX: usize = 828;
const EMPTY: MaybeUninit<Part<'static>> = MaybeUninit::new(Part::Copy(b""));

fn capacity(min: usize) -> usize {
    let k: usize = kani::any();
    kani::assume(min <= k && k <= 8);
    k
}

fn inspect(parts: &[Part<'_>], bound: usize) {
    // SAFETY: slot checks must also fail under should_panic.
    unsafe { crate::hint::assert_unchecked(!parts.is_empty() && parts.len() <= bound) };
    assert!(!parts.is_empty() && parts.len() <= bound);
    let i: usize = kani::any();
    kani::assume(i < parts.len());
    if let Part::Copy(bytes) = parts[i] {
        // SAFETY: an untouched slot must fail even when panics are allowed.
        unsafe { crate::hint::assert_unchecked(!bytes.is_empty()) };
        assert!(!bytes.is_empty());
        let _ = bytes[0];
        let _ = bytes[bytes.len() - 1];
    }
    kani::cover(i == bound - 1, "last output slot used");
}

// No digit after the first is read by the layout code. The first byte is
// used only in the assertion that the input begins above ASCII zero.
fn digits() -> (&'static [u8], i16) {
    let n: usize = kani::any();
    kani::assume(n > 0 && n <= MAX);
    (&[b'1'; MAX][..n], kani::any())
}

#[kani::proof]
fn decimal() {
    let mut parts = [EMPTY; 8];
    let k = capacity(4);
    let (d, e) = digits();
    let out = digits_to_dec_str(d, e, kani::any(), &mut parts[..k]);
    inspect(out, 4);
}

#[kani::proof]
fn exponential() {
    let mut parts = [EMPTY; 8];
    let k = capacity(6);
    let (d, e) = digits();
    let out = digits_to_exp_str(d, e, kani::any(), kani::any(), &mut parts[..k]);
    inspect(out, 6);
}

fn sign() -> Sign {
    if kani::any() { Sign::Minus } else { Sign::MinusPlus }
}

macro_rules! layouts {
    ($module:ident, $float:ty) => {
        mod $module {
            use super::*;

            fn value() -> $float {
                <$float>::from_bits(kani::any())
            }

            #[kani::proof]
            fn shortest() {
                scratch::with_buffer(|storage| {
                    kani::assume(!storage.is_empty());
                    let d = scratch::paint(storage, b'1');
                    let mut buf = [MaybeUninit::uninit(); MAX_SIG_DIGITS];
                    let mut parts = [EMPTY; 8];
                    let k = capacity(4);
                    let out = to_shortest_str(
                        |_, _| (d, kani::any()),
                        value(),
                        sign(),
                        kani::any(),
                        &mut buf,
                        &mut parts[..k],
                    );
                    inspect(out.parts, 4);
                });
            }

            #[kani::proof]
            fn shortest_exp() {
                scratch::with_buffer(|storage| {
                    kani::assume(!storage.is_empty());
                    let d = scratch::paint(storage, b'1');
                    let mut buf = [MaybeUninit::uninit(); MAX_SIG_DIGITS];
                    let mut parts = [EMPTY; 8];
                    let k = capacity(6);
                    let bounds: (i16, i16) = kani::any();
                    kani::assume(bounds.0 <= bounds.1);
                    let out = to_shortest_exp_str(
                        |_, _| (d, kani::any()),
                        value(),
                        sign(),
                        bounds,
                        kani::any(),
                        &mut buf,
                        &mut parts[..k],
                    );
                    // Zero requested fractional digits exclude trailing zero padding.
                    inspect(out.parts, 5);
                });
            }

            #[kani::proof]
            fn exact_exp() {
                scratch::with_buffer(|storage| {
                    kani::assume(!storage.is_empty());
                    let d = scratch::paint(storage, b'1');
                    let mut buf = [MaybeUninit::uninit(); MAX];
                    let mut parts = [EMPTY; 8];
                    let k = capacity(6);
                    let out = to_exact_exp_str(
                        |_, _, _| (d, kani::any()),
                        value(),
                        sign(),
                        kani::any(),
                        kani::any(),
                        &mut buf,
                        &mut parts[..k],
                    );
                    inspect(out.parts, 6);
                });
            }

            // A nonempty result at or below the limit trips a debug assertion.
            // Without it the zero branch discards the returned digits.
            #[kani::proof]
            #[kani::should_panic]
            fn exact_fixed_any() {
                scratch::with_buffer(|storage| {
                    let d = scratch::paint(storage, kani::any());
                    let mut buf = [MaybeUninit::uninit(); MAX];
                    let mut parts = [EMPTY; 8];
                    let k = capacity(4);
                    let out = to_exact_fixed_str(
                        |_, _, _| (d, kani::any()),
                        value(),
                        sign(),
                        kani::any(),
                        &mut buf,
                        &mut parts[..k],
                    );
                    inspect(out.parts, 4);
                });
            }

            #[kani::proof]
            fn exact_fixed() {
                scratch::with_buffer(|storage| {
                    kani::assume(!storage.is_empty());
                    let d = scratch::paint(storage, b'1');
                    let mut buf = [MaybeUninit::uninit(); MAX];
                    let mut parts = [EMPTY; 8];
                    let k = capacity(4);
                    let out = to_exact_fixed_str(
                        |_, _, limit| {
                            let e: i16 = kani::any();
                            (if e <= limit { &[] } else { d }, e)
                        },
                        value(),
                        sign(),
                        kani::any(),
                        &mut buf,
                        &mut parts[..k],
                    );
                    inspect(out.parts, 4);
                });
            }
        }
    };
}

#[cfg(target_has_reliable_f16)]
layouts!(half, f16);
layouts!(single, f32);
layouts!(double, f64);

// Direct verification covers digit lengths through scratch::MAX.
// For longer slices the two lengths harnesses support a manual argument
// that the source follows the same write patterns.
fn decimal_shape(n: usize, e: i16, f: usize) -> (u8, bool) {
    if e <= 0 {
        let gap = -(e as i32) as usize;
        (0, f > n && f - n > gap)
    } else if (e as usize) < n {
        (1, f > n - e as usize)
    } else {
        (2, f > 0)
    }
}

#[kani::proof]
fn decimal_lengths() {
    let n: usize = kani::any();
    kani::assume(n > 0);
    let shape = decimal_shape(n, kani::any(), kani::any());
    let (digits, exp, padding, count) = match shape.0 {
        0 => (1, 0, 2, 3),
        1 => (2, 1, 2, 3),
        _ => (1, 1, 1, 2),
    };
    let frac = if shape.1 { padding } else { 0 };
    assert!(decimal_shape(digits, exp, frac) == shape);
    let mut parts = [EMPTY; 8];
    let k = capacity(4);
    let out = digits_to_dec_str(&b"11"[..digits], exp, frac, &mut parts[..k]);
    assert!(out.len() == if shape.1 { 4 } else { count });
    inspect(out, 4);
    kani::cover(n > MAX && shape.0 == 1, "long split decimal");
}

#[kani::proof]
fn exponential_lengths() {
    let n: usize = kani::any();
    kani::assume(n > 0);
    let f: usize = kani::any();
    let digits = if n > 1 { 2 } else { 1 };
    let frac = if f > n - 1 {
        digits
    } else if f > 0 {
        1
    } else {
        0
    };
    assert!((n - 1 > 0) == (digits - 1 > 0));
    assert!((f > 0) == (frac > 0));
    assert!((f > n - 1) == (frac > digits - 1));
    let mut parts = [EMPTY; 8];
    let k = capacity(6);
    let out = digits_to_exp_str(&b"11"[..digits], kani::any(), frac, kani::any(), &mut parts[..k]);
    let count = 3 + usize::from(n > 1 || f > 0) + usize::from(n > 1) + usize::from(f > n - 1);
    assert!(out.len() == count);
    inspect(out, 6);
    kani::cover(n > MAX && f >= n, "long padded exponential");
}

#[kani::proof]
fn heap_decimal() {
    scratch::with_buffer(|buf| {
        kani::assume(!buf.is_empty());
        let d = scratch::paint(buf, b'1');
        let mut parts = [EMPTY; 8];
        let k = capacity(4);
        let out = digits_to_dec_str(d, kani::any(), kani::any(), &mut parts[..k]);
        inspect(out, 4);
        kani::cover(d.len() == scratch::MAX, "longest allocation");
    });
}

#[kani::proof]
fn heap_exponential() {
    scratch::with_buffer(|buf| {
        kani::assume(!buf.is_empty());
        let d = scratch::paint(buf, b'1');
        let mut parts = [EMPTY; 8];
        let k = capacity(6);
        let out = digits_to_exp_str(d, kani::any(), kani::any(), kani::any(), &mut parts[..k]);
        inspect(out, 6);
        kani::cover(d.len() == scratch::MAX, "longest allocation");
    });
}
