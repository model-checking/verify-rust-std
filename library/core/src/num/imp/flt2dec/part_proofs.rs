//! The formatters never use the incoming Part values. A nonempty Copy,
//! Zero or Num is distinguishable from an untouched slot. Check an arbitrary
//! returned position, so even a hole in the middle of the prefix is visible.
use super::*;
use crate::kani;

const MAX: usize = 828;
const EMPTY: MaybeUninit<Part<'static>> = MaybeUninit::new(Part::Copy(b""));

fn inspect(parts: &[Part<'_>], bound: usize) {
    assert!(!parts.is_empty() && parts.len() <= bound);
    let i: usize = kani::any();
    kani::assume(i < parts.len());
    if let Part::Copy(bytes) = parts[i] {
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
    let mut parts = [EMPTY; 4];
    let (d, e) = digits();
    let out = digits_to_dec_str(d, e, kani::any(), &mut parts);
    inspect(out, 4);
}

#[kani::proof]
fn exponential() {
    let mut parts = [EMPTY; 6];
    let (d, e) = digits();
    let out = digits_to_exp_str(d, e, kani::any(), kani::any(), &mut parts);
    inspect(out, 6);
}

fn sign() -> Sign {
    if kani::any() {
        Sign::Minus
    } else {
        Sign::MinusPlus
    }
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
                let mut buf = [MaybeUninit::uninit(); MAX_SIG_DIGITS];
                let mut parts = [EMPTY; 4];
                let out = to_shortest_str(
                    |_, _| digits(),
                    value(),
                    sign(),
                    kani::any(),
                    &mut buf,
                    &mut parts,
                );
                inspect(out.parts, 4);
            }

            #[kani::proof]
            fn shortest_exp() {
                let mut buf = [MaybeUninit::uninit(); MAX_SIG_DIGITS];
                let mut parts = [EMPTY; 6];
                let bounds: (i16, i16) = kani::any();
                kani::assume(bounds.0 <= bounds.1);
                let out = to_shortest_exp_str(
                    |_, _| digits(),
                    value(),
                    sign(),
                    bounds,
                    kani::any(),
                    &mut buf,
                    &mut parts,
                );
                // Zero requested fractional digits exclude trailing zero padding.
                inspect(out.parts, 5);
            }

            #[kani::proof]
            fn exact_exp() {
                let mut buf = [MaybeUninit::uninit(); MAX];
                let mut parts = [EMPTY; 6];
                let out = to_exact_exp_str(
                    |_, _, _| digits(),
                    value(),
                    sign(),
                    kani::any(),
                    kani::any(),
                    &mut buf,
                    &mut parts,
                );
                inspect(out.parts, 6);
            }

            #[kani::proof]
            fn exact_fixed() {
                let mut buf = [MaybeUninit::uninit(); MAX];
                let mut parts = [EMPTY; 4];
                let out = to_exact_fixed_str(
                    |_, _, limit| {
                        let (d, e) = digits();
                        (if e <= limit { &[] } else { d }, e)
                    },
                    value(),
                    sign(),
                    kani::any(),
                    &mut buf,
                    &mut parts,
                );
                inspect(out.parts, 4);
            }
        }
    };
}

#[cfg(target_has_reliable_f16)]
layouts!(half, f16);
layouts!(single, f32);
layouts!(double, f64);
