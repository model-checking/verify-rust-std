//! The loop counter and the store frontier advance independently.
//! A safe panic may stop the strategy. Failure of the frontier property
//! must instead be a UB check (also under should_panic).
use super::{Decoded, Fp, MaybeUninit};
use crate::kani;
use crate::num::imp::flt2dec;
pub(super) use crate::num::imp::flt2dec::initialized::require;

fn arbitrary_product(_: Fp, _: Fp) -> Fp {
    Fp {
        f: kani::any(),
        e: kani::any(),
    }
}

fn carry(_: &mut [u8]) -> Option<u8> {
    // The caller observes only the optional carry. A safe &mut [u8]
    // remains initialized, and no later branch reads its contents.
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

#[kani::proof]
#[kani::should_panic]
#[kani::stub(Fp::mul, arbitrary_product)]
fn shortest() {
    let mut buf = [MaybeUninit::uninit(); 828];
    let n: usize = kani::any();
    kani::assume(n <= buf.len());
    let out = super::format_shortest_opt(&input(), &mut buf[..n]);
    kani::cover(out.is_some(), "successful shortest");
    kani::cover(out.is_none(), "fallback from shortest");
}

#[kani::proof]
#[kani::should_panic]
#[kani::stub(Fp::mul, arbitrary_product)]
#[kani::stub(flt2dec::round_up, carry)]
fn exact() {
    let mut buf = [MaybeUninit::uninit(); 828];
    let n: usize = kani::any();
    kani::assume(n <= buf.len());
    let out = super::format_exact_opt(&input(), &mut buf[..n], kani::any());
    kani::cover(out.is_some(), "successful exact");
    kani::cover(out.is_none(), "fallback from exact");
}
