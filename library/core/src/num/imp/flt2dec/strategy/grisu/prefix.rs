//! The loop counter and the store frontier advance independently.
//! A safe panic may stop the strategy. Failure of the frontier property
//! must instead be a UB check (also under should_panic).
use super::{Decoded, Fp};
use crate::kani;
use crate::num::imp::flt2dec;
pub(super) use crate::num::imp::flt2dec::initialized::require;

// Independent arbitrary fields include every possible Fp::mul result for any operands.
fn arbitrary_product(_: Fp, _: Fp) -> Fp {
    Fp { f: kani::any(), e: kani::any() }
}

// round_up only writes within the already initialized slice. Those bytes stay initialized
// and are never inspected again here. An arbitrary Option<u8> covers every possible carry.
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

pub(super) fn carry_store(_: usize) {}

fn cover_carry(len: usize) {
    kani::cover(len == 0, "exact carry into empty prefix");
    kani::cover(len > 0, "exact carry after digits");
}

// These steps cover builds with overflow checks and debug assertions.
// Without them, wrapping changes digits, branches and len (including
// (exp - limit) as usize in grisu.rs). Stores and subslices remain bounds-checked,
// and the cursor advances only after a store.
#[kani::proof]
#[kani::should_panic]
#[kani::stub(Fp::mul, arbitrary_product)]
fn shortest() {
    flt2dec::scratch::with_buffer(|buf| {
        let n = buf.len();
        let start = buf.as_ptr().cast();
        let out = super::format_shortest_opt(&input(), buf);
        if let Some((digits, _)) = out {
            flt2dec::initialized::check_return(start, n, digits);
        }
        kani::cover(out.is_some(), "successful conversion");
        kani::cover(out.is_none(), "fallback");
        kani::cover(n > 828 && out.is_some(), "long direct call");
    });
}

#[kani::proof]
#[kani::should_panic]
#[kani::stub(Fp::mul, arbitrary_product)]
#[kani::stub(flt2dec::round_up, carry)]
#[kani::stub(carry_store, cover_carry)]
fn exact() {
    flt2dec::scratch::with_buffer(|buf| {
        let n = buf.len();
        let start = buf.as_ptr().cast();
        let out = super::format_exact_opt(&input(), buf, kani::any());
        if let Some((digits, _)) = out {
            flt2dec::initialized::check_return(start, n, digits);
        }
        kani::cover(out.is_some(), "successful conversion");
        kani::cover(out.is_none(), "fallback");
        kani::cover(n > 828 && out.is_some(), "long direct call");
    });
}
