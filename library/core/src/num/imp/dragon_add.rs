//! Verify the implementation on arbitrary stored prefixes in Dragon's envelope.
use super::{Big, Digit};
use crate::kani;

const WIDTH: usize = Digit::BITS as usize;
const LIMIT: usize = 1080usize.div_ceil(WIDTH);
const CUT: usize = 1074 % WIDTH;

fn operand() -> Big {
    let size = usize::from(kani::any::<u8>());
    kani::assume(size <= LIMIT);
    let mut value = Big {
        size,
        base: kani::any(),
    };
    for i in 0..value.base.len() {
        if i >= size {
            value.base[i] = 0;
        }
    }
    value
}

fn high(x: &Big) -> u64 {
    (x.base[LIMIT - 1] >> CUT) as u64
}

#[kani::proof]
#[kani::unwind(42)]
fn bounded_add() {
    let mut a = operand();
    let b = operand();
    let ha = high(&a);
    let hb = high(&b);
    // A bound on the sum of truncated parts, leaving room for a carry.
    kani::assume(ha <= 52 && hb <= 52 && ha + hb <= 52);
    let old = a.size.max(b.size);
    let result = a.add(&b);
    assert!(result.size >= old && result.size <= LIMIT);
    assert!(high(result) == ha + hb || high(result) == ha + hb + 1);
    kani::cover(old == LIMIT && high(result) == 53, "carry into high part");
    kani::cover(result.size > old, "carry appends a limb");
}

#[kani::proof]
#[kani::unwind(42)]
fn bounded_rescale() {
    let mut a = operand();
    let h = high(&a);
    kani::assume(h <= 4);
    a.mul_small(10);
    assert!(a.size <= LIMIT);
    assert!(10 * h <= high(&a) && high(&a) <= 10 * h + 9);
    kani::cover(high(&a) == 49, "maximal rescaled high part");
}
