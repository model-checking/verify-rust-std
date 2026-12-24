//! The amount of storage known to be initialized depends on successful
//! stores, not the byte values or the rounding decision.
use crate::kani;

/// Only an adjacent write extends the known prefix. Calls follow a
/// successful index or subslice operation, so the end is representable.
pub(super) fn after(written: usize, at: usize, count: usize) -> usize {
    if at == written {
        written + count
    } else {
        written
    }
}

pub(super) fn require(written: usize, requested: usize) {
    // SAFETY: a failed implication must be a UB check even on harnesses
    // admitting safe Rust panics. Negative controls exercise this check.
    unsafe { crate::hint::assert_unchecked(requested <= written) };
}

// No allocated buffer bound or panic exemption. Induction for an arbitrary
// prefix at a digit boundary, including the suffix and optional carry.
#[kani::proof]
fn transition() {
    let capacity: usize = kani::any();
    let len: usize = kani::any();
    let i: usize = kani::any();
    kani::assume(i <= len && len <= capacity);
    let written = i;
    require(written, i);
    if i < len {
        let next = after(written, i, 1);
        assert!(next == i + 1 && next <= len);
        require(next, i + 1);
        kani::cover(next == isize::MAX as usize, "largest byte slice");
    }
    let full = after(written, i, len - i);
    assert!(full == len);
    require(full, len);
    if len < capacity {
        let rounded = after(full, len, 1);
        assert!(rounded == len + 1 && rounded <= capacity);
        require(rounded, len + 1);
        kani::cover(len == 0, "carry into empty prefix");
    }
    if i < len {
        // An out-of-order write cannot justify exposing a hole.
        assert!(after(written, i + 1, len - (i + 1)) == written);
    }
}
