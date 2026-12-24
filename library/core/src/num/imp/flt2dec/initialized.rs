//! The amount of storage known to be initialized depends on successful
//! stores, not the byte values or the rounding decision.
use crate::kani;
use crate::sync::atomic::{AtomicUsize, Ordering::Relaxed};

// One strategy call per harness. Only exit paths publish a prefix.
static WRITTEN: AtomicUsize = AtomicUsize::new(0);

/// Only an adjacent write extends the known prefix. Calls follow a
/// successful index or subslice operation, so the end is representable.
pub(super) fn after(written: usize, at: usize, count: usize) -> usize {
    if at == written { written + count } else { written }
}

/// Check the actual byte before counting an adjacent store.
///
/// # Safety
/// The preceding store must have initialized `buf[at]`.
pub(super) unsafe fn check_store(
    buf: &[crate::mem::MaybeUninit<u8>],
    at: usize,
    expected: u8,
    written: &mut usize,
) {
    // SAFETY: the caller just stored this byte. A mismatch must fail even under should_panic.
    unsafe { crate::hint::assert_unchecked(buf[at].assume_init() == expected) };
    *written = after(*written, at, 1);
}

pub(super) fn check(written: usize, requested: usize) {
    // SAFETY: a failed implication must be a UB check even on harnesses
    // admitting safe Rust panics. Negative controls exercise this check.
    unsafe { crate::hint::assert_unchecked(requested <= written) };
}

pub(super) fn require(written: usize, requested: usize) {
    check(written, requested);
    WRITTEN.store(written, Relaxed);
}

pub(super) fn check_slice(digits: &[u8]) {
    check(WRITTEN.load(Relaxed), digits.len());
}

pub(super) fn check_return(start: *const u8, capacity: usize, digits: &[u8]) {
    check_slice(digits);
    // SAFETY: a wrong return must fail even under should_panic.
    unsafe { crate::hint::assert_unchecked(digits.as_ptr() == start && digits.len() <= capacity) };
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
    check(written, i);
    if i < len {
        let next = after(written, i, 1);
        assert!(next == i + 1 && next <= len);
        check(next, i + 1);
        kani::cover(next == isize::MAX as usize, "largest byte slice");
    }
    let full = after(written, i, len - i);
    assert!(full == len);
    check(full, len);
    if len < capacity {
        let rounded = after(full, len, 1);
        assert!(rounded == len + 1 && rounded <= capacity);
        check(rounded, len + 1);
        kani::cover(len == 0, "carry into empty prefix");
    }
    if i < len {
        // An out-of-order write cannot justify exposing a hole.
        assert!(after(written, i + 1, len - (i + 1)) == written);
    }
}
