//! Isolate the wrappers' raw reborrow from numeric computation. A formatter
//! may write the full region even when returning None. Exercise the subsequent
//! fallback write through the original reference in that case.
use super::{Decoded, MaybeUninit};
use crate::kani;
use crate::num::imp::flt2dec::scratch::{self, MAX};
use crate::num::imp::flt2dec::strategy::{dragon, grisu};
use crate::sync::atomic::Ordering::Relaxed;
use crate::sync::atomic::{AtomicI16, AtomicU8};

// One independent, single-threaded invocation per proof. No state
// transition restricts a model choice. A wrong order fails an assertion.
const READY: u8 = 0;
const WRITING: u8 = 1;
const RETURNED: u8 = 2;
const RELEASED: u8 = 3;
const FALLBACK: u8 = 4;
static LIMIT: AtomicI16 = AtomicI16::new(0);
static PHASE: AtomicU8 = AtomicU8::new(READY);

type Slot = MaybeUninit<u8>;

fn write(buf: &mut [Slot], fallback: bool) -> &[u8] {
    let n: usize = kani::any();
    kani::assume(n <= buf.len());
    // Model exclusive access to the full region. Only the returned
    // prefix is observed. Keep its length independent of the write.
    &scratch::paint(buf, if fallback { b'2' } else { b'1' })[..n]
}

fn attempt<'a>(d: &Decoded, buf: &'a mut [Slot]) -> Option<(&'a [u8], i16)> {
    assert!(PHASE.swap(WRITING, Relaxed) == READY);
    let digits = write(buf, false);
    if kani::any() {
        PHASE.store(RETURNED, Relaxed);
        Some((digits, d.exp))
    } else {
        kani::cover(digits.len() == MAX, "full speculative write before fallback");
        PHASE.store(RELEASED, Relaxed);
        None
    }
}

fn fallback<'a>(d: &Decoded, buf: &'a mut [Slot]) -> (&'a [u8], i16) {
    assert!(PHASE.swap(WRITING, Relaxed) == RELEASED);
    let digits = write(buf, true);
    PHASE.store(FALLBACK, Relaxed);
    (digits, !d.exp)
}

fn attempt_exact<'a>(d: &Decoded, buf: &'a mut [Slot], limit: i16) -> Option<(&'a [u8], i16)> {
    assert!(limit == LIMIT.load(Relaxed));
    attempt(d, buf)
}

fn fallback_exact<'a>(d: &Decoded, buf: &'a mut [Slot], limit: i16) -> (&'a [u8], i16) {
    assert!(limit == LIMIT.load(Relaxed));
    fallback(d, buf)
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

fn check(d: &Decoded, start: *const u8, len: usize, (digits, e): (&[u8], i16)) {
    let state = PHASE.load(Relaxed);
    assert!(state == RETURNED || state == FALLBACK);
    let success = state == RETURNED;
    assert!(digits.as_ptr() == start && digits.len() <= len);
    assert!(e == if success { d.exp } else { !d.exp });
    kani::cover(success && digits.len() == MAX, "full success");
    kani::cover(!success && digits.len() == MAX, "full fallback");
    kani::cover(digits.is_empty(), "empty prefix");
    if !digits.is_empty() {
        let i: usize = kani::any();
        kani::assume(i < digits.len());
        assert!(digits[i] == if success { b'1' } else { b'2' });
    }
}

#[kani::proof]
#[kani::stub(grisu::format_shortest_opt, attempt)]
#[kani::stub(dragon::format_shortest, fallback)]
fn shortest() {
    let d = input();
    scratch::with_buffer(|buf| {
        let n = buf.len();
        let p = buf.as_ptr().cast();
        check(&d, p, n, grisu::format_shortest(&d, buf));
    });
}

#[kani::proof]
#[kani::stub(grisu::format_exact_opt, attempt_exact)]
#[kani::stub(dragon::format_exact, fallback_exact)]
fn exact() {
    let d = input();
    scratch::with_buffer(|buf| {
        let n = buf.len();
        let p = buf.as_ptr().cast();
        let limit = kani::any();
        LIMIT.store(limit, Relaxed);
        check(&d, p, n, grisu::format_exact(&d, buf, limit));
    });
}
