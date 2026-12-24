//! Isolate the wrappers' raw reborrow from numeric computation. A formatter
//! may initialize a prefix even when returning None. Exercise the subsequent
//! fallback write through the original reference in that case.
use super::{Decoded, MaybeUninit};
use crate::kani;
use crate::num::imp::flt2dec::strategy::{dragon, grisu};

use crate::sync::atomic::{AtomicU8, Ordering::Relaxed};

// One independent, single-threaded invocation per proof. No state
// transition restricts a model choice. A wrong order fails an assertion.
const READY: u8 = 0;
const WRITING: u8 = 1;
const RETURNED: u8 = 2;
const RELEASED: u8 = 3;
const FALLBACK: u8 = 4;
static PHASE: AtomicU8 = AtomicU8::new(READY);

const MAX: usize = 828;
type Slot = MaybeUninit<u8>;

fn write(buf: &mut [Slot], fallback: bool) -> &[u8] {
    let n: usize = kani::any();
    kani::assume(n <= buf.len());
    let dst = &mut buf[..n];
    if fallback {
        dst.write_copy_of_slice(&[b'2'; MAX][..n])
    } else {
        dst.write_copy_of_slice(&[b'1'; MAX][..n])
    }
}

fn attempt<'a>(d: &Decoded, buf: &'a mut [Slot]) -> Option<(&'a [u8], i16)> {
    assert!(PHASE.swap(WRITING, Relaxed) == READY);
    let digits = write(buf, false);
    if kani::any() {
        PHASE.store(RETURNED, Relaxed);
        Some((digits, d.exp))
    } else {
        kani::cover(
            digits.len() == MAX,
            "full speculative write before fallback",
        );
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

fn attempt_exact<'a>(d: &Decoded, buf: &'a mut [Slot], _: i16) -> Option<(&'a [u8], i16)> {
    attempt(d, buf)
}

fn fallback_exact<'a>(d: &Decoded, buf: &'a mut [Slot], _: i16) -> (&'a [u8], i16) {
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
    let mut buf = [Slot::uninit(); MAX];
    let n: usize = kani::any();
    kani::assume(n <= MAX);
    let p = buf.as_ptr().cast();
    check(&d, p, n, grisu::format_shortest(&d, &mut buf[..n]));
}

#[kani::proof]
#[kani::stub(grisu::format_exact_opt, attempt_exact)]
#[kani::stub(dragon::format_exact, fallback_exact)]
fn exact() {
    let d = input();
    let mut buf = [Slot::uninit(); MAX];
    let n: usize = kani::any();
    kani::assume(n <= MAX);
    let p = buf.as_ptr().cast();
    check(
        &d,
        p,
        n,
        grisu::format_exact(&d, &mut buf[..n], kani::any()),
    );
}
