//! Insertion fallback on eight `u64` elements, composed from checked `insert_tail` calls.
//!
//! Domain: `u64` with exactly `LtU64::CMP` (`lt_u64`, key `x >> 1`) as `fn(&u64, &u64) -> bool`,
//! a ten-element backing whose active slice `[1..9]` is registered once by the harness, and one
//! arbitrary full `u64` probe set once by the harness through `LtU64::set_probe`. The functional
//! `insert_tail` contract summarizes one insertion at `begin = &v[1]`, `tail = begin + r`, `r` in
//! `1..=7`: key order of `begin..=tail` and the probe multiplicity. The contract is active only for
//! `u64` with exactly `LtU64::CMP` and a non-null `N8_BEGIN`, and `true` otherwise. Check harnesses
//! start statics arbitrary, so each harness here sets `N8_BEGIN` with `arm`. The probe and
//! `N8_BEGIN` are statics outside every write set; the harnesses check that both are unchanged.
//!
//! Seven Check harnesses prove the contract on the real `insert_tail` at each `r`, each reached
//! from the single call site in one iteration of the real `insertion_sort_shift_left`. The
//! composition harness runs the real `small_sort_fallback` and its real loop with every
//! `insert_tail` call replaced by the same contract, and asserts key order, the probe
//! multiplicity and the frame of the eight elements.
//!
//! Equal keys may differ in the low bit; the oracle compares full words, so equality of the
//! multiplicity of a freely chosen probe transfers to equal multisets offline.

// Named only by the Kani contract attributes below, which resolve it in this module.
#[allow(unused_imports)]
use super::super::insert_tail;
use super::super::{insert_tail_contract_len, insert_tail_modifies_len, small_sort_fallback};
use super::merge::profiles::{LtU64, Profile, profile_canonical_comparator};
use crate::ub_checks::{can_dereference, can_write, same_allocation};
use crate::{kani, ptr};

pub(in super::super) type U64Cmp = fn(&u64, &u64) -> bool;

const ACTIVE_LEN: usize = 8;
const MAX_REL: usize = ACTIVE_LEN - 1;
const BACKING_LEN: usize = ACTIVE_LEN + 2;

static mut N8_BEGIN: *mut u64 = ptr::null_mut();

fn registered_begin() -> *mut u64 {
    // SAFETY: single-threaded harness; no reference to the static is alive.
    unsafe { *ptr::addr_of!(N8_BEGIN) }
}

fn arm(begin: *mut u64) {
    // SAFETY: single-threaded harness; no reference to the static is alive.
    unsafe { *ptr::addr_of_mut!(N8_BEGIN) = begin }
}

/// Pre-state summary: activation, the address-only geometry result and the scalar count.
#[derive(Clone, Copy)]
pub(in super::super) struct N8Snapshot {
    active: bool,
    framed: bool,
    count: u8,
}

impl N8Snapshot {
    const INACTIVE: Self = Self { active: false, framed: false, count: 0 };
}

pub(in super::super) trait N8Model<T, F> {
    fn tail_pre(begin: *mut T, tail: *mut T, cmp: &F) -> bool;
    fn tail_snapshot(begin: *mut T, tail: *mut T, cmp: &F) -> N8Snapshot;
    fn tail_post(pre: N8Snapshot, begin: *mut T, tail: *mut T) -> bool;
}

// Every `T` and `F` except the specialization below: no premise and no obligation.
impl<T, F> N8Model<T, F> for () {
    default fn tail_pre(_begin: *mut T, _tail: *mut T, _cmp: &F) -> bool {
        true
    }

    default fn tail_snapshot(_begin: *mut T, _tail: *mut T, _cmp: &F) -> N8Snapshot {
        N8Snapshot::INACTIVE
    }

    default fn tail_post(_pre: N8Snapshot, _begin: *mut T, _tail: *mut T) -> bool {
        true
    }
}

/// Exact comparator value and a non-null `N8_BEGIN`; no memory beyond the two statics is read.
fn active(cmp: &U64Cmp) -> bool {
    !registered_begin().is_null() && profile_canonical_comparator::<LtU64>(*cmp)
}

/// Element count of `begin..=tail`; evaluated only after `tail_geometry` bounded the distance.
fn tail_len(begin: *mut u64, tail: *mut u64) -> usize {
    // SAFETY: callers established one allocation and both pointers in bounds.
    (unsafe { tail.offset_from(begin) }) as usize + 1
}

/// Address-only premises: registered start, one allocation, `r` in `1..=7`, readable and writable
/// `begin..=tail`. No element is read.
fn tail_geometry(begin: *mut u64, tail: *mut u64) -> bool {
    begin == registered_begin()
        && same_allocation(begin as *const u64, tail as *const u64)
        && can_dereference(begin as *const u64)
        && can_dereference(tail as *const u64)
        && {
            // SAFETY: one allocation and both pointers in bounds were checked above.
            let d = unsafe { tail.offset_from(begin) };
            1 <= d && d <= MAX_REL as isize
        }
        && can_dereference(ptr::slice_from_raw_parts(begin as *const u64, tail_len(begin, tail)))
        && can_write(ptr::slice_from_raw_parts_mut(begin, tail_len(begin, tail)))
}

/// No adjacent strict key inversion in `base[..len]`, `len <= 8`; loop-free.
fn n8_sorted(base: *const u64, len: usize) -> bool {
    let mut ok = true;
    macro_rules! step {
        ($($i:literal)*) => {$(
            // SAFETY: `$i < len <= 8`; callers checked a readable initialized region.
            if $i < len
                && unsafe {
                    let now = LtU64::model(&*base.add($i));
                    let prev = LtU64::model(&*base.add($i - 1));
                    LtU64::model_less(&now, &prev)
                }
            {
                ok = false;
            }
        )*};
    }
    step!(1 2 3 4 5 6 7);
    ok
}

/// Number of full words equal to the shared probe in `base[..len]`, `len <= 8`; loop-free.
fn n8_count(base: *const u64, len: usize) -> u8 {
    let mut c: u8 = 0;
    let probe = LtU64::probe();
    macro_rules! step {
        ($($i:literal)*) => {$(
            // SAFETY: `$i < len <= 8`; callers checked a readable initialized region.
            if $i < len && unsafe { LtU64::model(&*base.add($i)) } == probe {
                c += 1;
            }
        )*};
    }
    step!(0 1 2 3 4 5 6 7);
    c
}

// The exact u64 session; each method is `true` (or inactive) unless `active` holds first.
impl N8Model<u64, U64Cmp> for () {
    fn tail_pre(begin: *mut u64, tail: *mut u64, cmp: &U64Cmp) -> bool {
        !active(cmp) || (tail_geometry(begin, tail) && n8_sorted(begin, tail_len(begin, tail) - 1))
    }

    fn tail_snapshot(begin: *mut u64, tail: *mut u64, cmp: &U64Cmp) -> N8Snapshot {
        if !active(cmp) {
            return N8Snapshot::INACTIVE;
        }
        if !tail_geometry(begin, tail) {
            return N8Snapshot { active: true, framed: false, count: 0 };
        }
        N8Snapshot { active: true, framed: true, count: n8_count(begin, tail_len(begin, tail)) }
    }

    fn tail_post(pre: N8Snapshot, begin: *mut u64, tail: *mut u64) -> bool {
        !pre.active
            || (pre.framed
                && tail_geometry(begin, tail)
                && n8_sorted(begin, tail_len(begin, tail))
                && n8_count(begin, tail_len(begin, tail)) == pre.count)
    }
}

fn key(x: &u64) -> u64 {
    LtU64::model(x) >> 1
}

fn distinct_words_equal_keys(input: &[u64]) -> bool {
    let mut found = false;
    for j in 1..input.len() {
        for i in 0..j {
            found |= input[i] != input[j] && key(&input[i]) == key(&input[j]);
        }
    }
    found
}

/// Canaries, the remainder after `last` and both statics are unchanged.
fn assert_frame(v: &[u64; BACKING_LEN], pre: &[u64; BACKING_LEN], last: usize, probe: u64) {
    kani::assert(v[0] == pre[0], "N8_CANARY_BEFORE_UNCHANGED");
    let mut rest = true;
    for i in last + 1..BACKING_LEN {
        rest &= v[i] == pre[i];
    }
    kani::assert(rest, "N8_REMAINDER_AFTER_TAIL_UNCHANGED");
    kani::assert(v[BACKING_LEN - 1] == pre[BACKING_LEN - 1], "N8_CANARY_AFTER_UNCHANGED");
    kani::assert(LtU64::probe() == probe, "N8_PROBE_UNCHANGED");
}

fn cover_fallback_inputs(input: &[u64]) {
    let mut sorted = true;
    let mut descending = true;
    let mut duplicate = false;
    for i in 1..input.len() {
        let decreases = LtU64::model_less(&input[i], &input[i - 1]);
        sorted &= !decreases;
        descending &= decreases;
        for j in 0..i {
            duplicate |= input[j] == input[i];
        }
    }
    kani::cover(sorted, "N8 fallback sorted input");
    kani::cover(descending, "N8 fallback strictly descending input");
    kani::cover(duplicate, "N8 fallback duplicate input");
    kani::cover(distinct_words_equal_keys(input), "N8 fallback equal keys with different words");
}

/// Write set length of `insert_tail(begin, begin + r)` in both length forms.
fn region_lens(begin: *mut u64, r: usize) -> (usize, usize) {
    // SAFETY: callers pass `r` in `1..=7`; `begin + r` lies inside the eight-element active slice.
    let tail = unsafe { begin.add(r) };
    (insert_tail_modifies_len(begin, tail), insert_tail_contract_len(begin, tail))
}

/// Both length forms give the `r + 1` words `begin..=tail` at every loop geometry `r` in `1..=7`.
fn regions_match(begin: *mut u64) -> bool {
    let mut ok = true;
    let mut r = 1;
    while r <= MAX_REL {
        ok &= region_lens(begin, r) == (r + 1, r + 1);
        r += 1;
    }
    ok
}

// One leaf at `r = R`: an arbitrary backing whose `v[1..1 + R]` is key-sorted, the predicate that
// the N8 `insert_tail` requires states for `begin..tail`. Both length forms must give the `R + 1`
// words of the call before the step.
fn n8_leaf<const R: usize>() {
    LtU64::set_probe(kani::any());
    let probe = LtU64::probe();
    let mut v = kani::any_where(|v: &[u64; BACKING_LEN]| n8_sorted(v[1..].as_ptr(), R));
    let pre = v;
    let active_slice = &mut v[1..2 + R];
    let begin = active_slice.as_mut_ptr();
    arm(begin);
    let mut cmp: U64Cmp = LtU64::CMP;
    kani::assert(active(&cmp), "N8_LEAF_CONTRACT_ACTIVE");
    kani::assert(region_lens(begin, R) == (R + 1, R + 1), "N8_LEAF_REGION");
    super::super::insertion_sort_shift_left(active_slice, R, &mut cmp);
    kani::cover(true, "N8 leaf checked insert_tail returns");
    assert_frame(&v, &pre, 1 + R, probe);
    kani::assert(registered_begin() == begin, "N8_LEAF_REGISTERED_BEGIN_UNCHANGED");
    kani::cover(!LtU64::model_less(&pre[1 + R], &pre[R]), "N8 leaf early return");
    kani::cover(
        LtU64::model_less(&pre[1 + R], &pre[1]) && v[1] == pre[1 + R],
        "N8 leaf shifts tail to begin",
    );
    kani::cover(
        distinct_words_equal_keys(&pre[1..2 + R]),
        "N8 leaf equal keys with different words",
    );
}

#[kani::proof_for_contract(insert_tail)]
#[kani::unwind(36)]
fn n8_leaf_r1_check() {
    n8_leaf::<1>();
}

#[kani::proof_for_contract(insert_tail)]
#[kani::unwind(36)]
fn n8_leaf_r2_check() {
    n8_leaf::<2>();
}

#[kani::proof_for_contract(insert_tail)]
#[kani::unwind(36)]
fn n8_leaf_r3_check() {
    n8_leaf::<3>();
}

#[kani::proof_for_contract(insert_tail)]
#[kani::unwind(36)]
fn n8_leaf_r4_check() {
    n8_leaf::<4>();
}

#[kani::proof_for_contract(insert_tail)]
#[kani::unwind(36)]
fn n8_leaf_r5_check() {
    n8_leaf::<5>();
}

#[kani::proof_for_contract(insert_tail)]
#[kani::unwind(36)]
fn n8_leaf_r6_check() {
    n8_leaf::<6>();
}

#[kani::proof_for_contract(insert_tail)]
#[kani::unwind(36)]
fn n8_leaf_r7_check() {
    n8_leaf::<7>();
}

// The real fallback and its real loop on an arbitrary backing; every `insert_tail` call is
// replaced by the contract the leaves check, whose requires are asserted at the call site. Input,
// activation, regions and the input class covers come before the call. After it, one assertion
// states the fallback post (order, multiplicity, frame) and one cover its return. It reads pointers
// at constant offsets without indexing; apart from its assertion and cover, no reachability check.
#[kani::proof]
#[kani::stub_verified(insert_tail)]
#[kani::unwind(36)]
fn n8_fallback_original() {
    const LAST: usize = BACKING_LEN - 1;
    LtU64::set_probe(kani::any());
    let probe = LtU64::probe();
    let mut v: [u64; BACKING_LEN] = kani::any();
    let pre = v;
    let pre_count = n8_count(pre[1..].as_ptr(), ACTIVE_LEN);
    let (pre_first, pre_last) = (pre[0], pre[LAST]);
    let active_slice = &mut v[1..1 + ACTIVE_LEN];
    let begin = active_slice.as_mut_ptr();
    arm(begin);
    let mut cmp: U64Cmp = LtU64::CMP;
    kani::assert(active(&cmp), "N8_FALLBACK_ORIGINAL_CONTRACT_ACTIVE");
    kani::assert(regions_match(begin), "N8_FALLBACK_ORIGINAL_REGIONS");
    cover_fallback_inputs(&pre[1..1 + ACTIVE_LEN]);
    small_sort_fallback(active_slice, &mut cmp);
    let words = ptr::addr_of!(v) as *const u64;
    kani::assert(
        n8_sorted(begin, ACTIVE_LEN)
            && n8_count(begin, ACTIVE_LEN) == pre_count
            // SAFETY: `words` starts the ten-word backing; offsets 0 and `LAST` are its canaries.
            && unsafe { *words == pre_first && *words.add(LAST) == pre_last }
            && LtU64::probe() == probe
            && registered_begin() == begin,
        "N8_FALLBACK_ORIGINAL_POST",
    );
    kani::cover(true, "N8 fallback original returns");
}

// Control of `n8_fallback_original` on the literal input below, probe 16. After the call one
// assertion states the post before the corruption. Eight constant-offset comparisons find the only
// probe word, because the contract does not fix its position; its low bit flips. One assertion
// states that key, order and canaries survive, so exactly the final multiplicity check must fail.
#[cfg(kani_smallsort_controls)]
#[kani::proof]
#[kani::stub_verified(insert_tail)]
#[kani::unwind(36)]
fn n8_fallback_corrupt_low_bit() {
    const PROBE: u64 = 16;
    const LAST: usize = BACKING_LEN - 1;
    LtU64::set_probe(PROBE);
    let probe = LtU64::probe();
    let mut v: [u64; BACKING_LEN] = [kani::any(), 14, 2, 3, 4, 7, 6, 11, 16, kani::any()];
    let pre = v;
    let (pre_first, pre_last) = (pre[0], pre[LAST]);
    kani::assert(n8_count(pre[1..].as_ptr(), ACTIVE_LEN) == 1, "N8 fallback control input premise");
    let active_slice = &mut v[1..1 + ACTIVE_LEN];
    let begin = active_slice.as_mut_ptr();
    arm(begin);
    let mut cmp: U64Cmp = LtU64::CMP;
    kani::assert(active(&cmp), "N8 fallback control contract active");
    small_sort_fallback(active_slice, &mut cmp);
    kani::cover(true, "N8 fallback control returns");
    let words = ptr::addr_of!(v) as *const u64;
    kani::assert(
        n8_sorted(begin, ACTIVE_LEN)
            && n8_count(begin, ACTIVE_LEN) == 1
            // SAFETY: `words` starts the ten-word backing; offsets 0 and `LAST` are its canaries.
            && unsafe { *words == pre_first && *words.add(LAST) == pre_last }
            && LtU64::probe() == probe
            && registered_begin() == begin,
        "N8 fallback control post before corruption",
    );
    let mut at: *mut u64 = ptr::null_mut();
    macro_rules! find {
        ($($i:literal)*) => {$(
            // SAFETY: `$i < 8`; `begin` starts the eight initialized active words.
            if unsafe { *begin.add($i) } == PROBE {
                at = unsafe { begin.add($i) };
            }
        )*};
    }
    find!(0 1 2 3 4 5 6 7);
    // SAFETY: the assumed post leaves exactly one probe word, so `at` points to an active word.
    let word = unsafe { *at };
    // SAFETY: as above; the write stays inside the active words.
    unsafe { *at = word ^ 1 };
    // SAFETY: as above.
    let flipped = unsafe { *at };
    kani::assert(
        !LtU64::model_less(&flipped, &word)
            && !LtU64::model_less(&word, &flipped)
            && n8_sorted(begin, ACTIVE_LEN)
            // SAFETY: as above.
            && unsafe { *words == pre_first && *words.add(LAST) == pre_last },
        "N8 fallback control corruption keeps key, order and canaries",
    );
    kani::assert(n8_count(begin, ACTIVE_LEN) == 1, "N8_FALLBACK_FULL_MULTIPLICITY");
}
