//! The exact fresh-array map/cast/sum kernel used by Chars::advance_by.
//! Every one of the 32 Boolean values is symbolic; no iterator-state bridge.

#[inline(never)]
fn sum32_native(start_bytes: [bool; 32]) -> u8 {
    start_bytes.into_iter().map(|i| i as u8).sum::<u8>()
}

#[kani::proof]
#[kani::unwind(34)]
fn sum32_fresh_bound() {
    let input: [bool; 32] = kani::any();
    let actual = sum32_native(input);
    assert!(actual <= 32);
}

#[kani::proof]
#[kani::unwind(34)]
fn sum32_fresh_arithmetic_handoff() {
    let input: [bool; 32] = kani::any();
    let remainder: usize = kani::any();
    kani::assume(remainder > 32);
    let actual = sum32_native(input) as usize;
    let after = remainder - actual;
    assert!(after <= remainder);
}
