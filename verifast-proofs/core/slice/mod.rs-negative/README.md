# Challenge 17 (`core::slice`) Negative Test Suite

Validates that the Challenge 17 proof and MIR refinement pipeline genuinely rejects real UB and code tampering:

- **31 VeriFast UB/soundness mutants** across Part 1 unsafe functions, Part 2 const-generic/flattened/SIMD/disjoint/copy/swap/search/dedup safe abstractions, and `slice/rotate.rs` (`ptr_rotate_gcd`, `ptr_rotate_swap`), plus 3 ghost lemmas (`vf_17`–`vf_19`) that try to derive `false` from an empty slice at address 0 through the slice validity lemmas and must be rejected for the missing `std::ptr::ref_valid` witness, and 5 (`vf_20`–`vf_24`) that check that a local array share cannot be ended while its lifetime is alive, that no `MaybeUninit` chunk can be minted for a ZST, that `Clone::clone` cannot read a pinned element value without a live lifetime token, that no reference to address 0 can be marked initialized, and that no local array share can be started for an empty array built at a misaligned address. Seven (`vf_25`–`vf_31`) cover the `GetDisjointMutIndex` impls: three change an impl's computation (`usize`, `Range<usize>`, `RangeInclusive<usize>`), one makes the `core::range::Range` impl pass the same range twice, two weaken an impl's contract so that only the check against the trait's specification can reject it, and one ends a local range share while its lifetime is alive. Each mutant compiles cleanly with `rustc` and must be rejected by VeriFast verification.
- **5 `refinement-checker` anti-tampering mutants**, including `rc_01_revswap_index_tamper` (`a[i]` mutated to `a[0]` in `reverse::revswap`, validating `PlaceElement::Index` local-value checking). Each mutant compiles cleanly with `rustc` and must be rejected by `refinement-checker`.

Run via:

```bash
bash verify.sh
```
