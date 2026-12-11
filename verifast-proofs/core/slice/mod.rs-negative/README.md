# Challenge 17 (`core::slice`) Negative Test Suite

Validates that the Challenge 17 proof and MIR refinement pipeline genuinely rejects real UB and code tampering:

- **16 VeriFast UB/soundness mutants** across Part 1 unsafe functions, Part 2 const-generic/flattened/SIMD/disjoint/copy/swap/search/dedup safe abstractions, and `slice/rotate.rs` (`ptr_rotate_gcd`, `ptr_rotate_swap`). Each mutant compiles cleanly with `rustc` and must be rejected by VeriFast verification.
- **5 `refinement-checker` anti-tampering mutants**, including `rc_01_revswap_index_tamper` (`a[i]` mutated to `a[0]` in `reverse::revswap`, validating `PlaceElement::Index` local-value checking). Each mutant compiles cleanly with `rustc` and must be rejected by `refinement-checker`.

Run via:

```bash
bash verify.sh
```
