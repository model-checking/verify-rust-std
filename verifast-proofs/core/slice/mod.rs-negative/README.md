# Challenge 17 (`core::slice`) Negative Test Suite

44 mutants of the Challenge 17 proof. Each one changes `verified/` in one place, and `verify.sh` requires the tool to fail on it with the message given for that mutant. Before the mutants, `verify.sh` runs VeriFast and `refinement-checker` on the unmutated proof (`baseline_vf`, `baseline_rc`); if either fails, the suite fails and no mutant is counted. The section "What the oracle checks" below states exactly what counts as a failure.

- **39 VeriFast UB/soundness mutants** across Part 1 unsafe functions, Part 2 const-generic/flattened/SIMD/disjoint/copy/swap/search/dedup safe abstractions, and `slice/rotate.rs` (`ptr_rotate_gcd`, `ptr_rotate_swap`), plus 3 ghost lemmas (`vf_17`–`vf_19`) that try to derive `false` from an empty slice at address 0 through the slice validity lemmas and must be rejected for the missing `std::ptr::ref_valid` witness, and 5 (`vf_20`–`vf_24`) that check that a local array share cannot be ended while its lifetime is alive, that no `MaybeUninit` chunk can be minted for a ZST, that `Clone::clone` cannot read a pinned element value without a live lifetime token, that no reference to address 0 can be marked initialized, and that no local array share can be started for an empty array built at a misaligned address. Seven (`vf_25`–`vf_31`) cover the `GetDisjointMutIndex` impls: three change an impl's computation (`usize`, `Range<usize>`, `RangeInclusive<usize>`), one makes the `core::range::Range` impl pass the same range twice, two weaken an impl's contract so that only the check against the trait's specification can reject it, and one ends a local range share while its lifetime is alive. Three more: `vf_32` adds a function that shares a `mut` local, makes a reference to it with `reborrow_ref_` and reads through the reference after the local has been written; `vf_33` starts the local array share on the array's own place and not on a reference created with `precreate_ref` and `init_ref_readonly`; `vf_34` removes the alignment fact for one of the two pointers that `swap_with_slice` passes to `ptr::swap_nonoverlapping`, and `vf_39` removes it for the other. Four more cover trusted lemmas that an earlier version stated too strongly: `vf_35` adds a lemma that tries to derive `false` from `array_type_layout` at an array length literal above `usize::MAX`; `vf_36` adds a function that uses `array_share_ref_init` for a place it owns and a slice pointer it made up, and reads through the array reference after the place has been written; `vf_37` removes the slice validity facts from `first_chunk`, so that the address conditions of `array_share_ref_init` are not shown; `vf_38` is `vf_31` for the `RangeInclusive<usize>` lemmas. Each mutant must be rejected by VeriFast with no rustc error marker in the output.
- **5 `refinement-checker` anti-tampering mutants**, including `rc_01_revswap_index_tamper` (`a[i]` mutated to `a[0]` in `reverse::revswap`; the checker reports it at the bounds check before the indexed place). Each mutant must make `refinement-checker` exit with a non-zero status, with its expected message and no rustc error marker in the output.

Run via:

```bash
bash verify.sh
```

## What the oracle checks

`verify.sh` runs each mutant once, with `-C debug-assertions=on`, and applies these rules:

- All 44 mutants: the tool must exit with a non-zero status, and its output must contain neither `error[E` nor `aborting due to`. These two strings are the only test for "compiles with rustc".
- `baseline_vf` and `baseline_rc` (the unmutated proof): the tool must exit with status 0.
- `vf_01` to `vf_39`: the first line that contains `error:` must also contain a substring given for that mutant.
- `rc_01` to `rc_05`: the output must contain every substring given for that mutant (the kind of mismatch, and the function or constant it is reported for).

## What the suite does not show

- A passing mutant shows that the change is rejected with the expected message. The expected substring names the failed proof obligation; the script does not check the source line of the error.
- `rc_01` does not exercise the comparison of `PlaceElement::Index` operands by itself: MIR checks the bounds with the same index local first, and the checker reports the mismatch there.
- `vf_17` to `vf_24`, `vf_32`, `vf_33` and `vf_35` to `vf_39` use a trusted lemma or contract of `verified/std_extra.rsspec` without one of its preconditions, or need a fact that the lemmas do not give. Their rejection shows that VeriFast checks that precondition. It does not show that the trusted declaration is sound.
- No mutant tests an axiom of `verified/std_extra.rsspec` for soundness, the `ref_valid` assumption of patch 03, or a hand-written `type_proj_def`. No mutant tests the side conditions that VeriFast does not check: that the share passed to `array_share_ref_init` is the one that came with the slice reference (`vf_23` and `vf_36` test only that the slice is a reference parameter), and that the two `immut_local_ref_initialized_*` lemmas are called for a local declared without `mut`. The second one is checked by a text check in `../mod.rs/verify.sh`, which this suite does not run; that script tests the check on sample texts each time it runs (`../mod.rs/TRUSTED-BASE.md`, §1, §2.3, §3.1, §3.5, §3.6).
- The suite runs with `-C debug-assertions=on` only.
