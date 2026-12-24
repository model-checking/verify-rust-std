# Negative Mutation & Refinement-Rejection Suite for `smallsort.rs`

This suite validates that the Challenge 8 VeriFast specifications in
`../smallsort.rs/` are non-vacuous and catch realistic undefined-behavior,
functional-sorting, and proof-tampering bugs.

## What `verify.sh` Checks

1. **Positive Control:** Unmutated `swap_if_less` must verify with `0 errors found`.
2. **15 Targeted 1-Line VeriFast Mutants (`M01` through `M15`):**
   - `M01`: `insertion_sort_shift_left` OOB pointer increment (`tail.add(2)`).
   - `M02`: `insertion_sort_shift_left` missing `offset == 0` guard.
   - `M03`: `insert_tail` pointer underflow (`tail.sub(2)`).
   - `M04`: `CopyOnDrop::drop` OOB copy (`self.len + 1`).
   - `M05`: `swap_if_less` inverted comparator (`!call_is_less`).
   - `M06`: `swap_if_less` broken permutation (duplicates `v_b_swap`).
   - `M07`: `sort4_stable` inverted `c1` selection (`!c1 as usize`).
   - `M08`: `sort4_stable` OOB read (`v_base.add(4)`).
   - `M09`: `merge_up` inverted pointer advance (`!is_l as usize`).
   - `M10`: `merge_down` wrong destination stride (`dst.sub(2)`).
   - `M11`: `sort9_optimal` reversed sorting-network wire `(3, 4)` -> `(4, 3)`.
   - `M12`: `sort13_optimal` reversed sorting-network wire `(5, 6)` -> `(6, 5)`.
   - `M13`: `small_sort_general_with_scratch` insufficient scratch guard (`len + 8`).
   - `M14`: `small_sort_network` missing 32-element stack scratch bound (`+ 8`).
   - `M15`: `bidirectional_merge` off-by-one initial `right` pointer (`len_div_2 + 1`).
   Every mutant is required to fail with a genuine VeriFast verification error
   (parse errors, missing symbols, and rustc compilation errors are rejected).
3. **Refinement Tamper Test (`M16`):**
   Mutating `has_efficient_in_place_swap` in `verified/` without matching
   `with-directives/` must be rejected by `refinement-checker`.
