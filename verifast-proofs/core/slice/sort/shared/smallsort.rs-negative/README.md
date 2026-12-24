# Negative Mutation & Refinement-Rejection Suite for `smallsort.rs`

This suite validates that the Challenge 8 VeriFast specifications in
`../smallsort.rs/` are non-vacuous and catch realistic undefined-behavior,
functional-sorting, trait-impl, and proof-tampering bugs across both Pass 1
(`verified/`) and Pass 2 (`verified_default/`).

## What `verify.sh` Checks

1. **Positive Controls (2/2):** Unmutated Pass 1 `swap_if_less` and Pass 2
   `<T as StableSmallSortTypeImpl>::small_sort` (`default`) must verify with
   `0 errors found` and `>= 1` verified statement.
2. **18 Targeted 1-Line VeriFast Mutants (`M01` through `M18`):**
   - `M01`: `insertion_sort_shift_left` OOB pointer increment (`tail.add(2)`).
   - `M02`: `insertion_sort_shift_left` missing `offset == 0` guard.
   - `M03`: `insert_tail` pointer underflow (`tail.sub(2)`).
   - `M04`: `CopyOnDrop::drop` OOB copy (`2` elements instead of `self.len`).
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
   - `M16`: Pass 1 specialized `<T: FreezeMarker + CopyMarker as UnstableSmallSortFreezeTypeImpl>::small_sort` omits `small_sort_fallback`.
   - `M17`: Pass 2 `default` `<T as StableSmallSortTypeImpl>::small_sort` checks `v.len() >= 3` (leaves 2-element slices unsorted).
   - `M18`: Pass 2 `default` `<T: FreezeMarker as UnstableSmallSortFreezeTypeImpl>::small_sort` omits `small_sort_general`.
   Every mutant is required to fail with a specific VeriFast verification-failure
   diagnostic (parse, syntax, type, missing-symbol, and rustc errors are rejected).
3. **Refinement Tamper Tests (`M19`, `M20`):**
   Mutating `has_efficient_in_place_swap` in either `verified/` (`M19`) or
   `verified_default/` (`M20`) without matching `with-directives/` must be
   rejected by `refinement-checker`.
