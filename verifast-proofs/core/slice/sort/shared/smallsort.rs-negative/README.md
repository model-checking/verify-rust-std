# Negative Mutation & Refinement-Rejection Suite for `smallsort.rs`

This suite validates that the Challenge 8 VeriFast specifications in
`../smallsort.rs/` are non-vacuous and catch realistic undefined-behavior,
functional-sorting, trait-impl, and proof-tampering bugs across both Pass 1
(`verified/`) and Pass 2 (`verified_default/`).

## What `verify.sh` Checks

1. **Positive Controls (3/3):** Unmutated Pass 1 `swap_if_less` and Pass 2
   `<T as StableSmallSortTypeImpl>::small_sort` (`default`) must verify with
   `0 errors found` and `>= 1` verified statement, and `../smallsort.rs/check_pins.py`
   must pass on the unmutated proof tree.
2. **20 Targeted 1-Line VeriFast Mutants (`M01` through `M20`):**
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
   - `M19`: `small_sort_general_with_scratch` passes `[0, 0]` (`offset0, offset0`) instead of `[0, len_div_2]` to `extend_both_halves__VeriFast_wrapper`.
   - `M20`: `extend_both_halves_steps__VeriFast_wrapper` repeats `offset0` instead of extending `offset1` (`len_div_2`).
   Every mutant is required to fail with a specific VeriFast verification-failure
   diagnostic (parse, syntax, type, missing-symbol, and rustc errors are rejected).
3. **Structural-Pin Tamper Tests (`M21`, `M22`):**
   - `M21`: planting `mem::forget(gap_guard);` at the end of `insert_tail` across
     `original/`, `with-directives/`, `verified/`, and `verified_default/` must be
     rejected by `check_pins.py` (`insert_tail` SHA-256 drop-guard pin).
   - `M22`: mutating `for offset in [offset0, offset1]` to `for offset in [offset0, offset0]`
     inside `extend_both_halves__VeriFast_wrapper` must be rejected by `check_pins.py`.
4. **Refinement Tamper Tests (`M23`, `M24`):**
   Mutating `has_efficient_in_place_swap` in either `verified/` (`M23`) or
   `verified_default/` (`M24`) without matching `with-directives/` must be
   rejected by `refinement-checker`.
