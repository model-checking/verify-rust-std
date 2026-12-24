# Negative Mutation & Tamper Suite for `core::slice::sort::shared::smallsort`

This directory verifies that the VeriFast 26.10 proof and `refinement-checker` setup in
[`../smallsort.rs/`](../smallsort.rs/) genuinely catch real memory-safety bugs, functional
sorting bugs, and unauthorized edits between `rewritten/` and `verified/` / `verified-defaults/`.

`run_mutants.py` copies `../smallsort.rs/` into a temporary directory (so no duplicate copy of
`smallsort.rs` drifts out of sync with upstream `library/`) and runs:

1. **Positive controls (2/2 must pass):**
   - `verified/smallsort.rs`: `swap_if_less`
   - `verified-defaults/smallsort.rs`: `small_sort_fallback`
2. **UB / memory-safety mutants (6/6 must fail VeriFast verification, not compile/parse):**
   - `UB-1`: `swap_if_less` out-of-bounds pointer offset (`b_pos + 1`)
   - `UB-2`: `sort4_stable` write past end of `dst` (`dst.add(4)`)
   - `UB-3`: `CopyOnDrop::drop` over-length copy (`self.len + 1`)
   - `UB-4`: `small_sort_general_with_scratch` missing scratch-length guard (`if false`)
   - `UB-5`: `sort9_optimal` weakened length guard (`v.len() < 8`)
   - `UB-6`: `insertion_sort_shift_left` missing `offset` bounds guard (`if false`)
3. **Functional sorting-correctness mutants (6/6 must fail VeriFast verification, not compile/parse):**
   - `SORT-1`: `swap_if_less` inverted comparator (`!call_is_less(...)`)
   - `SORT-2`: `sort4_stable` duplicates `hi` instead of writing `lo`
   - `SORT-3`: `merge_up` inverted comparator (`call_is_less_freeze` without `!`)
   - `SORT-4`: `sort9_optimal` reversed sorting-network wire `(0, 3) -> (3, 0)` (with matching ghost step)
   - `SORT-5`: `sort13_optimal` reversed sorting-network wire `(0, 12) -> (12, 0)` (with matching ghost step)
   - `SORT-6`: `verified-defaults/smallsort.rs`: `small_sort_fallback` calls `insertion_sort_shift_left` with unsorted prefix `offset = 2`
4. **Refinement-tamper tests (2/2 must fail `refinement-checker`):**
   - `TAMPER-1`: hidden 1-line change in `verified/smallsort.rs` (`v.len() < 8`)
   - `TAMPER-2`: hidden 1-line change in `verified-defaults/smallsort.rs` (`v.len() < 8`)

## Running locally

```bash
cd verifast-proofs/core/slice/sort/shared/smallsort.rs-negative
PATH="$PWD/../../../../..:$PATH" bash verify.sh
```
