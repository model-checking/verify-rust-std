# Challenge 8: negative tests

Each file in `mutants/` is a patch to `../smallsort.rs/verified/` that breaks the proof or the code. `verify.sh` checks that every
one of them is refused:

- First, the proof without mutants has to pass, with the same VeriFast, the same refinement checker and the same options: the
  refinement check of `verified/` against `with-directives/`, and every function that a mutant changes, in the run the mutant
  names. Otherwise a mutant could fail for a reason of its own.
- A mutant marked `Refused-by: verifast` has to be refused by VeriFast, with the message that starts as its `Expect` field says.
  VeriFast checks only the function that the mutant changes (`-focus` on its `Focus` line), so the error is an error in that
  function. Every mutation replaces one line by one line, so that line is the same with and without the mutant.
- `Run: first` uses the options of the first run of `../smallsort.rs/verify.sh` (`-ignore_unwind_paths -wrapping_arithmetic`).
  `Run: panics` uses those of its second run, which checks the paths after a panic. Both add `-allow_dead_code`, because with
  `-focus` the functions not focused on count as dead code.
- A mutant marked `Refused-by: refinement-checker` has to be refused by the refinement checker (step 2 of
  `../smallsort.rs/verify.sh`). These keep the code safe but change it. Only the comparison with the original catches them.

Like `../smallsort.rs/verify.sh`, this needs the changed VeriFast that `../smallsort.rs/README.md` names. So it is run by
`.github/workflows/verifast-challenge-8.yml` and is not called from `check-verifast-proofs-negative.sh`. With release 26.10, every
mutant would fail, but for the wrong reason.

## The mutants

**`P-*` (28): a false postcondition.** The postcondition of the function also says `1 == 2`. A proof that still passed would
prove nothing. There is one for each function that VeriFast verifies with a body in the first run, but one. `panic_on_ord_violation`
returns `!`: it never returns, so any postcondition of it holds. Its mutant would say nothing.

**`U-*` (14): a false postcondition after a panic.** The same, in `on_unwind_ens`, in the second run. That run checks 17 functions.
Five of them say `on_unwind_ens false` (they do not panic), so they have no such mutant: the three `small_sort_threshold`,
`CopyOnDrop::drop` and `has_efficient_in_place_swap`. The other 12 have one each. Two more:
- `U-sort9-optimal-only-select`: sort9_optimal says that a panic can only start in `select_unpredictable`, not in the comparator. Refused where
  a compare-exchange can panic in the comparator.
- `U-net-panicked-in-place`: the lemma net_panicked says that after a panic the elements are in their first order, not only the same ones in
  some order. Refused at its postcondition.

**`M-*` (25): a mutated body.**
- `M-sort9-optimal-past-end`, `M-sort13-optimal-past-end`: the last compare-exchange of sort9_optimal (sort13_optimal) takes the element one past the end. Refused by VeriFast in the second run.
- `M-insertion-sort-offset-past-end`: insertion_sort_shift_left lets offset be one past the length, so it starts one element past the end. Refused by VeriFast.
- `M-insertion-sort-step-two`: insertion_sort_shift_left steps two elements at a time, so it can step past the end. Refused by VeriFast.
- `M-insert-tail-sift-two`: insert_tail starts two elements before the tail, which is before the start of a run of two. Refused by VeriFast.
- `M-sort4-stable-write-twice`: sort4_stable writes the second-largest element over the second-smallest, so one slot stays empty. Refused by VeriFast.
- `M-sort4-stable-write-past-end`: sort4_stable writes the largest element one past the end of the four. Refused by VeriFast.
- `M-swap-if-less-same`: swap_if_less compares and swaps an element with itself. Refused by VeriFast.
- `M-freeze-small-sort-1-threshold`: the specialized small_sort of UnstableSmallSortFreezeTypeImpl picks the sorting network for fewer types. Refused by the refinement checker.
- `M-general-with-scratch-more-scratch`: small_sort_general_with_scratch asks for one more slot of scratch before it sorts. Refused by the refinement checker.
- `M-insert-tail-no-move-when-less`: insert_tail leaves the last element in place when it is less than the one before it, and moves it when it is not. Memory-safe; refused by VeriFast because the result is not sorted.
- `M-insert-tail-stop-at-less`: insert_tail stops shifting at an element that the last one is less than. Memory-safe; refused by VeriFast because the result is not sorted.
- `M-insertion-sort-skip-all`: insertion_sort_shift_left inserts nothing. Memory-safe; refused by VeriFast because only `v[..offset]` is sorted.
- `M-fallback-offset-two`: small_sort_fallback takes its first two elements as sorted. Memory-safe; refused by VeriFast because the result need not be sorted.
- `M-sort4-lo-hi-swapped`: sort4_stable writes the larger of its two middle elements first. Memory-safe and still a permutation (the ghost call of `sort4_out_perm` is changed to match); refused by VeriFast because the result is not sorted.
- `M-merge-up-compare-swapped`: merge_up asks is_less(left, right), so it takes the greater element. Memory-safe; refused by VeriFast where the references for that call are passed.
- `M-sort8-right-half-unsorted`: sort8_stable copies its second four elements without sorting them. Refused by VeriFast where the proof looks for the calls of that sort.
- `M-general-with-scratch-no-insert`: small_sort_general_with_scratch copies each further element of a half without insert_tail. Memory-safe; refused by VeriFast where the state of the half says that the part done so far is sorted.
- `M-general-no-sort`: small_sort_general does not call small_sort_general_with_scratch. Memory-safe; refused by VeriFast because the result is not sorted.
- `M-stable-small-sort-skip-two`: the default StableSmallSortTypeImpl::small_sort leaves a slice of two elements as it is. Memory-safe; refused by VeriFast where the proof says that a slice it does not sort has at most one element.
- `M-stable-small-sort-1-offset-two`: the specialized StableSmallSortTypeImpl::small_sort calls insertion_sort_shift_left with offset 2. Memory-safe; refused by VeriFast because the result need not be sorted.
- `M-unstable-small-sort-offset-two`: the default UnstableSmallSortTypeImpl::small_sort calls insertion_sort_shift_left with offset 2. Memory-safe; refused by VeriFast because the result need not be sorted.
- `M-sort9-optimal-reversed-cx`, `M-sort13-optimal-reversed-cx`: the last compare-exchange of sort9_optimal (sort13_optimal) is on cells 6 and 5, so it puts the greater element first. Memory-safe; refused by VeriFast where the proof takes that exchange's comparison for cells 5 and 6.
- `M-swap-if-less-compare-swapped`: swap_if_less asks is_less(a, b) instead of is_less(b, a). Memory-safe; refused by VeriFast where the references for that call are passed.

**`S-*` (15): a sorted postcondition that is too strong.** Each drops one condition of a sorted postcondition, or widens it, so that it is false.
- `S-insert-tail-no-sorted-prefix`: insert_tail no longer asks that all elements but the last were sorted.
- `S-insertion-sort-no-sorted-prefix`: insertion_sort_shift_left no longer asks that `v[..offset]` was sorted.
- `S-fallback-no-order`: small_sort_fallback no longer asks that the relation is an order.
- `S-sort4-no-order`: sort4_stable no longer asks that the relation is an order.
- `S-merge-no-right-half-sorted`: bidirectional_merge no longer asks that the right half was sorted.
- `S-sort8-no-order`: sort8_stable no longer asks that the relation is an order.
- `S-sort9-no-order`, `S-sort13-no-order`: sort9_optimal (sort13_optimal) no longer asks that the relation is an order.
- `S-sort9-ten-sorted`, `S-sort13-fourteen-sorted`: sort9_optimal (sort13_optimal) promises one more sorted element than the network compares.
- `S-general-with-scratch-no-order`, `S-general-no-order`, `S-stable-small-sort-no-order`, `S-stable-small-sort-1-no-order`, `S-unstable-small-sort-no-order`: small_sort_general_with_scratch, small_sort_general, the two versions of StableSmallSortTypeImpl::small_sort and the default UnstableSmallSortTypeImpl::small_sort no longer ask that the relation is an order.

Each patch was made by changing one line (for some `M-*` patches, a few lines, with the ghost code that goes with them) and running `diff -u`. Its header says what it breaks. The whole run takes about 15
minutes on a free machine.
