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

**`U-*` (10): a false postcondition after a panic.** The same, in `on_unwind_ens`, in the second run. That run checks 15 functions.
Five of them say `on_unwind_ens false` (they do not panic), so they have no such mutant: the three `small_sort_threshold`,
`CopyOnDrop::drop` and `has_efficient_in_place_swap`. The other 10 have one each.

**`M-*` (8): a mutated body.**
- `M-insertion-sort-offset-past-end`: insertion_sort_shift_left lets offset be one past the length, so it starts one element past the end. Refused by VeriFast.
- `M-insertion-sort-step-two`: insertion_sort_shift_left steps two elements at a time, so it can step past the end. Refused by VeriFast.
- `M-insert-tail-sift-two`: insert_tail starts two elements before the tail, which is before the start of a run of two. Refused by VeriFast.
- `M-sort4-stable-write-twice`: sort4_stable writes the second-largest element over the second-smallest, so one slot stays empty. Refused by VeriFast.
- `M-sort4-stable-write-past-end`: sort4_stable writes the largest element one past the end of the four. Refused by VeriFast.
- `M-swap-if-less-same`: swap_if_less compares and swaps an element with itself. Refused by VeriFast.
- `M-freeze-small-sort-1-threshold`: the specialized small_sort of UnstableSmallSortFreezeTypeImpl picks the sorting network for fewer types. Refused by the refinement checker.
- `M-general-with-scratch-more-scratch`: small_sort_general_with_scratch asks for one more slot of scratch before it sorts. Refused by the refinement checker.

Each patch was made by changing one line and running `diff -u`. Its header says what it breaks. The whole run takes about four
minutes.
