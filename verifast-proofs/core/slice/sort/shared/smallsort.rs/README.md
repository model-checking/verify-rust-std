# Challenge 8: `SmallSort` (VeriFast) — PARTIAL: memory safety only

`original/` holds the library's `slice/sort/shared/smallsort.rs`, unchanged; `verify.sh` checks that. `verified/` is the same code with contracts
and proofs. `with-directives/` is a step between the two for the refinement checker: `original/` plus two annotations for VeriFast,
`let /*@~mut@*/ v_b_swap_tmp` and `let /*@~mut@*/ tmp`. The refinement checker shows that `verified/` refines `original/`, in two steps.
The runtime code differs in one way: `verified/` names the results of some calls in a `let` of their own. These are the comparator's answers, one
pointer, one slice, and the `()` of `insert_tail` in `insertion_sort_shift_left`.

**This is a partial solution.** The challenge asks for two things: memory safety of seven functions, and contracts saying that the three
`small_sort` functions sort. **The second is done for three of the six versions of `small_sort`:** both versions of
`StableSmallSortTypeImpl::small_sort` and the default version of `UnstableSmallSortTypeImpl::small_sort` (for the default versions: for
`Freeze` types). Not for `UnstableSmallSortFreezeTypeImpl::small_sort`, nor for the version of `UnstableSmallSortTypeImpl::small_sort` that
calls it (see "What is not proved"). Below them, `insert_tail`, `insertion_sort_shift_left`, `small_sort_fallback`, `sort4_stable`,
`bidirectional_merge`, `sort8_stable`, `small_sort_general_with_scratch`, `small_sort_general`, `sort9_optimal` and `sort13_optimal` have a sorted contract (see "Sorted").


## What is proved
For any `T` and slices of any length (3832 statements, 0 errors), free of undefined behavior when the contract is met:
- `<T as StableSmallSortTypeImpl>::small_sort`, `<T as UnstableSmallSortTypeImpl>::small_sort` and
  `<T as UnstableSmallSortFreezeTypeImpl>::small_sort`, each in both of its impls (the default one and the specialized one);
- `swap_if_less`, `insertion_sort_shift_left`, `sort4_stable` and `has_efficient_in_place_swap`.

`verify.sh` checks that VeriFast names each of them as verified. The functions they call are verified too, each against its own contract:
`insert_tail`, `sort8_stable`, `sort9_optimal`, `sort13_optimal`, `bidirectional_merge`, `merge_up`, `merge_down`, `small_sort_fallback`,
`small_sort_general`, `small_sort_general_with_scratch`, `small_sort_network`, and the guard's `drop`.

**The same elements.** For types without a cell inside (`Freeze`), most of these contracts also promise that the same elements are there
afterwards, in some order. Not the unstable `small_sort` for `Freeze` types, which calls another version through a trait; and the two default
`small_sort` versions promise it only for `Freeze` types, which Rust never uses them for.

## Sorted
For a `Freeze` T, `insert_tail`, `insertion_sort_shift_left`, `small_sort_fallback`, `sort4_stable`, `bidirectional_merge`, `sort8_stable`,
`small_sort_general_with_scratch`, `small_sort_general`, both versions of `StableSmallSortTypeImpl::small_sort` and the default version of
`UnstableSmallSortTypeImpl::small_sort` also promise that the result is sorted, in this form.
The caller chooses a relation `rel` (a ghost argument). The postcondition names the calls `cs` of the comparator during the call, one after the
other, with the two values and the answer of each. It says: if every answer in `cs` is what `rel` says, and `rel` is an order on the elements (a
strict weak order: asymmetric, and "not less than" is transitive), then the result is sorted by `rel` (no later element is less than an earlier
one). `insert_tail` asks for this of all elements but the last, and `insertion_sort_shift_left` of `v[..offset]`, as their comments say.
`bidirectional_merge` asks it of both halves, and promises it only for a `T` with a size (a zero-sized `T` has one value, so its callers get
the order from that). Its proof needs no assumption that the two pointer pairs meet: the merge's own final check gives that, and the order
comes from the front part being sorted and no greater than what the forward pointers have left, and the same for the back part.
`merge_up` and `merge_down` say which call of the comparator they made. `sort8_stable` gets its order from its two `sort4_stable` and the merge.
`small_sort_general_with_scratch` gets it from the two presorts (`sort8_stable`, `sort4_stable`, or one element), `insert_tail` for each
further element of a half, and the merge. Its loops carry, for each half, a flag that is true if the part done so far is sorted, and a
predicate `sorted_if` that holds the condition under which the flag holds. The `small_sort` versions pass the caller's relation on; a safe
caller passes none. The default versions of `small_sort` promise the order only for `Freeze` types, and Rust uses the
specialized versions for those, so of the `small_sort` versions only `StableSmallSortTypeImpl::small_sort#1` promises an order that a
program meets. For other types a comparator can change the elements through a cell, and nothing is promised about the order. Together with the permutation that the contracts already promise, this is a sort. Nothing is assumed about the comparator: a caller that
wants the sorted result has to show that the answers fit `rel`.

**The sorting networks.** For a `Freeze` T, `sort9_optimal` (`sort13_optimal`) also promises in this form that its first 9 (13) elements are
sorted. `swap_if_less` names its one call of the comparator and says, in the predicate `cx_done`, that the two cells changed places if its answer
was true and stayed if false. The proof is the 0-1 principle, all proved: for a threshold `y`, the bit of a value `x` is "`x` is not less than
`y`"; if `rel` is an order, a compare-exchange gives the AND and the OR of the two bits (`cx_bits_intro`), so for each threshold the bits of
the output are what the network does to the bits of the input. That the network sorts every list of bits is a propositional fact about the
fixed network, which VeriFast's prover checks (`thr9`, `thr13`). Taking each output element as the threshold then gives the order
(`thr_sorted`). The networks keep track of what each cell holds (`netc`, `net_hole2`), under a new name for the start, so the prover never
unfolds the caller's list.

The facts about a call come from VeriFast's contract of `FnMut::call_mut` (`fn_called`) and the lemma `std::ops::answered_intro`, both in
`bin/rust/std/lib.rsspec` of the VeriFast named below, where they are marked as trusted. `answered_intro` says that a call with two references
that point to fixed values for the whole call answered about those values. Of these functions, all but `bidirectional_merge` and `sort8_stable`, and also `merge_up` and `merge_down`, are checked with the paths after a panic,
and so are the 95 lemmas added for this (17 of them for the sorting networks).

## What is not proved
- **Order, for `UnstableSmallSortFreezeTypeImpl::small_sort` (both versions) and the version of `UnstableSmallSortTypeImpl::small_sort` for
  `Freeze` types.** VeriFast checks that the contract of a safe trait fn follows from the one that its signature gives, so the trait's contract
  can't promise an order, and the version that calls it through the trait gets none. Also, the version for `Copy` types may use
  `small_sort_network`, whose order isn't proved (its `sort9_optimal` and `sort13_optimal` now are). In its loop VeriFast cannot rule out that
  `region.as_ptr() != v_base` holds for the first half, whose pointer has `v_base`'s address: the slice that `from_raw_parts_mut` makes is a new
  pointer, and VeriFast's contract says nothing of its origin. On that path the second half would be merged unsorted. They pass no relation to
  the functions they call.
- **Panics, for most functions.** Only the functions in the first table below are checked for what happens after a panic. For the others nothing is
  promised then: not safety, and not that the same elements are still there. That includes four of the six versions of `small_sort`: all but the
  default ones for types that aren't `Freeze`.
- **Builds with overflow checks, for the same functions.** `len + 16` in `small_sort_general_with_scratch` can overflow for types of size zero, and
  `size_of::<T>() * 48` in two versions of `small_sort_threshold` for types of more than about 3.8 * 10^17 bytes. With overflow checks, those panic.
- **Some uses of a `&mut` after its memory was touched through another pointer.** VeriFast doesn't notice all of them. We read the functions for
  this by hand.

## Panics
`verify.sh` runs VeriFast twice. The first run covers every function, without the paths after a panic. The second covers those paths and overflow
too, for these functions:

| Function | Can it panic? | After the panic |
|---|---|---|
| `has_efficient_in_place_swap`, `CopyOnDrop::drop`, `StableSmallSortTypeImpl::small_sort_threshold`, `StableSmallSortTypeImpl::small_sort_threshold#1`, `UnstableSmallSortTypeImpl::small_sort_threshold` | never | |
| `insert_tail`, `insertion_sort_shift_left`, `small_sort_fallback`, `StableSmallSortTypeImpl::small_sort`, `UnstableSmallSortTypeImpl::small_sort` | only if `is_less` does | every element is in the slice, once. They are the same elements for `Freeze` types, in some order. If `insert_tail` had made a gap, its guard has filled it |
| `merge_up`, `merge_down` | only if `is_less` does | nothing has been written to `dst` |
| `sort4_stable` | only if `is_less` does (1) | the four elements are in their own places, each once. Nothing has been written to `dst` |
| `swap_if_less` | only if `is_less` does (1) | both elements are in their own places, each once (2) |
| `sort9_optimal`, `sort13_optimal` | only if `is_less` does (1) | every element is in the slice, once. They are the same elements for `Freeze` types, in some order: the two that were being compared are in their own places, and the others are where the swaps before left them |
| `panic_on_ord_violation` | always | it touches nothing |

A name with `#1` is the specialized version of a trait function, and the same name without it the default version. "In their own places" means
unchanged for `Freeze` types. The comparator can change other elements through a cell inside them.

(1) VeriFast's contract of `select_unpredictable` doesn't rule out a panic. The same holds after one. (2) `swap_if_less` also calls `ptr::copy`
after its elements have moved. VeriFast's contract of `ptr::copy` says that it doesn't unwind. That is a trusted text of the VeriFast named below
(see "The changed VeriFast"): `ptr::copy` only copies memory, and its check of the preconditions in debug builds aborts, it doesn't unwind.

For `sort9_optimal` and `sort13_optimal`, the postcondition after a panic is the state at that moment (VeriFast runs no ghost code after a panic):
the slice without the two elements of the compare-exchange that panicked, and those two as `swap_if_less` gives them back. The lemma
`net_panicked`, proved, makes the whole slice of it again. Each of the two functions has a `safety_proof` that calls it, so a safe caller gets
the slice back after a panic.

Not proved, for these functions. That includes the use of the guard in `small_sort_general_with_scratch`.

| Function | Can it panic? (from reading the code) |
|---|---|
| `small_sort_network` | if `is_less` does, or through `bidirectional_merge` |
| `bidirectional_merge`, `sort8_stable` | if `is_less` does, or through `panic_on_ord_violation`, if the answers of `is_less` contradict each other so that some element would be taken twice and another never |
| `small_sort_general_with_scratch`, `small_sort_general` | for the same two reasons, or if `len + 16` overflows in a build with overflow checks |
| the other four `small_sort` | if the function they call does |
| the other three versions of `small_sort_threshold` | only in a build with overflow checks, for types of more than about 3.8 * 10^17 bytes |

model-checking/verify-rust-std#762 was the first to write down what should hold after a panic, for some of these functions, among them
`insertion_sort_shift_left`, `small_sort_fallback` and `small_sort`. Ours was done separately.

## Contracts that are narrower than the code
Every call in the standard library meets these contracts. Other callers might not.

| Function | Narrower than | The contract asks for |
|---|---|---|
| `bidirectional_merge` | **the signature,** which takes a plain `&[T]` | elements that are known not to change during a loan. For a general `T: Freeze` we can only get that from full ownership, not from a shared slice alone. All three callers own the elements |
| `merge_up`, `merge_down` | the comment: valid to read, no aliasing | elements that can't change, so in practice a `T` without a cell inside |
| `sort4_stable` | the comment: "valid for 4 reads" | full permission for the four elements |
| `swap_if_less` | the comment, which doesn't exclude equal positions | `a_pos != b_pos` |

## Assumptions
1. **Contracts of library functions** in VeriFast's `bin/rust/std/lib.rsspec`, and the rules this VeriFast has for `Freeze` types
   (`share_Freeze_begin`, `share_Freeze_end`, `init_ref_frozen`), which VeriFast takes as true. `swap_if_less` and `insert_tail`, and so their
   callers, rest on these.
2. **VeriFast and its refinement checker.** This VeriFast has known soundness bugs that aren't fixed, in upstream VeriFast and in our changes.
3. **Two rules of VeriFast's library that are marked as unchecked**, both already in release 26.10 and unchanged by the changes.
   - `frac_borrow_sep` in `bin/rust/rust_belt/lifetime_logic.rsspec`. The proof calls it by name, once, in the lemma `frozen_seg_ref`, to
     join the borrow for the first element of a frozen slice with the one for the rest. The comment above it reads: "Not in RustBelt; TODO: check soundness!". We rely on the
     rule being true as VeriFast states it. The mark says that nobody has checked it, and we have not either. That is not a claim that it is wrong.
   - `reborrow_slice_ref` in `bin/rust/aliasing.rsspec`. It does not appear in the proof by name: VeriFast inserts a call wherever the code takes a new
     shared reference to a slice from an existing shared reference. `small_sort_general_with_scratch`, `sort8_stable` and `bidirectional_merge` use it.
     It says that the new reference equals the old one, and that this does not panic. It asks for nothing (`req true; // TODO`), so VeriFast
     does not check here that the memory is still there. It gives no permission to read it. So we rely on the old reference being valid, which nothing here checks.
     The mark says that nobody has checked the rule, and we have not either. That is not a claim that it is wrong.

There is no `assume` and no assumed function body in `verified/`; the one `assume` is the library's own call of `intrinsics::assume`.

We also planted 153 faults, each a single change to `verified/` before the panic paths were added, and checked that VeriFast refuses each one in the
expected function, at the expected line and for the expected reason. For the second run we planted 27 more, 12 of them
about the guard and the elements after a panic. Each is refused in the expected function and for the expected reason. They are not included here.

## Run
**This proof uses a changed VeriFast**: release 26.10 plus not yet released changes, commit `e35fa29fc51725652c0aefefa74e6701156e78e7` of
https://github.com/tonygair/verifast (see "The changed VeriFast"). To build it and check everything, on Linux (x86_64) or macOS (arm64), in this
folder:

```
bash build-verifast.sh ~/vf-ch8 && PATH=~/vf-ch8/bin:$PATH VFTARGET=aarch64-unknown-linux-gnu bash verify.sh
```

`.github/workflows/verifast-challenge-8.yml` runs the same two scripts. The options for VeriFast: `-skip_specless_fns` in both runs,
`-ignore_unwind_paths` and `-wrapping_arithmetic` in the first, `-allow_dead_code` and `-focus` (one function at a time) in the second.

## The changed VeriFast
Release 26.10 cannot check these files. The changes add what is missing, and repair soundness bugs that we found on the way. They have not been
reviewed by VeriFast's maintainers; we offered them in verifast/verifast#1073. **Whoever accepts this proof also relies on these changes.**
Lines added, from release 26.10 (commit `f76012fb`) to commit `e35fa29f`, not counting tests:

| Part of VeriFast | Lines added | What changes |
|---|---|---|
| `bin/rust` (specifications, trusted) | 2609 | Contracts of library functions, rules for mutable chunks and raw slices, and rules about Rust's types |
| `src/rust_frontend/vf_mir_exporter`, `vf_mir` | 7719 | Reads more of rustc's output, and refuses programs on which VeriFast would be unsound |
| `src/rust_frontend/vf_mir_translator` | 3446 | Associated types, contracts on trait methods, loops, `-track_ref_mut`, where a local's storage begins and ends |
| `src/refinement_checker` | 2234 | Compares more than 26.10 does |
| the rest of `src` | 3097 | Support for the above in the verifier, and soundness repairs |

- **What is checked.** `build-verifast.sh` fetches commit `e35fa29fc51725652c0aefefa74e6701156e78e7` of https://github.com/tonygair/verifast
  (branch `local-outlives-on-a96c052c-2026-12-24`), and stops unless it has the expected Git tree hash (`cb1e5155e9a4d32d84a8f299b3ad12650d6b4636`).
  The other downloads are pinned by SHA-256 or by Git commit.
- **Where it comes from.** That commit has the history and the tests. It is `a96c052c` (branch `ch8-copy-nopanic-2026-12-23`, which this proof
  used before) plus a soundness repair of the storage of locals: a local's memory ends at its StorageDead (the end of its block) and begins anew
  at its StorageLive, so no pointer or reference to it can be used after its block; no trusted text changes. `a96c052c` is `4ea566a2` (branch
  `ch8-oldx-2026-12-18`) plus one change of a trusted text, below. `4ea566a2` is `289a36c9` (branch `fix/drop-contract-unwind`) plus a soundness repair of
  requires/ensures loops: a loop's `old_x` values no longer reach past the loop, and the loop body may not assign them. The last three changes of
  `289a36c9` are for the second run: loops that have something to drop after a panic, the contract of a guard's own `drop` after a panic, and
  drops that can panic.
- **The one trusted text that `a96c052c` adds**, in `bin/rust/std/lib.rsspec`: `on_unwind_ens false` in each of the four inner `ens` clauses of
  the contract of `ptr::copy`, with this comment above it. Tony Gair approved the text for this proof on 23 December 2026 at 21:36; the comment,
  written before that, still calls it "scratch, not approved".
  ```
  // TRUSTED (Ch8, scratch, not approved): `on_unwind_ens false` in each of the four inner `ens` clauses. An inner `ens` replaces the
  // outer `ens`/`on_unwind_ens` of the contract, and without its own `on_unwind_ens` it allows an unwind that gives back nothing.
  // ptr::copy is an intrinsic that only copies bytes; its debug check of the preconditions aborts (panic_nounwind), it does not unwind.
  ```
  For example, the case of no overlap now reads
  `ens [f](src as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs &*& (dst as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs on_unwind_ens false,`.
  Before it, the contract's outer `on_unwind_ens false;` had no effect, so VeriFast let a call of `ptr::copy` unwind and give back nothing; that is
  why `swap_if_less` promised nothing about its two places after such a panic. The commit adds `tests/rust/ptr_copy_no_unwind.rs`, which passes with
  it and is refused by `4ea566a2`.

The idea of building a changed VeriFast inside a solution comes from model-checking/verify-rust-std#828. Once a release has these changes, the
proof can be called from `check-verifast-proofs.sh`, and the build script and the workflow can go.
