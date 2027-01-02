# SmallSort proofs

`original/smallsort.rs` is the byte-for-byte snapshot of the core implementation.
`native-directives` adds two MIR exporter mutability directives.
`with-directives.patch` expands the insertion guard copy on normal return.
Stock VeriFast 26.10 lowers `TerminatorKind::Drop` to `drop_in_place`, so
the two added lines expose the normal-return effects of `CopyOnDrop::drop`.
Both units verify the destructor body directly.
The first refinement check compares the native directives with the original
snapshot. Two further checks compare the expanded source with the proof units.

## Proof units

| Unit | Trait implementations checked |
| --- | --- |
| `verified/default_impls` | The three default `small_sort` implementations |
| `verified/specialized_impls` | The three specialized `small_sort` implementations |

Both units check the fourteen sorting and merge helpers, the
`has_efficient_in_place_swap` heuristic, and `CopyOnDrop::drop`. They use the
same unsplit `sort4_stable` proof. Its `four_cells` predicate represents the
four constant-offset source cells. The proof follows the selected places
through each comparison and returns a permutation of the source values
after the comparisons. Mutable comparisons transfer element ownership to
the destination. In the read-only modes the source values are preserved.
Functional mode also proves sortedness for a strict weak order.

`swap_if_less` accepts every pair of in-bounds indices. Equal indices
lend two shared references from one place, including for a comparator with
interior mutability. Functional calls with increasing indices provide the
compare-exchange step used by the fixed networks.

The fixed networks in `sort_theory.rs` project comparisons to zero-one
sequences. `sort9_optimal` and `sort13_optimal` are safe functions with
contracts for all three comparison modes. Their `safety_proof` blocks carry
exclusive element ownership through comparisons in `SafetyNonFreeze`. Each
unit has 13 explicit `safety_proof` blocks across 12 SmallSort declarations
and the `PureTaggedLt::call_mut` witness. `verify.sh` checks the declarations
and safety proofs of both fixed networks in each unit.
Insertion and bidirectional merging use list invariants for their initialized
regions and the remaining elements. The permutation proof
reorders `foreach` ownership one occurrence at a time. The zero-sized
element lemmas derive value equality from the empty byte representation.

## Supplemental specifications

- `SafetyNonFreeze` carries exclusive ownership of the two places compared by
  `call_is_less_general__VeriFast_wrapper`. A call can update both values and
  the comparator state. The insertion guard retains its reference to the
  temporary through subsequent comparisons.
- `freeze_witness__VeriFast_wrapper` uses the Rust `FreezeMarker` bound to
  enable `SafetyFreeze`. Comparisons can return arbitrary Boolean values and
  change comparator state while preserving the element values.
- `FunctionalMode` relates comparison results to the modeled relation.
  The `PureTaggedLt::call_mut` contract proves the key comparison directly
  and refines the standard `FnMut` prototype. A separate generic call
  witnesses the `cmp(a, b)` dispatch. `CellMutatingCmp` witnesses the
  exclusive write permission required by its interior-mutating comparison.
  The same comparator is used at reverse and equal indices and in the
  four-element sort.
- The scratch bridges own the ranges backed by the 48- and 32-element stack
  objects until the matching end lemmas restore the stack places. The
  `scratch_len_req__VeriFast_wrapper` and `scratch_len_plus_8__VeriFast_wrapper`
  model wrapping additions. The proof derives the unwrapped bounds from
  the slice layout and restores the typed scratch array and its element
  ownership at the original capacity. Stock VeriFast 26.10's
  `std/lib.rsspec` models `MaybeUninit<T>` with a positive size equal to
  `size_of::<T>()`, which limits the typed scratch proof to nonzero-sized
  elements. The non-`Copy` witness checks the sorting contracts at the
  call site with two `[Tagged; 0]` elements. `Unit` and 64-byte-aligned
  `NonCopyUnit` Kani contract harnesses exercise lengths `0`, `1`, `2`, `8`,
  `16`, and `32` through stable dispatch and scratch sorting. The default
  Freeze implementation exercises the same lengths for `NonCopyUnit` through
  `small_sort_general`. The scratch proofs allow every valid capacity,
  including capacities above 48.
- `forget_copy_on_drop__VeriFast_wrapper` models forgetting the guard after
  the explicit copy. Its contract transfers no source or destination permissions.
  `verify.sh` compares the specialization dispatch contract with both
  `UnstableSmallSortFreezeTypeImpl` contracts.

`std_extra.rsspec` supplies the trusted contracts for the comparator, layout,
and arithmetic bridges, and the diverging ordering panic. It also exposes the
two persistent referent shares of an owned pair for the `FnMut` proof.
The layout contracts
are for the concrete `MaybeUninit` types in the Rust wrapper signatures. The
refinement checker checks the Rust wrapper bodies against the snapshot
operations. The wrapping addition bridge embeds the one-element offset used
by both merge cursors.

The driver uses `-ignore_unwind_paths` like
[LinkedList](../../../../../alloc/collections/linked_list.rs/) and
[RawVec](../../../../../alloc/raw_vec/mod.rs/). VeriFast checks safety and
sorting postconditions on normal return. The bounded Kani `DropCounter`
harnesses cover destruction accounting.

Kani's `Tagged` and `BitTagged` `probe_count` contracts count complete values
including tags. Its compare-exchange contract checks the relative order of a
tied pair. Equal-key relative order across a complete sort needs a positional
property beyond these counts and VeriFast's generic `is_perm` and `is_sorted`.

The Kani suite has 99 default harnesses. The 17-byte and length-32 stable
scratch fixtures vary the last element of an otherwise constant input.
The `scratch_tail_32` harness uses a symbolic tag for the sole lower key
and covers its move to the front. It uses the verified contracts for the
eight-element sorts and the length-32 merge, and executes its insertions
directly. The stable dispatch proof calls the verified scratch contract on
the same fixture. The 86-byte insertion and dispatch fixtures use the same
pattern at length 16. The ordered `Cell` fixture allows an outlying key at
either end at that length. The length-16 Bits and MutatingCell insertion
proofs start at offset 15 and exercise one final insertion. At lengths 16
and 17, the `BitTagged` stable dispatch proofs cover the minimum and full
48-element scratch capacities. The `WideBitTagged` merge requires and
preserves values in `0..=3`, matching the values generated by verified stubs.

The unordered network proofs group lengths `0`, `1`, `2`, `8`, `9`, and `12`
in one harness and lengths `13`, `16`, and `17` in another. Lengths `18` and
`19` share a two-region proof, and length `32` has a separate proof. The
`sort9_optimal` and
`sort13_optimal` contracts each have an unordered proof for the region
lengths used by the network.

## Source audit

1. Both `sort4_stable` source and destination ranges need separate
   permissions for the four nonoverlapping copies.
2. `sort8_stable` reads its input and writes the output and workspace. The
   workspace needs separate permissions from both other ranges.
3. For a nonzero-sized element, `merge_down` needs an in-bounds predecessor
   for its destination. The bidirectional caller's destination indices are
   at least `len - len / 2` on that path.
4. For zero-sized types at lengths 18 through 32, the network loop compares
   region pointers with equal addresses and can continue indefinitely. The
   production unstable sort and partial sort return before dispatching on
   zero-sized elements.
5. The layout obligation for `MaybeUninit<[T; 48]>` is local to the stack
   object. The dispatch multiplication bridge constrains its result to
   `usize` and the branch compares that result to the 4096-byte budget.

## Running the checks

Run `bash verify.sh` in this directory for the snapshot, refinement, and
positive VeriFast checks. The driver checks the verification log for each
helper and witness in both units. It checks the three trait names in each
unit against the reported source declaration and requires a verified
`PureTaggedLt::call_mut` log entry.

All twelve cases in the [negative suite](../smallsort.rs-negative/) pass
metadata compilation and are rejected at their expected proof or refinement
obligations. Both drivers run serially with a 120-second timeout and 6 GiB
virtual memory limit per verifier invocation.
