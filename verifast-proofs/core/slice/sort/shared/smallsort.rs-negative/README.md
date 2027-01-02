# Small-sort specification regression cases

Each patch changes a temporary proof crate. The driver emits metadata with
`nightly-2026-09-25` and focuses VeriFast 26.10 on the affected function.
N12 uses the refinement checker. All twelve cases compile and are rejected
at their named obligations. The driver requires metadata compilation to exit
0 and the selected checker to exit 1 with the expected diagnostic. It runs
every process serially and loads the same supplemental specification as the
positive driver. Pass a case identifier to `bash verify.sh` to run that case
alone.

| Case | Mutation | Proof obligation |
| --- | --- | --- |
| N01 | Advance the second compare-exchange index | In-bounds pointer and initialized element |
| N02 | Advance past the beginning of the insertion segment | Predecessor pointer within the allocation |
| N03 | Omit the final insertion copy | Restore the logical gap and preserve the elements |
| N04 | Write the minimum into the source region | Separate source and destination permissions |
| N05 | Copy the minimum twice | Preserve multiplicities |
| N06 | Reverse the middle outputs | `sort4_stable` sortedness postcondition |
| N07 | Overlap the second eight-element output and workspace | Disjoint scratch ranges |
| N08 | Start the backward merge at destination index zero | In-bounds destination predecessor |
| N09 | Omit the closing pointer comparisons | Consume each input exactly once on normal return |
| N10 | Remove the last 13-element compare-exchange | Discharge the final network step and prove order |
| N11 | Write through a `Cell` in the comparison | Establish the exclusive permission required for the write |
| N12 | Change the network's split threshold from 18 to 17 | Preserve the original branch predicate under refinement |

N06 requires strictly increasing input keys under a strict weak order. The
reversed middle pair still satisfies the permutation postcondition. The
driver checks that VeriFast reports the ordering failure at
`sort4_stable`'s own `is_sorted` postcondition.

N08 instantiates the starting destination at the allocation boundary in
the real `merge_down` contract.

For N10, applying the compare-exchange sequence to the bits
`0111111100000` produces `0000010111111` when the last comparison is
omitted. The inversion is at indices 5 and 6, using zero-based indices.

N11 gives `CellMutatingCmp` a fractional read
permission and requires the cell to retain its original value. `Cell::set`
requires full write permission.

`bash update.sh` reapplies the case patches to temporary copies of the current
proof sources and refreshes their context only after all patches apply.
