# Challenge 22 primary assumption ledger

This ledger is generated from the exact Round 2 repository payload. It separates the **primary CI claim** from the optional callback research supplement.

## Seven named imported laws

| ID | Symbol | Declaration line | Calls in primary iterator proof | Role |
|---|---|---:|---:|---|
| L1 | `Searcher_state_cancel` | 13 | 3 | Destructively cancel the opaque module refinement into native ownership. |
| L2 | `Searcher_state_send` | 18 | 9 | Move the opaque refinement between threads only under the native Send fact. |
| L3 | `Searcher_share_refinement` | 32 | 3 | Turn a full borrow of the refined slot into native sharing plus an observation. |
| L4 | `Searcher_shared_mono` | 36 | 1 | Restrict a shared observation to a shorter included lifetime. |
| L5 | `Searcher_shared_sync` | 40 | 1 | Move a shared observation between threads only under the native Sync fact. |
| L6 | `Searcher_shared_init_ref` | 47 | 2 | Transport sharing and the observation to a genuinely initialized reference. |
| L7 | `require_double_ended_contract` | 154 | 6 | For a live assumed-correct searcher whose type carries DoubleEndedSearcher, expose the non-crossing joint-history fact used by double-ended iterator wrappers. |

These seven declarations are not body proofs. They are the explicit Pattern-module interpretation used by the generic iterator proof. The challenge specification permits assuming the safety and functional correctness of `library/core/src/str/pattern.rs`; the review question is whether these declarations faithfully state that permitted behavior.

## Other imported Pattern contracts

The proof also imports the constructor, getter, directional-match, and exclusive-reference contracts listed in `ASSUMPTION_LEDGER.json`. “Seven” therefore does **not** mean seven total assumptions. It means six named generic lifecycle laws plus one double-ended semantic law.

## Explicit `assume_correct` bodies in the positive primary proof

| Function | Location | Basis |
|---|---|---|
| `next_code_point` | `validations.rs:50` | Challenge assumption for `validations.rs` |
| `next_code_point_reverse` | `validations.rs:109` | Challenge assumption for `validations.rs` |
| `utf8_char_width` | `validations.rs:172` | Challenge assumption for `validations.rs` |
| `sum32__VeriFast_wrapper` | `iter.rs:853` | Exact fixed32 Kani bridge replayed by R1 |

## Primary-path exclusion

The callback field-variance verifier extension—including its internal `#assume false`—is **not** in the R1/R2 repository workflow, the generic positive proof command, or the primary claim. It remains optional research evidence in the larger offline R2 archive only.

## Claim boundary

The primary claim is an unbounded local proof of the 16 Challenge 22 target slots under the explicit contracts above, with 2,404 statements in the main profile and 2,511 with composed clients in both debug-assertion modes. It is not a claim of verifier soundness, remote CI completion, committee acceptance, merge, or award.
