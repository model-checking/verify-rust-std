# Challenge 22 primary assumption ledger

The primary verifier checks the 16 target slots under the exact imported `pattern.rs` interface. The pinned target itself already declares unsafe `Pattern` and same-haystack construction; current docs corroborate it. See `UPSTREAM_PATTERN_CONTRACT_2026_12_12.json` for the source map.

## Imported lifecycle/resource laws

| ID | Symbol | Main calls | Status |
|---|---|---:|---|
| L1 | `Searcher_state_cancel` | 3 | Imported; no body proof |
| L2 | `Searcher_state_send` | 9 | Imported under native Send fact |
| L3 | `Searcher_share_refinement` | 3 | Imported borrow-to-share construction |
| L4 | `Searcher_shared_mono` | 1 | Imported lifetime restriction |
| L5 | `Searcher_shared_sync` | 1 | Imported under native Sync fact |
| L6 | `Searcher_shared_init_ref` | 2 | Imported physical/semantic reference transport |

These laws are not direct consequences of the Rust trait prose. The existing native reference-initialization rule may cover part of L6, but the pointer-keyed observation transport remains a separate obligation.

## L7 and other imported contracts

`require_double_ended_contract` is called six times. The marker docs constrain direct `next()`/`next_back()` calls, while the proof needs a joint remaining-window fact across optimized forward/reverse match calls. That full L7 fact is imported, not directly documented verbatim or body-proved for arbitrary external implementations.

`Pattern::into_searcher` and `Searcher::haystack` align with the pinned unsafe-trait guarantee. Individual optimized-match bounds, UTF-8 boundaries and directional order are documented; their full mixed history remains an imported Pattern-module interpretation. `init_ref_Searcher` and `end_ref_Searcher` are additional exclusive-reference lifecycle contracts.

## Explicit admissions and exclusions

Three `validations.rs` bodies use the challenge-permitted correctness assumption. The fourth `assume_correct` is the fixed32 wrapper tied to the R1 Kani certificate. The callback field-variance experiment (including its internal `#assume false`) is excluded from the primary workflow.

The main profile records 2,404 statements and the composed-client profile 2,511, in each debug mode. This is an unbounded verifier result **conditional on the declared interface**; it is not acceptance, a universal Pattern body proof, or a reward decision.
