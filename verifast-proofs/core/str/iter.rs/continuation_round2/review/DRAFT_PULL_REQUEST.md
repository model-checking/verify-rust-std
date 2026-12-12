# Challenge 22: generic `str::iter` safety proof (16 targets), explicit Pattern boundary

## Relationship and attribution

This is an attributed continuation of Anthony (Tony) Gair's [PR #832](https://github.com/model-checking/verify-rust-std/pull/832) at head `26185199514a861e1ad9ff53779ec4ea687f3edc`, not an independently authored replacement. His commits and notices remain in the stack. It adds the R1/R2 proof continuations and R3/R4 review gates, with reused Challenge 20 [#826](https://github.com/model-checking/verify-rust-std/pull/826) tooling provenance retained.

## Result

The generic VeriFast profile checks all 16 Challenge 22 target slots for arbitrary string lengths under the declared external `pattern.rs` interface: 2,404 main statements and 2,511 with composed clients in each debug mode. The primary workflow includes source binding, tool build, R1/fixed32 prerequisite, R2 proof and refinements, semantic rejection controls, and the review mutation gate. The proof-identical corrected R4 commit `37d0c7d2` passed fresh fork [R1](https://github.com/latenights054/verify-rust-std/actions/runs/48971025784) and [R2](https://github.com/latenights054/verify-rust-std/actions/runs/48971025779) workflows, with evidence artifacts uploaded.

## Pattern boundary

The exact imported interface is listed in `review/ASSUMPTION_LEDGER.json`; `review/UPSTREAM_PATTERN_CONTRACT_2026_12_12.md` maps it to the pinned source and current corroborating docs. The pinned target **already** declares unsafe `Pattern` and exact same-haystack construction. Six lifecycle/resource laws (L1–L6), exclusive-reference operations, and the joint optimized-match interpretation (L7) remain imported. The direct `DoubleEndedSearcher` docs mention `next()`/`next_back()` non-crossing, not optimized mixed-match history verbatim. Thus the 16-target verifier result is conditional on these precise contracts, not an unconditional body proof of every external `Pattern` implementation.

The callback field-variance research extension is not used in the primary workflow or the statement counts. No `library/` runtime source is changed.

## Review requests

1. Does this exact Pattern module/resource interface fit Challenge 22's permitted `pattern.rs` assumption, especially L6 and L7?
2. Is the repaired native-projection tool profile acceptable under the repository tool rules?
3. Is the recorded fixed32 Kani bridge acceptable?

The corrected R4 gate adds metadata and overclaim mutations without weakening the direct false-assumption control. These fork runs do not replace required checks on the upstream PR head; maintainer acceptance, merge and any award remain separate events.

Resolves #279.

By submitting this pull request, I confirm that my contribution is made under the terms of the Apache 2.0 and MIT licenses.
