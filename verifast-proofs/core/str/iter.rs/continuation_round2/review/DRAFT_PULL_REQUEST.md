# Challenge 22: extend VeriFast `str::iter` proof to all 16 targets

## Relationship and attribution

This is an attributed continuation of Anthony (Tony) Gair's [PR #832](https://github.com/model-checking/verify-rust-std/pull/832) at head `26185199514a861e1ad9ff53779ec4ea687f3edc`, not an independently authored replacement. His commits and notices remain in the stack. It adds the R1/R2 proof continuations and R3/R4 review gates, with reused Challenge 20 [#826](https://github.com/model-checking/verify-rust-std/pull/826) tooling provenance retained.

## Result

The generic VeriFast profile checks all 16 Challenge 22 target slots for arbitrary string lengths under the declared external `pattern.rs` interface. On combined commit `dd4b3022`, fresh fork [R1](https://github.com/latenights054/verify-rust-std/actions/runs/48978230621) and [R2](https://github.com/latenights054/verify-rust-std/actions/runs/48978230584) passed. R2 recorded 2,408 main statements and 2,515 with composed clients in both debug modes, four semantic negative-control rejections, eight review-gate mutation rejections, and both source refinements. The workflow builds pinned tools and replays the R1/fixed32 prerequisite. The eventual upstream PR head must pass its own required checks.

The challenge book names one `SplitInternal` slot `next_match_back`; the pinned source calls it `next_back`. `review/TARGET_COVERAGE.csv` records the correspondence.

## Pattern boundary

The exact imported interface is listed in `review/ASSUMPTION_LEDGER.json`; `review/UPSTREAM_PATTERN_CONTRACT_2026_12_12.md` maps it to the pinned source and current corroborating docs. The pinned target **already** declares unsafe `Pattern` and exact same-haystack construction. Six original lifecycle/resource laws (L1–L6), exclusive-reference operations, the joint optimized-match interpretation (L7), and a semantic observation-rebind law remain imported. At the nonghost shared-`remainder` path, VeriFast's native `init_ref_share_m` now establishes physical sharing and initialized borrowing; only the haystack observation is imported through rebind. Full L6 still remains at a ghost initializer. The direct `DoubleEndedSearcher` docs mention `next()`/`next_back()` non-crossing, not optimized mixed-match history verbatim. Thus the 16-target verifier result is conditional on these precise contracts, not an unconditional body proof of every external `Pattern` implementation.

The callback field-variance research extension is not used in the primary workflow or the statement counts. No `library/` runtime source is changed.

The tool build includes Tony's unreleased VeriFast 26.10 repair (described in [#832](https://github.com/model-checking/verify-rust-std/pull/832) as not yet reviewed by VeriFast maintainers) and this continuation's opt-in native-projection patch. Exact source pins and frontend controls do not establish global tool soundness or settle patched-tool eligibility; the repair discussion is tracked in [VeriFast #1073](https://github.com/verifast/verifast/issues/1073).

## Review requests

1. Does this exact Pattern module/resource interface fit Challenge 22's permitted `pattern.rs` assumption, especially the remaining ghost L6, semantic observation rebind, and L7?
2. Does the unreleased VeriFast repair plus opt-in native-projection patch meet the repository's accepted-and-integrated-tool rule, or require a separate tool application?
3. Is the recorded fixed32 Kani bridge acceptable?

The corrected R4 gate adds metadata and overclaim mutations without weakening the direct false-assumption control. Fork runs do not replace required checks on the upstream PR head; maintainer acceptance, merge and any award remain separate events.

Resolves #279.

By submitting this pull request, I confirm that my contribution is made under the terms of the Apache 2.0 and MIT licenses.
