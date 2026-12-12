# Verify Challenge 22 `str::iter` targets with an explicit Pattern-module boundary

## Relationship and attribution

This is an attributed continuation of Anthony (Tony) Gair's Challenge 22 PR #832 at head `26185199514a861e1ad9ff53779ec4ea687f3edc`, not an independently authored replacement. The branch preserves his original commits and notices, adds the R1 and R2 proof continuations, and then the R3 review gate. It also retains the recorded provenance of reused Challenge 20 PR #826 tooling and supplied artifacts. If #832 merges first, the stack needs a deliberate rebase rather than a silent claim of sole authorship.

## Summary

This patch stack adds a VeriFast proof for all 16 Challenge 22 target slots for arbitrary string lengths. The R2 repair ties shared searcher observations to the actual initialized reference. The recorded local runs verify 2,404 statements for the main profile and 2,511 with composed clients in both debug-assertion modes.

## Review boundary

The generic proof imports an external specification for `pattern.rs`. The exact interface is enumerated in `review/ASSUMPTION_LEDGER.json`:

- six lifecycle laws;
- one double-ended non-crossing semantic law;
- constructor, getter, directional-match, and exclusive-reference contracts;
- three challenge-permitted validation admissions; and
- one fixed32 Kani bridge.

The callback field-variance research extension is not used by the primary workflow or these statement counts.

The verifier results are conditional on the imported Pattern interface. In particular, this stack does not independently prove its shared-reference transport law (L6) or double-ended non-crossing law (L7) for arbitrary external `Pattern` implementations. The review question is whether those exact laws fit the challenge's permitted `pattern.rs` assumption; the concrete Char evidence is supporting evidence, not a universal proof.

## Automated gates

1. Bind repository sources to the frozen R1/R2 profiles.
2. Audit the assumption/admission/coverage footprint and reject callback-extension leakage.
3. Run three review-gate mutation controls.
4. Build the pinned repaired VeriFast profile.
5. Replay R1, including the exact fixed32 Kani harnesses.
6. Replay R2 main/client proofs, semantic rejection controls, and source refinements.

## Remaining reviewer decisions

- Does the exact external Pattern interface faithfully instantiate the challenge's permitted `pattern.rs` assumption?
- Is the repaired native-projection tool profile acceptable for repository CI?
- Is the fixed32 cross-tool bridge acceptable in its recorded form?

No remote CI result, merge, maintainer acceptance, or award is claimed by the local package.

Resolves #279.

By submitting this pull request, I confirm that my contribution is made under the terms of the Apache 2.0 and MIT licenses.
