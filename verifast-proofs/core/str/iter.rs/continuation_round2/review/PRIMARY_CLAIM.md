# Challenge 22 primary claim

The R1/R2 source-bound generic profile checks all 16 target slots for arbitrary string lengths, conditional on the explicit `pattern.rs` interface. Recorded main/client counts are 2,404/2,511 statements per debug mode; four semantic rejection controls and both source refinements are required.

Fresh fork replay on predecessor commit `47a9651e` passed: [R1 run 48967852666](https://github.com/latenights054/verify-rust-std/actions/runs/48967852666) and [R2 run 48967852687](https://github.com/latenights054/verify-rust-std/actions/runs/48967852687), each with uploaded evidence. This corrected R4 review-only delta has not yet had its own hosted run. No theorem source, pinned Rust source, tool build, or workflow is changed by this delta.

R4 maps the semantic contracts to the **pinned** source and current corroborating docs. It does not discharge six imported lifecycle/resource laws or L7's optimized mixed-direction history. The callback field-variance experiment is outside the primary profile. No maintainer acceptance, merge, or award is claimed.
