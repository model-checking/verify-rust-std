# Challenge 22 primary claim

The R1/R2 source-bound generic profile checks all 16 target slots for arbitrary string lengths, conditional on the explicit `pattern.rs` interface. Recorded main/client counts are 2,404/2,511 statements per debug mode; four semantic rejection controls and both source refinements are required.

Fresh fork replay on corrected R4 commit `37d0c7d2` passed: [R1 run 48971025784](https://github.com/latenights054/verify-rust-std/actions/runs/48971025784) and [R2 run 48971025779](https://github.com/latenights054/verify-rust-std/actions/runs/48971025779), each with uploaded evidence. No theorem source, pinned Rust source, tool build, or workflow is changed by this review/documentation delta. The submitted upstream PR head must pass its own required checks.

R4 maps the semantic contracts to the **pinned** source and current corroborating docs. It does not discharge six imported lifecycle/resource laws or L7's optimized mixed-direction history. The callback field-variance experiment is outside the primary profile. No maintainer acceptance, merge, or award is claimed.
