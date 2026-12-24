# Challenge 22 primary claim

The R1/R2 source-bound generic profile checks all 16 target slots for arbitrary string lengths, conditional on the explicit `pattern.rs` interface. The combined proof/review tree at `dd4b3022` passed hosted fork [R1](https://github.com/latenights054/verify-rust-std/actions/runs/48978230621) and [R2](https://github.com/latenights054/verify-rust-std/actions/runs/48978230584): 2,408/2,515 main/client statements in both debug modes, four semantic rejections, eight review mutations and both source refinements.

That fork replay certifies `dd4b3022`, not any later wording-only commit or the eventual upstream PR head. The submitted PR head must pass its own required checks; fork CI alone does not meet that rule.

R4 maps semantic contracts to the **pinned** source and current corroborating docs. The native rule narrows the physical trust boundary at the nonghost remainder path, but full L6 remains imported at the ghost initializer and semantic observation rebind is imported at the nonghost path. L7's optimized mixed-direction history also remains imported. The callback field-variance experiment is outside the primary profile. No maintainer acceptance, merge, or award is claimed.
