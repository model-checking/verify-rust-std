# Challenge 22 submission checklist

## Source and proof evidence

- R1 and R2 exact native-source bindings passed on corrected R4 commit `37d0c7d2`.
- [R1](https://github.com/latenights054/verify-rust-std/actions/runs/48971025784) and [R2](https://github.com/latenights054/verify-rust-std/actions/runs/48971025779) fork workflows passed, including full R2 generic verification and evidence upload.
- The 16 target mappings, 2,404/2,511 statement counts, four semantic rejections, and source refinements remain pinned.
- No `library/` code or theorem source is modified by the corrected R4 review layer.

## Review-layer gates

- Re-run R1/R2 source-only checks, the corrected source/assumption gate, and all mutation controls on this delta.
- Run required upstream PR checks on the submitted head; fork checks alone do not satisfy that requirement.
- Review L1–L6 resource laws, L7 optimized mixed-history interpretation, exclusive-reference operations, repaired tool and fixed32 bridge.
- Preserve Tony/#832 and reused #826 attribution; keep the callback experiment outside the primary workflow.

## External completion

- Obtain maintainer/committee approval and merge. Award allocation is not established by a green run.
