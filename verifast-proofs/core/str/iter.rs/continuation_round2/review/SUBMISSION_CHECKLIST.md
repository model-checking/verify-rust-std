# Challenge 22 submission checklist

## Source and proof evidence

- Corrected R4 passed [R1](https://github.com/latenights054/verify-rust-std/actions/runs/48971025784) and [R2](https://github.com/latenights054/verify-rust-std/actions/runs/48971025779) fork workflows. The modified partial-L6 proof separately passed [R2](https://github.com/latenights054/verify-rust-std/actions/runs/48976083074), recording 2,408/2,515 main/client statements per debug mode, four semantic rejections, and source refinements.
- Those are **separate predecessor trees**. Re-run the complete workflow on this combined tree and inspect its uploaded evidence before treating the combination as verified.
- All 16 target mappings and exact source hashes must remain pinned. No `library/` code is modified.

## Review-layer gates

- Re-run R1/R2 source-only checks, the corrected source/assumption gate, and all eight mutation controls on this delta.
- Run required upstream PR checks on the submitted head; fork checks alone do not satisfy that requirement.
- Review L1–L6 resource laws (full L6 remains at one ghost call), the imported semantic-only observation rebind at one nonghost call, L7 optimized mixed-history interpretation, exclusive-reference operations, repaired tool and fixed32 bridge.
- Preserve Tony/#832 and reused #826 attribution; keep the callback experiment outside the primary workflow.

## External completion

- Obtain maintainer/committee approval and merge. Award allocation is not established by a green run.
