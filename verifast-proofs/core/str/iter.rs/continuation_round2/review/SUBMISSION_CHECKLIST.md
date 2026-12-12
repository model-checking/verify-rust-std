# Challenge 22 submission checklist

## Source and proof evidence

- The combined proof/review commit `dd4b3022` passed hosted fork [R1](https://github.com/latenights054/verify-rust-std/actions/runs/48978230621) and [R2](https://github.com/latenights054/verify-rust-std/actions/runs/48978230584), recording 2,408/2,515 main/client statements per debug mode, four semantic rejections, eight review mutations and both source refinements.
- Any later publication-only change needs its own source/review checks; the eventual upstream PR head must pass required PR CI.
- All 16 target mappings and exact source hashes must remain pinned. No `library/` code is modified.

## Review-layer gates

- Keep R1/R2 source-only checks, the corrected source/assumption gate, and all eight mutation controls green on the exact submitted head.
- Run required upstream PR checks on the submitted head; fork checks alone do not satisfy that requirement.
- Review L1–L6 resource laws (full L6 remains at one ghost call), the imported semantic-only observation rebind at one nonghost call, L7 optimized mixed-history interpretation, exclusive-reference operations, repaired tool and fixed32 bridge.
- Preserve Tony/#832 and reused #826 attribution; keep the callback experiment outside the primary workflow. The challenge book's `SplitInternal::next_match_back` target maps to pinned `SplitInternal::next_back` in `TARGET_COVERAGE.csv`.

## External completion

- Obtain maintainer/committee approval and merge. Award allocation is not established by a green run.
