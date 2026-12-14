# Challenge 24 — Vec iterator proof candidate

This is an attributed continuation of [#599](https://github.com/model-checking/verify-rust-std/pull/599), pinned at `6f35da9dd15b99a5e417985102b47355867917f6`. The iterator proof architecture, predicates, source bridges, and most baseline annotations come from v3risec. The RawVec foundation comes from Bart Jacobs's merged [Challenge 19 proof](https://github.com/model-checking/verify-rust-std/pull/422). The continuation is by @latenights054 with assistance from Codex and Claude. No production library file is changed.

The stronger local profile checks generic, unbounded bodies for all 22 named functions, including symbolic const `N` for `next_chunk`. This draft also includes a separate, stock-tool integration profile. The two profiles have different verifier inputs and claims.

| Profile | Result | Scope |
| --- | --- | --- |
| Stock VeriFast 26.10 | 19/22 selected target bodies; 4,976 statements in the recorded aggregate | Upstream release and bundled specs, with a proof-local external spec. Unwind ignored. `next_chunk`, `try_fold`, and `IntoIter::drop` are explicitly excluded. |
| Source-pinned modified VeriFast | 22/22 focused target bodies; unwind enabled | Supplementary local evidence only. Not a success result for stock CI. See [the verified-source overlay and strict replay record](supplementary/README.md). |

## Stock review and replay

From the repository root:

```bash
bash verifast-proofs/alloc/vec/into_iter.rs/verify.sh --stage-only
bash verifast-proofs/alloc/vec/into_iter.rs/verify.sh
```

The first command reconstructs and byte-checks the staged source without invoking a solver. The second uses the repository's pinned installer for the Linux VeriFast 26.10 release and Rust nightly `2026-09-25`. The checked-in `original/` is the recorded proof scaffold. `with-directives/` stores only changes against that scaffold, and `verified/` stores only changes against `with-directives/`. The manifests pin the fully materialized tree.

The stock runner compares the nine selected original snapshots with `library/alloc/src`, checks the 19 selected bodies, and gates annotation-to-proof refinement. The original-to-annotation check is **reported, not treated as passing**: its ten audited exceptions are in [BRIDGES.md](BRIDGES.md). The [trust ledger](TRUST_LEDGER.md) lists assumptions, including the inherited variance and stock helper abstractions. Registration of this subset does not constitute a complete CH24 CI check.

Tracks [#285](https://github.com/model-checking/verify-rust-std/issues/285). This is a draft for technical review, not a resolution claim.
