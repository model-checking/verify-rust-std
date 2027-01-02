# Challenge 24 — Vec iterator safety proofs

Tracks [#285](https://github.com/model-checking/verify-rust-std/issues/285). A fresh 14 December replay on the pinned modified VeriFast checked all **22 selected bodies**, with generic `T` where specified, arbitrary legal input lengths, and symbolic const `N` for `next_chunk`. The three `from_elem` specializations are the concrete `i8`, `u8`, and `()` cases required by CH24.

- **`next_chunk`:** checks transfer of initialized ownership to either the full array or the live interval of the partial result, including zero-sized values.
- **`try_fold`:** checks ownership of the remaining iterator at short-circuit and modeled unwind boundaries.
- **Append and cleanup:** the verified append helper lends and restores the same backing-allocation permission across `as_slice`; the two proof annotations did not change its compiler MIR. Historical client checks also restore an existing loan before implicit cleanup.

This continues [#599](https://github.com/model-checking/verify-rust-std/pull/599) by v3risec, seed `6f35da9dd15b99a5e417985102b47355867917f6`. The iterator proof architecture, predicates, source bridges, and most baseline annotations are inherited. The RawVec foundation comes from Bart Jacobs's merged [Challenge 19 proof](https://github.com/model-checking/verify-rust-std/pull/422). The continuation is by @latenights054 with assistance from Codex and Claude. Inherited notices are retained.

- [Fresh per-target results and log hashes](TARGETS.tsv)
- [Verifier, compiler, model, and source identities](PROFILE.json)
- [Replay scope and trust boundary](REPLAY.md)

The three source directories are compact snapshots: `original/` is the recorded proof scaffold with the #599-derived source, `with-directives/` stores changes relative to that scaffold, and `verified/` stores changes relative to the directives view. Production Rust under `library/` is untouched.

```bash
bash verifast-proofs/alloc/vec/into_iter.rs/prepare-stage.sh --check
bash verifast-proofs/alloc/vec/into_iter.rs/prepare-stage.sh /tmp/ch24-strict-stage
```

The first command reconstructs and byte-checks the stage without running a proof; the second retains that exact stage in a new directory. For the source-built checker and dedicated 22-target replay, see [Checker tooling](tooling/README.md). The check is separate from the stock workflows; tool acceptance is pending.
