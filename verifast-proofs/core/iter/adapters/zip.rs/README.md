# Partial verification of `Zip` with VeriFast

This directory contains an unbounded [VeriFast](../../../../../doc/src/tools/verifast.md) proof of two methods in [`library/core/src/iter/adapters/zip.rs`](../../../../../library/core/src/iter/adapters/zip.rs):

- The general `<Zip<A, B> as ZipImpl<A, B>>::size_hint` (`original/zip.rs:228–242`).
- The `TrustedLen` specialization `<Zip<A, B> as SpecFold>::spec_fold` (`original/zip.rs:728–757`), discharging both `Option::unwrap_unchecked` calls across unbounded batches for generic iterators, accumulators, and callbacks.

## Proof layout

- `original/{lib.rs,zip.rs}` — exact copy of `library/core/src/iter/adapters/zip.rs` plus a self-contained crate root.
- `verified/{lib.rs,zip.rs,iter_ext.rsspec,std_ext.rsspec,smoke.rs}` — VeriFast annotations, external trait contracts, and a `#[cfg(zip_smoke)]` instantiation/test harness exercising finite and multi-batch (`> usize::MAX`) countdown iterators.
- `verifast-patches/minimal.patch` — minimal patch set on top of VeriFast `26.10` (`f76012fb518703b1d98e243ac4f487f16877cfcb`) built into an isolated package by `build-verifast.sh`.
- `verify.sh` / `update.sh` — positive verification (`verifast`, native `refinement-checker`, smoke proof + native tests, with debug assertions both on and off) and three-way upstream sync helper.
- [`../zip.rs-negative/verify.sh`](../zip.rs-negative/verify.sh) — 26 negative mutation and soundness rejection tests (M1–M15 + generic dispatch control) plus a positive local-bound control.

## Trusted base and caveats

See [TRUSTED-BASE.md](TRUSTED-BASE.md) for the complete audit of external contracts, non-interference and unwind caveats (`-ignore_unwind_paths`), specialization-domain certification, patch breakdown, and offline/CI environment variables.
