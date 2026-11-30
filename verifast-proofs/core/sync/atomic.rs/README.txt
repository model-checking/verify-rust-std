Challenge 7 atomic safety proof candidate

Run sh verify.sh from this directory.
The default CI path builds VeriFast 26.10 plus verifast-core.patch on Linux.
For a prebuilt reviewed toolchain, set ATOMIC_VERIFAST, ATOMIC_REFINEMENT,
and ATOMIC_RUSTC to absolute executable paths.

See STATUS.txt for checked coverage, TRUSTED-MODEL.txt for assumptions and
limits, REQUIREMENTS.txt for the criteria mapping, and run_checks.sh for the required positive and negative checks.
The source guard fails when atomic.rs or its four recorded safety inputs
change. Review the contracts, update the snapshots, and recheck refinement
before changing that guard.

This is a published draft candidate, not an accepted prize solution:
https://github.com/model-checking/verify-rust-std/pull/803
The Linux build and full runner pass locally and in fork CI:
https://github.com/jgabel27/verify-rust-std/actions/runs/46502372523
Upstream CI needs maintainer approval. Tool/specification review and prize
eligibility are separate from these automated results.
