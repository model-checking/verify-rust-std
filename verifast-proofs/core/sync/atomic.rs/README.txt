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

This is a local integration candidate. No remote CI or prize review has
accepted it. The Linux build and full runner pass in an x86-64 Ubuntu 24.04.5
guest under QEMU TCG on ARM64 macOS; evidence is included in the review package.
