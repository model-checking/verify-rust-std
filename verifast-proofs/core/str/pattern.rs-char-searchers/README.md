# Challenge 20: character-searcher safety

This directory contains the complete local proof implementation, exact tool patches, dependency certificates, source bindings and verification receipts for the six character searchers of Verify Rust std Challenge 20.

Read **PROOF_REPORT.md** for the result, proof scope and explicit trusted/source-composition boundaries. **FINAL_RESULT.json** is written only after the combined replay passes. **MANIFEST.json** pins every immutable proof input.

## Run

On Linux x86_64, install the host prerequisites documented in `toolchain/portable/README.md`, then:

```bash
bash verify.sh --build
```

This builds the pinned `array-support` tool profile and runs all proof gates. The first build downloads compiler/dependency archives and needs sufficient disk space.

For an existing build of that exact profile:

```bash
C20_DEPS_ROOT=/absolute/path/to/build \
C20_TOOL_BIN=/absolute/path/to/build/source/bin \
bash verify.sh
```

The target is AArch64, 64-bit `usize`, NEON disabled, with `panic=unwind`. The host tool executables are x86_64. The proof covers arbitrary supported input sizes; no bounded unwinding is used.

## Contents

- `original/` and `verified/`: source projection and annotated proof.
- `runtime/rust/`: the exact integrated specification set, including the concrete UTF-8 model.
- `toolchain/portable/`: public source/dependency pins and exact tool patches.
- `fidelity_lane/`: selected source-bound dependency proofs and their explicit composition notes.
- `toolchain/char_encoder/`: concrete encoder proof, source binding and arithmetic provenance.
- `receipts/replay_native/`: complete native output, frozen proof input and exact coverage matrix.
- `receipts/replay_source/`: compiler-expansion/MIR identity and native refinement evidence.
- `receipts/replay_foundations/`: all mandatory dependency checks under the same runtime.
- `check_coverage.py`: rejects incomplete coverage, safety bypasses and changed inputs.

The archive omits tool executables and dependency caches. A new replay restores executables into its frozen input snapshot, which allows the coverage gate to check executable hashes as well as source/specification hashes. Historical receipts retain the paths of the actual local runs.

## Repository integration

The proof source baseline is `model-checking/verify-rust-std` commit `f94155ef2983580c9c012740b75793df2922d2e5`. This directory is laid out to replace `verifast-proofs/core/str/pattern.rs-char-searchers/` as a self-contained proof directory. Preserve the supporting files and use this directory's `verify.sh`; the original baseline runner suppressed unwinding and is not suitable for this package.

Before using it against a different repository revision, rebase and recheck source correspondence. The included source binder restores the eight private-field/accessor substitutions and checks exact equality with the archived pinned `pattern.rs`.

This package builds on Anthony Gair's PR #826 and the supplied C21 enum/closure tooling. Original upstream code remains subject to its applicable upstream licenses. No external submission or maintainer acceptance is recorded by the local replay.
