# Pinned StrSearcher proof toolchain

This directory is the self-contained build input for the toolchain used by the local StrSearcher continuation. It includes the upstream patch, all three local changes, their exact order, source identities, and the original upstream build script for attribution. It has no dependency on another workspace directory. The pinned release source and build dependencies are fetched when performing a full build.

**Validation performed here:** shell syntax, exact patch application, actual source-only execution of the new entrypoint against a local copy of the pinned release, prepared-source reuse, rejection of the old upstream completion marker, and comparison with the sources/specifications behind the executed runtime. **A fresh combined compiler rebuild was not performed.** The preserved component-build receipts document the separate builds that produced the already executed verifier and exporter.

## Build and use

From this directory, choose a new destination:

```bash
bash build-verifast.sh /path/to/strsearcher-vf
export PATH=/path/to/strsearcher-vf/bin:"$PATH"
```

The build exposes all three tools:

| Location below the destination | Purpose |
|---|---|
| `bin/verifast` | Wrapper selecting the pinned Rust toolchain and dependency library path |
| `bin/refinement-checker` | Wrapper for the original-to-annotated source refinement check |
| `bin/vf-rust-mir-exporter` | Wrapper for the patched MIR exporter |
| `source/bin/` | Actual executable files, their sibling runtime files, and `rust/` specifications |
| `built-binaries.sha256` | Identities of the executables produced by that build |
| `build.log` | Compiler output |
| `finished` | Completion marker identifying the final source tree and Rust pin |

The script checks the exact final source tree before and after the build. An existing finished build is reused only when its completion marker, checked source, executable identities, and wrapper presence agree. A partially prepared matching source can be reused. A destination holding a different build is rejected.

This script builds tools; it does not run the StrSearcher proof. Run the delivered candidate's verification and refinement entrypoint with these wrappers after building. A new build should receive its own proof replay receipts.

## Source-only checks

To prepare and check the source without downloading the Rust/dependency packages or compiling tools:

```bash
bash build-verifast.sh --source-only /path/to/prepared-source
```

This still fetches the pinned VeriFast source. For an entirely local source check, provide a Git repository containing the release commit:

```bash
bash build-verifast.sh --source-only \
  --source-repo /path/to/local/verifast-repository \
  /path/to/prepared-source
```

The repository override changes the source transport only. The release commit, initial tree, every patched stage, and final fingerprints remain mandatory. Source-only mode writes `source-ready`, never `finished`, and does not create executable wrappers.

## Exact source order

The release is VeriFast 26.10, commit `f76012fb518703b1d98e243ac4f487f16877cfcb`, from `https://github.com/verifast/verifast`.

| Stage | Bundled patch | Resulting Git tree |
|---|---|---|
| Release | None | `d7e55e183ecabfdb0a79cfe600fd0f2419124926` |
| Upstream StrSearcher support | `patches/00-verifast-26.10.patch` | `039758d8fd49043f56b9897420372aa285fa2542` |
| Parameter-free enum variance identity | `patches/10-parameter_free_enum_variance.patch` | `c88e5afaf7ba073ca3d3610ac7829eb5cd40a9c4` |
| Innermost-body closure annotation routing | `patches/20-closure_annotation_routing.patch` | `3d54c4a6550694988904031c94b462db5b028e6b` |
| Safe slice iterator ownership contract | `patches/30-slice_iter_contract.patch` | `ab8652c76d298a5274ac7c05b48aa9a458040720` |

`patches.sha256` checks the delivered patch bytes. `expected-source.sha256` checks the two changed implementation files and all 25 runtime specification files against the components used for the proof runs. The whole-source Git tree check covers the rest of the tracked source.

## Dependencies and platform scope

A full build needs Bash, Git, curl, tar with bzip2 support, make, C and C++ compilers, rustup/Cargo, and either `sha256sum` or `shasum`. It also needs network access to the pinned source/dependency hosts and the Cargo dependency registry. It does not need root access. Rustup installs the pinned toolchain in its configured normal location; other build products stay in the destination.

The inherited build paths support Linux x86_64 and macOS arm64. Source preparation and syntax were tested in the current Linux environment. The full combined build and the macOS build were not newly executed here.

Pinned dependencies retained from the upstream script:

- Rust `nightly-2026-09-25`, with the manifest SHA-256 recorded in the script and provenance. The requested components include `rustc-dev` and `llvm-tools-preview`; both x86_64 and aarch64 Linux targets are installed.
- `vfdeps-adf88dc` from release `25.01`, with a separate SHA-256 for each supported host archive. This supplies OCaml, Z3, and Cap'n Proto.
- `capnpc-ocaml-decoder` commit `2d6606d9b59cd0c88a66729f3f076c10c0c8e0b2`, installed using Cargo's locked dependency graph.

## Provenance and evidence

The base proof and build machinery are attributed to Anthony Gair's verify-rust-std PR #827, commit `f19eca32db4873c353d918b1d7e6de1a1c4a032a`. The original build script is preserved byte-for-byte as `upstream/build-verifast.original.sh`, with its accompanying README. The three following patches were developed in this local continuation. This directory does not claim that those tool changes have upstream approval.

`PROVENANCE.json` records patch identities, the full sequence of source trees, dependency pins, and the observed executable identities. `evidence/TREE_APPLICATION_VALIDATION.json` records exact application of every patch and source/specification matches. `evidence/ENTRYPOINT_VALIDATION.json` records the new script's actual source-only execution. Its temporary output directory was removed after validation. Historical absolute paths in receipts identify where prior checks ran; the build does not use them.

Observed executable hashes identify the already executed runtime. They are not promised outputs of a fresh build: host, toolchain environment, and embedded build paths can affect executable bytes. The exact final source inputs are pinned, while a newly produced executable needs its own recorded identity and proof replay.

The retained trust ledger includes the upstream tool patch, the two additional implementation patches, and the imported iterator/fold/library specifications. Source preparation is not a proof of global tool soundness, proof acceptance, or bounty eligibility.
