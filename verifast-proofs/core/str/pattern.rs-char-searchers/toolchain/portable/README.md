# Challenge20 native toolchain reproduction

`build-verifast.sh` prepares and builds an exact public VeriFast source revision, with a choice of five independently pinned source profiles. It has no dependency on the original scratch workspace, user-wide Rust installation, or its cached OCaml dependencies. Its default profile is `array-support`.

```bash
./build-verifast.sh --profile array-support /absolute/path/to/new-build
/absolute/path/to/new-build/bin/verifast \
  -rustc_args '--edition 2021 --target aarch64-unknown-linux-gnu -C target-feature=-neon -C panic=unwind' \
  proof.rs
/absolute/path/to/new-build/bin/refinement-checker \
  --rustc-args '--edition 2021 --target aarch64-unknown-linux-gnu -C target-feature=-neon -C panic=unwind' \
  original.rs verified.rs
```

The supported build host for this recipe is Linux x86_64. Host prerequisites are Bash, Git, curl, tar, sha256sum, GCC and Make, with public HTTPS access and enough space for Rust compiler development components. The **verification target is AArch64**, with unwinding enabled. This is a proof target; it does not mean the host executables are AArch64 binaries.

The script installs rustup and Rust into the chosen destination's `cargo` and `rustup` directories. It does not change `HOME`, `CODEX_HOME`, shell initialization files, or a user-wide toolchain. Generated wrappers derive their environment from their own destination. Use a separate destination for each profile.

## Profiles

| Profile | Exact source tree | Changes beyond its parent |
|---|---|---|
| `pinned` | `074bca975a397a26091a1d9a0789dcfe763841d0` | Original `tonygair/verifast` commit `bce5ba5c5319dce2664406b6dce8f31c27fbe6c2` |
| `ports` | `ffd62c4732fd163d6b64582d039233d19a8ac1fd` | Exact C21 enum identity and closure annotation routing patches |
| `derived` | `4cfa42ccef3ded064314fbed4698db2c8d1cc605` | Array ownership/full-borrow interpretation; checked trait safety adapters; runtime reference transmute representation; external std header dependency |
| `proofmodes` | `ca27a4d9077d6ac012f2962108e0d286e8aa9fa4` | Fixed proof-context Boolean distinguishing the two still-enforced contract checks |
| `array-support` | `10bc7c6035be54dd71d5ebfe4edfe09371bc4b2f` | Guarded implicit shared-array reborrow, exact generic unsize metadata, and cast_slice outcome handling |

All trees are derived from the same commit, with the original commit retained as `HEAD` and reviewed changes in the index. The script checks the exact tree after each patch, then checks the unchanged worktree and important source/specification hashes. `patches.sha256` records exact delivered patch bytes. The proofmodes patch also includes the line-ending normalization present in the actually built OCaml file; it reproduces the exact recorded tree.

The newer bce5 standard specifications are retained. The older C21 slice-iterator patch is **not applied**: its context and some of its contracts differ from the newer source. The tool profiles do not incorporate a wholesale C21 standard-spec overlay. Project-specific proof specifications, including the concrete encoder model and its explicit arithmetic support, are separate proof inputs.

### Derived changes and their limits

Array translation now names the existing `Array_own` and `Array_share` interpretations. `Array_share` retains its nonnull/alignment/range validity requirement even for zero-length arrays. The additional full-borrow predicate is a definition, `*l |-> v &*& Array_own(t,v)`, using existing resources. Translation does not produce ownership from nothing.

A supplied trait implementation safety proof is checked separately against the generated safe-call contract and the inherited trait contract. The added generated-contract prototype/body pair invokes the same checked implementation; neither implication is skipped. `proofmodes` binds `__verifast_generated_contract_check` to a literal Boolean in the respective proof contexts. It adds no heap fact or caller assumption, cannot be chosen by the proof author, and rejects reserved-name collisions. Existing one-call enforcement remains intact.

For the specific MIR-erased reference lifetime in a runtime transmute result, the runtime cast uses a raw pointer with the same pointee. It produces no reference ownership. The original exporter validity gate and metadata checks remain. External specification headers now import the std header as well as the prelude, so std enum types resolve.

### Array and pointer support profile

The shared-array primitive is selected only for an implicit shared reborrow of an array reached through an existing shared reference. It requires a live typed product share and a lifetime token, preserves both, and returns exactly the original pointer. It produces no initialized token, new pointer, ownership, or memory permission. All new-reference, raw-pointer, mutable, explicit shared-reborrow and nonarray routes retain their earlier treatment. Its raw-pointer identity implementation has a native proof; identifying that with the compiler's shared-to-shared reborrow remains an explicit semantic interpretation in the tool's trusted base, consistent with the shipped slice/str identity reborrow model. Missing share, missing/expired token, raw-reference bypass and invalid empty-array address controls reject.

Generic array-to-slice unsizing now uses `ptr_unsize_array` for a const-parameter length as it already did for literal lengths. The metadata is exactly `int_of_const(typeid(N))`, with the existing real-function const bounds and a checked usize cast. The pure helper's name is reserved against runtime shadowing. Wrong-length postconditions reject. The `cast_slice` primitive's existing outcome-valued call now goes through `FnCallOutcome`, so normal and exceptional outcomes retain their normal verification treatment; metadata remains checked.

## Public dependencies and identities

The exact URLs, revisions and SHA-256 values are in the script and `DEPENDENCIES.json`. They include Rust nightly `2026-09-25` (rustc `1.100.0-nightly`, commit `f7575a9da`), its checked official manifest, rustup `1.29.3`, the `vfdeps-adf88dc` Linux release archive, and `capnpc-ocaml-decoder` commit `2d6606d9b59cd0c88a66729f3f076c10c0c8e0b2`.

Downloads are checked before use. Rust components are checked by rustup against the pinned manifest's checksums. The decoder uses its pinned commit and `--locked`; exporter dependencies are fetched with its checked-in `Cargo.lock` and `--locked`. The script records dependency/build logs, local compiler identities, and hashes of the three resulting binaries. Binary hashes can differ between build environments; **source tree equality and native validation are distinct from a reproducible-binary claim**.

## What was actually executed

The original session built `ports`, `derived`, `proofmodes`, and `array-support` natively, using the same pinned public Rust/OCaml/decoder dependency cohort already available in a read-only cache. The build receipts record those exact commands, paths, nonzero attempts, final executable hashes, and smoke tests. Derived support has 31 matched positive, semantic-negative, baseline-comparison and upstream-regression outcomes; proofmodes has five additional positive/negative outcomes. Array-support has 16 matched controls: five native positives/regressions, eight semantic rejections, and three expected failures on the preceding profile. The original `pinned` tree is exposed for comparison; a separate original-profile executable was not rebuilt in that session.

This portable recipe was subsequently replayed in `--source-only` mode for **all five profiles**, each reaching its exact expected tree. A tracked-spec modification was deliberately introduced and correctly rejected on resume. The downloaded immutable rustup installer was SHA-256 checked, executed with `--version`, and bootstrapped successfully into fresh task-local homes with no default Rust toolchain and no shell-path modification. Its installed rustup binary matched the installer hash. The portable recipe's entire network bootstrap and clean compiler build have **not** been repeated end-to-end. The existing actual native builds and the recipe's source-preparation replay are reported separately in `REPRODUCTION_VALIDATION.json`.

```bash
# Exact source preparation only; no Rust or OCaml downloads/builds.
./build-verifast.sh --profile derived --source-only /absolute/path/to/new-source

# An existing local mirror is allowed, but the commit/tree/hash checks still apply.
./build-verifast.sh --profile proofmodes --source-only \
  --source-repo /absolute/path/to/mirror /absolute/path/to/new-source
```

A failed build retains logs and its checked source. Rerunning the same command resumes only a matching prepared profile; changing the profile requires a new destination. A completed build is rechecked before it is reused.

## Provenance

The dependency/build layout is adapted from the supplied C21 reproduction script, itself adapted from Anthony Gair's PR827 recipe. Its exact source is preserved in `upstream/c21-build-verifast.sh`; this recipe uses the C20 pin and the source changes described here. VeriFast and dependency licenses remain their respective upstream licenses. These tools provide native verification and source-refinement evidence, not an independent proof of the verifier implementation's soundness or a completed Challenge20 submission by themselves.
