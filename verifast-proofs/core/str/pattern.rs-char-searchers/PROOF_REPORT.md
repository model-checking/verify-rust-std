# Challenge 20 — native proof and review package

## Verified result

The final packaged replay verifies **1,995 statements**, **51 required runtime bodies**, **44 named contract compatibility checks**, and **36 searcher/method combinations**. All required gates pass. No Challenge 20 implementation is skipped. The main proof has no local `assume` or `assume_correct` admission, no unwind suppression and no disabled reference-creation check.

The verified configuration is `aarch64-unknown-linux-gnu`, 64-bit `usize`, NEON disabled and `panic=unwind`. The Rust source is pinned to `model-checking/verify-rust-std` commit `f94155ef2983580c9c012740b75793df2922d2e5`. Inductive invariants cover arbitrary supported input lengths; there is no finite input-length or loop-unwinding cutoff.

This is a completed local implementation and verification package for review. Challenge-maintainer acceptance is a separate decision. The exact source-binding and verifier trust boundaries are stated below.

## What the proof establishes

Each constructor establishes the corresponding ownership/type invariant. Each required operation preserves that invariant and returns only ordered endpoints within the haystack and on UTF-8 character boundaries. Native verification checks memory, arithmetic and reference obligations within the stated contracts.

`CharSearcher` owns a valid UTF-8 haystack, a forward/backward cursor window with boundary-aligned endpoints, and the correct one-to-four-byte encoding of its Unicode-scalar needle. `MultiCharEqSearcher` owns a matcher plus an indexed iterator whose remaining window stays within the haystack and whose endpoints remain valid boundaries. The four public wrappers carry the inner searcher invariant and their corresponding array, slice or predicate ownership.

A predicate callback can mutate its own state and panic. Exceptional paths restore the searcher invariant. The direct advance methods preserve the concrete haystack value; generic filters now preserve the same logical `Hay` predicate on exceptional paths as well as normal paths. The generic filter abstraction does not expose injectivity of `Hay`'s pointer argument, so that abstract contract is not presented as an additional native pointer-identity theorem. No callback purity or rollback of callback state is required. Shared getters preserve the stored string and retain matcher ownership in the borrow-restoration context.

The result concerns Challenge 20's safety property: absence of undefined behavior under the invariant, bounds and UTF-8 boundaries, construction and preservation. No additional theorem is claimed about termination, absence of callback panics, exhaustive matching semantics or the complete partition/order of all returned matches.

## Complete coverage

| Searcher | next | next_match | next_reject | next_back | next_match_back | next_reject_back |
|---|---|---|---|---|---|---|
| CharSearcher | Direct | Direct | Verified default | Direct | Direct | Verified default |
| MultiCharEqSearcher | Direct | Verified default | Verified default | Direct | Verified default | Verified default |
| CharArraySearcher | Direct | Direct | Direct | Direct | Direct | Direct |
| CharArrayRefSearcher | Direct | Direct | Direct | Direct | Direct | Direct |
| CharSliceSearcher | Direct | Direct | Direct | Direct | Direct | Direct |
| CharPredicateSearcher | Direct | Direct | Direct | Direct | Direct | Direct |

The challenge page's `next_back_reject` denotes the actual Rust method `next_reject_back`.

| Required runtime body group | Count |
|---|---:|
| Concrete search operations | 30 |
| Shared trait-default operation bodies | 4 |
| Constructors | 6 |
| Matchers: closure, owned array, borrowed array, slice | 4 |
| Haystack getters | 6 |
| `CharSearcher::utf8_size` | 1 |
| **Total** | **51** |

The 44 named contract checks cover generated/inherited trait compatibility. The native log also checks the six constructors and six getters against their prototypes. The coverage gate matches exact native body and bridge names. It rejects focused runs, noncanonical bypass flags, local ghost admissions, incomplete source/specification/executable manifests, modified frozen inputs and any undeclared skipped/unchecked implementation. Its only permitted skipped trait bodies are four explicitly named `StrSearcher` methods belonging to Challenge 21.

`FINAL_RESULT.json` records the successful combined replay. `receipts/replay_native/COVERAGE.json` and its CSV give the full method-to-proof mapping. Native output, source/specification/executable hashes and the frozen input sources/specifications are retained.

## Dependency certificates

The dependency proofs run against the **same frozen runtime specifications and executable identities** as the final main proof. Earlier focused development receipts do not substitute for this replay.

| Native dependency unit | Statements verified |
|---|---:|
| Source accessors and eight length substitutions | 113 |
| Chars / CharIndices steps and constructors | 161 |
| Character length and Ok-only expect | 56 |
| Scalar guard and conversion | 304 |
| Concrete UTF-8 encoder | 269 |
| Reverse callback and specialized Option::map | 63 |
| String bytes / length / emptiness | 50 |
| Numeric Into / TryInto | 68 |
| Option branch and None residual | 53 |
| String range arithmetic and reference safety | 133 |

Counts are per invocation and should not be added as independent theorems: units share helpers. Source-binding and native refinement checks accompany these body proofs.

The encoder uses the actual concrete byte-encoding definition in the integrated prelude. Its proof establishes exact output bytes, unchanged buffer tail, returned pointer/length, UTF-8 validity and the lead-byte sequence length for every Unicode scalar with a sufficient buffer. Four bytes suffice. Changing the runtime head-byte tag or admitting surrogate values is rejected.

The scalar conversion proof has scalar validity as its sole arithmetic precondition. Native lemmas establish the XOR/subtraction guard facts, and the wrapper covers the optional UB check both enabled and disabled. Independent bit-vector checks are cross-checks, not injected proof assumptions.

The delivered `str::get_unchecked` contract explicitly requires valid UTF-8 and a non-null data pointer. Both `str_share` and the C20 `str_bytes` invariant retain that ordinary Rust-reference validity property, including empty strings. The main native proof discharges these stronger source-certificate preconditions at each call.

## Correspondence with the pinned Rust source

The pinned repository `pattern.rs` has SHA-256 `f398ddcfc9e1f30afe5c94ece213cc475a2fffa989f84968869f8f84fc234586`. The standalone original projection has SHA-256 `fc7b5a29d07f1b219a53f7f57cf8a7299aff21b92bc6bbc876fa1612a493226d`. It replaces exactly eight private-field length expressions with public getter length expressions. Reversing those eight changes must restore the pinned file byte for byte. The accessor certificate proves getter/field length equality with live memory and UTF-8 preconditions.

The main source gate uses the pinned compiler to expand both original and annotated crates and invokes the unmodified native refinement checker. Unused macro definitions are removed and elided matcher lifetimes are named so the conservative source-span matcher can align declarations. Before/after compiler MIR is identical after normalizing only impl-declaration end-column metadata. Executable MIR tokens are unchanged. Both sides' hashes and comparison outputs are retained.

Compiler expansion and pretty-print/reparse fidelity, including macro hygiene, remain part of the trusted compiler/frontend boundary. The gate does not independently prove rustc or its pretty-printer.

Dependency units expose private layouts and conditional unsafe proof entries to state sufficient preconditions. Their exact bodies/constants and permitted receiver/path/local-expression transformations are recorded in the source-binding manifests. Most normalized units have native MIR refinement certificates. The following source-composition boundaries remain explicit:

- The original reverse indexed iterator's captured `Option::map` call is unsupported by the native frontend. The actual callback and exact specialized map body are checked; closure-environment formation and dispatch are connected in `REVERSE_COMPOSITION.md`. There is no successful whole-method captured-closure MIR receipt.
- The raw string-range calculation proves its exact pointer and length. The reference wrapper proves formation safety, preserved memory and length. Its complete returned data-pointer identity uses the Rust `&*p` reference-expression semantics, documented in `STR_RANGE_COMPOSITION.md`; the conservative native `create_str_ref` contract does not export that identity.
- Optional UB-check macro gates are proved for both Boolean outcomes, with the exact source predicates. Connecting those gates to compiler configuration remains an explicit source-composition step.
- The encoder's insufficient-buffer branch is unreachable under its proved precondition. Its local panic macro uses a simplified message; no out-of-precondition panic-formatting equivalence is claimed.
- Numeric narrowing reaches only `Ok` at the C20 callsite because its input is at most four. The numeric result/error marker is checked, but abstract std error-ownership reconstruction is not needed or claimed. `Result::expect` is proved on `Ok`. `Option::from_residual` is checked on the actual `None` residual supplied by the checked branch operation.

These are disclosed semantic composition steps and trusted language rules. Failed or unsupported whole-method native checks are not labeled PASS.

## Assumptions and trusted base

The challenge permits slice-module safety/functionality, functional correctness of `str/validations.rs`, and valid UTF-8 input haystacks. The iterator certificate contains exactly five allowed `assume_correct` declarations for source-exact validation helpers/decoders. Source binding checks their bodies and count. The main Challenge 20 proof has no assumption permission.

The character-only `slice::contains` contract requires a live typed slice share, a live lifetime token, needle memory/ownership and an exact `T = char` guard. It does not assert nonpanicking behavior for arbitrary user-defined equality.

The general trusted base includes the pinned compiler/MIR exporter, VeriFast and its solver, Rust reference/ownership/lifetime interpretations, standard primitive contracts and the shipped separation-logic/list library. Inherited `frac_borrow_sep` and reference-initialization bridge primitives retain their upstream trust status. This package does not independently prove the verifier's implementation or lifetime axioms sound.

Four generic arithmetic laws are ported from the pinned shipped `bitops.gh`: OR, right shift, power-of-two masking and XOR. The concrete encoder and scalar-validity theorems have native bodies. No UTF-8-specific theorem is introduced as a bare axiom. Exact arithmetic provenance is included.

The final tool profile is based on VeriFast commit `bce5ba5c5319dce2664406b6dce8f31c27fbe6c2`, with source tree `10bc7c6035be54dd71d5ebfe4edfe09371bc4b2f`. Bounded additions cover array ownership/borrowing, separately enforced generated and inherited contracts, erased-runtime-reference representation handling, a guarded implicit shared-array identity reborrow, exact const-generic unsize metadata and outcome handling for slice casts. The shared-reborrow interpretation remains a semantic primitive; it produces no ownership, initialized-reference token or read permission.

Sixteen final-profile controls matched their expected outcomes, including rejection of missing/expired tokens, missing shares, raw-reference bypass, invalid empty-array addresses, wrong metadata and reserved-name shadowing. Earlier profile controls and native build receipts are included. These controls support the specific changes; they are not an independent soundness proof for the verifier.

## Reproduction

For a fresh Linux x86_64 host with the prerequisites in `toolchain/portable/README.md`:

```bash
bash verify.sh --build
```

With the pinned dependency/tool profile already built:

```bash
C20_DEPS_ROOT=/absolute/path/to/build \
C20_TOOL_BIN=/absolute/path/to/build/source/bin \
bash verify.sh
```

The runner checks delivered input hashes, freezes proof sources/specifications/executables, runs the native proof, requires complete coverage, checks source correspondence, replays the foundation certificates and checks that inputs did not change. It writes `FINAL_RESULT.json` only after all required gates pass.

The archive contains sources, exact patches, specifications, pinned dependency URLs/checksums, build/replay scripts and receipts. Executables and large dependency caches are regenerated. The package's proof replay was executed from its staged directory with the pinned built tools. All five portable source profiles were separately replayed to exact tree identities; altered-source rejection and fresh local rustup bootstrapping passed. The entire portable fresh dependency download and compiler rebuild were not repeated end to end. Actual native builds used the previously checked dependency cohort. These reproduction claims are kept separate.

## Provenance

This work extends Anthony Gair's public Challenge 20 proof in PR #826, head `6f806588edfe41abe54510658a92ceccc3bcc808`, and reuses the supplied Challenge 21 enum-identity and closure-annotation tooling. The changes close constructor, matcher, getter, unwind and source/dependency gaps documented in that baseline. Upstream code and its applicable licenses remain attributed to their respective authors.

Primary references:

- https://model-checking.github.io/verify-rust-std/challenges/0020-str-pattern-pt1.html
- https://github.com/model-checking/verify-rust-std/pull/826
- https://github.com/model-checking/verify-rust-std/tree/f94155ef2983580c9c012740b75793df2922d2e5
- https://github.com/tonygair/verifast/tree/bce5ba5c5319dce2664406b6dce8f31c27fbe6c2
