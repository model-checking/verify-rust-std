# Challenge 21: strict StrSearcher proof continuation

This is an attributed continuation of Anthony Gair's PR827 at commit
`f19eca32db4873c353d918b1d7e6de1a1c4a032a`. The existing contribution supplies
the native search algorithm, invariant C, search-method proof and much of the
patched VeriFast support. The strict source is the preserved December 8 candidate;
the December 11 integration adds reproducible, source-bound execution checks.
`UPSTREAM_README.md` preserves the original public contribution's explanation.

## Run from a clean checkout

Use Linux x86_64 or macOS arm64 with Git, Python 3.9+, curl, make, a C/C++ toolchain,
and rustup available. The build downloads and checks pinned dependencies. Choose
fresh output directories outside this proof directory.

```bash
bash build-verifast.sh /absolute/path/to/strsearcher-tools
bash verify.sh /absolute/path/to/strsearcher-tools /absolute/path/to/strsearcher-proof-run
```

For an integrity-only check:

```bash
python3 scripts/verify_integrated.py --check-inputs-only
```

That command does not run the prover. A fresh proof run emits `SUMMARY.json`,
`PREFLIGHT.json`, `POSTFLIGHT.json`, `REBUILT_TOOL_HASHES.json`, complete logs,
and `proof_check/RESULT.json`. A local PASS requires the full native proof and
source refinement to succeed under the declared profile, and the inputs, runtime
specifications and executables to remain unchanged. The workflow invokes these
same build and verification entrypoints and retains the receipts.

`STRICT_STATUS.json` is the immutable historical source/specification profile,
including the December 8 executable identities. It is not a December 11 proof
receipt. A newly built verifier is recorded in a separately identified tool
manifest; no historical hash is rewritten to accommodate a rebuild. The preflight
checks the pinned Git commit, patched source tree, critical source hashes, build
marker, three actual executables and all 25 runtime specification/support files.
These checks establish provenance and profile consistency, not compiler or verifier
soundness. See the per-run summary for actual execution status.

## Target and scope

The verification target is `library/core/src/str/pattern.rs` from challenge-repository
commit `f94155ef2983580c9c012740b75793df2922d2e5`. Its SHA-256 is
`f398ddcfc9e1f30afe5c94ece213cc475a2fffa989f84968869f8f84fc234586`.
The runner checks this target in the checkout, checks the declared eight accessor
normalizations outside StrSearcher, and runs full original-to-annotated source
refinement. The repository's runtime `library/` sources are not modified.

The strict native source has SHA-256
`e00b49dbaa4acb51b738a6d8e6212fd53b8a40691c24f561f586bb7a6f64dc0c`.
Its expected full result is 3,014 verifier statements. This is verifier accounting,
not a theorem count, coverage percentage, number of independent tests, or prize count.

The profile is Rust `nightly-2026-09-25`, `aarch64-unknown-linux-gnu`, 64-bit/LP64,
NEON disabled, `panic=unwind`. Verification rejects local admissions and includes
unwind paths. It covers the actual typed `Pattern::into_searcher` wrapper,
`StrSearcher::new`, the haystack getter, six required search operations and relevant
defaults/helpers. The challenge page's `next_back_reject` denotes the source trait's
`next_reject_back`; it does not identify a seventh method.

The proof is modular over invariant C and symbolic input lengths, without a finite
length, alphabet, step count or selected-history bound. Safe callers and overlapping
shared input storage must be accounted for through typed ownership and the actual
contracts. Coverage and trust assessments accompany the execution package; the
runner's check for reported StrSearcher skips is only a log check, not a substitute
for that source review. The inherited skip flag is used for unrelated character
searchers.

Normal-return range and UTF-8 boundary guarantees are distinct from exceptional
resource restoration. An exceptional contract returning an owned C-valid object
does not by itself promise rollback to the identical prior search state. This
contribution does not claim matching completeness, native termination, complexity,
SIMD coverage, or derived Clone/Debug verification.

## Inherited and strict work

The preserved strict extension removes the public proof's local A3 enum-identity
admission and T1 assumed fingerprint-helper body. It verifies the native callback,
fractional lending and recovery, typed entry/getter/shared-reference adapters,
construction cleanup and full search-method unwind contracts. Existing word-period
mathematics reaches the native reverse preprocessing assertion under its genuine
whole-word-period premise. It includes narrow parameter-free enum and closure
annotation routing tool repairs. The source delta is attributable to the earlier
strict continuation, not newly authored mathematics in this integration run.

The December 11 integration contributes a clean-checkout entrypoint, target and
input manifest checks, explicit rebuilt-tool binding before and after the proof,
updated CI invocation, and receipt retention. It preserves the exact strict source
and specifications. The supplied Git patch is against the attributed public PR head.

## Trust and review decisions

Zero local admissions does not mean an assumption-free proof. Imported contracts
include more than the challenge's expressly permitted slice-module and UTF-8
validation assumptions. Material examples include string prefix/suffix indexing,
character UTF-8 length, string/character iterator behavior and frontend lifetime
and borrowing primitives. The standalone proof of a copied `char::len_utf8` body
in the comparison archive does not establish identity with the actual imported
sysroot function. No external contract is retired by this integration.

The patched VeriFast tool and additional specifications need review. The strict
standard-library overlay requires full live UTF-8 source ownership for its added
prefix/suffix contracts; those imported library bodies are still trusted.
Provenance checks, focused negative controls and a native PASS are evidence about
the declared model, not an independent proof of the whole tool's soundness.

Keep these states separate:

| State | Evidence required |
|---|---|
| Local verification | A fresh full proof, source refinement and passing binding checks |
| Tool approval | Maintainer/committee acceptance of this patched tool and spec profile |
| Repository CI | Actual successful checks on the submitted repository revision |
| Committee acceptance | An explicit acceptance decision under the challenge rules |
| Payment | A separately confirmed award and payment |

The official rules require accepted/integrated tools, automated PR checks,
unchanged runtime semantics and appropriate contributor attribution. They allow
multiple contributors and review contributions in order, but establish no automatic
second reward or reward split for an extension. No publication or submission is
performed by these scripts.

## Primary references

- https://model-checking.github.io/verify-rust-std/challenges/0021-str-pattern-pt2.html
- https://model-checking.github.io/verify-rust-std/general-rules.html
- https://github.com/model-checking/verify-rust-std/pull/827
- https://github.com/model-checking/verify-rust-std/issues/278
- https://github.com/verifast/verifast/issues/1073
