# Challenge 22 continuation in the repository

This integration checks the explicit modular continuation against the repository's
actual `library/core/src/str/iter.rs`. It keeps the original PR832 proof and builder
in place and adds a separate CI job. No claim of upstream acceptance is made.

The main profile verifies 2,399 statements in each debug mode, including all 16
native targets, six constructors, twelve public directional iterator methods,
two public remainder methods and 69 typed prototype checks. Unwinding is enabled;
wrapping arithmetic and global dead-code permission are absent from this profile.
The separate projection controls use their explicitly diagnostic profile.

The required composed-caller profile checks the same native implementation plus
nine client functions, with 2,506 statements and 78 typed prototype checks in
each mode. Its six constructor-to-iterator clients cover `split`, `rsplit`,
`matches`, `rmatches`, `match_indices` and `rmatch_indices`. These clients use the
ordinary generic iterator contract and retain the ownership needed during
unwinding. Three local dead-code annotations identify unreachable cleanup in
forward constructors; there is no global dead-code permission. The caller count
includes the main proof and must not be added to 2,399.

## Run

From this directory on Linux x86_64, with Python3, Git, Rustup, make, a C/C++
compiler and `dpkg-deb` available:

```bash
python3 verify.py --source-only
python3 build_tools.py --output /absolute/path/to/new-tools
python3 verify.py --tools /absolute/path/to/new-tools --output /absolute/path/to/new-results
```

The source-only gate binds the original iterator file byte-for-byte to the real
repository source and checks the raw Pattern source digest. `PROFILE.json`
binds all proof inputs, source transformations and expected coverage.

The builder runs the PR's unchanged, hash-checked public builder for repaired
VeriFast204888d5. It then builds the restricted projection profile from a separate
immutable checkout. Its exact resulting Git tree is checked. The extra patch is
the previously reviewed restricted profile; only two unchanged help-text context
lines were rebased, preserving all added and removed semantic lines and every
repair in the new base. The runtime set has 17 files, with standard-spec digest
beginning `98a67f80`. No legacy specification overlay is applied.

The builder also obtains Kani87c87010, its pinned Charon source, the November21
Rust toolchain and SHA-256-pinned CBMC6.11. The optional `--existing-base`,
`--existing-kani` and `--existing-cbmc` arguments reuse current local builds after
checking their identities and explicitly record that reuse. CI uses fresh builds.

`verify.py` validates the built executables, source trees and actual imported
runtime. It runs all 17 finite projection controls, compiles the exact native
fixed32 kernel with Kani and requires both harnesses to succeed with valid-value
checks enabled. Three semantic controls must fail for their expected proof
reason: a false assertion after native remainder, a double-ended marker request
without live opaque searcher state, and a false assertion after the composed
iterator result. An unrelated parser, compiler or resource failure cannot satisfy
these rejection gates.

It then verifies the main and composed-caller profiles in both debug modes,
applies both guarded normalizers to the main profile using that fresh kernel
receipt, and performs both main refinement checks. It checks body coverage and
typed prototype coverage independently of exit codes. Sources, compiled
dependencies and runtime inputs are checked again at the end. The supplemental
caller module is verified as a client of the unchanged native implementation;
its addition is not passed through the main native-source refinement check.

`TOOLS.json` and `RECEIPT.json` contain actual commands, exit codes, times and
log hashes. Failures retain their partial evidence. The workflow retains proof
outputs and small build logs; it does not upload compilers or large tool binaries.

The complete pipeline was executed locally against the real PR832 repository
checkout at `26185199514a861e1ad9ff53779ec4ea687f3edc`, using newly built repaired
tools. Its final receipt reports `PASS_REPOSITORY_CONTINUATION`, with all gates
above passing. The workflow is a proposed GitHub Actions integration: remote
execution and maintainer acceptance have not occurred.

## Trust boundary

Pattern lifecycle and semantic laws remain explicit imported module contracts.
The empty compiler-bound marker shim, exact native macro normalization, and the
cross-tool fixed-array bridge remain review boundaries. The Kani bound is for
the fixed32 helper; it places no bound on string length. This entry does not prove
every public iterator API or establish the bodies of all imported Pattern laws.

The two Rust toolchains serve different tools: September25 for VeriFast and its
refinement checker, November21 for Kani. The bridge checks exact helper source
and reversible normalization, while retaining this cross-tool boundary explicitly.

## Supplemental caller gates

`PROFILE.json` contains the required `composed_clients` entry in its
`supplemental_gates` list. Each entry supplies `name`, `root`, `entry` and
`coverage`, using paths relative to this directory. All input files and coverage
manifests are included in `source_files`. Entries are required in both modes and
receive the same strict positive profile, separate count and body/prototype
coverage gates, and their own logs. They do not alter the main normalizer or
native source.

The verifier derives the fresh compiled safety and Pattern dependencies from the
main profile and supplies them to those caller modules. Additional client results
must be reported separately; their statement counts are not added to the main
profile's count.
