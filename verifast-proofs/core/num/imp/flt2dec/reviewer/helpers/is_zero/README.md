# CH28 reviewer supplement: linked Dragon `Big64x20::is_zero`

This supplement is bound to [PR #850 commit `2f509e8`](https://github.com/model-checking/verify-rust-std/commit/2f509e84cdfe180faf8e611ec154fe1a1f1a95fd). It is not part of that commit, its hosted gate, or a request to accept a tool. This directory contains small text captures and replay scripts, not a verifier, compiler, executable, or whole LLVM module.

## The one claim

For a live, aligned, initialized `Big64x20` input and valid disjoint ABI stack, the selected AArch64 leaf reads the size and no limbs outside the active prefix. On normal return its Boolean is precisely whether the active prefix was all zero. For every unsigned size above 20 it reaches the pinned nonreturning slice-bounds failure call before reading a limb. It does not write the input object. The bound is the physical capacity of this helper, not a bound on Dragon’s digit loop.

The compiled leaf's type layout (160-byte limb storage followed by an eight-byte size, alignment eight) and compiler symbol are recorded. Four raw LLVM call excerpts bind that same symbol to `mant` in the exact original/candidate Dragon bodies at O0 and O2. This is native source/ABI evidence for one scope, not a full Rust-to-machine semantics theorem. The verifier still **imports** the `is_zero` contract. Its normal clause adds `ssize <= 20` and a zero-test of `take(ssize,sdigits)`; the existing shared-input and unwind frames are unchanged. The native panic edge establishes the checked failure call, not behavior of arbitrary panic handlers, nor general Rust aliasing.

## Replay the small captures

Use Python 3.11+ (stdlib only). Preserve LF/UTF-8 in the pinned text observations:

```sh
python3 -B audit_is_zero.py
```

The default replays the hash-checked captures: 27 decoded AArch64 words, **231** symbolic normal-return classes (all-zero or first nonzero) plus one uniform oversized-size interval, four call-site excerpts and 22 embedded LLVM records. Captures alone do not authenticate their extraction; the compiler re-extraction below does. No solver pass is counted by default. To run the generated seven invariant questions, give either the exact selected Linux Z3 shared library or a separately supplied compatible Z3 CLI:

```sh
python3 -B audit_is_zero.py --solver /path/to/selected/libz3.so
# Alternative (reported as reviewer-supplied rather than pinned):
python3 -B audit_is_zero.py --z3-exe /path/to/z3
```

The pinned solver SHA-256 is `1837668dc531d14b3a4fffc0b690b77929d29c41868f98a89686f5ff64da95ea`; it is copied from the official VFDeps input used by the #850 gate. Expect seven named `unsat` results. `--emit-smt2` writes the exact generated query to a *fresh* filename if inspection in another solver is preferred.

## Optional independent extraction and call-site compilation

Check out the exact #850 head. Acquire the pinned inputs with its [workflow acquisition step](https://github.com/latenights054/verify-rust-std/blob/2f509e84cdfe180faf8e611ec154fe1a1f1a95fd/.github/workflows/verifast-ch28-strict-native.yml#L38-L45). The result `ch28-public-inputs/selected_compiler` supplies the exact nightly, LLVM tools, AArch64 library archive, Cargo shims and solver. The source-built workflow is the canonical way to provision; no historical prebuilt proof runtime is required.

In a loopback-only Linux namespace as a non-root user (same separation as the PR's offline step):

```sh
python3 -B audit_is_zero.py \
  --repo "$REPO" --compiler-root "$INPUTS/selected_compiler" \
  --solver "$INPUTS/selected_compiler/vfdeps-adf88dc/lib/libz3.so"
```

This matches exact public proof/model/selection bytes, pins selected compiler and tool inputs, re-extracts the rlib member, compares disassembly, `.text`, and embedded bitcode, regenerates the type-layout observation and recompiles the four caller sides. Native outputs are temporary. The target leaf/caller code is **not executed**, and no invalid `Big64x20` value is constructed.

## Optional model-use ablation on exact public head

Run the #850 gate once with the official pinned acquisition inputs. Then use its `ch28-offline-gate/runtime` and local `RECEIPT.json` (not a historical private proof receipt):

```sh
python3 -B replay_caller.py \
  --repo "$REPO" --compiler-root "$INPUTS/selected_compiler" \
  --runtime "$GATE/runtime" --gate-receipt "$GATE/RECEIPT.json"
```

The script requires loopback-only non-root Linux, checks all selected compiler files and model/tool runtime hashes, and uses fresh isolated runtime copies. It replays the exact #850 `verified/lib.rs` both times. Expected: **5,857** verified statements with the selected model; exit 1 at the existing Dragon ghost assertion in `verified/lib.rs:5276` with only the `is_zero` normal size/Boolean strengthening removed. The failure is at the size conjunct; this control does not isolate the Boolean conjunct. It does not change `is_zero` ownership, unwind, any other imported model, or any executable source. This distinguishes actual use from a model fact present only on paper; it does not prove that the imported contract was inlined or replace the native bridge above.

Public Rust/LLVM-derived excerpts retain the Rust Project's licensing context: [Rust source provenance and notices](https://github.com/model-checking/verify-rust-std/blob/f94155ef2983580c9c012740b75793df2922d2e5/COPYRIGHT), [MIT notice](RUST-LICENSE-MIT). The external VeriFast tool base, its notices and contest eligibility are separate.

## Recorded local replays

- [Native and LLVM receipt](IS_ZERO_NATIVE_RECEIPT.json): clean re-extraction, four compile-only caller checks, and pinned Z3.
- [Selected caller receipt](IS_ZERO_CALLER_SELECTED_RECEIPT.json) and [weakened-model receipt](IS_ZERO_CALLER_WEAKENED_RECEIPT.json): separate clean private scratch runs with the same exact source and source-built verifier. These are not GitHub-hosted outputs. Rebuilt tool or stdout/stderr digests can vary with checkout and build paths; replay checks the current build's generated receipt, the pinned proof/model bytes and expected results, not a byte-identical old executable.
- The capture-only check also passed from a copy with no repository or toolchain; appending a byte to one copied capture failed its identity check.
