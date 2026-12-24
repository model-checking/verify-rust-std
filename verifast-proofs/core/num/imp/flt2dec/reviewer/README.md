# CH28 #850 reviewer bundle

Reproducible supporting evidence for [PR #850](https://github.com/model-checking/verify-rust-std/pull/850) at **`2f509e84cdfe180faf8e611ec154fe1a1f1a95fd`**. The production library and selected proof/model are unchanged. The [existing hosted job](https://github.com/model-checking/verify-rust-std/actions/runs/49069186573/job/150938527713) ran the original main gate, not these supplemental checks. Eligibility of the patched tool is a separate committee question.

## First pass: verify the packet and source mapping

Use Python 3.11+ with Pygments and the `z3-solver` Python binding (tested with Pygments 2.17.2/2.21.0 and Z3 5.3.1). The quick checks require no Rust compiler or execution of target Rust. `--lean /path/to/lean` replays the supplemental Lean 4.34.1 certificates rather than just pinning their source. Optional `--is-zero-solver` supplies the exact Linux Z3 shared library for a fresh `is_zero` LLVM SMT replay. `--repo` checks exact Git objects and needs both the audited commit and its pinned parent; a single-commit shallow clone is insufficient:

```bash
git clone https://github.com/latenights054/verify-rust-std.git
git -C verify-rust-std checkout --detach 2f509e84cdfe180faf8e611ec154fe1a1f1a95fd
CHECKOUT=$(realpath verify-rust-std)
BUNDLE=/absolute/path/to/this/bundle
python3 -B "$BUNDLE/verify_bundle.py" --repo "$CHECKOUT"
```

| Lane | What fresh replay checks | Limit |
|---|---|---|
| [Source map](source_map/REFERENCE_MAP.json) | Five production files match their parent and snapshots. Ten target bodies match the assembled reference directly; two Grisu optimized targets use checked `Fp` call adapters. All 12 signature token lists and seven helper bodies are checked. | This is a token/adapter check, not Rust name resolution, semantics or a replacement for the existing reference-to-proof comparator. |
| [Census](census/CAPTURED_LOCAL_CENSUS.json) | Full local replay enters all 12 named function bodies and verifies one combined unit of 5,857 statements. No trusted-function or skip directive is added. | The original hosted gate checked the aggregate result, not these separate named entries. They are events in a single run, not 12 independent proofs. `-allow_dead_code` disables the structural dead-code diagnostic; it does not select functions. |
| [`is_zero`](helpers/is_zero/README.md) | Supports the strengthened checked prefix-zero guarantee on the actual pinned AArch64 symbol. | The main proof still consumes an imported contract, not an inlined proof of production bignum. |
| [`u8` fill](helpers/fill/README.md) | Concrete fill leaf and caller checks, one-clause ablations, and pinned native dispatch and O2 transfer. | Relies on the modeled write intrinsic and a valid exclusive slice/ownership and provenance frame. |
| [`rposition`](helpers/rposition/README.md) | Rechecks scoped O0/O2 observations, numeric bounds, and optional Lean proofs and model ablations. | Scoped pointer arithmetic is not provenance. Bounds for arbitrary callback decisions do not imply exact last-non-nine behavior or no unwind for arbitrary callbacks. |

## Full replay on a Linux x86-64 verifier host

The analyzed Rust target is AArch64 GNU/Linux under the pinned compiler with release wrapping, `panic=unwind`, and debug assertions off. No target binary is executed. Use an unmodified exact PR checkout, Python 3.12+ as on Ubuntu 24.04, Git, curl, the public build prerequisites, and permission to create a loopback-only Linux network namespace. The exact [#850 workflow](https://github.com/latenights054/verify-rust-std/blob/2f509e84cdfe180faf8e611ec154fe1a1f1a95fd/.github/workflows/verifast-ch28-strict-native.yml) downloads pinned public material (several GiB including builds). Set `SCRATCH` to a new directory outside the checkout and kit.

```bash
mkdir "$SCRATCH"
PUBLIC_INPUTS="$SCRATCH/public-inputs"
GATE_OUTPUT="$SCRATCH/primary"
python3 -B "$BUNDLE/replay/check_inputs.py" --checkout "$CHECKOUT" --checkout-only
python3 -B "$CHECKOUT/verifast-proofs/core/num/imp/flt2dec/ci/public-source-v6/provision_public_inputs.py" \
  --checkout-root "$CHECKOUT" --out "$PUBLIC_INPUTS"

sudo unshare --net runuser -u "$(id -un)" -- \
  bash "$BUNDLE/replay/run_offline_primary.sh" "$CHECKOUT" "$PUBLIC_INPUTS" "$GATE_OUTPUT"
sudo unshare --net runuser -u "$(id -un)" -- \
  bash "$BUNDLE/census/run_census.sh" "$CHECKOUT" "$PUBLIC_INPUTS/selected_compiler" "$GATE_OUTPUT" "$SCRATCH/census"
```

The census checks the supplied gate receipt, all 3,395 compiler files and all 113 runtime/model files before replaying. **Reuse is fine**: if a local gate and compiler already pass those checks, set `GATE_OUTPUT` and `PUBLIC_INPUTS` to those exact outputs and go straight to the census. The compiler inputs are pinned; tool binaries are checked against the supplied source-build receipt, not assumed byte-identical across machines.

Use those same `$CHECKOUT`, `$PUBLIC_INPUTS` and `$GATE_OUTPUT` values to replay the helpers. In a **non-root, loopback-only namespace**, run:

```bash
COMPILER="$PUBLIC_INPUTS/selected_compiler"
python3 -B "$BUNDLE/helpers/is_zero/audit_is_zero.py" --repo "$CHECKOUT" \
  --compiler-root "$COMPILER" --solver "$COMPILER/vfdeps-adf88dc/lib/libz3.so"
python3 -B "$BUNDLE/helpers/is_zero/replay_caller.py" --repo "$CHECKOUT" \
  --compiler-root "$COMPILER" --runtime "$GATE_OUTPUT/runtime" --gate-receipt "$GATE_OUTPUT/RECEIPT.json"
python3 -B "$BUNDLE/helpers/fill/replay_fill.py" --checkout "$CHECKOUT" \
  --compiler "$COMPILER" --runtime "$GATE_OUTPUT/runtime" --out "$SCRATCH/fill"
python3 -B "$BUNDLE/helpers/rposition/run_verifast_replay.py" --checkout "$CHECKOUT" \
  --compiler "$COMPILER" --gate "$GATE_OUTPUT" --out "$SCRATCH/rposition"
```

The last command reruns the positive and all three verifier ablations; the portable `rposition` native structural recheck still uses captured compiler outputs, with fresh SMT and optional Lean proofs. Detailed CLI options and failure diagnostics are in each helper README. Point replays to distinct, fresh scratch directories. The existing public gate plus the census and helper replays are separate observations. Do not relabel their local receipt hashes as hosted output. Raw verifier logs and native compiler dumps stay in the local scratch directories, not this bundle.

The packet intentionally excludes private run archives, workstation paths, prebuilt executables and proof workspace history. Verifier source lineage and terms are in the [public tool recipe](https://github.com/latenights054/verify-rust-std/blob/2f509e84cdfe180faf8e611ec154fe1a1f1a95fd/verifast-proofs/core/num/imp/flt2dec/tool-source-v5/README.md); see the [import trust ledger](https://github.com/latenights054/verify-rust-std/blob/2f509e84cdfe180faf8e611ec154fe1a1f1a95fd/verifast-proofs/core/num/imp/flt2dec/IMPORT_TRUST_LEDGER.md) before interpreting the results.
