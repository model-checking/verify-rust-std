# Challenge 22: round 2 generic reference-observation repair

This is a separate repository integration for the repaired generic profile. It preserves the historical `../continuation` profile and workflow unchanged.

The new Pattern observation is indexed by the actual reference. Moving an observation to an initialized alias requires the explicit shared-reference initialization law under a mask containing `Nlft`, plus the checked atomic transport in `SplitInternal::remainder`. Equality of reference origins alone no longer transports this resource. The new rejection control verifies that distinction.

The positive gates check 2,408 statements for the main proof and 2,515 for the main proof plus nine composed clients, each with debug assertions on and off. The larger total includes the main proof. Four semantic rejection controls, guarded kernel/macro normalizations and both normalized main refinements are required. The exact immutable source and coverage pins are in `payload/PINS.json` and `payload/PORTABLE_INPUTS.json`.

Six original lifecycle laws plus L7 and a semantic observation-rebind law remain imported (eight core laws). The nonghost remainder path now uses native initialized-reference sharing for physical access, while the ghost initializer retains full L6. This is not a universal proof of all Pattern implementations. The three existing UTF-8 assumptions, the checked fixed32 bridge, the repaired projection tool profile and compiler/refinement boundaries remain explicit. This workflow does not claim to run the separate native fieldwise 1,314 profile or the concrete Char profile.

## Repository and prerequisite gates

`verify_round2.py` binds the actual repository `library/core/src/str/iter.rs` and `pattern.rs` bytes, the unchanged R1 profile/tool pins/runner and all 40 portable R2 files. It requires a completed R1 run with its original frontend controls, semantic controls, main/client proofs, refinements and two exact fixed32 Kani harnesses. The R1 kernel source must be byte-identical to the kernel used by R2. The R2 normalizer retains its archived pinned certificate; the separate prerequisite also proves that exact kernel source in the R1 run.

The new workflow first runs the R1 builder and verifier, then this R2 driver. The existing R1 workflow remains an independent historical gate. This arrangement does not silently reinterpret its 2,399/2,506 counts as the new 2,408/2,515 counts.

For a local run with already built pinned tools and a completed R1 result:

```bash
python3 verify_round2.py --source-only
python3 verify_round2.py \
  --tools /absolute/path/ch22-tools \
  --r1-results /absolute/path/ch22-r1-results \
  --output /absolute/path/fresh-ch22-r2-results
```

Add `--preflight-only` to check the sources, tools, prerequisites and complete portable input set without running a new proof. The command writes only to a fresh output directory. It uses the binary's resolved executable path and the unchanged source-build provenance checks in the portable R2 runner.

`payload/reproduce.py` is the source-pinned standalone generic runner. This revision changes its receipt wording only; its verifier commands, preflight, and pass/fail criteria are unchanged. Its complete preflight also binds the concrete Char source files in the portable input set, although this repository driver invokes only `--kind generic`.

## Integration status

This additive patch targets public PR head `26185199514a861e1ad9ff53779ec4ea687f3edc` after the historical 56-file R1 continuation patch. It changes no library source and no R1 profile or workflow. Local integration validation, execution status and exact patch hashes are delivered in the separate `ROUND2_INTEGRATION_VALIDATION.json` receipt.

The combined proof/review tree at `dd4b3022` passed hosted fork [R1](https://github.com/latenights054/verify-rust-std/actions/runs/48978230621) and [R2](https://github.com/latenights054/verify-rust-std/actions/runs/48978230584); R2 recorded both debug modes, rejection controls and refinements. Fork CI is not a substitute for checks on the eventual upstream PR head, maintainer acceptance or challenge closure.
