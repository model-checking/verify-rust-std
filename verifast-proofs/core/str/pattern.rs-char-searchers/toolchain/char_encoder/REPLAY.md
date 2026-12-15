# Replaying the encoder foundation

The complete native proof is `encoder_concrete.rs`; `ARITHMETIC_TCB.md` explains its public-wrapper precondition, exact source binding, arithmetic primitives, source projection, and final integrated replay.

For an independent standalone replay, first build a supported `derived`, `proofmodes`, or `array-support` tool profile with the accompanying portable recipe. Then:

```bash
python3 prepare_encoder_workspace.py /new/tool-build/source/bin /new/encoder-work
source /new/tool-build/env.sh
python3 /new/encoder-work/bind_encoder_source.py
python3 /new/encoder-work/run_encoder_receipts.py
python3 /new/encoder-work/validate_bitops_z3.py
```

The preparation script requires a new destination. It copies actual executables/specifications, applies the concrete character model and structural natural-number definition patches, and adds the three-law arithmetic port. It does not modify the tool build. The receipt runner executes the native positive, native source refinement, wrong-runtime-tag rejection and invalid-scalar rejection, with AArch64 and unwinding enabled. `-allow_dead_code` is used because the insufficient-buffer panic branch is unreachable under the explicit precondition.

For the joint integration claim, the strongest receipt is `receipts/root_final_runtime/RESULT.json`: the unchanged encoder unit was independently proved against exactly the frozen runtime/specifications used by the complete integrated Challenge20 check. It includes the complete specification hash inventory. Its arithmetic port contains four generic bit-operation laws, including the XOR law needed by scalar conversion; the encoder proof itself uses three. To repeat with another integration copy, run `replay_root_runtime.py --runtime /path/to/that/runtime` after sourcing the matching tool environment.

All original source files needed by `bind_encoder_source.py` are included in `sources/`, with original public URLs and SHA-256 receipts. The binder does not need network access. No claim is made for short-buffer panic formatting or whole-crate refinement by this standalone artifact.
