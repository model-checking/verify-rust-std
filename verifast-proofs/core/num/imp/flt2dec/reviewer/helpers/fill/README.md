# CH28 fill: independently replay the selected import

This is supporting verification for [PR #850](https://github.com/model-checking/verify-rust-std/pull/850) at `2f509e84cdfe180faf8e611ec154fe1a1f1a95fd`, not another challenge solution or a second hosted gate. The selected `round_up` still calls the actual Rust `<[u8]>::fill`. In the selected VeriFast run, that call remains an import. This replay checks why the exact `u8` contract is a reasonable model for that pinned call.

| What the runner checks | Expected result |
|---|---|
| Match the public import to `fill_leaf.rs` after substituting `T = u8` | Same writable initialized slice requirement; exact repeated bytes on normal return; no unwind |
| Verify the normalized leaf and `fill_client.rs` separately | 58 statements for leaf, 65 for full/suffix method clients |
| Change one contract clause at a time in disposable copies of the model, with the same client bytes | Removing repeat rejects the postcondition at line 24; admitting unwind rejects line 25 |
| Compile exact selected original and annotated Rust to LLVM IR at O0, without running it | Each `round_up` has two fill calls for byte 48. The dispatched specialization forwards pointer, length and byte, and performs an alignment-1 `llvm.memset` |
| Compile normal std method route and the checked leaf at O2, without running either | Equal function IR, target, reachable attributes and intrinsic declaration after the function symbol, its verified name-derived GUID and metadata numbering are accounted for |

Use the [public CH28 workflow](https://github.com/latenights054/verify-rust-std/blob/2f509e84cdfe180faf8e611ec154fe1a1f1a95fd/.github/workflows/verifast-ch28-strict-native.yml) preparation and source-build steps to obtain inputs. Linux, Python 3.11+, a non-root user and a loopback-only network namespace are required. The supplied runtime must be under the completed gate output next to its `RECEIPT.json`, with the pinned compiler in the public provisioner's `selected_compiler` layout. Pass absolute paths to a **new** scratch directory:

```sh
sudo unshare --net runuser -u "$(id -un)" -- python3 -B ./replay_fill.py \
  --checkout "$CHECKOUT" --runtime "$GATE_OUTPUT/runtime" \
  --compiler "$PUBLIC_INPUTS/selected_compiler" --out "$FRESH_SCRATCH"
```

`--check-source-only --checkout "$CHECKOUT"` checks source/model hashes and concrete contract parity without Linux or execution. A full pass emits `PASS_PUBLIC_FILL_LEAF_AND_SELECTED_NATIVE_BRIDGE` and a path-free `RECEIPT.json`. `OBSERVED_RECEIPT.json` records a clean full local replay against freshly source-built public inputs. Runtime tools are rehashed against the completed source-build receipt; do not require them to match the byte hashes of another machine's build. The larger transient IR, logs and two model-control runtime copies are not part of this package.

**Trust boundary.** The proof leaf uses the existing modeled `core::ptr::write_bytes::<u8>` and the existing array-ownership conversion. It checks valid non-null/aligned slice arguments, including an empty slice without requiring dereferenceability, and relies on modeled slice bounds, initializedness and pointer provenance. The native `SpecFill<u8>` body uses the intrinsic; scoped IR agreement connects these implementations only for the pinned compiler, AArch64 GNU/Linux and release/unwind profile. This is not a foundational proof of the intrinsic, a general compiler equivalence proof, or a claim that the import was inlined and verified in the primary proof.
