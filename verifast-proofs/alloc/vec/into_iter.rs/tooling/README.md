# CH24 checker tooling

The proof sources under `../` are independent of this directory. The patches here modify **VeriFast**, not Rust:

- `checker.patch`: the nine-file delta against VeriFast 26.10, commit `f76012fb518703b1d98e243ac4f487f16877cfcb`, including the Rust MIR exporter and the OCaml checker.
- `spec-library.patch`: the three changed bundled Rust specification files used in the replay. These are part of the proof's trust boundary, including the allocator contracts that exclude certain unwind outcomes.
- `SOURCE-PATCHED.sha256` pins the patched files and build inputs. The 155-file compiler selection is recorded in `RUNTIME_SELECTION.json`.

The separate **CH24 VeriFast strict targets** workflow follows the CH21/CH28 source-build pattern. It provisions pinned public inputs, then builds and checks the 22 selected bodies in a non-root offline network namespace on Ubuntu 24.04 x86-64. The existing required checks and their stock VeriFast installation are unchanged. This workflow does not use a private build cache, publish binaries, or rely on precomputed MIR output.

## Local replay on Ubuntu 24.04 x86-64

From the repository root, with Python 3.12+, `git`, `curl`, a native build toolchain, and `sudo unshare` available:

```bash
suite="$PWD/verifast-proofs/alloc/vec/into_iter.rs"
scratch=$(mktemp -d)
python3 -B "$suite/tooling/provision.py" --out "$scratch/inputs"
sudo unshare --net runuser -u "$(id -un)" -- bash \
  "$suite/tooling/build-and-replay.sh" "$scratch/inputs" "$scratch/out"
```

A successful run writes `out/CI_RECEIPT.json`, with 22 selected-body results and 22 fresh MIR exports. The driver validates the target identities and statement counts, the exact proof and model inputs, and the byte-preserving export receipts. Freshly source-built executable hashes are recorded alongside, not substituted for, the archived executable hashes; linker or build-path metadata can affect binary identity.

The [local source-build receipt](LOCAL_SOURCE_REPLAY.json) records 22/22 and 22 fresh MIR exports. It is not a hosted CI result.

This is an experimental reproduction check, not a ruling on tool acceptance or a check of whole-crate refinement. See [the replay scope](../REPLAY.md).
