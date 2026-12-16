# Challenge 10: Kani proof for `String`

This directory contains the reproducible toolchain patches and driver script for the
unbounded Kani proof of all 15 Challenge 10 `String` functions.

## Layout

- `kani.patch`: source patch on `model-checking/kani` commit
  `87c87010eda7797d7fa14033ca68bcbe17184a63` (the repository's pinned Kani version).
  It adds the loop-contract/iterator/ownership support used by the proof.
- `cbmc.patch`: source patch on `diffblue/cbmc` commit
  `0e8fb3b7efde9b85416cbfecbef186f79d8d15ac`. It adds quantifier-aware SMT2
  solving and the loop write-set/ownership fixes used by the proof.
- `build-tools.sh`: builds both patched tools from source into
  `library/target/ch10_tools/<hash>/` and prints the installation path.
- `verify.sh`: builds the tools (if necessary) and verifies all Challenge 10
  harnesses with `--object-bits 10` (54-bit offsets, which cover the
  `MAX_ALLOC = 2^51 - 1` harness bound without the memory blow-up of 12 object
  bits).

The proof annotations and harnesses in `library/` are gated by
`#[cfg(all(kani, ch10_proofs))]`; `verify.sh` enables them with
`RUSTFLAGS="--cfg ch10_proofs"`. This keeps the regular Kani workflow (which
uses the stock pinned Kani) unchanged.

## Running

On x86-64 Linux with sudo for the setup dependencies:

```bash
scripts/challenge-10/verify.sh
```
