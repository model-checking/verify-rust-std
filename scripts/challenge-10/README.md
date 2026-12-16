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

## Soundness notes

- The harnesses for the `(unbounded)` functions use symbolic lengths up to
  `MAX_ALLOC = 2^51 - 1`. With `--object-bits 10` CBMC has 54 pointer-offset bits;
  the 2^51 bound leaves headroom for internal allocation growth factors (up to
  ~2x/3x) inside a single object. There is no fixed-length or unwind bound.
- `check_remove_matches_unbounded` abstracts `Pattern`/`Searcher` with
  `AnyPattern`/`AnySearcher`, which nondeterministically returns any in-order,
  non-overlapping match sequence within the haystack. `REMOVE_MATCHES_BUDGET`
  matches the headroom of the rejection vector allocation; the loop invariants
  prove the collected rejections are ordered, in-bounds, and non-overlapping, and
  that the compaction loop preserves validity of the `String` buffer.
- `check_retain_unbounded` assumes a byte-level UTF-8 invariant and tracks an
  untouched-tail snapshot plus a char-boundary condition at the write cursor.
  Kept characters are re-encoded at `idx - del_bytes`, so the buffer is valid
  UTF-8 at each loop boundary and after `SetLenOnDrop` restores the length.
- `stub_verified` contracts for `Vec::splice` are proved first
  (`Drain::fill`, `Drain::move_tail`, no-op `RawVec::reserve`, and `Splice::drop`
  for `core::str::Bytes`); the slice modifies targets are derived from the live
  vector pointer, and the CBMC patch includes the SMT2 cyclic-datatype ordering
  fix required for the recursive iterator/pointer types.
