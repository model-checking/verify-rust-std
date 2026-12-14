# Challenge 17 (`core::slice`) VeriFast Proof Package

Formal deductive separation-logic verification of all 37 target functions for [Challenge 17](../../../../doc/src/challenges/0017-slice.md) (Tracking Issue [#281](https://github.com/model-checking/verify-rust-std/issues/281)) in `library/core/src/slice/mod.rs`, together with the backing implementations in `library/core/src/slice/raw.rs` and `library/core/src/slice/rotate.rs`.

## Verification Coverage

All proofs are unbounded (arbitrary slice length, arbitrary `const N: usize` / `const LANES: usize`) and parametrically polymorphic in generic `T` (no monomorphization, satisfying Issue #734). All proofs run under both `-C debug-assertions=on` and `-C debug-assertions=off` and pass MIR `refinement-checker` against byte-identical copies of `library/core/src/slice/{mod,raw,rotate}.rs`.

### Part 1: 10/10 Unsafe Functions (`library/core/src/slice/mod.rs`)

| Function | Verified Body | Notes |
|---|---|---|
| `get_unchecked` | Yes | Generic `I: SliceIndex<[T]>` |
| `get_unchecked_mut` | Yes | Generic `I: SliceIndex<[T]>` |
| `swap_unchecked` | Yes | In-bounds `a < len`, `b < len`, handles `a == b` and `a != b` |
| `as_chunks_unchecked` | Yes | Generic `T`, `const N: usize` (`N != 0`, `len % N == 0`) |
| `as_chunks_unchecked_mut` | Yes | Generic `T`, `const N: usize` (`N != 0`, `len % N == 0`) |
| `split_at_unchecked` | Yes | Arbitrary `mid <= len` |
| `split_at_mut_unchecked` | Yes | Arbitrary `mid <= len`, disjoint mutable halves |
| `align_to` | Yes | Generic `T`, `U`; also verifies `align_to_offsets`, `gcd`, and `const { gcd(...) }` |
| `align_to_mut` | Yes | Generic `T`, `U`; full round-trip transmute borrow closure |
| `get_disjoint_unchecked_mut` | Yes | Generic `T`, `I: SliceIndex<[T]>`, `const N: usize`; arbitrary loop over `0..N` |

### Part 2: 27/27 Safe Abstractions (`library/core/src/slice/mod.rs`)

All 26 `pub` safe functions pass both body verification and VeriFast's RustBelt `safety_proof` semantic-typecheck (`Function prototype implementation check`). Private helper `get_disjoint_check_valid` is verified directly.

| Function | Verified Body | `safety_proof` |
|---|---|---|
| `first_chunk` | Yes | Yes |
| `first_chunk_mut` | Yes | Yes |
| `split_first_chunk` | Yes | Yes |
| `split_first_chunk_mut` | Yes | Yes |
| `split_last_chunk` | Yes | Yes |
| `split_last_chunk_mut` | Yes | Yes |
| `last_chunk` | Yes | Yes |
| `last_chunk_mut` | Yes | Yes |
| `reverse` (+ nested `revswap`) | Yes | Yes |
| `as_chunks` | Yes | Yes |
| `as_chunks_mut` | Yes | Yes |
| `as_rchunks` | Yes | Yes |
| `split_at_checked` | Yes | Yes |
| `split_at_mut_checked` | Yes | Yes |
| `binary_search_by` | Yes | Yes |
| `partition_dedup_by` | Yes | Yes |
| `rotate_left` | Yes | Yes |
| `rotate_right` | Yes | Yes |
| `copy_from_slice` (+ `copy_from_slice_impl`, `len_mismatch_fail`) | Yes | Yes |
| `copy_within` | Yes | Yes |
| `swap_with_slice` | Yes | Yes |
| `as_simd` | Yes | Yes |
| `as_simd_mut` | Yes | Yes |
| `get_disjoint_mut` | Yes | Yes |
| `get_disjoint_check_valid` | Yes | Private helper |
| `as_flattened` | Yes | Yes |
| `as_flattened_mut` | Yes | Yes |

### Backing Submodules Verified Directly

- `library/core/src/slice/raw.rs`: `from_raw_parts`, `from_raw_parts_mut`
- `library/core/src/slice/rotate.rs`: all 6 functions (`ptr_rotate` including the `MaybeUninit<usize>` word-rotation path, `ptr_rotate_dispatch`, `ptr_rotate_memmove`, `ptr_rotate_gcd`, `ptr_rotate_swap`, `const_min`)
- `library/core/src/slice/mod.rs` core helpers: `len`, `as_ptr`, `as_mut_ptr`, `as_mut_ptr_range`, `iter`, `split_at`, `split_at_mut`

### `GetDisjointMutIndex` Impls (`library/core/src/slice/mod.rs`)

`get_disjoint_mut` and `get_disjoint_check_valid` are verified against the `GetDisjointMutIndex` trait's specification. All five impls of the trait are verified as well: VeriFast checks each method's contract against the trait's specification and verifies its body, and `verify.sh` requires both for all ten methods (negative tests `vf_25` to `vf_31`). The `core::range` impls convert `*self` to an `ops` range and call the impls above on a reference to it; in `verified/` the converted range is bound to a local (`let r = Range::from(*self); r.is_in_bounds(len)`) so that ghost code can share it before the call, and the refinement-checker checks this against the original.

| Impl | `is_in_bounds` | `is_overlapping` |
|---|---|---|
| `usize` | Yes | Yes |
| `Range<usize>` | Yes | Yes |
| `RangeInclusive<usize>` | Yes | Yes |
| `core::range::Range<usize>` | Yes | Yes |
| `core::range::RangeInclusive<usize>` | Yes | Yes |

## How to Run

```bash
# Positive suite (dual-mode VeriFast + completeness check + dual-mode refinement-checker + byte-identity diff)
cd verifast-proofs/core/slice/mod.rs
bash verify.sh

# Negative suite (31 VeriFast UB/soundness mutants + 5 refinement-checker anti-tampering mutants)
cd ../mod.rs-negative
bash verify.sh
```

## Zero-Cheat Guarantees

- Zero edits to `library/` or `.github/workflows/`.
- `original/slice/{mod,raw,rotate}.rs` are byte-identical (`diff` exit 0) to `library/core/src/slice/{mod,raw,rotate}.rs`.
- Zero `assume(...)`, zero `-allow_assume`, zero `-allow_dead_code`, zero `-allow_ignore_ref_creation`, zero `#[verifast::trusted]`, zero `assume_correct`, zero `__VeriFast_wrapper`, and zero bodyless lemmas in `verified/**/*.rs`.
- Stock VeriFast `bin/rust/` standard library specs are completely untouched (0 diff lines).
- Full trusted base, every VeriFast/refinement-checker patch hunk, and every `std_extra.rsspec` declaration are documented 1-to-1 in [TRUSTED-BASE.md](TRUSTED-BASE.md).
