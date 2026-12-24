# Challenge 17 (`core::slice`) VeriFast Proof Package

Formal deductive separation-logic verification of all 37 target functions for [Challenge 17](../../../../doc/src/challenges/0017-slice.md) (Tracking Issue [#281](https://github.com/model-checking/verify-rust-std/issues/281)) in `library/core/src/slice/mod.rs`, together with the backing implementations in `library/core/src/slice/raw.rs` and `library/core/src/slice/rotate.rs`.

The proof does not verify with a released VeriFast. `verify.sh` builds VeriFast 26.10 from source with the five patches in `verifast-patches/` and uses that build. The proof also relies on trusted declarations in `verified/std_extra.rsspec` (62 lemmas without proofs, 8 predicates and 12 `fix` functions without definitions, 46 function contracts). [TRUSTED-BASE.md](TRUSTED-BASE.md) lists the patches, these declarations and the caveats.

## Verification Coverage

All proofs are unbounded (arbitrary slice length, arbitrary `const N: usize` / `const LANES: usize`) and parametrically polymorphic in generic `T` (no monomorphization, satisfying Issue #734). All proofs run under both `-C debug-assertions=on` and `-C debug-assertions=off` and pass MIR `refinement-checker` against byte-identical copies of `library/core/src/slice/{mod,raw,rotate}.rs`.

### Part 1: 10/10 Unsafe Functions (`library/core/src/slice/mod.rs`)

| Function | Verified Body | Notes |
|---|---|---|
| `get_unchecked` | Yes | Generic `I: SliceIndex<[T]>`. The body is one call to the trusted `SliceIndex` contract; the impls in `slice/index.rs` are not verified (TRUSTED-BASE §5, item 2) |
| `get_unchecked_mut` | Yes | Generic `I: SliceIndex<[T]>`. Same as `get_unchecked` |
| `swap_unchecked` | Yes | In-bounds `a < len`, `b < len`, handles `a == b` and `a != b` |
| `as_chunks_unchecked` | Yes | Generic `T`, `const N: usize` (`N != 0`, `len % N == 0`) |
| `as_chunks_unchecked_mut` | Yes | Generic `T`, `const N: usize` (`N != 0`, `len % N == 0`) |
| `split_at_unchecked` | Yes | Arbitrary `mid <= len` |
| `split_at_mut_unchecked` | Yes | Arbitrary `mid <= len`, disjoint mutable halves |
| `align_to` | Yes | Generic `T`, `U`; also verifies `align_to_offsets`, `align_to_gcd`, and `const { Self::align_to_gcd(...) }`. The contract requires a witness predicate that only the SIMD lemmas produce, so it is usable only with `U = Simd<T, N>` (TRUSTED-BASE §3.4) |
| `align_to_mut` | Yes | Generic `T`, `U`; full round-trip transmute borrow closure. Same witness predicate as `align_to` |
| `get_disjoint_unchecked_mut` | Yes | Generic `T`, `I: SliceIndex<[T]>`, `const N: usize`; arbitrary loop over `0..N`. The disjointness of the `N` results is a trusted axiom, not derived (TRUSTED-BASE §3.3) |

### Part 2: 27/27 Safe Abstractions (`library/core/src/slice/mod.rs`)

All 26 `pub` safe functions pass both body verification and VeriFast's RustBelt `safety_proof` semantic-typecheck (`Function prototype implementation check`). The private helper `get_disjoint_check_valid` has no `safety_proof`. Its body is verified against a contract whose precondition is stronger than the one its type gives (the precondition its only caller, `get_disjoint_mut`, establishes), and over the proof's own stub slice iterator and trusted iterator contracts (TRUSTED-BASE §4 and §5, item 6).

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

`get_disjoint_mut` and `get_disjoint_check_valid` are verified against the `GetDisjointMutIndex` trait's specification. All five impls of the trait are verified as well: VeriFast checks each method's contract against the trait's specification and verifies its body, and `verify.sh` requires both for all ten methods (negative tests `vf_25` to `vf_31` and `vf_38`). The `core::range` impls convert `*self` to an `ops` range and call the impls above on a reference to it; in `verified/` the converted range is bound to a local (`let r = Range::from(*self); r.is_in_bounds(len)`) so that ghost code can share it before the call, and the refinement-checker checks this against the original. The two `is_overlapping` bodies call a trusted lemma whose side condition (the local is declared without `mut`) is checked by `verify.sh`, not by VeriFast (TRUSTED-BASE §3.5).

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

# Negative suite (34 VeriFast UB/soundness mutants + 5 refinement-checker anti-tampering mutants)
cd ../mod.rs-negative
bash verify.sh
```

## Static Checks

- Zero edits to `library/` or `.github/workflows/`.
- `original/slice/{mod,raw,rotate}.rs` are byte-identical (`diff` exit 0) to `library/core/src/slice/{mod,raw,rotate}.rs`.
- A line-by-line text scan of the `.rs` files under `verified/` (step 2 of `verify.sh`) finds zero `assume(...)`, zero `#[verifast::trusted]`, zero `assume_correct`, and zero `__VeriFast_wrapper`. `verify.sh` passes no `-allow_assume`, `-allow_dead_code`, or `-allow_ignore_ref_creation` flag.
- Step 2b of `verify.sh` parses the ghost code of the same files: each of the 72 lemmas has a body, the four `type_pred_def` / `type_proj_def` declarations are the expected ones, and the calls of the trusted lemmas that have a side condition are counted against fixed numbers (TRUSTED-BASE §3.6).
- Step 2c of `verify.sh` rejects a text that VeriFast could read differently from steps 2 and 2b (for example a `//@` after code on the same line), pins `verified/std_extra.rsspec` by SHA-256, and counts the words `lem`, `lem_auto`, `type_pred_def`, `type_proj_def`, `allow_dead_code` and the names of the side-conditioned lemmas over the whole text, and pins the lines that contain them (TRUSTED-BASE §1).
- After each VeriFast run, `verify.sh` compares the functions of `verified/` that VeriFast verified with the list in `verified-functions.txt` (316 names), under `-C debug-assertions=on` and `off`.
- These checks do not cover the content of `verified/std_extra.rsspec`, where every declaration is trusted, or the assumptions built into the patched verifier. The two `type_proj_def` declarations in `verified/lib.rs` are trusted as well (TRUSTED-BASE §1 and §2.3).
- The stock VeriFast `bin/rust/` specification files are not modified (0 diff lines). The verifier binaries are built from patched sources.
- [TRUSTED-BASE.md](TRUSTED-BASE.md) describes the patches and the trusted declarations by topic, and §3.7 is an index of every name declared in `std_extra.rsspec`.
