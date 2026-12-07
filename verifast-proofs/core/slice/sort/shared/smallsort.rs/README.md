# Verification of `core::slice::sort::shared::smallsort` with VeriFast

This directory contains a [VeriFast](https://github.com/verifast/verifast) (`26.10`, MIT-licensed, KU Leuven) proof of memory safety and sorting correctness for [`library/core/src/slice/sort/shared/smallsort.rs`](../../../../../../library/core/src/slice/sort/shared/smallsort.rs), addressing [Challenge 8: Contracts for SmallSort](../../../../../../doc/src/challenges/0008-smallsort.md) (Issue #56).

With the [caveats](#caveats-and-trust-boundary) documented below, this proof verifies **absence of undefined behavior** (including every `SAFETY` obligation, pointer alignment/bounds, initialization, valid values, and immutability of shared references) and **full sorting correctness** (permutation and sortedness) for **arbitrary valid slice lengths** and **arbitrary generic element types `T`** (including zero-sized types and non-`Copy` types), without using `-ignore_ref_creation` and without any `assume(false)`.

## Verification Coverage

### Challenge 8 Required Functions & Contracts

| Requirement | Function / Trait Impl | Crate | Memory Safety (`safety_proof` / UB) | Sorting Correctness (`is_perm && is_sorted`) |
|---|---|---|---|---|
| Safety #1 + Correctness #1 (default) | `<T as StableSmallSortTypeImpl>::small_sort` | `verified/default_impls` | Verified (arbitrary `v.len()`, any `F`) | Verified (for any strict weak order `is_less`) |
| Safety #1 + Correctness #1 (specialized) | `<T: FreezeMarker as StableSmallSortTypeImpl>::small_sort` | `verified/specialized_impls` | Verified (arbitrary `v.len()`, any `F`) | Verified (for any strict weak order `is_less`) |
| Safety #2 + Correctness #2 (default) | `<T as UnstableSmallSortTypeImpl>::small_sort` | `verified/default_impls` | Verified (arbitrary `v.len()`, any `F`) | Verified (for any strict weak order `is_less`) |
| Safety #2 + Correctness #2 (specialized) | `<T: FreezeMarker as UnstableSmallSortTypeImpl>::small_sort` | `verified/specialized_impls` | Verified (arbitrary `v.len()`, any `F`) | Verified (for any strict weak order `is_less`) |
| Safety #3 + Correctness #3 (default) | `<T: FreezeMarker as UnstableSmallSortFreezeTypeImpl>::small_sort` | `verified/default_impls` | Verified (arbitrary `v.len()`, any `F`) | Verified (for any strict weak order `is_less`) |
| Safety #3 + Correctness #3 (specialized) | `<T: FreezeMarker + CopyMarker as UnstableSmallSortFreezeTypeImpl>::small_sort` | `verified/specialized_impls` | Verified (arbitrary `v.len()`, any `F`) | Verified (for any strict weak order `is_less`) |
| Safety #4 | `swap_if_less` | Both | Verified (bounds, aliasing, `ManuallyDrop` ownership) | Verified (exact compare-exchange postcondition) |
| Safety #5 | `insertion_sort_shift_left` | Both | Verified (arbitrary `v.len()` & `offset`, `safety_proof`) | Verified (`is_perm` + sorted if `v[..offset]` sorted) |
| Safety #6 | `sort4_stable` | Both | Verified (4-element bounds, aliasing, ownership) | Verified (`is_perm` + `is_sorted`) |
| Safety #7 | `has_efficient_in_place_swap` | Both | Verified (`safety_proof`) | Verified (pure `bool` heuristic) |

### Additional Helper Functions Verified

All internal helpers and threshold methods are also verified without `assume_correct`:

- All 6 `small_sort_threshold` trait impl methods (default + specialized across all 3 traits)
- `small_sort_fallback`, `small_sort_general`, `small_sort_general_with_scratch`, `extend_presorted_half__VeriFast_wrapper`, `small_sort_network`
- `sort9_optimal` (25-gate optimal sorting network, verified via 0–1 principle in `sort_theory.rs`)
- `sort13_optimal` (45-gate optimal sorting network, verified via 0–1 principle in `sort_theory.rs`)
- `insert_tail`, `sort8_stable`, `merge_up`, `merge_down`, `bidirectional_merge`, `panic_on_ord_violation`
- `<CopyOnDrop<T> as Drop>::drop` (with explicit `safety_proof`)

## Directory Layout

- `original/` — Unmodified copy of `library/core/src/slice/sort/shared/smallsort.rs` (`verify.sh` checks byte-for-byte equality via `diff`) and crate root `lib.rs`.
- `with-directives/` — `original/smallsort.rs` with the audited 4-line `with-directives.patch` applied (`verify.sh` checks exact patch equality).
- `verified/default_impls/` — Full VeriFast proof of all helpers and the 3 `default` trait impls.
- `verified/specialized_impls/` — Full VeriFast proof of all helpers and the 3 specialized (`FreezeMarker` / `CopyMarker`) trait impls.
- `sort_theory.rs` — Machine-checked ghost theory (2,200+ lines): strict weak order definitions, permutation (`is_perm`), sortedness (`is_sorted`), ZST value-uniqueness (proved from `to_u8s_`/`from_u8s_` without axioms), 0–1 sorting network theorems (`net9_sorted`, `net13_sorted`), `sort4_correct`, bidirectional merge lemmas, and ownership/array lemmas.
- `std_extra.rsspec` — Minimal trusted extern specs (57 lines) for core/std items not yet in VeriFast 26.10's built-in `std/lib.rsspec`.
- `verify.sh` — Runs VeriFast on both crates, `refinement-checker` on both crates, the `with-directives.patch` check, the `assume(false)` ban, and the byte-for-byte `diff` against `library/`.
- `update.sh` — 3-way `git merge-file` updater for upstream changes to `library/core/src/slice/sort/shared/smallsort.rs`.
- `../smallsort.rs-negative/verify.sh` — Positive control + 8 genuine 1-line UB and sorting-correctness mutants verified to be rejected by **both** VeriFast and `refinement-checker`.

### Why Two Verified Crates?

`smallsort.rs` uses Rust `#![feature(specialization)]` to provide both a `default` impl and a specialized impl for each of `StableSmallSortTypeImpl`, `UnstableSmallSortTypeImpl`, and `UnstableSmallSortFreezeTypeImpl`. VeriFast 26.10 currently assigns the same internal symbol name to both impls of a specialized trait method in a single crate. Splitting into `verified/default_impls` and `verified/specialized_impls` allows VeriFast and `refinement-checker` to verify **every** default and specialized implementation with zero skipped bodies.

## Specification of Sorting Correctness

Memory safety holds unconditionally for any safe comparator `is_less: &mut F` (even one that violates strict weak ordering, e.g., returns non-transitive or nondeterministic results).

Functional sorting correctness is stated conditionally on `is_sw_order::<T, F>(f0)`, meaning the comparator represents a pure strict weak order `sw_lt::<T, F>(f0)`:

```
(!is_sw_order::<T, F>(f0) || (
    is_sw_order::<T, F>(f1) && sw_lt::<T, F>(f1) == sw_lt::<T, F>(f0) &&
    is_perm(vs1, vs) && is_sorted(sw_lt::<T, F>(f0), vs1)
))
```

where `is_perm(vs1, vs)` proves `vs1` is a multiset permutation of input slice `vs`, and `is_sorted(lt, vs1)` proves that for all adjacent pairs `(a, b)` in `vs1`, `!lt(b, a)` (and by transitivity of incomparability, `!lt(vs1[j], vs1[i])` for all `i <= j`).

## Running Verification

From the `verifast-proofs/` directory:

```bash
export PATH="$(pwd):$PATH"
(cd core/slice/sort/shared/smallsort.rs && bash verify.sh)
(cd core/slice/sort/shared/smallsort.rs-negative && bash verify.sh)
```

Or run the top-level repository scripts `verifast-proofs/check-verifast-proofs.sh` and `verifast-proofs/check-verifast-proofs-negative.sh`.

## Caveats and Trust Boundary

1. **VeriFast flags:**
   - `-skip_specless_fns`: skips functions without explicit VeriFast specifications (used to verify the 3 `default` impls in `default_impls` and the 3 specialized impls in `specialized_impls`, plus the crate-root glue).
   - `-ignore_unwind_paths`: panic/unwind paths (e.g., if `is_less` panics or checked arithmetic panics in debug builds) are not verified.
   - `-allow_assume`: permits the 4 strict-weak-order axioms in `sort_theory.rs` and the 1-line `assume_correct` stdlib wrappers listed below. `assume(false)` is forbidden and checked by `verify.sh`.
   - `-ignore_ref_creation` is **not** used. All shared-reference creations (`&*ptr`, `&tmp`, `&*v_b_swap_tmp`) are verified explicitly with VeriFast's reference-creation permissions (`precreate_ref` / `ref_initialized` / `ref_readonly_end_token`).

2. **Axioms in `sort_theory.rs` (4 total):**
   - `is_sw_order_implies_swo`: `is_sw_order::<T, F>(f)` implies `is_swo::<T>(sw_lt::<T, F>(f))`.
   - `swo_irrefl`: irreflexivity `!lt(x, x)`.
   - `swo_trans`: transitivity `lt(x, y) && lt(y, z) ==> lt(x, z)`.
   - `swo_neg_trans`: transitivity of incomparability `!lt(x, y) && !lt(y, z) ==> !lt(x, z)`.
   No other `assume(...)` exists in `sort_theory.rs` or `smallsort.rs` (only Rust's own `intrinsics::assume(len_div_2 != 0)` in `bidirectional_merge`, whose precondition `len_div_2 != 0` is *proved*!).

3. **`std_extra.rsspec` (57 lines):**
   - `core::array::IntoIter<T, N>` opaque type declaration.
   - `core::hint::select_unpredictable<T>` (instantiated only at raw pointer types `*const T` / `*mut T` in `smallsort.rs`).
   - `core::intrinsics::abort` (`ens false`) and `core::intrinsics::assume` (`req b == true`).
   - `core::mem::array__to_Array_<T, N>` (exact inverse of VeriFast's built-in `Array__to_array_`).
   - `core::slice::slice_len_range` and `core::slice::from_raw_parts` (shared-slice counterpart to VeriFast's built-in `from_raw_parts_mut`).

4. **`*__VeriFast_wrapper` functions (all inlined & verified by `refinement-checker`):**
   - **Fully verified by VeriFast (no `assume_correct`):** `extend_presorted_half__VeriFast_wrapper` (extracted only so the inner `Range<usize>` iterator is a top-level local rather than framed across the outer `[0, len_div_2]` loop).
   - **1-line `assume_correct` stdlib / closure / specialization wrappers:**
     - `call_is_less__VeriFast_wrapper`, `call_is_less_freeze__VeriFast_wrapper`: invokes `is_less(a, b)` on verified shared references and relates its result to `sw_lt` when `is_sw_order` holds.
     - `slice_as_mut_ptr__VeriFast_wrapper`, `slice_as_ptr__VeriFast_wrapper`, `slice_as_ptr_freeze__VeriFast_wrapper`, `ptr_from_ref__VeriFast_wrapper`: thin pointer extraction wrappers.
     - `const_ptr_wrapping_sub__VeriFast_wrapper`, `const_ptr_wrapping_add_1__VeriFast_wrapper`, `usize_is_multiple_of_2__VeriFast_wrapper`: stdlib primitives missing from VeriFast 26.10's `std/lib.rsspec`.
     - `add_16_checked__VeriFast_wrapper` (`x + 16`), `mul_48_usize__VeriFast_wrapper` (`x * 48`, `ens true`), `mul_32_usize__VeriFast_wrapper` (`x * 32`, `ens true`): models checked arithmetic on the non-unwinding path (and `mul_{32,48}` makes zero no-overflow assumption, covering both debug panic and release wrapping).
     - `into_iter_0_m__VeriFast_wrapper`, `next_2__VeriFast_wrapper`: 2-element `[0, m].into_iter()` and `Iterator::next`.
     - `maybe_uninit_uninit__VeriFast_wrapper`, `maybe_uninit_as_mut_ptr__VeriFast_wrapper`, `maybe_uninit_array48_as_mut_ptr_scratch__VeriFast_wrapper`, `forget_copy_on_drop__VeriFast_wrapper`, `forget_copy_on_drop_scratch__VeriFast_wrapper`: `MaybeUninit` / `mem::forget` bridges because VeriFast 26.10 keeps `MaybeUninit_own` abstract without intro/elim lemmas.
     - `call_unstable_freeze_small_sort_threshold__VeriFast_wrapper`, `call_unstable_freeze_small_sort__VeriFast_wrapper` (in `verified/specialized_impls` only): closed-world specialization dispatch bridge for `<T as UnstableSmallSortFreezeTypeImpl>` whose contract is identical to both independently verified impls (`default` in `default_impls` and `CopyMarker` in `specialized_impls`).

5. **`with-directives.patch` (4 lines):**
   - Two `/*@~mut@*/` directives on `ManuallyDrop` locals in `swap_if_less` and `insert_tail` (standard VeriFast directive informing `refinement-checker` that the local is address-taken).
   - Two lines at the end of `insert_tail` expanding the normal-path drop of `gap_guard: CopyOnDrop<T>` into `ptr::copy_nonoverlapping(gap_guard.src, gap_guard.dst, gap_guard.len); mem::forget(gap_guard);`. This is behaviorally identical on the non-unwinding path to `<CopyOnDrop<T> as Drop>::drop`, which is itself separately verified with a `safety_proof`.

6. **General VeriFast caveats:**
   - Verification targets `x86_64-unknown-linux-gnu (LP64)` under the pinned Rust nightly toolchain (`nightly-2026-09-25` bundled with VeriFast `26.10`).
   - Like all VeriFast proofs in this repository, soundness depends on VeriFast's symbolic execution engine, prelude, `std/lib.rsspec`, and `refinement-checker` (see [known VeriFast issues](https://github.com/verifast/verifast/issues?q=is%3Aissue+is%3Aopen+label%3Aunsoundness)).
