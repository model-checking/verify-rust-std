# VeriFast Proof of `core::slice::sort::shared::smallsort` (Challenge 8)

This directory contains a complete, unmodified stock VeriFast `26.10` formal verification of
`library/core/src/slice/sort/shared/smallsort.rs` for **Challenge 8: Contracts for SmallSort**
(tracking issue `#56`).

All proofs cover **generic element types `T`** (both sized non-ZST types and zero-sized types)
and **unbounded slice lengths** (subject to the explicit overflow preconditions `v.len() <= usize::MAX - 16`
and `size_of::<T>() <= usize::MAX / 48` on the `pub(crate)` helpers that compute `len + 16` or
`size_of::<T>() * 48`, documented below), establishing both:

1. **UB-freedom on non-unwinding paths (`lt_opt = none`)** for arbitrary safe comparators
   `F: FnMut(&T, &T) -> bool` (including non-transitive, stateful, or order-violating comparators,
   under `-ignore_unwind_paths` and the listed assumes).
2. **Full functional correctness on non-unwinding paths (`lt_opt = some(lt)`)** under any pure
   strict weak ordering `StrictWeakOrder::<T>(lt)` and abstract comparator purity hypothesis
   `IsPureComparator::<T, F>(f, lt)`: every sorting target outputs a slice `vs1` satisfying
   `sorted_by(lt, vs1) == true` and `is_perm(vs1, vs0) == true`.

## Verified Targets

Every required public and internal target in `smallsort.rs` is verified (with both overlapping
specialization impls checked across Pass 1 and Pass 2):

| Target | Pass | UB-Freedom | Functional Spec | `safety_proof` |
|---|---|---|---|---|
| `<T: FreezeMarker as StableSmallSortTypeImpl>::small_sort` + `small_sort_threshold` | Pass 1 | Yes | `sorted_by` + `is_perm` | Yes |
| `<T as StableSmallSortTypeImpl>::small_sort` (`default`) + `small_sort_threshold` | Pass 2 | Yes | `sorted_by` + `is_perm` | Yes (0 assumes) |
| `<T: FreezeMarker as UnstableSmallSortTypeImpl>::small_sort` + `small_sort_threshold` | Pass 1 | Yes | `sorted_by` + `is_perm` | Yes |
| `<T as UnstableSmallSortTypeImpl>::small_sort` (`default`) + `small_sort_threshold` | Pass 2 | Yes | `sorted_by` + `is_perm` | Yes (0 assumes) |
| `<T: FreezeMarker + CopyMarker as UnstableSmallSortFreezeTypeImpl>::small_sort` + `small_sort_threshold` | Pass 1 | Yes | `sorted_by` + `is_perm` | Yes |
| `<T: FreezeMarker as UnstableSmallSortFreezeTypeImpl>::small_sort` (`default`) + `small_sort_threshold` | Pass 2 | Yes | `sorted_by` + `is_perm` | Yes |
| `swap_if_less` | Pass 1 & 2 | Yes | `NetStep` + `is_perm` | `unsafe fn` |
| `insertion_sort_shift_left` | Pass 1 & 2 | Yes | `sorted_by` + `is_perm` | Yes (0 assumes in own `safety_proof`; uses `CopyOnDrop_scope_exit_dropped` via `insert_tail`) |
| `sort4_stable` | Pass 1 & 2 | Yes | `sorted_by` + `is_perm` | `unsafe fn` |
| `has_efficient_in_place_swap` | Pass 1 & 2 | Yes | `size_of::<T>() <= 8` | Yes (auto) |
| `sort8_stable` | Pass 1 & 2 | Yes | `sorted_by` + `is_perm` | `unsafe fn` |
| `sort9_optimal`, `sort13_optimal` | Pass 1 & 2 | Yes | `sorted_by` + `is_perm` | Yes |
| `insert_tail`, `merge_up`, `merge_down`, `bidirectional_merge` | Pass 1 & 2 | Yes | `sorted_by` + `is_perm` | `unsafe fn` |
| `small_sort_fallback`, `small_sort_general`, `small_sort_general_with_scratch`, `small_sort_network` | Pass 1 & 2 | Yes | `sorted_by` + `is_perm` | Yes |
| `CopyOnDrop::drop`, `panic_on_ord_violation` | Pass 1 & 2 | Yes | Restores `src` -> `dst` (0 assumes) | Trait / `!` |

## Proof Architecture

### 1. Pure Mathematical Library (`verified/lib.rs`, zero `assume` statements)
All pure mathematical lemmas are proved from first principles with zero `assume` statements:
- **Strict weak ordering (`StrictWeakOrder<T>`):** irreflexivity, transitivity, negative transitivity, asymmetry, and mixed `<`/`<=` transitivity (`swo_lt_le`, `swo_le_lt`).
- **Sorting & permutations:** `sorted_by`, `is_perm` (reflexive, symmetric, transitive, append-congruent, swap-preserving), and `foreach_perm` for transferring Rust ownership predicates across arbitrary permutations.
- **Knuth 0-1 Principle (`sort9_net_correct`, `sort13_net_correct`):** threshold projection `map_ge_thresh(lt, thr, xs)` commutes with every comparator wire `NetStep` (`net_step_commute`), reducing 9-element (25 wires) and 13-element (45 wires) sorting network correctness for arbitrary `T` to exhaustive boolean verification over `2^9 = 512` and `2^13 = 8,192` inputs via algebraic case splitting (`zero_one_9`, `zero_one_13`) without symbolic path explosion.
- **Opaque postcondition predicates:** `Selected`, `Sort4MidRel`, `IsLessRes`, `IsLessFreezeRes`, `NetStep`, `MergeUpRes`, `MergeDownRes`, `WrapAdd1Res`, `BimergeFwdInv`, `BimergeBwdInv`, `BimergeRevPtrs`, `BimergeCounts`, and `BimergeOddRel` keep disjunctions out of symbolic execution, verifying all 3,323 statements in Pass 1 and 3,313 statements in Pass 2 in ~67 seconds each.
- **Bidirectional merge convergence & ZST handling:** proves `l + lr <= len_div_2` and `r + rr <= rlen` under `StrictWeakOrder` (showing `panic_on_ord_violation()` is unreachable under a valid comparator), exact wrapping pointer arithmetic (`ptr_wrap_add1`/`ptr_wrap_sub1`), and zero-sized type uniqueness (`zst_eq`, `zst_array_all_eq_n`, `zst_two_arrays_all_eq`).

### 2. Two-Pass Specialization Verification & Refinement Checking
Rust's `#![feature(specialization)]` defines overlapping `default` and specialized impls for the
three `SmallSort*TypeImpl` traits. Because stock VeriFast `26.10` forbids duplicate method
prototypes across overlapping trait impls in a single pass, `verify.sh` checks:
- **Pass 1 (`verified/lib.rs`):** all helper functions, sorting networks, dispatchers, and the three specialized impls.
- **Pass 2 (`verified_default/lib.rs`):** all helper functions and the three `default` impls.
- **Three `refinement-checker` passes:** `original/lib.rs` -> `with-directives/lib.rs` (`--ignore-directives`), `with-directives/lib.rs` -> `verified/lib.rs`, and `with-directives/lib.rs` -> `verified_default/lib.rs`.
- **Client contract checks (`non_vacuity_client.rs`):** constructs and closes `StrictWeakOrder::<i32>(i32_lt)` from scratch with zero `assume` statements inside every `i32` client function (no `StrictWeakOrder` precondition anywhere in `non_vacuity_client.rs`), invokes `has_efficient_in_place_swap`, `insertion_sort_shift_left`, and `sort4_stable` under `lt_opt = none` and (parameterized only by the abstract `IsPureComparator` hypothesis) under `lt_opt = some(i32_lt)`, and verifies the concrete `i32` arithmetic bounds for the trait preconditions (`verify.sh` resolves items dynamically by name and asserts every non-empty check verifies `>= 1` statement).

## Audited Trust Boundary & Disclosures

We use **100% unmodified stock VeriFast `26.10`** with zero `assume(false)` statements anywhere in
our proof files. Every trusted boundary item is disclosed below:

1. **VeriFast CLI flags:** `-skip_specless_fns -ignore_unwind_paths -allow_assume` (matching existing
   `verifast-proofs/alloc/{raw_vec/mod.rs,collections/linked_list.rs}/verify.sh`).
   - `-ignore_unwind_paths`: panic/unwind paths are not verified for leak-freedom or drop-guard
     restoration during unwinding. `CopyOnDrop::drop` itself is 100% verified with zero `assume`
     statements.
2. **Scoped `assume(...)` statements (zero `assume(false)`):**
   - `CopyOnDrop_scope_exit_dropped(st)` (`assume(st == 1)`): bridges implicit scope-exit
     `core::ptr::drop_in_place` on `gap_guard` in `insert_tail`, because stock VeriFast `26.10`'s
     `std/lib.rsspec` does not propagate post-drop ghost state from our verified `CopyOnDrop::drop`
     body (which itself is verified with zero `assume` statements to transition `st` from `0` to `1`
     only after `ptr::copy_nonoverlapping`).
   - `safety_proof` overflow preconditions on `pub(crate)` / private helpers:
     - `assume(v.len() <= usize::MAX - 16)` on `small_sort_general_with_scratch`, `small_sort_general`,
       `StableSmallSortTypeImpl::small_sort` (specialized), `UnstableSmallSortTypeImpl::small_sort`
       (specialized), and `UnstableSmallSortFreezeTypeImpl::small_sort` (both impls).
     - `assume(std::mem::size_of::<T>() <= usize::MAX / 48)` on `UnstableSmallSortTypeImpl`
       (specialized) and `UnstableSmallSortFreezeTypeImpl` (both impls).
     - Note: these reflect genuine upstream arithmetic checks (`len + 16` for ZST slices with
       `len > usize::MAX - 16`, and `size_of::<T>() * 48` for types larger than `usize::MAX / 48`).
       In debug builds both panic cleanly rather than causing UB; in upstream `core::slice::sort`,
       these `pub(crate)` helpers are only called with `len <= 32` and non-ZST types. All truly
       unconditional functions (`pub fn insertion_sort_shift_left`, `small_sort_fallback`,
       `small_sort_network`, `sort9_optimal`, `sort13_optimal`, `default` `StableSmallSortTypeImpl`,
       `default` `UnstableSmallSortTypeImpl`, `has_efficient_in_place_swap`) have zero `assume` in
       their `safety_proof`.
3. **Audited 1-to-1 stdlib shims (`lib.rs` and `*__VeriFast_wrapper`, all inlined by `refinement-checker`):**
   - `lib.rs` (`intrinsics::abort_immediate`, `intrinsics::assume`, `slice::from_raw_parts`,
     `slice::from_raw_parts_mut`): thin wrappers matching Rust stdlib semantics and
     `prelude_core.rsspec`'s `strip_pointer_metadata` slice convention.
   - Pointer/primitive shims: `slice_as_mut_ptr`, `slice_as_ptr`, `slice_as_ptr_freeze` (witnesses
     `T: FreezeMarker`), `mut_ptr_read`, `select_unpredictable`, `usize_is_multiple_of_2`,
     `const_ptr_wrapping_add_1`, `const_ptr_wrapping_sub`, `maybe_uninit_uninit_{48,32}`,
     `maybe_uninit_as_mut_ptr_{48,32}`.
   - `mem_forget_CopyOnDrop__VeriFast_wrapper`: wraps `mem::forget(drop_guard)` and, when invoked
     from a safe `&mut [MaybeUninit<T>]` caller, supplies `<MaybeUninit<T>>.own(t, m)` (which is
     unconditionally true in Rust for every `MaybeUninit<T>` value, matching `close_Layout_own`
     in `std/lib.rsspec` that stock VeriFast `26.10` omits for `MaybeUninit`).
   - Comparator call shims (`call_is_less`, `call_is_less_freeze`, `call_is_less_with_guard`) and
     abstract `IsPureComparator::<T, F>(f, lt)` predicate: model `FnMut(&T, &T) -> bool` invocation
     under both `lt_opt = none` (arbitrary safe comparator) and `lt_opt = some(lt)` (pure strict
     weak ordering). Because stock VeriFast `26.10` provides no specification mechanism for what an
     arbitrary Rust `FnMut::call_mut` closure computes, `IsPureComparator` is an abstract predicate
     that callers cannot construct inside VeriFast; functional sorting guarantees under `lt_opt = some(lt)`
     are therefore conditional on this trusted comparator-purity hypothesis. Additionally,
     `call_is_less_freeze` takes read access (`array` / element fractions) rather than re-taking
     `own::<T>` predicates; all its callers (`bidirectional_merge`) independently maintain element
     ownership across the call.
   - `extend_both_halves__VeriFast_wrapper`: 4-line unverified (`assume_correct`) wrapper around
     `for offset in [0, len_div_2]` (since stock VeriFast `26.10` omits `core::array::IntoIter`).
     Its three offset calculations (`v_base.add(offset)`, `scratch_base.add(offset)`, and
     `len - len_div_2`) are trusted and manually audited, and it delegates each half's copying and
     `insert_tail` sorting to the 100%-verified (non-`assume_correct`)
     `extend_presorted_half__VeriFast_wrapper`.
   - `unstable_freeze_small_sort{,_threshold}__VeriFast_wrapper`: bridges trait dispatch
     `<T as UnstableSmallSortFreezeTypeImpl>::small_sort*` inside `impl<T: FreezeMarker> UnstableSmallSortTypeImpl`,
     since stock VeriFast `26.10` cannot attach specifications directly to trait method declarations
     in `.rs` files. Both concrete implementations of `UnstableSmallSortFreezeTypeImpl` (Pass 1
     specialized and Pass 2 `default`) are machine-verified against that exact same specification.
4. **Genuine upstream ZST caveat in `small_sort_network`:**
   For zero-sized types (`size_of::<T>() == 0`) with `18 <= len <= 32`, `v_base.add(len_div_2) == v_base`,
   so `if region.as_ptr() != v_base { break; }` does not terminate in `small_sort_network`
   (upstream `core::slice::sort::unstable` guards `size_of::<T>() == 0` before entering `smallsort`).
   Our proof establishes UB-freedom and partial correctness for all `T` including ZSTs.

## Running

From `verifast-proofs/core/slice/sort/shared/smallsort.rs`:
```bash
PATH="$(cd ../../../../.. && pwd):$PATH" bash verify.sh
```
Or from repository root:
```bash
bash verifast-proofs/check-verifast-proofs.sh
```
