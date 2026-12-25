# VeriFast Proof of `core::slice::sort::shared::smallsort` (Challenge 8)

This directory contains an unmodified stock VeriFast `26.10` formal verification of
`library/core/src/slice/sort/shared/smallsort.rs` for **Challenge 8: Contracts for SmallSort**
(tracking issue `#56`).

With the caveats documented in [Audited Trust Boundary & Disclosures](#audited-trust-boundary--disclosures)
and [Known VeriFast Caveats](#known-verifast-caveats) below, all proofs cover:
- **Generic non-zero-sized element types `T`** (`size_of::<T>() > 0`) non-vacuously across every
  required target, internal helper, and handwritten `safety_proof`.
- **Zero-sized types `T`** (`size_of::<T>() == 0`) non-vacuously across all function `req`/`ens`
  contracts (including both `StableSmallSortTypeImpl::small_sort` impls and
  `small_sort_general_with_scratch` via `MuScratch<T>`), **except** where stock VeriFast `26.10`
  issue [verifast#1045](https://github.com/verifast/verifast/issues/1045) makes symbolic states
  involving `MaybeUninit<T>` vacuous for ZSTs (specifically the handwritten `safety_proof` blocks of
  the three `&mut [MaybeUninit<T>]`-taking functions, and the body of `small_sort_general` starting
  at `verified/slice/sort/shared/smallsort.rs:1105` when creating `MaybeUninit<[T; 48]>` just before
  building its scratch slice, together with the two trait `small_sort` impls that dispatch to it).
- **Unbounded slice lengths** (subject to the explicit overflow preconditions
  `v.len() <= usize::MAX - 16` for ZSTs and `size_of::<T>() <= usize::MAX / 48` on the
  `pub(crate)` / private helpers and wrappers that compute `len + 16` or `size_of::<T>() * 48`,
  documented below).

The specifications establish both:

1. **UB-freedom on non-unwinding paths (`lt_opt = none`)** for arbitrary safe comparators
   `F: FnMut(&T, &T) -> bool` (including non-transitive, stateful, interior-mutating, or
   order-violating comparators, under `-ignore_unwind_paths` and the listed assumes).
2. **Functional sorting on non-unwinding paths (`lt_opt = some(lt)`)** under any pure strict weak
   ordering `StrictWeakOrder::<T>(lt)` and abstract comparator purity hypothesis
   `IsPureComparator::<T, F>(f, lt)`:
   - Every full-slice sorting target outputs a slice `vs1` satisfying `sorted_by(lt, vs1) == true`
     and `is_perm(vs1, vs0) == true`.
   - `sort9_optimal` and `sort13_optimal` guarantee that the first 9 or 13 elements are sorted
     (`sorted_by(lt, take(9, vs1)) == true` / `sorted_by(lt, take(13, vs1)) == true`) and that the
     whole slice is a permutation (`is_perm(vs1, vs0) == true`).
   - **Scope note on stability:** For `StableSmallSortTypeImpl::small_sort`, `sort4_stable`, and
     `sort8_stable`, our functional contracts prove sortedness (`sorted_by`) and multiset
     permutation (`is_perm`), **not** stability (relative-order preservation of equivalent keys).
     Challenge 8 (`0008-smallsort.md`) asks to show that the functions sort the slices without
     requiring a stability proof.

## Verified Targets

Every required public and internal target in `smallsort.rs` is verified (with both overlapping
specialization impls checked across Pass 1 and Pass 2, and every required target individually checked
for `>= 1` verified statement in `verify.sh`):

| Target | Pass | UB-Freedom | Functional Spec | `safety_proof` |
|---|---|---|---|---|
| `<T: FreezeMarker as StableSmallSortTypeImpl>::small_sort` + `small_sort_threshold` | Pass 1 | Yes | `sorted_by` + `is_perm` | Yes (ZST caveat: `verifast#1045`) |
| `<T as StableSmallSortTypeImpl>::small_sort` (`default`) + `small_sort_threshold` | Pass 2 | Yes | `sorted_by` + `is_perm` | Yes (0 assumes; ZST caveat: `verifast#1045`) |
| `<T: FreezeMarker as UnstableSmallSortTypeImpl>::small_sort` + `small_sort_threshold` | Pass 1 | Yes | `sorted_by` + `is_perm` | Yes (ZST caveat via `small_sort_general` when `!CopyMarker`: `verifast#1045`) |
| `<T as UnstableSmallSortTypeImpl>::small_sort` (`default`) + `small_sort_threshold` | Pass 2 | Yes | `sorted_by` + `is_perm` | Yes (0 assumes) |
| `<T: FreezeMarker + CopyMarker as UnstableSmallSortFreezeTypeImpl>::small_sort` + `small_sort_threshold` | Pass 1 | Yes | `sorted_by` + `is_perm` | Yes |
| `<T: FreezeMarker as UnstableSmallSortFreezeTypeImpl>::small_sort` (`default`) + `small_sort_threshold` | Pass 2 | Yes | `sorted_by` + `is_perm` | Yes (ZST caveat via `small_sort_general`: `verifast#1045`) |
| `swap_if_less` | Pass 1 & 2 | Yes | `NetStep` (implies `is_perm` via `net_step_perm_pred`) | `unsafe fn` |
| `insertion_sort_shift_left` | Pass 1 & 2 | Yes | `sorted_by` + `is_perm` | Yes (0 assumes in own `safety_proof`; calls `insert_tail`) |
| `sort4_stable` | Pass 1 & 2 | Yes | `sorted_by` + `is_perm` | `unsafe fn` |
| `has_efficient_in_place_swap` | Pass 1 & 2 | Yes | `size_of::<T>() <= 8` | Yes (auto) |
| `sort8_stable` | Pass 1 & 2 | Yes | `sorted_by` + `is_perm` | `unsafe fn` |
| `sort9_optimal`, `sort13_optimal` | Pass 1 & 2 | Yes | `sorted_by(lt, take(9/13, vs1))` + `is_perm(vs1, vs0)` | Yes (0 assumes) |
| `insert_tail`, `bidirectional_merge` | Pass 1 & 2 | Yes | `sorted_by` + `is_perm` | `unsafe fn` |
| `merge_up`, `merge_down` | Pass 1 & 2 | Yes | Single-step `MergeUpRes` / `MergeDownRes` + `IsLessFreezeRes` (requires/preserves `own::<T>`) | `unsafe fn` |
| `small_sort_fallback`, `small_sort_network` | Pass 1 & 2 | Yes | `sorted_by` + `is_perm` | Yes (0 assumes) |
| `small_sort_general` | Pass 1 & 2 | Yes | `sorted_by` + `is_perm` | Yes (ZST body caveat at `MaybeUninit` creation, line 1105: `verifast#1045`) |
| `small_sort_general_with_scratch` | Pass 1 & 2 | Yes | `sorted_by` + `is_perm` | Yes (ZST `safety_proof` caveat: `verifast#1045`) |
| `CopyOnDrop::drop` | Pass 1 & 2 | Yes | Restores `src` -> `dst` in `CopyOnDrop_state` (`st: 0 -> 1`, 0 assumes) | Trait (`Drop::drop`) |
| `panic_on_ord_violation` | Pass 1 & 2 | Yes | `ens false` (diverging `!`) | Diverging `!` |

## Proof Architecture

### 1. Pure Mathematical Library (`verified/lib.rs`, zero `assume` statements)
All pure mathematical lemmas are proved from first principles with zero `assume` statements, and
`verify.sh` asserts via `diff -u verified/lib.rs verified_default/lib.rs` that the two copies remain
byte-identical:
- **Strict weak ordering (`StrictWeakOrder<T>`):** irreflexivity, transitivity, negative transitivity, asymmetry, and mixed `<`/`<=` transitivity (`swo_lt_le`, `swo_le_lt`).
- **Sorting & permutations:** `sorted_by`, `is_perm` (reflexive, symmetric, transitive, append-congruent, swap-preserving), and `foreach_perm` for transferring Rust ownership predicates across arbitrary permutations.
- **Knuth 0-1 Principle (`sort9_net_correct`, `sort13_net_correct`):** threshold projection `map_ge_thresh(lt, thr, xs)` commutes with every comparator wire `NetStep` (`net_step_commute`), reducing 9-element (25 wires) and 13-element (45 wires) sorting network correctness for arbitrary `T` to empty-body SMT-discharged boolean tautology lemmas (`sort9_bool_taut`, `sort13_bool_taut`) without symbolic path explosion.
- **Opaque postcondition predicates:** `Selected`, `Sort4MidRel`, `IsLessRes`, `IsLessFreezeRes`, `NetStep`, `MergeUpRes`, `MergeDownRes`, `WrapAdd1Res`, `BimergeFwdInv`, `BimergeBwdInv`, `BimergeRevPtrs`, `BimergeCounts`, and `BimergeOddRel` keep disjunctions out of symbolic execution, verifying all 3,508 statements in Pass 1 and 3,491 statements in Pass 2.
- **Bidirectional merge convergence & ZST handling:** proves `l + lr <= len_div_2` and `r + rr <= rlen` under `StrictWeakOrder` (showing `panic_on_ord_violation()` is unreachable under a valid comparator), exact wrapping pointer arithmetic (`ptr_wrap_add1`/`ptr_wrap_sub1`), and zero-sized type array/value normalization (`zst_eq`, `zst_val`, `zst_norm`, `zst_mint`, `zst_mint_`, `zst_drop`, `zst_drop_`, `zst_offset_ok`, `zst_array_all_eq_n`, `zst_two_arrays_all_eq`).

### 2. Two-Pass Specialization Verification, Per-Target Enforcement & Refinement Checking
Rust's `#![feature(specialization)]` defines overlapping `default` and specialized impls for the
three `SmallSort*TypeImpl` traits. Because stock VeriFast `26.10` forbids duplicate method
prototypes across overlapping trait impls in a single pass, `verify.sh` checks:
- **Library lockstep check:** `diff -u verified/lib.rs verified_default/lib.rs` fails if the two library copies diverge.
- **Pass 1 (`verified/lib.rs`):** all helper functions, sorting networks, dispatchers, and the three specialized impls (without `-allow_dead_code`; one inline `//~allow_dead_code` marks the `panic_on_ord_violation()` branch in `bidirectional_merge`, which is unreachable under `lt_opt = some(lt)` and reachable under `lt_opt = none`).
- **Pass 2 (`verified_default/lib.rs`):** all helper functions and the three `default` impls (without `-allow_dead_code`; same single inline `//~allow_dead_code`).
- **Trust-boundary, structural-pin & per-target enforcement:** `verify.sh` runs `check_pins.py` (a comment- and string-aware Rust/VeriFast scanner that rejects `#[cfg(...)]` and duplicate definitions) to enforce exact SHA-256 pins on `unsafe fn insert_tail` (verified byte-identical to `library/`), all 24 `assume_correct` items (4 `lib.rs` shims matching `original/lib.rs` and 20 `*__VeriFast_wrapper` helpers inlined by `refinement-checker`), and `extend_both_halves_steps__VeriFast_wrapper` (confirming zero `assume_correct` / zero `assume(...)` and byte-identical `req`/`ens` contract parity with `extend_both_halves__VeriFast_wrapper`), together with an exact per-match `\bassume\s*\(` multiset allowlist (`13`/`9` VeriFast assumes, zero `assume(false)`). `verify.sh` also individually focuses all 16 required Challenge 8 target/threshold items plus `extend_both_halves_steps__VeriFast_wrapper` across Pass 1 and Pass 2 (18 focused checks) and all 10 client checks (`>= 1` verified statement each), so deleting a target spec or marking a required target `assume_correct` fails CI.
- **Three `refinement-checker` passes:** `original/lib.rs` -> `with-directives/lib.rs` (`--ignore-directives`), `with-directives/lib.rs` -> `verified/lib.rs`, and `with-directives/lib.rs` -> `verified_default/lib.rs`.
- **Client contract checks (`non_vacuity_client.rs`):** constructs and closes `StrictWeakOrder::<i32>(i32_lt)` from scratch with zero `assume` statements inside every ordering-dependent `i32` client function (`client_prove_i32_lt_is_strict_weak_order`, `client_insertion_sort_shift_left_i32`, `client_sort4_stable_i32`, and `client_trait_preconditions_non_vacuous`; `client_has_efficient_in_place_swap` tests the size heuristic and uses no ordering), invokes `has_efficient_in_place_swap`, `insertion_sort_shift_left`, and `sort4_stable` under `lt_opt = none` and (parameterized only by the abstract `IsPureComparator` hypothesis) under `lt_opt = some(i32_lt)`, and verifies the concrete `i32` arithmetic bounds for the trait preconditions (`verify.sh` resolves items dynamically anchored at column 1 and asserts every non-empty check verifies `>= 1` statement).

## Audited Trust Boundary & Disclosures

We use **100% unmodified stock VeriFast `26.10`** with zero `assume(false)` statements anywhere in
our proof files. Every trusted boundary item is disclosed below:

1. **VeriFast CLI flags:** `-skip_specless_fns -ignore_unwind_paths -allow_assume` (matching existing
   `verifast-proofs/alloc/{raw_vec/mod.rs,collections/linked_list.rs}/verify.sh`).
   - `-ignore_unwind_paths`: panic/unwind paths are not verified at all (neither memory safety when
     a comparator panics nor leak-freedom / drop-guard restoration during unwinding; note that
     several `SAFETY` comments in upstream `smallsort.rs` describe panic-unwind behavior, and an
     inconsistent comparator can trigger `panic_on_ord_violation`, so panic-path safety is outside
     what `-ignore_unwind_paths` establishes, matching accepted VeriFast proofs for Challenges 5
     and 19). VeriFast documents this flag as sound only when compiling with `-C panic=abort`.
     `CopyOnDrop::drop` itself is 100% verified with zero `assume` statements, and its postcondition
     explicitly proves `[_]ghost_cell::<i32>(cell1, 1)` (requiring the copy to restore `dst`).
2. **Scoped `assume(...)` statements (zero `assume(false)`):**
   - Inline `assume(st == 1)` at the single post-drop site in `insert_tail`: bridges implicit
     scope-exit `core::ptr::drop_in_place` on `gap_guard`, because stock VeriFast `26.10`'s
     `std/lib.rsspec` does not propagate post-drop ghost state from our verified `CopyOnDrop::drop`
     body (which itself is verified with zero `assume` statements to transition `cell_id` from `0`
     to `1` only after `ptr::copy_nonoverlapping`). Note that 4 of the 7 required UB targets
     (`StableSmallSortTypeImpl::small_sort`, `UnstableSmallSortTypeImpl::small_sort`,
     `UnstableSmallSortFreezeTypeImpl::small_sort`, and `insertion_sort_shift_left`) and all 3
     functional sorting targets call `insert_tail`, so their proofs depend on this `assume(st == 1)`
     bridge. Without a pin, VeriFast alone would accept a forgotten guard (`mem::forget(gap_guard);`)
     because `mem::forget` and `drop_in_place` share the same `<CopyOnDrop<T>>.own` precondition in
     `std/lib.rsspec`. To reject a skipped drop guard while keeping zero edits to `library/`,
     `verify.sh` runs `check_pins.py`, which checks the exact SHA-256 digest of `unsafe fn insert_tail`
     in `original/` (byte-identical to `library/` and refinement-checked against `with-directives/`,
     `verified/`, and `verified_default/`). This SHA-256 pin enforces exact source text (confirming
     `gap_guard` is never forgotten or moved out before scope exit) rather than machine-proving drop
     execution inside VeriFast.
   - `safety_proof` overflow preconditions on `pub(crate)` / private helpers and wrappers:
     - `if std::mem::size_of::<T>() == 0 { assume(v.len() <= usize::MAX - 16); }` (zero `assume`
       for all non-ZST `T`, where `v.len() * size_of::<T>() <= isize::MAX` implies
       `v.len() <= usize::MAX - 16` via `mul_mono_l`) on `small_sort_general_with_scratch`,
       `small_sort_general`, `StableSmallSortTypeImpl::small_sort` (specialized),
       `UnstableSmallSortTypeImpl::small_sort` (specialized),
       `UnstableSmallSortFreezeTypeImpl::small_sort` (both impls), and
       `unstable_freeze_small_sort__VeriFast_wrapper`.
     - `assume(std::mem::size_of::<T>() <= usize::MAX / 48)` on `UnstableSmallSortTypeImpl`
       (specialized `small_sort` and `small_sort_threshold`), `UnstableSmallSortFreezeTypeImpl`
       (both impls' `small_sort` and `small_sort_threshold`), and
       `unstable_freeze_small_sort{,_threshold}__VeriFast_wrapper`.
     - Note on upstream overflow behavior: these reflect genuine arithmetic expressions in
       unmodified upstream `smallsort.rs` (`len + 16` for ZST slices with `len > usize::MAX - 16`,
       and `size_of::<T>() * 48` for types larger than `usize::MAX / 48`). In debug builds both
       panic cleanly rather than causing UB. In release builds (wrapping arithmetic): for
       `size_of::<T>() > usize::MAX / 48`, `size_of::<T>() * 48` wraps and can make
       `small_sort_threshold()` return `32` instead of `16` (while `small_sort_general`'s `[T; 48]`
       cannot be monomorphized because Rust forbids types whose size exceeds `isize::MAX`); for
       ZSTs with `len > usize::MAX - 16`, `len + 16` wraps past the `scratch.len() < len + 16`
       check. In upstream `core::slice::sort`, these `pub(crate)` helpers are only called with
       `len <= 32` and non-ZST types. All truly unconditional functions
       (`pub fn insertion_sort_shift_left`, `small_sort_fallback`, `small_sort_network`,
       `sort9_optimal`, `sort13_optimal`, `default` `StableSmallSortTypeImpl`, `default`
       `UnstableSmallSortTypeImpl`, `has_efficient_in_place_swap`) have zero `assume` in their
       `safety_proof`.
3. **Audited `assume_correct` items (24 total: 4 `lib.rs` shims matching `original/lib.rs` and 20 `*__VeriFast_wrapper` helpers inlined verbatim by `refinement-checker`, all SHA-256 pinned by `check_pins.py`):**
   - `lib.rs` (`intrinsics::abort_immediate`, `intrinsics::assume`, `slice::from_raw_parts`,
     `slice::from_raw_parts_mut`): thin wrappers matching Rust stdlib semantics and
     `prelude_core.rsspec`'s `strip_pointer_metadata` slice convention.
   - Pointer/primitive shims: `slice_as_mut_ptr`, `slice_as_mut_ptr_mu` (transparent
     `&mut [MaybeUninit<T>]::as_mut_ptr()` whose postcondition states layout bounds directly in
     terms of `T` to avoid `verifast#1045`), `slice_as_ptr`, `slice_as_ptr_freeze` (witnesses
     `T: FreezeMarker`), `mut_ptr_read`, `select_unpredictable<T: Copy>` (constrained to `T: Copy`
     so the unselected value has no drop glue), `usize_is_multiple_of_2`,
     `const_ptr_wrapping_add_1`, `const_ptr_wrapping_sub`, `maybe_uninit_uninit_{48,32}`,
     `maybe_uninit_as_mut_ptr_{48,32}`.
   - `mem_forget_CopyOnDrop__VeriFast_wrapper`: wraps `mem::forget(drop_guard)` (stock
     `std/lib.rsspec` includes `mem::forget`, but requires `<CopyOnDrop<T>>.own`, whereas
     `drop_guard` in `small_sort_general_with_scratch` is never dropped) and, when invoked from a
     safe `&mut [MaybeUninit<T>]` caller with `size_of::<T>() != 0`, supplies
     `<MaybeUninit<T>>.own(t, m)` (which is unconditionally true in Rust for every `MaybeUninit<T>`
     value, matching `close_Layout_own` in `std/lib.rsspec` that stock VeriFast `26.10` omits for
     `MaybeUninit`).
   - Comparator call shims (`call_is_less`, `call_is_less_freeze`, `call_is_less_with_guard`) and
     abstract `IsPureComparator::<T, F>(f, lt)` predicate: model `FnMut(&T, &T) -> bool` invocation
     under both `lt_opt = none` (arbitrary safe comparator, allowing interior mutation via
     `call_is_less` / `call_is_less_with_guard`; needed even for `none` because stock VeriFast
     `26.10` does not reduce the generic `FnMut::Output` associated type to `bool` at direct
     `call_mut` sites) and `lt_opt = some(lt)` (pure strict weak ordering). Because stock VeriFast `26.10` provides no specification mechanism for what an
     arbitrary Rust `FnMut::call_mut` closure computes, `IsPureComparator` is an abstract predicate
     that callers cannot construct inside VeriFast; functional sorting guarantees under
     `lt_opt = some(lt)` are therefore conditional on this trusted comparator-purity hypothesis
     (which also assumes `f` performs no interior mutation of its `&T` arguments and does not
     unwind). `call_is_less_freeze` (whose direct callers are `merge_up` and `merge_down`, invoked
     from `bidirectional_merge`) directly requires `[_]IsFreeze::<T>()` (dummy fraction) and
     requires/preserves element ownership `own::<T>` on both compared elements.
   - `extend_both_halves__VeriFast_wrapper`: 1-line unverified (`assume_correct`) bridge strictly
     for Rust's `for offset in [offset0, offset1]` array-iterator desugaring
     (`core::array::IntoIter<usize, 2>`, omitted from stock VeriFast `26.10`'s `std/lib.rsspec`).
     The concrete loop offsets (`offset0 = 0`, `offset1 = len_div_2`) are passed from
     `small_sort_general_with_scratch` and checked by VeriFast against `offset0 == 0 &*& offset1 == len_div_2`;
     mutating `[0, len_div_2]` to `[0, 0]` fails verification directly. The two-step sequential
     execution (`offset0` followed by `offset1`, joining both sorted halves into `scratch_base[..len]`)
     is machine-verified with zero `assume_correct` and zero `assume(...)` inside
     `extend_both_halves_steps__VeriFast_wrapper`, and every per-half offset, length calculation
     (`v_base.add(offset)`, `scratch_base.add(offset)`,
     `if offset == 0 { len_div_2 } else { len - len_div_2 }`), copying, and `insert_tail` call is
     machine-verified inside `extend_presorted_half__VeriFast_wrapper` (delegating element insertion
     to `insert_tail`, which is subject to the `assume(st == 1)` plus SHA-256 pin disclosed above).
     `check_pins.py` enforces byte-identical `req`/`ens` contracts between
     `extend_both_halves_steps__VeriFast_wrapper` and `extend_both_halves__VeriFast_wrapper`, and
     pins both items plus the exact 1-line bridge body via SHA-256.
   - `unstable_freeze_small_sort{,_threshold}__VeriFast_wrapper`: bridges trait dispatch
     `<T as UnstableSmallSortFreezeTypeImpl>::small_sort*` inside
     `impl<T: FreezeMarker> UnstableSmallSortTypeImpl`, since stock VeriFast `26.10` cannot attach
     specifications directly to safe trait method declarations in `.rs` files. Both concrete
     implementations of `UnstableSmallSortFreezeTypeImpl` (Pass 1 specialized and Pass 2 `default`)
     are machine-verified against that exact same specification.
   - **`~mut` directives (`with-directives/slice/sort/shared/smallsort.rs:408, :550`):** Two
     VeriFast `~mut` mutability directives are used in `with-directives/` (disclosed per open
     upstream VeriFast issue [verifast#837](https://github.com/verifast/verifast/issues/837), as
     VeriFast does not currently check the soundness of `~mut` directives automatically).
4. **Genuine upstream ZST caveat in `small_sort_network`:**
   For zero-sized types (`size_of::<T>() == 0`) with `18 <= len <= 32`, `v_base.add(len_div_2) == v_base`,
   so `if region.as_ptr() != v_base { break; }` does not terminate in `small_sort_network`
   (upstream `core::slice::sort::unstable` guards `size_of::<T>() == 0` before entering `smallsort`).
   Our proof establishes UB-freedom and partial correctness of `small_sort_network` for all `T`
   including ZSTs.

## Known VeriFast Caveats

As with other accepted VeriFast proofs in this repository (see `alloc/raw_vec/mod.rs/README.md` and
`alloc/collections/linked_list.rs/README.md`), the verification result is subject to the following
tool-level caveats of unmodified stock VeriFast `26.10`:

1. **`MaybeUninit<T>` with zero-sized types ([verifast#1045](https://github.com/verifast/verifast/issues/1045)):**
   Stock VeriFast `26.10` assumes every struct type (including `core::mem::MaybeUninit<T>`) has
   nonzero size. Combined with `std/lib.rsspec`'s `size_of_MaybeUninit` axiom
   (`size_of::<MaybeUninit<T>>() == size_of::<T>()`), any symbolic state mentioning
   `array::<MaybeUninit<T>>` or `size_of::<MaybeUninit<T>>()` entails `size_of::<T>() > 0`.
   - Using `MuScratch<T>` and `slice_as_mut_ptr_mu__VeriFast_wrapper`, the main `req`/`ens`
     contracts of both `StableSmallSortTypeImpl::small_sort` impls and
     `small_sort_general_with_scratch` avoid mentioning `MaybeUninit<T>` when `size_of::<T>() == 0`
     and are genuinely non-vacuous for ZSTs.
   - However, until `verifast#1045` is fixed upstream, (a) the handwritten `safety_proof`
     obligations of the three `&mut [MaybeUninit<T>]`-taking functions
     (`StableSmallSortTypeImpl::small_sort` in Pass 1 & Pass 2, and
     `small_sort_general_with_scratch`), and (b) the body of `small_sort_general` starting at
     `verified/slice/sort/shared/smallsort.rs:1105` (when instantiating `MaybeUninit<[T; 48]>` just
     before constructing `scratch: &mut [MaybeUninit<T>]` via `slice::from_raw_parts_mut`, which is
     also reached by `<T: FreezeMarker as UnstableSmallSortFreezeTypeImpl>::small_sort` `default`
     and non-`CopyMarker` `<T: FreezeMarker as UnstableSmallSortTypeImpl>::small_sort`), remain
     vacuous for `size_of::<T>() == 0`. All proofs are completely non-vacuous for every
     non-zero-sized `T`, and upstream `core::slice::sort` never enters `smallsort` for ZSTs.
2. **Target architecture and `rustc` configuration:**
   Because VeriFast uses the `rustc` frontend for a specific target and configuration options (such
   as `debug_assertions`), verification results hold for the targeted architecture reported by
   VeriFast (e.g., `x86_64-unknown-linux-gnu (LP64)`).
3. **Known and unknown VeriFast unsoundnesses:**
   VeriFast tracks [known unsoundnesses](https://github.com/verifast/verifast/issues?q=is%3Aissue+is%3Aopen+label%3Aunsoundness),
   including incomplete checking of Rust's pointer aliasing rules and custom type-interpretation
   variance rules (`verifast#610`). Unlike foundational tools such as RefinedRust, VeriFast's
   symbolic execution engine, prelude, and `std/lib.rsspec` specifications are not themselves
   machine-checked.

## Running

From `verifast-proofs/core/slice/sort/shared/smallsort.rs`:
```bash
PATH="$(cd ../../../../.. && pwd):$PATH" bash verify.sh
```
Or from repository root (positive proofs and negative mutant suite):
```bash
bash verifast-proofs/check-verifast-proofs.sh
bash verifast-proofs/check-verifast-proofs-negative.sh
```

## Refreshing SHA-256 Pins After Upstream Changes

If an upstream change to `library/core/src/slice/sort/shared/smallsort.rs` modifies `insert_tail`
(or if a reviewed proof update changes any pinned `assume_correct` item or
`extend_both_halves_steps__VeriFast_wrapper`):
1. Run `cd verifast-proofs && bash patch-verifast-proofs.sh` (or `bash update.sh` in this directory)
   to merge the upstream change into `original/`, `with-directives/`, `verified/`, and
   `verified_default/`.
2. Review the diff of `unsafe fn insert_tail` (confirming `gap_guard` is never forgotten, moved out,
   or wrapped in `ManuallyDrop` before scope exit) and any modified trusted wrapper or shim.
3. Update the corresponding SHA-256 constant(s) in `check_pins.py` (`EXPECTED_INSERT_TAIL_SHA256`,
   `EXPECTED_LIB_ASSUME_CORRECT_SHAS`, `EXPECTED_SMALLSORT_ASSUME_CORRECT_SHAS`,
   `EXPECTED_EXTEND_BOTH_HALVES_STEPS_SHA256`, or `EXPECTED_EXTEND_BOTH_HALVES_BODY_SHA256`).
4. Re-run both `verify.sh` and `../smallsort.rs-negative/verify.sh` to confirm all positive checks,
   pins, and negative mutant/tamper tests pass.
