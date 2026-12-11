# Trusted Computing Base (TCB) Audit for Challenge 16 (`core::iter::adapters`)

This document provides a 1-to-1 audit of every tool patch, external specification, and bodyless lemma in the Challenge 16 verification package.

## 1. Zero-Cheat Checklist

- **Zero `library/` runtime edits:** All 13 files in `original/iter/adapters/` (`array_chunks.rs`, `cloned.rs`, `copied.rs`, `enumerate.rs`, `filter.rs`, `filter_map.rs`, `fuse.rs`, `map.rs`, `map_windows.rs`, `skip.rs`, `step_by.rs`, `take.rs`, `zip.rs`) are byte-identical (`diff` = 0 lines) to `library/core/src/iter/adapters/`.
- **Zero VeriFast built-in stdlib patches:** `bin/rust/prelude.rsspec`, `bin/rust/prelude_core.rsspec`, `bin/rust/aliasing.rsspec`, `bin/rust/rust_belt/*`, and `bin/rust/std/lib.rsspec` from pinned official VeriFast `26.10` (`f76012fb518703b1d98e243ac4f487f16877cfcb`) are 100% unmodified (0 lines patched). All crate-local external specifications live in `verified/std_extra.rsspec` and are loaded via `-extern_spec std=verified/std_extra.rsspec`.
- **Zero `assume(...)`, zero `assume_correct`, zero `#[verifast::trusted]`, zero `__VeriFast_wrapper`, zero `ignore_ref_creation`, zero `-allow_assume`, zero `-allow_dead_code`:** VeriFast runs under both `-C debug-assertions=on` and `-C debug-assertions=off`.
- **Zero custom `refinement-checker` inliners or relaxations:** `02-refinement-checker-upstream-fixes.patch` contains only +53 / -7 lines (+1 line soundness hardening in `main.ml`, +44 / -7 in `refinement_checker.ml`, +8 in `stringifier.ml`) implementing upstream VeriFast fixes (`#1062`, `#1076`, `#1083`, `#1087`), strict `TypeOutlives` checking (0 ignored clauses), and tuple reflexivity in `values_equal`.
- **Zero bodyless lemmas inside `verified/**/*.rs`:** Every ghost lemma inside `verified/lib.rs` and all 13 `verified/iter/adapters/*.rs` files has a complete, machine-checked proof body.

---

## 2. 1-to-1 Audit of `02-refinement-checker-upstream-fixes.patch` (+53 / -7 lines, 193 diff lines)

Stock VeriFast `26.10` `refinement-checker` cannot run even on `original/lib.rs` against `original/lib.rs` (byte-identical files) because `core::iter::adapters` uses const generic parameters `const N: usize` (`ArrayChunks`, `Buffer`, `SpecNextChunk`, `Filter::next_chunk_dropless`, `FilterMap::next_chunk`), associated types (`<I as Iterator>::Item`, hitting `TODO: Alias`), `&raw const` (`filter.rs`, hitting `RawPtr: not yet supported`), `TypeOutlives` bounds (`T: 'a` in `Cloned`/`Copied`), and checked/unchecked arithmetic binops (`AddWithOverflow`, `AddUnchecked`).

Every single hunk in `02-refinement-checker-upstream-fixes.patch` is listed below:

| File | Hunk / Change | Lines | Upstream Status / Soundness Justification |
|---|---|---|---|
| `src/refinement_checker/main.ml` | Closure own-snippet check in `bodies_are_identical` | +1/-0 | **Soundness hardening (upstream PR `verifast/verifast#1083`, strictly stronger than stock):** Stock `main.ml` checked closures by looking up `closure_parent_def_path` without `__1` disambiguation, causing closures inside `#![feature(specialization)]` impls (such as `ArrayChunks::SpecFold::fold__1::{closure#0}`) to compare against the unmodified default impl and skip refinement checking. Checking the closure's own source snippet ensures modified closures are always refinement-checked (verified by negative mutant `R02_closure_body_tamper`). |
| `src/refinement_checker/refinement_checker.ml` | `BranchConstExpr` + `decode_const_expr (Branch _)` | +3/-2 | Upstream PR `verifast/verifast#1076`. Decodes structured const valtrees (arrays/ADTs/tuples) element-wise for exact structural equality. |
| `src/refinement_checker/refinement_checker.ml` | `Alias` type variant + `decode_ty (Alias _)` | +3/-1 | Upstream PR `verifast/verifast#1062`. Replaces `failwith "TODO: Alias"` for `<I as Iterator>::Item`; compares `def_id` and decoded `args` for exact equality. |
| `src/refinement_checker/refinement_checker.ml` | `TyConstTerm` + `eval_mir_const (Ty _)` | +6/-1 | Upstream PR `verifast/verifast#1076`. Decodes const generic operands (`N`) through `genv` so both bodies must use the identical const generic parameter (verified by mutant `R05_const_generic_branch_tamper`). |
| `src/refinement_checker/refinement_checker.ml` | `Constant` operand decoding in `process_commands` | +1/-1 | Replaces `fallback "Constants"` with `eval_mir_const` so constant operands (such as `N` and string literals in `debug_assert!`) are compared symbolically (verified by mutant `R06_debug_assert_msg_tamper`). |
| `src/refinement_checker/refinement_checker.ml` | `Tuple` structural recursion in `values_equal` | +2/-0 | Upstream PR `verifast/verifast#1083`. Restores reflexivity on `Tuple` terms containing `Address` elements (needed for `FnMut::call_mut` calls passing `(&local,)` tuple arguments). |
| `src/refinement_checker/refinement_checker.ml` | `ConstArgHasType` and `TypeOutlives` strict clause checking | +17/-1 | Upstream PRs `verifast/verifast#1076` and `#1083`. Strict `TypeOutlives` (`T: 'a`) equality checking on decoded type and lifetime. Keeps `if clauses0 <> [] \|\| clauses1 <> [] then failwith "Clause kind not supported"` strictly intact with zero ignored clauses (verified by mutant `R04_type_outlives_clause_tamper`). |
| `src/refinement_checker/refinement_checker.ml` | Bind `"Self"` for `is_trait_fn` | +2/-1 | Upstream PR `verifast/verifast#1083`. Required for checking default trait methods (`Iterator`, `DoubleEndedIterator`, `ExactSizeIterator`, `TrustedRandomAccessNoCoerce`) whose signatures reference `Self`. |
| `src/refinement_checker/refinement_checker.ml` | `RawPtr` rvalue checking (`&raw const`/`&raw mut`) | +8/-1 | Upstream Issue `#1040` / PR `#1062`. Checks mutability equality and `check_place_refines_place` identically to `Rvalue::Ref`. |
| `src/refinement_checker/stringifier.ml` | `AddUnchecked..ShrUnchecked` and `AddWithOverflow..MulWithOverflow` | +8/-0 | Upstream PR `verifast/verifast#1087`. Diagnostic stringifier for unchecked and overflow-checking binary operators added to `vf_mir.capnp`. |

---

## 3. 1-to-1 Audit of `01-verifast-frontend-and-core.patch` (+2,112 / -293 lines, 3,509 diff lines)

All changes target pinned VeriFast `26.10` (`f76012fb518703b1d98e243ac4f487f16877cfcb`) with zero regressions on existing `verify-rust-std` VeriFast proofs (`alloc/collections/linked_list.rs`: 1,543 statements + `refinement-checker`; `alloc/raw_vec/mod.rs`: 1,690 statements + dual `refinement-checker`) and `tests/rust/purely_unsafe/arrays.rs` (112 statements). Changes fall into 6 upstream-PR-ready components:

### 3.1 Const Generics, `[T; N]` Arrays, and Rust ZST Struct Soundness (`verifast1.ml`, `verifast.ml`, `assertions.ml`, `vf_mir_translator.ml`)
- **Upstream PRs submitted:** `verifast/verifast#1084` (ZST/opaque struct `0 <= sizeof(S)` soundness fix), `verifast/verifast#1086` (nested struct/array `points_to` auto-open/close).
- `src/verifast1.ml`: `sizeof([T; N]) == N * sizeof(T)` and `alignof([T; N]) == alignof(T)` axioms for `array_typeid(t, n)`; conservative Rust ZST struct size check (`rust_type_definitely_non_zst`: emits `0 <= sizeof(S)` for ZST/generic/opaque structs such as `MaybeUninit<T>`, `PhantomData<T>`, and `StdIterAdapter` instead of C's unsound `0 < sizeof(S)`, while preserving `0 < sizeof(S)` for structs with definitely non-ZST fields such as `linked_list::Node<T>` via `Option<NonNull<_>>`); generic predicate constructor type-parameter instantiation (`ts0`); `type_pred_def` support for pure fixpoint type predicates (`<I>.iter_upper_bound`, `<I>.trusted_len_rem_fn`).
- `src/verifast.ml`: `infer_predctor_lifetime_targs`; `let_lft` scoped lifetime declarations preserving enclosing stack-slot memory chunks and `*_typeid` across block exit while keeping the lifetime type parameter scoped; `current_stmt_env` lookup in `inferred_type_typeids` so `let_lft` lifetimes resolve on MIR struct temporaries.
- `src/assertions.ml`: Symmetric nested `StructType` / `StaticArrayType` / `UnionType` handling in `autoclose_struct_points_to[_]_chunk_rule` and `get_auto_open_generic_points_to[_]_chunk_rule`.
- `src/rust_frontend/vf_mir_translator/vf_mir_translator.ml`: Const generic `[T; N]` translation (`int_of_const(typeid(N))`), `const_param_value_types` range assumptions (`0 <= N <= usize::MAX`), array repeat `[const { ... }; N]` via `std::mem::verifast::array_repeat`, `<[T; N]>.own`/`.share`/`.full_borrow_content` delegation to `Array_*`.

### 3.2 Associated-Type Normalization (`vf_mir.capnp`, `vf_mir_exporter/src/lib.rs`, `ast.ml`, `ast_aux.ml`, `ocaml_expr_of_ast.ml`, `vf_mir_translator.ml`, `verifast1.ml`)
- **Upstream PR submitted:** `verifast/verifast#1088`.
- Exports concrete associated types directly from `rustc`'s typechecker (`TraitImplItem.assocTy`) for `Struct` and `Ref` trait impls (zero trusted axioms).
- `vf_mir_translator.ml` emits `TypeProjDef` declarations; `verifast1.ml` normalizes `ProjectionType` in `check_pure_type` and `instantiate_type` and registers Z3 `typeid_of_type_projection` equalities (required for `<Take<Rev<&'rem mut I>> as Iterator>::Item == <I as Iterator>::Item` in `ArrayChunks::next_back_remainder`).

### 3.3 Rust MIR Exporter & Translator Completeness (`vf_mir.capnp`, `vf_mir_exporter`, `rust_parser.ml`, `vf_mir_translator.ml`, `verify_expr.ml`)
- **Upstream PRs submitted:** `verifast/verifast#1085` (`-extern_spec` `std/lib.rsspec` header deps), `verifast/verifast#1086` (generic `produce_fn_ptr_chunk`), `verifast/verifast#1087` (`AddWithOverflow`/`SubWithOverflow`/`MulWithOverflow`).
- `vf_mir.capnp` (+23) and `vf_mir_exporter/src/lib.rs` (+246/-47): Export `TypeOutlives` clauses, `ConstArgHasType` clauses, `Trait.isPublic`, `TraitImplItem.assocTy`, `BinOp::{AddUnchecked..ShrUnchecked, AddWithOverflow..MulWithOverflow}`, `AggregateKind::RawPtr`, `offset_of!` const evaluation (`Option::Some.0`), `const { ... }` inline const blocks, and closure body ghost annotations.
- `src/rust_frontend/vf_mir_exporter/src/preprocessor.rs` (+2/-1) and `rust_parser.ml` (+5/-4): Support `let_lft` and `SliceTypeExpr` in `impl` headers.
- `src/verify_expr.ml` (+48/-4): Support `produce_fn_ptr_chunk` with generic function type parameters and `ft_typeid_env` instantiation (for `TryForEachFn` and `FromFn` closures).
- `src/rust_frontend/vf_mir_translator/vf_mir_translator.ml`:
  - `parse_header` deps fix: allow `-extern_spec std=verified/std_extra.rsspec` to extend stock `bin/rust/std/lib.rsspec` with 0 lines patched in `bin/rust/*`.
  - Standard core intrinsics/methods: `*const/*mut T::{cast, cast_init, cast_slice, byte_add}`, `[T]::{as_ptr, as_mut_ptr, get_unchecked_mut, reverse}`, array-to-slice `PointerCoercion(Unsize)`, `AddWithOverflow`/`SubWithOverflow`/`MulWithOverflow`, `AddUnchecked..ShrUnchecked`, `mem::needs_drop`, `SizedTypeProperties::{IS_ZST, LAYOUT, MAX_SLICE_LEN}`, `intrinsics::offset_of`, `MaybeUninit::uninit`, and `Drop` impls with renamed parameters (`fn drop(&mut self)`).
  - Fat-pointer `_own_mono` fix and specialization dispatch (`fn_specializer`) preserving specialized impl bodies (`SpecTake`, `SpecFold`, `SpecNextChunk`, `ZipImpl`).

### 3.4 Sound Safe-Trait Contracts and Module-Private Traits (`vf_mir.capnp`, `vf_mir_exporter`, `vf_mir_translator.ml`)
- Emits `$safe_check` obligations for explicit contracts on `pub` trait methods (`Iterator::{next, size_hint}`, `DoubleEndedIterator::next_back`, `ZipImpl::{next, size_hint}`) with `safety_proof { ... }` support on `RequiredFn`, proving every explicit trait contract refines RustBelt's default safe contract.
- Exports `Trait.isPublic`: treats methods of module-private local traits (such as `trait SpecFold` in `zip.rs`) identically to module-private inherent functions (`body_vis = Restricted`) while enforcing `$safe_check` strictly on all `pub` traits and `pub` functions.

### 3.5 Verified Closures and Unforgeable `closure_fn` Binding (`vf_mir_translator.ml`)
- Translates verified closure MIR bodies (`filter::next_chunk_dropless::{closure#0}`, `filter_map::next_chunk::{closure#0}`, `array_chunks::fold::{closure#0}`) as VeriFast functions and binds each constructed closure value to its verified body function pointer via `std::verifast::bind_closure` (`closure_fn<F>(f, fn_ptr)`), ensuring `Iterator::try_for_each` and `core::array::from_fn` invoke the exact symbolically verified closure body.

---

## 4. 1-to-1 Audit of `verified/std_extra.rsspec` (568 lines; 43 Bodyless Lemmas: 42 `lem` + 1 `lem_auto`, 0 in `verified/**/*.rs`)

### 4.1 Bodyless Lemmas (43 Total)

| Group | Lemma(s) | Count | Soundness Justification |
|---|---|---|---|
| **Option layout & subtyping** | `Option_upcast`, `Option_Some_0_offset_within_limits`, `open_Option_payload_as_MaybeUninit`, `close_Option_payload_as_MaybeUninit` | 4 | Covariant upcast of `Option<T>` and raw-pointer read of inactive/active `Option<T>` payload bytes at `offset_of!(Option<T>, Some.0)` as `MaybeUninit<T>` (used in `copied.rs` / `filter.rs`; exact analogue of stock `open_points_to_Option_Some` in `std/lib.rsspec:1514`). |
| **`NonZero<usize>`** | `NonZero_valid_usize`, `close_NonZero_usize_own` | 2 | Stock `std/lib.rsspec:265` declares `struct NonZero<T>;` opaquely; `NonZero<usize>` is valid iff `n != 0` and has trivial ownership (`#[repr(transparent)]` over `usize`, paralleling `close_PhantomData_own`). |
| **Linear `TrustedRandomAccessNoCoerce` (TRA) protocol** | `open_tra_own`, `tra_active_to_own_for_drop`, `tra_active_send`, `tra_active_mono`, `tra_active_borrow_share`, `tra_active_unborrow_share`, `tra_slot_send`, `tra_slot_mono`, `tra_slot_discard` | 9 | Formalizes the unsafe trait contract of `TrustedRandomAccessNoCoerce` (`zip.rs:951-1000`, Rules 1 to 5): `tra_size(it)` is defined concretely as `iter_size_hint(it).0` (zero extra axiom needed); `open_tra_own` **consumes** `<I>.own(t, it)` into linear `tra_active` + `tra_slots(0..sz)`, making double acquisition or mixing `next()` with `__iterator_get_unchecked` impossible. `tra_active_to_own_for_drop` converts back to `<I>.own` only at drop sites (Rule 3/4). `tra_active_{borrow,unborrow}_share` allow `&self` size inspection (Rule 4). `tra_slot_{send,mono,discard}` allow thread transfer, subtyping, and early-drop disposal of unused linear slots. |
| **Iterator `size_hint` / `TrustedLen` contracts** | `iter_borrow_share`, `iter_unborrow_share`, `trusted_len_size_hint` | 3 | Sound borrow/unborrow pair for `&self` `size_hint()` calls on exclusively owned iterators; ownership-gated `TrustedLen` contract (`<I>.own(t, it)` required; `size_hint().1` matches `trusted_len_rem(it)`, or `None` when `> usize::MAX`, leaving `size_hint().0` unconstrained for model-theoretic consistency). `ZipImpl::size_hint` ties its return value directly to concrete `Zip<A, B>` fields and linear `Zip_state` via `type_pred_def <Zip<A, B>>.zip_hint_state`, and `<Zip<A, B>>.trusted_len_rem_fn` is defined directly via `type_pred_def` in `zip.rs` (zero unconstrained `zip_size_hint` axiom). |
| **Array & `MaybeUninit` laws** | `Array_elems_Array_of_elems`, `length_Array_elems`, `is_subtype_of_MaybeUninit`, `is_subtype_of_Array`, `upcast_Array`, `upcast_MaybeUninit_inner`, `is_Send_Array`, `is_Send_MaybeUninit`, `is_Send_mut_slice_MaybeUninit`, `close_MaybeUninit_own` | 10 | Bijection/length of stock `Array_elems`/`Array_of_elems` (`prelude_core.rsspec:300-302`), Rust's covariant subtyping and `Send` auto-trait laws for `[U; N]`, `MaybeUninit<T>`, and `&mut [MaybeUninit<T>]`, and trivial ownership of `MaybeUninit<T>` (any bit pattern is valid, no destructor). |
| **RustBelt primitives** | `upcast_refl`, `open_ref_own`, `close_tuple_1_own`, `open_tuple_2_own`, `close_tuple_2_own`, `copy_share_open`, `copy_share_close` | 7 | Reflexivity of `upcast::<T, T>`, inverse of stock `close_ref_own` (`rust_belt/general.rsspec:193`), 1-tuple and 2-tuple ownership rules (paralleling stock `open/close_tuple_4_own`), and RustBelt's `T: Copy` shared-borrow read rule (Jung et al., POPL 2018: reading a `Copy` value from `&T` duplicates `<T>.own(t, v)` while preserving the borrow). |
| **`core::slice::Iter<'a, T>` (`T: Copy`) & ZST copy** | `slice_iter_open_copy`, `slice_iter_close_copy`, `zst_copy_maybe_uninit_dup`, `zst_copy_maybe_uninit_consume`, `slice_iter_mut_len_begin`, `slice_iter_mut_len_finish`, `open_slice_iter_as_ref`, `close_slice_iter_as_ref` | 8 | Opaque external specification of `std::slice::Iter<'a, T>` (defined in `core::slice::iter`, verified separately in Challenge 18) for `Copied::spec_next_chunk`: borrow/unborrow of the underlying `&'a [T]` slice, `ExactSizeIterator::len` on `&mut slice::Iter`, `<&mut slice::Iter as AsRef<[T]>>::as_ref` (explicitly binding `*pp \|-> rv`), and ZST `Copy` materialization requiring an explicit live witness `v0` satisfying `<T>.own(t, v0)` (preventing uninhabited ZSTs such as `enum Never {}`). |

### 4.2 External Core/Std Function Contracts (`verified/std_extra.rsspec`)
All function specs directly reflect their documented contracts in `library/core/src/`:
- `verifast::bind_closure` (emitted solely by `vf_mir_translator` at `AggregateKind::Closure`)
- `clone::Clone::clone`, `fmt::Arguments::from_str_nonconst`
- `result::Result::unwrap_err_unchecked`
- `array::from_fn` (requires verified `FromFn` closure + `closure_fn` binding)
- `num::NonZero::new_unchecked`, `cmp::min`, `cmp::Ord::min`
- `iter::Iterator::try_for_each` (requires verified `TryForEachFn` closure + `closure_fn` binding; see Caveat 2 below)
- `mem::verifast::array_repeat`, `mem::MaybeUninit::array_assume_init`, `mem::slice_assume_init_drop`
- `panicking::assert_failed`, `intrinsics::unreachable`
- `slice::{get_unchecked_mut_usize, get_unchecked_mut_range_to, reverse}`, `convert::AsRef::as_ref`

---

## 5. Challenge Acceptance Criteria Mapping (Issues `#733` and `#734`)

| Requirement | Coverage in This Proof |
|---|---|
| **Issue `#733` UB-1 (Dangling / OOB / misaligned access)** | Verified via separation-logic `array`, `array_share`, `pointer_within_limits`, `align_of`, `count * size_of::<T>() <= isize::MAX`, and linear `tra_slots` bounds across every unchecked access, `copy_nonoverlapping`, `get_unchecked_mut`, `buffer_ptr().add(...)`, and `drop_in_place`. |
| **Issue `#733` UB-2 (Reading uninitialized memory)** | Verified via `MaybeUninit` element-wise `maybe_uninit_init_own::<T>(t)` tracking in `array::IntoIter`, `Copied::spec_next_chunk`, `Filter::next_chunk_dropless`, `FilterMap::next_chunk` (+ `Guard::drop`), and `map_windows::Buffer` (`flat_2xN`, `as_array_ref`, `push`, `Drop::drop`). |
| **Issue `#733` UB-3 (Mutating immutable bytes / aliasing)** | Verified via RustBelt `full_borrow` vs `frac_borrow`/`share` discipline (`Array_share`, `Buffer_shared`, `slice_full_borrow_content`), and linear single-use `tra_slot` / `tra_active` ownership preventing double-read aliasing or double-drop on non-`Copy` types. |
| **Issue `#733` UB-4 (Producing invalid values / unreachable / overflow)** | Verified for `NonZero::new_unchecked` (`StepBy::original_step`, `step_minus_one < usize::MAX`), `intrinsics::unreachable()` (`Fuse::__iterator_get_unchecked`), `Result::unwrap_err_unchecked` (`ArrayChunks::next_back_remainder`), `Option::unwrap_unchecked` (`Zip::spec_fold` under `TrustedLen`), uninhabited ZST protection (`v0` witness in `Copied::spec_next_chunk`), and both `-C debug-assertions=on` and `off`. |
| **Issue `#734` (True generic `T`, zero monomorphization)** | Every proof is universally quantified over arbitrary generic `T`, `I`, `A`, `B`, `F`, `P` (including ZSTs, interior-mutability types, and non-`Copy` `Drop` types), arbitrary iterator lengths (`0 <= len <= usize::MAX`, and unbounded `> usize::MAX` for `TrustedLen` in `Zip::spec_fold`), and arbitrary `const N: usize`. |

---

## 6. Real Stdlib Soundness Findings and Known Caveats

1. **Real stdlib UB bug (`rust-lang/rust#153803`, `Filter::next_chunk_dropless` and `FilterMap::next_chunk` for `N == 0`):** Both functions call `array.get_unchecked_mut(0)` inside their `try_for_each` closures before checking `initialized == N`, which is immediate out-of-bounds UB when `N == 0`. Both functions therefore require `0 < int_of_const(typeid(N))` in their VeriFast precondition (in `core::iter::Iterator::next_chunk`, callers handle `N == 0` before calling these methods, or in `FilterMap::next_chunk` the bug exists directly at `N == 0`). Negative mutant `M14_filter_next_chunk_n_zero_bug153803` confirms that weakening `0 < N` to `0 <= N` causes VeriFast to reject the proof.
2. **Real stdlib soundness caveat (`rust-lang/rust#161266` / `EvilIter`, custom `Iterator::try_for_each`):** `Filter::next_chunk_dropless` and `FilterMap::next_chunk` rely on the inner iterator's `Iterator::try_for_each` stopping after the closure returns `ControlFlow::Break(())`. Because `Iterator` is a safe trait, a malicious user `impl Iterator` can override `try_for_each` to keep invoking the closure after `Break(())`, causing out-of-bounds writes into `[MaybeUninit<T>; N]`. Our `Iterator::try_for_each` spec in `verified/std_extra.rsspec` explicitly models the standard short-circuiting contract (`TryForEachFn`) and documents this stdlib soundness bug transparently.
3. **`ZipImpl::next_back` tail trimming (`rust-lang/rust#137255`):** When `A::MAY_HAVE_SIDE_EFFECT || B::MAY_HAVE_SIDE_EFFECT`, `ZipImpl::next_back` trims the longer inner iterator via `next_back()` before reading index `self.len`. Our linear `tra_active` model stores tail slots `[len..sz_a)` and `[len..sz_b)` inside `Zip_state` and requires `DoubleEndedIterator::next_back` to consume `tra_slot(sz - 1)`, mechanically proving each tail element is trimmed at most once.
4. **Private `Zip::spec_fold` (`!is_tra` invariant):** `Zip::spec_fold` (on module-private `trait SpecFold`) calls `self.a.next()`, which is only valid when `Zip` has not entered TRA-active mode (`is_tra == false`). This is sound because `SpecFold` is private to `zip.rs` and `Zip::fold` dispatches TRA-mode `Zip`s to `ZipImpl::fold` instead.
5. **Removed upstream targets (`verify-rust-std#687`):** `Cloned::next_unchecked` and `Map::next_unchecked` listed in `doc/src/challenges/0016-iter.md` were removed upstream from `library/core/src/iter/adapters/{cloned,map}.rs` prior to this repository snapshot; all 25 live targets (8 Part 1 + 17 Part 2) are verified.
6. **`-ignore_unwind_paths` and target platform:** Matches existing `verify-rust-std` VeriFast proofs (`alloc/collections/linked_list.rs`, `alloc/raw_vec/mod.rs`). Panic-unwind paths are ignored under `-ignore_unwind_paths` (note that `FilterMap::next_chunk`'s `Guard::drop` body itself IS explicitly verified). Verified on `x86_64-unknown-linux-gnu` (`LP64`).
7. **External crate harness (`original/lib.rs` / `verified/lib.rs`):** Because `core::iter::adapters` is compiled standalone against `libcore_noenum.rlib` (identical to nightly `core` except removing the duplicate `#[rustc_diagnostic_item = "Enumerate"]`), minimal crate-root trait/helper declarations live in `original/lib.rs` and `verified/lib.rs` (checked equal by `refinement-checker`).
