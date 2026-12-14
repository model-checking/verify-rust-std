# Trusted Computing Base (TCB) Audit for Challenge 18 (`core::slice::iter`)

This document provides a 1-to-1 audit of every tool patch, external specification, and bodyless lemma in the Challenge 18 verification package.

## 1. Zero-Cheat Checklist

- **Zero `library/` runtime edits:** `diff -u library/core/src/slice/iter.rs original/slice/iter.rs` = 0 lines; `diff -u library/core/src/slice/iter/macros.rs original/slice/iter/macros.rs` = 0 lines.
- **Zero VeriFast built-in stdlib patches:** `bin/rust/prelude.rsspec`, `bin/rust/prelude_core.rsspec`, and `bin/rust/std/lib.rsspec` from official VeriFast `26.10` (`f76012fb518703b1d98e243ac4f487f16877cfcb`) are 100% unmodified (0 lines patched). All crate-local stdlib specifications live in `verified/std_extra.rsspec` and are loaded explicitly via `-extern_spec std=verified/std_extra.rsspec`.
- **Zero `assume(...)`, zero `assume_correct`, zero `#[verifast::trusted]`, zero `__VeriFast_wrapper`, zero `ignore_ref_creation`:** VeriFast runs without `-allow_assume`, without `-allow_dead_code`, and without `-allow_ignore_ref_creation` (full Tree Borrows reference-creation checking enabled), under both `-C debug-assertions=on` and `-C debug-assertions=off`.
- **Every trusted spec of a safe trait method is listed:** VeriFast rejects an explicit spec on a safe required method of a trait unless `trusted-safe-trait-contracts.txt` lists it (§3.3).
- **Zero custom `refinement-checker` inliners or relaxations:** All 5 `Option::map_or` call sites (`Iter::advance_by`, `Iter::advance_back_by`, `IterMut::advance_by`, `IterMut::advance_back_by`, `GenericSplitN::size_hint`) and all 4 `ExactSizeIterator::len` call sites (`ChunksMut::nth_back`, `ChunksExactMut::nth_back`, `RChunksMut::nth_back`, `RChunksExactMut::nth_back`) are verified verbatim with zero inlining rules added to `refinement-checker`.
- **Zero bodyless lemmas inside `verified/lib.rs`, `verified/slice/iter.rs`, or `verified/slice/iter/macros.rs`:** Every ghost lemma inside the verified Rust source files has a complete, machine-checked proof body.

---

## 2. 1-to-1 Audit of `02-refinement-checker.patch` (382 diff lines, 0 custom inliners)

Stock VeriFast `26.10` `refinement-checker` cannot run even on `original/lib.rs` against `original/lib.rs` (byte-identical files) because `core::slice::iter` uses `&raw mut` inside `macro_rules! iterator!` (hitting `RawPtr: not yet supported`, upstream `verifast/verifast#1040` / PR `#1062`), const generic `ArrayWindows<'a, T, const N: usize>` (hitting `Clause kind not supported` and `MirConst::Ty(N)`, upstream PRs `#1076` and `#1048`), and associated-type `<Self as Iterator>::Item` (hitting `TODO: Alias`).

Every single hunk in `02-refinement-checker.patch` is listed below:

| File | Hunk / Change | Lines | Upstream Status / Soundness Justification |
|---|---|---|---|
| `src/refinement_checker/refinement_checker.ml` | `Alias` type variant + `decode_ty` | +3/-1 | Pure structural decoder replacing `failwith "TODO: Alias"` for `<Self as Iterator>::Item`. Compares `kind`, `def_id`, and decoded `args` for exact equality. |
| `src/refinement_checker/refinement_checker.ml` | `TyConstTerm` + `eval_mir_const (Ty _)` | +5/-1 | The same approach as upstream PR `verifast/verifast#1048` (not the same lines). Decodes const generic operands (`N` in `ArrayWindows<'a, T, const N: usize>`) through `genv` so both bodies must use the identical const generic parameter. |
| `src/refinement_checker/refinement_checker.ml` | `Tuple` structural equality in `values_equal` | +2/-0 | Upstream PR `verifast/verifast#1083`. Compares tuple terms element-wise via `values_equal` so symbolically equal elements compare equal inside tuples. |
| `src/refinement_checker/refinement_checker.ml` | `RawPtr _` pattern match in `check_aggregate_kind_refines_aggregate_kind` | +1/-1 | Schema update matching `AggregateKind::rawPtr @6: Ty` in `vf_mir.capnp` (still rejects unsupported raw-ptr aggregates). |
| `src/refinement_checker/refinement_checker.ml` | `collect_generics` for `DefKind.Closure` | +15/-4 | Same change as upstream PR `verifast/verifast#1083`: closure MIR bodies inherit their enclosing function's `impl_block_generics` and `hir_generics`. Without this, `refinement-checker` crashes on any generic function containing a closure (`No such type parameter`). Strengthens checking by verifying the closure's MIR body (verified by mutant `R05_closure_body_tamper`). |
| `src/refinement_checker/refinement_checker.ml` | Bind `"Self"` in `root_genv0`/`root_genv1` | +1/-1 | Required for verifying default trait methods (`ExactSizeIterator::len`) whose signature mentions `Self`. |
| `src/refinement_checker/refinement_checker.ml` | Ignored-clause count equality (`ConstArgHasType`) | +1/-1 | Same change as upstream PR `verifast/verifast#1048`. Unexported `ConstArgHasType` clauses appear as `Ignored` in both crates; requires exact count equality (verified by `R03_macro_trait_impl_tamper`). |
| `src/refinement_checker/refinement_checker.ml` | `RawPtr` rvalue checking (`&raw const`/`&raw mut`) | +9/-1 | Upstream Issue `#1040` / PR `#1062` (which explicitly cites `core::slice::iter`'s `if_zst!`). Checks mutability equality and `check_place_refines_place` identically to `Rvalue::Ref`. |
| `src/refinement_checker/stringifier.ml` | `AddUnchecked..ShrUnchecked` | +5/-0 | Same change as upstream PR `verifast/verifast#1063`. Diagnostic stringifier for unchecked binary operators added to `vf_mir.capnp`. |
| `src/refinement_checker/main.ml` | `try_skip_macro_rules` + `check_trait_impls_and_adts` | +197/-7 | Rust `macro_rules!` does not substitute `$name` inside `//@` ghost comments, so `verified/slice/iter/macros.rs` splits private crate-local `iterator!` (2 arms) and `forward_iterator!` (4 arms). Skips raw source comparison strictly for private crate-local `macro_rules!` definitions (rejects `#[macro_export]`, verified by `R04_macro_export_rejected`), and hardens checking via `check_trait_impls_and_adts ()`, which verifies exact equality of the non-closure MIR body set, alpha-equivalent equality of every `trait_impl` (trait, self type, unsafety, negativity, generics, generic args, clauses, items; verified by `R03`), and alpha-equivalent equality of every `adt_def` (variants, fields, visibilities, `repr(C)`, `Drop`, variances, clauses). All expanded MIR bodies are checked by `check_bodies ()` (verified by `R01`, `R02`). |

---

## 3. 1-to-1 Audit of `01-verifast-frontend-and-core.patch` (2,441 diff lines)

All changes target pinned VeriFast `26.10` (`f76012fb518703b1d98e243ac4f487f16877cfcb`) and are grouped into 4 upstream-PR-ready components:

### 3.1 Const Generics and `[T; N]` Arrays (Upstream PRs `#1048`, `#1074`, `#1076`)
- `src/verifast1.ml`: `sizeof([T; N]) == N * sizeof(T)` and `alignof([T; N]) == alignof(T)` axioms for `array_typeid(t, n)`; generic predicate constructor type-parameter instantiation on index parameters (`ts0`).
- `src/verifast.ml`: Predicate constructor type-argument inference (`infer_predctor_lifetime_targs`) and scoped `TypeWithTypeidDecl` statement support (`let_lft 'k = k;`).
- `src/rust_frontend/vf_mir_translator/vf_mir_translator.ml`: Const generic parameter `[T; N]` translation (`int_of_const(typeid(N))`), `const_param_value_types` range assumptions (`0 <= N <= usize::MAX`), treating const params as `Sized` so array lemmas apply, `<[T; N]>.own`/`.share`/`.full_borrow_content` delegation to `Array_*`, `Const` matching in `match_gen_args` and `subst_const`.

### 3.2 Rust MIR Exporter and Translator Completeness (Upstream PRs `#1061`, `#1063`, `#1075`, `#1083` through `#1088`)
- `src/rust_frontend/vf_mir/vf_mir.capnp` (+6/-1) and `src/rust_frontend/vf_mir_exporter/src/lib.rs` (+33/-12): Export pointee `Ty` on `AggregateKind::RawPtr`, export `BinOp::{AddUnchecked, SubUnchecked, MulUnchecked, ShlUnchecked, ShrUnchecked}`, clone ghost annotations across macro expansions (`body.span.from_expansion()`), and exclude bundled `capnproto-rust` from outer Cargo workspaces (`Cargo.toml` +3).
- `src/rust_frontend/vf_mir_exporter/src/preprocessor.rs` (+1/-1) and `rust_parser.ml` (+6): Preserve `let_lft` ghost statement syntax and `SliceTypeExpr` in `impl` headers.
- `src/verifast1.ml`: Rust shift semantics (`0 <= rhs < bit_width(lhs)`, wrapping truncation on `<<`, arithmetic right shift on signed `>>`), `ProjectionType` reduction via registered `#register_type_projection_equality` clauses.
- `src/rust_frontend/vf_mir_translator/vf_mir_translator.ml`:
  - `parse_header` deps fix (+10/-1): include `[prelude_path; std_lib_path]` in `-extern_spec` header dependencies (upstream PR `verifast/verifast#1085`) so `verified/std_extra.rsspec` can extend stock `std/lib.rsspec` without modifying VeriFast's built-in `bin/rust/` files.
  - Raw slice pointers `*const/*mut [T]`, standard intrinsic/pointer translations (`as_mut_ptr`, `as_ptr`, `addr`, `cast`, `cast_array`, `is_empty`, `empty_array_ref`/`empty_array_mut_ref`, `NonNull` equality and non-zero raw-pointer transmute `transmute_ptr_to_nonnull`), unchecked binary ops (requiring no-overflow preconditions), `WF-Ref` `lifetime_inclusion(k, 'a) == true` in `*_share_full` proof obligations, and `Iterator::Item` projection resolution in `compute_trait_impl_fn_specialisations`.

### 3.3 Sound Safe-Trait Required Method Contracts (Enables Verbatim `ExactSizeIterator::len`)
- `src/rust_frontend/vf_mir_translator/vf_mir_translator.ml`:
  - Allows an explicit contract on a safe trait required method (`Iterator::size_hint`) **only with dual mechanical verification**:
    1. Emits a synthetic verifier-checked function `Iterator::size_hint$safe_check` proving that the explicit trait contract refines RustBelt's default safe-function contract (`gen_contract`).
    2. For every translated `impl Trait for ConcreteTy { fn method(...) }`, instantiates `Self -> ConcreteTy` in the trait's explicit contract (`subst_self_expr`) and sets it as the mandatory `body_sig` prototype checked by VeriFast's built-in `safety_proof` checker.
  - Under `-skip_specless_fns`, stock VeriFast drops every trait required method without a contract. This patch keeps a safe one, with RustBelt's default safe-function contract (`gen_contract`), when its trait takes part in verification in the crate: the trait has a required method with a contract, or one of its provided methods or impl methods has a contract (`Iterator::next`, `DoubleEndedIterator::next_back`, `SplitIter::finish`). Required methods of other traits, and any whose signature the translator cannot translate, are dropped as in stock (§3.6).
  - **Implementations in other crates (`trusted-safe-trait-contracts.txt`).** The two checks above cover the callers of `Iterator::size_hint` and its implementations in this crate. An implementation of the `pub` trait `Iterator` in another crate is only known to satisfy the default contract. So the patch accepts an explicit spec on a safe required method only if the method is listed with the new option `-trusted_safe_trait_contract Trait::method` (`verifast0.ml`, passed through `verifast.ml` and `rust_fe.ml`), and rejects every other one. `verify.sh` and the negative suite pass the entries of `trusted-safe-trait-contracts.txt`, which lists only `iter::Iterator::size_hint`, and `verify.sh` rejects the option's name anywhere in `verified/`. Negative mutant `T01_trusted_list_drop_size_hint` removes the entry and checks that VeriFast rejects the spec. The entry is a trusted assumption, for this reason: the explicit contract asks for one more thing than the default one, `[_](<Self>.size_hint_post(k, t, self, result))`. `size_hint_post` is a type predicate with no definition for a type of another crate. Read as `true`, the default contract implies the explicit one, and nothing in the proof derives a fact from `size_hint_post` for such a type. VeriFast does not check this argument. Upstream, verifast/verifast#1108 rejects explicit specs on safe required methods of exported safe traits; the list names the one exception here.
  - Soundness check: mutant `M16_chunks_mut_size_hint_wrong_len` mutates `ChunksMut::size_hint` to return `(1, Some(1))` on empty slices and is immediately rejected by VeriFast.

### 3.4 General Verified Closures and Pure ADT Enum Constructor Operands (Enables Verbatim `Option::map_or` and `Split` Closures)
- `src/rust_frontend/vf_mir_translator/vf_mir_translator.ml`:
  - Pure ADT enum constructor `FnDef` operands (`translate_fn_def_ty` / `translate_constant_kind`): strictly whitelisted only to `Result::Ok`, `Result::Err`, and `Option::Some` (zero-sized constructors with no captured state; all other `FnDef` operands remain rejected). Enables verbatim `rem.map_or(Ok(()), Err)` at all 4 `advance_by`/`advance_back_by` sites.
  - General verified closures (`verified_closures`): translates closure MIR bodies (`DefKind.Closure`, handling `FnOnce`, `FnMut`, and `Fn` uniformly from MIR `local_decls` parameter types) enclosed inside verified functions, translates verified closure types as `std_tuple_k_<upvars>`, inherits enclosing function `clauses` (including HRTB projection clauses whose RHS does not reference bound regions, such as `for<'b> P: FnMut(&'b T) -> bool`) and `ghost_stmts`, maps call-local erased lifetimes to `'cl_lft`, and requires VeriFast to symbolically verify the full closure MIR body. Closures inside `assume_correct` functions are not verified, since their enclosing function is not either (§3.6). Unverified closures remain rejected as generic call arguments.
  - Soundness checks: mutants `M14_split_next_closure_ub` and `M17_generic_splitn_closure_null_deref_ub` inject null-pointer dereference UB inside `Split::next`'s closure and `GenericSplitN::size_hint`'s closure respectively; both are immediately rejected by VeriFast (`error: dereferencing a null pointer`).

---

### 3.5 `03-slice-metadata-bounds.patch` (19 diff lines): Range of the Length of a Real Slice Pointer
Upstream PR `verifast/verifast#1107` makes the same change to `src/verifast1.ml`, line for line.

- `src/verifast1.ml`, `assume_bounds`: VeriFast already assumes `min <= v <= max` for every non-ghost value `v` of an integer type (parameters, call results, values loaded from memory) and `pointer_within_limits(v)` for every non-ghost pointer. The patch adds, for a non-ghost value `v` of type `*[T]`, `&[T]`, `*str` or `&str`, `0 <= ptr_len(v) <= usize::MAX`: such a value is a real fat pointer and its length metadata is a `usize`. Ghost values (lemma parameters, `let` in ghost code) get no such assumption, so a ghost-made slice pointer with an out-of-range length stays possible and cannot be used to derive the facts for a real one.
- Needed because the translator turns `slice.len()` into the ghost term `ptr_len(slice)` without range facts, so `slice.len() - rem` in the four exact-chunk constructors could not be proved free of overflow. Before this patch the proof took the range (and more) from a trusted lemma on `<[T]>.share`, which was inconsistent (Section 6, caveat 6).

### 3.6 No Regressions in VeriFast's Own Test Suites
With patches 01–03, VeriFast 26.10's own Rust test suite (`tests/rust/testsuite.mysh`) reports `0 failed processes`, the same as stock 26.10. Every test of the root C/Java suite (`testsuite.mysh`) passes as well (`examples/helloproc` needs `ocaml` on `PATH`). An earlier version of these patches failed 10 tests of the Rust suite. All 10 were fail-closed (a correct program rejected), not unsoundness. These changes fix them:

| Test(s) | Cause | Change | Why it is sound |
|---|---|---|---|
| `std_thread.rs` and 6 tutorial tests | Every closure inside a verified function was verified as a function, including closures inside `assume_correct` functions such as `spawn`, which stock never verifies. | Closures of `assume_correct` functions are not verified (`verified_fn_paths`). | The enclosing function's body is not verified, so its closures are handled as by stock 26.10. All closures that Challenge 18 verifies are in verified functions. |
| `safe_abstraction/vec/verified` | Safe trait required methods without a contract (§3.3) were kept in every trait. The default contract of `RcInnerPtr::weak_ref(&self) -> &Cell<usize>` needs `Cell_share`, which no spec defines, and `fn take_box(&mut self) -> Box<dyn Any + Send>` cannot be translated. | Such a method is kept only in a trait that takes part in verification in the crate, and dropped as in stock if its signature cannot be translated. | Dropping a declaration is the stock behaviour: a call to a dropped method fails to verify (fail-closed). |
| `safe_abstraction/vec` refinement checks (2 tests) | `check_trait_impls_and_adts` (§2) cannot decode some types yet (`dyn Error + Send + Sync` gives `TODO: Dynamic`). | An item with such a type is accepted only if `check_modules` compares its source text: the exporter now records whether an ADT or impl comes from a macro expansion (`isFromExpansion`), and the item must not be from an expansion or inside a function body whose refinement was checked instead. | The two crates' source texts of the item are compared, so the item is still checked; it is not skipped. Items that come from a macro expansion or sit inside a checked body must still decode. |

## 4. 1-to-1 Audit of `verified/std_extra.rsspec` (External Core/Std Specs and Bodyless Lemmas)

All external contracts and RustBelt axioms missing from stock VeriFast `26.10` `bin/rust/std/lib.rsspec` are isolated in `verified/std_extra.rsspec` (348 lines).

### 4.1 Bodyless Lemmas (19 `lem` + 5 Defining `lem_auto` Equations + 1 Uninterpreted `fix`; 0 in `verified/lib.rs` or `verified/slice/`)

| Lemma(s) | Category | Soundness Justification |
|---|---|---|
| `open_tuple_1_own`, `close_tuple_1_own`, `open_tuple_2_own`, `close_tuple_2_own` (4) | Tuple ownership | Stock `prelude.rsspec:14-15` declares `std_tuple_1_<T1>` and `std_tuple_2_<T1, T2>` with opaque `own` predicates (`open std_tuple_1__own` yields `No such predicate instance`). By RustBelt definition, tuple ownership is the separating conjunction of element ownerships. |
| `open_ref_own`, `open_ref_mut_own` (2) | Reference ownership | Exact converses of stock `rust_belt/general.rsspec:190-196` (`close_ref_own`, `close_ref_mut_own`), matching `shared_ref_own` at `general.rsspec:68` (`<&'a T>.own(t, l) <=> [_](<T>.share('a, t, l))`) and mutable borrow ownership (`<&'a mut T>.own(t, l) <=> full_borrow('a, <T>.full_borrow_content(t, l))`). |
| `close_NonZero_own` (1) | Opaque `core::num::NonZero<T>` | Stock `std/lib.rsspec:265` declares `struct NonZero<T>;` opaquely; parallels stock `close_NonNull_own` (`std/lib.rsspec:612`). `NonZero<T>` is `#[repr(transparent)]` over `T`. |
| `ptr_cell_to_usize_cell`, `usize_cell_to_ptr_cell`, `ptr_cell_to_nonnull_cell`, `nonnull_cell_to_ptr_cell` (4) | LP64 memory-cell reinterpretation for `if_zst!` | On LP64 (`x86_64-unknown-linux-gnu`), `*const T`, `*mut T`, `usize`, and `#[repr(transparent)] NonNull<T>` all have identical 8-byte size and 8-byte alignment; `ptr_cell_to_nonnull_cell` explicitly requires `v != 0 &*& pointer_within_limits(v) == true`. |
| `share_sub`, `is_subtype_of_layout` (2) | RustBelt subtyping covariance | Complements stock `general.rsspec:346` `own_mono` (`verifast#610`). In Rust, subtyping varies only lifetimes, preserving `size_of`, `align_of`, and `.share` covariance. |
| `is_Send_slice_ref`, `is_Send_slice_mut_ref`, `is_Sync_slice_ref` (3) | Standard `core::marker` trait laws | Direct statements of Rust's `impl<T: ?Sized + Sync> Send for &[T]`, `impl<T: ?Sized + Send> Send for &mut [T]`, and `impl<T: ?Sized + Sync> Sync for &[T]` from `library/core/src/marker.rs` (missing for `?Sized` `[T]` in stock `general.rsspec`). |
| `close_slice_ref_own`, `close_slice_ref_mut_own` (2) | `?Sized` slice reference ownership | Direct `[T]` specializations of stock `general.rsspec:190-196` `close_ref_own`/`close_ref_mut_own` (which require `T: Sized`). |
| `slice_ref_valid_inv` (1) and the uninterpreted `fix std::ptr::ref_valid<T>(p: *T) -> bool` | Rust reference validity invariant (`verifast#1050`) | Every real Rust `&'a [T]` / `&'a mut [T]` has a non-null, `align_of::<T>()`-aligned data pointer, `len * size_of::<T>() <= isize::MAX`, and `pointer_within_limits` at both ends; `slice_ref_valid_inv` states exactly that for a pointer `l` with `ref_valid::<[T]>(l)`. `ref_valid` has no definition, so ghost code cannot establish it: it is ensured only by specs of real (non-ghost) calls: `NonNull::from_ref` / `NonNull::from_mut` for their argument, and `[T]::split_at_unchecked` / `split_at_mut_unchecked` for the two references they return (Section 6, caveat 6). No spec requires it. An earlier version derived the same facts from `[_](<[T]>.share('a, t, l))`; stock `prelude_core.rsspec` lets ghost code close that chunk for any empty slice pointer (`array_share(.., 0) = true`), so that lemma made `false` derivable. |
| `pointer_metadata_as_usize_slice`, `slice_index_range_{Range,RangeFrom,RangeTo}`, `upcast_usize_refl` (5 `lem_auto`) | Defining equations | Definitional reduction rules for slice length metadata, `Range`/`RangeFrom`/`RangeTo` index extraction, and `upcast::<usize, usize>(x) == x`. |

### 4.2 External Core/Std Function Contracts (`verified/std_extra.rsspec`)
All function specifications in `verified/std_extra.rsspec` directly mirror the documented contracts in `library/core/src/`:
- `verifast::{empty_array_ref, empty_array_mut_ref}` (dangling aligned non-null `&[]`/`&mut []`)
- `cmp::min`, `usize::{checked_mul, div_ceil, min, unchecked_sub, unchecked_add}`
- `num::NonZero::{new, get}`
- `option::Option::map_or`
- `ptr::{without_provenance, transmute_ptr_to_nonnull, nonnull_eq}`
- `*mut [T]::{split_at_mut, split_at_mut_unchecked, get_unchecked_mut}`
- `NonNull::{add, sub, offset_from_unsigned, from_ref, from_mut}` (`from_ref` / `from_mut` also ensure `ref_valid::<T>(r)`: the argument is a real reference)
- `slice::from_raw_parts`, `[T]::{split_at_unchecked, split_at_mut_unchecked, split_at_mut_checked, first_chunk, last_chunk, get_unchecked, Index::index}` (`split_at_unchecked` / `split_at_mut_unchecked` also ensure `ref_valid::<[T]>` for both results: they are real references)

---

## 5. Challenge Acceptance Criteria Mapping (Issues `#733` and `#734`)

| Requirement | Coverage in This Proof |
|---|---|
| **Issue `#733` UB-1 (Memory safety / OOB / dangling / null / alignment)** | Verified via separation-logic `array_share`, `array_fbc`, `pointer_within_limits`, non-null, `align_of::<T>()`, and `len * size_of::<T>() <= isize::MAX` invariants on every pointer operation (`add`, `sub`, `offset_from_unsigned`, `from_raw_parts[_mut]`, `split_at[_mut][_unchecked]`, `get_unchecked[_mut]`). |
| **Issue `#733` UB-2 (Aliasing / mutable uniqueness / lifetime safety)** | Verified via RustBelt `full_borrow('a, array_fbc(...))` vs `frac_borrow` / `array_share`. Caught genuine private-helper soundness issue in `IterMut::make_slice` (mutants `M03`, `M04`, `M15`). |
| **Issue `#733` UB-3 (Arithmetic overflow / division by zero / unchecked ops)** | Verified without `-allow_assume` under both `-C debug-assertions=on` and `-C debug-assertions=off`, including `unchecked_sub`, `unchecked_add`, pointer byte-offset `<= isize::MAX`, and `chunk_size > 0` invariants. |
| **Issue `#733` UB-4 (Type/validity invariants / ZSTs / `NonNull` / `NonZero`) | Verified for both `size_of::<T>() > 0` and ZST `size_of::<T>() == 0` (`if_zst!`, `without_provenance`, `NonNull` non-zero, `NonZero` > 0, `Send`/`Sync` unsafe trait impls). |
| **Issue `#734` (True generic `T`, zero monomorphization)** | Every proof is universally quantified over arbitrary `T` (including ZSTs and arbitrary drop/non-`Copy` types), arbitrary slice lengths (`0 <= len <= usize::MAX`), arbitrary `const N: usize` (`ArrayWindows`), and arbitrary predicate/closure types `P`/`F`. |

## 6. Known Caveats

1. **`-ignore_unwind_paths`:** Standard VeriFast flag used across existing `verify-rust-std` proofs (`alloc/collections/linked_list.rs`, `alloc/raw_vec/mod.rs`). Unwind safety (panic-induced drops inside user closures `f`/`pred`) is not checked under `-ignore_unwind_paths`. VeriFast runs WITHOUT `-allow_assume`, WITHOUT `-allow_dead_code`, and WITHOUT `-allow_ignore_ref_creation` (all Tree Borrows reference creations are checked).
2. **Target platform:** Verified for `x86_64-unknown-linux-gnu` (`LP64`, 64-bit `usize`/`isize`).
3. **`ArrayChunks` / `ArrayChunksMut`:** Not present in this repository's `library/core/src/slice/iter.rs` snapshot (removed upstream); `ArrayWindows` is present and fully verified.
4. **Private `IterMut::make_slice`:** Annotated `unsafe fn` in `verified/slice/iter/macros.rs` (permitted for private functions by upstream `refinement-checker`) because returning `&'a [T]` from `&self` is only sound via its private callers (`pub fn IterMut::as_slice(&self) -> &[T]`, which is verified safe).
5. **External crate harness (`original/lib.rs` / `verified/lib.rs`):** Because `core::slice::iter` is compiled standalone against `libcore_noiter.rlib`, minimal crate-root trait/helper declarations live in `original/lib.rs` and `verified/lib.rs` (checked equal by `refinement-checker`).
6. **Slice reference validity (`verifast#1050`):** VeriFast 26.10's `<[T]>.share` / `<[T]>.full_borrow_content` do not carry the validity invariant of a `&[T]` / `&mut [T]` (non-null, aligned, `len * size_of::<T>() <= isize::MAX`, within the address space). `Iter::new` and `IterMut::new` keep their generated-equivalent specs and obtain the facts from the real call `NonNull::from_ref` / `NonNull::from_mut` (`ref_valid`, Section 4.1). `ChunksExact::new`, `ChunksExactMut::new`, `RChunksExact::new` and `RChunksExactMut::new` also keep their generated-equivalent specs: they get `0 <= slice.len() <= usize::MAX` from `03-slice-metadata-bounds.patch` (Section 3.5; `slice` is a parameter, so a non-ghost value), the facts `split_at_mut_unchecked` requires from the proven lemma `slice_fbc_len_facts` (stock `array_inv` behind the full borrow), and the validity facts of the two halves from the `ref_valid` that `split_at_unchecked` / `split_at_mut_unchecked` ensure. For this, the precondition of `[T]::split_at_unchecked` is now its documented safety condition `mid <= self.len()` only. `Split` keeps the facts in its `own` / `share` predicates (`shared_slice_valid`), like `Chunks`, `Windows` and the other slice iterators.
