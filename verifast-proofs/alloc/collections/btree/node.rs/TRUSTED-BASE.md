# Trusted Computing Base (TCB) for Challenge 4 (`alloc::collections::btree::node`)

This document accounts 1-to-1 for every trusted component in `verifast-proofs/alloc/collections/btree/node.rs`:
1. The 3 minimal toolchain patches applied on top of pinned VeriFast 26.10 (`f76012fb518703b1d98e243ac4f487f16877cfcb`).
2. Every external specification and axiom in `verified/std_extra.rsspec`.
3. The `//~allow_dead_code` annotations and crate-local verification helpers.
4. Explicit caveats and out-of-scope items.

## 1. Zero-Cheat Policy Summary

- `library/`: 0 lines modified.
- `.github/workflows/`: 0 lines modified (wired into `verifast-proofs/check-verifast-proofs.sh`, `check-verifast-proofs-negative.sh`, and `patch-verifast-proofs.sh`).
- VeriFast built-in `bin/rust/`: 0 lines modified.
- `src/assertions.ml` and `src/ast.ml`: 0 lines modified.
- `verified/**/*.rs`: 0 `assume(...)`, 0 `#[verifast::trusted]`, 0 `assume_correct`, 0 `__VeriFast_wrapper`, 0 bodyless `lem` / `lem_auto`, and no `-allow_assume`, `-allow_dead_code`, or `-allow_ignore_ref_creation` flags.
- `original/btree/{node,borrow}.rs`: byte-identical to `library/alloc/src/collections/btree/{node,borrow}.rs`.

## 2. VeriFast, MIR-Exporter & `refinement-checker` Patches (1-to-1 Audit)

`verifast-patches/build.sh` clones pinned VeriFast commit `f76012fb518703b1d98e243ac4f487f16877cfcb` (release `26.10`), downloads SHA256-verified `verifast-26.10-linux.tar.gz` (for stock `libz3.so` and untouched `bin/rust/`) and `vfdeps-adf88dc-linux.txz`, and applies 3 small auditable patches totaling `+355 / -55` across 11 files. Regression checks confirm that existing `alloc/collections/linked_list.rs` and `alloc/raw_vec/mod.rs` pass unmodified with the patched toolchain.

### 2.1 `01-verifast-frontend-and-core.patch` (+213 / -31 across 6 files)

| File | Hunk / Change | Soundness Justification |
|---|---|---|
| `src/rust_frontend/vf_mir_translator/rust_parser.ml` | Parse inherent `impl` headers for `*const T`, `*mut T`, `[T]`, and `[T; N]` in `.rsspec` files (`+20/-11`). | Parser-only extension so `std_extra.rsspec` can declare contracts for `*const [T]::get_unchecked`, `*mut [T]::get_unchecked_mut`, `[T]::get_unchecked(_mut)`, `[MaybeUninit<T>]::assume_init_ref`, and `[T; N]::as_mut_slice` without editing `bin/rust/`. |
| `src/rust_frontend/vf_mir_translator/vf_mir_translator.ml` | Include stock `rust/std/lib.rsspec` in `-extern_spec` header dependencies (`+2/-1`). | Allows external `.rsspec` files to reference stock stdlib definitions without editing `bin/rust/` ([verifast#1085](https://github.com/verifast/verifast/pull/1085)). |
| `src/rust_frontend/vf_mir_translator/vf_mir_translator.ml` | Canonicalize `::<core::` and `<[core::` prefixes to `std::` (`+8/-0`), and translate `std::slice::<impl [T]>::as_mut_ptr` identically to `as_ptr` (`+1/-1`). | Matches `core` and `std` item paths identically; `as_mut_ptr` has the same pointer value as `as_ptr`. |
| `src/rust_frontend/vf_mir_translator/vf_mir_translator.ml` | Sanitize `impl Trait` type parameter names (e.g. `impl Borrow<Q>`) to valid identifiers `Impl_<md5>` (`+10/-4`). | Pure alpha-renaming of anonymous `impl Trait` generic parameters so MIR items containing them can be parsed. |
| `src/rust_frontend/vf_mir_translator/vf_mir_translator.ml` | Translate `PlaceElement::Index(local)` to `Ast.ReadArray(loc, base, Var(idx))` (`+6/-0`). | Enables verified indexing on arrays/slices; bounds checks are still enforced by VeriFast's `array` chunk lookup and MIR `Assert(BoundsCheck)`. |
| `src/rust_frontend/vf_mir_translator/vf_mir_translator.ml` | Track immutable non-Drop local reference temps (`imm_local_ref_locals`) so shared reborrows of them omit redundant `ref_initialized` creation (`+18/-1`). | Strictly preserves existing stock rule `not place_is_mutable && place_does_not_need_drop` across a single reborrow hop (`&*r`). |
| `src/rust_frontend/vf_mir_translator/vf_mir_translator.ml` | Track `Box` deref copy refs (`box_deref_copy_refs`) when MIR dereferences `&Box<T, A>` before `BoxAsNonNull`, and translate `PointerCoercion` from `&[T; N]` / `*mut [T; N]` to `&[T]` / `*mut [T]` via `slice_from_raw_parts_mut(src, N)` (`+48/-3`). | Preserves exact fat-pointer `(data, N)` semantics of Rust's unsizing coercion and avoids taking the address of a copy temporary when dereferencing a borrowed `Box`. |
| `src/rust_frontend/vf_mir_translator/vf_mir_translator.ml` | Skip automatic RustBelt `safety_proof` prototype generation ONLY for `VisibilityRd.Restricted` (`pub(super)` / private) functions that do not carry an explicit `safety_proof` block (`+14/-1`). | Public functions, trait methods, and functions with explicit `safety_proof` (such as `move_to_slice`) still run full RustBelt prototype checks. Internal `pub(super)` B-tree node methods rely on private tree invariants (`Subtree`, `BalancingState`, `LeafFields`) enforced across callers rather than arbitrary untrusted external callers. |
| `src/rust_frontend/vf_mir_translator/vf_mir_translator.ml` | Safe `List.assoc_opt` in `get_impl_clauses` when deriving ADT `Send`/`Sync` bounds from trait impls with extra generic params (`+19/-7`), plus array/const-param matching in `match_types` and `generic_arg_of_type_expr` for `.rsspec` `[T; N]` contracts (`+14/-0`). | Prevents translator crash on `impl<BorrowType, K, V, Type> Send for NodeRef<...>` and enables matching `[T; N]` specs against MIR `Array` types. |
| `src/verifast.ml` | Treat `UnionType` (e.g. `MaybeUninit<T>`) as non-pure memory resources (`+1/-1`), and let a Rust struct local with no initializer stay a pure value when its address is not taken, it has at least one field, and it contains no arrays or unions (`+3/-2`); `rustc` MIR initializes such a local's fields before they are read. A field-less struct local with no initializer stays in memory, as in stock. These lines are identical to upstream PR [verifast#1105](https://github.com/verifast/verifast/pull/1105). | Crucially, `UnionType` (`MaybeUninit<T>`) is ALWAYS forced into heap/resource chunks (`produce_object`), so uninitialized `MaybeUninit` reads remain strictly caught by VeriFast. |
| `src/verifast.ml` | **Soundness fix (`+1/-0`, line 3115):** suppress stock 26.10's `field_ptr_provenance_injective` SMT axiom when `assume_no_subobject_provenance` is active (the Rust default). | Fixes a real soundness bug in stock VeriFast 26.10 (upstream PR [verifast#1091](https://github.com/verifast/verifast/pull/1091)) where `assume_no_subobject_provenance` contradicted `field_ptr_provenance_injective`, allowing `assert false;` to verify on two distinct pointers sharing a provenance. Removing this contradictory axiom strictly strengthens soundness. |
| `src/verifast1.ml` | Unify unconstrained `InferredType` arguments when reducing `ProjectionType` against `BoundedGhostTypeParam` equality constraints (`+37/-1`). | Allows VeriFast's typechecker to resolve `<A as Allocator>` / associated-type projections when trait arguments contain inferred type variables. |
| `src/verify_expr.ml` | Convert between `Array_elems` and `Array_of_elems` when producing/consuming Rust `StaticArrayType` chunks (`+10/-1`). | Bridges value-level `[T; N]` terms and list-level `array<T>` chunks without weakening ownership. |
| `tests/rust/safe_abstraction/ref_cell.rs` | Add `//@ leak exists(kv);` after `//@ close exists(kv);` in `RefCell::borrow_mut` (`+1/-0`). | Test-only. The test relied on the order of heap chunks: a later lookup happened to match this `exists` chunk first. The same one-line change is part of upstream PR [verifast#1105](https://github.com/verifast/verifast/pull/1105) ("[Rust] Treat struct locals with fields as values unless their address is taken"). |

#### No regressions in VeriFast's own test suites

With patches 01–03, VeriFast 26.10's own Rust test suite (`tests/rust/testsuite.mysh`) reports `0 failed processes`, the same as stock 26.10, and every test of the root C/Java suite (`testsuite.mysh`) passes as well (`examples/helloproc` needs `ocaml` on `PATH`). An earlier version of patch 01 failed `tests/rust/safe_abstraction/ref_cell.rs`: the pure-struct change in `verifast.ml` changed the order of heap chunks, and the test depended on that order. Two changes in the table above fix it: a field-less struct local with no initializer stays in memory (the `verifast.ml` pure-struct row), and the `ref_cell.rs` row. Both are part of upstream PR [verifast#1105](https://github.com/verifast/verifast/pull/1105).

### 2.2 `02-mir-exporter-place-index-and-drop.patch` (+14 / -4 across 2 files)

| File | Hunk / Change | Soundness Justification |
|---|---|---|
| `src/rust_frontend/vf_mir/vf_mir.capnp` | Change `PlaceElem.index` from `Void` to `LocalDeclId` (`+1/-1`) and add `placeDoesNotNeedDrop @3: Bool` to `TerminatorKind.DropData` (`+1/-0`). | Exports exact MIR index local and `rustc`'s own `needs_drop` result. |
| `src/rust_frontend/vf_mir_exporter/src/lib.rs` | Resolve macro expansion spans via `source_callsite()` (`+6/-1`), set `placeDoesNotNeedDrop` via `!place_ty.ty.needs_drop(tcx, typing_env)` (`+3/-0`), and encode `ProjectionElem::Index(local)` (`+3/-2`). | Uses `rustc`'s authoritative typechecker for `needs_drop` (avoiding any hardcoded type names in `refinement-checker`) and aligns macro-expanded `debug_assert!` spans with `original/` vs `verified/`. |

### 2.3 `03-refinement-checker-inlining.patch` (+128 / -20 across 3 files)

Every change in `src/refinement_checker/` is verified against 5 anti-tampering negative tests in `../node.rs-negative/verify.sh`:

| File | Hunk / Change | Soundness Justification |
|---|---|---|
| `src/refinement_checker/main.ml` | Treat verified-only `Restricted` (private/`pub(super)`) helper functions the same as `__VeriFast_wrapper` when exempting helper definitions from top-level existence matching (`+2/-1`). | Every call site of a verified-only private helper is symbolically inlined into its caller and checked instruction-for-instruction against `original/`. Tampering inside a helper body fails `refinement-checker` (tested by `rc_04_helper_body_tamper`). |
| `src/refinement_checker/refinement_checker.ml` | Decode scalar-int `Ty` constants in `eval_mir_const` (`+3/-1`), allow `Tuple` field projection in `eval_place` (`+1/-1`), unpack closure tuple args and look up parent generics for standard `FnOnce::call_once` inlining (`+35/-9`), and pass `body.impl_block_generics @ body.generics` when inlining methods (`+1/-1`). | Mechanical support for MIR closures (e.g. `Result::map_err`, `Option::map`) and inherent methods when inlining. |
| `src/refinement_checker/refinement_checker.ml` | `Rvalue::RawPtr` (`+8/-1`) and `PlaceElement::Index` (`+8/-2`, plus `stringifier.ml` `+2/-2`). | Exact structural refinement of `&raw const`/`&raw mut` (upstream [verifast#1062](https://github.com/verifast/verifast/pull/1062)) and indexed place projections (`a[i]`, upstream [verifast#1089](https://github.com/verifast/verifast/pull/1089)), rejecting index tampering. |
| `src/refinement_checker/refinement_checker.ml` | Skip provably no-op `Drop` terminators inside inlined helpers ONLY when `place_does_not_need_drop` (computed by `rustc`'s `ty.needs_drop`) is true, OR when the substituted local type `i_bb#local_ty` is a primitive, reference, raw pointer, tuple of no-drop types, or `Range`/`RangeInclusive` of a no-drop type (`+21/-0`). | In Rust, `Drop` on a `!needs_drop` type is a compiled no-op; generic `R: Iterator` instantiations (`Range<usize>`, `RangeInclusive<usize>`) become `!needs_drop` once substituted inside `correct_childrens_parent_links`. Real drops of generic `K`/`V`/`Box` are never skipped (tested by `rc_03_deallocate_drop_tamper`). |
| `src/refinement_checker/refinement_checker.ml` | Bounded symbolic inlining (depth `< 6`) when original and verified call different crate-local helpers (`can_inline_0` / `can_inline_1`), plus `is_verif_deref_ref` so stock VeriFast's existing `x = &*y` reborrow-skipping rule also fires before verified-only private helper calls (`+37/-0`). | Proves behavioral equivalence when `verified/` factors a single array operation into a verified-only private helper (e.g. `slice_remove_in_array`, `move_to_slice_in_arrays`) or specializes `correct_childrens_parent_links` for `Range`/`RangeInclusive`. Any behavioral difference inside the inlined body is rejected (tested by `rc_01` through `rc_05`). |

## 3. `verified/std_extra.rsspec` Audit (462 Lines)

Because stock `bin/rust/` is left unmodified, missing Rust standard-library specs live in `verified/std_extra.rsspec` (passed via `-extern_spec std=verified/std_extra.rsspec`). All B-tree data-structure lemmas, recursive `Subtree` ownership splitting/joining, list-manipulation proofs, and balancing invariants are **fully proved** in `verified/lib.rs` (957 lines of machine-checked ghost lemmas, 0 bodyless lemmas).

Every declaration in `verified/std_extra.rsspec` is actively used by the proof and falls into 5 auditable groups:

1. **Array / `MaybeUninit` / Tuple RustBelt Bridges (lines 5-63, 159-162):**
   - `mu_all_init` (pure recursive fixpoint checking every `MaybeUninit<T>` element is initialized).
   - `open_ref_initialized_array_elem` / `close_ref_initialized_array_elem` (splitting/rejoining `ref_initialized::<[T; N]>` at index `0 <= idx < N`).
   - `ref_initialized_MaybeUninit_to_T` / `ref_initialized_T_to_MaybeUninit` (justified by `#[repr(transparent)]` layout equivalence of `MaybeUninit<T>` and `T`).
   - `close_tuple_1_own`, `close_tuple_2_own`, `close_MaybeUninit_own`, `open_MaybeUninit_own` (standard RustBelt ownership constructors; `MaybeUninit<T>` does not run `T`'s destructor so its ownership invariant is `true`).
   - `type_size_align_multiple`: Rust ABI invariant `size_of::<T>() % align_of::<T>() == 0`.
2. **`MaybeUninit<T>` & `[MaybeUninit<T>]` Contracts (lines 39-100):**
   - `[MaybeUninit<T>]::assume_init_ref`, `MaybeUninit::{as_mut_ptr, assume_init, assume_init_read, assume_init_ref, assume_init_mut, assume_init_drop}`. Each requires the element(s) to be initialized (`v.inner() == some(?val)` / `mu_all_init(elems) == true`), matching Rust's documented safety contract.
3. **Conversions, `NonZero`, `RangeInclusive`, `Option`, `Result`, `Clone`, `NonNull::eq` (lines 102-271, 439-445):**
   - `From<u16> for usize`, `From<NonZero<usize>> for usize`, `Into<usize> for NonZero<usize>`.
   - `NonZero::{new, new_unchecked}` (with `is_nonzero::<usize>(n) == (n != 0)`).
   - `RangeTo`, `RangeFrom`, `RangeFull`, `RangeInclusive::{new, into_iter, next}`.
   - `IndexMut<RangeTo<usize>> for [T; N]` (requires `0 <= index.end <= N`), `[T; N]::as_mut_slice`.
   - `Clone::clone` (scoped to `Allocator` cloning used when propagating `A: Allocator + Clone` in `insert_recursing`), `Option::as_ref`, `Result::ok`, `NonNull::eq` (compares the addresses, like the real `eq`, not the provenance).
4. **Slice & Raw-Slice-Pointer Indexing Contracts (lines 273-438):**
   - `slice_index_start`, `slice_index_end`, `slice_index_is_elem` for `usize`, `Range<usize>`, `RangeTo<usize>`, `RangeFrom<usize>`, `RangeFull`.
   - `[T]::get_unchecked`, `[T]::get_unchecked_mut`, `*const [T]::get_unchecked`, `*mut [T]::get_unchecked_mut`: require exact Rust bounds `0 <= start <= end <= self.len()` and return pointer/metadata at `self + start` with length `end - start`. The `[T]` versions also require the whole slice (`[?f]self[..self.len()] |-> ?vs`). The raw-slice-pointer versions, whose safety condition is that `self` is dereferenceable, are limited to element indices and require the points-to of the accessed element, which they give back.
5. **Fractional `Allocator` Borrow Helper (lines 448-462):**
   - `init_ref_Allocator_at_lifetime_frac` / `end_ref_Allocator_at_lifetime_frac`: fractional-permission variant of stock VeriFast's `std::alloc::Allocator` reference-creation lemma, used when passing `&'a A` into node allocation helpers while retaining the remaining fraction of `*alloc`.

## 4. `//~allow_dead_code` Annotations & Private Verification Helpers

- `//~allow_dead_code` appears ONLY on:
  1. `debug_assert!` expansions (`if cfg!(debug_assertions) { assert!(...); }`), following `verifast-proofs/alloc/raw_vec/mod.rs`, so both `-C debug-assertions=on` and `-C debug-assertions=off` verify without passing `-allow_dead_code`.
  2. Defensive `assert!` invariants statically guaranteed by the caller's separation-logic precondition (where VeriFast proves the panic branch is unreachable).
- Seven verified-only private helpers exist in `verified/btree/node.rs`:
  - 5 generic array-wrapper helpers (`slice_remove_in_array`, `write_in_array`, `move_to_slice_in_arrays`, `slice_shr_in_array`, `slice_shl_in_array`) that encapsulate `array_split`/`array_elem_get` around the exact original single operation to prevent SMT linear-arithmetic blowup.
  - 2 specialized parent-link loops (`correct_childrens_parent_links_range` and `correct_childrens_parent_links_inclusive`) called from the `Range<usize>` and `RangeInclusive<usize>` call sites of `correct_childrens_parent_links`.
  - All 7 helpers are verified by VeriFast AND symbolically inlined by `refinement-checker` at every call site to prove 100% behavioral equivalence with `original/btree/node.rs`.

## 5. Honest Caveats

1. **Unwind paths (`-ignore_unwind_paths`):** Following `verifast-proofs/alloc/collections/linked_list.rs` and `verifast-proofs/alloc/raw_vec/mod.rs`, VeriFast runs with `-ignore_unwind_paths`. All non-unwinding executions are verified; unwind-path cleanup on panics inside `A::allocate` or `K`/`V` drops is not verified.
2. **Unverified functions outside the 34 Challenge 4 targets (9 of 119 `fn` items in `node.rs`, plus `borrow.rs`):**
   - `NodeRef::drop_kvs` (and its local `DropGuard::drop`) and `Handle::drop_key_val` (and its local `Dropper::drop`): both are unwind-safety destructor helpers not listed in Challenge 4's target set.
   - Generic `NodeRef::correct_childrens_parent_links<R: Iterator<Item = usize>>`: not verified for an arbitrary opaque `R`; every call site in `node.rs` instantiates `R` with `Range<usize>` or `RangeInclusive<usize>`, both of which are verified via `correct_childrens_parent_links_range` and `correct_childrens_parent_links_inclusive` and proved equivalent by `refinement-checker`.
   - 4 trivial safe trait methods (`NodeRef::{Clone::clone, PartialEq::eq}`, `Handle::{Clone::clone, PartialEq::eq}`).
   - `btree/borrow.rs`: all 3 `unsafe fn`s (`DormantMutRef::{awaken, reborrow, reborrow_shared}`) are verified; only safe constructor `DormantMutRef::new` (calling `NonNull::from`) is unverified (`borrow.rs` is outside Challenge 4's target list).
3. **`pub(super)` `safety_proof` scope:** Internal `pub(super)` functions in `node.rs` are verified against explicit separation-logic preconditions (`Subtree`, `BalancingState`, `LeafFields`) rather than RustBelt's public-API `safety_proof` prototype check, because `btree::node` is an internal module whose safety relies on B-tree structural invariants maintained by `BTreeMap` / `BTreeSet`.
4. **Target architecture:** Verified for `x86_64-unknown-linux-gnu` (LP64, 64-bit `usize`/`isize`).
5. **Local VeriFast patches:** The 3 patches (`+355 / -55` total) are built reproducibly on top of pinned 26.10 (`f76012fb`). Key fixes are already opened upstream (`verifast/verifast#1062` for `Rvalue::RawPtr`, `#1085` for `-extern_spec` stdlib header dependency, `#1089` for `PlaceElem::Index` and `Ty` scalar-int constants, and `#1091` for the `field_ptr_provenance_injective` soundness bug fix with a 12-line regression test), and the remaining small fixes (`DropData.placeDoesNotNeedDrop`, inlining) are self-contained candidates for upstreaming.
