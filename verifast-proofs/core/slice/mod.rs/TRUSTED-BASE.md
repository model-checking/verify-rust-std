# Trusted Computing Base (TCB) for Challenge 17 (`core::slice`)

This document accounts 1-to-1 for every trusted component in `verifast-proofs/core/slice/mod.rs`:
1. The toolchain patches applied on top of pinned VeriFast 26.10 (`f76012fb518703b1d98e243ac4f487f16877cfcb`).
2. The `verified/std_extra.rsspec` external specification axioms and contracts.
3. The standalone compilation shims and `//~allow_dead_code` annotations.
4. Explicit caveats and out-of-scope items.

## 1. Zero-Cheat Policy Summary

- `library/`: 0 lines modified.
- `.github/workflows/`: 0 lines modified (wired into `verifast-proofs/check-verifast-proofs.sh`, `check-verifast-proofs-negative.sh`, and `patch-verifast-proofs.sh`).
- VeriFast built-in `bin/rust/`: 0 lines modified.
- `src/assertions.ml`: 0 lines modified.
- `verified/**/*.rs`: 0 `assume(...)`, 0 `#[verifast::trusted]`, 0 `assume_correct`, 0 `__VeriFast_wrapper`, 0 bodyless `lem` / `lem_auto`, and no `-allow_assume`, `-allow_dead_code`, or `-allow_ignore_ref_creation` flags.
- `original/slice/{mod,raw,rotate}.rs`: byte-identical to `library/core/src/slice/{mod,raw,rotate}.rs`.

## 2. VeriFast & `refinement-checker` Patches (1-to-1 Audit)

`verifast-patches/build.sh` clones pinned VeriFast commit `f76012fb518703b1d98e243ac4f487f16877cfcb` (release `26.10`), downloads SHA256-verified `verifast-26.10-linux.tar.gz` (for stock `libz3.so` and untouched `bin/rust/`) and `vfdeps-adf88dc-linux.txz`, and applies 2 auditable patches. Regression checks confirm that existing `alloc/collections/linked_list.rs`, `alloc/collections/linked_list.rs-negative`, and `alloc/raw_vec/mod.rs` all pass unmodified with the patched toolchain.

### 2.1 `02-refinement-checker-upstream-fixes.patch` (+70 / -18 across 3 files)

Every change in `src/refinement_checker/` is strictly mechanical support for Rust MIR constructs present in `core::slice`, preserving sound refinement checking (verified by 5 anti-tampering negative tests in `../mod.rs-negative/verify.sh`):

| File | Change | Soundness Justification | Upstream PR |
|---|---|---|---|
| `src/refinement_checker/main.ml` | Pass `vf_bin_dir` / accept `--rustc-args` consistently (1 line). | CLI plumbing only. | [verifast#1083](https://github.com/verifast/verifast/pull/1083) |
| `src/refinement_checker/refinement_checker.ml` | `Rvalue::RawPtr`: check mutability equality and place refinement (`&raw const`/`&raw mut`). | Exact analog of `Rvalue::Ref`. | [verifast#1062](https://github.com/verifast/verifast/pull/1062) |
| `src/refinement_checker/refinement_checker.ml` | Const generic parameters, enum const arguments, `ConstArgHasType` and `TypeOutlives` clauses, `Self` in trait fn generics, `Tuple` reflexivity, and specialization closure check. | Checks exact structural equality of const parameters, enum discriminants, and trait clauses. | [verifast#1076](https://github.com/verifast/verifast/pull/1076), [verifast#1083](https://github.com/verifast/verifast/pull/1083) |
| `src/refinement_checker/refinement_checker.ml` | `ConstPtr` constant value comparison (4 lines). | Compares promoted constant addresses, mutability, and offsets structurally. | [verifast#1089](https://github.com/verifast/verifast/pull/1089) |
| `src/refinement_checker/refinement_checker.ml` | `PlaceElement::Index` (6 lines): compare the index local values via `values_equal env0 env1 v0 v1` when checking indexed place projections (`a[i]` in `reverse::revswap`). | Rejects index tampering (e.g. changing `a[i]` to `a[0]` fails negative test `rc_01_revswap_index_tamper`). | [verifast#1089](https://github.com/verifast/verifast/pull/1089) |
| `src/refinement_checker/stringifier.ml` | Update `Index _` pattern (1 line) and stringify the 8 unchecked/overflowing `BinOp` variants (8 lines). | Diagnostic pretty-printing only. | [verifast#1063](https://github.com/verifast/verifast/pull/1063), [verifast#1087](https://github.com/verifast/verifast/pull/1087) |

### 2.2 `01-verifast-frontend-and-core.patch` (+1,543 / -280 across 12 files)

| Files | Feature / Bug Fix | Soundness Justification | Upstream PR |
|---|---|---|---|
| `vf_mir.capnp`, `vf_mir_exporter/src/lib.rs`, `vf_mir_translator.ml`, `rust_parser.ml`, `verifast1.ml` | Const generic parameters (`const N: usize`, `[T; N]` length, `int_of_const(typeid(N))`, `sizeof_array` / `alignof_array` axioms). | Encodes exact Rust layout rules `sizeof([T; N]) == N * sizeof(T)` and `alignof([T; N]) == alignof(T)`. | [verifast#1048](https://github.com/verifast/verifast/pull/1048) |
| `vf_mir_translator.ml`, `rust_parser.ml` | Raw slice pointers (`*[T]`, `*mut [T]`) and `SliceTypeExpr` / `StaticArrayTypeExpr` / `RustRefTypeExpr` in type interpretations and `ptr::from_raw_parts` casts. | Models fat slice pointers as `(data, len)` matching Rust's pointer metadata model. | [verifast#1061](https://github.com/verifast/verifast/pull/1061) |
| `vf_mir.capnp`, `vf_mir_exporter/src/lib.rs`, `vf_mir_translator.ml`, `verifast1.ml` | Unchecked arithmetic (`AddUnchecked`, `SubUnchecked`, `MulUnchecked`, `ShlUnchecked`, `ShrUnchecked`), overflowing binops (`AddWithOverflow`, `SubWithOverflow`, `MulWithOverflow`), and Rust shift semantics (no C integer promotion; requires `0 <= rhs < bit_width(lhs)`). | Enforces Rust's exact shift-amount UB check and overflow preconditions. | [verifast#1063](https://github.com/verifast/verifast/pull/1063), [verifast#1087](https://github.com/verifast/verifast/pull/1087) |
| `vf_mir_exporter/src/preprocessor.rs`, `vf_mir_exporter/src/lib.rs`, `vf_mir_translator.ml`, `verifast1.ml` | Preserve contracts across macro-generated items and fix generic predicate constructor resolution. | Frontend parsing and typing only. | [verifast#1074](https://github.com/verifast/verifast/pull/1074) |
| `ast.ml`, `ast_aux.ml`, `ocaml_expr_of_ast.ml`, `rust_parser.ml`, `vf_mir_exporter/src/lib.rs`, `vf_mir_translator.ml`, `verifast1.ml` | Sized associated-type projections (`<I as SliceIndex<[T]>>::Output`, `<F as FnOnce<Args>>::Output`), `type_proj_def`, and `Self` in inherent impls (`impl<T, const N: usize> [[T; N]]`). | Normalizes associated type projections strictly according to `rustc` trait impl definitions. | [verifast#1075](https://github.com/verifast/verifast/pull/1075), [verifast#1088](https://github.com/verifast/verifast/pull/1088) |
| `verifast1.ml` | Guard `0 < sizeof(S)` vs `0 <= sizeof(S)` for ZST and opaque Rust structs. | Fixes an unsoundness in stock 26.10 where ZST structs (e.g. `PhantomData`, zero-sized generic `T`) got `0 < sizeof(S)`. | [verifast#1084](https://github.com/verifast/verifast/pull/1084) |
| `vf_mir_translator.ml`, `vfconsole/vfconsole.ml` | Include `std/lib.rsspec` in `-extern_spec` header dependencies in `vf_mir_translator.ml` (2 lines) and guard missing source paths in `vfconsole.ml` `code_snippet_of_loc` (`try readFile path1 with Sys_error _ -> ""`, 1 line). | Allows external `.rsspec` files without editing stock `bin/rust/` and prevents error-formatter crashes on synthetic sysroot paths. | [verifast#1085](https://github.com/verifast/verifast/pull/1085) |
| `verifast.ml` (+3/-2), `verify_expr.ml` (+11/-4) | Preserve whole-array `StaticArrayType` points-to chunks when consuming `[I; N]` value parameters (`get_disjoint_unchecked_mut`) and unfold `EqConstraint` in `is_lifetime`. | Prevents unsound splitting or spurious lookup failures on Rust by-value array parameters. | [verifast#1086](https://github.com/verifast/verifast/pull/1086) |
| `vf_mir_translator.ml`, `verifast1.ml` | (1) Promoted const-ref implicit reborrow (`produce_const_ref` -> `reborrow_ref`) and scope-checked inferred lifetime resolution (`can_resolve_inferred_lifetime`). (2) `PlaceElement::Index` translation (`a[i]` in `revswap`). (3) `Rvalue::RawPtr` and inline `const { ... }` items (`align_to_offsets`). | Frontend/type-elaboration fixes only; zero verification conditions are weakened. | [verifast#1089](https://github.com/verifast/verifast/pull/1089), [verifast#1090](https://github.com/verifast/verifast/pull/1090) |

## 3. `verified/std_extra.rsspec` Audit (728 Lines)

Because stock `bin/rust/` is left unmodified, missing Rust standard-library specs and foundational Rust memory-model axioms live in `verified/std_extra.rsspec` (passed via `-extern_spec std=verified/std_extra.rsspec`). All compound lemmas (array splitting/joining, chunk conversions, `copy_within` overlap algebra, functional rotation equivalence, byte-to-`MaybeUninit<usize>` array conversions) are **fully proved** in `verified/lib.rs` (1,633 lines of machine-checked ghost lemmas, zero bodyless lemmas).

The trusted axioms and external function contracts in `verified/std_extra.rsspec` fall into 5 auditable groups:

### 3.1 Fixed-Size Array Ownership & Layout (`[T; N]`)
- `Array_own<T, N>`, `Array_share<T, N>`, `Array_full_borrow_content<T, N>` (predicates defining RustBelt ownership, sharing, and full-borrow content of `[T; N]` via `Array_elems` / `array_share`).
- `Array_elems_Array_of_elems`, `Array_elems_length`: bijection between `[T; N]` values and length-`N` element lists.
- `array_type_layout`, `type_size_align_multiple`, `ptr_add_array_elem`, `align_pow2_div`: Rust ABI guarantees (`size_of::<[T; N]>() == N * size_of::<T>()`, `align_of::<[T; N]>() == align_of::<T>()`, `size_of::<T>() % align_of::<T>() == 0`, power-of-two alignment divisibility).
- `array_share_ref_init`, `begin_local_array_share`, `end_local_array_share`, `array_local_shared_nth`: RustBelt shared-borrow creation/destruction for a local `[I; N]` (used by `get_disjoint_unchecked_mut` and `get_disjoint_check_valid`).

### 3.2 Slice Pointer Metadata & Bounds
- `slice_share_valid`, `slice_mut_valid`, `slice_array_valid`: strictly ownership-gated (`[_]array_share`, `full_borrow(_, <[T]>.full_borrow_content)`, `[?f]array`) Rust slice-reference validity invariants (`0 <= len`, `len * size_of::<T>() <= isize::MAX`, non-null aligned base pointer within allocation limits; corresponds to upstream `verifast/verifast#1050` because stock 26.10 `prelude_core.rsspec` omits these pure facts from `slice_share`/`slice_full_borrow_content`). Never callable on raw or null pointers.
- `ptr_thin_cast_strip_metadata`, `ptr_within_limits_subrange`, `ptr_within_limits_cast_u`: thin-pointer metadata stripping and pointer-within-limits subrange/cast monotonicity (explicitly requiring `pointer_within_limits(p) == true` and `p != 0`).
- `create_slice_ref_mut`: fat-pointer mutable-reference creation analog of stock `create_ref_mut`.
- `close_ref_own_unsized`, `close_ref_mut_own_unsized`, `close_tuple_1_own`, `close_tuple_2_own`, `close_tuple_3_own`, `Option_own_None`, `Option_own_Some`, `Range_own_close`, `is_Send_slice_ref`, `array_share_mono`: standard RustBelt ownership constructors/monotonicity for unsized references, tuples, `Option`, and `Range` not yet declared in stock 26.10 `bin/rust/`.

### 3.3 Core / Std External Function Contracts
Contracts for functions implemented outside `core::slice/{mod,raw,rotate}.rs` (compiled into `libcore_noslice.rlib`):
- `core::ptr`: `swap`, `swap_nonoverlapping`, `copy`, `align_offset`, `const_ptr::cast_array`, `mut_ptr::cast_array`, `mut_ptr::write`, `mut_ptr::add`/`sub` thin/fat helpers.
- `core::intrinsics`: `exact_div`, `unchecked_sub`, `unchecked_mul`, `select_unpredictable`.
- `core::num`: `usize::checked_mul`, `usize::unchecked_mul`, `usize::is_multiple_of`, `usize::saturating_sub`.
- `core::ops` / `core::iter`: `Range<usize>`, `RangeTo<usize>`, `RangeBounds`, `Iterator::next`, `Enumerate`, `FnMut::call_mut`, `Clone::clone`, `PartialEq::eq` (for `Ordering`).
- `core::mem`: `swap`, `MaybeUninit::{uninit, as_mut_ptr, assume_init}`, `SizedTypeProperties::IS_ZST`.
- `core::ub_checks`: `check_language_ub`, `check_library_ub`, `maybe_is_aligned_and_not_null`, `is_valid_allocation_size`, `maybe_is_nonoverlapping`.
- `core::slice::index::SliceIndex` and `core::slice::GetDisjointMutIndex` trait contracts (`slice_index_in_bounds`, `slice_index_overlapping`, `slice_disjoint_rem`, `slice_borrow_to_disjoint_rem`, `slice_disjoint_rem_drop`, `slice_index_ptr`).

### 3.4 `Copy` Duplication, `align_to` / `as_simd` Transmute, and `rotate.rs` Byte-Reinterpretation Axioms
- `open_copy_array_share`, `close_copy_array_share`, `copy_own_dup`, `copy_own_drop`: for `T: Copy`, shared read access to an initialized array yields read-only `array<T>` permissions and `T`'s ownership is duplicable and droppable without running a destructor (used by `copy_from_slice` and `copy_within`).
- `align_to_share_sound<T, U>`, `align_to_mut_sound<T, U>`, `transmute_array_share`, `transmute_array_own_to_u`, `transmute_array_own_to_t`, `simd_align_to_share_sound`, `simd_align_to_mut_sound`: `align_to` and `align_to_mut` are unsafe precisely because transmuting arbitrary `T` to arbitrary `U` is only sound when the caller establishes bit-validity compatibility (`align_to_share_sound<T, U>()` / `align_to_mut_sound<T, U>()`). For `as_simd` / `as_simd_mut`, `simd_align_to_{share,mut}_sound` discharges this obligation given `T: SimdElement`, `Simd<T, LANES>: AsRef<[T; LANES]>`, and the runtime `assert_eq!(size_of::<Simd<T, LANES>>(), size_of::<[T; LANES]>())` (removing that assert is caught by negative test `vf_08_as_simd_skip_size_assert`).
- `MaybeUninit_of_u8s`, `u8s_to_MaybeUninit`, `MaybeUninit_to_u8s`, `rotate_buf_layout`: models Rust's documented validity invariant that `MaybeUninit<usize>` has no invalid bit patterns (including uninitialized/padding bytes), so an aligned `[MaybeUninit<u8>; size_of::<usize>()]` bijects losslessly with `MaybeUninit<usize>`. Used exclusively by `ptr_rotate`'s word-rotation fast path (`verified/slice/rotate.rs`); the multi-element array lift (`u8s_to_array_mu`, `array_mu_to_u8s`) is proved by induction in `verified/lib.rs`.

## 4. Standalone Compilation Shims & `//~allow_dead_code`

- `build-sysroot.sh` compiles an isolated `libcore_noslice.rlib` from the pinned toolchain's `rust-src` (demoting `core`'s inherent `[T]` methods to `pub(crate)` to avoid E0034 ambiguity with our local `slice` module, and exposing crate-internal `ptr::align_offset`, `ub_checks::*`, and `RangeInclusive::{start, end}` fields). Zero files in `library/` are touched.
- Out-of-scope sibling modules (`ascii.rs`, `cmp.rs`, `index.rs`, `memchr.rs`, `sort.rs`, `specialize.rs`) are minimal compilation shims (identical between `original/` and `verified/`). `slice/iter.rs` provides the verified `Iter::new` constructor needed by `slice::iter`.
- `//~allow_dead_code` appears ONLY on:
  1. `assert_unsafe_precondition!` runtime check branches in `verified/lib.rs`, `verified/slice/raw.rs`, and `verified/slice/mod.rs` (which are compiled out when `-C debug-assertions=off` or statically discharged by function preconditions when `-C debug-assertions=on`).
  2. The two `debug_assert!` expansions in `reverse::revswap` (`if cfg!(debug_assertions) { assert!(...); }`), following the exact pattern in `verifast-proofs/alloc/raw_vec/mod.rs` so both `debug-assertions=on` and `debug-assertions=off` verify without `-allow_dead_code`.

## 5. Honest Caveats

1. **Unwind paths (`-ignore_unwind_paths`)**: Following `verifast-proofs/alloc/collections/linked_list.rs` and `verifast-proofs/alloc/raw_vec/mod.rs`, VeriFast is invoked with `-ignore_unwind_paths`. Functions that call user closures (`binary_search_by`, `partition_dedup_by`) or panicking guards (`assert!`, `expect`) are verified for all non-unwinding executions; panic-safety of `partition_dedup_by` on closure unwind (via its `Drop` guard `FillGapOnDrop`) is not verified under `-ignore_unwind_paths`.
2. **Concrete `SliceIndex` / `GetDisjointMutIndex` implementations**: `get_unchecked`, `get_unchecked_mut`, `get_disjoint_unchecked_mut`, `get_disjoint_mut`, and `get_disjoint_check_valid` are verified generically against abstract `SliceIndex<[T]>` and `GetDisjointMutIndex` trait contracts in `std_extra.rsspec`. Verifying the concrete trait impls in `library/core/src/slice/index.rs` is outside Challenge 17's target list (`doc/src/challenges/0017-slice.md` lists only `library/core/src/slice/mod.rs`).
3. **Target architecture**: Verified for `x86_64-unknown-linux-gnu` (LP64, 64-bit `usize`/`isize`).
4. **Upstream VeriFast patches**: Two local patches (`+1,543/-280` for VeriFast core/frontend and `+70/-18` for `refinement-checker`) are built reproducibly on top of pinned 26.10 (`f76012fb`). Thirteen upstream PRs (`verifast/verifast#1048`, `#1061`, `#1062`, `#1063`, `#1074`, `#1075`, `#1076`, `#1083` through `#1090`, all with regression tests) cover the entire `refinement-checker` patch and virtually the entire frontend/core patch (leaving only small glue like inline `const { ... }` items in `align_to_offsets`).
