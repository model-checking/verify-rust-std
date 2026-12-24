# Verification of `Vec` Iterator Specialization (`spec_from_iter_nested.rs`, `spec_from_iter.rs`, `spec_extend.rs`) with VeriFast

With certain [caveats](#caveats) and conditional on the documented contracts listed in the
[Trust Inventory](#trust-inventory), this proof proves unbounded, polymorphic ownership
and normal-path memory [soundness](https://doc.rust-lang.org/nomicon/working-with-unsafe.html)
of all **4 generic iterator-specialization Challenge 24 targets** (plus the default
`SpecExtend<T, I>` and `SpecFromIter<T, I>` fallbacks and real unbounded
`Vec::extend_desugared` / `Vec::append_elements` / `Vec::reserve` / `RawVec::reserve`
chains) for **arbitrary element types `T`** (ZST and non-ZST, arbitrary alignment,
arbitrary `Drop`), **arbitrary iterators `I: Iterator<Item = T>`**, and **arbitrary
allocators `A, A1, A2: Allocator`**:

1. `<Vec<T> as SpecFromIterNested<T, I>>::from_iter` (default `I: Iterator<Item = T>`) —
   unrolls the first element via `Vec::with_capacity` + `ptr::write` + `set_len(1)`, then
   delegates to `SpecExtend` -> real unbounded `Vec::extend_desugared` loop backed by real
   Ch. 19 `RawVec::reserve`.
2. `<Vec<T> as SpecFromIter<T, I>>::from_iter` (default `I: Iterator<Item = T>`) —
   delegates to `SpecFromIterNested::from_iter`.
3. `<Vec<T> as SpecFromIter<T, IntoIter<T>>>::from_iter` — proves buffer reuse for both
   unadvanced (`!has_advanced`) and advanced (`has_advanced`, handling both non-overlapping
   `adv >= len` and overlapping `adv < len` `ptr::copy` + `Vec::from_parts`), and the
   non-reuse fallback via `Vec::new()` + `SpecExtend<T, IntoIter<T>>`.
4. `<Vec<T, A1> as SpecExtend<T, IntoIter<T, A2>>>::spec_extend` — proves bulk copy via
   `Vec::append_elements` (backed by real `Vec::reserve` -> `RawVec::reserve`) followed by
   real `IntoIter::forget_remaining_elements_and_dealloc` on the live `IntoIter_raw_buf`.
5. `<Vec<T, A> as SpecExtend<&'a T, slice::Iter<'a, T>>>::spec_extend` (`T: TrivialClone`)
   — proves bulk copy of `'a`-borrowed slice elements via `Vec::append_elements` using an
   explicit RustBelt semantic witness (`trivial_clone_ext.rsspec`) for the `unsafe trait
   core::clone::TrivialClone` safety contract (`library/core/src/clone.rs:269-271`).
6. `<Vec<T, A> as SpecExtend<T, I>>::spec_extend` (default `I: Iterator<Item = T>`) and
   real unbounded `Vec::extend_desugared` loop (no stubbing of `extend_desugared` or
   `reserve`).

## Proof Overview

- **Zero duplicated upstream modules & verbatim pinning:** `original/{spec_extend,spec_from_iter,spec_from_iter_nested}.rs`
  are byte-for-byte identical to `library/alloc/src/vec/{spec_extend,spec_from_iter,spec_from_iter_nested}.rs`
  (enforced by `diff` in `verify.sh`), and 8 of the 14 non-stub `Vec` methods in `original/lib.rs`
  (`new`, `new_in`, `with_capacity_in`, `capacity`, `reserve`, `append_elements`,
  `append_elements_unreserved`, `extend_desugared`) are mechanically pinned verbatim via
  `diff -u` against `library/alloc/src/vec/mod.rs` in `verify.sh` (the remaining 6 tiny
  accessors `with_capacity`, `from_parts`, `from_parts_in`, `as_mut_ptr`, `set_len`, `len`
  differ only by omitting `ub_checks::assert_unsafe_precondition!` or comments/constness). `into_iter.rs`
  and `raw_vec.rs` are staged at verification time from `../into_iter.rs/` and accepted
  Ch. 19 `../../raw_vec/mod.rs/` using zero-fuzz (`patch -F 0`) patches.
- **Byte-preserving `RawVec::reserve` (`raw_vec_reserve.patch` + `raw_vec_with_directives.patch`):**
  Extends accepted Ch. 19 `raw_vec.rs` with verified specs for `RawVec::reserve` ->
  `RawVecInner::reserve` -> `do_reserve_and_handle` -> `grow_amortized` -> `finish_grow`
  establishing `capacity0 <= capacity1`, `len + additional <= capacity1`, and element-byte
  preservation `take(capacity0, vs1) == vs0` across `Allocator::grow`.
  **Disclosed non-directive patch:** `raw_vec_with_directives.patch` moves nested
  `unsafe fn do_reserve_and_handle` out of `RawVecInner::reserve` to module scope so
  VeriFast 26.10 can parse its `//@ req`/`//@ ens` specification (causing
  `refinement-checker --ignore-directives` between full `original/` and `with-directives/`
  to report `FnDef raw_vec::RawVecInner::<A>::reserve::do_reserve_and_handle` vs
  `raw_vec::do_reserve_and_handle`). **Disclosed trust assumption:**
  `raw_vec_reserve.patch:119` assumes `Allocator::grow` preserves the prefix bytes
  (`assume(take(capacity0 * elem_layout.size(), new_bs) == bs0)`), absent from VeriFast
  26.10's `std/lib.rsspec`.
- **Verified cleanly:**
  - `verifast`: **`0 errors found (4861 statements verified)`** (with `verify.sh` enforcing
    `>= 4500` verified statements and `No refinement errors found`, including the zero-`assume_correct`
    non-vacuity client proofs `client_spec_iter__VeriFast_wrapper` and
    `client_spec_iter_slice_u8__VeriFast_wrapper`, which start from ordinary caller state with
    no `<Vec>.own` or `<IntoIter>.own` in `req`, construct real `Vec` and `IntoIter` objects via
    `Vec::new()`, `Vec::new_in(alloc)`, and `into_iter::make_into_iter_1__VeriFast_wrapper`, and
    call all 6 verified targets; companion negative suite `../spec_iter.rs-negative/` verifies
    that redefining `<Vec>.own := false`, `Vec_parts := false`, `<IntoIter>.own := false`, or
    `TrivialClone_slice_pre := false` makes `verifast` fail with `Cannot prove condition. (Cannot prove false.)`).
  - `refinement-checker`: **`No refinement errors found`** between staged
    `with-directives/lib.rs` and staged `verified/lib.rs`, AND
    `refinement-checker --ignore-directives` passes across all three `spec_*.rs` files
    (`original/spec_{extend,from_iter,from_iter_nested}.rs` -> `with-directives/spec_*.rs`).
  - `with-directives-spec_extend.patch` and `with-directives-spec_from_iter.patch` contain
    **only** standard VeriFast `/*@~mut@*/` directives (2 each; `spec_from_iter_nested.rs`
    requires 0 directives and is symlinked directly to `original/spec_from_iter_nested.rs`).

## Trust Inventory

### Inherited Trust
- Accepted Ch. 19 `verifast-proofs/alloc/raw_vec/mod.rs` (`raw_vec.rs`), Ch. 24
  `verifast-proofs/alloc/vec/into_iter.rs` (`into_iter.rs`, `tuple_ext.rsspec`), and
  VeriFast 26.10's built-in `std/lib.rsspec` prelude.

### Newly Authored Trust (`0` literal `assume(false)` across all authored files)

| Item | Location | Justification |
|---|---|---|
| `Allocator::grow` prefix-byte preservation (`assume(take(capacity0 * elem_layout.size(), new_bs) == bs0)`) | `raw_vec_reserve.patch` (`finish_grow`) | Documented postcondition of `core::alloc::Allocator::grow` (`library/core/src/alloc/mod.rs`: old bytes `[0..min(old, new))` are preserved); absent from VeriFast 26.10's `std/lib.rsspec` `Allocator::grow` spec |
| `std_ext.rsspec`: `usize::saturating_add`, `core::intrinsics::assume` | `std_ext.rsspec` | Standard library items absent from VeriFast 26.10's `std/lib.rsspec` (exact equivalents of `checked_add` and `core::hint::assert_unchecked`) |
| `trivial_clone_ext.rsspec`: `is_TrivialClone`, `trivial_clone_slice_frac` | `trivial_clone_ext.rsspec`, `verified/lib.rs` (`append_elements`), `verified/spec_extend.rs` | RustBelt semantic witness for `unsafe trait core::clone::TrivialClone` (`library/core/src/clone.rs:269-271`: bitwise copying a `&'a T` yields an owned `T`), analogous to VeriFast's built-in `is_Send`/`is_Sync` + `Send::send`/`Sync::sync` axioms. Declares **zero** custom close-token predicates: `trivial_clone_slice_frac` produces VeriFast's built-in RustBelt `frac_borrow(k, mk_array::<T>(...))`, which `Vec::append_elements` opens and closes using VeriFast's built-in `open_frac_borrow` / `close_frac_borrow` lemmas **only after** `self.reserve(other.len())` has returned (closed immediately after `append_elements_unreserved`'s `ptr::copy_nonoverlapping`), so no allocator or user callback executes while the fractional slice borrow is open. Because VeriFast 26.10 lacks trait-bound reflection for `TrivialClone`, `impl<'a, T: 'a, A: Allocator> SpecExtend<&'a T, slice::Iter<'a, T>> where T: TrivialClone` bridges the bound via `assume(is_TrivialClone(typeid(T)) == true)`; `client_spec_iter_slice_u8__VeriFast_wrapper` discharges `is_TrivialClone(typeid(u8)) == true` directly from `is_TrivialClone_u8_def()` without `assume`, and `spec_extend_slice_body__VeriFast_wrapper` closes the concrete `TrivialClone_slice_pre` precondition predicate checked for non-vacuity by `mutant8` |
| `assume(lft_of_type::<Global>() == 'static)` | `verified/spec_from_iter.rs`, `verified/spec_from_iter_nested.rs` | `Global` is a zero-sized `'static` struct (no lifetime parameters) |
| `Vec_send`, `Vec_sync`, `Vec_own_mono` (`is_Send`/`is_Sync`/subtype layout) & `Vec_share_full` (`lifetime_inclusion(k, lft_of_type::<A>())`) | `verified/lib.rs` | Standard VeriFast RustBelt container type obligations (matching upstream VeriFast `Vec` proof and `into_iter.rs`) |
| 1-line `*_VeriFast_wrapper` helpers (inlined by `refinement-checker`): `iter_size_hint_lower` (uses RustBelt shared-reference contract `[_](<I>.share('a, t, it))` via `share_full_borrow` + `init_ref_share` + `borrow_end`, allowing legal interior mutability such as `Cell` inside `size_hint(&self)`), `spec_extend_call`, `spec_from_iter_nested_call`, `nonnull_ne`, `into_iter_len`, `into_iter_len_md` (requires full allocation provenance `alloc_block_in(alloc_id, md.buf.as_ptr() as *u8, allocLayout)` + `0 <= adv <= end_idx <= md.cap` + `ptr == buf + adv` + `end == buf + end_idx`), `vec_spec_extend_into_iter`, `slice_iter_as_slice`, `into_iter_as_slice_raw` (pure fat-pointer projection `(ptr, len)` with zero custom postcondition predicates; `<IntoIter>.own` is opened and `IntoIter_raw_buf` closed directly in verified `spec_extend_into_iter_body__VeriFast_wrapper`) | `verified/{lib,spec_extend,spec_from_iter}.rs` | Bridge `core` primitives absent from `std/lib.rsspec` or `fn_specializer` trait dispatch on specless local specialization traits; note `iter_next__VeriFast_wrapper` and `into_iter_md_{ptr,buf,cap}__VeriFast_wrapper` are fully verified without `assume_correct` |

## Caveats

1. **VeriFast flags:** Verified with `-skip_specless_fns -ignore_unwind_paths -allow_assume`.
   Non-target methods (`TrustedLen` specializations, `SpecExtend<&'a T, I>` default) and
   unwind paths are skipped in VeriFast; `TrustedLen` is outside Challenge 24's target list,
   and neither VeriFast (`-ignore_unwind_paths`) nor Kani (`-C panic=abort`) verifies
   panic/unwind safety.
2. **Debug-only `ub_checks::assert_unsafe_precondition!`:** Omitted from harness
   `Vec::{from_parts_in, set_len}` in `lib.rs` (matching `extract_if.rs/verified/lib.rs:463-468`),
   since VeriFast 26.10's `ub_checks() == false` axiom triggers dead-code errors inside
   `core/src/ub_checks.rs:77`. All upstream `spec_*.rs` files are verified untouched.
