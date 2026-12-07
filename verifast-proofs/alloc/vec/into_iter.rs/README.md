# Verification of `Vec::IntoIter` with VeriFast (11 / 14 Challenge 24 targets refinement-checked)

With certain [caveats](#caveats) and conditional on the documented 1-line `core`
wrapper contracts listed in the [Trust Inventory](#trust-inventory), this proof proves
unbounded, polymorphic ownership and normal-path memory
[soundness](https://doc.rust-lang.org/nomicon/working-with-unsafe.html) of **11 of the 14**
Challenge 24 `alloc::vec::IntoIter<T, A>` target methods directly under `refinement-checker`
(`as_slice`, `as_mut_slice`, `forget_allocation_drop_remaining`, `into_vecdeque`, `next`,
`size_hint`, `advance_by`, `fold`, `__iterator_get_unchecked`, `next_back`,
`advance_back_by`) for **arbitrary element types `T`** (including non-power-of-two strides
such as `[u8; 3]`, arbitrary `Drop` implementations, over-aligned types, and aligned
zero-sized types across the full `0..=usize::MAX` length range), **arbitrary stateful
closures `F: FnMut(...)`**, and **arbitrary allocators `A: Allocator`** (including
non-`'static` allocators), for any iterator satisfying `<IntoIter<T, A>>.own`.

The remaining **3 of 14** `IntoIter` targets have documented VeriFast 26.10 limitations
(and are verified in the companion Kani suite `library/alloc/src/vec/verify_iter_spec.rs`):
1. `Iterator::try_fold<B, F, R>` — **only Kani checks the upstream `try_fold` body**;
   the VeriFast proof runs on a hand-desugared copy (`try_fold.patch`) and is extra
   evidence **not** tied to upstream code via `refinement-checker` (which hits
   `Failure("TODO: Alias")` on `R::Residual`).
2. `Drop::drop` (and nested `DropGuard::drop`) — **skipped by `-skip_specless_fns`**
   (no `//@ req`/`//@ ens` on `<IntoIter as Drop>::drop` or `<DropGuard as Drop>::drop`
   due to VeriFast 26.10 parser/prototype limits detailed in Section "Scope & Correspondence"
   #3); VeriFast verifies only the two component helpers (`drop_elements__VeriFast_wrapper`,
   inlined into `Drop::drop` by `refinement-checker`, and `dealloc_only`) plus their
   normal-path sequential composition `verify_into_iter_drop_composition__VeriFast_wrapper`.
3. `Iterator::next_chunk<const N: usize>` — rejected by VeriFast 26.10's MIR translator
   (`error: Todo: ConstKind::Param`).

## Proof Overview

### `RawVec`-Bridged Representation & Strict Provenance Invariant

Rather than abstracting away the backing allocation, `original/`, `with-directives/`,
`verified/`, and the staged `verified_try_fold/` bridge directly to the repository's
accepted Challenge 19 [`RawVec<T, A>` proof](../../raw_vec/mod.rs/):

- `original/into_iter.rs` is byte-for-byte identical to `library/alloc/src/vec/into_iter.rs`
  (enforced by `diff` in `verify.sh`), and `original/raw_vec.rs` is a relative symlink to
  `../../../raw_vec/mod.rs/original/raw_vec.rs` (enforced by `diff` against
  `library/alloc/src/raw_vec/mod.rs`). Both are compiled via `original/lib.rs`.
- At verification time, `verify.sh` stages `raw_vec.rs` into a temporary directory by
  applying `raw_vec_verified.patch` (`patch -F 0`) to accepted Ch. 19
  `../../raw_vec/mod.rs/verified/raw_vec.rs` (avoiding a checked-in 3,300-line duplicate).
  The patch contains **zero executable edits** (checked by `refinement-checker` against
  `with-directives/raw_vec.rs`), differing only in ghost-comment module-path adjustments
  for `--crate-name alloc`, verified ghost contracts on `RawVec::new()` and
  `RawVec::non_null(&self)`, and a verified non-ZST postcondition strengthening on
  `RawVec::from_nonnull_in` (`size_of::<T>() == 0 || capacity_ == capacity`).
- `IntoIter::dealloc_only`, `IntoIter::forget_remaining_elements_and_dealloc`,
  `IntoIter::forget_allocation_drop_remaining`, and `IntoIter::drop` execute the real
  `RawVec::new().non_null()` / `ManuallyDrop::take(&mut self.alloc)` ->
  `RawVec::from_nonnull_in` -> `RawVec::drop` -> `RawVecInner::deallocate` chains against
  the verified `RawVec` proof.

The ownership predicate `<IntoIter<T, A>>.own(t, it)` and shared predicate
`<IntoIter<T, A>>.share(k, t, l)` encode both layout regimes and Rust strict provenance:

- **Strict provenance invariant:**
  `(it.end as pointer) == pointer_ctor((it.ptr.as_ptr() as pointer).provenance, it.end as usize, pointer_metadata_none)`
  ensures `self.ptr.as_ptr() == self.end` if and only if `(ptr as usize) == (end as usize)`.
- **ZST regime (`size_of::<T>() == 0`):**
  `it.ptr == it.buf`, `it.ptr.as_ptr()` is aligned (`addr % align_of::<T>() == 0`, even
  while `it.end` may be arbitrarily misaligned after byte-level `wrapping_byte_sub`),
  `wrapping_sub_usize(it.end as usize, it.ptr.as_ptr() as usize) <= it.cap` with
  `it.cap == 0 || it.cap == usize::MAX`, and
  `array_at_lft(alloc_id.lft, it.ptr.as_ptr(), len, ?elems) &*& foreach(elems, own::<T>(t))`
  covering the full `0..=usize::MAX` length domain.
- **Non-ZST regime (`size_of::<T>() > 0`):**
  `IntoIter_non_zst_buf` partitions the `RawVec` allocation `buf[0..cap]` (with
  `cap * size_of::<T>() <= isize::MAX`) into three disjoint regions:
  1. `buf[0..adv]`: already-consumed prefix (`array_at_lft_`, uninitialized).
  2. `buf[adv..end_idx]`: live remaining elements (`array_at_lft` + `foreach(..., own::<T>(t))`),
     with `ptr == buf + adv` and `end == buf + end_idx` (non-null).
  3. `buf[end_idx..cap]`: already-consumed / spare suffix (`array_at_lft_`, uninitialized).
- **Shared observer state (`<IntoIter<T, A>>.share(k, t, l)`):**
  Combines `[_]IntoIter_share_(k, t, l, ptr, len)` (exposing `len`, `ptr`, alignment,
  non-nullness, `lifetime_inclusion(lft_of_type::<A>(), alloc_id.lft)`, and fractional
  `IntoIter_shared_alloc` over `alloc_block_in` for non-ZST `offset_from_unsigned` /
  `slice::from_raw_parts` witnesses) with `[_]array_share::<T>(k, t, ptr, len)` (per-element
  `<T>.share` produced via `array_at_lft_share_full`, matching VeriFast 26.10's `Vec::share`).

### Verified Functions & Type Obligations

Verified cleanly with **`0 errors found (3703 statements verified)`** in `verified/lib.rs`
(passing `refinement-checker` against `with-directives/lib.rs`) and **`0 errors found
(3858 statements verified)`** in staged `verified_try_fold/lib.rs` (adding `try_fold` and
`client_try_fold__VeriFast_wrapper`):

- **Type & variance obligations (`verified/into_iter.rs` & `verified/lib.rs`):**
  `IntoIter_send`, `IntoIter_sync`, `IntoIter_own_mono`, `IntoIter_share_mono`,
  `IntoIter_share_full`, `init_ref_IntoIter`, `IntoIter_share_val_fbc`,
  `init_ref_IntoIter_share_`, plus zero-`assume` `Global` and `TryReserveError`
  ownership/sharing obligations — all with **zero literal `assume(false)`** in authored files.
- **Slice views & raw slice helper:**
  - `IntoIter::as_slice` (returns `[_](<[T]>.share('a, t, result))`, discharging all
    documented `# Safety` preconditions of `core::slice::from_raw_parts`: non-null, aligned,
    `len * size_of::<T>() <= isize::MAX`, single live allocation via `IntoIter_shared_alloc`,
    and per-element `array_share`)
  - `IntoIter::as_mut_slice` (returns `full_borrow('a, <[T]>.full_borrow_content(t, result))`,
    converting `array_at_lft_fbc` to `slice_full_borrow_content` inductively via
    `full_borrow_at_lft_to_full_borrow` + RustBelt `full_borrow_combine`, preserving the
    ability to restore `<IntoIter<T, A>>.own` after arbitrary caller slice mutations)
  - `IntoIter::as_raw_mut_slice` (body verified without `assume_correct` via
    `as_raw_mut_slice_body__VeriFast_wrapper`, inlined by `refinement-checker`)
- **Cleanup, deallocation, `VecDeque` conversion, and `Drop`:**
  - `IntoIter::forget_allocation_drop_remaining` (calls `as_raw_mut_slice`, resets fields
    using verified accepted Ch. 19 `RawVec::new().non_null()`, restores valid empty
    `<IntoIter>.own` *before* panicking drop, then executes real unbounded `ptr::drop_in_place`)
  - `IntoIter::forget_remaining_elements`
  - `IntoIter::dealloc_only` (real `RawVec::from_nonnull_in` -> `RawVec::drop`)
  - `IntoIter::forget_remaining_elements_and_dealloc`
  - `IntoIter::into_vecdeque` (discharges every documented `# Safety` precondition of
    `VecDeque::from_contiguous_raw_parts_in`: `0 <= start <= end <= cap`,
    `start < cap || (start == 0 && cap == 0)`, `cap * size_of::<T>() <= isize::MAX`,
    `alloc_block_in`, and exact initialized/uninitialized subrange partition)
  - `Drop::drop` component helpers (**note: `<IntoIter as Drop>::drop` and nested
    `<DropGuard as Drop>::drop` themselves have no `//@ req`/`//@ ens` and ARE skipped
    by `-skip_specless_fns` — see Scope #3**): VeriFast verifies
    `drop_elements__VeriFast_wrapper` (inlined into `IntoIter::drop` by
    `refinement-checker`, executing real unbounded `ptr::drop_in_place(remaining)`),
    `self.0.dealloc_only()` (called by `DropGuard::drop`), and their normal-path sequential
    composition `verify_into_iter_drop_composition__VeriFast_wrapper`.
- **Core iteration, random access, and exact observers:**
  - `Iterator::next`
  - `DoubleEndedIterator::next_back`
  - `Iterator::size_hint`
  - `ExactSizeIterator::is_empty` + `verify_exact_size_len_from_size_hint__VeriFast_wrapper`
  - `Iterator::__iterator_get_unchecked` (proves `ptr.add(i)` bounds/alignment/live-range
    and `ptr.read()` under `i < len`, preserving `<IntoIter>.own`; **conditional** on a
    caller-supplied `dup_own_t<T>(own::<T>(t))` ownership-duplication witness because
    VeriFast 26.10 lacks a built-in `Copy` ownership-duplication axiom — discharged without
    `assume` for `T = u8` via `dup_own_u8` in `client_into_iter_get_unchecked_u8__VeriFast_wrapper`)
- **Unbounded folding loops & bulk advancement:**
  - `Iterator::fold<B, F>` (unbounded ZST + non-ZST loops concluding with verified
    `forget_remaining_elements_and_dealloc`)
  - `Iterator::try_fold<B, F, R>` (in staged `verified_try_fold/into_iter.rs` via
    `try_fold.patch`)
  - `Iterator::advance_by` and `DoubleEndedIterator::advance_back_by` (real unbounded
    `ptr::drop_in_place` + inductive `zst_array_at_lft_move`)
- **Non-vacuity client proofs (`verified/into_iter.rs`, `try_fold.patch`, `../into_iter.rs-negative/`):**
  Zero-`assume_correct` constructor `make_into_iter_1__VeriFast_wrapper` builds a real
  1-element `IntoIter<T, A>` from ordinary caller state (`<T>.own` and `<A>.own` — no
  `IntoIter` predicate in `req`) via verified `RawVec::with_capacity_in(1, alloc)` for both
  ZST and non-ZST `T`. Client proofs `client_into_iter_shared__VeriFast_wrapper`,
  `client_into_iter_ops__VeriFast_wrapper`, `client_into_iter_get_unchecked_u8__VeriFast_wrapper`,
  and `client_try_fold__VeriFast_wrapper` establish the precondition of and invoke all 17
  verified targets (`as_slice`, `size_hint`, `is_empty`, `as_mut_slice`, `next`, `next_back`,
  `advance_by`, `advance_back_by`, `forget_remaining_elements`,
  `forget_remaining_elements_and_dealloc`, `forget_allocation_drop_remaining`, `into_vecdeque`,
  `fold`, `__iterator_get_unchecked` at `T = u8` via `dup_own_u8`, `drop_elements`,
  `dealloc_only`, `verify_into_iter_drop_composition`, and `try_fold`). Companion negative
  suite `../into_iter.rs-negative/` verifies that redefining `<IntoIter>.own := false`,
  `IntoIter_own_len := false`, `IntoIter_raw_buf := false`, or `<IntoIter>.share := false`
  makes `verifast` fail (`Cannot prove condition. (Cannot prove false.)`).

## Scope & Correspondence (Reproduced VeriFast 26.10 Tool Boundaries)

1. **`original/into_iter.rs` vs `with-directives/into_iter.rs` (`with-directives.patch`):**
   Running `refinement-checker --ignore-directives original/lib.rs with-directives/lib.rs`
   fails in VeriFast 26.10 with `Fatal error: exception Failure("TODO: Alias")` on
   `Self::Item` in `fold` / `try_fold` / `__iterator_get_unchecked`, and
   `RawPtr: not yet supported` on `&raw const $place` in `non_null!`. Accordingly,
   `original/into_iter.rs` stays 100% byte-for-byte identical to
   `library/alloc/src/vec/into_iter.rs` (type-checked by `rustc +nightly-2026-09-25` in
   `verify.sh`), and `with-directives/into_iter.rs` applies only the small syntax/directive
   patch mechanically enforced against `with-directives.patch`:
   - `non_null!`: `&raw const $place` -> `&$place as *const *const $t` (all 6 sites access
     initialized, aligned `self.end: *const T` without conflicting mutable aliases).
   - `Self::Item` -> `T` in `fold`, `try_fold`, and `__iterator_get_unchecked` signatures
     (type alias identity inside `impl<T, A: Allocator> Iterator for IntoIter<T, A>`).
   - Standard VeriFast `/*@~mut@*/` directives on `advance_by`, `advance_back_by`, and the
     temporary `let /*@~mut@*/ rv = RawVec::new(); self.buf = rv.non_null();` in
     `forget_allocation_drop_remaining` (preserving exact evaluation and drop order).
2. **`try_fold.patch` (hand-desugared `?`, NOT refinement-checked):**
   VeriFast 26.10's `refinement-checker` hits `Fatal error: exception Failure("TODO: Alias")`
   on `R::Residual` in `try_fold`'s `?` operator (`FromResidual::from_residual`). Therefore,
   `try_fold.patch` is a hand-desugared copy of `try_fold` using Rust's standard `Try` v2
   desugaring, staged from `verified/into_iter.rs` with `patch -F 0`, type-checked by
   `rustc +nightly-2026-09-25`, and verified by VeriFast — we explicitly do **not** claim
   automated MIR refinement checking for `try_fold`.
3. **Nested `DropGuard` and `ManuallyDrop<A>` in `IntoIter::drop` (`Drop::drop` skipped):**
   `<IntoIter<T, A> as Drop>::drop` and nested `<DropGuard<'_, T, A> as Drop>::drop`
   (`verified/into_iter.rs:3236-3257`) carry no `//@ req`/`//@ ens` and are **skipped**
   by `-skip_specless_fns` due to two reproduced VeriFast 26.10 limitations:
   - Adding `//@ req` on nested `impl Drop for DropGuard` inside `fn drop(&mut self)`
     causes VeriFast's preprocessor to emit `crate::VeriFast_ghost_command();` in an item
     position (`error: expected one of ->, where, or {, found keyword crate`).
   - Adding `//@ req`/`//@ ens` on outer `<IntoIter<T, A> as Drop>::drop` triggers
     `error: No matching heap chunks: own(A_typeid)(_t, alloc)` at `into_iter.rs:67`
     because VeriFast 26.10 erases `alloc: ManuallyDrop<A>` to `A` in `Drop::drop`'s
     prototype check, demanding `<A>.own(t, alloc)` after `dealloc_only` has legitimately
     taken and dropped `alloc` via `ManuallyDrop::take`.
   Accordingly, we do **not** claim `<IntoIter as Drop>::drop` or `<DropGuard as Drop>::drop`
   are directly verified by VeriFast; only the two helper halves (`drop_elements__VeriFast_wrapper`
   and `dealloc_only`) and their normal-path sequential composition
   (`verify_into_iter_drop_composition__VeriFast_wrapper`) are verified in VeriFast.

## Trust Inventory

### Inherited Trust (Accepted Challenge 19 `verifast-proofs/alloc/raw_vec/mod.rs`, PR `#422`) & VeriFast Prelude

| Item | Location | Dependency |
|---|---|---|
| `assume(false)` in `RawVec_own_mono` & `RawVecInner_own_mono` (2 sites) | `../../raw_vec/mod.rs/verified/raw_vec.rs:199, 751` | Inherited Ch. 19 variance obligations (`verifast#610`); not called by any `IntoIter` method |
| Ch. 19 `RawVec` / `RawVecInner` `assume_correct` wrappers & VeriFast `std/lib.rsspec` prelude | `raw_vec.rs`, VeriFast `std/lib.rsspec` | `dealloc_only`, `forget_remaining_elements_and_dealloc`, `forget_allocation_drop_remaining`, `fold`, `next_back`, `advance_back_by` |

### Newly Authored Trust (`0` literal `assume(false)` across all authored files)

| Item | Location | Dependency |
|---|---|---|
| `Box::from_raw_in` (`assume_correct` stub + bodyless `pred Box_in`) | `verified/lib.rs` | Reachable only from inherited `RawVec::into_box` (uncalled by `IntoIter`) |
| `VecDeque::from_contiguous_raw_parts_in` (`assume_correct` contract) | `verified/lib.rs` | Encodes the full documented `# Safety` contract of `library/alloc/src/collections/vec_deque/mod.rs:949-966`; discharged by `into_vecdeque` |
| `tuple_ext::close_tuple_2_own` & `tuple_ext::full_borrow_combine` | `tuple_ext.rsspec` | `close_tuple_2_own` mirrors `close_tuple_4_own` (`size_hint`); `full_borrow_combine` is RustBelt's standard `bor_combine` inverse of `full_borrow_split` (`as_mut_slice`) |
| 6 explicit `assume(...)` facts: `array_at_lft_own_mono` (`of_u8s_` byte preservation under subtyping, `verifast#610`), `IntoIter_send` (`is_Send`), `IntoIter_own_mono` (subtype layout identity, `verifast#610`), `IntoIter_sync` (`is_Sync`), and `lifetime_inclusion(k, lft_of_type::<A>())` in `IntoIter_share_full` / `as_mut_slice` (Rust `&'k IntoIter<T, A>` well-formedness, matching upstream VeriFast `Vec_share_full`) | `verified/into_iter.rs` | Type-system obligations + `&'a IntoIter<T, A>` outlives well-formedness |
| `std_ext.rsspec` (`trait Try { type Output; type Residual; }`) | `std_ext.rsspec` | Type declarations only (0 lemmas, 0 assumptions); `verified_try_fold` only |
| 1-line `core` wrappers (`*_VeriFast_wrapper`, inlined by `refinement-checker`): `ManuallyDrop::take`, `wrapping_byte_sub`, `cast_mut`, `cast::<T>().cast_mut()`, `ptr_eq_end`/`ptr_ne_end`, `non_null_from_end`, `addr`, `NonNull::dangling`, `NonNull::read` / `read_copy`, `NonZero::new(..).map_or`, `usize::min`, `slice::from_raw_parts` (full `# Safety` contract), `NonNull::add` / `offset_from_unsigned` / `const_ptr::offset_from_unsigned` (requiring `LiveSlot` / `LiveRange` / `LiveAddRange` / `LiveAllocSubrange`), `ExactSizeIterator::len` (backed by verified `verify_exact_size_len_from_size_hint`), `as_raw_mut_slice_call` (backed by verified `as_raw_mut_slice_body`), `call_fold` / `Try` v2 wrappers | `verified/into_iter.rs`, `try_fold.patch` | Primitives absent from VeriFast 26.10 `std/lib.rsspec` or `core::ops::Try` / `FnMut` boundaries |

## Caveats

1. **VeriFast flags:** Verified with `-skip_specless_fns -ignore_unwind_paths -allow_assume`:
   - `-skip_specless_fns`: Unspecified helper/non-target methods (such as `Clone`, `Debug`,
     `Default`, `next_chunk`, and `<IntoIter as Drop>::drop` / nested `<DropGuard as Drop>::drop`)
     are skipped by VeriFast; `next_chunk` is tested in Kani (`library/alloc/src/vec/verify_iter_spec.rs`,
     concrete `N in {0, 1, 2, 3, 4, 5, 8, 16}`).
   - `-ignore_unwind_paths`: Panic/unwind paths are **not** verified by VeriFast (normal-path
     ownership and memory safety only). Note that Kani runs with `-C panic=abort` and does not
     model unwinding either, so neither tool verifies panic/unwind safety (including `DropGuard`
     unwind execution).
2. **Zero-dependency `safety_stub.rs`:** `library/alloc/src/vec/into_iter.rs` imports
   `safety::requires` and uses `#[cfg_attr(all(kani, not(no_global_oom_handling)),
   safety::loop_invariant(...))]`; `verify.sh` compiles the 12-line pass-through
   `safety_stub.rs` proc-macro into `$STUB_DIR`.
3. **Target & tool soundness:** VeriFast verifies against the `rustc` target architecture
   and relies on VeriFast 26.10's symbolic execution engine and prelude specs.
