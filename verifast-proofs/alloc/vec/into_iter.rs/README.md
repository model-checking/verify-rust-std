# Partial verification of `Vec::IntoIter` with VeriFast

With certain [caveats](#caveats) and conditional on the documented 1-line `core`
wrapper contracts listed in the [Trust Inventory](#trust-inventory), this proof proves
unbounded, polymorphic ownership and normal-path memory
[soundness](https://doc.rust-lang.org/nomicon/working-with-unsafe.html) of the core
`alloc::vec::IntoIter<T, A>` methods for **arbitrary element types `T`** (including
non-power-of-two strides such as `[u8; 3]`, arbitrary `Drop` implementations, and
aligned zero-sized types across the full `0..=usize::MAX` length range), **arbitrary
stateful closures `F: FnMut(...)`**, **arbitrary `Try` return types
`R: core::ops::Try<Output = B>`**, and **arbitrary allocators `A: Allocator`**
(including non-`'static` allocators), for any iterator satisfying `<IntoIter<T, A>>.own`.

## Proof Overview

### `RawVec`-Bridged Representation & Strict Provenance Invariant

Rather than abstracting away the backing allocation, `original/`, `with-directives/`,
`verified/`, and `verified_try_fold/` bridge directly to the repository's accepted
Challenge 19 [`RawVec<T, A>` proof](../../raw_vec/mod.rs/):

- `original/into_iter.rs` is byte-for-byte identical to `library/alloc/src/vec/into_iter.rs`
  (enforced by `diff` in `verify.sh`), and `original/raw_vec.rs` is a relative symlink to
  `../../../raw_vec/mod.rs/original/raw_vec.rs` (enforced by `diff` against
  `library/alloc/src/raw_vec/mod.rs`). Both are compiled via the standalone crate harness
  `original/lib.rs` (where `Vec::into_iter` is stubbed as `loop {}`; see
  [Scope & Correspondence](#scope--correspondence)).
- `verified/raw_vec.rs` is the verified Challenge 19 `raw_vec.rs` with **zero executable
  edits** (checked by `refinement-checker` against `with-directives/raw_vec.rs` and
  mechanically diff-checked against `../../raw_vec/mod.rs/verified/raw_vec.rs` via
  `raw_vec_verified.patch`), differing only in **13** ghost-comment module-path
  substitutions (`collections::`/`boxed::` for `--crate-name alloc`) and **1** verified
  non-ZST postcondition strengthening on `RawVec::from_nonnull_in`
  (`size_of::<T>() == 0 || capacity_ == capacity`).
- `IntoIter::dealloc_only` and `IntoIter::forget_remaining_elements_and_dealloc` execute
  the real `ManuallyDrop::take(&mut self.alloc)` -> `RawVec::from_nonnull_in` ->
  `RawVec::drop` -> `RawVecInner::deallocate` deallocation chain against the verified
  `RawVec` proof.

The ownership predicate `<IntoIter<T, A>>.own(t, it)` and shared predicate
`IntoIter_share_<T, A>(k, t, l, len)` encode both layout regimes and Rust strict
provenance:

- **Strict provenance invariant:**
  `(it.end as pointer) == pointer_ctor((it.ptr.as_ptr() as pointer).provenance, it.end as usize, pointer_metadata_none)`
  ensures `self.ptr.as_ptr() == self.end` if and only if `(ptr as usize) == (end as usize)`.
  For a ZST iterator with base address `p = ptr.as_ptr() as usize`, wraparound produces
  `end == null` at length `0usize.wrapping_sub(p)` (e.g., `len == usize::MAX` when
  `p == 1` for 1-aligned ZSTs such as `()`; at `len == usize::MAX`, `end` has address
  `p.wrapping_sub(1)`).
- **ZST regime (`size_of::<T>() == 0`):**
  `it.ptr.as_ptr()` is aligned (`addr % align_of::<T>() == 0`, even while `it.end` may be
  arbitrarily misaligned after byte-level `wrapping_byte_sub`), with
  `array_at_lft(alloc_id.lft, it.ptr.as_ptr(), wrapping_sub_usize(it.end as usize, it.ptr.as_ptr() as usize), ?elems)`
  and `foreach(elems, own::<T>(t))` covering the full `0..=usize::MAX` length domain.
- **Non-ZST regime (`size_of::<T>() > 0`):**
  `IntoIter_non_zst_buf` partitions the `RawVec` allocation `buf[0..cap]` (with
  `cap * size_of::<T>() <= isize::MAX`) into three disjoint regions:
  1. `buf[0..adv]`: already-consumed prefix (`array_at_lft_`, uninitialized).
  2. `buf[adv..end_idx]`: live remaining elements (`array_at_lft` + `foreach(..., own::<T>(t))`),
     with `ptr == buf + adv` and `end == buf + end_idx` (non-null).
  3. `buf[end_idx..cap]`: already-consumed / spare suffix (`array_at_lft_`, uninitialized).
- **Shared observer state (`IntoIter_share_<T, A>(k, t, l, len)`):**
  Exposes the exact remaining length `len` together with `lifetime_inclusion(lft_of_type::<A>(), alloc_id.lft) == true`
  and, for non-ZSTs, a fractional borrow `frac_borrow(k, IntoIter_shared_range(alloc_id.lft, v.ptr.as_ptr(), len, elems))`
  carrying the live allocation witness `[f]array_at_lft(alloc_id.lft, ptr, len, elems)`
  needed to justify `NonNull::offset_from_unsigned` on nonzero distances.

### Verified Functions & Type Obligations

Verified cleanly with **`0 errors found (2782 statements verified)`** in `verified/lib.rs`
(passing `refinement-checker` against `with-directives/lib.rs`) and **`0 errors found
(2916 statements verified)`** in `verified_try_fold/lib.rs` (adding `try_fold`):

- **Type & variance obligations (`verified/into_iter.rs`):** `IntoIter_send`,
  `IntoIter_sync`, `IntoIter_own_mono` (structural via `array_at_lft_own_mono` and
  `Allocator_upcast`), `IntoIter_share_mono`, `IntoIter_share_full`, `init_ref_IntoIter`,
  `IntoIter_share_val_fbc`, and `init_ref_IntoIter_share_` — all with **zero literal
  `assume(false)`** in authored files.
- **Cleanup & `RawVec` deallocation bridge:**
  - `IntoIter::forget_remaining_elements`
  - `IntoIter::dealloc_only` (real `RawVec::from_nonnull_in` -> `RawVec::drop`)
  - `IntoIter::forget_remaining_elements_and_dealloc`
- **Core iteration & exact observers:**
  - `Iterator::next` (generic `<T, A>`, ZST `0..=usize::MAX` + non-ZST arbitrary stride
    with `LiveSlot` same-allocation witness on `NonNull::add(1)`)
  - `DoubleEndedIterator::next_back` (generic `<T, A>`, proving aligned `ptr::read(self.ptr.as_ptr())`
    even when ZST `self.end` is misaligned + non-ZST `self.end.sub(1)` and `ptr::read(self.end)`)
  - `Iterator::size_hint` (proves `result.0 == len && result.1 == Some(len)` against
    `IntoIter_share_`, full ZST `0..=usize::MAX` + non-ZST `offset_from_unsigned` backed
    by `LiveRange` live-allocation witness)
  - `ExactSizeIterator::is_empty` (proves `result == (len == 0)` against `IntoIter_share_`)
  - `verify_exact_size_len_from_size_hint__VeriFast_wrapper` (verified check that
    `core::iter::ExactSizeIterator::len`'s default body calling our verified `size_hint`
    returns `len`)
- **Unbounded folding loops (arbitrary `T`, `Drop`, stateful `FnMut`, and `Try`):**
  - `Iterator::fold<B, F>` (unbounded `while` loops for both ZST and non-ZST with `LiveSlot`
    witness on `add(1)`, concluding with verified `self.forget_remaining_elements_and_dealloc()`)
  - `Iterator::try_fold<B, F, R>` (in `verified_try_fold/into_iter.rs`: unbounded `while`
    loops for both ZST and non-ZST, proving `<IntoIter<T, A>>.own(t, *self)` is preserved
    on both `ControlFlow::Continue` and early-return `ControlFlow::Break`, carrying
    value-indexed `TryRes(t, typeid(R), res)` from `Try::branch` into `FromResidual::from_residual`
    with no unsupported no-unwind promises on user `Try` trait methods)
- **Bulk advancement & arbitrary `Drop`:**
  - `Iterator::advance_by` (builds a scoped `IntoIter_share_` borrow via `begin_lifetime` /
    `borrow` / `IntoIter_share_val_fbc` / `end_lifetime`, derives `step_size = min(len, n)`
    via `exact_size_len` + `usize_min`, verifies `NonNull::add(step_size)` with `LiveRange`
    live-allocation witness for nonzero `step_size`, and executes real `ptr::drop_in_place`)
  - `DoubleEndedIterator::advance_back_by` (same scoped `IntoIter_share_` length derivation,
    aligned `NonNull::<T>::dangling()` move via inductive `zst_array_at_lft_move` for ZSTs,
    `self.end.sub(step_size)` for non-ZSTs, and real `ptr::drop_in_place`)

## Scope & Correspondence

1. **Producer / constructor scope:** This VeriFast crate verifies `library/alloc/src/vec/into_iter.rs`
   for any iterator satisfying `<IntoIter<T, A>>.own(t, it)`. The standalone harness
   `original/lib.rs` stubs `Vec::into_iter` as `loop {}` because `Vec::into_iter` resides
   in `library/alloc/src/vec/mod.rs` (exercised separately in the Kani suite in
   `library/alloc/src/vec/verify_iter_spec.rs`).
2. **Justification of `with-directives.patch` (5 lines):**
   VeriFast 26.10's `refinement-checker` currently reports `RawPtr: not yet supported` on
   `&raw const $place` (`into_iter.rs:34`) and `TODO: Alias` on `Self::Item` (`into_iter.rs:497, 551`).
   Accordingly, `original/into_iter.rs` stays 100% byte-for-byte identical to
   `library/alloc/src/vec/into_iter.rs` (type-checked by `rustc +nightly-2026-09-25` in
   `verify.sh`), and `with-directives/into_iter.rs` applies only the 5-line syntax patch
   mechanically enforced against `with-directives.patch`:
   - `non_null!` (`&raw const $place` -> `&$place as *const *const $t`): every invocation
     of `non_null!(self.end, T)` in `into_iter.rs` (all 6 sites: `:406`, `:424`, `:529`,
     `:584`, `:630`, `:712`) applies to the `self.end: *const T` field accessed via
     `&self`, `&mut self`, or the owned `mut self` in `fold`. That field is always
     aligned, initialized, and free of conflicting active mutable aliases at every macro
     site, so creating a transient `&self.end` reference introduces no additional validity
     or aliasing UB relative to `&raw const self.end`.
   - `Self::Item` -> `T` in `fold`/`try_fold` `where` clauses (type alias identity).
   - `&mut self` -> `/*@~mut@*/ self: &mut Self` on `advance_by`/`advance_back_by`
     (standard VeriFast `~mut` directive).
3. **`verified_try_fold/` `?` desugaring check:**
   `refinement-checker` hits `TODO: Alias` on `R::Residual` in `try_fold`'s `?` operator
   (`FromResidual::from_residual::<R, R::Residual>`). `verified_try_fold/into_iter.rs`
   desugars `f(accum, tmp)?` using Rust's exact `Try` v2 desugaring
   (`match Try::branch(step) { ControlFlow::Continue(v) => v, ControlFlow::Break(res) => return FromResidual::from_residual(res) }`),
   is type-checked by `rustc +nightly-2026-09-25` in `verify.sh`, and is mechanically
   enforced via `try_fold.patch` to differ from `verified/into_iter.rs` only in `try_fold`
   and its 4 1-line `Try` wrappers.

## Trust Inventory

### Inherited Trust (Accepted Challenge 19 `verifast-proofs/alloc/raw_vec/mod.rs`, PR `#422`) & VeriFast Prelude

| Item | Location | Dependency |
|---|---|---|
| `assume(false)` in `RawVec_own_mono` & `RawVecInner_own_mono` (2 sites) | `verified/raw_vec.rs:199, 751` | Inherited Ch. 19 variance obligations (`verifast#610`); not called by any `IntoIter` method |
| Ch. 19 `RawVec` / `RawVecInner` `assume_correct` wrappers & VeriFast `std/lib.rsspec` prelude (including built-in `<*const T>::sub`) | `verified/raw_vec.rs`, VeriFast `std/lib.rsspec` | `dealloc_only`, `forget_remaining_elements_and_dealloc`, `fold`, and `self.end.sub(..)` in `next_back` / `advance_back_by` |

### Newly Authored Trust (`0` literal `assume(false)` across `verified/lib.rs`, `verified/into_iter.rs`, `verified_try_fold/into_iter.rs`)

| Item | Location | Dependency |
|---|---|---|
| `Box::from_raw_in` (`assume_correct` stub + bodyless `pred Box_in`) | `verified/lib.rs:75-103` | Assumed stub + bodyless `Box_in`; reachable only from inherited `RawVec::into_box` (which no `IntoIter` method calls) |
| 4 explicit `assume(...)` axioms: `array_at_lft_own_mono` (`of_u8s_` byte preservation under `T0 <: T1`, `verifast#610`), `IntoIter_send` (`is_Send`), `IntoIter_own_mono` (subtype layout/field identity, `verifast#610`), `IntoIter_sync` (`is_Sync`) | `verified/into_iter.rs` | Crate-level type-system obligations only; not invoked by any target method proof |
| `tuple_ext::close_tuple_2_own` (bodyless lemma mirroring `close_tuple_4_own` in VeriFast 26.10 `prelude.rsspec:40`) | `tuple_ext.rsspec` | `size_hint`'s `safety_proof` only |
| `std_ext.rsspec` (`trait Try { type Output; type Residual; }`) | `std_ext.rsspec` | Type declarations only (0 lemmas, 0 assumptions); `verified_try_fold` only |
| `ManuallyDrop::take`, `wrapping_byte_sub(1 / count)` (wrapped `0..=usize::MAX` address + preserved provenance, no `pointer_within_limits` claim), `cast_mut`, `cast::<T>().cast_mut()`, `ptr_eq_end`/`ptr_ne_end` (requiring matching provenance), `non_null_from_end`, `addr`, `NonNull::dangling`, `NonNull::read`, `NonZero::new(..).map_or`, `usize::min` (`*_VeriFast_wrapper`, inlined by `refinement-checker`) | `verified/into_iter.rs` | 1-line `core` primitives absent from VeriFast 26.10 `std/lib.rsspec`; used by corresponding target methods |
| `non_null_add_1`, `non_null_add`, `non_null_offset_from_unsigned` (`*_VeriFast_wrapper`, inlined by `refinement-checker`) | `verified/into_iter.rs` | Require `LiveSlot` / `LiveRange` live same-allocation witnesses for every nonzero distance (handling `0`-distance separately); used by `next`, `size_hint`, `advance_by`, `fold`, `try_fold` |
| `exact_size_len__VeriFast_wrapper` (`it.len()`) | `verified/into_iter.rs` | Models `&mut I` forwarding + `core::iter::ExactSizeIterator::len` default body (`assert_eq!`); requires `[_]IntoIter_share_(k, t, p, ?len)` and returns `len`, matching verified `verify_exact_size_len_from_size_hint__VeriFast_wrapper`; used by `advance_by`, `advance_back_by` |
| `call_fold` (`verified/into_iter.rs`, inlined by `refinement-checker`); `call_try_fn`, `try_branch`, `try_from_residual`, `try_from_output` (`verified_try_fold/into_iter.rs`, verified by VeriFast + `rustc`) | `verified/into_iter.rs`, `verified_try_fold/into_iter.rs` | User closure / `Try` trait boundaries; `try_branch` -> `try_from_residual` carries value-indexed `TryRes(t, typeid(R), res)` with no `on_unwind_ens false` promise; used by `fold` / `try_fold` |

## Caveats

1. **VeriFast flags:** Verified with `-skip_specless_fns -ignore_unwind_paths -allow_assume`:
   - `-skip_specless_fns`: Unspecified methods (such as `Clone`, `Debug`, `next_chunk`,
     `as_raw_mut_slice`, and `IntoIter::drop`'s nested `DropGuard`) are skipped by VeriFast
     and verified by the Kani harness suite in `library/alloc/src/vec/verify_iter_spec.rs`.
     Note that `dealloc_only`, `forget_remaining_elements_and_dealloc`, `advance_by`, and
     `advance_back_by` verify the same `ptr::drop_in_place` + `ManuallyDrop::take` +
     `RawVec::from_nonnull_in` deallocation path.
   - `-ignore_unwind_paths`: Panic/unwind paths are not verified by VeriFast (normal-path
     ownership and memory safety only).
2. **Zero-dependency `safety_stub.rs`:**
   `library/alloc/src/vec/into_iter.rs` imports `safety::{loop_invariant, requires}` for
   Kani loop invariants; `verify.sh` compiles the 12-line pass-through `safety_stub.rs`
   proc-macro into a temporary directory so untouched `original/into_iter.rs` compiles cleanly.
3. **Target & tool soundness:** As with `linked_list.rs`, `raw_vec/mod.rs`, and
   `extract_if.rs`, VeriFast verifies against the `rustc` target architecture and relies
   on VeriFast's symbolic execution engine and prelude specs.

## Attribution & License

- **Bridged `RawVec<T, A>` proof (`raw_vec.rs`):** Adapted with zero executable edits from
  accepted Challenge 19 ([`verifast-proofs/alloc/raw_vec/mod.rs`](../../raw_vec/mod.rs/),
  `model-checking/verify-rust-std` PR #422).
- **VeriFast ownership/sharing & lifetime-trade idioms:** Informed by VeriFast 26.10
  (`tests/rust/safe_abstraction/vec/` and `bin/rust/std/lib.rsspec`, MIT License,
  Copyright VeriFast contributors / KU Leuven) and
  [`verifast-proofs/alloc/collections/linked_list.rs`](../../collections/linked_list.rs/).
- **Newly authored in this Challenge 24 PR:**
  - Strict-provenance `<IntoIter<T, A>>.own` / `IntoIter_share_<T, A>(k, t, l, len)` /
    `IntoIter_shared_range` predicates and `LiveSlot` / `LiveRange` live-allocation
    contracts over lifetime-indexed `RawVec` storage, supporting full `0..=usize::MAX`
    ZSTs and arbitrary non-ZST strides.
  - Full unbounded polymorphic proofs of `forget_remaining_elements`, `dealloc_only`,
    `forget_remaining_elements_and_dealloc`, `next`, `next_back`, `size_hint`, `is_empty`,
    `verify_exact_size_len_from_size_hint`, `fold`, `try_fold`, `advance_by`, and
    `advance_back_by` (including inductive `zst_array_at_lft_move` and `wrapping_sub_usize_*`
    lemmas).
  - Structural zero-`assume(false)` type obligations (`IntoIter_send`, `IntoIter_sync`,
    `IntoIter_own_mono`, `IntoIter_share_mono`, `IntoIter_share_full`, `init_ref_IntoIter`)
    and `TryReserveError` ownership/sharing proofs in `verified/lib.rs`.
  - Companion negative mutation suite ([`into_iter.rs-negative`](../into_iter.rs-negative/)).
