# Verification of `alloc::collections::VecDeque` with VeriFast (Challenge 25)

With certain [caveats](#caveats), this proof establishes unbounded, fully generic (`T`, `A: Allocator`, arbitrary capacity/head/length, including zero-sized types) memory safety and semantic well-typedness for **40 of the 43** functions required by [Challenge 25](../../../../doc/src/challenges/0025-vecdeque.md) (`library/alloc/src/collections/vec_deque/mod.rs`, tracking issue `#286`), together with `VecDeque::drop`, `<VecDeque<T, A> as IndexMut<usize>>::index_mut`, and the supporting `Drain` iterator/drop operations (`Drain::{new, as_slices, size_hint, next, next_back}`, `join_head_and_tail_wrapping__VeriFast_wrapper`, `drain_drop_finish_tail__VeriFast_wrapper`).

The 3 remaining Challenge 25 functions (`write_iter`, `write_iter_wrapping`, `resize_with`) are **not** verified and are explicitly excluded below because they rely on iterator/closure traits (`core::iter::{Enumerate, Take, repeat_with}`, `FnMut() -> T` closure body verification) that stock VeriFast 26.10 does not yet model.

## Architecture & Upstream Attribution

This proof follows the 3-copy architecture established by Challenge 19 (`verifast-proofs/alloc/raw_vec/mod.rs/`, PR #422) and builds on top of:
- Stock **VeriFast 26.10** (MIT license) and its bundled `alloc` staging files (especially `raw_vec/mod.rs` and `vec/mod.rs` conventions).
- `verifast-proofs/alloc/raw_vec/mod.rs/` (Challenge 19, PR #422): `sync_raw_vec.py` reproducibly generates `verified/raw_vec_mod.rs` from `verifast-proofs/alloc/raw_vec/mod.rs/verified/mod.rs`, adding `RawVec*_meta_share_` (for covariant `Drain` metadata sharing) and replacing Ch. 19's two `assume(false)` lines in `RawVecInner_own_mono`/`RawVec_mono` with structural `upcast` assumptions (`verifast#610`). `verify.sh` checks `python3 sync_raw_vec.py --check` on every run.
- **Zero edits to `library/`**: `original/` stores verbatim copies of the 5 files from `library/alloc/src/` (`collections/vec_deque/{mod.rs, drain.rs, iter.rs, iter_mut.rs}` and `raw_vec/mod.rs`), verified by `diff` in `verify.sh`.
- **Full two-step refinement chain**:
  1. `refinement-checker` checks `with-directives/` vs `verified/` (every code-structuring rewrite needed for ghost annotations preserves semantics).
  2. `refinement-checker --ignore-directives` checks `original/` vs `with-directives/` (no unintended non-directive changes relative to `library/alloc/src/`).
- **Non-vacuity & negative suite**:
  - `client_nonvacuity.rs` (0 `assume`, 0 `assume_correct`) exercises all 40 verified targets starting from `VecDeque::new_in(alloc)` across contiguous, genuinely wrapped, generic ZST (`size_of::<T>() == 0`), concrete `VecDeque<(), A>`, and unsafe contract clients (8 client functions, 654 statements verified).
  - `../mod.rs-negative/verify.sh` runs 20 automated checks covering positive controls, 4 genuine 1-line UB mutants (each rejected by **both** VeriFast and `refinement-checker`), 3 vacuity mutants (`req false` / `VecDeque_own := false` failing in clients), 2 `assert false` consistency checks, and 4 ZST-soundness checks (including `assert false` and `assert size_of::<T>() > 0` failing **after** pushing 4 ZST elements inside the `size_of::<T>() == 0` branch).

## Challenge 25 Function Coverage (40 / 43 Verified)

### Unsafe Functions (11 / 13 Verified)

| # | Function | Status | Notes |
|---|----------|--------|-------|
| 1 | `push_unchecked` | **Verified** | Contract enforces `len < cap`, writes element at logical `tail`, preserves ring invariant |
| 2 | `buffer_read` | **Verified** | Reads initialized slot at `off < cap` from `array_at_lft` |
| 3 | `buffer_write` | **Verified** | Writes initialized `T` to uninitialized slot at `off < cap` |
| 4 | `buffer_range` | **Verified** | Computes wrapped/contiguous `(Range<usize>, Range<usize>)` split |
| 5 | `copy` | **Verified** | Overlapping `ptr::copy` inside ring buffer with byte-level provenance preservation |
| 6 | `copy_nonoverlapping` | **Verified** | Disjoint `ptr::copy_nonoverlapping` inside ring buffer |
| 7 | `wrap_copy` | **Verified** | 3-case wrapped copy parameterized by lifetime-pinned `wrap_copy_keep(k, ks, kl)` |
| 8 | `copy_slice` | **Verified** | Copies `&[T]` into contiguous ring slice at wrapped offset `dst` |
| 9 | `write_iter` | **Excluded (Day-0 NO-GO)** | Requires `core::iter::Enumerate` / `Iterator::next` generic iterator contracts unsupported in stock VeriFast 26.10 |
| 10 | `write_iter_wrapping` | **Excluded (Day-0 NO-GO)** | Requires `core::iter::{Take, Enumerate}` generic iterator contracts unsupported in stock VeriFast 26.10 |
| 11 | `handle_capacity_increase` | **Verified** | Re-establishes ring invariant across all 3 physical layouts after `RawVec::grow` |
| 12 | `from_contiguous_raw_parts_in` | **Verified** | Validates alignment/allocation/range preconditions including ZST `cap == usize::MAX` |
| 13 | `abort_shrink` | **Verified** | Safely moves wrapped/out-of-bounds tail back before shrinking fails |

### Safe Abstractions (29 / 30 Verified)

| # | Function | Status | Notes |
|---|----------|--------|-------|
| 14 | `get` | **Verified** | Shared borrow to logical element via `VecDeque_share` |
| 15 | `get_mut` | **Verified** | Exclusive borrow to logical element via `VecDeque_full_borrow_content` |
| 16 | `swap` | **Verified** | In-place swap of two logical indices (including `i == j` and wrapped positions) |
| 17 | `reserve_exact` | **Verified** | Delegates to `try_reserve_exact` + `handle_reserve` |
| 18 | `reserve` | **Verified** | Delegates to `try_reserve` + `handle_reserve` |
| 19 | `try_reserve_exact` | **Verified** | `RawVec::try_reserve_exact` + `handle_capacity_increase` on growth |
| 20 | `try_reserve` | **Verified** | `RawVec::try_reserve` + `handle_capacity_increase` on growth |
| 21 | `shrink_to` | **Verified** | Moves elements into `[0..new_cap)` then shrinks via `RawVec::shrink_to_fit` / `abort_shrink` |
| 22 | `truncate` | **Verified** | Shortens `len` and drops removed tail via verified `drop_with_dropper__VeriFast_wrapper` |
| 23 | `as_slices` | **Verified** | Returns two disjoint shared slices `(front, back)` over `ring_buf` |
| 24 | `as_mut_slices` | **Verified** | Returns two disjoint mutable slices `(front, back)` over `ring_buf` |
| 25 | `range` | **Verified** | Returns `Iter<'a, T>` over arbitrary `R: RangeBounds<usize>` |
| 26 | `range_mut` | **Verified** | Returns `IterMut<'a, T>` over arbitrary `R: RangeBounds<usize>` |
| 27 | `drain` | **Verified** | Returns `Drain<'a, T, A>` backed by covariant `RawVec*_meta_share_` + full `Drain` methods |
| 28 | `pop_front` | **Verified** | Reads `head`, increments wrapped `head`, decrements `len` |
| 29 | `pop_back` | **Verified** | Decrements `len`, reads new `tail` |
| 30 | `push_front` | **Verified** | Grows if full, decrements wrapped `head`, writes slot |
| 31 | `push_back` | **Verified** | Delegates to `push_back_mut` |
| 32 | `insert` | **Verified** | Delegates to `insert_mut` (shortest-side shift via `wrap_copy`) |
| 33 | `remove` | **Verified** | Shortest-side shift via `wrap_copy`, handles contiguous & wrapped layouts |
| 34 | `split_off` | **Verified** | Allocates new deque with `Allocator::clone`, transfers `[at..len)` |
| 35 | `append` | **Verified** | Reserves capacity and copies both slices of `other` into `self` |
| 36 | `retain_mut` | **Verified** | In-place compaction calling `F: FnMut(&mut T) -> bool` on every element |
| 37 | `grow` | **Verified** | Doubles capacity (or allocates initial capacity) + `handle_capacity_increase` |
| 38 | `resize_with` | **Excluded (Day-0 NO-GO)** | Uses `core::iter::repeat_with` closure iterator + `write_iter` (closure body verification unsupported in VeriFast 26.10) |
| 39 | `make_contiguous` | **Verified** | Linearizes wrapped buffer into single contiguous `&mut [T]` slice |
| 40 | `rotate_left` | **Verified** | Dispatches to `rotate_left_inner` / `rotate_right_inner` |
| 41 | `rotate_right` | **Verified** | Dispatches to `rotate_right_inner` / `rotate_left_inner` |
| 42 | `rotate_left_inner` | **Verified** | Shifts smaller half around ring boundary or delegates to slice rotation when full/contiguous |
| 43 | `rotate_right_inner` | **Verified** | Symmetric right rotation handling full, contiguous, and wrapped layouts |

Additional verified supporting functions: `VecDeque::{new_in, with_capacity_in, with_capacity_zeroed_in, capacity, len, is_empty, is_full, head, tail, ptr, to_physical_idx, wrap_add, wrap_sub, count_tail_run, is_contiguous, slice_ranges, buffer_as_slice, buffer_as_mut_slice, push_back_mut, insert_mut, drop}`, `<VecDeque<T, A> as IndexMut<usize>>::index_mut`, `Drain::{new, as_slices, size_hint, next, next_back}`, `drop_with_dropper__VeriFast_wrapper`, `join_head_and_tail_wrapping__VeriFast_wrapper`, `drain_drop_finish_tail__VeriFast_wrapper`.

## Tour of the Ring-Buffer Invariant

`VecDeque<T, A>` stores `{ head: WrappedIndex, len: usize, buf: RawVec<T, A> }`. Its ownership predicate is factored into two layers:

1. **Metadata (`VecDeque_`)**: asserts `RawVec(t, v.buf, alloc_id, ptr, cap)`, `head == v.head.0`, `len == v.len`, `len <= cap`, `cap == 0 ? head == 0 : head < cap`, and for ZSTs (`size_of::<T>() == 0`) `cap == usize::MAX`.
2. **Buffer contents (`ring_buf`)**: asserts `array_at_lft_(alloc_id.lft, ptr, cap, ?slots)`, `ring_slots_valid(slots, cap, head, len, elems) == true`, and `foreach(elems, own::<T>(t))`.
   - `ring_slots_valid` handles both **contiguous** (`head + len <= cap`: initialized slots at `[head .. head + len)`) and **wrapped** (`head + len > cap`: initialized slots at `[head .. cap)` and `[0 .. head + len - cap)`) layouts uniformly with zero case explosion.
   - **ZST soundness**: `array_at_lft_` for `size_of::<T>() == 0` never fabricates overlapping full points-to permissions at the same address; all element ownership lives in `foreach(elems, own::<T>(t))`.

For `Drain<'a, T, A>`, `RawVec*_meta_share_` splits read-only metadata (`ptr`, `cap`, allocator provenance) from exclusive buffer ownership during the drain borrow, while `Drain::drop` restores `head`, `len`, and the untouched head+tail elements into the source `VecDeque` via `join_head_and_tail_wrapping__VeriFast_wrapper` and `drain_drop_finish_tail__VeriFast_wrapper`.

## Caveats

All trusted assumptions and tool limitations in this proof are listed exhaustively below for auditing.

### 1. VeriFast Command-Line Flags & Target Architecture

- `-skip_specless_fns`: VeriFast skips functions without `req`/`ens` annotations (including the 3 excluded Challenge 25 functions `write_iter`, `write_iter_wrapping`, `resize_with`, unstable `Drain::allocator`, and unverified standard trait impls such as `Clone`/`Debug`/`PartialEq`).
- `-ignore_unwind_paths`: Unwind/panic paths (including unwind-only drop guards such as `Guard::drop` in `retain_mut` and `DropGuard::drop` in `drain.rs` when `Drop::drop` panics) are not verified.
- `-allow_assume`: Enables the audited `assume(...)` statements and `assume_correct` wrappers enumerated in Sections 2–4 below. **There are zero `assume(false)` statements anywhere in this proof**, and **`-ignore_ref_creation` is NOT used**.
- `-extern_spec slice_iter_spec=slice_iter_spec.rsspec`: Supplies 3 narrow `Send` / subtype-monotonicity lemmas for opaque `std::slice::{Iter, IterMut}` (see Section 4).
- `-allow_dead_code -focus ...` (Step 6 non-vacuity clients and `mod.rs-negative/` only): Used exclusively to verify `client_nonvacuity.rs` and individual negative mutants without modifying the main `verify.sh` Step 5 full-crate run (`9,351 statements verified`).
- **Target architecture & config**: Results hold for `x86_64-unknown-linux-gnu (LP64)` under `rustc +nightly-2026-09-25 --edition 2024` (default cfg, without `debug_assertions`).

### 2. Exhaustive Inventory of `assume(...)` Sites (41 total, 0 `assume(false)`)

Every `assume(...)` site falls into one of four narrow categories:

1. **Rust well-formedness implied bounds (`&'a mut VecDeque<T, A>` implies `'a: A`, `k: T`, `k: A`) — 8 sites** (identical to upstream VeriFast 26.10 `vec/mod.rs:855`):
   - `verified/vec_deque_mod.rs`: lines `938` (`VecDeque_share_full`), `6429`, `8281`, `8733`, `9494`, `9656`, `10003`, `11230`.
2. **Subtype monotonicity (`upcast` / byte-representation preservation under `T0 <: T1`, `A0 <: A1`, cf. [verifast#610](https://github.com/verifast/verifast/issues/610)) — 29 sites**:
   - `verified/vec_deque_mod.rs`: lines `434`–`437` (`VecDeque_own_mono`, 4 sites).
   - `verified/raw_vec_mod.rs`: lines `203`–`204` (`RawVecInner_own_mono`, 2 sites) and `972`–`975` (`RawVec_mono`, 4 sites) — replacing Ch. 19's two `assume(false)` sites.
   - `verified/drain.rs`: lines `684`–`732` (`Drain_own_mono`, 17 sites).
   - `verified/iter.rs`: line `55` (`Iter_own_mono`, 1 site).
   - `verified/iter_mut.rs`: line `55` (`IterMut_own_mono`, 1 site).
3. **`Send` propagation for generic fields — 3 sites**:
   - `verified/vec_deque_mod.rs`: line `4134` (`Dropper_send`: `is_Send(typeid(T)) == true`).
   - `verified/iter.rs`: line `40` (`Iter_send`: `is_Send(typeid(std::slice::Iter<'a, T>)) == true`).
   - `verified/iter_mut.rs`: line `40` (`IterMut_send`: `is_Send(typeid(std::slice::IterMut<'a, T>)) == true`).
4. **Fat-pointer slice metadata non-none — 1 site**:
   - `verified/vec_deque_mod.rs`: line `4231` (`Dropper_own_mono`: `(s as pointer).metadata != pointer_metadata_none` for `*mut [T]`).

### 3. Exhaustive Inventory of `assume_correct` Sites (34 total)

All `assume_correct` annotations are 1-line trusted specifications for `core`/primitive/trait operations missing from VeriFast 26.10's `std/lib.rsspec`, plus 1 inherited from Ch. 19 (`RawVecInner::reserve`):

- **`verified/vec_deque_mod.rs` (27 sites, all 1-line `*_VeriFast_wrapper` functions)**:
  - Primitive `usize` / `cmp`: `usize_wrapping_add`, `usize_abs_diff`, `usize_unchecked_sub`, `cmp_min_usize` (lines `3752`, `3760`, `3768`, `3776`).
  - `WrappedIndex` newtype operators: `WrappedIndex_eq`, `WrappedIndex_lt_usize`, `WrappedIndex_le_usize`, `WrappedIndex_add_usize`, `shrink_tail_outside` (lines `3792`, `3800`, `3808`, `3822`, `3842`).
  - `Option` / `mem` / `ptr` / `Allocator`: `Option_expect_usize`, `Option_expect_ref_mut`, `mem_forget`, `ptr_swap`, `Allocator_clone` (lines `3830`, `3981`, `3850`, `3858`, `3973`).
  - Slice / range / tuple helpers: `slice_split_at`, `slice_range`, `slice_ranges_full` (1-line specialization of verified `VecDeque::slice_ranges` to `RangeFull`), `make_slice_pair`, `make_mut_slice_pair`, `make_range_pair`, `slice_iter`, `slice_iter_mut`, `slice_get_unchecked_mut_from`, `slice_rotate_left`, `slice_rotate_right`, `slice_from_raw_parts_mut_at_lft` (lines `3784`, `3874`, `3892`, `3906`, `3920`, `3933`, `3945`, `3957`, `3965`, `4031`, `4039`, `4054`).
  - Closure invocation: `call_pred__VeriFast_wrapper` calling `FnMut(&mut T) -> bool` in `retain_mut` (line `3989`).
- **`verified/drain.rs` (4 sites, all 1-line wrappers)**:
  - `nonnull_from_mut`, `needs_drop`, `range_clone`, `make_size_hint_pair` (lines `419`, `428`, `437`, `446`).
- **`verified/raw_vec_mod.rs` (3 sites)**:
  - `RawVecInner::reserve` (line `3157`, inherited from Ch. 19 due to nested `fn do_reserve_and_handle` limitation in VeriFast).
  - `TryReserveError_kind__VeriFast_wrapper` (line `3876`, 1-line accessor).
  - `Allocator_grow_preserving__VeriFast_wrapper` (line `3910`, 1-line `alloc.grow` wrapper asserting Rust's documented prefix-preservation postcondition `take(old_layout.size(), new_bs) == bs`, which VeriFast 26.10's `std/lib.rsspec` omits).

### 4. External Spec, Specless Drop Forwarders, & Tool Quirks

- **`slice_iter_spec.rsspec`**: Stock VeriFast 26.10 (`bin/rust/std/lib.rsspec:780-782`) declares opaque `std::slice::{Iter, IterMut}` without `send`/`own_mono` lemmas. `slice_iter_spec.rsspec` provides 3 narrow lemmas (`slice_iter_send`, `slice_iter_own_mono`, `slice_iter_mut_own_mono`) used solely inside `verified/{iter.rs, iter_mut.rs}`.
- **Specless `Drop` forwarders**: Because `Dropper::drop`, `Drain::drop`, and `DropGuard::drop` wrap `ptr::drop_in_place` / unwind-guarded cleanup on raw slices, their core memory-safety logic is verified in explicit helper functions (`drop_with_dropper__VeriFast_wrapper`, `join_head_and_tail_wrapping__VeriFast_wrapper`, `drain_drop_finish_tail__VeriFast_wrapper`) checked by both VeriFast and `refinement-checker`.
- **Staged `boxed/iter.rs(37)` SourceMap adjustment**: `stage_alloc.py` comments out one `#[rustc_do_not_const_check]` line in VeriFast's staged `boxed/iter.rs` (outside `vec_deque/` and `raw_vec/`) to avoid a `rustc` nightly-2026-09-25 SourceMap crash during crate loading.
- **Stock VeriFast 26.10 `()` (`std_tuple_0_`) size quirk**: In VeriFast 26.10's `prelude.rsspec:13`, concrete empty structs such as `()` (`struct std_tuple_0_ {}`) and `PhantomData<T>` receive C-style empty-struct `sizeof > 0` rather than `0`. Consequently, `client_nonvacuity.rs` and `mod.rs-negative/verify.sh` verify **both** concrete `VecDeque<(), A>` (`client_zst_unit`) **and** generic `T` inside `if core::mem::size_of::<T>() == 0` (`client_zst_generic`), where `size_of::<T>() == 0` holds, `cap == usize::MAX` is exercised, and both `//@ assert false;` and `//@ assert std::mem::size_of::<T>() > 0;` fail after 4 ZST pushes and bulk operations.
- **General VeriFast limitations**: As documented in [RawVec's README](../../raw_vec/mod.rs/README.md#caveats), VeriFast does not yet fully check Rust's Stacked/Tree Borrows aliasing model or custom type variance, and VeriFast itself (plus its prelude and `std/lib.rsspec`) is part of the trusted computing base.
