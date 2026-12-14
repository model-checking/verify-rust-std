# Verification of `alloc::collections::VecDeque` (Challenge 25: 40/43 VeriFast + 3/43 Unbounded Kani = 43/43)

With certain [caveats](#caveats), this hybrid proof verifies **all 43 of the 43** functions required by [Challenge 25](../../../../doc/src/challenges/0025-vecdeque.md) (`library/alloc/src/collections/vec_deque/mod.rs`, tracking issue `#286`):
- **40 / 43 functions in stock VeriFast 26.10** (unbounded, truly generic `T` and `A: Allocator`, arbitrary capacity/head/length including ZSTs), together with:
  - `VecDeque::drop`, `<VecDeque<T, A> as IndexMut<usize>>::index_mut`, and 28 additional verified `VecDeque` / `WrappedIndex` supporting methods and RC1-inlined body wrappers,
  - the full `Drain` iterator and all 5 RC1-inlined drop-body wrappers (`Drain::{new, as_slices, size_hint, next, next_back}`, `drain_drop_rem__VeriFast_wrapper`, `drain_drop_guard_rem__VeriFast_wrapper`, `drain_drop_guard_zst__VeriFast_wrapper`, `join_head_and_tail_wrapping__VeriFast_wrapper`, `drain_drop_finish_tail__VeriFast_wrapper`), and
  - the RC1-inlined `Dropper::drop` body (`dropper_drop_body__VeriFast_wrapper`).
- **3 / 43 remaining functions (`write_iter`, `write_iter_wrapping`, `resize_with`) in unbounded Kani 0.68.0** (`library/alloc/src/collections/vec_deque/mod.rs` structural contract attributes + `#[cfg(kani)] mod verify_ch25_kani` in `library/alloc/src/collections/vec_deque/spec_extend.rs`, 26 harnesses across `()`, `Align16Zst`, `u8`, `bool`, `u64`, `Align16(u8)`, `TrackDrop(u8)`, and `[u8; 3]`, zero `#[kani::unwind]`, zero runtime-logic edits). Those 3 functions hit concrete stock VeriFast 26.10 / `refinement-checker` compiler walls documented in [Caveats §5](#5-hybrid-kani-targets--drop-wrapper-boundaries).

## Architecture & Upstream Attribution

This proof follows the 3-copy architecture established by Challenge 19 (`verifast-proofs/alloc/raw_vec/mod.rs/`, PR #422) and builds on top of:
- Stock **VeriFast 26.10** (MIT license) and its bundled `alloc` staging base (`$VERIFAST_HOME/tests/rust/safe_abstraction/vec/original/`, 70 `.rs` files, of which `stage_alloc.py` overlays the 5 tracked files below and injects 1 `assume_correct` spec on `alloc::handle_alloc_error` mirroring `std/lib.rsspec:1233`).
- `verifast-proofs/alloc/raw_vec/mod.rs/` (Challenge 19, PR #422): `sync_raw_vec.py` reproducibly generates `verified/raw_vec_mod.rs` from `verifast-proofs/alloc/raw_vec/mod.rs/verified/mod.rs`, adding ZST-safe `raw_vec::buf_mem<T>` (zero overlapping full permissions at ZST addresses), `RawVec*_meta_share_` (for covariant `Drain` metadata sharing), and replacing Ch. 19's two `assume(false)` lines in `RawVecInner_own_mono`/`RawVec_mono` with structural `upcast` assumptions (`verifast#610`). `verify.sh` checks `python3 sync_raw_vec.py --check` on every run.
- **Zero runtime-logic edits to `library/`**: `library/alloc/src/collections/vec_deque/mod.rs` adds only `#[safety::requires]`/`#[safety::ensures]`/`#[cfg_attr(kani, kani::modifies(...))]` attributes on `write_iter` and `write_iter_wrapping` (mirrored verbatim in `original/`, `with-directives/`, and `verified/` so `diff` stays 0 lines), and `library/alloc/src/collections/vec_deque/spec_extend.rs` adds only `#[cfg(kani)] mod verify_ch25_kani` (0 deletions in `library/`). `original/` stores verbatim copies of the 5 files from `library/alloc/src/` (`collections/vec_deque/{mod.rs, drain.rs, iter.rs, iter_mut.rs}` and `raw_vec/mod.rs`), verified by `diff` in `verify.sh`.
- **Full two-step refinement chain**:
  1. `refinement-checker` checks `with-directives/` vs `verified/` (every code-structuring rewrite and `*__VeriFast_wrapper` inlining preserves semantics).
  2. `refinement-checker --ignore-directives` checks `original/` vs `with-directives/` (zero unintended non-directive changes relative to `library/alloc/src/`).
- **Non-vacuity & negative suite**:
  - `client_nonvacuity.rs` (0 `assume`, 0 `assume_correct`) exercises all 40 verified targets and all 6 RC1-inlined Drop body wrappers starting from `VecDeque::new_in(alloc)` across contiguous, genuinely wrapped, generic ZST (`size_of::<T>() == 0`), concrete `VecDeque<(), A>`, unsafe contracts (including non-zero `copy_nonoverlapping` for both ZST overlap and non-ZST maybe-uninit slots), a `cap = 4 > 0` (`alloc_block_in`) witness for `from_contiguous_raw_parts_in`, and real `Drain`/`Dropper` states calling all 6 Drop body wrappers (12 client functions).
  - `../mod.rs-negative/verify.sh` runs **38 automated checks** asserting **substantive proof-failure diagnostics** (explicitly rejecting `No such function`, parse errors, and `0 statements verified`): 7 positive controls, 4 genuine 1-line UB mutants (each rejected by **both** VeriFast and `refinement-checker`), 10 vacuity mutants (`req false` / `VecDeque_own := false` failing in clients, including `from_contiguous_raw_parts_in` `cap > 0` and all 6 RC1-inlined Drop body wrappers), 2 `assert false` consistency checks, 6 planted `assert false` checks inside every RC1-inlined Drop body wrapper, and 5 ZST-soundness checks (including opening `ring_buf` + `raw_vec::buf_mem` immediately after `VecDeque::new_in` for generic ZST and confirming `assert false` fails).

## Challenge 25 Function Coverage (43 / 43 Verified: 40 VeriFast + 3 Unbounded Kani)

### Unsafe Functions (13 / 13 Verified: 11 VeriFast + 2 Unbounded Kani)

| # | Function | Status | Notes |
|---|----------|--------|-------|
| 1 | `push_unchecked` | **Verified** | Contract enforces `len < cap`, writes element at logical `tail`, preserves ring invariant |
| 2 | `buffer_read` | **Verified** | Reads initialized slot at `off < cap` from `points_to_at_lft` |
| 3 | `buffer_write` | **Verified** | Writes initialized `T` to uninitialized slot at `off < cap` |
| 4 | `buffer_range` | **Verified** | Computes raw `*mut [T]` slice pointer over physical range `range.start..range.end <= cap` |
| 5 | `copy` | **Verified** | Overlapping `ptr::copy` inside ring buffer with byte-level provenance preservation |
| 6 | `copy_nonoverlapping` | **Verified** | Disjoint (or ZST zero-byte-extent) maybe-uninit `ptr::copy_nonoverlapping` inside ring buffer |
| 7 | `wrap_copy` | **Verified** | 3-case wrapped copy parameterized by lifetime-pinned `wrap_copy_keep(k, ks, kl)` |
| 8 | `copy_slice` | **Verified** | Copies `&[T]` into contiguous ring slice at wrapped offset `dst` |
| 9 | `write_iter` | **Verified (Kani)** | Structural `#[safety::requires]`/`#[safety::ensures]` + `#[kani::proof_for_contract]` across `()`, `Align16Zst`, `u8`, `bool`, `u64`, `Align16(u8)`, `TrackDrop(u8)`, `[u8; 3]` + unstubbed exact-iterator & stub-refinement harness (`spec_extend.rs`) |
| 10 | `write_iter_wrapping` | **Verified (Kani)** | Structural `#[safety::requires]` (including `dst == self.to_wrapped_index(self.len)`) / `#[safety::ensures]` + `#[kani::proof_for_contract]` across all 8 shapes covering contiguous, wrapped, and partial-yield branches + `Guard::drop` (`spec_extend.rs`) |
| 11 | `handle_capacity_increase` | **Verified** | Re-establishes ring invariant across all 3 physical layouts after `RawVec::grow` |
| 12 | `from_contiguous_raw_parts_in` | **Verified** | Validates alignment/allocation/range preconditions including `cap > 0` (`alloc_block_in`) and ZST `cap == usize::MAX` |
| 13 | `abort_shrink` | **Verified** | Safely moves wrapped/out-of-bounds tail back before shrinking fails |

### Safe Abstractions (30 / 30 Verified: 29 VeriFast + 1 Unbounded Kani)

| # | Function | Status | Notes |
|---|----------|--------|-------|
| 14 | `get` | **Verified** | Shared borrow to logical element via `VecDeque_share` |
| 15 | `get_mut` | **Verified** | Exclusive borrow to logical element via `VecDeque_full_borrow_content` |
| 16 | `swap` | **Verified** | In-place swap of two logical indices (including `i == j`, ZST 0-byte swap, and wrapped positions) |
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
| 27 | `drain` | **Verified** | Returns `Drain<'a, T, A>` backed by covariant `RawVec*_meta_share_` + verified `Drain` methods & drop bodies |
| 28 | `pop_front` | **Verified** | Reads `head`, increments wrapped `head`, decrements `len` |
| 29 | `pop_back` | **Verified** | Decrements `len`, reads new `tail` |
| 30 | `push_front` | **Verified** | Delegates to `push_front_mut` |
| 31 | `push_back` | **Verified** | Delegates to `push_back_mut` |
| 32 | `insert` | **Verified** | Delegates to `insert_mut` (shortest-side shift via `wrap_copy`) |
| 33 | `remove` | **Verified** | Shortest-side shift via `wrap_copy`, handles contiguous & wrapped layouts |
| 34 | `split_off` | **Verified** | Allocates new deque with `Allocator::clone`, transfers `[at..len)` |
| 35 | `append` | **Verified** | Reserves capacity and copies both slices of `other` into `self` |
| 36 | `retain_mut` | **Verified** | In-place compaction calling `F: FnMut(&mut T) -> bool` on every element |
| 37 | `grow` | **Verified** | Doubles capacity (or allocates initial capacity) + `handle_capacity_increase` |
| 38 | `resize_with` | **Verified (Kani)** | Unbounded Kani harnesses across all 8 shapes (`()`, `Align16Zst`, `u8`, `bool`, `u64`, `Align16(u8)`, `TrackDrop(u8)`, `[u8; 3]`) covering shrink (`truncate` + `TrackDrop::drop`), unchanged, grow-in-place, and grow-reallocate + wrapped buffers (`spec_extend.rs`) |
| 39 | `make_contiguous` | **Verified** | Linearizes wrapped buffer into single contiguous `&mut [T]` slice |
| 40 | `rotate_left` | **Verified** | Dispatches to `rotate_left_inner` / `rotate_right_inner` |
| 41 | `rotate_right` | **Verified** | Dispatches to `rotate_right_inner` / `rotate_left_inner` |
| 42 | `rotate_left_inner` | **Verified** | Shifts smaller half around ring boundary or delegates to slice rotation when full/contiguous |
| 43 | `rotate_right_inner` | **Verified** | Symmetric right rotation handling full, contiguous, and wrapped layouts |

### Complete Inventory of Additional Verified Functions (42 across the 4 `vec_deque` files; 82 total verified functions)

- **`verified/vec_deque_mod.rs` (30 additional verified functions beyond the 40 required targets):**
  - `VecDeque` methods: `new_in`, `with_capacity_in`, `capacity`, `len`, `is_empty`, `is_full`, `is_contiguous`, `ptr`, `allocator`, `push_front_unchecked`, `push_front_mut`, `push_back_mut`, `insert_mut`, `wrap_add`, `to_wrapped_index`, `wrap_sub`, `slice_ranges`, `drop`.
  - Free / index / trait functions: `wrap_index`, `WrappedIndex::{from_arbitrary_number, add, sub, zero, abs_diff, as_index, is_zero}`, `<VecDeque<T, A> as IndexMut<usize>>::index_mut`.
  - Verified RC1-inlined helper/body wrappers (0 `assume_correct`): `append_copy_one__VeriFast_wrapper`, `drop_with_dropper__VeriFast_wrapper`, `dropper_drop_body__VeriFast_wrapper`.
- **`verified/drain.rs` (10 verified functions):**
  - `Drain::{new, as_slices, next, size_hint, next_back}`.
  - RC1-inlined drop-body wrappers (0 `assume_correct`): `drain_drop_rem__VeriFast_wrapper`, `drain_drop_guard_rem__VeriFast_wrapper`, `drain_drop_guard_zst__VeriFast_wrapper`, `join_head_and_tail_wrapping__VeriFast_wrapper`, `drain_drop_finish_tail__VeriFast_wrapper`.
- **`verified/iter.rs` (1 verified function):** `Iter::new`.
- **`verified/iter_mut.rs` (1 verified function):** `IterMut::new`.

## Tour of the Ring-Buffer Invariant

`VecDeque<T, A>` stores `{ head: WrappedIndex, len: usize, buf: RawVec<T, A> }`. Its ownership predicate is factored into two layers:

1. **Metadata (`VecDeque_`)**: asserts `RawVec(t, v.buf, alloc_id, ptr, cap)`, `head == v.head.0`, `len == v.len`, `len <= cap`, `cap == 0 ? head == 0 : head < cap`, and for ZSTs (`size_of::<T>() == 0`) `cap == usize::MAX`.
2. **Buffer contents (`ring_buf`)**: asserts `raw_vec::buf_mem::<T>(alloc_id.lft, ptr, cap, ?slots)`, `ring_slots_valid(slots, cap, head, len, elems) == true`, and `foreach(elems, own::<T>(t))`.
   - `ring_slots_valid` handles both **contiguous** (`head + len <= cap`: initialized slots at `[head .. head + len)`) and **wrapped** (`head + len > cap`: initialized slots at `[head .. cap)` and `[0 .. head + len - cap)`) layouts uniformly with zero case explosion.
   - **ZST soundness (`raw_vec::buf_mem<T>`)**: for `size_of::<T>() == 0`, `raw_vec::buf_mem<T>` holds **only pure facts** (`length(slots) == cap`, `all_eq_rv(slots, of_u8s_::<T>(nil)) == true`, `pointer_within_limits(ptr) == true`, alignment) and **zero** `array_at_lft_` / `points_to_at_lft_` heap chunks. Opening `ring_buf` and `raw_vec::buf_mem` for a generic ZST therefore never fabricates overlapping full permissions at the same address; all element ownership lives solely in `foreach(elems, own::<T>(t))`.

## Caveats

All trusted assumptions, staged files, flags, and tool limitations in this proof are listed exhaustively below for auditing.

### 1. VeriFast Command-Line Flags, Staging Base, & Target Configuration

- **`stage_alloc.py` bundled alloc base**: `stage_alloc.py` copies VeriFast 26.10's bundled `tests/rust/safe_abstraction/vec/original/` tree (70 `.rs` files) into a temporary directory, substitutes `CURRENT_RUSTC_VERSION` -> `1.100.0`, overlays our 5 tracked files (`vec_deque/{mod.rs, drain.rs, iter.rs, iter_mut.rs}` and `raw_vec/mod.rs`), prepends `// verifast_options{skip_specless_fns ignore_unwind_paths}` to `lib.rs`, and injects 1 `assume_correct` spec on `alloc::handle_alloc_error` in `alloc.rs` (mirroring `std/lib.rsspec:1233`).
- **`-skip_specless_fns`**: VeriFast skips functions without `req`/`ens` annotations (including the 3 Kani-verified Challenge 25 functions `write_iter`, `write_iter_wrapping`, `resize_with`, the thin `Drop` forwarder shells noted in §5, unstable `Drain::allocator`, and unverified standard trait impls such as `Clone`/`Debug`/`PartialEq`).
- **`-ignore_unwind_paths`**: Unwind/panic paths are not verified. In particular, `abort_shrink`'s contract and body are verified as a normal call, but its invocation on an unwind path during `shrink_to` is skipped by `-ignore_unwind_paths`; similarly, panic-time invocation of `Dropper::drop` and `DropGuard::drop` is not checked on unwind edges.
- **`-allow_assume`**: Enables the audited `assume(...)` statements and `assume_correct` wrappers enumerated in §2–§3 below. **There are zero `assume(false)` statements anywhere in this proof**, and **`-ignore_ref_creation` is NOT used**.
- **`-extern_spec slice_iter_spec=slice_iter_spec.rsspec`**: Supplies 3 narrow `Send` / subtype-monotonicity lemmas for opaque `std::slice::{Iter, IterMut}` (see §4).
- **`-allow_dead_code -focus ...`** (Step 6 non-vacuity clients and `mod.rs-negative/` only): Used exclusively to verify `client_nonvacuity.rs` and individual negative mutants without modifying the main `verify.sh` Step 5 full-crate run.
- **Target architecture & debug-assertions**: Results hold for `x86_64-unknown-linux-gnu (LP64)` under `rustc +nightly-2026-09-25 --edition 2024` (default `rustc` invocation in `verify.sh`, which compiles with `debug_assertions` off unless `-Cdebug-assertions=yes` is passed; additionally `wrap_index`, `wrap_add`, `to_wrapped_index`, `wrap_sub`, and `slice_ranges` are explicitly verified without relying on `debug_assert!` and pass under `-Cdebug-assertions=no`).

### 2. Exhaustive Inventory of `assume(...)` Sites (41 total, 0 `assume(false)`)

Every `assume(...)` site falls into one of three narrow categories:

1. **Rust well-formedness implied bounds (`&'a mut VecDeque<T, A>` implies `'a: A`, `k: T`, `k: A`) — 8 sites** (identical to upstream VeriFast 26.10 `vec/mod.rs:855`):
   - `verified/vec_deque_mod.rs`: lines `1165` (`VecDeque_share_full`), `6957`, `8769`, `9221`, `9984`, `10146`, `10493`, `11736`.
2. **Subtype monotonicity (`upcast` / byte-representation preservation under `T0 <: T1`, `A0 <: A1`, cf. [verifast#610](https://github.com/verifast/verifast/issues/610)) — 30 sites**:
   - `verified/vec_deque_mod.rs`: lines `435`–`438` (`VecDeque_own_mono`, 4 sites).
   - `verified/raw_vec_mod.rs`: lines `203`–`204` (`RawVecInner_own_mono`, 2 sites) and `1082`–`1085` (`RawVec_mono`, 4 sites) — replacing Ch. 19's two `assume(false)` sites.
   - `verified/drain.rs`: lines `684`–`685`, `687`–`690`, `693`, `695`, `707`, `713`, `716`, `718`–`719`, `730`, `736`, `739`, `741`–`742` (`Drain_own_mono`, 18 sites).
   - `verified/iter.rs`: line `55` (`Iter_own_mono`, 1 site).
   - `verified/iter_mut.rs`: line `55` (`IterMut_own_mono`, 1 site).
3. **`Send` propagation for generic fields — 3 sites**:
   - `verified/vec_deque_mod.rs`: line `4506` (`Dropper_send`: `is_Send(typeid(T)) == true`).
   - `verified/iter.rs`: line `40` (`Iter_send`: `is_Send(typeid(std::slice::Iter<'a, T>)) == true`).
   - `verified/iter_mut.rs`: line `40` (`IterMut_send`: `is_Send(typeid(std::slice::IterMut<'a, T>)) == true`).

### 3. Exhaustive Inventory of `assume_correct` Sites (37 total across the staged crate)

- **`verified/vec_deque_mod.rs` (29 sites, all narrow 1-line `*_VeriFast_wrapper` functions)**:
  - Primitive `usize` / `cmp`: `usize_wrapping_add`, `usize_abs_diff`, `usize_unchecked_sub`, `usize_sub_maybe_wrap`, `cmp_min_usize` (lines `4098`, `4106`, `4114`, `4170`, `4122`).
  - `WrappedIndex` newtype operators: `WrappedIndex_eq`, `WrappedIndex_lt_usize`, `WrappedIndex_le_usize`, `WrappedIndex_add_usize` (exact modular wrap semantics), `shrink_tail_outside` (lines `4138`, `4146`, `4154`, `4162`, `4186`).
  - `Option` / `mem` / `ptr`: `Option_expect_usize`, `Option_expect_ref_mut`, `mem_forget`, `ptr_swap` (0-byte safe for ZST), `ptr_copy_nonoverlapping_bytes` (maybe-uninit byte copy matching `std/lib.rsspec:551` `ptr::copy`) (lines `4178`, `4350`, `4198`, `4206`, `4217`).
  - `Allocator + Clone`: `Allocator_clone__VeriFast_wrapper` (line `4342`) — models `alloc.clone()` for `A: Allocator + Clone` in `split_off` as producing a fresh owned `Allocator` handle with the same `alloc_id` (consistent with Rust's `Allocator` safety contract that cloned allocator handles are interchangeable; note `std/lib.rsspec` has no `Allocator + Clone` spec, and unlike a hypothetical `AllocatorClone` trait we keep the exact stdlib bound `A: Allocator + Clone`).
  - Slice / range / tuple helpers: `slice_split_at`, `slice_range`, `slice_ranges_full` (1-line specialization of verified `VecDeque::slice_ranges` to `..`, kept trusted because stock VeriFast 26.10's `std/lib.rsspec:812` does not declare `std::ops::RangeFull`), `make_slice_pair`, `make_mut_slice_pair`, `make_range_pair`, `slice_iter`, `slice_iter_mut`, `slice_get_unchecked_mut_from`, `slice_rotate_left`, `slice_rotate_right`, `slice_from_raw_parts_mut_at_lft` (lines `4130`, `4235`, `4251`, `4269`, `4283`, `4297`, `4310`, `4322`, `4334`, `4400`, `4408`, `4416`).
  - Closure invocation: `call_pred__VeriFast_wrapper` calling `FnMut(&mut T) -> bool` in `retain_mut` (line `4358`).
- **`verified/drain.rs` (4 sites, all 1-line wrappers)**:
  - `nonnull_from_mut`, `needs_drop`, `range_clone`, `make_size_hint_pair` (lines `411`, `420`, `429`, `438`).
- **`verified/raw_vec_mod.rs` (3 sites)**:
  - `RawVecInner::reserve` (line `3300`, inherited from Ch. 19 due to nested `fn do_reserve_and_handle` limitation in VeriFast).
  - `TryReserveError_kind__VeriFast_wrapper` (line `4019`, 1-line accessor).
  - `Allocator_grow_preserving__VeriFast_wrapper` (line `4053`, 1-line `alloc.grow` wrapper asserting Rust's documented prefix-preservation postcondition `take(old_layout.size(), new_bs) == bs`, which VeriFast 26.10's `std/lib.rsspec` omits).
- **`stage_alloc.py` (`alloc.rs`, 1 site)**:
  - `alloc::handle_alloc_error` (`stage_alloc.py:52`, mirrors `std/lib.rsspec:1233`).

### 4. External Spec & VeriFast 26.10 Quirks

- **`slice_iter_spec.rsspec`**: Stock VeriFast 26.10 (`bin/rust/std/lib.rsspec:780-782`) declares opaque `std::slice::{Iter, IterMut}` without `send`/`own_mono` lemmas. `slice_iter_spec.rsspec` provides 3 narrow lemmas (`slice_iter_send`, `slice_iter_own_mono`, `slice_iter_mut_own_mono`) used solely inside `verified/{iter.rs, iter_mut.rs}`.
- **Stock VeriFast 26.10 `()` (`std_tuple_0_`) size quirk**: In VeriFast 26.10's `prelude.rsspec:13`, concrete empty structs such as `()` (`struct std_tuple_0_ {}`) receive C-style empty-struct `sizeof > 0` rather than `0`. Consequently, `client_nonvacuity.rs` and `mod.rs-negative/verify.sh` verify **both** concrete `VecDeque<(), A>` (`client_zst_unit`) **and** generic `T` inside `if core::mem::size_of::<T>() == 0` (`client_zst_generic`), where `size_of::<T>() == 0` holds, `cap == usize::MAX` is exercised, and opening `ring_buf` + `raw_vec::buf_mem` (as well as running bulk ZST operations) cannot prove `false` or `size_of::<T>() > 0`.
- **General VeriFast limitations**: As documented in [RawVec's README](../../raw_vec/mod.rs/README.md#caveats), VeriFast does not yet fully check Rust's Stacked/Tree Borrows aliasing model or custom type variance, and VeriFast itself (plus its prelude and `std/lib.rsspec`) is part of the trusted computing base.

### 5. Hybrid Kani Targets & `Drop` Wrapper Boundaries

- **Why `Dropper::drop`, `Drain::drop`, and `DropGuard::drop` verify their bodies via RC1-inlined `*__VeriFast_wrapper` functions**:
  - `Dropper<'a, T>(&'a mut [T])`: `Dropper::drop` calls `ptr::drop_in_place(self.0)` without resetting `self.0` to `&mut []`. Under RustBelt's `Drop` postcondition rule, exiting `Drop::drop` while `'a` is still live requires `<&'a mut [T]>.own(t, self.0)` (`full_borrow('a, <[T]>.full_borrow_content(t, self.0))`), which is unsatisfiable after dropping elements in place. Its exact body (`ptr::drop_in_place(s)`) is therefore verified in `dropper_drop_body__VeriFast_wrapper` (0 `assume_correct`, RC1-inlined into `Dropper::drop`, guarded by a planted `assert false` negative check).
  - `Drain::drop` and nested `DropGuard::drop`: Stock VeriFast 26.10 rejects `//@ req`/`ens` on a nested `impl Drop for DropGuard` (preprocessor syntax error), `refinement-checker` rejects hoisting `DropGuard` to module scope (DefId mismatch), and verifying `Drain::drop` directly fails at `drop(guard)` because VeriFast assigns `DropGuard`'s borrow lifetime an unnameable `placeholder_NNNNN_typeid`. All five body regions of `Drain::drop` and `DropGuard::drop` are therefore verified in RC1-inlined `*__VeriFast_wrapper` functions (`drain_drop_rem__VeriFast_wrapper` [98 stmts], `drain_drop_guard_rem__VeriFast_wrapper` [66 stmts], `drain_drop_guard_zst__VeriFast_wrapper` [19 stmts], `join_head_and_tail_wrapping__VeriFast_wrapper`, `drain_drop_finish_tail__VeriFast_wrapper` — all 0 `assume_correct`, all exercising verified `Drain::as_slices` / `wrap_copy` / `Drain_slot` restoration, and all guarded by planted `assert false` negative checks).
- **Why `write_iter`, `write_iter_wrapping`, and `resize_with` use unbounded Kani 0.68.0 (`spec_extend.rs`) rather than VeriFast**:
  - `write_iter`: VeriFast rejects `impl Iterator<Item = T>` (`Type parameters must start with an uppercase letter`) and closure arguments (`Function calls that pass closures are not yet supported`); desugaring `impl Iterator` to `<I: Iterator>` crashes `refinement-checker` at `refinement_checker.ml:290` (`No such type parameter: impl Iterator<Item = T>`).
  - `write_iter_wrapping`: Calls `write_iter` and uses a local nested `struct Guard` with `impl Drop` (hitting the same anonymous-lifetime `Guard_type_info(placeholder_NNNNN_typeid)` wall as `DropGuard`).
  - `resize_with`: Shrink branch calls verified `truncate(new_len)`; grow branch calls `self.extend(repeat_with(generator).take(new_len - len))` -> `SpecExtend::spec_extend` (`min_specialization`) -> `write_iter_wrapping` -> `write_iter`, which hangs VeriFast 26.10's `fn_specializer` when calling specless `Extend::extend` with `Take<RepeatWith<F>>`.
  - **Kani 0.68.0 caveats on those 3 targets**:
    - Allocation size is bounded only by CBMC's `--object-bits 12` object-size limit (`MAX_CBMC_ALLOC_BYTES = (isize::MAX as usize) >> 12`, ~2.25 PB; ZST uses full `usize::MAX`). Zero `#[kani::unwind]`, zero `assume(false)`, zero `loop_invariant(true)`.
    - The semantic iterator-length preconditions (`iter` yields `<= cap - dst` for `write_iter`, `<= len` for `write_iter_wrapping`) are intentionally omitted from `#[safety::requires]` because safe `Iterator::size_hint` may be inaccurate on arbitrary iterators; callers uphold them via `TrustedLen`/`Take`, and our harnesses enforce them directly on the iterator's actual yield count.
    - Monomorphized across 8 representative element shapes (`()`, `Align16Zst`, `u8`, `bool`, `u64`, `Align16(u8)`, `TrackDrop(u8)`, `[u8; 3]`), subject to committee rulings [#734](https://github.com/model-checking/verify-rust-std/issues/734) (generic `T` in Kani) and [#733](https://github.com/model-checking/verify-rust-std/issues/733) (Kani-uncheckable UB classes such as uninitialized reads, aliasing, and data races).
    - Because `write_iter`'s runtime body uses `iter.enumerate().for_each(...)` (which cannot carry `#[safety::loop_invariant]` without rewriting shipped code), Kani 0.68.0's `#[kani::stub_verified]` havocs slice `modifies` targets via an O(`cap`) `slice::fill_with` loop, and `ptr::drop_in_place::<[TrackDrop]>` generates an O(`len`) slice-drop loop, the unbounded Kani harnesses use four documented O(1) stubs (`EnumerateFoldStub::fold` with consecutive two-callback execution reaching `*written > old_written`, `VecDeque::write_iter_contract_stub`, `VecDeque::write_iter_wrapping_contract_stub`, and `drop_in_place_track_drop_stub`) paired with an unstubbed exact-iterator & stub-refinement harness (`check_write_iter_unstubbed_exact`), 3/3 UB mutant kills, and a verified subsequent-callback reachability check.
