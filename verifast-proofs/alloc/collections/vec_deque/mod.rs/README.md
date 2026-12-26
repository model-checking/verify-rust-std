# Verification of `alloc::collections::VecDeque` (Challenge 25: 40/43 VeriFast + 3/43 Unbounded Kani = 43/43)

With certain [caveats](#caveats), this hybrid proof verifies **all 43 of the 43** functions required by [Challenge 25](../../../../doc/src/challenges/0025-vecdeque.md) (`library/alloc/src/collections/vec_deque/mod.rs`, tracking issue `#286`):
- **40 / 43 functions in stock VeriFast 26.10** (unbounded, truly generic `T` and `A: Allocator`, arbitrary capacity/head/length including ZSTs, `9,876` statements verified across the full crate), together with:
  - `VecDeque::drop`, `<VecDeque<T, A> as IndexMut<usize>>::index_mut`, and 28 additional verified `VecDeque` / `WrappedIndex` supporting methods and RC1-inlined body wrappers,
  - the full `Drain` iterator and all 5 RC1-inlined drop-body wrappers (`Drain::{new, as_slices, size_hint, next, next_back}`, `drain_drop_rem__VeriFast_wrapper`, `drain_drop_guard_rem__VeriFast_wrapper`, `drain_drop_guard_zst__VeriFast_wrapper`, `join_head_and_tail_wrapping__VeriFast_wrapper`, `drain_drop_finish_tail__VeriFast_wrapper`), and
  - the RC1-inlined `Dropper::drop` body (`dropper_drop_body__VeriFast_wrapper`).
- **3 / 43 remaining functions (`write_iter`, `write_iter_wrapping`, `resize_with`) in unbounded Kani 0.68.0** (`library/alloc/src/collections/vec_deque/mod.rs` structural contract attributes + `#[cfg(kani)] mod verify_ch25_kani` in `library/alloc/src/collections/vec_deque/spec_extend.rs`: 23 harnesses across 10 representative element shapes `()`, `Align16Zst`, `u8`, `bool`, `NonZero<u8>`, `u64`, `Align16`, `[u8; 3]`, `LargeElem` (`size == 2048 > 1024`, hitting `MIN_NON_ZERO_CAP == 1`), and `TrackDrop`, using real-loop unbounded CBMC DFCC `#[kani::loop_invariant]` + `#[kani::loop_modifies]` plus 3 completely unstubbed exact companion harnesses, zero `#[kani::unwind]`, zero `assume(false)`, zero `static mut`, and zero runtime-logic edits). Those 3 functions hit concrete stock VeriFast 26.10 / `refinement-checker` compiler walls documented in [Caveats §5](#5-hybrid-kani-targets-and-drop-wrapper-boundaries).

## Architecture & Upstream Attribution

This proof follows the 3-copy architecture established by Challenge 19 (`verifast-proofs/alloc/raw_vec/mod.rs/`, PR #422) and builds on top of:
- Stock **VeriFast 26.10** (MIT license) and its bundled `alloc` staging base (`$VERIFAST_HOME/tests/rust/safe_abstraction/vec/original/`, 70 `.rs` files, of which `stage_alloc.py` overlays the 5 tracked files below and injects 1 `assume_correct` spec on `alloc::handle_alloc_error` mirroring `std/lib.rsspec:1233`).
- `verifast-proofs/alloc/raw_vec/mod.rs/` (Challenge 19, PR #422): `sync_raw_vec.py` reproducibly generates `verified/raw_vec_mod.rs` from `verifast-proofs/alloc/raw_vec/mod.rs/verified/mod.rs`, adding ZST-safe `raw_vec::buf_mem<T>` (zero overlapping full permissions at ZST addresses), `RawVec*_meta_share_` (for covariant `Drain` metadata sharing), a new `assume_correct` spec on `RawVecInner::reserve` (see Caveats §3), and replacing Ch. 19's two `assume(false)` lines in `RawVecInner_own_mono`/`RawVec_mono` with structural `upcast` assumptions (`verifast#610`). `verify.sh` checks `python3 sync_raw_vec.py --check` on every run.
- **Zero runtime-logic edits to `library/`**:
  - `library/alloc/src/collections/vec_deque/mod.rs` adds only `#[safety::requires]`/`#[safety::ensures]`/`#[cfg_attr(kani, kani::modifies(...))]` attributes on `write_iter` and `write_iter_wrapping` (0 body edits; mirrored verbatim in `original/`, `with-directives/`, and `verified/` so `diff` stays 0 lines).
  - `library/alloc/src/collections/vec_deque/spec_extend.rs` adds only `#[cfg(kani)] mod verify_ch25_kani`.
  - `library/alloc/src/lib.rs` adds `#![cfg_attr(kani, feature(proc_macro_hygiene))]` (gated strictly on `cfg(kani)`).
  - `library/core/src/iter/adapters/{enumerate.rs, take.rs}` add strictly `#[cfg(kani)] #[doc(hidden)]` read/field-pointer getters (`kani_inv_parts`, `kani_parts_mut`) with zero runtime impact and zero loop invariants in `core`.
  - `original/` stores verbatim copies of the 5 files from `library/alloc/src/` (`collections/vec_deque/{mod.rs, drain.rs, iter.rs, iter_mut.rs}` and `raw_vec/mod.rs`), verified byte-for-byte by `diff` in `verify.sh`.
- **Full two-step refinement chain + automated trust-boundary audit**:
  1. `verify.sh` runs an automated lexical trust-boundary audit enforcing 0 `assume(false)`, 0 bodyless verified lemmas in `verified/*.rs`, exact 2 external lemmas in `slice_iter_spec.rsspec` called solely inside `iter.rs`/`iter_mut.rs`, 0 `assume`/`assume_correct` in `client_nonvacuity.rs`, `<= 34` `assume(...)` sites, `<= 35` `assume_correct` sites in `verified/`, and explicit non-zero statement counts on every VeriFast invocation (`>= 9,500` for the full crate; `>= 5` for every client).
  2. `refinement-checker` checks `with-directives/` vs `verified/` (every code-structuring rewrite and `*__VeriFast_wrapper` inlining preserves semantics).
  3. `refinement-checker --ignore-directives` checks `original/` vs `with-directives/` (zero unintended non-directive changes relative to `library/alloc/src/`).
- **Non-vacuity & negative suite**:
  - `client_nonvacuity.rs` (0 `assume`, 0 `assume_correct`) exercises all 40 verified targets and all 6 RC1-inlined Drop body wrappers starting from `VecDeque::new_in(alloc)` across contiguous, genuinely wrapped, generic ZST (`size_of::<T>() == 0`), concrete `VecDeque<(), A>`, unsafe contracts (including non-zero initialized `copy_nonoverlapping` for both ZST overlap and non-ZST disjoint slots), a `cap = 4 > 0` (`alloc_block_in`) witness for `from_contiguous_raw_parts_in`, and real `Drain`/`Dropper` states calling all 6 Drop body wrappers (12 client functions).
  - `../mod.rs-negative/verify.sh` runs **54 automated checks** asserting **substantive proof-failure diagnostics** (explicitly rejecting `No such function`, parse errors, and `0 statements verified`): 7 positive controls (enforcing non-zero verified statement counts), **12 genuine 1-line UB mutants** (each rejected by **both** VeriFast and `refinement-checker`, including 8 concrete double-drop / use-after-drop UB mutants `ub5..ub12` across `truncate`, `Dropper`, `VecDeque::drop`, `Drain`, and `retain_mut`), 10 vacuity mutants (`req false` / `VecDeque_own := false` failing in clients, including `from_contiguous_raw_parts_in` `cap > 0` and all 6 RC1-inlined Drop body wrappers), 8 `assert false` consistency checks (including every RC1-inlined Drop body wrapper), and 5 ZST-soundness checks (including opening `ring_buf` + `raw_vec::buf_mem` immediately after `VecDeque::new_in` for generic ZST and confirming `assert false` fails).

## Challenge 25 Function Coverage (43 / 43 Verified: 40 VeriFast + 3 Unbounded Kani)

### Unsafe Functions (13 / 13 Verified: 11 VeriFast + 2 Unbounded Kani)

| # | Function | Status | Notes |
|---|----------|--------|-------|
| 1 | `push_unchecked` | **Verified** | Contract enforces `len < cap`, writes element at logical `tail`, preserves ring invariant |
| 2 | `buffer_read` | **Verified** | Reads initialized slot at `off < cap` from `points_to_at_lft` |
| 3 | `buffer_write` | **Verified** | Writes initialized `T` to uninitialized slot at `off < cap` |
| 4 | `buffer_range` | **Verified** | Computes raw `*mut [T]` slice pointer over physical range `range.start..range.end <= cap` |
| 5 | `copy` | **Verified** | Overlapping `ptr::copy` inside ring buffer with byte-level provenance preservation |
| 6 | `copy_nonoverlapping` | **Verified** | Disjoint (or ZST zero-byte-extent) initialized `ptr::copy_nonoverlapping` inside ring buffer (direct against stock `std/lib.rsspec`, 0 `assume_correct`) |
| 7 | `wrap_copy` | **Verified** | 3-case wrapped copy parameterized by lifetime-pinned `wrap_copy_keep(k, ks, kl)` |
| 8 | `copy_slice` | **Verified** | Copies `&[T]` into contiguous ring slice at wrapped offset `dst` |
| 9 | `write_iter` | **Verified (Kani)** | Structural `#[safety::requires]`/`#[safety::ensures]` + `#[kani::proof_for_contract]` with genuine unbounded DFCC loop verification across all 10 shapes (`()`, `Align16Zst`, `u8`, `bool`, `NonZero<u8>`, `u64`, `Align16`, `[u8; 3]`, `LargeElem`, `TrackDrop`) + 100%-unstubbed exact harness (`spec_extend.rs`) |
| 10 | `write_iter_wrapping` | **Verified (Kani)** | Structural `#[safety::requires]` (including `dst == self.to_wrapped_index(self.len)`) / `#[safety::ensures]` + `#[kani::proof_for_contract]` with genuine unbounded DFCC loop verification across 5 non-ZST shapes (`u8`, `NonZero<u8>`, `u64`, `Align16`, `TrackDrop`) covering contiguous, wrapped, partial-yield, and `Guard::drop` + 100%-unstubbed exact harness covering `u8`, `[u8; 3]`, `()`, and `Align16Zst` (`spec_extend.rs`) |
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
| 38 | `resize_with` | **Verified (Kani)** | Unbounded real-loop DFCC Kani harnesses across 5 non-ZST shapes (`u8`, `NonZero<u8>`, `u64`, `Align16`, `TrackDrop`) covering shrink, unchanged, grow-in-place, grow-reallocate, and wrapped buffers + 100%-unstubbed exact harness covering stateful `FnMut`, `[u8; 3]`, ZST (`()`, `Align16Zst`), real unstubbed `CountDrop` drop glue, and `LargeElem` (`MIN_NON_ZERO_CAP == 1`) (`spec_extend.rs`) |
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
- **`-allow_assume`**: Enables the audited `assume(...)` statements and `assume_correct` wrappers enumerated in §2 and §3 below. **There are zero `assume(false)` statements anywhere in this proof**, **zero bodyless verified lemmas in `verified/*.rs`**, and **`-ignore_ref_creation` is NOT used**.
- **`-extern_spec slice_iter_spec=slice_iter_spec.rsspec`**: Supplies 2 narrow `Send` / subtype-monotonicity external lemmas for opaque `std::slice::{Iter, IterMut}` (see §4).
- **`-allow_dead_code -focus ...`** (Step 6 non-vacuity clients and `mod.rs-negative/` only): Used exclusively to verify `client_nonvacuity.rs` and individual negative mutants without modifying the main `verify.sh` Step 5 full-crate run.
- **Target architecture & debug-assertions**: Results hold for `x86_64-unknown-linux-gnu (LP64)` under `rustc +nightly-2026-09-25 --edition 2024` (default `rustc` invocation in `verify.sh`, which compiles with `debug_assertions` off unless `-Cdebug-assertions=yes` is passed; additionally `wrap_index`, `wrap_add`, `to_wrapped_index`, `wrap_sub`, and `slice_ranges` are explicitly verified without relying on `debug_assert!` and pass under `-Cdebug-assertions=no`).

### 2. Exhaustive Inventory of `assume(...)` Sites (34 total, 0 `assume(false)`)

Every `assume(...)` site falls into one of three narrow categories:

1. **Rust well-formedness implied bounds (`&'a mut VecDeque<T, A>` implies `'a: A`, `k: T`, `k: A`), 8 sites** (identical to upstream VeriFast 26.10 `vec/mod.rs:855`):
   - `verified/vec_deque_mod.rs`: lines `1165` (`VecDeque_share_full`), `6953`, `8765`, `9217`, `9980`, `10142`, `10489`, `11732`.
2. **Subtype monotonicity (`upcast` / byte-representation preservation under `T0 <: T1`, `A0 <: A1`, cf. [verifast#610](https://github.com/verifast/verifast/issues/610)), 25 sites**:
   - `verified/vec_deque_mod.rs`: lines `436`-`438` (`VecDeque_own_mono`, 3 sites; `RawVec` upcast discharged via `raw_vec::RawVec_upcast`).
   - `verified/raw_vec_mod.rs`: line `206` (`RawVecInner_own_mono`, 1 site) and lines `1088`-`1089` (`RawVec_mono`, 2 sites), replacing Ch. 19's two `assume(false)` sites (`NonNull` and `RawVecInner` upcasts discharged via `NonNull_upcast`/`NonNull_new_as_ptr`/`RawVecInner_upcast`).
   - `verified/drain.rs`: lines `684`-`685`, `688`, `693`-`694`, `697`, `699`, `711`, `717`, `720`, `722`-`723`, `734`, `740`, `743`, `745`-`746` (`Drain_own_mono`, 17 sites; `NonNull` and `RawVecInner` upcasts discharged via `NonNull_upcast`/`NonNull_new_as_ptr`/`RawVecInner_upcast`).
   - `verified/iter.rs`: line `53` (`Iter_own_mono`, 1 site).
   - `verified/iter_mut.rs`: line `53` (`IterMut_own_mono`, 1 site).
3. **`Send` propagation for generic `&'a mut [T]` field, 1 site** (`Iter_send` and `IterMut_send` discharged cleanly with 0 `assume`):
   - `verified/vec_deque_mod.rs`: line `4485` (`Dropper_send`: `is_Send(typeid(T)) == true`).

### 3. Exhaustive Inventory of `assume_correct` Sites (36 total across the staged crate; 35 in `verified/`)

- **`verified/vec_deque_mod.rs` (28 sites, all narrow 1-line `*_VeriFast_wrapper` functions; `fn` declaration line numbers)**:
  - Primitive `usize` / `cmp`: `usize_wrapping_add` (`4098`), `usize_abs_diff` (`4106`), `usize_unchecked_sub` (`4114`), `cmp_min_usize` (`4122`), `usize_sub_maybe_wrap` (`4170`).
  - `WrappedIndex` newtype operators: `WrappedIndex_eq` (`4138`), `WrappedIndex_lt_usize` (`4146`), `WrappedIndex_le_usize` (`4154`), `WrappedIndex_add_usize` (`4162`, exact modular wrap semantics), `shrink_tail_outside` (`4186`).
  - `Option` / `mem` / `ptr`: `Option_expect_usize` (`4178`), `mem_forget` (`4198`), `ptr_swap` (`4206`, 0-byte safe for ZST), `Option_expect_ref_mut` (`4329`).
  - `Allocator + Clone`: `Allocator_clone__VeriFast_wrapper` (`4321`), modeling `alloc.clone()` for `A: Allocator + Clone` in `split_off` as producing a fresh owned `Allocator` handle with the same `alloc_id` (consistent with Rust's `Allocator` safety contract that cloned allocator handles are interchangeable; `std/lib.rsspec` has no `Allocator + Clone` spec, and we preserve the exact stdlib bound `A: Allocator + Clone`).
  - Slice / range / tuple helpers: `slice_split_at` (`4130`), `slice_range` (`4214`), `slice_ranges_full` (`4230`, 1-line specialization of verified `VecDeque::slice_ranges` to `..`, kept trusted because stock VeriFast 26.10's `std/lib.rsspec:812` does not declare `std::ops::RangeFull`), `make_slice_pair` (`4248`), `make_mut_slice_pair` (`4262`), `make_range_pair` (`4276`), `slice_iter` (`4289`), `slice_iter_mut` (`4301`), `slice_get_unchecked_mut_from` (`4313`), `slice_rotate_left` (`4379`), `slice_rotate_right` (`4387`), `slice_from_raw_parts_mut_at_lft` (`4395`).
  - Closure invocation: `call_pred__VeriFast_wrapper` (`4337`) calling `FnMut(&mut T) -> bool` in `retain_mut`.
- **`verified/drain.rs` (4 sites, all 1-line wrappers; `fn` declaration line numbers)**:
  - `nonnull_from_mut` (`411`), `needs_drop` (`420`), `range_clone` (`429`), `make_size_hint_pair` (`438`).
- **`verified/raw_vec_mod.rs` (3 sites; `fn` declaration line numbers)**:
  - `RawVecInner::reserve` (`fn` line `3287`, `//@ assume_correct` line `3304`): **new in this proof (not inherited from Challenge 19 #422)**; added by `sync_raw_vec.py` because Challenge 19 left `RawVecInner::reserve` specless due to VeriFast's nested `fn do_reserve_and_handle` limitation.
  - `TryReserveError_kind__VeriFast_wrapper` (`fn` line `4019`, `//@ assume_correct` line `4023`, 1-line accessor).
  - `Allocator_grow_preserving__VeriFast_wrapper` (`fn` line `4029`, `//@ assume_correct` line `4057`, 1-line `alloc.grow` wrapper asserting Rust's documented prefix-preservation postcondition `take(old_layout.size(), new_bs) == bs`, which VeriFast 26.10's `std/lib.rsspec` omits).
- **`stage_alloc.py` (`alloc.rs`, 1 site)**:
  - `alloc::handle_alloc_error` (`stage_alloc.py:52`, mirrors `std/lib.rsspec:1233`).

### 4. External Spec & VeriFast 26.10 Quirks

- **`slice_iter_spec.rsspec` (2 external axioms; 0 bodyless lemmas in `verified/*.rs`)**: Stock VeriFast 26.10 (`bin/rust/std/lib.rsspec:780-782`) declares opaque `std::slice::{Iter, IterMut}` without `send`/`own_mono` lemmas, rejects `type_interp::<std::slice::Iter>` on user-defined `Iter_{send,own_mono}` prototypes, and marks `produce_type_interp` `nonghost_callers_only`. `slice_iter_spec.rsspec` provides 2 narrow external lemmas (`slice_iter_send` and `slice_iter_own_mono`, consolidated from 3 using fractional `[1/2]type_interp::<T0>() &*& [1/2]type_interp::<T1>()`) whose calls are mechanically restricted by `verify.sh` to `verified/{iter.rs, iter_mut.rs}`.
- **Stock VeriFast 26.10 `()` (`std_tuple_0_`) size quirk**: In VeriFast 26.10's `prelude.rsspec:13`, concrete empty structs such as `()` (`struct std_tuple_0_ {}`) receive C-style empty-struct `sizeof > 0` rather than `0`. Consequently, `client_nonvacuity.rs` and `mod.rs-negative/verify.sh` verify **both** concrete `VecDeque<(), A>` (`client_zst_unit`) **and** generic `T` inside `if core::mem::size_of::<T>() == 0` (`client_zst_generic`), where `size_of::<T>() == 0` holds, `cap == usize::MAX` is exercised, and opening `ring_buf` + `raw_vec::buf_mem` (as well as running bulk ZST operations) cannot prove `false` or `size_of::<T>() > 0`.
- **General VeriFast limitations**: As documented in [RawVec's README](../../raw_vec/mod.rs/README.md#caveats), VeriFast does not yet fully check Rust's Stacked/Tree Borrows aliasing model or custom type variance, and VeriFast itself (plus its prelude and `std/lib.rsspec`) is part of the trusted computing base.

### 5. Hybrid Kani Targets and `Drop` Wrapper Boundaries

- **Why `Dropper::drop`, `Drain::drop`, and `DropGuard::drop` verify their bodies via RC1-inlined `*__VeriFast_wrapper` functions**:
  - `Dropper<'a, T>(&'a mut [T])`: Stock VeriFast 26.10 rejects `impl<T> Drop for Dropper<'_, T>` directly (`A drop function for a struct type whose type arguments are not identical to its type parameters is not yet supported`), and `Dropper::drop` calls `ptr::drop_in_place(self.0)` without resetting `self.0` to `&mut []`, so under RustBelt's `Drop` postcondition rule exiting `Drop::drop` while `'a` is still live requires `<&'a mut [T]>.own(t, self.0)` (`full_borrow('a, <[T]>.full_borrow_content(t, self.0))`), which is unsatisfiable after dropping elements in place. Its exact body (`ptr::drop_in_place(s)`) is therefore verified in `dropper_drop_body__VeriFast_wrapper` (0 `assume_correct`, RC1-inlined into `Dropper::drop`, guarded by planted `assert false` AND concrete double-drop/use-after-drop UB negative mutants `ub5..ub9` in `mod.rs-negative/verify.sh`).
  - `Drain::drop` and nested `DropGuard::drop`: Stock VeriFast 26.10 rejects `//@ req`/`ens` on a nested `impl Drop for DropGuard` (preprocessor syntax error), `refinement-checker` rejects hoisting `DropGuard` to module scope (DefId mismatch), and verifying `Drain::drop` directly fails at `drop(guard)` because VeriFast assigns `DropGuard`'s borrow lifetime an unnameable `placeholder_NNNNN_typeid`. All five body regions of `Drain::drop` and `DropGuard::drop` are therefore verified in RC1-inlined `*__VeriFast_wrapper` functions (`drain_drop_rem__VeriFast_wrapper` [98 stmts], `drain_drop_guard_rem__VeriFast_wrapper` [66 stmts], `drain_drop_guard_zst__VeriFast_wrapper` [19 stmts], `join_head_and_tail_wrapping__VeriFast_wrapper`, `drain_drop_finish_tail__VeriFast_wrapper`, all 0 `assume_correct`, all exercising verified `Drain::as_slices` / `wrap_copy` / `Drain_slot` restoration, and all guarded by planted `assert false` checks plus concrete double-drop UB negative mutants `ub10..ub11` in `mod.rs-negative/verify.sh`).
- **Why `write_iter`, `write_iter_wrapping`, and `resize_with` use unbounded Kani 0.68.0 (`spec_extend.rs`) rather than VeriFast**:
  - `write_iter`: VeriFast rejects `impl Iterator<Item = T>` (`Type parameters must start with an uppercase letter`) and closure arguments (`Function calls that pass closures are not yet supported`); desugaring `impl Iterator` to `<I: Iterator>` crashes `refinement-checker` at `refinement_checker.ml:290` (`No such type parameter: impl Iterator<Item = T>`).
  - `write_iter_wrapping`: Calls `write_iter` and uses a local nested `struct Guard` with `impl Drop` (hitting the same anonymous-lifetime `Guard_type_info(placeholder_NNNNN_typeid)` wall as `DropGuard`).
  - `resize_with`: Shrink branch calls verified `truncate(new_len)`; grow branch calls `self.extend(repeat_with(generator).take(new_len - len))` -> `SpecExtend::spec_extend` (`min_specialization`) -> `write_iter_wrapping` -> `write_iter`, which hangs VeriFast 26.10's `fn_specializer` when calling specless `Extend::extend` with `Take<RepeatWith<F>>`.
  - **Kani 0.68.0 real-loop architecture and caveats on those 3 targets**:
    - **Zero runtime-logic edits and zero hand-written contract stubs**: `VecDeque::write_iter`, `VecDeque::write_iter_wrapping`, `VecDeque::resize_with`, `SpecExtend::spec_extend`, `Guard::drop`, `VecDeque::buffer_write`, `Enumerate::next`, `Take::next`, `ByRefSized::next`, and `RepeatWith::next` all execute 100% unstubbed with zero body edits. To avoid putting loop invariants directly into `core::iter` (which would impact unrelated harnesses repo-wide), `#[kani::stub]` replaces only `<Enumerate<I> as Iterator>::fold` with `<Enumerate<I> as EnumerateLoopFold>::fold`, which executes the real `loop { match self.next() { Some(item) => init = fold(init, item), None => break } }` verified inductively for all unbounded lengths via genuine CBMC DFCC `#[kani::loop_invariant]` + field-level `#[kani::loop_modifies]` (zero `static mut` globals; uses a harness-private `AtomicPtr<u8>` read once before the loop and never inside `#[kani::loop_invariant]`, with loud dynamic assertions validating capture order). For `TrackDrop`, `drop_in_place_track_drop_stub` validates slice alignment/bounds and runs real `<TrackDrop as Drop>::drop` on an arbitrary symbolic index without an O(`len`) unwind loop.
    - **Three 100%-unstubbed exact companion harnesses** (`check_write_iter_unstubbed_exact`, `check_write_iter_wrapping_unstubbed_exact`, `check_resize_with_unstubbed_exact`) execute the full unstubbed `Enumerate::fold -> Take::try_fold -> ByRefSized::try_fold / RepeatWith::try_fold` chain with zero stubs and zero `#[kani::unwind]`, verifying concrete written element values, non-power-of-two `[u8; 3]` wrapped and realloc paths, ZST (`()`, `Align16Zst`) wrap-around past `usize::MAX`, stateful `FnMut` generators, real compiler `ptr::drop_in_place` drop glue on a counting `Drop` type, and `LargeElem` (`size == 2048 > 1024`) hitting `RawVecInner::MIN_NON_ZERO_CAP == 1`.
    - **Allocation and CBMC limits**: Non-ZST allocation size is bounded only by CBMC's `--object-bits 12` object-size limit (`MAX_CBMC_ALLOC_BYTES = (isize::MAX as usize) >> 12`, ~2.25 PB; ZST `write_iter` uses full `usize::MAX`). Zero `#[kani::unwind]`, zero `assume(false)`, zero `loop_invariant(true)`.
    - **ZST & non-power-of-two multi-loop DFCC CBMC 6.11.0 limits (disclosed candidly)**: On ZSTs (`()`, `Align16Zst`), single-loop `write_iter` verifies unboundedly up to `usize::MAX` (`< 0.6 GiB` RSS); on `[u8; 3]`, single-loop `write_iter` verifies unboundedly (`159s`). However, when multi-loop `write_iter_wrapping` or `resize_with` combines three DFCC loop write-sets across `if head_room >= len { ... } else { ... }`, CBMC 6.11.0 bit-blasts DFCC's 4096-element `obj_set` arrays on ZSTs (~4.99M SAT variables, ~6.56 GiB RSS) and times out (`> 540s`) on non-power-of-two 64-bit `bvmul(..., 3)` for `[u8; 3]`, whereas all 5 power-of-two non-ZST shapes (`u8`, `NonZero<u8>`, `u64`, `Align16`, `TrackDrop`) verify cleanly within `2.84 GiB` Peak RSS. Accordingly, both ZSTs and `[u8; 3]` are verified unboundedly on `write_iter`, verified via the 100%-unstubbed exact harnesses on `write_iter_wrapping` and `resize_with`, and proved polymorphically for all `T` on all 40 VeriFast targets.
    - **Precondition & generic-type scope**: The semantic iterator-length preconditions (`iter` yields `<= cap - dst` for `write_iter`, `<= len` for `write_iter_wrapping`) are documented in comments on `mod.rs` and intentionally omitted from `#[safety::requires]` because safe `Iterator::size_hint` may be inaccurate on arbitrary iterators; callers uphold them via `TrustedLen`/`Take`, and our harnesses enforce them on the actual yield count. Monomorphized across representative element shapes subject to committee rulings [#734](https://github.com/model-checking/verify-rust-std/issues/734) (generic `T` in Kani) and [#733](https://github.com/model-checking/verify-rust-std/issues/733) (Kani-uncheckable UB classes such as uninitialized reads, aliasing, and data races).
    - **ESBMC & toolchain note**: All 23 harnesses live under `collections::vec_deque::spec_extend::verify_ch25_kani::*` and have 0 regex collisions with `tool_config/esbmc.toml` (`#867`). Local Kani verification was run with Kani `0.68.0` (commit `87c87010`, `rustc nightly-2026-11-21`, CBMC `6.11.0`, exact `scripts/run-kani.sh` flags + `--cbmc-args --object-bits 12`), passing `23/23` harnesses (`0` failures, `141/141` cover properties satisfied, `2.84 GiB` Peak CBMC RSS, `8/8` genuine 1-line UB mutant kills across `write_iter`, `write_iter_wrapping`, and `resize_with`); official GitHub CI will additionally exercise `upstream/main`'s Kani pin (`a4596889`, `nightly-2026-11-23`).
