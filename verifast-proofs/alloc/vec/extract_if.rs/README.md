# Partial verification of `Vec::ExtractIf` with VeriFast

With certain [caveats](#caveats), this proof proves unbounded, polymorphic
[soundness](https://doc.rust-lang.org/nomicon/working-with-unsafe.html) of
`alloc::vec::ExtractIf::new`, `alloc::vec::ExtractIf::next`, and
`alloc::vec::ExtractIf::drop` for arbitrary element types `T` (including
zero-sized types with capacity up to `usize::MAX` and `old_len > isize::MAX`),
arbitrary filter predicates `F: FnMut(&mut T) -> bool`, and arbitrary allocators
`A: Allocator` (including non-`'static` allocators).

## Proof Overview

### `RawVec`-Bridged `Vec<T, A>` & `ExtractIf_fbc`

VeriFast 26.10's built-in `std/lib.rsspec:1704` (`Vec_inv`) currently states
`capacity <= isize::MAX` (which does not cover zero-sized `Vec`s with `cap == usize::MAX`)
and requires `thread_token(t)` in `Vec_to_own` (`std/lib.rsspec:1714`). Rather than
replacing `RawVec` with an abstract handle, `original/lib.rs`, `with-directives/lib.rs`,
and `verified/lib.rs` import the repository's already-verified
[`verifast-proofs/alloc/raw_vec/mod.rs`](../../raw_vec/mod.rs/) directly (via relative
symlinks to `raw_vec.rs`, checked by both `refinement-checker` and byte-for-byte `diff`
against `library/alloc/src/raw_vec/mod.rs`) and define the exact shipped layout
`pub struct Vec<T, A: Allocator = Global> { buf: RawVec<T, A>, len: usize }` matching
`library/alloc/src/vec/mod.rs`:

- `<Vec<T, A>>.own(t, v)` wraps `RawVec(t, v.buf, ?alloc_id, ?ptr, ?cap)` with the
  ZST-sound invariant `cap * std::mem::size_of::<T>() <= isize::MAX` (supporting
  `cap == usize::MAX` for ZSTs), lifetime-indexed `array_at_lft(alloc_id.lft, ptr, v.len, ?elems)`
  with `foreach(elems, own::<T>(t))`, and `array_at_lft_(alloc_id.lft, ptr + v.len, cap - v.len, _)`.
- `Vec::as_ptr` and `Vec::as_mut_ptr` delegate directly to `self.buf.ptr()` on the real
  verified `RawVec<T, A>`, `Vec::allocator` delegates to `self.buf.allocator()`,
  `Vec::len` reads `self.len` with a public `safety_proof`, and `Vec::set_len` carries a
  verified field-write contract (`req (*self).len |-> ?_old; ens (*self).len |-> new_len;`)
  with zero `assume_correct` on any `Vec` method.

`ExtractIf<'a, T, F, A>` mutably borrows a `Vec<T, A>` whose length is temporarily set
to `0` by `ExtractIf::new` (leak amplification guard) while partitioning the `RawVec`
buffer `buf[0..cap]` (at lifetime `alloc_id.lft`) into four disjoint regions:

1. `buf[..idx - del]`: retained elements (`retained`), each satisfying `own::<T>(t)`.
2. `buf[idx - del..idx]`: `del`-element uninitialized hole vacated by extracted elements.
3. `buf[idx..old_len]`: unvisited tail elements (`tail`), each satisfying `own::<T>(t)`.
4. `buf[old_len..cap]`: uninitialized spare capacity.

The borrow payload `ExtractIf_fbc` tracks two states via a shared `ghost_cell`:
- `some(pair(idx, del))`: active iteration state holding `(*vec).buf |-> ?rv`,
  `(*vec).len |-> 0`, and `RawVec(t, rv, ?alloc_id, ?buf, ?cap)` with
  `0 <= del <= idx <= end <= old_len <= cap` and `cap * std::mem::size_of::<T>() <= isize::MAX`.
- `none`: post-`Drop` state where `ExtractIf::drop` has compacted the tail left over the
  hole, restored `vec.set_len(old_len - del)`, and closed `<Vec<T, A>>.own(t, *vec)`.

### Verified Functions & Connecting Lemmas

Verified cleanly with **`0 errors found (2343 statements verified)`** (including all
1,690 statements of `raw_vec.rs`, `Vec`, `ExtractIf`, and the non-vacuity client proofs,
with `verify.sh` enforcing `>= 2000` verified statements and `No refinement errors found`),
passing both `refinement-checker` checks (`with-directives/lib.rs` vs `verified/lib.rs`, and
`--ignore-directives original/lib.rs` vs `with-directives/lib.rs`) and byte-for-byte
`diff` against both `library/alloc/src/vec/extract_if.rs` and
`library/alloc/src/raw_vec/mod.rs`:

- **`RawVec<T, A>` & `Vec::{len, as_ptr, as_mut_ptr, set_len}`** (`verified/raw_vec.rs`,
  `verified/lib.rs`): full verified `RawVec` backing storage plus verified `Vec` contracts
  and public `safety_proof`s (`Vec_share_full`, `Vec_share_mono`, `init_ref_Vec`,
  `Vec_drop` closing `<RawVec<T, A>>.own`, `Vec_send`, `Vec_sync`, and structural
  `Vec_own_mono` via `Allocator_upcast` and `array_at_lft_own_mono`) with zero
  `assume_correct` and zero `assume(false)` in any authored file.
- **`ExtractIf::new`:** Unbounded proof opening `full_borrow('a, <Vec<T, A>>.full_borrow_content(t, vec))`,
  reading `vec.len()`, bounding `start..end` via `slice_range__VeriFast_wrapper`, calling
  `vec.set_len(0)`, calling `ExtractIf_init_from_vec_buffer` to establish `ExtractIf_fbc`
  in `some(pair(start, 0))`, and closing `full_borrow_convert_strong` using
  `ExtractIf_fbc_restore_vec` (proving leak-amplification soundness for both `none` and
  `some(p)` states without requiring `thread_token(t)`).
- **`ExtractIf::next`:** Unbounded loop proof (`while self.idx < self.end`) trading the
  function lifetime token `flft` into `alloc_id.lft` via `RawVec_inv` and
  `lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft)` (sound for arbitrary
  non-`'static` allocators `A`), verifying in-bounds pointer arithmetic
  (`as_mut_ptr().add(i)`, `as_mut_ptr().add(i - self.del)` via real `RawVec::ptr`),
  exclusive access to `cur` during predicate invocation, ownership transfer on
  `Some(ptr::read(cur))`, disjoint `ptr::copy_nonoverlapping(cur, hole_slot, 1)` when
  `del > 0`, and invariant preservation across arbitrary iteration counts (including
  always-false predicates over ZST vectors with `old_len > isize::MAX` and
  `cap == usize::MAX`).
- **`ExtractIf::drop` (via `drop_body__VeriFast_wrapper<'a, T, F, A>`):** Unbounded proof
  verifying `ptr::copy` (both the non-overlapping `del >= old_len - idx` case and
  overlapping `del < old_len - idx` case) via pure inductive typed-array/byte-slice
  conversion lemmas (`array_to_u8s_bytes`, `u8s_bytes_to_array`) over lifetime-indexed
  `array_at_lft_` storage, followed by `this.vec.set_len(this.old_len - this.del)` and
  `full_borrow_convert_strong` restoring `full_borrow('a, <Vec<T, A>>.full_borrow_content(t, vec))`
  while transitioning `ExtractIf_fbc` from `some(pair(idx, del))` to `none`. Because
  VeriFast 26.10 rejects `Drop` specs on `impl<T, F, A> Drop for ExtractIf<'_, T, F, A>`
  when the anonymous lifetime `'_` does not syntactically match the struct's `'a`
  parameter, the `Drop::drop` body is verified via `drop_body__VeriFast_wrapper<'a, T, F, A>`
  with its explicit full-borrow-restoring contract, and `refinement-checker` confirms that
  `original/extract_if.rs::Drop::drop` refines delegating to it.
- **Type obligations (`Vec_own_mono`, `ExtractIf_drop`, `ExtractIf_send`,
  `ExtractIf_own_mono`):** Verified with **zero `assume(false)`** across all files authored
  in `verifast-proofs/alloc/vec/extract_if.rs/`.
- **Non-vacuity client proofs & vacuity mutants (`verified/lib.rs`, `verified/extract_if.rs`,
  `../extract_if.rs-negative/`):** Zero-`assume_correct` client proofs
  `client_extract_if__VeriFast_wrapper` + `client_extract_if_borrow__VeriFast_wrapper` start
  from ordinary caller state (only `thread_token`, `<T>.own`, `<F>.own`, `<A>.own`, `<R>.own`
  — no `<Vec>.own` or `<ExtractIf>.own` in `req`), construct a real 1-element `Vec<T, A>` via
  verified `RawVec::with_capacity_in(1, alloc)`, call `ExtractIf::new`,
  `<ExtractIf as Iterator>::next`, and `drop_body__VeriFast_wrapper`, and recover
  `<Vec<T, A>>.own`. Companion negative suite `../extract_if.rs-negative/` verifies that
  redefining `<ExtractIf>.own := false`, `<Vec>.own := false`, or `ExtractIf_fbc := false`
  makes `verifast` fail (`Cannot prove condition. (Cannot prove false.)`), and that a 1-line
  UB mutant (`set_len(this.old_len)`) is rejected by both `verifast` and `refinement-checker`.

## Caveats

1. **VeriFast flags:** Verified with `-skip_specless_fns -ignore_unwind_paths -allow_assume`:
   - `-skip_specless_fns`: `Vec::allocator`, `ExtractIf::allocator`, `ExtractIf::size_hint`,
     `Debug::fmt`, and specless helper methods in `raw_vec.rs` are skipped by VeriFast
     (none are Challenge 24 targets).
   - `-ignore_unwind_paths`: Unwind/panic paths (e.g., if `pred` panics inside `next`)
     are not verified by VeriFast.
   - `-allow_assume`: Used strictly in documented places matching upstream `verifast-proofs`:
     1. `call_pred__VeriFast_wrapper` (`assume_correct` closure call boundary, matching
        `verifast-proofs/alloc/collections/linked_list.rs`).
     2. `slice_range__VeriFast_wrapper` (`assume_correct` wrapper around `core::slice::range`
        stating its documented postcondition `0 <= start <= end <= old_len`).
     3. `Vec_send` / `Vec_sync` / `ExtractIf_send` (`is_Send` / `is_Sync` propagation through
        `unsafe impl Send for Vec<T, A>`).
     4. `ExtractIf_own_mono`, `array_at_lft_own_mono`, and `Vec_own_mono` (explicit Rust
        subtyping representation-preservation identities — layout equality, `usize`/field
        upcast identity, and byte-level `of_u8s_` preservation under `T0 <: T1`, tracking
        VeriFast issue #610). There is **zero `assume(false)`** anywhere in our authored
        files (`verified/lib.rs`, `verified/extract_if.rs`); the symlinked upstream
        `raw_vec.rs` carries its own upstream `RawVec_own_mono` / `RawVecInner_own_mono`
        entries from Challenge 19.
2. **Backing `Vec` model:** `original/lib.rs`, `with-directives/lib.rs`, and `verified/lib.rs`
   use the exact shipped `Vec<T, A> { buf: RawVec<T, A>, len: usize }` struct bridged
   directly to `verifast-proofs/alloc/raw_vec/mod.rs/` (eliminating any standalone
   replacement `RawVec` handle) and model only the subset of `Vec` methods called by
   `ExtractIf` (`len`, `as_ptr`, `as_mut_ptr`, `set_len`, `allocator`).
3. **Code changes & refinement checking:** `refinement-checker` verifies both that
   `with-directives/lib.rs` refines `verified/lib.rs` and (with `--ignore-directives`) that
   `original/lib.rs` refines `with-directives/lib.rs`, and `diff` checks that both
   `original/extract_if.rs` (`library/alloc/src/vec/extract_if.rs`) and `original/raw_vec.rs`
   (`library/alloc/src/raw_vec/mod.rs`) are byte-for-byte identical to upstream `alloc`.
4. **Target & tool soundness:** As with `linked_list.rs` and `raw_vec/mod.rs`, VeriFast
   verifies against the `rustc` target architecture and relies on VeriFast's symbolic
   execution engine and prelude specs.

## Attribution & License

- **Bridged `RawVec<T, A>` proof (`raw_vec.rs`):** Imported untouched via relative symlinks
  from accepted Challenge 19 ([`verifast-proofs/alloc/raw_vec/mod.rs`](../../raw_vec/mod.rs/),
  `model-checking/verify-rust-std` PR #422).
- **Adapted `Vec<T, A>` ownership/sharing & lifetime-trade idioms:** Informed by
  VeriFast 26.10 (`tests/rust/safe_abstraction/vec/` and `bin/rust/std/lib.rsspec`,
  MIT License, Copyright VeriFast contributors / KU Leuven) and
  [`verifast-proofs/alloc/collections/linked_list.rs`](../../collections/linked_list.rs/).
- **Newly authored in this Challenge 24 PR:**
  - `ExtractIf_fbc` ghost-cell state machine over lifetime-indexed `RawVec` buffers and
    connecting lemmas (`ExtractIf_init_from_vec_buffer`, `ExtractIf_fbc_restore_vec`).
  - Full unbounded polymorphic proofs of `ExtractIf::new`, `ExtractIf::next`, and
    `ExtractIf::drop` (`drop_body__VeriFast_wrapper`) including ZST (`cap == usize::MAX`)
    and non-`'static` allocator soundness (`lifetime_token_trade`), plus inductive
    byte-reinterpretation lemmas (`array_to_u8s_bytes`, `u8s_bytes_to_array`,
    `array__map_some_to_array`) for overlapping and non-overlapping `ptr::copy`.
  - Type obligations (`ExtractIf_drop`, `ExtractIf_send`, `ExtractIf_own_mono`) and the
    structural zero-`assume(false)` `Vec_own_mono` / `array_at_lft_own_mono` proofs.
