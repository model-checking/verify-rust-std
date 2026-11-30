# Partial verification of `Vec::ExtractIf` with VeriFast

With certain [caveats](#caveats), this proof proves unbounded, polymorphic
[soundness](https://doc.rust-lang.org/nomicon/working-with-unsafe.html) of
`alloc::vec::ExtractIf::new`, `alloc::vec::ExtractIf::next`, and
`alloc::vec::ExtractIf::drop` for arbitrary element types `T` (including
zero-sized types with capacity up to `usize::MAX` and `old_len > isize::MAX`),
arbitrary filter predicates `F: FnMut(&mut T) -> bool`, and arbitrary allocators
`A: Allocator`.

## Proof Overview

### ZST-Sound Concrete `Vec<T, A>` & `ExtractIf_fbc`

VeriFast 26.10's built-in `std/lib.rsspec:1704` (`Vec_inv`) carries a stale
`capacity <= isize::MAX` axiom that contradicts zero-sized `Vec`s (`cap == usize::MAX`)
and requires `thread_token(t)` in `Vec_to_own` (`std/lib.rsspec:1714`). To avoid any
contradiction with `std/lib.rsspec:1704`, `original/lib.rs` and `verified/lib.rs`
define a minimal concrete `Vec<T, A>` (`ptr`, `cap`, `len`, `alloc`) matching
`library/alloc/src/vec/mod.rs`'s real ZST-sound invariant
`v.cap * std::mem::size_of::<T>() <= isize::MAX` (consistent with VeriFast's own
`prelude_core.rsspec:253` `array__inv`), with fully verified implementations and
public `safety_proof`s for `Vec::{len, as_ptr, as_mut_ptr, set_len}` (zero
`assume_correct` on any `Vec` method).

`ExtractIf<'a, T, F, A>` mutably borrows a `Vec<T, A>` whose length is temporarily set
to `0` by `ExtractIf::new` (leak amplification guard) while partitioning `buf[0..cap]`
into four disjoint regions:

1. `buf[..idx - del]`: retained elements (`retained`), each satisfying `own::<T>(t)`.
2. `buf[idx - del..idx]`: `del`-element uninitialized hole vacated by extracted elements.
3. `buf[idx..old_len]`: unvisited tail elements (`tail`), each satisfying `own::<T>(t)`.
4. `buf[old_len..cap]`: uninitialized spare capacity.

The borrow payload `ExtractIf_fbc` tracks two states via a shared `ghost_cell`:
- `some(pair(idx, del))`: active iteration state (`0 <= del <= idx <= end <= old_len <= cap`
  and `cap * std::mem::size_of::<T>() <= isize::MAX`).
- `none`: post-`Drop` state where `ExtractIf::drop` has compacted the tail left over the
  hole, restored `vec.set_len(old_len - del)`, and closed `<Vec<T, A>>.own(t, *vec)`.

### Verified Functions & Connecting Lemmas

Verified cleanly with **`0 errors found (453 statements verified)`**, passing
`refinement-checker` against `original/lib.rs` and byte-for-byte `diff` against
`library/alloc/src/vec/extract_if.rs`:

- **`Vec::{len, as_ptr, as_mut_ptr, set_len}`** (`verified/lib.rs`): verified field-level
  and public `safety_proof` contracts (`Vec_share_full`, `Vec_share_mono`, `init_ref_Vec`,
  `Vec_drop`, `Vec_send`, `Vec_own_mono`) with zero `assume_correct`.
- **`ExtractIf::new`:** Unbounded proof opening `full_borrow('a, <Vec<T, A>>.full_borrow_content(t, vec))`,
  reading `vec.len()`, bounding `start..end` via `slice_range__VeriFast_wrapper`, calling
  `vec.set_len(0)`, calling `ExtractIf_init_from_vec_buffer` to establish `ExtractIf_fbc`
  in `some(pair(start, 0))`, and closing `full_borrow_convert_strong` using
  `ExtractIf_fbc_restore_vec` (proving leak-amplification soundness for both `none` and
  `some(p)` states without requiring `thread_token(t)`).
- **`ExtractIf::next`:** Unbounded loop proof (`while self.idx < self.end`) verifying
  in-bounds pointer arithmetic (`as_mut_ptr().add(i)`, `as_mut_ptr().add(i - self.del)`),
  exclusive access to `cur` during predicate invocation, ownership transfer on
  `Some(ptr::read(cur))`, disjoint `ptr::copy_nonoverlapping(cur, hole_slot, 1)` when
  `del > 0`, and invariant preservation across arbitrary iteration counts (including
  always-false predicates over ZST vectors with `old_len > isize::MAX` and
  `cap == usize::MAX`).
- **`ExtractIf::drop` (via `drop_body__VeriFast_wrapper<'a, T, F, A>`):** Unbounded proof
  verifying `ptr::copy` (both the non-overlapping `del >= old_len - idx` case and
  overlapping `del < old_len - idx` case) via pure inductive typed-array/byte-slice
  conversion lemmas (`array_to_u8s_bytes`, `u8s_bytes_to_array`), followed by
  `self.vec.set_len(self.old_len - self.del)` and `full_borrow_convert_strong` restoring
  `full_borrow('a, <Vec<T, A>>.full_borrow_content(t, vec))` while transitioning
  `ExtractIf_fbc` from `some(pair(idx, del))` to `none`. Because VeriFast 26.10 rejects
  `Drop` specs on `impl<T, F, A> Drop for ExtractIf<'_, T, F, A>` when the anonymous
  lifetime `'_` does not syntactically match the struct's `'a` parameter, the exact
  `Drop::drop` contract and body are verified in `drop_body__VeriFast_wrapper<'a, T, F, A>`,
  and `refinement-checker` confirms that `original/extract_if.rs::Drop::drop` refines
  delegating to it.
- **Type obligations (`ExtractIf_drop`, `ExtractIf_send`, `ExtractIf_own_mono`):** Verified
  with zero `assume(false)`.

## Caveats

1. **VeriFast flags:** Verified with `-skip_specless_fns -ignore_unwind_paths -allow_assume`:
   - `-skip_specless_fns`: `Vec::allocator`, `ExtractIf::allocator`, `ExtractIf::size_hint`,
     and `Debug::fmt` are skipped by VeriFast (none are Challenge 24 targets).
   - `-ignore_unwind_paths`: Unwind/panic paths (e.g., if `pred` panics inside `next`)
     are not verified by VeriFast.
   - `-allow_assume`: Used strictly in four documented places:
     1. `call_pred__VeriFast_wrapper` (`assume_correct` closure call boundary, matching
        `verifast-proofs/alloc/collections/linked_list.rs`).
     2. `slice_range__VeriFast_wrapper` (`assume_correct` wrapper around `core::slice::range`
        stating its documented postcondition `0 <= start <= end <= old_len`).
     3. `Vec_send` / `ExtractIf_send` (`is_Send` propagation through `unsafe impl Send for Vec<T, A>`).
     4. `Vec_own_mono` / `ExtractIf_own_mono` (`upcast` on `usize` is identity, tracking
        VeriFast issue #610).
   - There is **zero `assume(false)`** anywhere in this proof.
2. **Backing `Vec` model:** `original/lib.rs` and `verified/lib.rs` model the fields and
   buffer-access methods of `alloc::vec::Vec` used by `ExtractIf` (`ptr`, `cap`, `len`,
   `alloc`; `Vec_alloc_handle` abstracts the untouched `RawVec` allocation ownership,
   separately verified in `verifast-proofs/alloc/raw_vec/mod.rs/`).
3. **Code changes & refinement checking:** `refinement-checker` verifies that
   `original/lib.rs` refines `verified/lib.rs`, and `diff` checks that
   `original/extract_if.rs` is byte-for-byte identical to `library/alloc/src/vec/extract_if.rs`.
4. **Target & tool soundness:** As with `linked_list.rs` and `raw_vec/mod.rs`, VeriFast
   verifies against the `rustc` target architecture and relies on VeriFast's symbolic
   execution engine and prelude specs.
