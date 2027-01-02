# Full verification of `core::slice::rotate` with VeriFast

This directory contains a whole-file separation-logic verification of [`library/core/src/slice/rotate.rs`](../../../../library/core/src/slice/rotate.rs) using stock VeriFast `26.10` and `refinement-checker`, without `-skip_specless_fns`.

## Verified functions (6/6)

- `ptr_rotate<T>`: verifies early exits (`T::IS_ZST`, `left == 0`, `right == 0`), word-aligned `MaybeUninit<usize>` rescaling (`size_of::<T>() > size_of::<[usize; 4]>()`, `size_of::<T>() % size_of::<usize>() == 0`, `align_of::<T>() >= align_of::<usize>()`), and direct dispatch across arbitrary polymorphic `T` (including non-`Copy` types with ownership/drop invariants and types with uninitialized padding bytes) and unbounded `left, right: usize`, preserving exact raw-byte representation and per-element ownership `foreach(vs1, elem_pred)`.
- `ptr_rotate_dispatch<T>`: verifies arithmetic safety (`size_of::<T>() != 0` division) and branch selection across `ptr_rotate_memmove`, `ptr_rotate_gcd`, and `ptr_rotate_swap`. In the word-rescaling mode (`raw_bytes == true`, `size_of::<T>() == size_of::<usize>()`), proves `ptr_rotate_gcd` is unreachable and delegates directly on raw bytes `list<option<u8>>` to `ptr_rotate_memmove` or `ptr_rotate_swap`, preserving every initialized and uninitialized padding byte without round-tripping through lossy `MaybeUninit<usize>` values.
- `ptr_rotate_memmove<T>`: proves stack buffer capacity bounds (`min(left, right) * size_of::<T>() <= size_of::<BufType>()`), non-null/alignment preconditions, disjoint `copy_nonoverlapping`, overlapping `ptr::copy` with `0 < |offset| <= count`, and exact byte-level functional rotation `list_rotate(left * size_of::<T>(), bs)` over `list<option<u8>>`.
- `ptr_rotate_gcd<T>`: proves pointer offset bounds, single-hole initialization tracking, and linear per-element `elem_pred` ownership preservation across both the initial GCD-finding cycle and all remaining `1..gcd` cycles.
- `ptr_rotate_swap<T>`: proves non-overlapping raw-byte block swaps, pointer arithmetic and alignment bounds, tail delegation to `ptr_rotate_memmove`, and exact byte-level functional rotation `list_rotate(left * size_of::<T>(), bs)` over `list<option<u8>>`.
- `const_min`: proves exact minimum selection without unwinding.

## Caveats

- Verified **without `-ignore_unwind_paths`** (`on_unwind_ens false;` on all 6 functions, using `-allow_dead_code` solely for the provably unreachable unwind landing pads emitted by `rustc` around `tmp: T` in `ptr_rotate_gcd`).
- Uses `-allow_assume` solely for:
  1. Single-expression `*__VeriFast_wrapper` specifications of `core` primitives (`T::IS_ZST`, raw-byte `ptr::copy_nonoverlapping`, alignment- and overlap-bounded `ptr::copy` (`0 < |offset| <= count`, non-null, `align_of::<T>()`-aligned), `MaybeUninit::uninit`, `MaybeUninit::as_mut_ptr`, `(*mut T)::replace`, raw-byte `ptr::swap_nonoverlapping`, and `size_of::<[usize; 4|32]>()`) — all inlined and checked by `refinement-checker` against `original/rotate.rs`.
  2. One pure arithmetic lemma `power_of_2_divides` (`is_power_of_2(a) && is_power_of_2(b) && b <= a ==> a % b == 0`), because `std::alloc::is_power_of_2` is declared abstract in stock VeriFast `26.10`'s `prelude_core.rsspec`.
