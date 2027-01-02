# Verification of `core::slice::rotate` with VeriFast

This directory contains a complete, unbounded, polymorphic-`T` safety and functional correctness proof of [`library/core/src/slice/rotate.rs`](../../../../library/core/src/slice/rotate.rs) using stock VeriFast 26.10 and `refinement-checker`.

## Scope

All 6 functions in `library/core/src/slice/rotate.rs` are verified across both the default configuration and `--cfg feature="optimize_for_size"`:

- `ptr_rotate<T>`: early returns for ZST (`T::IS_ZST`) and zero splits (`left == 0 || right == 0`), the `MaybeUninit<usize>` word-reinterpretation fast-path, and dispatch.
- `ptr_rotate_dispatch<T>`: strategy selection across memmove, gcd, and swap.
- `ptr_rotate_memmove<T>`: 256-byte `([usize; 32], [T; 0])` stack buffer rotation for both `left <= right` and `left > right` using stock `ptr::copy` and `ptr::copy_nonoverlapping`.
- `ptr_rotate_gcd<T>`: juggling cycle-walk algorithm, side-effect computation of `gcd(left + right, right)` via Bézout's identity, and cycle-partition bijection across all `gcd` rounds.
- `ptr_rotate_swap<T>`: Gries-Mills block-swap algorithm with both inner loops (`left >= right` and `left < right`) and the tail handoff to `ptr_rotate_memmove`.
- `const_min`: safe `const` minimum helper.

Each rotation function satisfies the functional postcondition:

```
ens (mid - left)[..left + right] |-> rotate_list(left, xs);
```

where `rotate_list(left, xs) == append(drop(left, xs), take(left, xs))`. Machine-checked ghost lemmas `rotate_list_index_spec` and `foreach_rotate` further prove the index-wise identity `nth(j, rotate_list(left, xs)) == nth((j + left) % (left + right), xs)` and element ownership preservation (`foreach(xs, p)` -> `foreach(rotate_list(left, xs), p)`), ensuring no element is duplicated, lost, invalidated, or leaked (including for `NonZero` and `Drop` types).

## Caveats & Trusted Computing Base (TCB)

- **`-ignore_unwind_paths`**: No user code executes during rotation (`T` values are only moved bitwise, never dropped or cloned), so no unwinding occurs inside `rotate.rs`.
- **`-allow_assume` (zero `assume(...)` statements in proofs)**: Enabled solely for 6 minimal 1-line `*__VeriFast_wrapper` shims with `//@ assume_correct` (inlined by `refinement-checker` against unmodified `original/rotate.rs`) that supply specs missing from stock VeriFast 26.10's `std/lib.rsspec`:
  - `size_of_buf__VeriFast_wrapper` (`size_of::<[usize; 32]>() == 32 * size_of::<usize>()`)
  - `size_of_4_usizes__VeriFast_wrapper` (`size_of::<[usize; 4]>() == 4 * size_of::<usize>()`)
  - `maybe_uninit_uninit__VeriFast_wrapper` (`MaybeUninit::uninit`)
  - `maybe_uninit_as_mut_ptr__VeriFast_wrapper` (`MaybeUninit::as_mut_ptr`)
  - `ptr_replace__VeriFast_wrapper` (`*mut T::replace`)
  - `ptr_swap_nonoverlapping__VeriFast_wrapper` (`ptr::swap_nonoverlapping`)
- **`verified/rotate_axioms.rsspec`**: Contains only two explicit layout/reinterpretation axiom pairs:
  1. Rust's documented `([usize; 32], [T; 0])` stack buffer layout guarantee (`buf_tuple_to_array_` / `array__to_buf_tuple`, permitted by Challenge 36 `Assumptions`).
  2. Word-chunk reinterpretation (`elem_to_words`, `elem_to_words_len`, `array_to_maybe_uninit_words`, `maybe_uninit_words_to_array`), instantiated solely at `W = std::mem::MaybeUninit<usize>` in `ptr_rotate`. Stock VeriFast 26.10 models `MaybeUninit<T>` via `MaybeUninit::inner : option<T>` (`std/lib.rsspec:433`), which cannot distinguish partially-initialized words containing padding bytes; the word-chunk rotation equivalence (`rotate_elems_to_words`) itself is machine-checked without axioms.
- **`-allow_dead_code` (only on `--cfg feature="optimize_for_size"`)**: Under `optimize_for_size`, the three `!cfg!(feature = "optimize_for_size")` branches are statically unreachable by construction.
