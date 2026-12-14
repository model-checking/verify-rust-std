# Negative, Non-Vacuity, Consistency, and ZST-Soundness Suite for `VecDeque`

`verify.sh` stages a fresh temporary copy of `../mod.rs/` and checks:

1. **Positive controls:** unmodified non-vacuity clients (`client_wrapped_generic`, `client_zst_generic`, `client_zst_unit`) pass VeriFast.
2. **Genuine 1-line UB mutants** (must fail **both** VeriFast and `refinement-checker`):
   - Off-by-one wrap in `VecDeque::wrap_add`.
   - Wrong copy length (`src.len().wrapping_add(1)`) in `VecDeque::copy_slice`.
   - Missing capacity growth (`self.grow()`) in `VecDeque::push_back_mut`.
   - Wrong length update (`new_len.wrapping_add(1)`) in `drain_drop_finish_tail__VeriFast_wrapper`.
3. **Vacuity mutants** (must fail inside `client_nonvacuity.rs`):
   - `req false` injected into `VecDeque::push_back`.
   - `VecDeque_own := false`.
   - `req false` injected into unsafe `VecDeque::push_unchecked`.
4. **Consistency checks** (`//@ assert false;` must fail):
   - Inside generic target `VecDeque::push_back`.
   - Inside generic client `client_wrapped_generic`.
5. **ZST-soundness consistency checks**:
   - `//@ assert std::mem::size_of::<T>() > 0;` inside generic target `VecDeque::push_back` must fail.
   - `//@ assert std::mem::size_of::<T>() > 0;` inside generic client `client_wrapped_generic` must fail.
   - `//@ assert false;` inside the `if core::mem::size_of::<T>() == 0` branch of `client_zst_generic` **after** pushing 4 ZST elements and exercising `append`, `split_off`, `retain_mut`, `rotate_*`, `pop_*`, `remove`, `shrink_to`, and `make_contiguous` must fail (proving the `size_of::<T>() == 0` execution path is reachable and free of ZST duplicate-permission contradictions).
   - `//@ assert std::mem::size_of::<T>() > 0;` inside the `size_of::<T>() == 0` branch of `client_zst_generic` must fail.
   - Note on stock VeriFast 26.10: `prelude.rsspec:13` models concrete empty structs such as `()` (`struct std_tuple_0_ {}`) and `PhantomData<T>` with C-struct `sizeof > 0`, whereas branching on `core::mem::size_of::<T>() == 0` for generic `T` genuinely exercises the `size_of::<T>() == 0` (`cap == usize::MAX`) ZST execution path; we verify both `client_zst_generic` and concrete `client_zst_unit`.
