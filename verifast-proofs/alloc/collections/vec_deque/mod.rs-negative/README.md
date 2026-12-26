# Negative, Non-Vacuity, Consistency, and ZST-Soundness Suite for `VecDeque`

`verify.sh` stages a fresh temporary copy of `../mod.rs/` and runs **54 automated checks** (enforcing substantive proof-failure diagnostics and non-zero verified statement counts on every positive control):

1. **Positive controls (7 checks):** unmodified non-vacuity clients (`client_wrapped_generic`, `client_zst_generic`, `client_zst_unit`, `client_from_contiguous_raw_parts_in`, `client_drain_drop_bodies`, `client_dropper_drop_body`, and full crate `refinement-checker`) pass VeriFast with non-zero statement counts.
2. **Genuine 1-line UB mutants (12 mutants x 2 = 24 checks; each must fail BOTH VeriFast and `refinement-checker`):**
   - `ub1`: Off-by-one wrap in `VecDeque::wrap_add`.
   - `ub2`: Wrong copy length (`src.len().wrapping_add(1)`) in `VecDeque::copy_slice`.
   - `ub3`: Missing capacity growth (`self.grow()`) in `VecDeque::push_back_mut`.
   - `ub4`: Wrong length update (`new_len.wrapping_add(1)`) in `drain_drop_finish_tail__VeriFast_wrapper`.
   - `ub5`: Double-drop in `VecDeque::truncate` (duplicate `ptr::drop_in_place(drop_back)` call).
   - `ub6`: Use-after-drop stale `self.len` in `VecDeque::truncate` (`self.len = cur_len` leaves dropped tail live).
   - `ub7`: Double-drop in `dropper_drop_body__VeriFast_wrapper` (duplicate `ptr::drop_in_place(s)` call).
   - `ub8`: Double-drop in `drop_with_dropper__VeriFast_wrapper` (duplicate `ptr::drop_in_place(front)` call).
   - `ub9`: Use-after-drop / double-drop in `VecDeque::drop` (extra `ptr::drop_in_place(front)` after `drop_with_dropper__VeriFast_wrapper`).
   - `ub10`: Double-drop in `drain_drop_rem__VeriFast_wrapper` (duplicate `ptr::drop_in_place(front)`).
   - `ub11`: Double-drop in `drain_drop_guard_rem__VeriFast_wrapper` (duplicate `ptr::drop_in_place(back)`).
   - `ub12`: Use-after-drop / double-drop in `VecDeque::retain_mut` (`ptr::drop_in_place(&mut self[cur])` on element still owned by the deque).
3. **Vacuity mutants (10 checks, must fail inside `client_nonvacuity.rs`):**
   - `req false` injected into `VecDeque::push_back`, unsafe `VecDeque::push_unchecked`, `from_contiguous_raw_parts_in`, and all 6 RC1-inlined Drop body wrappers.
   - `VecDeque_own := false`.
4. **Consistency checks (8 checks, `//@ assert false;` must fail):**
   - Inside generic target `VecDeque::push_back`, generic client `client_wrapped_generic`, and every one of the 6 RC1-inlined Drop body wrappers (`dropper_drop_body__VeriFast_wrapper`, `drain_drop_rem__VeriFast_wrapper`, `drain_drop_guard_rem__VeriFast_wrapper`, `drain_drop_guard_zst__VeriFast_wrapper`, `join_head_and_tail_wrapping__VeriFast_wrapper`, `drain_drop_finish_tail__VeriFast_wrapper`).
5. **ZST-soundness consistency checks (5 checks):**
   - `//@ assert std::mem::size_of::<T>() > 0;` inside generic target `VecDeque::push_back` must fail.
   - `//@ assert std::mem::size_of::<T>() > 0;` inside generic client `client_wrapped_generic` must fail.
   - `//@ assert false;` immediately after `VecDeque::new_in` + opening `ring_buf` and `raw_vec::buf_mem` for generic ZST must fail.
   - `//@ assert false;` inside the `if core::mem::size_of::<T>() == 0` branch of `client_zst_generic` **after** pushing 4 ZST elements and exercising `append`, `split_off`, `retain_mut`, `rotate_*`, `pop_*`, `remove`, `shrink_to`, and `make_contiguous` must fail (proving the `size_of::<T>() == 0` execution path is reachable and free of ZST duplicate-permission contradictions).
   - `//@ assert std::mem::size_of::<T>() > 0;` inside the `size_of::<T>() == 0` branch of `client_zst_generic` must fail.
   - Note on stock VeriFast 26.10: `prelude.rsspec:13` models concrete empty structs such as `()` (`struct std_tuple_0_ {}`) and `PhantomData<T>` with C-struct `sizeof > 0`, whereas branching on `core::mem::size_of::<T>() == 0` for generic `T` genuinely exercises the `size_of::<T>() == 0` (`cap == usize::MAX`) ZST execution path; we verify both `client_zst_generic` and concrete `client_zst_unit`.
