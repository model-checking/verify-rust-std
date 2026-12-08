# Negative UB-Mutant Verification Suite for `Vec` Iterator Specialization (`spec_iter.rs`)

This negative-control suite verifies that both `verifast` and `refinement-checker` reject
four genuine 1-line UB mutations applied (with `patch -F 0`) to the verified
`spec_iter.rs` proof suite, while first confirming that the unmutated proof passes both
tools as a positive control:

1. **`mutant1.patch` (`spec_from_iter_nested.rs`):** `vec.set_len(2)` instead of
   `vec.set_len(1)` exposes uninitialized slot `1` in the returned `Vec`.
2. **`mutant2.patch` (`spec_from_iter.rs`):** `ptr::copy(src_p, dst_p, 0)` instead of
   `ptr::copy(src_p, dst_p, copy_len)` leaves the consumed prefix `[0..adv)` uninitialized
   in the reused buffer when `has_advanced` is true.
3. **`mutant3.patch` (`spec_extend.rs`):** Removing
   `iterator.forget_remaining_elements_and_dealloc()` in `SpecExtend<T, IntoIter<T, A2>>`
   leaves moved-out elements owned by both `self` and `iterator`, triggering double-drop UB
   when `iterator` drops at scope exit.
4. **`mutant4.patch` (`lib.rs` `Vec::extend_desugared`):** `self.set_len(len + 2)` instead
   of `self.set_len(len + 1)` advances `len` past the initialized slot (and overflows
   `usize`) inside the unbounded `while let Some(element)` loop.
5. **`mutant5_vacuous_vec_own.patch` (non-vacuity):** Redefines `<Vec<T, A>>.own(t, v) = false`.
   Must fail `verifast` (`Cannot prove condition. (Cannot prove false.)`).
6. **`mutant6_vacuous_vec_parts.patch` (non-vacuity):** Redefines `Vec_parts(...) = false`.
   Must fail `verifast` (`Cannot prove condition. (Cannot prove false.)`).
7. **`mutant7_vacuous_into_iter_own.patch` (non-vacuity):** Redefines `<IntoIter<T, A>>.own(t, it) = false`.
   Must fail `verifast` (`Cannot prove condition. (Cannot prove false.)`).
8. **`mutant8_vacuous_trivial_clone_slice_pre.patch` (non-vacuity):** Redefines `TrivialClone_slice_pre(k, t, s) = false`.
   Must fail `verifast` (`Cannot prove condition. (Cannot prove false.)`).
