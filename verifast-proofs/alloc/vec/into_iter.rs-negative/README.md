# Negative mutation tests for `Vec::IntoIter` VeriFast proof

Companion negative test suite to [`into_iter.rs`](../into_iter.rs/) (mirroring
[`linked_list.rs-negative`](../../collections/linked_list.rs-negative/)). `verify.sh`
stages the positive control, 9 single-line UB mutants (5 core UB mutants plus
4 `IntoIter::drop` UB mutants: 2 on shipped/inlined helpers and 2 on the
composition proof wrapper), 1 allocation-leak mutant (`mutant14` on the
composition proof wrapper), and 4 non-vacuity predicate mutants into a temporary
directory directly from
`../into_iter.rs/verified/into_iter.rs` plus zero-fuzz (`patch -F 0`) patches
(avoiding multi-thousand-line duplicate source copies), runs a **known-good
positive control** through both `verifast` (asserting `>= 3500` statements verified)
and `refinement-checker` (asserting `No refinement errors found`), and explicitly
fails (`exit 1`) if any mutant unexpectedly exits `0` or fails without its expected
diagnostic:

1. **`mutant1.patch` (`next_back` ZST misaligned read):** Replaces
   `ptr::read(self.ptr.as_ptr())` with `ptr::read(self.end)` in the ZST branch of
   `DoubleEndedIterator::next_back`. Because `self.end` is decremented by 1 byte
   (`wrapping_byte_sub(1)`), it carries no element ownership and causes UB whenever
   `align_of::<T>() > 1`.
   - Expected `verifast` diagnostic: `error: No matching heap chunks: [_]points_to<T>`
   - Expected `refinement-checker` diagnostic: `FnDef std::ptr::NonNull::<T>::as_ptr`
2. **`mutant2.patch` (`fold` omitted `self.ptr` advancement):** Omits
   `self.ptr = self.ptr.add(1)` in the non-ZST `while` loop of `Iterator::fold`,
   introducing a double-read / use-after-move UB bug on the next iteration.
   - Expected `verifast` diagnostic: `error: Cannot prove condition.`
   - Expected `refinement-checker` diagnostic: `Command kinds do not match`
3. **`mutant3.patch` (`into_vecdeque` uninitialized prefix exposure):** Replaces
   `start..end_i` with `0..end_i` in `IntoIter::into_vecdeque`, handing consumed
   uninitialized prefix slots `[0..adv)` to `VecDeque::from_contiguous_raw_parts_in`.
   - Expected `verifast` diagnostic: `error: No matching heap chunks: array_at_lft<T>`
   - Expected `refinement-checker` diagnostic: `are not equal`
4. **`mutant4.patch` (`__iterator_get_unchecked` out-of-bounds offset):** Replaces
   `self.ptr.add(i)` with `self.ptr.add(i + 1)`, causing an out-of-bounds pointer
   offset/read when `i == len - 1`.
   - Expected `verifast` diagnostic: `error: No matching heap chunks: into_iter::LiveAddRange<T>`
   - Expected `refinement-checker` diagnostic: `__iterator_get_unchecked`
5. **`mutant5.patch` (`as_slice` consumed-prefix slice base):** Replaces
   `self.ptr.as_ptr()` with `self.buf.as_ptr()` in `IntoIter::as_slice`, slicing from
   the allocation origin rather than the live front cursor.
   - Expected `verifast` diagnostic: `error: Cannot prove condition.`
   - Expected `refinement-checker` diagnostic: `are not equal`
6. **`mutant6_vacuous_own.patch` (non-vacuity):** Redefines `<IntoIter<T, A>>.own(t, it) = false`.
   - Expected `verifast` diagnostic: `error: Cannot prove condition. (Cannot prove false.)`
7. **`mutant7_vacuous_own_len.patch` (non-vacuity):** Redefines `IntoIter_own_len(t, it, len) = false`.
   - Expected `verifast` diagnostic: `error: Cannot prove condition. (Cannot prove false.)`
8. **`mutant8_vacuous_raw_buf.patch` (non-vacuity):** Redefines `IntoIter_raw_buf(t, it) = false`.
   - Expected `verifast` diagnostic: `error: Cannot prove condition. (Cannot prove false.)`
9. **`mutant9_vacuous_share.patch` (non-vacuity):** Redefines `<IntoIter<T, A>>.share(k, t, l) = false`.
   - Expected `verifast` diagnostic: `error: Cannot prove condition. (Cannot prove false.)`
10. **`mutant10_drop_double_drop.patch` (`IntoIter::drop` double-drop / use-after-drop):** Calls
    `ptr::drop_in_place(remaining)` twice inside `drop_elements__VeriFast_wrapper` (directly
    inlined into `<IntoIter as Drop>::drop` by `refinement-checker`).
    - Expected `verifast` diagnostic: `error: Cannot prove that 'dummy' is not an instance of constructor 'none'`
    - Expected `refinement-checker` diagnostic: `Terminator kinds do not match`
11. **`mutant11_dealloc_wrong_ptr.patch` (`dealloc_only` interior-pointer free):** Passes
    `self.ptr` instead of `self.buf` to `RawVec::from_nonnull_in` in `dealloc_only` (directly
    called by `DropGuard::drop`).
    - Expected `verifast` diagnostic: `error: Cannot prove condition.`
    - Expected `refinement-checker` diagnostic: `are not equal`
12. **`mutant12_drop_double_free.patch` (`IntoIter::drop` double-free):** Calls
    `this.dealloc_only()` twice in `verify_into_iter_drop_composition__VeriFast_wrapper`.
    - Expected `verifast` diagnostic: `error: Cannot prove that 'dummy' is not an instance of constructor 'none'`
13. **`mutant13_drop_use_after_free.patch` (`IntoIter::drop` use-after-free):** Reverses drop
    order in `verify_into_iter_drop_composition__VeriFast_wrapper`, calling `this.dealloc_only()`
    before `drop_elements__VeriFast_wrapper(this)`.
    - Expected `verifast` diagnostic: `error: No matching heap chunks: into_iter::IntoIter_raw_buf<T, A>`
14. **`mutant14_drop_skip_dealloc.patch` (`IntoIter::drop` leaked backing buffer):** Omits
    `this.dealloc_only()` in `verify_into_iter_drop_composition__VeriFast_wrapper`.
    - Expected `verifast` diagnostic: `error: No matching heap chunks: points_to_<std::ptr::NonNull<T>>`
