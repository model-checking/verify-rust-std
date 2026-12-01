# Negative mutation tests for `Vec::IntoIter` VeriFast proof

Companion negative test suite to [`into_iter.rs`](../into_iter.rs/) (mirroring
[`linked_list.rs-negative`](../../collections/linked_list.rs-negative/)). `verify.sh`
first runs a **known-good positive control** (`../into_iter.rs/verified/lib.rs`) through
both `verifast` and `refinement-checker` with the exact same compiler arguments, enforces
each mutant's exact 1-line diff against `../into_iter.rs/verified/into_iter.rs` via
`mutant1.patch` and `mutant2.patch`, and explicitly fails (`exit 1`) if either tool
unexpectedly exits `0` or fails without its expected diagnostic:

1. **`mutant1_zst_next_back_read_end` (`mutant1.patch`):** Replaces
   `ptr::read(self.ptr.as_ptr())` with `ptr::read(self.end)` in the ZST branch of
   `DoubleEndedIterator::next_back`. Because `self.end` is decremented by 1 byte
   (`wrapping_byte_sub(1)`), this read is rejected because `self.end` carries no element
   ownership and causes UB whenever `align_of::<T>() > 1`.
   - Expected `verifast` diagnostic: `error: No matching heap chunks: [_]points_to<T>`
   - Expected `refinement-checker` diagnostic: `FnDef std::ptr::NonNull::<T>::as_ptr`
2. **`mutant2_fold_skip_ptr_advance` (`mutant2.patch`):** Omits
   `self.ptr = self.ptr.add(1)` in the non-ZST `while` loop of `Iterator::fold`,
   introducing a double-read / use-after-move UB bug on the next iteration.
   - Expected `verifast` diagnostic: `error: Cannot prove condition.`
   - Expected `refinement-checker` diagnostic: `Command kinds do not match`

`update.sh` regenerates both mutants directly from the updated positive proof
`../into_iter.rs/verified/into_iter.rs` plus `mutant1.patch` / `mutant2.patch`.
