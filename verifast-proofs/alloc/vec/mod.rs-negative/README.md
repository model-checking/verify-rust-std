Negative & non-vacuity regression suite for the `alloc::vec::mod.rs` VeriFast 26.10 proof.

First runs **5 unmodified positive controls** (`verified_base`, `client`, `verified_trivial_base`, `client_trivial`, and `set_len_on_drop_proof.rs`), verifying that `verifast` (`0 errors found`) and `refinement-checker` succeed cleanly before injecting any mutations.

Then runs **26 negative & non-vacuity tests** (9 staged real-`alloc` UB faults + 2 zero-`assume` `SetLenOnDrop` companion faults + 15 mandatory non-vacuity mutants `V1`–`V5c`) and confirms that VeriFast rejects every mutant with its exact mutated-term / `Cannot prove false` diagnostic (and `refinement-checker` rejects all 9 staged-crate UB mutants with a clean `^ERROR: In function ...` mismatch and zero `Fatal error` exceptions):

### Staged Real-`alloc` UB Faults (9)
1. `Vec::extend_desugared`: `base_ptr.add(len)` -> `base_ptr.add(len + 1)`
   (OOB write past reserved spare slot — rejected by VeriFast on
   `ptr_add_(base_ptr, (len0 + 1)` and by `refinement-checker`).
2. Default `SpecExtendWith::spec_extend_with`: `ptr.add(1)` -> `ptr.add(1).add(1)`
   (OOB +2 pointer stride — rejected by VeriFast on `Pointer may be out of bounds` /
   `ptr_add_` and cleanly by `refinement-checker` with `^ERROR: In function`).
3. `TrivialClone` `SpecExtendWith::spec_extend_with`: deletes
   `unsafe { ptr.add(i).copy_from_nonoverlapping(&value, 1) };`
   (write-omission publishing uninitialized memory — rejected by VeriFast and by `refinement-checker`).
4. `Vec::retain_mut`: `g.v.as_mut_ptr().add(g.read)` -> `g.v.as_mut_ptr().add(g.read + 1)`
   (OOB read past initialized prefix — rejected by VeriFast on
   `PanicGuard_read(g_cur) + 1` and by `refinement-checker`).
5. `Vec::dedup_tail`: `start.add(gap.read)` -> `start.add(gap.read + 1)`
   (OOB read past initialized prefix — rejected by VeriFast on
   `FillGapOnDrop_read(gap_cur) + 1` and by `refinement-checker`).
6. `Vec::dedup_by`: `start.add(first_duplicate_idx)` -> `start.add(first_duplicate_idx + 1)`
   (OOB read past initialized prefix in the scan loop — rejected by VeriFast on
   `ptr_add_(start, (first_duplicate_idx + 1)` and cleanly by `refinement-checker`).
7. `Vec::truncate`: `self.as_mut_ptr().add(len).cast_slice(remaining_len)` ->
   `self.as_mut_ptr().add(len + 1).cast_slice(remaining_len)`
   (OOB slice drop past initialized prefix — rejected by VeriFast on
   `Pointer may be out of bounds` / `(len + 1)` and cleanly by `refinement-checker`).
8. `Vec::clear`: deletes `self.len = 0;` before `ptr::drop_in_place(elems);`
   (double-drop / stale length leaving dropped elements live — rejected by VeriFast on
   `0 = get_vec::Vec_len` and cleanly by `refinement-checker`).
9. `<Vec<T, A> as Drop>::drop`: `let l = self.len;` -> `let l = self.len | 1;`
   (non-overflowing OOB / uninitialized slice drop when `len == 0` — rejected by VeriFast on
   `No matching heap chunks: ... array_at_lft<T>(_, strip_pointer_metadata(s), ptr_len(s)`
   and cleanly by `refinement-checker`).

### Companion `SetLenOnDrop` Faults (2)
10. (`5a`) `SetLenOnDropTrait::drop` (companion `impl<'a> Drop`): `*self.len = self.local_len;`
    -> `*self.len = usize::MAX;` (non-overflowing OOB length writeback — rejected by
    VeriFast with `Cannot prove 18446744073709551615 <= bound`).
11. (`5b`) `SetLenOnDrop::drop_writeback_exact` (companion safe helper):
    `*self.len = self.local_len;` -> `*self.len = self.local_len.wrapping_sub(1);`
    (non-overflowing wrong-value length writeback — rejected by VeriFast with
    `Cannot prove ... == get_SetLenOnDrop_local_len(s0)`).

### Non-Vacuity Mutants (`V1`–`V5c`, 15)
12–14. (`V1`–`V3`) Redefine core predicates `pred Vec<T, A>`, `pred<T, A> <Vec<T, A>>.own`,
       and `pred RawVec<T, A>` to `false` -> rejected when the safe-Rust client calls `Vec::new_in`.
15–23. (`V4a`–`V4i`) Inject `false` into `req` of every verified target (`default spec_extend_with`,
       `extend_desugared`, `retain_mut`, `dedup_by`, `dedup_tail`, `TrivialClone spec_extend_with`,
       `truncate`, `clear`, and `<Vec<T, A> as Drop>::drop`) -> rejected at the corresponding
       safe-Rust client call site or Drop prototype check (`Cannot prove false`).
24–26. (`V5a`–`V5c`) Redefine companion predicates `SetLenOnDrop_fbc`, `SetLenOnDrop_guarded`,
       and `<SetLenOnDropTrait<'a>>.own` to `false` -> rejected in the companion client proofs.
