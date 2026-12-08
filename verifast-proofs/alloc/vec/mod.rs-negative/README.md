Negative & non-vacuity regression suite for the `alloc::vec::mod.rs` VeriFast 26.10 proof.

First runs **5 unmodified positive controls** (`verified_base`, `client`, `verified_trivial_base`, `client_trivial`, and `set_len_on_drop_proof.rs`), verifying that `verifast` (`0 errors found`) and `refinement-checker` succeed cleanly before injecting any mutations.

Then runs **19 negative & non-vacuity tests** (5 staged real-`alloc` UB faults + 2 zero-`assume` `SetLenOnDrop` companion faults + 12 mandatory non-vacuity mutants `V1`–`V5c`) and confirms that VeriFast rejects every mutant with its exact mutated-term / `Cannot prove false` diagnostic (and `refinement-checker` rejects all 5 staged-crate UB mutants with a clean `^ERROR: In function ...` mismatch and zero `Fatal error` exceptions):

### Staged Real-`alloc` UB Faults (5)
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

### Companion `SetLenOnDrop` Faults (2)
6. (`5a`) `SetLenOnDropTrait::drop` (companion `impl<'a> Drop`): `*self.len = self.local_len;`
   -> `*self.len = usize::MAX;` (non-overflowing OOB length writeback — rejected by
   VeriFast with `Cannot prove 18446744073709551615 <= bound`).
7. (`5b`) `SetLenOnDrop::drop_writeback_exact` (companion safe helper):
   `*self.len = self.local_len;` -> `*self.len = self.local_len.wrapping_sub(1);`
   (non-overflowing wrong-value length writeback — rejected by VeriFast with
   `Cannot prove ... == get_SetLenOnDrop_local_len(s0)`).

### Non-Vacuity Mutants (`V1`–`V5c`, 12)
8–10. (`V1`–`V3`) Redefine core predicates `pred Vec<T, A>`, `pred<T, A> <Vec<T, A>>.own`,
      and `pred RawVec<T, A>` to `false` -> rejected when the safe-Rust client calls `Vec::new_in`.
11–16. (`V4a`–`V4f`) Inject `false` into `req` of every verified target (`default spec_extend_with`,
       `extend_desugared`, `retain_mut`, `dedup_by`, `dedup_tail`, `TrivialClone spec_extend_with`)
       -> rejected at the corresponding safe-Rust client call site (`Cannot prove false`).
17–19. (`V5a`–`V5c`) Redefine companion predicates `SetLenOnDrop_fbc`, `SetLenOnDrop_guarded`,
       and `<SetLenOnDropTrait<'a>>.own` to `false` -> rejected in the companion client proofs.
