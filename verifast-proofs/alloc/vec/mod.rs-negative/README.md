Negative regression suite for the `alloc::vec::mod.rs` VeriFast 26.10 proof.

First runs a **positive control** on the unmodified staged crate (`verified_base`)
and unmodified companion proof (`set_len_on_drop_proof.rs`), verifying that both
`verifast` (`0 errors found`) and `refinement-checker` succeed cleanly before
injecting any mutations.

Then injects 6 targeted 1-line faults (4 in the staged `alloc` crate + 2 in
the zero-`assume` `SetLenOnDrop` companion proof) and confirms that VeriFast
rejects every mutant with its exact mutated-term diagnostic (and
`refinement-checker` rejects all 4 staged-crate mutants with a clean
`^ERROR: In function ...` mismatch and zero `Fatal error` exceptions):

1. `Vec::extend_desugared`: `base_ptr.add(len)` -> `base_ptr.add(len + 1)`
   (OOB write past reserved spare slot — rejected by VeriFast on
   `ptr_add_(base_ptr, (len0 + 1)` and by `refinement-checker`).
2. Default `SpecExtendWith::spec_extend_with`: `ptr.add(1)` -> `ptr.add(1).add(1)`
   (OOB +2 pointer stride — rejected by VeriFast on `Pointer may be out of bounds` /
   `ptr_add_` and cleanly by `refinement-checker` with `^ERROR: In function`).
3. `Vec::retain_mut`: `g.v.as_mut_ptr().add(g.read)` -> `g.v.as_mut_ptr().add(g.read + 1)`
   (OOB read past initialized prefix — rejected by VeriFast on
   `PanicGuard_read(g_cur) + 1` and by `refinement-checker`).
4. `Vec::dedup_tail`: `start.add(gap.read)` -> `start.add(gap.read + 1)`
   (OOB read past initialized prefix — rejected by VeriFast on
   `FillGapOnDrop_read(gap_cur) + 1` and by `refinement-checker`).
5a. `SetLenOnDropTrait::drop` (companion `impl<'a> Drop`): `*self.len = self.local_len;`
    -> `*self.len = usize::MAX;` (non-overflowing OOB length writeback — rejected by
    VeriFast with `Cannot prove 18446744073709551615 <= bound`).
5b. `SetLenOnDrop::drop_writeback_exact` (companion safe helper):
    `*self.len = self.local_len;` -> `*self.len = self.local_len.wrapping_sub(1);`
    (non-overflowing wrong-value length writeback — rejected by VeriFast with
    `Cannot prove ... == get_SetLenOnDrop_local_len(s0)`).
