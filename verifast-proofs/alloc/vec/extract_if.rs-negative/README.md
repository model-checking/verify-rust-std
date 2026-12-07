# Negative & Non-Vacuity Tests for `alloc::vec::extract_if` VeriFast Proof

This suite validates that the positive VeriFast proof in `../extract_if.rs/` is neither vacuous nor permissive of memory-safety bugs:

1. **Positive control**: confirms the unmutated proof passes both `verifast` and `refinement-checker`.
2. **Mutant 1 (`mutant1_vacuous_extract_if_own.patch`, non-vacuity)**: redefines `<ExtractIf<'a, T, F, A>>.own(t, ex) = false`. Must fail `verifast` (`Cannot prove condition. (Cannot prove false.)`), proving `<ExtractIf>.own` is genuinely established (by `ExtractIf::new` and the client proof `client_extract_if__VeriFast_wrapper`).
3. **Mutant 2 (`mutant2_vacuous_vec_own.patch`, non-vacuity)**: redefines `<Vec<T, A>>.own(t, v) = false`. Must fail `verifast` (`Cannot prove condition. (Cannot prove false.)`), proving `<Vec>.own` is genuinely established from ordinary caller state (`RawVec::with_capacity_in`).
4. **Mutant 3 (`mutant3_vacuous_extract_if_fbc.patch`, non-vacuity)**: redefines `ExtractIf_fbc(...)() = false`. Must fail `verifast` (`Cannot prove condition. (Cannot prove false.)`).
5. **Mutant 4 (`mutant4_uninit_set_len.patch`, 1-line UB)**: changes `this.vec.set_len(this.old_len - this.del)` to `this.vec.set_len(this.old_len)` in `drop_body__VeriFast_wrapper`, exposing deleted uninitialized slots. Must fail both `verifast` (`No matching heap chunks: array_at_lft<T>`) and `refinement-checker`.
