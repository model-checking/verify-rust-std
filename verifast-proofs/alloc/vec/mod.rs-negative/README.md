# Negative VeriFast Proofs for `Vec::extend_desugared` and `SpecExtendWith::spec_extend_with`

Dynamically injects two 1-line out-of-bounds UB mutations into copies of `../mod.rs/verified/` in a temporary staging directory:
1. `Vec::extend_desugared`: `let dst = base_ptr.add(len);` -> `let dst = base_ptr.add(len + 1);` (must fail `verifast` with `"No matching heap chunks"` and fail `refinement-checker`).
2. `default fn SpecExtendWith::spec_extend_with`: `ptr = unsafe { ptr.add(1) };` -> `ptr = unsafe { ptr.add(2) };` (must fail `verifast` with `"Pointer may be out of bounds"` / `"No matching heap chunks"` and fail `refinement-checker`).

`verify.sh` explicitly aborts with exit status 1 if any mutant unexpectedly passes `verifast`, fails `verifast` without the expected diagnostic, or passes `refinement-checker`.
