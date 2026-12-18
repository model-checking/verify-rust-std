# Challenge 4: negative tests

Each file in `mutants/` is a patch to `../node.rs/verified/` that breaks the proof or the code. `verify.sh` checks that every one
of them is refused, with debug assertions on and with them off:

- First, the proof without mutants has to pass, with the same VeriFast, the same refinement checker and the same options: the
  refinement check of `verified/` against `with-directives/`, and every declaration that a mutant changes. Otherwise a mutant
  could fail for a reason of its own.
- A mutant marked `Refused-by: verifast` has to be refused by VeriFast, with the message that starts as its `Expect` field says.
  VeriFast checks only the declaration that the mutant changes (`-focus` on its `Focus` line), so the error is an error in that
  declaration. Every mutation replaces one line by one line, so that line is the same with and without the mutant.
- A mutant marked `Refused-by: refinement-checker` has to be refused by the refinement checker (step 2 of `../node.rs/verify.sh`).
  These keep the code safe but change it. Only the comparison with the original catches them.

The options are those of `../node.rs/verify.sh`. Like that script, this needs the changed VeriFast that `../node.rs/README.md`
names, so it is run by `.github/workflows/verifast-challenge-4.yml` and is not called from `check-verifast-proofs-negative.sh`. With
release 26.10, every mutant would fail, but for the wrong reason.

## The mutants

**`P-*` (67): a false postcondition.** The postcondition of the function also says `1 == 2`. A proof that still passed would prove
nothing. There is one for each function that VeriFast verifies with a body: the 24 functions of the challenge and the helpers,
specializations and wrappers that their proofs use. The proof has no assumed function bodies (`../node.rs/verify.sh` checks that),
so none is left out. `-ignore_unwind_paths` is one of the options, so there are no mutants of postconditions after a panic.

**`M-*` (8): a mutated body.**
- `M-slice-remove-copy-one-more`: slice_remove moves one element more than there is, so it reads past the end of the slice. Refused by VeriFast.
- `M-slice-remove-read-next`: slice_remove reads the element after the one it removes. Refused by VeriFast.
- `M-push-with-handle-full`: push_with_handle lets a full leaf in, so it writes past the key and value arrays. Refused by VeriFast.
- `M-push-with-handle-len-two`: push_with_handle counts two new pairs for one. Refused by VeriFast.
- `M-first-kv-second`: first_kv makes a handle to the second pair, which a node of one pair does not have. Refused by VeriFast.
- `M-last-kv-past-end`: last_kv makes a handle one past the last pair. Refused by VeriFast.
- `M-slice-remove-weaker-debug-assert`: slice_remove checks a weaker condition than the original. The condition is never false under its precondition. Refused by the refinement checker.
- `M-move-to-slice-weaker-assert`: move_to_slice checks a weaker condition than the original. The condition is never false under its precondition. Refused by the refinement checker.

Each patch was made by changing one line and running `diff -u`. Its header says what it breaks.
