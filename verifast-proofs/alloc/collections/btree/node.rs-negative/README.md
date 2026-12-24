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

**`P-*` (81): a false postcondition.** The postcondition of the function also says `1 == 2`. A proof that still passed would prove
nothing. There is one for each function that VeriFast verifies with a body: the 30 functions of the challenge and the helpers,
specializations and wrappers that their proofs use. The proof has no assumed function bodies (`../node.rs/verify.sh` checks that),
so none is left out. `-ignore_unwind_paths` is one of the options, so there are no mutants of postconditions after a panic.

**`M-*` (23): a mutated body.**
- `M-slice-remove-copy-one-more`: slice_remove moves one element more than there is, so it reads past the end of the slice. Refused by VeriFast.
- `M-slice-remove-read-next`: slice_remove reads the element after the one it removes. Refused by VeriFast.
- `M-push-with-handle-full`: push_with_handle lets a full leaf in, so it writes past the key and value arrays. Refused by VeriFast.
- `M-push-with-handle-len-two`: push_with_handle counts two new pairs for one. Refused by VeriFast.
- `M-first-kv-second`: first_kv makes a handle to the second pair, which a node of one pair does not have. Refused by VeriFast.
- `M-last-kv-past-end`: last_kv makes a handle one past the last pair. Refused by VeriFast.
- `M-slice-remove-weaker-debug-assert`: slice_remove checks a weaker condition than the original. The condition is never false under its precondition. Refused by the refinement checker.
- `M-move-to-slice-weaker-assert`: move_to_slice checks a weaker condition than the original. The condition is never false under its precondition. Refused by the refinement checker.
- `M-bulk-steal-left-weaker-assert`: bulk_steal_left lets the right child grow to `CAPACITY + 1`, so it writes past its key and value arrays. Refused by VeriFast.
- `M-bulk-steal-right-weaker-assert`: bulk_steal_right lets `count` be one more than the right child has, so its new length is below zero. Refused by VeriFast.
- `M-steal-left-edge-past-end`: steal_left makes a handle to an edge one further, which can be past the last edge of the right child. Refused by VeriFast.
- `M-steal-right-edge-past-end`: steal_right makes a handle to an edge two further, which can be past the last edge of the left child. Refused by VeriFast.
- `M-steal-left-edges-past-end`: the edge helper of bulk_steal_left shifts one edge more, past the edges of a full right child. Refused by VeriFast.
- `M-slice-shl-copy-all`: slice_shl moves all elements, starting `distance` places in, so it reads past the end of the slice. Refused by VeriFast.
- `M-slice-shr-copy-all`: slice_shr moves all elements `distance` places to the right, so it writes past the end of the slice. Refused by VeriFast.
- `M-pop-internal-level-weaker-assert`: pop_internal_level no longer checks that the root is internal, so a leaf root would be cast to an internal node and its first edge read past the leaf. Refused by VeriFast.
- `M-pop-internal-level-height-kept`: pop_internal_level does not decrease the height, so the new root, a child, keeps the old root's height. Refused by VeriFast.
- `M-pop-internal-level-second-edge`: pop_internal_level takes the new root from the second edge, which the call does not own and which may not be initialized. Refused by VeriFast, at the read of that edge.
- `M-pop-internal-level-wrong-layout`: pop_internal_level frees the old root with the layout of a leaf, not the layout it was allocated with. Refused by VeriFast.
- `M-clear-parent-link-kept`: clear_parent_link leaves the parent link as it was, so the new root still points to the freed old root. Refused by VeriFast.
- `M-into-key-val-mut-at-next-key`: into_key_val_mut_at takes the key from the next index, so the key and the value do not belong together, and the next index can be past the initialized keys. Refused by VeriFast.
- `M-into-key-val-mut-at-whole-slice`: the `//~contract_get_unchecked_mut__one` mark is gone, so the call uses the contract that needs all the values, which a caller such as `iter_mut` that keeps earlier values' `&mut` does not have. This changes a proof mark, not the code; it shows the mark is needed. Refused by VeriFast.
- `M-into-kv-valmut-next`: into_kv_valmut returns the pair at the next index instead of the handle's own. Refused by VeriFast.

Each patch was made by changing one line and running `diff -u`. Its header says what it breaks.
