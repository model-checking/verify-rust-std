# Negative suite for Challenge 4 (`alloc::collections::btree::node`)

`verify.sh` in this directory checks that the tools reject wrong programs. It is not a proof. It shows that the
positive proof in `../node.rs` is not vacuous for the bugs it injects.

```bash
cd verifast-proofs/alloc/collections/btree/node.rs-negative
bash verify.sh
```

## What it does

1. It checks that `../node.rs/original/btree/{node,borrow}.rs` are byte-identical to
   `library/alloc/src/collections/btree/{node,borrow}.rs`, and builds (or reuses) the patched VeriFast of
   `../node.rs/verifast-patches/`.
2. It runs VeriFast and `refinement-checker` on the unmutated proof, with the arguments of the `-C debug-assertions=on` runs of `../node.rs/verify.sh` (without `-verbose 1`).
   If either tool rejects it, the suite stops and no mutant is run.
3. For each of the 26 mutants it copies the proof, replaces one piece of text (the script stops if that piece
   does not occur, or occurs more than once when no occurrence is named), and runs the tool. A mutant passes only
   if the tool exits with a non-zero status, its output has no `rustc` error (`error[E`, `aborting due to`), and
   the first `error:` line of VeriFast, or the output of `refinement-checker`, contains the message recorded for
   that mutant.

All runs use `-C debug-assertions=on` only.

## The mutants

| Group | Mutants | Tool | What is changed |
|---|---|---|---|
| Memory safety | `vf_01` to `vf_11` | VeriFast | out-of-bounds accesses to `keys`, `vals` and `edges`, wrong deallocation layouts, a removed length check before a copy |
| B-tree invariants | `vf_12` to `vf_16` | VeriFast | a merge that does not fix the parent links, a wrong edge index, wrong new lengths in `bulk_steal_left` / `bulk_steal_right`, a wrong tracked index |
| Preconditions of trusted declarations | `vf_17` to `vf_21` | VeriFast | a read of an edge that is not initialized (`assume_init_read`), `[MaybeUninit<K>]::assume_init_ref` past `len`, a wrong index into a raw slice (`get_unchecked`), `NonZero::new_unchecked` of a height that can be zero, and, as a misuse of a trusted ghost lemma rather than a bug of the program, the end of a fractional `Allocator` reference before the end of its lifetime (`vf_21` removes an `end_lifetime`) |
| Refinement | `rc_01` to `rc_05` | `refinement-checker` | changes of the non-ghost code of `verified/` that the refinement check must reject, including changed bodies of verified-only helpers |

## What it does not show

- The mutants of the last VeriFast group are rejected by a precondition of a declaration in
  `../node.rs/verified/std_extra.rsspec`. They show that these preconditions are used, not that the
  declarations are true; the declarations are trusted (`../node.rs/TRUSTED-BASE.md` §3).
- The side conditions that only `../node.rs/verify.sh` checks (the counts and pins of its steps 2 to 2c, for
  example the 5 calls of each fractional `Allocator` lemma) are not exercised here: the suite runs the two tools,
  not that script.
- A mutant that is rejected shows that this one bug is caught. It does not show that every bug of its kind is.
