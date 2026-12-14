# Challenge 8: `SmallSort` (VeriFast) — PARTIAL: memory safety only

`original/` holds the library's `slice/sort/shared/smallsort.rs`, unchanged; `verify.sh` checks that. `verified/` is the same code with contracts
and proofs. `with-directives/` is a step between the two for the refinement checker: `original/` plus two annotations for VeriFast,
`let /*@~mut@*/ v_b_swap_tmp` and `let /*@~mut@*/ tmp`. The refinement checker shows that `verified/` refines `original/`, in two steps.

**This is a partial solution.** The challenge asks for two things: memory safety of seven functions, and contracts saying that the three
`small_sort` functions sort. **Only the first is done. No contract says that the result is sorted.**

## What is proved
For any `T` and slices of any length (2407 statements, 0 errors), free of undefined behavior when the contract is met:
- `<T as StableSmallSortTypeImpl>::small_sort`, `<T as UnstableSmallSortTypeImpl>::small_sort` and
  `<T as UnstableSmallSortFreezeTypeImpl>::small_sort`, each in both of its impls (the default one and the specialized one);
- `swap_if_less`, `insertion_sort_shift_left`, `sort4_stable` and `has_efficient_in_place_swap`.

`verify.sh` checks that VeriFast names each of them as verified. The functions they call are verified too, each against its own contract:
`insert_tail`, `sort8_stable`, `sort9_optimal`, `sort13_optimal`, `bidirectional_merge`, `merge_up`, `merge_down`, `small_sort_fallback`,
`small_sort_general`, `small_sort_general_with_scratch`, `small_sort_network`, and the guard's `drop`.

**The same elements.** For types without a cell inside (`Freeze`), most of these contracts also promise that the same elements are there
afterwards, in some order. Not the unstable `small_sort` for `Freeze` types, which calls another version through a trait; and the two default
`small_sort` versions promise it only for `Freeze` types, which Rust never uses them for.

## What is not proved
- **Order.** No contract says that the result is sorted. This part of the challenge isn't met for any function.
- **Panics.** Paths on which `is_less` or anything else panics aren't checked (`-ignore_unwind_paths`). After a panic nothing is promised: not
  safety, and not that the same elements are still there.
- **Builds with overflow checks.** The proof is for builds without them (`-wrapping_arithmetic`), because `len + 16` can overflow for types of
  size zero.
- **Some uses of a `&mut` after its memory was touched through another pointer.** VeriFast doesn't notice all of them. We read the functions for
  this by hand.

## Contracts that are narrower than the code
Every call in the standard library meets these contracts. Other callers might not.

| Function | Narrower than | The contract asks for |
|---|---|---|
| `bidirectional_merge` | **the signature,** which takes a plain `&[T]` | elements that are known not to change during a loan. For a general `T: Freeze` we can only get that from full ownership, not from a shared slice alone. All three callers own the elements |
| `merge_up`, `merge_down` | the comment: valid to read, no aliasing | elements that can't change, so in practice a `T` without a cell inside |
| `sort4_stable` | the comment: "valid for 4 reads" | full permission for the four elements |
| `swap_if_less` | the comment, which doesn't exclude equal positions | `a_pos != b_pos` |

## Assumptions
1. **Contracts of library functions** in VeriFast's `bin/rust/std/lib.rsspec`, and the rules this VeriFast has for `Freeze` types
   (`share_Freeze_begin`, `share_Freeze_end`, `init_ref_frozen`), which VeriFast takes as true. `swap_if_less` and `insert_tail`, and so their
   callers, rest on these.
2. **VeriFast and its refinement checker.** This VeriFast has known soundness bugs that aren't fixed, in upstream VeriFast and in our changes.
3. **Two rules of VeriFast's library that are marked as unchecked**, both already in release 26.10 and unchanged by the patch.
   - `frac_borrow_sep` in `bin/rust/rust_belt/lifetime_logic.rsspec`. The proof calls it by name, once, in the lemma `frozen_seg_ref`, to
     join the borrow for the first element of a frozen slice with the one for the rest. The comment above it reads: "Not in RustBelt; TODO: check soundness!". We rely on the
     rule being true as VeriFast states it. The mark says that nobody has checked it, and we have not either. That is not a claim that it is wrong.
   - `reborrow_slice_ref` in `bin/rust/aliasing.rsspec`. It does not appear in the proof by name: VeriFast inserts a call wherever the code takes a new
     shared reference to a slice from an existing shared reference. `small_sort_general_with_scratch`, `sort8_stable` and `bidirectional_merge` use it.
     It says that the new reference equals the old one, and that this does not panic. It asks for nothing (`req true; // TODO`), so VeriFast
     does not check here that the memory is still there. It gives no permission to read it. So we rely on the old reference being valid, which nothing here checks.
     The mark says that nobody has checked the rule, and we have not either. That is not a claim that it is wrong.

There is no `assume` and no assumed function body in `verified/`; the one `assume` is the library's own call of `intrinsics::assume`.

We also planted 153 faults, each a single change to `verified/`, and checked that VeriFast refuses each one in the expected function, at the
expected line and for the expected reason. They are not included here.

## Run
**This proof uses a changed VeriFast**: release 26.10 plus `verifast-26.10.patch` (see "The changed VeriFast"). To build it and check everything, on
Linux (x86_64) or macOS (arm64), in this folder:

```
bash build-verifast.sh ~/vf-ch8 && PATH=~/vf-ch8/bin:$PATH VFTARGET=aarch64-unknown-linux-gnu bash verify.sh
```

`.github/workflows/verifast-challenge-8.yml` runs the same two scripts. The options for VeriFast: `-skip_specless_fns`, `-ignore_unwind_paths`,
`-wrapping_arithmetic`.

## The changed VeriFast
Release 26.10 cannot check these files. The patch adds what is missing, and repairs soundness bugs that we found on the way. It has not been
reviewed by VeriFast's maintainers; we offered the changes to them in verifast/verifast#1073. **Whoever accepts this proof also relies on the patch.**

| Part of VeriFast | Lines added | What changes |
|---|---|---|
| `bin/rust` (specifications, trusted) | 2602 | Contracts of library functions, rules for mutable chunks and raw slices, and rules about Rust's types |
| `src/rust_frontend/vf_mir_exporter`, `vf_mir` | 7719 | Reads more of rustc's output, and refuses programs on which VeriFast would be unsound |
| `src/rust_frontend/vf_mir_translator` | 3354 | Associated types, contracts on trait methods, loops, `-track_ref_mut` |
| `src/refinement_checker` | 2234 | Compares more than 26.10 does |
| the rest of `src` | 2736 | Support for the above in the verifier, and soundness repairs |

- **What is checked.** `build-verifast.sh` fetches the commit of release 26.10 from VeriFast's own repository, applies the patch, and stops unless
  the result has the expected Git tree hash. The other downloads are pinned by SHA-256 or by Git commit.
- **Where it comes from.** The patched `src` and `bin` are those of commit `204888d5463c80879101abc26e5f24655cd991f9` of
  https://github.com/tonygair/verifast (branch `integration/repairs-2026-12-11`), which has the history and the tests.

The idea of building a patched VeriFast inside a solution comes from model-checking/verify-rust-std#828. Once a release has these changes, the proof
can be called from `check-verifast-proofs.sh`, and the patch, the build script and the workflow can go.
