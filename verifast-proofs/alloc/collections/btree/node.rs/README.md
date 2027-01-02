# Challenge 4: memory safety of `alloc::collections::btree::node` (VeriFast) — PARTIAL, 30 of 34

`original/btree/node.rs` is `library/alloc/src/collections/btree/node.rs`, unchanged. `original/btree/mem.rs` is the library's `mem.rs` with one
line changed (see "How the copies differ"). `with-directives/` is `original/` with directives for the refinement checker. `verified/` is the copy
that VeriFast verifies. The refinement checker shows that `with-directives/` refines `original/` (directives ignored), and that `verified/`
refines `with-directives/`.

**This is a partial solution: 30 of the challenge's 34 functions are verified.** The other 4 are listed under "What is not proved".

## What is proved
These 30, with debug assertions on and off:

| Type | Functions |
|---|---|
| `LeafNode` | `new` |
| `NodeRef` | `as_internal_mut`, `len`, `ascend`, `first_edge`, `last_edge`, `first_kv`, `last_kv`, `as_leaf_mut`, `into_leaf_mut`, `as_leaf_dying`, `push` (for leaves and for inner nodes), `new_internal`, `pop_internal_level` |
| `Handle` | `do_merge`, `merge_tracking_child_edge` |
| `Handle` | `left_edge`, `right_edge`, `left_kv`, `right_kv`, `descend`, `key_mut`, `into_val_mut`, `into_kv_mut`, `kv_mut`, `into_kv_valmut` |
| `BalancingContext` | `steal_left`, `steal_right`, `bulk_steal_left`, `bulk_steal_right` |

Each is free of undefined behavior when its contract is met. `new_internal`, `steal_left`, `steal_right`, `bulk_steal_left` and
`bulk_steal_right`, five of the challenge's unbounded functions, are verified for trees of any height. The contracts are written for this module's own callers: they ask for the node structure that the B-tree keeps (nodes of the right
kind, `len` within capacity, initialized keys and values up to `len`, parent links), as the module's safety comments do.

## What is not proved
- **4 of the challenge's functions:** `into_leaf`, `keys`, `into_kv`, and the unbounded `insert_recursing`. For three
  of them we have contracts that verify but ask for more than std's callers guarantee, so we don't count them; `insert_recursing` needs
  more functions proved first.
- **The verified copy has contracts only where the 30 need them.** It was cut down from our full proof: the other functions of `node.rs` have
  no contract there, so VeriFast skips them (`-skip_specless_fns`), and none of the 30 can rely on them. `verify.sh` checks that VeriFast names
  each of the 30 as verified.
- **Limits of the contracts.** No caller in std needs these, and none is known to be undefined behavior:
  - `key_mut` and `push`: reading the node's `len` through a raw pointer while the result is in use is not allowed by the contract.
  - `push` for inner nodes: keeping a reference to a value of the pushed subtree across the call is not allowed.
  - `new_internal` and `push` for inner nodes don't promise that every key and value of the tree they are given is still there exactly once,
    only that the first `len` places of each node are initialized. Our copy can't differ from std in that way: the refinement checker refuses
    such a fault. The same holds for `steal_left`, `steal_right`, `bulk_steal_left` and `bulk_steal_right`: they promise the new lengths, the
    parent links and that the first `len` places of each of the three nodes are initialized, not which keys and values are where.
  - `bulk_steal_left` and `bulk_steal_right` ask for `count <= usize::MAX - 11`, so that `old_right_len + count` (or `old_left_len + count`)
    cannot overflow without debug assertions. std calls them with at most `MIN_LEN + 1` (`fix.rs`). A larger `count` is refused by the
    function's own `assert!`s with debug assertions; without them it would first overflow.
  - `steal_left` and `steal_right` ask for an edge index at most the length of the child it is in, as every caller's `Handle` has (`remove.rs`).
  - `pop_internal_level` asks for the old root with its allocation, and for the first child's own node; nothing below that child and no
    other child. So a caller may keep handles, and references into the nodes below the first child, across the call (`ExtractIf` and the
    cursor's `remove_next` and `remove_prev` in `map.rs` keep a handle into the first child). **It does not cover what the doc also
    promises for references to a key or value in the first child itself**: the function makes a `&mut` to that child's whole node
    (`clear_parent_link`), and the contract takes the full permission for it. For types that are `Unpin`, keeping such a `&mut` in use across
    the call is undefined behavior with std's own code (Miri, both borrow models), so no contract can allow it. For a type that is not
    `Unpin`, Miri accepts it, and this contract does not cover it. No caller in std keeps such a reference.
  - `into_kv_valmut` asks only for a part of the key at the handle's index and the whole value there, plus plain facts about the addresses
    of the two arrays, so the `ValMut` iterators (`iter_mut`, `values_mut`, `range_mut` in `navigate.rs`), which keep `&mut V`s to other
    values from earlier steps, can call it. The key is read with a part of its fixed value, so **a key type with interior mutability (a
    `Cell`) is not covered**.
- What happens while unwinding after a panic (`-ignore_unwind_paths`), termination, and the absence of panics.

## Assumptions
1. **Contracts of library functions** in VeriFast's `bin/rust/std/lib.rsspec` (allocation, `NonNull`, `MaybeUninit`, slices and the step from an
   array to a slice), which VeriFast takes as true. `do_merge`, `merge_tracking_child_edge` and the four steal functions rely on two for
   `<[T]>::get_unchecked_mut` with `a..b` and `..b`: the right to use the part moves to a new pointer until the proof ends it. They do not stop an
   older raw pointer from writing to the slice outside that part meanwhile, which may be undefined behavior. `into_kv_valmut` relies on one
   more, a second contract of the raw-slice `get_unchecked` and `get_unchecked_mut` with a `usize` index, which needs only the one element
   instead of the whole slice:
   ```
   unsafe fn slice_get_unchecked_usize__one<T>(p: *[T], index: usize) -> *T;
   //@ req 0 <= index &*& index < p.len() &*& slice_ptr_valid::<T>(p as *T, p.len()) == true &*& [?f](*(p as *T + index) |-> ?v) &*& 0 < f;
   //@ ens [f](*(p as *T + index) |-> v) &*& result == p as *T + index;
   //@ on_unwind_ens false;
   ```
   A call uses it only when the call's line has `//~contract_get_unchecked__one` (or `//~contract_get_unchecked_mut__one`); VeriFast
   accepts that mark only on a call of one of those two methods of core. There is no `assume` and no assumed function in the proof (`verify.sh` checks it).
2. **VeriFast and its refinement checker.** This VeriFast has known soundness bugs that aren't fixed, in upstream VeriFast and in our changes.
   We looked for uses of them in the 22, by searching the source and reading the compiled code, and found none (`do_merge`, `merge_tracking_child_edge`, the four steal functions, `pop_internal_level` and `into_kv_valmut` were not part of that search). That isn't a proof that there
   are none. The closest: a `&mut` made from a raw pointer, which `-track_ref_mut` makes VeriFast follow for single values (not slices).
3. **Two lemmas of VeriFast's library that are marked as unchecked**: `open_frac_borrow_for_init_ref_lemma` and
   `close_frac_borrow_for_init_ref_lemma` in `bin/rust/rust_belt/lifetime_logic.rsspec`, both already in release 26.10 and unchanged by the patch.
   They are called as a pair, once, by name in the proof of `init_ref_NodeRef` (`verified/btree/node.rs`), which shows that a shared reference to a
   `NodeRef` may be treated as initialised. The comment above them reads: "Lemmas for proving init_ref_S proof obligations. Not in RustBelt;
   TODO: check soundness!". We rely on the two lemmas being true as VeriFast states them. The mark says that nobody has checked them, and we have not
   either. That is not a claim that they are wrong.

## How the copies differ
- **`mem.rs`:** `intrinsics::abort_immediate()` is `intrinsics::abort()`, which VeriFast can read. It is only reached when a closure panics
  inside `replace`. `verify.sh` checks that this is the only change.
- **`verified/`:** contracts, ghost code and some lines split in two; the refinement checker accepts all of them.

## Run
**This proof uses a changed VeriFast**: release 26.10 plus `verifast-26.10.patch` (see "The changed VeriFast"). To build it and check everything, on
Linux (x86_64) or macOS (arm64), in this folder:

```
bash build-verifast.sh ~/vf-ch4 && PATH=~/vf-ch4/bin:$PATH VFTARGET=aarch64-unknown-linux-gnu bash verify.sh
```

`.github/workflows/verifast-challenge-4.yml` runs the same two scripts. `verify.sh` stops with an error unless, with debug assertions on and off:
`original/btree/node.rs` is the library's file and `mem.rs` differs only in the known line; VeriFast reports 0 errors (3259 statements with debug
assertions on, 3203 off) and that it verified each of the 30; the refinement checker finds no errors in both steps; there is no `assume`.

The options for VeriFast: `-skip_specless_fns`, `-ignore_unwind_paths`, `-allow_dead_code`, and `-track_ref_mut` (a stricter check of mutable
references).

## The changed VeriFast
Release 26.10 cannot check this file. The patch adds what is missing, and repairs soundness bugs that we found on the way. It has not been
reviewed by VeriFast's maintainers; we offered the changes to them in verifast/verifast#1073. **Whoever accepts this proof also relies on the patch.**

| Part of VeriFast | Lines added | What changes |
|---|---|---|
| `bin/rust` (specifications, trusted) | 2763 | Contracts of library functions, and rules about Rust's types |
| `src/rust_frontend/vf_mir_exporter`, `vf_mir` | 7913 | Reads more of rustc's output, and refuses programs on which VeriFast would be unsound |
| `src/rust_frontend/vf_mir_translator` | 3555 | Associated types, contracts on trait methods, loops, `-track_ref_mut`, a second contract chosen per call |
| `src/refinement_checker` | 2234 | The step from an array to a slice, closures, and more comparisons than 26.10 |
| the rest of `src` | 2853 | Support for the above in the verifier, and soundness repairs |

- **What is checked.** `build-verifast.sh` fetches the commit of release 26.10 from VeriFast's own repository, applies the patch, and stops unless
  the result has the expected Git tree hash. The other downloads are pinned by SHA-256 or by Git commit.
- **Where it comes from.** The patched `src` and `bin` are those of commit `e5b146fbe4245e8b5db96fb08ece4452bd8ed128` of
  https://github.com/tonygair/verifast (branch `ch4-ruled-2026-12-24`), which has the history and the tests. That commit is `f85e00a4` (branch
  `ch4-oldx-2026-12-18`: `337f5baf` of branch `ch4/strict-slice-rules` plus a soundness repair of requires/ensures loops) plus a second
  contract of a library function chosen per call (`//~contract_f__alt`, only for the callees in a fixed table) and the contract
  `slice_get_unchecked_usize__one` above.

The idea of building a patched VeriFast inside a solution comes from model-checking/verify-rust-std#828. Once a release has these changes, the proof
can be called from `check-verifast-proofs.sh`, and the patch, the build script and the workflow can go.
