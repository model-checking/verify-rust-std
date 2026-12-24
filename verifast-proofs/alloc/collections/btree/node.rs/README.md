# Challenge 4 (`alloc::collections::btree::node`) VeriFast Proof Package

Formal deductive separation-logic verification of all 34 explicit target functions (26 core targets and 8 unbounded loop/recursion targets; these are 35 `fn` items, because `NodeRef::push` exists for leaf and for internal nodes) plus 75 additional backing functions (110 of 119 original `fn` definitions in `library/alloc/src/collections/btree/node.rs`) for [Challenge 4](../../../../../doc/src/challenges/0004-btree-node.md) (Tracking Issue [#77](https://github.com/model-checking/verify-rust-std/issues/77)).

## Verification Coverage

All proofs are unbounded in tree height (`h >= 0`), generic in `K`, `V` and the allocator type `A` (no monomorphization, satisfying Issue #734), and verify under both `-C debug-assertions=on` and `-C debug-assertions=off`. Each function keeps the allocator bound it has in `node.rs`: `A: AllocatorClone` in 18 functions, `A: Allocator` in `do_merge`. In the proof's crate root, `AllocatorClone` is a local safe trait implemented for every `A: Allocator + Clone`.

MIR `refinement-checker` compares the crate `verified/lib.rs` with the crate `original/lib.rs`. `original/btree/{node,borrow}.rs` are byte-identical to `library/alloc/src/collections/btree/{node,borrow}.rs`. `original/lib.rs` is a hand-written crate root: it re-implements `btree::mem::{take_mut, replace}` (it is not a copy of `mem.rs`) and defines `AllocatorClone` locally. Both crates are compiled with `nightly-2026-09-25`, the nightly that VeriFast 26.10 pins; the repository's `rust-toolchain.toml` names `nightly-2026-11-21`. Details are in [TRUSTED-BASE.md](TRUSTED-BASE.md) §5, caveat 7.

### Part 1: 26/26 Explicit Core Targets

| Function | Verified Body | Notes |
|---|---|---|
| `LeafNode::new` | Yes | Uninitialized `MaybeUninit` key/val arrays, `len == 0`, `parent == None` |
| `NodeRef::as_internal_mut` | Yes | Casts `Internal` node pointer to mutable internal node fields |
| `NodeRef::len` | Yes | Reads `len` under arbitrary borrow type (`Owned`, `Immut`, `Mut`, `ValMut`, `Dying`) |
| `NodeRef::ascend` | Yes | Traverses parent pointer + `parent_idx` back to parent `Handle<KV>` |
| `NodeRef::first_edge` | Yes | Constructs edge handle at `idx == 0` |
| `NodeRef::last_edge` | Yes | Constructs edge handle at `idx == self.len()` |
| `NodeRef::first_kv` | Yes | Constructs KV handle at `idx == 0`. The contract has no `len > 0` precondition; the body's `assert!(len > 0)` panics on an empty node |
| `NodeRef::last_kv` | Yes | Constructs KV handle at `idx == self.len() - 1`. The contract has no `len > 0` precondition; the body's `assert!(len > 0)` panics on an empty node |
| `NodeRef::into_leaf` | Yes | Converts `Immut` `NodeRef` to `&'a LeafNode<K, V>` |
| `NodeRef::keys` | Yes | Returns initialized `&[K]` slice over `keys[..len]` |
| `NodeRef::as_leaf_mut` | Yes | Mutable borrow of `LeafNode<K, V>` |
| `NodeRef::into_leaf_mut` | Yes | Consuming mutable borrow `&'a mut LeafNode<K, V>` |
| `NodeRef::as_leaf_dying` | Yes | Returns `*mut LeafNode<K, V>` for `Dying` node |
| `NodeRef::pop_internal_level` | Yes | Unlinks empty internal root, restores child as new root, deallocates old root |
| `NodeRef::push` (`Leaf`, `Internal`) | Yes | Appends `(K, V)` (and optional child edge) at `len < CAPACITY` |
| `Handle::left_edge` | Yes | Edge handle at `self.idx` |
| `Handle::right_edge` | Yes | Edge handle at `self.idx + 1` |
| `Handle::left_kv` | Yes | KV handle at `self.idx - 1` when `idx > 0` |
| `Handle::right_kv` | Yes | KV handle at `self.idx` when `idx < node.len()` |
| `Handle::descend` | Yes | Reads initialized child pointer `edges[idx]` and decrements `height` |
| `Handle::into_kv` | Yes | Returns `(&'a K, &'a V)` from `Immut` KV handle |
| `Handle::key_mut` | Yes | Returns `&mut K` from `Mut` KV handle |
| `Handle::into_val_mut` | Yes | Returns `&'a mut V` from `Mut` KV handle |
| `Handle::into_kv_mut` | Yes | Returns `(&'a mut K, &'a mut V)` from `Mut` KV handle |
| `Handle::into_kv_valmut` | Yes | Returns `(&'a K, &'a mut V)` from `ValMut` KV handle |
| `Handle::kv_mut` | Yes | Returns `(&mut K, &mut V)` from `Mut` KV handle |

### Part 2: 8/8 Explicit Unbounded Loop & Recursion Targets

| Function | Verified Body | Unbounded Property Proved |
|---|---|---|
| `NodeRef::new_internal` | Yes | Arbitrary-height internal root creation + `correct_all_childrens_parent_links` loop |
| `Handle::insert_recursing` | Yes | Upward split propagation (`loop { ... }`) up to arbitrary root height. Memory safety of the body only: when the split reaches the root, the proof leaks the `Subtree` chunks of the old root and of the new right sibling before it calls `split_root`, and the postcondition is `true` (TRUSTED-BASE.md §5, caveat 6) |
| `BalancingContext::do_merge` | Yes | Merges adjacent siblings of arbitrary height `h >= 0`, updates all moved children's parent links, deallocates right sibling |
| `BalancingContext::merge_tracking_child_edge` | Yes | Tracks arbitrary child edge across left/right merge |
| `BalancingContext::steal_left` | Yes | Transfers 1 KV (and child subtree for `h > 0`) from left sibling |
| `BalancingContext::steal_right` | Yes | Transfers 1 KV (and child subtree for `h > 0`) from right sibling |
| `BalancingContext::bulk_steal_left` | Yes | Transfers arbitrary `count` elements (`1 <= count <= left_len`) and updates moved children's parent links |
| `BalancingContext::bulk_steal_right` | Yes | Transfers arbitrary `count` elements (`1 <= count <= right_len`) and updates moved children's parent links |

### Additional Backing Functions Verified Directly

In addition to all 34 explicit targets, the proof verifies 75 more of the 119 `fn` items of `node.rs`, including:
- Node allocation and lifecycle: `InternalNode::new`, `LeafNode::init`, `NodeRef::{new, new_leaf, from_new_leaf, from_new_internal, push_internal_level, deallocate_and_ascend, clear_parent_link, set_parent_link, choose_parent_kv, force, forget_type, reborrow, reborrow_mut, dormant, awaken, borrow_mut, borrow_valmut, into_dying, cast_to_leaf_unchecked, cast_to_internal_unchecked}`
- Parent link maintenance: `correct_all_childrens_parent_links`, `Handle::correct_parent_link`
- Insertion, splitting, removal, suffix movement: `Handle::{insert, insert_fit, split, split_leaf_data, remove, replace_kv, move_suffix, consider_for_balancing, into_key_val}`
- Balancing helpers: `BalancingContext::{can_merge, left_child_len, right_child_len, into_left_child, into_right_child, merge_tracking_parent, merge_tracking_child}`
- Low-level array/slice primitives: `slice_insert`, `slice_remove`, `slice_shl`, `slice_shr`, `move_to_slice`, `splitpoint`

Also verified, and not among the 119 `fn` items of `node.rs`:
- 9 verified-only helpers in `verified/btree/node.rs` (TRUSTED-BASE.md §4): `correct_edge_parent_link`, `correct_childrens_parent_links_range`, `correct_childrens_parent_links_inclusive`, `do_merge_nodes`, `slice_remove_in_array`, `write_in_array`, `move_to_slice_in_arrays`, `slice_shr_in_array`, `slice_shl_in_array`
- The 3 `unsafe fn`s of the sibling file `btree/borrow.rs`: `DormantMutRef::{awaken, reborrow, reborrow_shared}`

## How to Run

```bash
# Positive suite (byte-identity diff + static scan with leak count + dual-mode VeriFast + 34/34 target completeness check + dual-mode refinement-checker)
cd verifast-proofs/alloc/collections/btree/node.rs
bash verify.sh

# Negative suite (21 VeriFast mutants: 11 memory-safety + 5 invariant + 5 that only a precondition of a trusted
# contract or lemma rejects; 5 refinement-checker anti-tampering mutants)
# It first runs the unmutated proof with the same two commands and stops if that does not pass.
# Each mutant must be rejected by the tool (not by rustc) with a message that contains an expected text.
# The baseline and all mutants run with -C debug-assertions=on only.
# What the suite shows and does not show: node.rs-negative/README.md.
cd ../node.rs-negative
bash verify.sh
```

## Static Checks and Limits

- Zero edits to `library/` or `.github/workflows/`.
- `original/btree/{node,borrow}.rs` are byte-identical (`diff` exit 0) to `library/alloc/src/collections/btree/{node,borrow}.rs`. `original/lib.rs` is hand-written and is not compared with library code; the proof is compiled with `nightly-2026-09-25`, not with the `nightly-2026-11-21` of `rust-toolchain.toml` (TRUSTED-BASE.md §5, caveat 7).
- Zero `assume(...)`, zero `-allow_assume`, zero `-allow_dead_code`, zero `-allow_ignore_ref_creation`, zero `#[verifast::trusted]`, zero `assume_correct`, zero `__VeriFast_wrapper`, and zero bodyless lemmas in `verified/**/*.rs`.
- 7 `leak` commands in `verified/**/*.rs`: 5 discard the `Allocator::<&A>` chunk of a temporary reference to the allocator, 2 discard `Subtree` chunks in `insert_recursing` (TRUSTED-BASE.md §5, caveat 6). `verify.sh` fails if the count is not 7.
- `verify.sh` parses every lemma declaration in the ghost code of `verified/**/*.rs` and requires a body for each (61 lemmas), and it fails if these files contain a `type_pred_def` or `type_proj_def`, which VeriFast accepts without checking it against rustc.
- After each VeriFast run, `verify.sh` compares the names of the functions of `verified/` that VeriFast verified with `verified-functions.txt` (276 names), under `-C debug-assertions=on` and `off`. A function that silently drops out of verification, for example because its contract was removed, makes the run fail.
- `verify.sh` (step 2c) also rejects a text of `verified/` that VeriFast could read differently from these checks (for example a `//@` after code on the same line), pins `verified/std_extra.rsspec` by SHA-256, and counts over the whole text the words `lem`, `type_pred_def`, `type_proj_def`, `allow_dead_code`, `leak`, `init_ref_Allocator_at_lifetime_frac` and `end_ref_Allocator_at_lifetime_frac` and the type predicate instances `pred<..> <Type>.name(..)`, and pins the lines that contain these words (TRUSTED-BASE.md §1). A run with `VF_UPDATE_FUNCTION_LIST=1` rewrites `verified-functions.txt` and ends with exit status 3.
- `verified/btree/node.rs` is not the original plus annotations: 71 of the 119 function bodies are rewritten, most of them at statement level (TRUSTED-BASE.md §4). That they behave like the originals rests on `refinement-checker` with patch 03.
- Stock VeriFast `bin/rust/` standard library specs are not modified (0 diff lines).
- These checks cover `verified/**/*.rs`. The assumptions this proof adds are in `verified/std_extra.rsspec`: 20 lemmas without proof and 24 contracts for standard-library functions, plus 2 struct layouts, 4 body-less fixpoints, 2 body-less predicates and 3 trait declarations ([TRUSTED-BASE.md](TRUSTED-BASE.md) §3), and in the three VeriFast patches (§2). The proof also relies on what every VeriFast proof relies on: the stock `bin/rust/` specifications and lemmas it uses (for example `is_valid_layout_size_of_align_of`, `Allocator_to_own`, `init_ref_readonly` and the `Allocator` trait contracts), the lemmas VeriFast generates (for example `open_ref_initialized_LeafNode`), the unpatched part of `refinement-checker`, the hand-written crate root `original/lib.rs` (caveat 7), and two crate-local `own` definitions that nothing checks against a semantic model (`<NodeRef<..>>.own = true` in `btree/node.rs`, `<PanicGuard>.own = true` in `lib.rs`).
- "Verified Body: Yes" in the tables above means: VeriFast proves the body memory-safe under the function's stated precondition, ignoring unwind paths. It does not mean the function is proved to be a safe abstraction for arbitrary callers (TRUSTED-BASE.md §5, caveat 3). VeriFast 26.10 does not check Rust's aliasing rules when a `&mut` reference is created: functions that return references (`into_leaf_mut`, `key_mut`, `kv_mut`, `into_val_mut`, `into_kv_mut`, `into_kv_valmut`) are specified through the returned pointer and the points-to chunk behind it.
- The trusted base is described in [TRUSTED-BASE.md](TRUSTED-BASE.md): the VeriFast / MIR-exporter / `refinement-checker` patches, with line counts per row that add up to each patched file's total, the `std_extra.rsspec` declarations by group, and the caveats.
