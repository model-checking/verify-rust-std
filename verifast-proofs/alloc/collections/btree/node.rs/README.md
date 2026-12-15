# Challenge 4 (`alloc::collections::btree::node`) VeriFast Proof Package

Formal deductive separation-logic verification of all 34 explicit target functions (26 core targets and 8 unbounded loop/recursion targets) plus 76 additional backing functions (110 of 119 original `fn` definitions in `library/alloc/src/collections/btree/node.rs`) for [Challenge 4](../../../../../doc/src/challenges/0004-btree-node.md) (Tracking Issue [#77](https://github.com/model-checking/verify-rust-std/issues/77)).

## Verification Coverage

All proofs are unbounded in tree height (`h >= 0`), parametrically polymorphic in arbitrary generic `K`, `V`, and `A: Allocator` (no monomorphization, satisfying Issue #734), and verify under both `-C debug-assertions=on` and `-C debug-assertions=off`. Every verified function is checked by MIR `refinement-checker` against byte-identical copies of `library/alloc/src/collections/btree/{node,borrow}.rs`.

### Part 1: 26/26 Explicit Core Targets

| Function | Verified Body | Notes |
|---|---|---|
| `LeafNode::new` | Yes | Uninitialized `MaybeUninit` key/val arrays, `len == 0`, `parent == None` |
| `NodeRef::as_internal_mut` | Yes | Casts `Internal` node pointer to mutable internal node fields |
| `NodeRef::len` | Yes | Reads `len` under arbitrary borrow type (`Owned`, `Immut`, `Mut`, `ValMut`, `Dying`) |
| `NodeRef::ascend` | Yes | Traverses parent pointer + `parent_idx` back to parent `Handle<KV>` |
| `NodeRef::first_edge` | Yes | Constructs edge handle at `idx == 0` |
| `NodeRef::last_edge` | Yes | Constructs edge handle at `idx == self.len()` |
| `NodeRef::first_kv` | Yes | Constructs KV handle at `idx == 0` (requires `len > 0`) |
| `NodeRef::last_kv` | Yes | Constructs KV handle at `idx == self.len() - 1` (requires `len > 0`) |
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
| `Handle::insert_recursing` | Yes | Unbounded recursive upward split propagation (`loop { ... }`) up to arbitrary root height |
| `BalancingContext::do_merge` | Yes | Merges adjacent siblings of arbitrary height `h >= 0`, updates all moved children's parent links, deallocates right sibling |
| `BalancingContext::merge_tracking_child_edge` | Yes | Tracks arbitrary child edge across left/right merge |
| `BalancingContext::steal_left` | Yes | Transfers 1 KV (and child subtree for `h > 0`) from left sibling |
| `BalancingContext::steal_right` | Yes | Transfers 1 KV (and child subtree for `h > 0`) from right sibling |
| `BalancingContext::bulk_steal_left` | Yes | Transfers arbitrary `count` elements (`1 <= count <= left_len`) and updates moved children's parent links |
| `BalancingContext::bulk_steal_right` | Yes | Transfers arbitrary `count` elements (`1 <= count <= right_len`) and updates moved children's parent links |

### Additional Backing Functions Verified Directly

In addition to all 34 explicit targets, the proof verifies 76 more functions in `node.rs`, including:
- Node allocation and lifecycle: `InternalNode::new`, `LeafNode::init`, `NodeRef::{new, new_leaf, from_new_leaf, from_new_internal, push_internal_level, deallocate_and_ascend, clear_parent_link, set_parent_link, choose_parent_kv, force, forget_type, reborrow, reborrow_mut, dormant, awaken, borrow_mut, borrow_valmut, into_dying, cast_to_leaf_unchecked, cast_to_internal_unchecked}`
- Parent link maintenance: `correct_edge_parent_link`, `correct_all_childrens_parent_links`, `correct_childrens_parent_links_range`, `correct_childrens_parent_links_inclusive`, `Handle::correct_parent_link`
- Insertion, splitting, removal, suffix movement: `Handle::{insert, insert_fit, split, split_leaf_data, remove, replace_kv, move_suffix, consider_for_balancing, into_key_val}`
- Balancing helpers: `BalancingContext::{can_merge, left_child_len, right_child_len, into_left_child, into_right_child, do_merge_nodes, merge_tracking_parent, merge_tracking_child}`
- Low-level array/slice primitives: `slice_insert`, `slice_remove`, `slice_shl`, `slice_shr`, `move_to_slice`, `splitpoint`
- Sibling `btree/borrow.rs` unsafe functions (3/3): `DormantMutRef::{awaken, reborrow, reborrow_shared}`

## How to Run

```bash
# Positive suite (dual-mode VeriFast + 34/34 target completeness check + dual-mode refinement-checker + byte-identity diff)
cd verifast-proofs/alloc/collections/btree/node.rs
bash verify.sh

# Negative suite (16 VeriFast mutants: 11 memory-safety + 5 invariant; 5 refinement-checker anti-tampering mutants)
# It first runs the unmutated proof with the same two commands and stops if that does not pass.
cd ../node.rs-negative
bash verify.sh
```

## Static Checks and Limits

- Zero edits to `library/` or `.github/workflows/`.
- `original/btree/{node,borrow}.rs` are byte-identical (`diff` exit 0) to `library/alloc/src/collections/btree/{node,borrow}.rs`.
- Zero `assume(...)`, zero `-allow_assume`, zero `-allow_dead_code`, zero `-allow_ignore_ref_creation`, zero `#[verifast::trusted]`, zero `assume_correct`, zero `__VeriFast_wrapper`, and zero bodyless lemmas in `verified/**/*.rs`.
- Stock VeriFast `bin/rust/` standard library specs are completely untouched (0 diff lines).
- These checks cover `verified/**/*.rs`. The assumptions this proof trusts are in `verified/std_extra.rsspec`: 20 lemmas without proof and 24 contracts for standard-library functions ([TRUSTED-BASE.md](TRUSTED-BASE.md) §3), and in the three VeriFast patches (§2).
- "Verified Body: Yes" in the tables above means: VeriFast proves the body memory-safe under the function's stated precondition, ignoring unwind paths. It does not mean the function is proved to be a safe abstraction for arbitrary callers (TRUSTED-BASE.md §5, caveat 3). VeriFast 26.10 does not check Rust's aliasing rules when a `&mut` reference is created: functions that return references (`into_leaf_mut`, `key_mut`, `kv_mut`, `into_val_mut`, `into_kv_mut`, `into_kv_valmut`) are specified through the returned pointer and the points-to chunk behind it.
- Full trusted base, every VeriFast / MIR-exporter / `refinement-checker` patch hunk, every `std_extra.rsspec` declaration, and honest caveats are documented 1-to-1 in [TRUSTED-BASE.md](TRUSTED-BASE.md).
