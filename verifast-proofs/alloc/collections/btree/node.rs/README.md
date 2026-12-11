# B-tree node proofs

The `original/` snapshots come directly from `library/alloc/src/collections/btree/`.
The `verified/` snapshots add VeriFast contracts and proof statements to the
same Rust bodies. The shared crate root supplies the pinned sysroot's
`abort` intrinsic under the production name, and `safety.rs` expands the
runtime contract attributes as pass-through attributes. The proof driver
checks the production macro implementation and strips proof comments to
check byte-for-byte source identity.

Run both debug modes with a locally built VeriFast 26.10 tool.

```bash
VERIFAST_HOME=/tmp/ch4-phase0/tool bash verifast-proofs/alloc/collections/btree/node.rs/verify.sh
```

The driver runs VeriFast with local Drop contracts and runs
`refinement-checker --check-unwind` over the whole crate in each mode.
`batch-1.txt` records the required exported bodies, including callbacks and
separate implementations of overloaded methods.

## Current coverage

The direct proofs cover `mem::take_mut`, its callback, `mem::replace`,
`PanicGuard::drop`, `LeafNode::init`, and `Handle::into_node`. The memory
proofs mark the unreachable MIR cleanup locations retained for resume and
generic drops after the abort path. The original `Handle` has a `node`
field and an `into_node` method.

The verifier still reports missing Batch 1 bodies. The packaged refinement
checker reaches the simulated `Option::map` call in `ascend` and stops in
strict mode. The remaining node operations need contracts that relate the
header and logical slots to the particular borrow and the live allocator.

## Maintaining the comparison

Run `bash update.sh` in a clean proof directory after a production change.
It merges each upstream source into its annotated copy with
`git merge-file --diff3`, then refreshes the matching original snapshot.

The previous extracted proofs are available on
`backup/challenge-4-btree-386b091c`.

```bash
git show backup/challenge-4-btree-386b091c:verifast-proofs/alloc/collections/btree/node.rs/verified/insertion.rs
```

For tool build options, see [VeriFast patches](verifast-patches/).
