# VecDeque negative VeriFast regressions

From the repository root, run either command to check all 20 cases.

```bash
bash verifast-proofs/alloc/collections/vec_deque/mod.rs-negative/verify.sh
bash verifast-proofs/alloc/collections/vec_deque/mod.rs-negative/verify.sh --all
```

Each replacement must match exactly one line inside the named function and
change the staged file. Rust must compile each changed crate to metadata
before the designated checker runs. The suite requires both a failing exit
status and the case's diagnostic, and checks the intended body in the
VeriFast or refinement log. It never executes mutated Rust. The temporary
trees and logs are removed on exit.

| Case | Violation | Gate |
| --- | --- | --- |
| N01 | Read at the next buffer offset | VeriFast |
| N02 | Read from a slot whose representation is uninitialized | VeriFast |
| N03 | Write at the next buffer offset | VeriFast |
| N04 | Expose one extra slot through `buffer_range` | VeriFast |
| N05 | Use a disjoint copy on possibly overlapping shrink rollback runs | VeriFast |
| N06 | Offset the wrapped copy's second destination | VeriFast |
| N07 | Increase the initialized length by two after a single insertion | VeriFast |
| N08 | Move the wrapped head one slot too far during growth | VeriFast |
| N09 | Remove the allocator growth byte-prefix premise | VeriFast |
| N10 | Admit `capacity..capacity` in raw parts reconstruction | VeriFast |
| N11 | Restore the wrong head on shrink rollback | VeriFast |
| N12 | Return from the drop helper with the slice ownership unconsumed | VeriFast |
| N13 | Read from a drain without decrementing its remaining count | VeriFast |
| N14 | Publish one more slot than the compacted tail owns | VeriFast |
| N15 | Derive a contradiction from ownership of an empty generic ZST deque | VeriFast |
| N16 | Rotate without the half-length bound | VeriFast |
| N17 | Write through a shared slice's read permission | VeriFast |
| N18 | Alter the production length expression in a staged input | Stage 1 and Stage 2 native refinement |
| N19 | Remove the contract from `reserve_exact` | Per-function VeriFast and refinement log gate |
| N20 | Add an unlisted ghost assumption | Assumption whitelist |

`update.sh` checks that the positive source snapshots are current. The
negative suite has no snapshots of its own. After a positive proof update,
review mutation anchors and diagnostic matches against the new proof.
