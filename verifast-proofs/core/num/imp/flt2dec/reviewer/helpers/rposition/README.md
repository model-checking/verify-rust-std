# CH28 reverse iterator — reviewer replay

Authoritative inputs: [PR #850](https://github.com/model-checking/verify-rust-std/pull/850)
at commit `2f509e84cdfe180faf8e611ec154fe1a1f1a95fd`, not another
branch or a cursor-normalized rewrite. The assembled original, annotated
Rust source and selected std model are pinned in `observations.json`.
The observed AArch64 GNU/Linux profile is Rust 2024, `-C target-feature=-neon`,
`-C panic=unwind`, `-C debug-assertions=off`, `-C overflow-checks=off`.

From this directory, with Python 3.10+ and the `z3-solver` Python bindings
(Z3 5.3.1 was used for the captured recheck):

```sh
python -B verify.py
```

For the kernel replay as well, pass the Lean 4.34.1 executable. Optionally
pass a checkout path to verify the exact selection bytes and regenerate the
three historical ghost/spec ablation **input hashes** in memory:

```sh
python -B verify.py --lean lean --checkout /path/to/verify-rust-std
```

Without `--lean`, the checker only verifies the Lean source hashes. With
it, each module is freshly compiled in an isolated temporary directory;
the checker requires the pinned Lean release commit and the expected
axiom reports, without `sorryAx`. No `.olean` is shipped. Without
`--checkout`, no claim is made about a different local tree.

## What this checks

- **Captured native artifacts.** Four small, hash-checked O0/O2 function
  extracts preserve the selected `Iter<u8>::rposition` override. At O0
  the exact callback loads a byte and compares it with 57, and
  `next_back`'s empty result uses null. At O2 the two exhausted/empty
  exits produce tag 0 with unspecified payload; only a non-nine match
  reaches `llvm.assume` and produces tag 1. The top-level empty
  `round_up` instead returns `Some(b'1')` without entering the scan.
  The checker checks scoped structural anchors and their hashes; it
  does **not** rerun rustc, compare whole units or revalidate omitted LLVM
  metadata. Full-unit hashes identify the original captured compiler
  observations; those full units are not shipped.
- **Fresh numeric proof.** Six explicit BV64 cuts check the length/cursor
  relation, empty/non-null sentinel distinction, unsigned predecessor
  bound and loop back-edge, and the inlined signed step and suffix extent.
  Every premise set is satisfiable and its negated consequence is
  unsatisfiable. They assume a live same-allocation shared slice and
  nonwrapping numeric representation, not an LLVM/Rust provenance
  theorem.
- **Fresh optional Lean proof.** The arbitrary accept/skip/unwind model
  establishes the index bound at all lengths. The fixed callback model,
  separately matched to the actual compiled `byte != 57` specialization,
  proves the last non-nine result. The latter is not a guarantee of
  arbitrary `FnMut` callbacks.
- **Captured VeriFast observations.** The same selected source and model
  passed 5,857 statements and the strict comparator in a local replay.
  Dropping the fresh length observation, dropping the returned-index
  bound, or demanding the stricter caller index separately failed the
  intended ghost obligations. These three historical controls are
  **not** claimed as extra hosted workflow controls. Only their sanitized
  endpoints and exact input/tool hashes are retained here; this lane
  doesn't rerun VeriFast. In the actual VeriFast check, the iterator bound
  remains an imported contract and the Rust body is not inlined.

No target Rust program is executed by this kit. There are no compiler
archives, prebuilt executables, private sandbox paths or raw log dumps.
