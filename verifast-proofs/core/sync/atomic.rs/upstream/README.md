# VeriFast upstream series

`verifast-26.10.patch` split into five stacked pull requests for
`verifast/verifast`, in the order suggested in
[`../verifast-upstream.md`](../verifast-upstream.md). Each `NN-*.patch` applies
with `git apply` on top of VeriFast master (`0a83dba`) plus the earlier patches,
and `NN-*.md` is its pull request description. Applying all five gives exactly
`../verifast-26.10.patch`.

| # | Patch | Kind |
| --- | --- | --- |
| 01 | Macro expansions and predicate-constructor fixes | Bug fixes (one silent) |
| 02 | Sized associated-type projections, `Self` in inherent impls | Features |
| 03 | Refinement checker: const arguments | Feature |
| 04 | Struct alignment computed by rustc | Feature (trusted facts) |
| 05 | Const-generic atomic intrinsics | Feature (trusted specifications) |

Each stage builds on its own, and VeriFast's Rust test suite
(`tests/rust/testsuite.mysh`, which includes the refinement-checker suite)
passes at every stage on Linux x86-64 with `nightly-2026-09-25`, on top of
VeriFast master (`0a83dba`): 199, 202, 205, 208 and 213 commands, 0 failures.
VeriFast's own CI (all test suites on Ubuntu 22.04 and 24.04, on Windows, and
on macOS 15 on Apple silicon) passes on the fork.

The fork has two sets of branches with the same VeriFast changes:
* `upstream/01-*` to `upstream/05-*`: one commit per patch, for pull requests
  to `verifast/verifast`. A pull request from a fork can only target `master`,
  so open them in order, each after the previous one merges, or open them
  together and mark each as depending on the previous one.
* `rust-atomic/01-*` to `rust-atomic/05-*`: the review history, with the fixes
  for review findings as separate commits. These also carry the fork's CI
  changes from `master`, which run the macOS job on `macos-15` and find
  `cargo` on that runner image; those changes are not part of the series.

The same series is open as stacked pull requests in the fork
[taylorelley/verifast](https://github.com/taylorelley/verifast), on branches
`rust-atomic/01-*` to `rust-atomic/05-*`:
[#2](https://github.com/taylorelley/verifast/pull/2),
[#3](https://github.com/taylorelley/verifast/pull/3),
[#4](https://github.com/taylorelley/verifast/pull/4),
[#5](https://github.com/taylorelley/verifast/pull/5) and
[#6](https://github.com/taylorelley/verifast/pull/6).

## Opening the pull requests

For each patch, open a pull request from `taylorelley:upstream/NN-*` to
`verifast/verifast:master`:

* Title: the first line of the commit.
* Description: `NN-*.md` without its heading. For patches 02 to 05, start with
  "Depends on #<number of the previous pull request>; review only the last
  commit." Until the previous one merges, the diff also shows the earlier
  patches.
* End with the testing summary above, and a note that AI coding tools assisted
  with the changes.

Open patch 01 first. It is self-contained and fixes a bug that silently skips
contracts.
