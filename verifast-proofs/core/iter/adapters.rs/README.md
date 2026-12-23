# VeriFast proof of `__iterator_get_unchecked` of some iterator adapters (Challenge 16)

What is proved: the `__iterator_get_unchecked` functions of `Map` (map.rs), `Skip` (skip.rs) and `Enumerate`
(enumerate.rs), and the helper `try_get_unchecked` of zip.rs that they call, have no undefined behaviour when their
caller meets their contract, for every inner iterator type `I` (no monomorphization) and every length.

Run `bash verify.sh` with the `bin` directory of VeriFast commit d6c9fa291660e40041ae01c2f5f24ef4b8c354f5 of
https://github.com/tonygair/verifast (branch `merged-2026-12-18b`) on the PATH, and, without rustup, the `bin` directory
of toolchain nightly-2026-09-25 before any other `rustc`. `../adapters.rs-negative/verify.sh` runs the negative tests.

## Layout

- `original/iter/adapters/{cloned,copied,enumerate,fuse,map,skip}.rs`: the library's files. `enumerate.rs` lacks the line
  `#[rustc_diagnostic_item = "Enumerate"]`: rustc refuses a second diagnostic item of that name outside core. It only
  names the struct for lints. `verify.sh` checks that this is the only difference.
- `original/lib.rs`: scaffolding. It re-exports core's items under the `crate::` paths that the files use, and gives
  stand-ins for core-private items that only out-of-scope functions use (`ControlFlow::from_try`/`into_try`,
  `NeverShortCircuit`, `array::iter_next_chunk`, the macro `impl_fold_via_try_fold`). Its module `zip` holds the text of
  upstream's `try_get_unchecked` and `SpecTrustedRandomAccess` (zip.rs) unchanged.
- `verified/`: the same, with the contracts and ghost code, and the code changes of `verified-differences.txt`.

## The contracts

The trait `TrustedRandomAccess` (zip.rs) allows `__iterator_get_unchecked(idx)` under conditions that are about the
history of the iterator (`idx < size()`, no second call for the same `idx` unless the iterator is Clone, ...). The proof
gives each allowed call an abstract right, the predicate `tra_index::<I>(it, idx)`. Nothing makes or splits one in the
proof, so each function can only pass on rights its caller gave it, and the proof shows that it does so exactly:

- `try_get_unchecked(it, idx)` and `SpecTrustedRandomAccess::try_get_unchecked`: need `*it` and `tra_index(it, idx)`,
  give back `*it` and an item that is valid for its type (`<I::Item>.own`).
- `Map`: needs the right for `idx` of the inner iterator and a valid `f`; calls `f` once with the item.
- `Skip`: needs the right for `idx + n` and, when `idx == 0`, the rights for `0..n` (the prefix it drops when the inner
  iterator may have side effects; when it has none, they are not used). `idx + n <= usize::MAX` is part of the
  contract: TrustedRandomAccess implies it, as `idx < size() = inner.size() - n`.
- `Enumerate`: needs the right for `idx`. `self.count + idx` is not bounded: it is checked as it runs in a build without
  overflow checks, where it wraps. With overflow checks it panics, which is not undefined behaviour.

Callers (by `git grep '__iterator_get_unchecked('` in library/): zip.rs, take.rs, array_chunks.rs, char/mod.rs,
vec/in_place_collect.rs, vec_deque. All call it through the trait, under the conditions above; no contract here asks
for more than those conditions.

## Runs (verify.sh, each with debug assertions on and off)

1. cloned, copied, fuse, map, with the paths after a panic and overflow checks: `try_get_unchecked`,
   `SpecTrustedRandomAccess::try_get_unchecked` (the default impl, which panics) and `Map`. The refinement checker shows
   that `verified/` refines `original/`.
2. `Skip`, without the paths after a panic (`-ignore_unwind_paths`): VeriFast does not yet support leaving a loop that
   has a loop spec by a panic ("Returning out of a requires-ensures loop is not yet supported").
3. `Enumerate`, with the paths after a panic, `-wrapping_arithmetic` and `-C overflow-checks=off`.

Runs 2 and 3 build enumerate.rs and skip.rs (`--cfg overflow_attr_run`). `verified/` drops their seven attributes
`#[rustc_inherit_overflow_checks]`: VeriFast's MIR exporter stops on the checked additions that the attribute makes
(`AddWithOverflow` is not yet supported). VeriFast builds with `-C overflow-checks=off` and checks every addition
itself, so this only makes the checks stricter. For the same reason the refinement checker cannot read
`original/` with these two files, so runs 2 and 3 rest on the text comparison of `verify.sh` (only those attribute lines
differ) instead of the refinement checker.

## What is not proved

- The specialized impl `impl<I: Iterator + TrustedRandomAccessNoCoerce> SpecTrustedRandomAccess for I` of zip.rs, which
  calls `I::__iterator_get_unchecked`. VeriFast reports it as the one UNCHECKED implementation: there is no contract for
  core's `Iterator::__iterator_get_unchecked` for a generic iterator. Every proof here rests on it meeting the contract
  of `SpecTrustedRandomAccess::try_get_unchecked`.
- `Copied`, `Cloned`, `Fuse`, `Zip`: see the build report.
