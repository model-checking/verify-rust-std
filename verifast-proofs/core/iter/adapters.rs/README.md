# VeriFast proof of `__iterator_get_unchecked` of some iterator adapters (Challenge 16)

What is proved: the `__iterator_get_unchecked` functions of `Map` (map.rs), `Skip` (skip.rs) and `Enumerate`
(enumerate.rs), and the helper `try_get_unchecked` of zip.rs that they call, have no undefined behaviour when their
caller meets their contract, for every inner iterator type `I` (no monomorphization) and every length.

Run `bash verify.sh` with the `bin` directory of VeriFast commit ca4eeac0673b75fa148185e06f70c47d9e9b2f10 of
https://github.com/tonygair/verifast (branch `ch16-fixes-2026-12-23`) on the PATH, and, without rustup, the `bin` directory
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
- `Enumerate`: needs the right for `idx`. `self.count + idx` is not bounded: with overflow checks it panics, which is
  not undefined behaviour, and without them it wraps.

Callers (by `git grep '__iterator_get_unchecked('` in library/): zip.rs, take.rs, array_chunks.rs, char/mod.rs,
vec/in_place_collect.rs, vec_deque. All call it through the trait, under the conditions above; no contract here asks
for more than those conditions.

## Runs (verify.sh)

One run of all six files, with the paths after a panic, twice: with debug assertions and overflow checks on, and with
both off. The library's `#[rustc_inherit_overflow_checks]` attributes are kept, so in Enumerate `self.count + idx`
panics on overflow in the first build and wraps in the second; both are checked. The refinement checker shows, in both
builds, that `verified/` refines `original/`. `verify.sh` also compares the text of the code without ghost code with
the library's (`verified-differences.txt`); that comparison refuses code beside a ghost comment over several lines,
and tests itself on such a plant first.

`../adapters.rs-negative/verify.sh`: 14 mutants, each refused in the function or lemma it changes.

## StepBy (step_by.rs): groundwork only

`verified/iter/adapters/step_by.rs` gives StepBy its type invariant `step_minus_one < usize::MAX` as a user `.own`, and a
`.share` in which the inner iterator is shared as its type says and `step_minus_one` (with the invariant) and
`first_take` are frozen. VeriFast's eight obligations for them (drop, own_mono, send, share_mono, share_full,
share_upcast, init_ref, sync) are proved. No function of step_by.rs is verified yet: `original_step` needs contracts for
`NonZero::new_unchecked` and `intrinsics::unchecked_add`, and `new` (which establishes the invariant) needs one for
`SpecRangeSetup::setup`, whose integer-range impls then have to be proved too. step_by.rs is the library's file plus
ghost code only. Its stand-ins in `lib.rs` are `range::RangeIter` (its field is private in the toolchain's core),
`ub_checks::Invariant` and `iter::from_fn`.

## What is not proved

- The specialized impl `impl<I: Iterator + TrustedRandomAccessNoCoerce> SpecTrustedRandomAccess for I` of zip.rs, which
  calls `I::__iterator_get_unchecked`. VeriFast reports it as the one UNCHECKED implementation: there is no contract for
  core's `Iterator::__iterator_get_unchecked` for a generic iterator. Every proof here rests on it meeting the contract
  of `SpecTrustedRandomAccess::try_get_unchecked`.
- `Copied`, `Cloned`, `Fuse`, `Zip`: see the build report.
