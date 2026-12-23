# VeriFast proof of some functions of the iterator adapters (Challenge 16) — partial

What is proved: the `__iterator_get_unchecked` functions of `Map` (map.rs), `Skip` (skip.rs) and `Enumerate`
(enumerate.rs), and the helper `try_get_unchecked` of zip.rs that they call, have no undefined behaviour when their
caller meets their contract, for every inner iterator type `I` (no monomorphization) and every length. StepBy's type
invariant (`step_minus_one < usize::MAX`) is a proved `.own`/`.share`, `StepBy::new` is verified to establish it, and
`StepBy::original_step` is verified to use it (with one trusted contract, of `NonZero::new_unchecked`; see B).

What these claims do NOT cover, plainly:

- **zip.rs's specialized `SpecTrustedRandomAccess` impl is not verified.** It is the code that runs for these adapters:
  `impl<I: Iterator + TrustedRandomAccessNoCoerce> SpecTrustedRandomAccess for I` calls core's
  `__iterator_get_unchecked`, and VeriFast has no contract for that. VeriFast reports it as the one UNCHECKED
  implementation.
- The claims are about the adapters' own `__iterator_get_unchecked`, under an abstract right to fetch one index of the
  inner iterator (`tra_index`). That right stands for the documented conditions of `TrustedRandomAccess`
  (`idx < size()`, each index at most once unless the iterator is `Clone`). The proof cannot make or copy a right, so
  each function uses exactly the rights its caller gives it. **How those rights follow from the documented conditions is
  argued, not proved.**
- The contracts cover safety only, not the values returned. For example, the index that `Enumerate` returns with an
  item is not specified.
- The ten macro-generated integer-range impls of `SpecRangeSetup::setup` (step_by.rs) are skipped.

This is a partial solution. The table says, for each function of the challenge, what is done and what stops the rest.

## Scope

| Function | File | State |
|---|---|---|
| `__iterator_get_unchecked` | enumerate.rs | done |
| `__iterator_get_unchecked` | map.rs | done |
| `__iterator_get_unchecked` | skip.rs | done |
| `__iterator_get_unchecked` | cloned.rs | VeriFast limit: the item `&'a T` gives no `ref_initialized` for the reborrow in `.clone()`, and there is no contract for a generic `Clone::clone` |
| `__iterator_get_unchecked` | copied.rs | VeriFast limit: reading a generic `T: Copy` through `&'a T` (its share gives no points-to) |
| `__iterator_get_unchecked` | fuse.rs | VeriFast limit: taking the address of a field of a variant of a generic enum (`Some(ref mut iter)`) |
| `__iterator_get_unchecked`, `get_unchecked` | zip.rs | needs a trusted contract (A below) and trusted lemmas that make rights from `size()` |
| `next_unchecked` | cloned.rs, map.rs | gone from the library |
| `original_step` | step_by.rs | done, with the trusted contract B of `NonZero::new_unchecked` |
| `spec_fold`, `spec_for_each` | take.rs | needs contract A and `size()` lemmas |
| `fold` | array_chunks.rs | needs contract A |
| `fold`, `next`, `nth`, `next_back`, `spec_fold` | zip.rs | needs contract A and lemmas |
| `next_back_remainder` | array_chunks.rs | not attempted |
| `spec_next_chunk` | copied.rs | not attempted |
| `next_chunk_dropless` | filter.rs | not attempted |
| `next_chunk` | filter_map.rs | not attempted |
| `as_array_ref`, `as_uninit_array_mut`, `push`, `drop` | map_windows.rs | not attempted |

A. Core's `Iterator::__iterator_get_unchecked` has no contract in VeriFast for a generic iterator. A contract in the
terms of this proof would be, in `std/lib.rsspec` (with `tra_index` moved there):

    unsafe fn __iterator_get_unchecked<'a>(self: &'a mut Self, idx: usize) -> <Self as std::iter::Iterator>::Item;
    //@ req thread_token(?t) &*& *self |-> ?v0 &*& std::iter::tra_index::<Self>(self, idx);
    //@ ens thread_token(t) &*& *self |-> ?v1 &*& < <Self as std::iter::Iterator>::Item>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?v1;

B. `original_step` calls `NonZero::new_unchecked` and `intrinsics::unchecked_add`. The pinned VeriFast has this trusted
contract for the first, in `bin/rust/std/lib.rsspec` (`impl<T> NonZero<T>`), for `usize` only:

    unsafe fn new_unchecked(n: usize) -> NonZero<usize>;
    //@ req typeid(T) == typeid(usize) &*& n != 0;
    //@ ens result.get() == n;
    //@ on_unwind_ens false;

That is core's safety condition ("The value must not be zero"); its body cannot unwind when `n != 0`. The second needs
no text: rustc lowers `unchecked_add` to the MIR operator `AddUnchecked`, which VeriFast checks for overflow. The proof
of `original_step` reads `step_minus_one` from the share, whose invariant `step_minus_one < usize::MAX` makes the
`+ 1` fit and the result non-zero. Its one code change, `let r = ...; r` in place of the tail expression, lets the
ghost code close the borrow after the read (`verified-differences.txt`).

## Running it

`bash build-verifast.sh DIR` builds VeriFast commit ee912488aa3f69f6b771c73e141c5f7dc1aa008e (source tree
52edaf95d951820ff02724eaccd3ba3423ad5bc9) of https://github.com/tonygair/verifast (branch `ch16-spec-a-2026-12-23`:
release 26.10 plus not yet released changes, among them overflow-checked operators of `#[rustc_inherit_overflow_checks]`
fns, a panic out of a loop with a loop spec, and contract B of `NonZero::new_unchecked`).
Then run `bash verify.sh` with `DIR/bin` on the PATH; without rustup, put the `bin` directory of toolchain
nightly-2026-09-25 before any other `rustc`. `../adapters.rs-negative/verify.sh` runs the negative tests.
`.github/workflows/verifast-challenge-16.yml` does all three.

## Layout

- `original/iter/adapters/{cloned,copied,enumerate,fuse,map,skip,step_by}.rs`: the library's files. `enumerate.rs` lacks the line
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
proof, so each function can only pass on rights its caller gave it, and the proof shows that it passes on exactly those rights (a claim about safety, not about the values computed):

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

One run of all seven files, with the paths after a panic, twice (360 and 359 statements): with debug assertions and overflow checks on, and with
both off. The library's `#[rustc_inherit_overflow_checks]` attributes are kept, so in Enumerate `self.count + idx`
panics on overflow in the first build and wraps in the second; both are checked. The refinement checker shows, in both
builds, that `verified/` refines `original/`. `verify.sh` also compares the text of the code without ghost code with
the library's (`verified-differences.txt`); that comparison refuses code beside a ghost comment over several lines,
and tests itself on such a plant first.

`../adapters.rs-negative/verify.sh`: 22 mutants, each refused in the function or lemma it changes. The three mutants of
Enumerate and the five of `original_step` are tried with overflow checks on and off: 30 refusals.

## StepBy (step_by.rs)

StepBy's type invariant `step_minus_one < usize::MAX` is part of a user `.own`. Its `.share` keeps the inner iterator
shared as its type says, and freezes `step_minus_one` (with the invariant) and `first_take`. VeriFast's eight
obligations for them are proved: drop, own_mono, send, share_mono, share_full, share_upcast, init_ref and sync.
`StepBy::new` is verified: it asserts `step != 0` and stores `step - 1`, so it establishes the invariant.
`StepBy::original_step` is verified: it opens the share's frozen `step_minus_one`, so `step_minus_one + 1` cannot
overflow and is not zero, and it returns a valid `NonZero<usize>` (B above).

The local trait fn `SpecRangeSetup::setup` gets the contract of a safe fn (the inner iterator's own in and out), and its
default impl is verified. Its ten integer-range impls, made by the macro `spec_int_ranges!`, are not. Their bodies call
`<Range<_> as Iterator>::size_hint` and `usize::div_ceil`, which have no contract in VeriFast, and a ghost annotation in
the macro cannot name the type of the instance. Their result only feeds the inner iterator's own, which for an integer
range holds nothing; the invariant does not depend on them. verify.sh checks that the skipped impls are exactly these
ten and the zip impl below.

step_by.rs is the library's file plus ghost code, `{` on its own line after three contracts, and `let r = ...; r` in
`original_step` (`verified-differences.txt`). Its stand-ins in `lib.rs` are `range::RangeIter` (its field is private in the toolchain's
core), `ub_checks::Invariant` and `iter::from_fn`.

## What is not proved

- The specialized impl `impl<I: Iterator + TrustedRandomAccessNoCoerce> SpecTrustedRandomAccess for I` of zip.rs, which
  calls `I::__iterator_get_unchecked`. VeriFast reports it as the one UNCHECKED implementation: there is no contract for
  core's `Iterator::__iterator_get_unchecked` for a generic iterator (contract A). Every proof of an adapter here rests
  on it meeting the contract of `SpecTrustedRandomAccess::try_get_unchecked`.
- The ten integer-range impls of `SpecRangeSetup::setup` (above).
- Everything that the scope table does not mark as done.
