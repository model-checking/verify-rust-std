# VeriFast proof of some functions of the iterator adapters (Challenge 16) — partial

What is proved: the `__iterator_get_unchecked` functions of `Map` (map.rs), `Skip` (skip.rs), `Enumerate`
(enumerate.rs), `Fuse` (fuse.rs), `Copied` (copied.rs) and `Cloned` (cloned.rs), and the helper `try_get_unchecked` of
zip.rs that they call, have no undefined behaviour when their caller meets their contract, for every inner iterator type
`I` and item type `T` (no monomorphization) and every length. `Copied` and `Cloned` rest on three trusted items of the
pinned VeriFast (C below). StepBy's type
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
- `Copied` rests on the trusted lemma `share_Copy` (C below): that the share of every `Copy` type gives a read of its
  value. For the built-in types and for structs of the program this is RustBelt's condition on `Copy`; for the abstract
  `Copy` types of the library (`Option`, `MaybeUninit`, closures, fn pointers) it is argued, not proved.
- `Cloned` rests on the trusted contract of `Clone::clone` (C below): that every impl of `Clone` meets the contract of a
  safe fn of its signature. Impls that VeriFast skips (derived impls, and impls without a contract under
  `-skip_specless_fns`) are not checked against it.

This is a partial solution. The table says, for each function of the challenge, what is done and what stops the rest.

## Scope

| Function | File | State |
|---|---|---|
| `__iterator_get_unchecked` | enumerate.rs | done |
| `__iterator_get_unchecked` | map.rs | done |
| `__iterator_get_unchecked` | skip.rs | done |
| `__iterator_get_unchecked` | cloned.rs | done, with the trusted contract of `Clone::clone` and `create_ref_shared` (C) |
| `__iterator_get_unchecked` | copied.rs | done, with the trusted lemma `share_Copy` and `is_Copy` (C) |
| `__iterator_get_unchecked` | fuse.rs | done (no trusted text; it uses the Option discriminant rule of D) |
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

C. `Copied` and `Cloned` use three trusted items of the pinned VeriFast, approved 23 Dec 2026. They are quoted here
verbatim from commit 31931626959f93feae338af86328f237fe2b2555 of https://github.com/tonygair/verifast.

C1. `share_Copy` and `is_Copy`, in `bin/rust/rust_belt/general.rsspec` (used by `Copied`, whose contract asks for
`is_Copy(typeid(T)) == true`, which rustc's bound `T: Copy` gives the caller):

    // Copy (Ch16, Copied's `*r` for `r: &'a T`, `T: Copy`).
    //
    // `is_Copy(typeid(T)) == true` means: rustc's `T: Copy` holds. As for is_Freeze, no fact about any concrete type is given
    // (VeriFast erases UnsafeCell<U> and ManuallyDrop<U> to U, so a fact for u8 would also hold for UnsafeCell<u8>), so the
    // fact can only come from a precondition, and in the end from an unverified caller that rustc checked for `T: Copy`.
    fix is_Copy(type_id: *_) -> bool;

    // TRUSTED (Ch16 Copy). Safe code copies a value of a Copy type out of a shared reference (`*r`), as often as it likes, and
    // proves nothing for it. So for every Copy type, a share for k gives, while k is alive, a read of the value at l and an own
    // for it, every time. This is RustBelt's condition on Copy types (the sharing predicate of a Copy type gives a fraction of
    // `l |-> v` and `own(v)`), and it is what VeriFast already asks of a struct of the program that implements Copy: lemma S_copy
    // (G274, G280; gen_copy_proof_oblig in vf_mir_translator.ml), of the same form as this one. For a struct whose own and share are
    // those of its fields, it follows from the fields, which are Copy too. For the built-in Copy types (integers, bool, char, raw
    // pointers, shared references, function pointers) the share is a fractional borrow of the bytes and an own that holds for
    // every value or is itself a [_] chunk. A Copy type has no UnsafeCell in its bytes, so the value cannot change during k.
    // A copy is made by real code, hence nonghost_callers_only.
    lem share_Copy<T>(k: lifetime_t, t: thread_id_t, l: *T);
        nonghost_callers_only
        req type_interp::<T>() &*& is_Copy(typeid(T)) == true &*& [?q]lifetime_token(k) &*& [_](<T>.share)(k, t, l);
        ens type_interp::<T>() &*& [q]lifetime_token(k) &*& exists::<T>(?v) &*& [_]frac_borrow(k, mk_points_to::<T>(l, v)) &*& (<T>.own)(t, v);

C2. The contract of `Clone::clone`, in `bin/rust/std/lib.rsspec` (used by `Cloned` for `r.clone()`):

    mod clone {

        trait Clone {

            // TRUSTED (Ch16 Cloned). Clone::clone is a safe trait fn, so every impl of it must meet the contract that VeriFast gives a
            // safe fn with its signature `fn(&'a Self) -> Self`, as for Fn::call above: given a share of `*self` for a living 'a, it
            // returns an owned Self. It may panic. The lifetime is named k here, bound by the caller's chunks: the lifetime of the
            // reference that a body passes is erased in MIR, and VeriFast would take 'static for an unnamed 'a. For an impl, k is its 'a.
            fn clone<'a>(self: &'a Self) -> Self;
            //@ req thread_token(?t) &*& [?q]lifetime_token(?k) &*& [_](<Self>.share(k, t, self));
            //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& <Self>.own(t, result);
            //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token(k);

        }

    }

C3. `create_ref_shared`, in `bin/rust/aliasing.rsspec` (used by `Cloned` for the reborrow `&*r` that `r.clone()` passes):

    // TRUSTED (Ch16 Cloned). A shared reborrow `&*r` of a local shared reference r (not a parameter: there create_ref is used), when
    // the proof has precreated a reference for the place. It is create_ref, the rule for `&*(r as *const T)`, plus a share of the
    // place for a lifetime k that is alive, which create_ref does not ask for. Why the share: for a local r, create_ref alone would
    // also accept a reference to a local whose block has ended, initialized from the memory that VeriFast keeps for it (G247, G339;
    // tests/rust/reborrow_shared_precreated.rs, dead_local). A share of the place for a living k shows that the memory is lent until
    // k ends; for a local whose block has ended, such a share already allows reading it, without any reborrow.
    fn create_ref_shared<T>(x: *T) -> *T;
    //@ req ref_precreated_token(x, ?p) &*& [?f]ref_initialized(p) &*& [_](<T>.share)(?k, ?t, x) &*& [?q]lifetime_token(k);
    //@ ens [f]ref_initialized(p) &*& [q]lifetime_token(k) &*& result == p &*& ref_origin(result) == ref_origin(x);
    //@ on_unwind_ens false;

D. The discriminant of an `Option` (no trusted text). `Fuse` matches on `self.iter`, an `Option<I>` for a type
parameter `I`. Which bit patterns of an `Option<I>` mean `Some` depends on `I`'s layout (a niche), which is not known
for a type parameter. The pinned VeriFast answers `Some` for a read of the discriminant of an `Option<T>` at `o` only
when the proof holds both `Option_Some::<T>(o)` and the payload chunk `*Option_Some_0_ptr::<T>(o) |-> _`, with a
value of type `T`; otherwise the read needs the whole `*o |-> _`, as before. This is the same rule for every `T`, and
it adds no trusted text: semantically, it answers what a read of the closed `Option` would answer (std's
`close_points_to_Option_Some`, at the smaller of the two fractions). `Fuse`'s contract asks for `self.iter |-> Some(_)`; its proof opens it (`open_points_to_Option_Some`) just
before the match, so the payload chunk is held at the read.

## Running it

`bash build-verifast.sh DIR` builds VeriFast commit 403b772bfd360d521cbad3f358f87368d7f2357b (source tree
5b0703afd2cc3e061542ade1f494fa045d9cfa43) of https://github.com/tonygair/verifast (branch `closure-hold-key-on-ch16-2026-12-24`:
release 26.10 plus not yet released changes, among them overflow-checked operators of `#[rustc_inherit_overflow_checks]`
fns, a panic out of a loop with a loop spec, contract B of `NonZero::new_unchecked`, the places of a variant of a
generic enum (`Some(ref mut iter)`), the trusted items C and the `Option` discriminant rule D; on top of commit
31931626959f93feae338af86328f237fe2b2555 of branch `ch16-adapters-2026-12-23`, it holds a closure call's lifetimes per
calling body, not per source location, a soundness fix that changes no file in `bin`).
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
- `Fuse`: needs `self.iter` to be `Some` and the right for `idx` of the iterator inside. That is the library's own
  `#[requires(self.iter.is_some() && ...)]` of the fn; its `None` arm is `intrinsics::unreachable()`.
- `Copied`: needs the right for `idx` and `is_Copy(typeid(T))` (the bound `T: Copy`); reads the item `*r` through the
  share that the item `&'a T` gives (C1), and returns an owned `T`.
- `Cloned`: needs the right for `idx` and a living `'a`; reborrows the item (C3) and calls `clone` (C2), on every path,
  also when `clone` panics, giving back the lifetime token.

Callers (by `git grep '__iterator_get_unchecked('` in library/): zip.rs, take.rs, array_chunks.rs, char/mod.rs,
vec/in_place_collect.rs, vec_deque. All call it through the trait, under the conditions above; no contract here asks
for more than those conditions.

## Runs (verify.sh)

One run of all seven files, with the paths after a panic, twice (399 and 398 statements): with debug assertions and overflow checks on, and with
both off. The library's `#[rustc_inherit_overflow_checks]` attributes are kept, so in Enumerate `self.count + idx`
panics on overflow in the first build and wraps in the second; both are checked. The refinement checker shows, in both
builds, that `verified/` refines `original/`. `verify.sh` also compares the text of the code without ghost code with
the library's (`verified-differences.txt`); that comparison refuses code beside a ghost comment over several lines,
and tests itself on such a plant first.

`../adapters.rs-negative/verify.sh`: 31 mutants, each refused in the function or lemma it changes. The three mutants of
Enumerate, the five of `original_step` and the nine of Fuse, Copied and Cloned (for each: a wrong index, a false
postcondition, and one more: Fuse's contract allowing `None`, Copied's without `is_Copy`, Cloned's without its
`on_unwind` block) are tried with overflow checks on and off: 48 refusals.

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
