# Challenge 22: the iterators of `core::str::iter` (VeriFast)

`original/str/iter.rs` is `library/core/src/str/iter.rs`, unchanged. `verified/str/iter.rs` is the version that VeriFast verifies. The refinement
checker shows that the verified version refines the original. `lib.rs` and `str/mod.rs` supply what the file needs from the rest of `core`.

## What is proved
All 16 functions of the challenge, for strings of any length:

| Type | Functions |
|---|---|
| `Chars` | `next`, `advance_by`, `next_back`, `as_str` |
| `SplitInternal` | `get_end`, `next`, `next_inclusive`, `next_back`, `next_back_inclusive`, `remainder` |
| `MatchIndicesInternal`, `MatchesInternal` | `next`, `next_back` |
| `SplitAsciiWhitespace` | `remainder` |
| `Bytes` | `__iterator_get_unchecked`, the unsafe one: its safety contract is written and proved |

The challenge's table has a `next_match_back` for `SplitInternal`. The file has no such function there; we read it as `next_back`.

Each function is free of undefined behavior if its contract is met. `Chars` stays an iterator over valid UTF-8, and the strings that are returned lie
on character boundaries.

`SplitInternal::remainder` takes `&self`, and its contract asks for any part of the shared iterator, not for sole use of it. So several users of
one `&Split` may call it, on one thread, or on several threads if the searcher is `Sync`. The lemma `SplitInternal_ref_sync` (proved) moves a part to
another thread. Ending the shared use needs every part back, on the thread that started it.

## Panics
Panic checking was first published for this proof in model-checking/verify-rust-std#849. What follows was done separately, without reading that work.

VeriFast checks every path after a panic (no `-ignore_unwind_paths`): none of the 16 functions has undefined behavior there. "User code" is the
pattern's searcher (`haystack`, `next_match`, `next_match_back`). Stack overflow, running out of memory and aborts aren't covered.

| Function | Can it panic? | State after the panic |
|---|---|---|
| `Chars::next`, `next_back`, `as_str` | Never | |
| `SplitAsciiWhitespace::remainder` | Never | |
| `Bytes::__iterator_get_unchecked` | Never, if its safety contract is met | |
| `Chars::advance_by` | Not proved that it can't, with overflow checks on: the sum of 32 `bool`s, or `remainder -= …`. By reading it can't: the sum is at most 32, and `remainder` is more than 32 there | Proved: the iterator is what it was before the call, and can be used again |
| `SplitInternal::get_end` | Only if `haystack` does | `start` and `end` as before, on char boundaries. `finished` is set, so the last piece is lost |
| `SplitInternal::next`, `next_inclusive` | Only if user code does | `start` and `end` as before, on char boundaries. `finished` is set only if the panic came from `get_end`; the last piece is lost then |
| `SplitInternal::next_back`, `next_back_inclusive` | Only if user code does | `start` as before, `finished` not set. `end` as before, or moved inwards to a char boundary if the first of the two searches was done |
| `SplitInternal::remainder` | Only if `haystack` does | No field changed |
| `MatchIndicesInternal`, `MatchesInternal`: `next`, `next_back` | Only if user code does | If `haystack` panics after a match was found, that match is lost |

- **"Never"** holds with debug assertions on and off, and with overflow checks on: VeriFast proves that nothing overflows in any function but
  `advance_by`.
- **"Only if user code does"** is shown with a hypothesis, as VeriFast can't say where a panic comes from. In a copy of the proof the four functions
  that call the searcher are assumed never to panic. VeriFast then proves that none of the other functions does.
- **Using the iterator again is proved only for `Chars`.** Two clients in `str/mod.rs` show it: one describes what is left after `advance_by` panics,
  the other starts from that and calls `next`, `next_back` and `advance_by` again. VeriFast has no contract for `catch_unwind`, so the catch itself
  is modelled.
- **For the ten pattern functions it isn't proved.** VeriFast's contracts of the searcher's methods say nothing about a panic, so the permission to
  use the searcher, and the thread's and the lifetime's tokens, are lost there. What the table says about the iterator's own fields is proved.

Library functions that we take never to panic. VeriFast's library already says so, except of the last three, where this proof adds it. Lines are in
`library/core/src`:

| Function | Evidence |
|---|---|
| `slice::Iter`: `as_slice`, `len`, `next`, `advance_by`, `__iterator_get_unchecked` | `slice/iter.rs:140`, `slice/iter/macros.rs:151`, `166`, `250`, `423` |
| `[T]::iter`, `is_empty`, `as_chunks` (it panics only for chunks of 0) | `slice/mod.rs:1068`, `142`, `1430` |
| `str`: `len`, `is_empty`, `as_bytes`, `get_unchecked`; `from_utf8_unchecked` | `str/mod.rs:155`, `175`, `515`, `701`; `str/converts.rs:178` |
| `char::from_u32_unchecked`, `unwrap_unchecked` of `Option` and `Result`, `NonZero::new` | `char/convert.rs:32`, `option.rs:1128`, `result.rs:1643`, `num/nonzero.rs:523` |
| `into_iter` of `[bool; 32]`, `next` of `Range<usize>`, `?` on an `Option` | `array/iter.rs:63`, `iter/range.rs`, `option.rs:2875`, `2889` |
| `next_code_point` | `str/validations.rs:37`. Also proved, for the iterator used here: `next_code_point_slice_iter__VeriFast_wrapper` has the same body |
| `next_code_point_reverse` | `str/validations.rs:80`, by reading: `next_back` (`slice/iter/macros.rs:443`), `unwrap_unchecked`, shifts by constants and bit operations |
| `utf8_char_width` | `str/validations.rs:283`, by reading: the index is a `u8` and the table has 256 entries |

We planted seven faults on the paths after a panic, and VeriFast refused each for the expected reason: a claim that `next_match` can't panic; the same for
`sum`; `end` broken before a call that can panic and repaired after it; permission to the bytes lost when `sum` panics; a contract that gives
the searcher back twice over; a claim that `finished` isn't set after a panic in `get_end`; and a claim that `next_back` never moves `end`. We also
asked for `false` at the normal exit of the contracts of 25 functions, at the panic exit of the 19 of them that can panic, and at 22 single panic
sites. VeriFast refused all of them (with debug assertions on), so none of these contracts holds for lack of a path.

## What is not proved
- **The results beyond safety.** The contract of `advance_by` doesn't promise that it skips the right number of characters, or say when the result is
  `Ok`. That rests only on the comparison with the original code by the refinement checker. We planted six wrong counts, such as counting two characters
  instead of one: VeriFast accepted all six, and the refinement checker refused all six.
- **Callers of `SplitInternal::remainder` on another thread** need the fact `is_Sync(typeid(<P as Pattern<'a>>::Searcher))`. VeriFast doesn't derive
  it from a Rust bound on an associated type (`P::Searcher<'a>: Sync`), nor for core's concrete searchers, so such a caller has to state it in its
  own contract. This limits the callers that can be proved, not `remainder`'s contract. That the fact is never true of a type that isn't `Sync` rests
  on the VeriFast used (see "The changed VeriFast"), which gives `UnsafeCell<T>` and `ManuallyDrop<T>` types of their own. An earlier version, with
  only the first, could be made to state it for a type that isn't `Sync`: two trait bounds that differ only by a `ManuallyDrop` made VeriFast treat
  the searcher's type as `u8`. This version refuses that route, and two rounds of attacks on it found no other. That is testing, not a proof.
- **That any real pattern meets the contracts of the ten pattern functions.** These are `get_end`, `next`, `next_inclusive`, `next_back`,
  `next_back_inclusive` and `remainder` of `SplitInternal`, and `next` and `next_back` of `MatchIndicesInternal` and `MatchesInternal`. Their contracts
  need a searcher in a known state, and in VeriFast's library only `into_searcher` makes one. That asks for `is_honest_pattern(typeid(P)) == true`: the
  pattern type keeps the promise in the documentation of `Pattern`. The library states this of no type, not even `char` or `&str`, and has no rule to
  prove it. So today no caller can prove it without assuming it, and what we prove of the ten functions holds only for a pattern for which it is true.
- **That a searcher is double-ended** (`is_double_ended`). The library states this of no type either. The eight of the ten that search (all but
  `get_end` and `remainder`) need it when the other end has already moved: `next` and `next_inclusive` after a match was taken from the back,
  `next_back` and `next_back_inclusive` after one was taken from the front. An iterator that is used from one end only doesn't need it.
- **After a panic in user code:** that a `Split`, `MatchIndices` or `Matches` iterator can be used again (see "Panics").
- **That `advance_by` never panics** with overflow checks on. VeriFast's contract of `sum` says nothing about the value, and that it may panic.
- Termination.
- Functions without a contract, such as the public `next` of `Split`, which calls the verified one.

## Assumptions
1. **Three functions of `validations.rs`** (`assume_correct`): `Chars::next` relies on `next_code_point`, `Chars::next_back` on `next_code_point_reverse`,
   and `Chars::advance_by` on `utf8_char_width`. VeriFast takes their contracts as true and doesn't check their bodies. The challenge allows this (its
   assumption 3). There is no `assume` elsewhere. Their contracts now also say that they never panic (see "Panics" for the evidence).
2. **Contracts of library functions,** in VeriFast's `bin/rust/std/lib.rsspec`.
   - The challenge allows assuming `slice` and `pattern.rs`. That covers the rules for `slice::Iter`, `as_chunks` and the searchers.
   - Not on its list, and needed only by `advance_by`: `into_iter`, `map` and `sum` for an array of 32 `bool`s, and that a `NonZero<usize>` may be
     returned from a safe function.
   - The complete list is at the end of this file.
3. **The closure passed to `map` is verified** (`closure_is_verified`). VeriFast verifies its body; the lemma only says so. `map` and `sum` both ask
   for it. A second lemma, `close_closure_own`, says that a closure without captures owns nothing.
4. **Patterns that contain a reference:** the contracts of the ten `SplitInternal`, `MatchIndicesInternal` and `MatchesInternal` functions don't ask that
   what the pattern refers to still exists. Rust's types guarantee that for ordinary callers.
   Two more conditions about patterns are in contracts, so the caller has to supply them, and today can only assume them (see "What is not proved"):
   - `is_honest_pattern`, for all ten functions, through `into_searcher`. `split_internal` and `matches_internal` in `str/mod.rs`, which show that the
     invariants can be met, ask for it too.
   - `is_double_ended`, for the eight that search, if both ends are used.
5. **Subtraction in `advance_by`.** The proof doesn't show that `remainder` never goes below zero. Two runs cover what happens if it does. With
   `-wrapping_arithmetic` it wraps, as in a build without overflow checks. The run with the paths after a panic (`-disable_overflow_check`) doesn't check
   that one subtraction. With overflow checks on it would panic right after `sum`, where the state is the same as when `sum` itself panics, which is
   covered; that last step is by reading.
6. **VeriFast and its refinement checker.** This VeriFast has soundness bugs that aren't fixed. On 2026-12-07 we knew of 68 in the version that this proof
   then used (`48221f74`): at least 42 are in upstream VeriFast too, and at least 9 came with our own changes. The version used now (see "The changed
   VeriFast") repairs some of them, and adds what the shared `remainder` needs. We looked for uses of them in this proof and found none. That isn't a proof that there are none:
   it rests on searches of the source and the compiled code (MIR), and for some bugs only on reading. The ones closest to this proof:
   - **Lifetimes that VeriFast chooses itself** (from our changes). It can choose one that the called function may then end, and from that anything can be
     proved. This proof probably uses the choice, but we found no place where such a lifetime is ended.
   - **Mutable references.** `-track_ref_mut` makes VeriFast follow a `&mut` to a single value that is made from another `&mut` or a raw pointer. It doesn't
     follow slices, `str`, or a `&mut` to a local variable.
   - **Skipped functions.** With `-skip_specless_fns`, verified code can rely on a skipped function that VeriFast doesn't list.
   - **Extra checks in debug builds.** VeriFast takes `ub_checks()` to be false, so it doesn't look at code behind it. This file doesn't call it.
   - **The refinement checker** doesn't see every difference in how references are borrowed, moved or turned into raw pointers, so a mistake in the
     original could be missing in the copy. We compared those steps in the compiled code of both versions.

   None of this covers the bodies of library functions, or bugs that nobody has found yet.

## How the verified version differs
This is every difference in the code, found by comparing both versions without comments and annotations:

- **`unsafe`:** the ten functions of `SplitInternal`, `MatchIndicesInternal` and `MatchesInternal` are `unsafe fn`, because their contracts ask for more
  than their types say. The calls to them, in the public iterators, are in `unsafe { }`.
- **`Chars::next`, `next_back`:** `.map(|ch| …)` is a `match`, with the closure's code in it.
- **`Chars::advance_by`:**
  - The three `while` loops are `loop`s with `if … { break; }`.
  - The array `start_bytes`, the loop that fills it and its `into_iter()` are in a new function, `start_bytes__VeriFast_wrapper`. It takes the chunk as a
    raw pointer and has 32 in place of `CHUNK_SIZE`.
  - `map_or(Ok(()), Err)` is a `match`.
- **Calls of the searcher:** `haystack`, `next_match` and `next_match_back` go through four new functions (`…__VeriFast_wrapper`).
- **`SplitInternal::next`, `next_inclusive`:** `None => self.get_end()` is `None => { let r = self.get_end(); r }`.
- **`SplitInternal::next_back`, `next_back_inclusive`:**
  - `match self.next_back() { Some(elt) if !elt.is_empty() => return Some(elt), _ => … }` is `let r = self.next_back();`, then `if let Some(elt) = r` with
    the test inside, then the code of the `_` case. The same for `next_back_inclusive`. The `if` around it has an empty `else`.
  - The last string is stored in a variable before `Some(…)`.
- **`SplitInternal::remainder`:** the string is stored in a variable before `Some(…)`.
- **`MatchIndicesInternal` and `MatchesInternal`, `next` and `next_back`:** `.map(closure)` is a `match`, and the closure is a named function
  (`…__VeriFast_closure`).
- **Outside `iter.rs`:** in `lib.rs`, `Copied::__iterator_get_unchecked` stores the reference and the value in variables. In `str/mod.rs`, `chars` stores the
  slice iterator in a variable first.
- **Two statement splits for G338** (see "G338: closed in this build"): in `Chars::advance_by`, the result of `as_chunks` is stored in a variable
  before `.0.iter()`; in `chars` (`str/mod.rs`), `s.as_bytes()` is stored in a variable before `.iter()`. Ghost code can then show that the slice
  passed to `iter` is alive, which it cannot do for a temporary made inside the call.
- **For the panic checks:** in `validations.rs`, `utf8_first_byte` is an `unsafe fn` (its contract asks that the shift is in range), and there is a copy of
  `next_code_point` for `slice::Iter`, which nothing calls. In `str/mod.rs` there are two clients of `Chars`, which nothing calls.

The refinement checker accepts all of these: it compares what the compiled functions do, not their text.

## Run
**This proof uses a changed VeriFast**: release 26.10 plus `verifast-26.10.patch` (see "The changed VeriFast"). To build it and check everything, on
Linux (x86_64) or macOS (arm64), in this folder:

```
bash build-verifast.sh ~/vf-ch22 && PATH=~/vf-ch22/bin:$PATH VFTARGET=aarch64-unknown-linux-gnu bash verify.sh
```

`.github/workflows/verifast-challenge-22.yml` runs the same two scripts. `verify.sh` needs the Rust toolchain that this VeriFast uses,
`nightly-2026-09-25`, which `build-verifast.sh` installs. On a Mac, `gcc` must be Apple's: the build fails if a GNU `gcc` comes first on the PATH.

`verify.sh` stops with an error unless all of this holds:
- `original/str/iter.rs` is the library's file.
- The code of `verified/`, without comments and ghost code, is that of `original/` with the differences in `verified-differences.txt`, and no others. The
  refinement checker ignores unwinding, so this is checked on the text. "How the verified version differs" has the differences in words. The calls
  that can panic are the same, in the same order, and no difference changes what is dropped.
- The verified copy of `next_code_point` has the library's body, and so do the three assumed functions.
- What the contracts say about a panic is what `panic-contracts.txt` says.
- Only the three functions of `validations.rs` are assumed.

And, with debug assertions on and off:
1. VeriFast verifies all 16 functions, with the paths after a panic: 0 errors, 1728 statements. As a control, it refuses a copy that says without a
   proof that `next_match` can't panic, so it does check these paths.
2. The same without `-disable_overflow_check`, on a copy in which `advance_by` has no contract and the two clients are removed: 1524 statements. So nothing
   overflows in the other functions. The only dead code is rustc's cleanup code in `split_internal` and `matches_internal`, for panics that can't happen.
3. The same on a copy of that with the hypothesis about the searcher (see "Panics"): 1514 statements.
4. `advance_by`, with subtraction that wraps and without the paths after a panic: 196 statements.
5. The refinement checker finds no errors.

The proof is for aarch64 with `-C target-feature=-neon`. We ran `verify.sh` on an Apple Silicon Mac, natively and with
`VFTARGET=aarch64-unknown-linux-gnu`. The options for VeriFast:
- `-skip_specless_fns`: functions without a contract aren't verified.
- `-ignore_unwind_paths`: paths after a panic aren't checked. Only in run 4.
- `-allow_dead_code`: code that is never reached is accepted. Run 2 checks that there is no other than named there.
- `-allow_assume`: allows the three assumed functions.
- `-wrapping_arithmetic`: see assumption 5.
- `-track_ref_mut`: a stricter check of mutable references, see assumption 6.

`iter.rs` uses the attribute `#[requires]` of the crate `safety`. `safety-stub/safety.rs` is a stand-in that does nothing.

We also planted faults, one at a time, with our previous VeriFast version (`4242e5b6`): 46 false postconditions, changed pieces of code and wrong uses of a
contract, and 14 mistakes with mutable pointers. VeriFast refused all 60. Without `-track_ref_mut` it accepts the 14. These runs weren't repeated in full with
the versions named in this file, and aren't included here. For the shared `remainder` we planted 8 more: a
postcondition that always says `None`, giving back a larger part, giving back a part with another `id`, moving a part to another thread without
`is_Sync`, returning the string from its start, using a part that belongs to another thread, leaving out an `unshare_Searcher` in `next`, and
leaving out the `finished` check. We first ran them with an earlier build that had the same searcher rules but only the `UnsafeCell` change, and
again with the VeriFast used now (`c81e9c06`) on this version of the proof. For the second run they were planted again from our notes, so three of
them (the fourth, seventh and eighth) may differ a little from the first. Both times `verify.sh` refused all 8: VeriFast refused 7, and the refinement
checker the other one.

## The changed VeriFast
Release 26.10 cannot check this file. The patch adds what is missing, and repairs soundness bugs that we found on the way. It has not been reviewed by
VeriFast's maintainers; we offered the changes to them in verifast/verifast#1073. **Whoever accepts this proof also relies on the patch.**

| Part of VeriFast | Lines added | What changes |
|---|---|---|
| `bin/rust` (specifications, trusted) | 2684 | Contracts of library functions, and rules about Rust's types. This proof uses the rules listed in the next section; many of the others are for other proofs |
| `src/rust_frontend/vf_mir_exporter`, `vf_mir` | 7720 | Reads more of rustc's output, and refuses programs on which VeriFast would be unsound |
| `src/rust_frontend/vf_mir_translator` | 3437 | `str`, associated types, contracts on trait methods, loops, references into enum variants, `UnsafeCell<T>` and `ManuallyDrop<T>` as types of their own, `is_empty` on the temporary slice made for a length |
| `src/refinement_checker` | 2234 | Accepts that functions of a private trait become `unsafe`, and compares more than 26.10 does |
| the rest of `src` | 2887 | Support for the above in the verifier, and soundness repairs |

- **Why the patch is this large.** Most of the lines are soundness repairs, and support for other proofs. We chose the version that has had the most
  testing over the shortest one.
- **What is checked.** `build-verifast.sh` fetches the commit of release 26.10 from VeriFast's own repository, applies the patch, and stops unless the
  result has the expected Git tree hash. The other downloads (the Rust toolchain, VeriFast's package of OCaml and Z3, and one code generator) are pinned
  by SHA-256 or by Git commit.
- **Where it comes from.** The patched `src` and `bin` are those of commit `c81e9c06b7ebf20735d15044615d11e972dd43b2` of
  https://github.com/tonygair/verifast (branch `integration/ch22-g338-2026-12-13`), which has the history and the tests. Nothing is downloaded
  from there. It is `204888d5` (branch `integration/repairs-2026-12-11`, which the other challenge PRs use) plus two things that the shared
  `remainder` needs:
  - `UnsafeCell<T>` and `ManuallyDrop<T>` as types of their own, not as `T` (branch `ucell/stage5`, commit `65932442`), so that `is_Sync` is not
    true of a searcher that has a cell;
  - the rules for shared searchers in `bin/rust/std/lib.rsspec`, marked `TRUSTED, approved by Tony 2026-12-12`, with the test of the searcher
    rules brought up to date.

  That was commit `89050593` (branch `integration/ch22-remainder-2026-12-13`), which this proof used before. `c81e9c06` adds the G338 repair
  (next section) on top of it. VeriFast's tests (`tests/rust`) pass on it: 1431, none failing. This proof was written on the earlier commit
  `48221f74` there.

The idea of building a patched VeriFast inside a solution comes from model-checking/verify-rust-std#828. Once a release has these changes, the proof can
be called from `check-verifast-proofs.sh`, and the patch, the build script and the workflow can go.

### G338: closed in this build
G338 is a soundness hole that we found in our VeriFast and in upstream VeriFast: the contracts of `[T]::is_empty`, `[T]::iter`, `str::is_empty` and
`str::as_bytes` asked for nothing, so VeriFast accepted calling them on a reference to freed memory, which is undefined behaviour in Rust. In this
build they ask for evidence that the slice or string is alive, and a reproducer that VeriFast used to accept is now refused. Ch22 calls three of
them; it now shows that the memory is alive at each call with ghost steps (proved lemmas, no new `assume`), and with the two statement splits
listed under "How the verified version differs".

The repair adds these trusted items. Each is marked in the source and was approved by Tony 2026-12-13:
- **Stricter contracts** for `[T]::is_empty`, `[T]::iter`, `str::is_empty` and `str::as_bytes`: the caller must show that it can read the slice or
  string, and gets that permission back. (`[T]::is_empty` and `[T]::iter` take it in the form of the next item.) Approved by Tony 2026-12-13.
- **The count of `as_chunks`:** its result has `self.len() / N` chunks, as the standard library documents. `Chars::advance_by` needs it to show
  that the chunks are alive. Approved by Tony 2026-12-13.
- **`slice_alive`** (for `[T]::is_empty` and `[T]::iter`): the evidence is either permission to read the elements, or the slice's share at a
  lifetime together with a part of that lifetime's token, which is what any safe function given a `&[T]` holds. Approved by Tony 2026-12-13.
- **`create_slice_ref_for_len` gives the pointer:** the temporary slice that VeriFast makes to take a length now has the same address as the
  original, not only the same length. It gives no permission by itself. Approved by Tony 2026-12-13.
- **A change to the translator:** `is_empty` called on that temporary slice is read as "its length is 0", as `len` already is. This relies on the
  MIR exporter's check that such a temporary is used only for its length. Approved by Tony 2026-12-13.

These items weren't in the measured list of rules in the next section.

## Rules that VeriFast itself marks as unchecked
This proof uses five rules whose soundness VeriFast's own library marks as open. The mark means that nobody has checked the rule, not that it is wrong.

| Rule | The mark | Where it is used |
|---|---|---|
| `reborrow_slice_ref`, in `bin/rust/aliasing.rsspec` | `//@ req true; // TODO` | 4 functions: `chars`, `Chars::advance_by`, `Chars::as_str`, `SplitAsciiWhitespace::remainder` |
| `reborrow_str_ref`, same file | `//@ req true; // TODO` | 18 functions: `chars`, `split_internal`, `matches_internal`; `Chars::as_str`; `get_end`, `next`, `next_inclusive`, `next_back`, `next_back_inclusive` and `remainder` of `SplitInternal`; `next` and `next_back` of `MatchesInternal`; the closures of `next` and `next_back` of `MatchIndicesInternal` and `MatchesInternal`; our two wrappers of `haystack` |
| `frac_borrow_split`, in `bin/rust/rust_belt/lifetime_logic.rsspec` | `// Not in RustBelt; TODO: check soundness!` | our lemma `bytes_window`, which gives the share of a part of a string |
| `open_frac_borrow_for_init_ref_lemma` and `close_frac_borrow_for_init_ref_lemma`, same file | `// Lemmas for proving init_ref_S proof obligations. Not in RustBelt; TODO: check soundness!` | our lemmas `init_ref_Chars` and `init_ref_SplitAsciiWhitespace`, for shared references to these two types |

- **The two reborrow rules** don't appear in the proof by name: VeriFast inserts a call where the code takes a new shared reference to a slice or `str`
  from an existing one. We found the functions in VeriFast's log of the whole-file run. The rules say that the new reference equals the old one, and that
  this doesn't panic. They ask for nothing, so VeriFast doesn't check here that the memory is still there. They give no permission to read it. So we rely
  on the old reference being valid, and for that on the compiler's borrow checker. That is an argument, not a machine-checked proof.
- **The other three** are called in the proof. `frac_borrow_split` says that who shares two things for a lifetime shares each of them. The pair opens a
  share for a moment, to set up a new reference to the shared value, and then shares both. We rely on these rules being true as stated. We have no
  machine-checked proof of them.

## The library rules that the proof needs
VeriFast takes these as true without a proof. The list has every rule that the proof needs and that stock VeriFast lacks or has with another text: 38.
It was measured on an earlier version of this proof and of VeriFast, by taking all such rules out and putting back only what the proof asks for. The
three rules for shared searchers (`share_Searcher`, `unshare_Searcher`, `Searcher_ref_sync`) were added to it by hand, and `haystack`,
`init_ref_Searcher` and `end_ref_Searcher` have a new text; that measurement wasn't repeated. Changes inside VeriFast itself and changed
definitions aren't covered by it. The four abstract predicates behind the searcher rules (`Searcher_shared`, `Searcher_shared_end_token`,
`Searcher_ref`, `Searcher_ref_end_token`) have no rules of their own beyond those listed.

| Group | Rules |
|---|---|
| New, for `advance_by` (8) | `slice::Iter::next`, `as_chunks`, `into_iter` for `[bool; 32]`, `map` and `sum` on that iterator, `close_NonZero_usize_own`, `closure_is_verified`, `close_closure_own` |
| Slices and their iterators (6) | `[T]::iter`, `Iter::as_slice`, `Iter::len`, `Iter::advance_by`, `Iter::__iterator_get_unchecked`, `byte_iter_slice_Iter` |
| Patterns (9) | `into_searcher`, `haystack`, `next_match`, `next_match_back`, `init_ref_Searcher`, `end_ref_Searcher`, `share_Searcher`, `unshare_Searcher`, `Searcher_ref_sync` |
| Other library functions (4) | `str::is_empty`, `char::from_u32_unchecked`, `unwrap_unchecked`, `NonZero::new` |
| Lemmas about memory and ownership (8) | `size_of_array_in_memory`, `array_to_Array`, `Array_elems_Array_of_elems`, `points_to_upcast`, `points_to_downcast`, `frac_borrow_implies_scaled`, `Iter_upcast`, `close_tuple_2_own` |
| Stock VeriFast's own (3) | `next` for `Range<usize>` (same text), `points_to_limits` and `Array_to_array` (made stricter) |
