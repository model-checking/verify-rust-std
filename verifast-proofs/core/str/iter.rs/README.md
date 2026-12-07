# Challenge 22: the iterators of `core::str::iter` (VeriFast)

`original/str/iter.rs` is `library/core/src/str/iter.rs`, unchanged. `verified/str/iter.rs` is the version that VeriFast verifies. The refinement
checker shows that the verified version refines the original. `lib.rs` and `str/mod.rs` supply what the file needs from the rest of `core`.

## What is proved
All 16 functions of the challenge, for strings of any length. For one of them, `SplitInternal::remainder`, the contract is narrower than its use in
`core` (see "What is not proved"):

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

## What is not proved
- **The results beyond safety.** The contract of `advance_by` doesn't promise that it skips the right number of characters, or say when the result is
  `Ok`. That rests only on the comparison with the original code by the refinement checker. We planted six wrong counts, such as counting two characters
  instead of one: VeriFast accepted all six, and the refinement checker refused all six.
- **`SplitInternal::remainder` on a shared iterator.** It takes `&self`, but its contract asks for sole use of the searcher inside. So the proof doesn't
  cover several users of one `&Split` that call `remainder`, on one thread or on several. We therefore don't count this function as done. A general
  contract would need VeriFast to know reliably which types may be shared between threads, and one known bug there isn't fixed: it can accept a generic
  type with an `UnsafeCell` inside as `Sync`. This proof doesn't use that property.
- What happens while unwinding after a panic, termination, and the absence of panics.
- Functions without a contract, such as the public `next` of `Split`, which calls the verified one.

## Assumptions
1. **Three functions of `validations.rs`** (`assume_correct`): `Chars::next` relies on `next_code_point`, `Chars::next_back` on `next_code_point_reverse`,
   and `Chars::advance_by` on `utf8_char_width`. VeriFast takes their contracts as true and doesn't check their bodies. The challenge allows this (its
   assumption 3). There is no `assume` elsewhere.
2. **Contracts of library functions,** in VeriFast's `bin/rust/std/lib.rsspec`.
   - The challenge allows assuming `slice` and `pattern.rs`. That covers the rules for `slice::Iter`, `as_chunks` and the searchers.
   - Not on its list, and needed only by `advance_by`: `into_iter`, `map` and `sum` for an array of 32 `bool`s, and that a `NonZero<usize>` may be
     returned from a safe function.
   - The complete list is at the end of this file.
3. **The closure passed to `map` is verified** (`closure_is_verified`). VeriFast verifies its body; the lemma only says so. `map` and `sum` both ask
   for it. A second lemma, `close_closure_own`, says that a closure without captures owns nothing.
4. **Patterns that contain a reference:** the contracts of the ten `SplitInternal`, `MatchIndicesInternal` and `MatchesInternal` functions don't ask that
   what the pattern refers to still exists. Rust's types guarantee that for ordinary callers.
5. **Subtraction in `advance_by` may wrap** (`-wrapping_arithmetic`). The proof doesn't show that `remainder` never goes below zero. It covers the case
   that it wraps, as in a build without overflow checks.
6. **VeriFast and its refinement checker.** This VeriFast has soundness bugs that aren't fixed. On 2026-12-07 we knew of 68: at least 42 are in upstream
   VeriFast too, and at least 9 came with our own changes. We looked for uses of them in this proof and found none. That isn't a proof that there are none:
   it rests on searches of the source and the compiled code (MIR), and for some bugs only on reading. The ones closest to this proof:
   - **Lifetimes that VeriFast chooses itself** (from our changes). It can choose one that the called function may then end, and from that anything can be
     proved. This proof probably uses the choice, but we found no place where such a lifetime is ended.
   - **Mutable references.** `-track_ref_mut` makes VeriFast follow a `&mut` to a single value that is made from another `&mut` or a raw pointer. It doesn't
     follow slices, `str`, or a `&mut` to a local variable.
   - **Skipped functions.** With `-skip_specless_fns`, verified code can rely on a skipped function that VeriFast doesn't list.
   - **Extra checks in debug builds.** VeriFast takes `ub_checks()` to be false, so it doesn't look at code behind it. This file doesn't call it.
   - **The refinement checker** doesn't see every difference in how references are borrowed, moved or turned into raw pointers, so a mistake in the
     original could be missing in the copy. We compared those steps in the compiled code of both versions.

   None of this covers the bodies of library functions, what happens after a panic, or bugs that nobody has found yet.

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

The refinement checker accepts all of these: it compares what the compiled functions do, not their text.

## Run
The proof needs changes to VeriFast that aren't released: branch `integration/pattern` of https://github.com/tonygair/verifast, commit
`48221f74064c691cb52071a5c88c644f0fc50f4f`. Put its `bin` directory on the `PATH`, then run `bash verify.sh`. It needs the Rust toolchain that this
VeriFast uses, `nightly-2026-09-25`.

`verify.sh` stops with an error unless all of this holds, with debug assertions on and off:
- `original/str/iter.rs` is the library's file.
- VeriFast reports 0 errors (1453 statements verified), and that it verified each of the 16 functions.
- The refinement checker finds no errors.
- Only the three functions of `validations.rs` are assumed.

It was only run on an Apple Silicon Mac. The options for VeriFast:
- `-skip_specless_fns`: functions without a contract aren't verified.
- `-ignore_unwind_paths`: paths after a panic aren't checked.
- `-allow_assume`: allows the three assumed functions.
- `-wrapping_arithmetic`: see assumption 5.
- `-track_ref_mut`: a stricter check of mutable references, see assumption 6.

`iter.rs` uses the attribute `#[requires]` of the crate `safety`. `safety-stub/safety.rs` is a stand-in that does nothing.

We also planted faults, one at a time, with our previous VeriFast version (`4242e5b6`): 46 false postconditions, changed pieces of code and wrong uses of a
contract, and 14 mistakes with mutable pointers. VeriFast refused all 60. Without `-track_ref_mut` it accepts the 14. These runs weren't repeated in full with
the version named above, and aren't included here.

## The library rules that the proof needs
VeriFast takes these as true without a proof. The list has every rule that the proof needs and that stock VeriFast lacks or has with another text: 35.
It was measured on an earlier version of this proof and of VeriFast, by taking all such rules out and putting back only what the proof asks for. Changes inside VeriFast itself and changed definitions
aren't covered by it.

| Group | Rules |
|---|---|
| New, for `advance_by` (8) | `slice::Iter::next`, `as_chunks`, `into_iter` for `[bool; 32]`, `map` and `sum` on that iterator, `close_NonZero_usize_own`, `closure_is_verified`, `close_closure_own` |
| Slices and their iterators (6) | `[T]::iter`, `Iter::as_slice`, `Iter::len`, `Iter::advance_by`, `Iter::__iterator_get_unchecked`, `byte_iter_slice_Iter` |
| Patterns (6) | `into_searcher`, `haystack`, `next_match`, `next_match_back`, `init_ref_Searcher`, `end_ref_Searcher` |
| Other library functions (4) | `str::is_empty`, `char::from_u32_unchecked`, `unwrap_unchecked`, `NonZero::new` |
| Lemmas about memory and ownership (8) | `size_of_array_in_memory`, `array_to_Array`, `Array_elems_Array_of_elems`, `points_to_upcast`, `points_to_downcast`, `frac_borrow_implies_scaled`, `Iter_upcast`, `close_tuple_2_own` |
| Stock VeriFast's own (3) | `next` for `Range<usize>` (same text), `points_to_limits` and `Array_to_array` (made stricter) |
