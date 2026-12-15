# Challenge 18: Formal Verification of `core::slice::iter` with VeriFast

- **Challenge:** [Challenge 18: Verify the safety of `slice` iter functions](../../../../doc/src/challenges/0018-slice-iter.md) (Tracking issue [#282](https://github.com/model-checking/verify-rust-std/issues/282))
- **Tool:** VeriFast `26.10` with the three patches in [`verifast-patches/`](./verifast-patches/) (separation logic, RustBelt-style semantic typing), and its `refinement-checker`
- **Trusted base:** [`TRUSTED-BASE.md`](./TRUSTED-BASE.md) lists the tool patches, the external specs, the bodyless lemmas and the known caveats (its Section 6). The claims below hold only together with those caveats.
- **Scope of the proof:**
  - **What VeriFast verifies.** `verified/` is a standalone `#![no_core]` crate. It contains annotated copies of `slice/iter.rs` and `slice/iter/macros.rs`, and a harness `lib.rs` with crate-local `Iterator`, `DoubleEndedIterator`, `ExactSizeIterator` and `TrustedRandomAccess*` traits. It is compiled against a `core` built from the `rust-src` of `nightly-2026-09-25`, not against this repository's `library/core`. The proof is therefore about this re-hosted copy (TRUSTED-BASE.md, caveat 5).
  - **Link to `library/core`.** `original/slice/iter.rs` and `original/slice/iter/macros.rs` are byte-identical to `library/core/src/slice/iter.rs` and `library/core/src/slice/iter/macros.rs` (`verify.sh` runs `diff`). `refinement-checker` checks `verified/` against `original/` under both `-C debug-assertions=on` and `-C debug-assertions=off`. The verified sources are not textually identical to the originals (TRUSTED-BASE.md, Section 4.3).
  - **Unbounded slice lengths** (all `0 <= len <= usize::MAX` with `len * size_of::<T>() <= isize::MAX`; no loop unrolling, no length bound).
  - **Generic `T`, including ZSTs (`size_of::<T>() == 0`).** No monomorphization.
  - **Arbitrary `const N: usize`** for `ArrayWindows<'a, T, N>`.
  - **Type invariants.** Verified constructors establish the type invariant (`own`) of `Iter`, `IterMut`, `ChunksExact`, `ChunksExactMut`, `RChunksExact` and `RChunksExactMut`. For every other iterator type the constructor has no spec and is not verified, so the type invariant is assumed, not established (Section 1.1). 18 of the 34 safe Part 2 functions depend on such an assumed invariant.
  - **No `assume(...)`, `assume_correct`, `#[verifast::trusted]`, `__VeriFast_wrapper` or `ignore_ref_creation` in `verified/`.** VeriFast runs without `-allow_assume`, `-allow_dead_code` and `-allow_ignore_ref_creation`, so no directive exempts a reference creation from the checks VeriFast has. This is not full Tree Borrows checking: VeriFast `26.10` does not check the creation of `&mut` references, and its specs for creating `&[T]` and `&str` references are `req true; // TODO` (TRUSTED-BASE.md, caveat 7).
  - **Normal form and pins.** `verify.sh` (step 2c) also rejects a text of `verified/` that VeriFast could read differently from these checks (for example a `//@` after code on the same line), pins `verified/std_extra.rsspec` and `trusted-safe-trait-contracts.txt` by SHA-256, and counts over the whole text the words `lem`, `type_pred_def`, `type_proj_def`, `allow_dead_code` and `leak` and the type predicate instances `pred<..> <Type>.name(..)`, and pins the lines that contain these words (TRUSTED-BASE.md, Section 1). A run with `VF_UPDATE_FUNCTION_LIST=1` rewrites `verified-functions.txt` and ends with exit status 3. Each VeriFast run must also print `0 errors found`.
  - **`-ignore_unwind_paths`.** Panic paths are not verified. This includes panics of the user closures in `fold`, `for_each`, `position`, `rposition`, `Split::next` and `Split::next_back` (TRUSTED-BASE.md, caveat 1).
  - **VeriFast's built-in specs are unmodified.** `bin/rust/{prelude.rsspec,prelude_core.rsspec,std/lib.rsspec}` of VeriFast `26.10` are used as released. The additional specs are in `verified/std_extra.rsspec` and are trusted (TRUSTED-BASE.md, Section 4).
  - **No inlining rule is added to `refinement-checker`.** The 5 `Option::map_or` calls (counted after macro expansion) and the 4 `ExactSizeIterator::len` calls made by verified functions are kept as calls. The stock `Option::map` rule is relied on in one place: `ChunksExactMut::next` is written with a `match` in `verified/`, where the original calls `.map(|(chunk, rest)| ...)`.
  - **Negative suite.** Both tools accept the unmutated proof, and all 29 mutants in [`../iter.rs-negative/`](../iter.rs-negative/) are rejected with the error text expected for each (Section 3). The suite is wired into `verifast-proofs/check-verifast-proofs-negative.sh`.
  - **Existing proofs.** No file under `verifast-proofs/alloc/` is changed. `check-verifast-proofs.sh`, `check-verifast-proofs-negative.sh` and `patch-verifast-proofs.sh` keep their existing entries; the entries for this proof are appended.

---

## 1. Challenge 18 Target Coverage

`doc/src/challenges/0018-slice-iter.md` has 61 table rows: 16 function names in Part 1, 11 unsafe functions and 34 safe functions in Part 2. The 16 Part 1 names stand for 40 functions: 16 each for `Iter` and `IterMut`, and `next` and `size_hint` for each of the four `forward_iterator!` types. That makes 85 listed functions (40 + 11 + 34). The unsafe table names `ChunksExact` twice; this proof reads the second row as `ChunksExactMut`.

| | Listed | Verified as listed | Verified in a different form | Not in this snapshot |
|---|---|---|---|---|
| Part 1 | 40 | 39 | 1: `IterMut::make_slice` is verified as an `unsafe fn` with its own precondition, not as the safe function the challenge lists (Section 2) | 0 |
| Part 2, unsafe | 11 | 9 | 0 | 2: `ArrayChunks` and `ArrayChunksMut` |
| Part 2, safe | 34 | 34 | 0 | 0 |
| Total | 85 | 82 | 1 | 2 |

So 82 of the 85 listed functions are verified as listed, not all of them. Of the 34 safe Part 2 functions, 18 are verified relative to a type invariant that no verified code establishes (Section 1.1).

`verify.sh` checks that the `verifast -verbose 1` log names 96 functions as verified. These are the 83 functions above (82 + 1) and 13 functions the challenge does not list: the 8 unsafe helpers of `iterator!` (`next_back_unchecked`, `post_inc_start`, `pre_dec_end`, `__iterator_get_unchecked`, for `Iter` and for `IterMut`), `GenericSplitN::{next, size_hint}`, `ArrayWindows::__iterator_get_unchecked`, `Iter::as_slice` and `IterMut::as_slice`. The recorded run reports `5584` statements verified, zero errors, zero inconsistency warnings. After each VeriFast run, under `-C debug-assertions=on` and `off`, it also compares the names of all functions of `verified/` that VeriFast verified with `verified-functions.txt` (465 names; the log also names lemmas and the functions that VeriFast generates for its own checks), so a function that drops out of verification makes the run fail. It parses every lemma declaration in the ghost code of `verified/**/*.rs` and requires a body (148 lemmas), and fails on a `type_pred_def` or `type_proj_def` in these files.

> **Note on `ArrayChunks` and `ArrayChunksMut`:** Upstream Rust removed `ArrayChunks` and `ArrayChunksMut` from `library/core/src/slice/iter.rs` prior to this repository's snapshot, so these two listed rows have no counterpart here. `ArrayWindows` is present. Its `__iterator_get_unchecked` is verified but is not a listed row; its `next`, `nth`, `next_back` and `nth_back` are listed rows (arbitrary `const N: usize`).

### 1.1 Type invariants that no verified code establishes

Each iterator type has an `own` predicate, which is its type invariant. A safe method is verified under the assumption that `own` holds for `self` on entry, and it must re-establish `own` on exit. Such a proof says: the method is safe if the invariant holds. The invariant itself must come from the constructors.

- **Established.** `Iter::new`, `IterMut::new`, `ChunksExact::new`, `ChunksExactMut::new`, `RChunksExact::new` and `RChunksExactMut::new` have contracts and are verified. They establish `own` for their types.
- **Assumed.** Every other constructor in the file has no spec, and `-skip_specless_fns` skips it: `Split::new`, `SplitInclusive::new`, `SplitMut::new`, `SplitInclusiveMut::new`, `RSplit::new`, `RSplitMut::new`, `SplitN::new`, `RSplitN::new`, `SplitNMut::new`, `RSplitNMut::new`, `Windows::new`, `Chunks::new`, `ChunksMut::new`, `ArrayWindows::new`, `RChunks::new`, `RChunksMut::new`, `ChunkBy::new` and `ChunkByMut::new`. The challenge does not list these constructors. The `own` invariants of their types are assumed, not established.
- **Not provable as written.** For six types the constructor could not be verified against the current `own` even with a spec: `Split`, `Chunks`, `ChunksMut`, `ArrayWindows`, `RChunks` and `RChunksMut`. There are two reasons.
  1. Their `own` contains the validity facts of the slice (`shared_slice_valid` / `mut_slice_valid`: non-null, aligned, `len * size_of::<T>() <= isize::MAX`, within the address space). In this proof a `&[T]` or `&mut [T]` argument carries these facts only after a real call such as `NonNull::from_ref` or `split_at_unchecked` has returned `ref_valid` (TRUSTED-BASE.md, caveat 6). These constructors make no such call.
  2. The `own` of `Chunks`, `ChunksMut`, `RChunks` and `RChunksMut` contains `0 < chunk_size`, and the `own` of `ArrayWindows` contains `0 < N`. The only place that enforces this is the `assert!` in `[T]::chunks`, `[T]::chunks_mut`, `[T]::rchunks`, `[T]::rchunks_mut` and `[T]::array_windows` in `library/core/src/slice/mod.rs`. That file is outside the verified crate. A safe function cannot have a precondition stronger than its generated contract, so `Chunks::new` cannot require `0 < size`.
- **Affected rows.** 18 of the 34 safe Part 2 functions rely on one of these six invariants: `Split` 2, `Chunks` 1, `ChunksMut` 4, `ArrayWindows` 4, `RChunks` 2, `RChunksMut` 5. In Part 1, `SplitN` and `RSplitN` contain a `Split` and inherit its invariant.
- **Where `0 < chunk_size` is established by verified code.** Only in the four exact-chunk constructors. There it follows from `slice.len() % chunk_size`: with `chunk_size == 0` this expression panics, and panic paths are ignored under `-ignore_unwind_paths`.

### Part 1: `library/core/src/slice/iter/macros.rs` (50 Verified Functions: 40 Listed, 10 Not Listed)

- **`iterator!` for `Iter<'a, T>` (16 safe + 4 unsafe helpers = 20/20):**
  `make_slice`, `ExactSizeIterator::{len, is_empty}`, `Iterator::{next, size_hint, count, nth, advance_by, last, fold, for_each, position, rposition, __iterator_get_unchecked}`, `DoubleEndedIterator::{next_back, nth_back, advance_back_by}`, `next_back_unchecked`, `post_inc_start`, `pre_dec_end`.
- **`iterator!` for `IterMut<'a, T>` (15 safe + `make_slice` as `unsafe fn` + 4 unsafe helpers = 20/20):**
  `make_slice` *(verified as `unsafe fn`, see Section 2)*, `ExactSizeIterator::{len, is_empty}`, `Iterator::{next, size_hint, count, nth, advance_by, last, fold, for_each, position, rposition, __iterator_get_unchecked}`, `DoubleEndedIterator::{next_back, nth_back, advance_back_by}`, `next_back_unchecked`, `post_inc_start`, `pre_dec_end`.
- **`forward_iterator!` (8/8) + generic `GenericSplitN<I>` (2/2):**
  `SplitN::{next, size_hint}`, `RSplitN::{next, size_hint}`, `SplitNMut::{next, size_hint}`, `RSplitNMut::{next, size_hint}`, plus `GenericSplitN::{next, size_hint}` verified generically for all `I: SplitIter<Item = T>`, with `.own`/`.share`/`_drop`/`_own_mono`/`_send`/`_share_mono`/`_share_full`/`_sync`/`init_ref_*` lemmas. The `map_or` closure of `GenericSplitN::size_hint` is verified in a rewritten form: in `verified/` it reads `self_ref.count` through a reference obtained from `self` by a raw-pointer cast, where the original reads `self.count`. The proof of `GenericSplitN` uses the trait contracts of `I`. Of the four inner iterators, only `Split` has verified `next`, `next_back` and `finish`; those of `SplitMut`, `RSplit` and `RSplitMut` have no spec and are not verified (the challenge does not list them). The `size_hint` of all four inner iterators has no spec and is not verified either; `GenericSplitN::size_hint` calls it through the trait contract, which is assumed for these impls (TRUSTED-BASE.md, Section 3.3). The `size_hint` of `GenericSplitN` and of the four `forward_iterator!` types is verified against the trait contract with `size_hint_post` defined as `true`, so the proof shows memory safety of `size_hint` and nothing about the returned bounds.

### Part 2A: Unsafe Function Safety Contracts (`library/core/src/slice/iter.rs`, 9 of the 11 listed rows, plus `ArrayWindows`)

The file has 10 `__iterator_get_unchecked` implementations in this snapshot. All 10 are verified. Each has a VeriFast precondition that corresponds to `idx < self.len()`, stated over the fields of the iterator together with the validity of the underlying slice:
`Windows`, `Chunks`, `ChunksMut`, `ChunksExact`, `ChunksExactMut`, `ArrayWindows`, `RChunks`, `RChunksMut`, `RChunksExact`, `RChunksExactMut`.

Nine of these are listed rows. `ArrayWindows` is not a listed row. The listed rows `ArrayChunks` and `ArrayChunksMut` do not exist in this snapshot. The precondition of `Windows::__iterator_get_unchecked` requires `shared_slice_valid` for the field `v`; `Windows` has no custom `own`, so this does not follow from `<Windows>.own`.

### Part 2B: Safe Abstractions Containing `unsafe` (`library/core/src/slice/iter.rs`, 34/34)

All 34 listed functions are verified. The table also names the two unlisted `as_slice` functions and the supporting functions. The rows of `Split`, `Chunks`, `ChunksMut`, `ArrayWindows`, `RChunks` and `RChunksMut` (18 functions) are verified relative to an assumed type invariant (Section 1.1).

| Type | Verified Safe Functions |
|---|---|
| `Iter<'a, T>` | `new` (+ unlisted `as_slice`, supporting `[T]::iter`) |
| `IterMut<'a, T>` | `new`, `into_slice`, `as_mut_slice` (+ unlisted `as_slice`) |
| `Split<'a, T, P>` | `next`, `next_back` (+ both `\|x\| (self.pred)(x)` closures and `SplitIter::finish`); invariant assumed |
| `Chunks<'a, T>` | `next_back`; invariant assumed |
| `ChunksMut<'a, T>` | `next`, `nth`, `next_back`, `nth_back` (+ supporting `size_hint`); invariant assumed |
| `ChunksExact<'a, T>` | `new` |
| `ChunksExactMut<'a, T>` | `new`, `next`, `nth`, `next_back`, `nth_back` (+ supporting `size_hint`) |
| `ArrayWindows<'a, T, N>` | `next`, `nth`, `next_back`, `nth_back`; invariant assumed |
| `RChunks<'a, T>` | `next`, `next_back`; invariant assumed |
| `RChunksMut<'a, T>` | `next`, `nth`, `last`, `next_back`, `nth_back` (+ supporting `size_hint`); invariant assumed |
| `RChunksExact<'a, T>` | `new` |
| `RChunksExactMut<'a, T>` | `new`, `next`, `nth`, `next_back`, `nth_back` (+ supporting `size_hint`) |

---

## 2. `IterMut::make_slice` Is Verified as an `unsafe fn`, Not as Listed

In `library/core/src/slice/iter/macros.rs`, the `iterator!` macro generates the private helper:
```rust
fn make_slice(&self) -> &'a [T] {
    unsafe { from_raw_parts(self.ptr.as_ptr(), len!(self)) }
}
```
For `Iter<'a, T>`, returning `&'a [T]` from `&self` is sound because `Iter<'a, T>` owns an immutable shared slice of lifetime `'a`.
For `IterMut<'a, T>`, the signature `fn make_slice(&self) -> &'a [T]` is not individually a sound safe abstraction: its return lifetime `'a` is detached from `&self`'s borrow lifetime `'_`, so a safe caller within `core::slice::iter` could obtain `s: &'a [T] = it.make_slice()`, drop the borrow of `it`, and call `it.next()` to obtain `&'a mut T` aliasing `s` (mutable-aliasing UB).

In `core::slice::iter`, `IterMut::make_slice` is sound only because it is private (`Restricted` visibility) and its callers (`IterMut::as_slice(&self) -> &[T]` and `IterMut::Debug::fmt`) immediately shorten the returned lifetime `&'a [T]` to `&self`'s borrow lifetime. This is not a bug in the standard library: no safe code outside the module can call the function.

Consequence for the challenge: the challenge lists `make_slice` among the Part 1 functions to be verified for `IterMut`. This proof does not verify it as the safe function that is listed. It verifies a function with the same body, declared `unsafe fn`, against a precondition written for this proof. Whether that satisfies the listed row is for the reviewers to decide. The row is counted separately in Section 1.

In `verified/slice/iter/macros.rs` and `verified/slice/iter.rs`:
1. `Iter::make_slice` and `pub fn Iter::as_slice(&self) -> &'a [T]` remain **safe** functions and are checked against the contract that VeriFast generates from their signatures.
2. Private `IterMut::make_slice` is declared `unsafe fn make_slice(&self) -> &'a [T]`. `refinement-checker` accepts a safe-to-unsafe change for private functions. The precondition is stated over the two fields: fractions of `(*self).ptr` and `(*self).end_or_len`, `[_]array_share::<T>(k, t, ptr, len)` for some lifetime `k`, and `iter_valid(ptr, end_or_len, len)`. The postcondition gives `<[T]>.share(k, t, result)` at that same `k`, not at `'a`. Its two callers are edited accordingly: `IterMut::as_slice` calls it as `unsafe { (&*(self as *const Self)).make_slice() }` and `Debug::fmt` as `unsafe { self.make_slice() }`.
3. `IterMut.share` contains `[_]array_share::<T>(k, t, s.ptr.as_ptr(), len)` at the borrow lifetime `k` of `&self`. `IterMut_share_full` proves it with `full_borrow_unnest_m` and `array_fbc_share_full_m`. This lemma needs `lifetime_inclusion(k, 'a) == true` in its precondition. Stock VeriFast `26.10` does not provide that fact in the `_share_full` proof obligation; patch 01 adds it (TRUSTED-BASE.md, Section 3.2, item 1). `IterMut_share_full` is the only lemma in the proof that uses it. With this `share`, the unlisted `pub fn IterMut::as_slice(&self) -> &[T]` is verified as a safe function and discharges the precondition of `make_slice`.
4. Mutants `M04_iter_mut_make_slice_unsound_safe` and `M15_iter_mut_as_slice_lifetime_escape` check that VeriFast reports an error when `unsafe` is removed from `IterMut::make_slice` and when `IterMut::as_slice` returns `&'a [T]`. For both, the suite checks a fragment of the expected error message (Section 3).

---

## 3. Negative Test Suite (29 Mutants, 29 Rejected)

Run via `verifast-proofs/check-verifast-proofs-negative.sh` or `bash ../iter.rs-negative/verify.sh`.

The suite has 29 mutants: 22 for VeriFast (`M01` to `M22`), 6 for `refinement-checker` (`R01` to `R06`) and 1 for the trusted-contract list (`T01`).

**What the suite checks.** The suite first runs VeriFast and `refinement-checker` on the unmutated proof and stops if either rejects it; otherwise every mutant would fail for that reason alone. A mutant then counts as rejected only if the tool exits with an error, its output contains the text expected for that mutant (the 5th argument of `run_mutant` in `run_negative.sh`), and the output has no rustc error (`error[E` or `aborting due to`), so a mutant that does not compile is a failure of the suite. The expected text is a fragment of the error message, without line numbers. It ties each mutant to one kind of error. It does not show that the error is at the mutated line. For the `refinement-checker` mutants the text names the kind of mismatch. Only the text for `R06` names the function. The text for `R02` names the method (`as iter::Iterator>::next`) but not the type. The texts for `R01` and `R05` name basic blocks only.

| ID | Tool | Mutation Tested | Result |
|---|---|---|---|
| `M01_iter_next_off_by_one` | VeriFast | `Iter::next` advances `ptr.add(2)` instead of `ptr.add(1)` | Rejected (the `count * size_of::<T>() <= isize::MAX` conjunct of the `NonNull::add` contract fails first; the message is not a bounds message) |
| `M02_iter_get_unchecked_oob` | VeriFast | `Iter::__iterator_get_unchecked` dereferences `add(idx + 1)` | Rejected (OOB pointer) |
| `M03_iter_mut_aliasing_next` | VeriFast | `IterMut::next` does `ptr.add(0)` (aliasing `&mut T`) | Rejected (missing `full_borrow`) |
| `M04_iter_mut_make_slice_unsound_safe` | VeriFast | Remove `unsafe` from `IterMut::make_slice(&self) -> &'a [T]` | Rejected (no `points_to` chunk for the field `ptr`: as a safe function it gets the default contract, which gives only a share of `*self`; the message shows a contract mismatch, not the lifetime escape itself) |
| `M05_iter_mut_fold_oob` | VeriFast | `IterMut::fold` reads `ptr.add(i + 1)` | Rejected (the `count * size_of::<T>() <= isize::MAX` conjunct of the `NonNull::add` contract for `i + 1` fails first; the message is not a bounds message) |
| `M06_iter_mut_nth_wrong_bounds` | VeriFast | `IterMut::nth` changes `n >= len` to `n > len` | Rejected (`1 <= len - n`) |
| `M07_windows_get_unchecked_oob` | VeriFast | `Windows::__iterator_get_unchecked` uses `add(idx + 1)` | Rejected (OOB pointer) |
| `M08_chunks_next_back_oob` | VeriFast | `Chunks::next_back` splits at `v.len() + 1` | Rejected (overflow/OOB) |
| `M09_chunks_mut_next_no_min` | VeriFast | `ChunksMut::next` omits `cmp::min` | Rejected (slice bounds) |
| `M10_chunks_exact_new_oob` | VeriFast | `ChunksExact::new` splits at `fst_len + 1` | Rejected (overflow/OOB) |
| `M11_array_windows_next_oob` | VeriFast | `ArrayWindows::next` slices `&self.v[2..]` instead of `[1..]` | Rejected (`start <= end`) |
| `M12_rchunks_mut_last_oob` | VeriFast | `RChunksMut::last` ignores remainder (`end = chunk_size`) | Rejected (`end <= len`) |
| `M13_split_next_oob` | VeriFast | `Split::next` calls `get_unchecked(idx + 2..)` | Rejected (overflow/OOB) |
| `M14_split_next_closure_ub` | VeriFast | After the predicate call in `Split::next`'s closure, read a `bool` through `ptr::without_provenance(0)` | Rejected (no `points_to` chunk for the null pointer) |
| `M15_iter_mut_as_slice_lifetime_escape` | VeriFast | `IterMut::as_slice` returns `&'a [T]` instead of `&[T]` | Rejected (missing `'a` share) |
| `M16_chunks_mut_size_hint_wrong_len` | VeriFast | `ChunksMut::size_hint` returns `(1, Some(1))` on empty slice | Rejected (the postcondition of `ChunksMut::size_hint` itself; the mutant does not exercise the check against the trait contract) |
| `M17_generic_splitn_closure_null_deref_ub` | VeriFast | `GenericSplitN::size_hint`'s closure reads `self_ref.count` and then returns a `usize` read through `ptr::without_provenance(0)` | Rejected (no `points_to` chunk for the null pointer) |
| `M18_forged_empty_slice_validity` | VeriFast | Ghost lemma closes `<[T]>.share` for an empty slice at address 0 and asks for its validity facts (`ens false`) | Rejected (no `ref_valid` for a ghost-made pointer) |
| `M19_chunks_exact_new_validity_of_input_slice` | VeriFast | `ChunksExact::new` asks for the validity facts of its input slice, which no real call has returned | Rejected (cannot prove `ref_valid`) |
| `M20_iter_new_validity_before_from_ref` | VeriFast | `Iter::new` asks for the validity facts before the `NonNull::from_ref` call | Rejected (cannot prove `ref_valid`) |
| `M21_ghost_slice_len_bound` | VeriFast | Ghost lemma claims `l.len() <= usize::MAX` for a slice pointer parameter of a lemma | Rejected (`03-slice-metadata-bounds.patch` bounds only non-ghost values) |
| `M22_rchunks_next_split_past_len` | VeriFast | `RChunks::next` splits at `self.chunk_size` instead of `min(len, chunk_size)` | Rejected (precondition `mid <= self.len()` of `split_at_unchecked`; unlike `M08`, `M10` and `M13`, no overflow check is involved) |
| `R01_macro_iter_body_tamper` | `refinement-checker` | Tamper `Iter::count` inside `iterator!` macro to return `0` | Rejected (MIR mismatch) |
| `R02_macro_fwd_body_tamper` | `refinement-checker` | Tamper `SplitNMut::next` inside `forward_iterator!` to return `None` | Rejected (MIR mismatch) |
| `R03_macro_trait_impl_tamper` | `refinement-checker` | Add `T: Copy` bound to `TrustedLen` inside `iterator!` | Rejected (clause count mismatch) |
| `R04_macro_export_rejected` | `refinement-checker` | Add `#[macro_export]` before `macro_rules! forward_iterator!` in `original/` and in `verified/` | Rejected (an exported macro definition is compared as text, and the two definitions differ) |
| `R05_closure_body_tamper` | `refinement-checker` | Tamper `Split::next` closure `(self.pred)(x)` to `!(self.pred)(x)` | Rejected (closure MIR check: the original's terminator against the added negation) |
| `R06_map_or_body_tamper` | `refinement-checker` | Tamper `GenericSplitN::size_hint` `map_or` default `self.count` to `0` | Rejected (MIR mismatch) |
| `T01_trusted_list_drop_size_hint` | VeriFast | Remove `iter::Iterator::size_hint` from `trusted-safe-trait-contracts.txt` | Rejected; the output must contain `-trusted_safe_trait_contract iter::Iterator::size_hint to accept it` (checked by the suite) |

---

## 4. Reproducing Locally or in CI

Both positive verification and negative verification run via the repository's official scripts:

```bash
bash verifast-proofs/check-verifast-proofs.sh
bash verifast-proofs/check-verifast-proofs-negative.sh
```

Or run Challenge 18 standalone (automatically builds and caches the patched VeriFast `26.10` binaries from `verifast-patches/`):

```bash
bash verifast-proofs/core/slice/iter.rs/verify.sh
bash verifast-proofs/core/slice/iter.rs-negative/verify.sh
```
