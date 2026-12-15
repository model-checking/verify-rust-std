# Challenge 16: Formal Verification of `core::iter::adapters` with VeriFast

- **Challenge:** [Challenge 16: Verify the safety of Iterator functions](../../../../doc/src/challenges/0016-iter.md) (Tracking issue [#280](https://github.com/model-checking/verify-rust-std/issues/280))
- **Tool:** VeriFast `26.10` with the two patches in [`verifast-patches/`](./verifast-patches/), built by `verifast-patches/build.sh`, and its `refinement-checker`. Patch `01` changes the verifier (+2,235 / -298 lines in 15 files) and adds the option `-trusted_safe_trait_contract`. Patch `02` changes the `refinement-checker` (+53 / -7 lines). The proofs do not run on the stock `26.10` release.
- **Trusted base:** See [`TRUSTED-BASE.md`](./TRUSTED-BASE.md). It describes both patches, lists every external contract, bodyless lemma, bodyless predicate and bodyless fixpoint of `verified/std_extra.rsspec`, and states the known gaps (§6).
- **Verification Guarantees:**
  - **Unbounded iterator lengths** (`0 <= len <= usize::MAX`, plus unbounded `> usize::MAX` for `TrustedLen` iterators in `Zip::spec_fold`)
  - **Generic types (`T`, `I`, `A`, `B`, `F`, `P`) including ZSTs (`size_of::<T>() == 0`), non-`Copy` `Drop` types, and interior mutability**: zero monomorphization
  - **Arbitrary const generic `const N: usize`** (`ArrayChunks`, `Buffer`, `SpecNextChunk`, `Filter::next_chunk_dropless`, `FilterMap::next_chunk`)
  - **Zero `assume(...)`, zero `assume_correct`, zero `#[verifast::trusted]`, zero `__VeriFast_wrapper`, zero `ignore_ref_creation`, zero bodyless lemmas in `verified/**/*.rs`**: VeriFast runs **without `-allow_assume`, without `-allow_dead_code`, and without `-allow_ignore_ref_creation`**. `verify.sh` parses the ghost code of the `*.rs` files: each of the 98 lemmas must have a body, the ten `type_pred_def` declarations must be the ones listed in `TRUSTED-BASE.md` §4.3, and the calls of four trusted lemmas that have a side condition are counted against fixed numbers (`TRUSTED-BASE.md` §6 item 11). It does not read `verified/std_extra.rsspec`. Those files contain one bodyless fixpoint, `ZipImpl::Item_typeid` (`zip.rs:219`; `TRUSTED-BASE.md` §4.3), and no bodyless predicate. `verified/std_extra.rsspec` holds 43 bodyless lemmas, 15 bodyless predicates and 5 bodyless fixpoints; all of them are trusted (`TRUSTED-BASE.md` §4). 48 lines carry the per-line directive `//~allow_dead_code` (15 in `map_windows.rs`, 33 in `zip.rs`), on `debug_assert!` checks that are expanded by hand.
  - **Normal form and pins:** `verify.sh` (step 2c) also rejects a text of `verified/` that VeriFast could read differently from these checks (for example a `//@` after code on the same line), pins `verified/std_extra.rsspec` and `trusted-safe-trait-contracts.txt` by SHA-256, and counts over the whole text the words `lem`, `type_pred_def`, `type_proj_def`, `allow_dead_code` and `leak` and the type predicate instances `pred<..> <Type>.name(..)`, and pins the lines that contain these words (TRUSTED-BASE.md §1). A run with `VF_UPDATE_FUNCTION_LIST=1` rewrites `verified-functions.txt` and ends with exit status 3.
  - **Zero VeriFast built-in stdlib patches:** VeriFast `26.10` `bin/rust/{prelude.rsspec,prelude_core.rsspec,aliasing.rsspec,rust_belt/*,std/lib.rsspec}` are unmodified (0 lines patched); crate-local external specs live in `verified/std_extra.rsspec` (621 lines)
  - **Zero custom `refinement-checker` inliners or ignored clauses:** `02-refinement-checker-upstream-fixes.patch` (+53/-7 lines) consists of changes that are also in upstream VeriFast PRs (`#1048`, `#1062`, `#1063`, `#1076`, `#1083`, `#1087`), including strict `TypeOutlives` checking and tuple reflexivity in `values_equal`, plus two that are not proposed upstream yet (decoding `Alias` types such as `<I as Iterator>::Item`, and binding `Self` for trait methods), and a 1-line soundness hardening in `main.ml` so modified closures inside `#![feature(specialization)]` impls are always refinement-checked
  - **Byte-identical `original/iter/adapters/*.rs` copies** (all 13 files, `diff` = 0 against `library/core/src/iter/adapters/`), checked mechanically by `verify.sh` and `refinement-checker` under **both `-C debug-assertions=on` and `-C debug-assertions=off`**
  - **Negative suite:** both tools accept the unmutated proof, and all 36 mutants in [`../adapters-negative/`](../adapters-negative/) are rejected with the error text expected for each (Section 3). The suite is wired into `verifast-proofs/check-verifast-proofs-negative.sh`
  - **Zero regressions** on `verifast-proofs/alloc/raw_vec/mod.rs` (1,690 statements + dual `refinement-checker`), `verifast-proofs/alloc/collections/linked_list.rs` (1,543 statements + `refinement-checker`), and `tests/rust/purely_unsafe/arrays.rs` (112 statements)

---

## 1. Challenge 16 Target Coverage (25 / 25 Live Targets + 6 Inner Closures / Drop Guards / Helpers)

Every live target listed in `doc/src/challenges/0016-iter.md` has a contract, and VeriFast verifies its body against that contract with zero errors under `debug-assertions=on` and `off`. `verify.sh` prints the number of verified statements of each run: 2,457 under `debug-assertions=on` and 2,406 under `off` for this version. It also checks that 31 names (the 25 targets and 6 closures, drop guards and helpers, hard-coded in `verify.sh`) appear in the `verifast -verbose 1` output; that check runs under `debug-assertions=on` only. After each run it also compares the names of all functions of `verified/` that VeriFast verified with the list in `verified-functions.txt` (378 names), under both settings. VeriFast reports no dead code outside the 48 lines marked `//~allow_dead_code`. What a contract means for callers is limited as described in `TRUSTED-BASE.md` §6 items 8 to 11.

> **Note on removed upstream targets (`verify-rust-std#687`):** `Cloned::next_unchecked` and `Map::next_unchecked` were removed upstream from `library/core/src/iter/adapters/{cloned,map}.rs` prior to this repository snapshot. All 25 remaining live targets (8 Part 1 + 17 Part 2) are present and verified.

### Part 1: Unsafe Trait Methods (8 / 8 Live Targets)

The contracts of all 8 live unsafe random-access functions use the linear `TrustedRandomAccessNoCoerce` model (`tra_active` + single-use `tra_slot`). Each body is verified against its own contract. The tool does not compare that contract with the contract of the trait method `Iterator::__iterator_get_unchecked`, which generic callers use (`TRUSTED-BASE.md` §6 item 9).

| # | Adapter File | Verified Unsafe Function |
|---|---|---|
| 1 | `cloned.rs` | `<Cloned<I> as Iterator>::__iterator_get_unchecked` |
| 2 | `copied.rs` | `<Copied<I> as Iterator>::__iterator_get_unchecked` |
| 3 | `enumerate.rs` | `<Enumerate<I> as Iterator>::__iterator_get_unchecked` |
| 4 | `fuse.rs` | `<Fuse<I> as Iterator>::__iterator_get_unchecked` |
| 5 | `map.rs` | `<Map<I, F> as Iterator>::__iterator_get_unchecked` |
| 6 | `skip.rs` | `<Skip<I> as Iterator>::__iterator_get_unchecked` |
| 7 | `zip.rs` | `<Zip<A, B> as Iterator>::__iterator_get_unchecked` |
| 8 | `zip.rs` | `<Zip<A, B> as ZipImpl<A, B>>::get_unchecked` |

### Part 2: Safe Abstractions Containing `unsafe` (17 / 17 Live Targets)

| # | Adapter File | Verified Safe Function | Supporting Closures / Guards / Helpers Verified |
|---|---|---|---|
| 9 | `array_chunks.rs` | `ArrayChunks::next_back_remainder` | `ArrayChunks::new`, `array::IntoIter::as_mut_slice`, `array::iter_next_chunk_inner` |
| 10 | `array_chunks.rs` | `<ArrayChunks<I, N> as SpecFold>::fold` | `fold::{closure#0}` (verified as `FromFn` body) |
| 11 | `copied.rs` | `<slice::Iter<'a, T> as SpecNextChunk>::spec_next_chunk` | `array::IntoIter::new_unchecked`, `Iterator::advance_by`, `ExactSizeIterator::len` |
| 12 | `filter.rs` | `Filter::next_chunk_dropless` | `next_chunk_dropless::{closure#0}` (verified as `TryForEachFn` body) |
| 13 | `filter_map.rs` | `<FilterMap<I, F> as Iterator>::next_chunk` | `next_chunk::{closure#0}` (`TryForEachFn`) + `<Guard<'_, T> as Drop>::drop` |
| 14 | `map_windows.rs` | `Buffer::as_array_ref` | `Buffer::buffer_ptr`, `Buffer_full_borrow_to_shared` |
| 15 | `map_windows.rs` | `Buffer::as_uninit_array_mut` | `Buffer::buffer_mut_ptr` |
| 16 | `map_windows.rs` | `Buffer::push` | `flatten_2xN_mu`, `unflatten_2xN_mu` |
| 17 | `map_windows.rs` | `<Buffer<T, N> as Drop>::drop` | `borrow_array_at_lft`, `borrow_array_at_lft_end` |
| 18 | `step_by.rs` | `StepBy::original_step` | `StepBy` full RustBelt `.own`/`.share`/`_share_full`/`init_ref_StepBy` |
| 19 | `take.rs` | `<Take<I> as SpecTake>::spec_fold` | `TrustedRandomAccessNoCoerce::size` |
| 20 | `take.rs` | `<Take<I> as SpecTake>::spec_for_each` | `TrustedRandomAccessNoCoerce::size` |
| 21 | `zip.rs` | `<Zip<A, B> as ZipImpl<A, B>>::fold` | `<Zip<A, B> as ZipImpl<A, B>>::new` (the `TrustedRandomAccess` impl; `Zip::new` itself has no contract and is skipped) |
| 22 | `zip.rs` | `<Zip<A, B> as ZipImpl<A, B>>::next` | none (the wrapper `<Zip<A, B> as Iterator>::next` has no contract and is skipped) |
| 23 | `zip.rs` | `<Zip<A, B> as ZipImpl<A, B>>::nth` | `Zip::super_nth` |
| 24 | `zip.rs` | `<Zip<A, B> as ZipImpl<A, B>>::next_back` | `DoubleEndedIterator::next_back` linear tail-trimming contract (`#137255`) |
| 25 | `zip.rs` | `<Zip<A, B> as SpecFold>::spec_fold` | Unbounded `TrustedLen` remaining count, held in linear `trusted_len_owned` tokens (`> usize::MAX` supported) |

---

## 2. Stdlib Soundness Findings

1. **`rust-lang/rust#153803` (`Filter::next_chunk_dropless` and `FilterMap::next_chunk` with `N == 0`):** Both functions index `array.get_unchecked_mut(0)` before checking `initialized == N`, which is out-of-bounds UB if `N == 0`. Our specifications require `0 < N`, and negative mutant `M14_filter_next_chunk_n_zero_bug153803` shows that VeriFast rejects the proof when `0 < N` is relaxed to `0 <= N`.
2. **`rust-lang/rust#153803`, second case (`EvilIter`, custom `Iterator::try_for_each`):** Both `Filter::next_chunk_dropless` and `FilterMap::next_chunk` rely on `Iterator::try_for_each` halting once the closure returns `ControlFlow::Break(())`. Because `Iterator` is a safe trait, a hostile `try_for_each` override can trigger out-of-bounds writes. This assumption is isolated in the contract of `Iterator::try_for_each` in `verified/std_extra.rsspec`. That contract has a second condition, which VeriFast does not check: its argument `is_cont` must be the continue test of `R::branch`; both uses pass `ops::cf_is_continue` for `ControlFlow<(), ()>`, and `verify.sh` pins them (`TRUSTED-BASE.md` §6 item 11).
3. **`rust-lang/rust#137255` (`ZipImpl::next_back` tail trimming):** The linear `tra_active` + `tra_slots` model tracks tail slots `[len..sz_a)` and `[len..sz_b)` and requires `DoubleEndedIterator::next_back` to consume `tra_slot(sz - 1)`. A body that trims the tail twice or reads a slot twice does not verify (mutants `M10` and `M11`). The trusted lemma `tra_active_to_own_for_drop` would let a proof get around this (`TRUSTED-BASE.md` §6 item 11).
4. **Private `Zip::spec_fold` (`!is_tra`):** `Zip::spec_fold` calls `self.a.next()`, which is sound only because `spec_fold` of the module-private `trait SpecFold` is never reached for a `Zip` in TRA mode. `<Zip as Iterator>::fold` calls `ZipImpl::fold`. Only the default `ZipImpl::fold` (`zip.rs:476-481`) calls `spec_fold`; for `TrustedRandomAccessNoCoerce` iterators `ZipImpl::fold` is the specialized body (`zip.rs:515`), which does not. VeriFast does not check this (`TRUSTED-BASE.md` §6 items 4 and 8).

---

## 3. Negative Soundness and Anti-Tampering Test Suite (36 / 36 Rejected)

Run via `verifast-proofs/check-verifast-proofs-negative.sh` or `bash ../adapters-negative/verify.sh`:

| ID | Tool | Mutation Tested | Result |
|---|---|---|---|
| `M01_cloned_get_unchecked_oob` | VeriFast | `Cloned::__iterator_get_unchecked` accesses `idx + 1` | Rejected (`(idx + 1) < sz`) |
| `M02_copied_get_unchecked_oob` | VeriFast | `Copied::__iterator_get_unchecked` accesses `idx + 1` | Rejected (`(idx + 1) < sz`) |
| `M03_enumerate_get_unchecked_oob` | VeriFast | `Enumerate::__iterator_get_unchecked` accesses `idx + 1` | Rejected (bounds check) |
| `M04_fuse_get_unchecked_oob` | VeriFast | `Fuse::__iterator_get_unchecked` accesses `idx + 1` | Rejected (`(idx + 1) < sz`) |
| `M05_map_get_unchecked_oob` | VeriFast | `Map::__iterator_get_unchecked` accesses `idx + 1` | Rejected (`(idx + 1) < sz`) |
| `M06_skip_get_unchecked_oob` | VeriFast | `Skip::__iterator_get_unchecked` accesses `idx + self.n + 1` | Rejected (bounds check) |
| `M07_step_by_original_step_zero` | VeriFast | `StepBy::original_step` calls `NonZero::new_unchecked(0)` | Rejected (`NonZero_valid`) |
| `M08_take_spec_fold_oob` | VeriFast | `<Take<I> as SpecTake>::spec_fold` accesses `__iterator_get_unchecked(i + 1)`. `spec_for_each` has the same call and is not mutated | Rejected (bounds check) |
| `M09_zip_get_unchecked_oob` | VeriFast | `ZipImpl::get_unchecked` accesses `self.a` at `idx + 1` | Rejected (bounds check) |
| `M10_zip_next_double_slot` | VeriFast | `ZipImpl::next` omits `self.index += 1` (double TRA slot) | Rejected (missing linear `tra_slots`) |
| `M11_zip_next_back_double_tail` | VeriFast | `ZipImpl::next_back` omits `self.len -= 1` (double tail slot) | Rejected (bounds/slot check) |
| `M12_zip_spec_fold_unwrap_none` | VeriFast | The postcondition of `next` in counted mode (`next_post`, `lib.rs`) allows `None`, so `Zip::spec_fold` unwraps a possibly-`None` value | Rejected (`unwrap_unchecked` needs `Some`) |
| `M13_copied_spec_next_chunk_oob` | VeriFast | `spec_next_chunk` (`copied.rs`) passes `N + 1` as the count of `copy_nonoverlapping` | Rejected (possible overflow of `N + 1`). VeriFast stops at the overflow check, so the mutant does not exercise the bounds of the copy |
| `M14_filter_next_chunk_n_zero_bug153803` | VeriFast | Relax `0 < N` to `0 <= N` on `Filter::next_chunk_dropless` | Rejected (`0 < int_of_const(N)`) |
| `M15_filter_map_guard_drop_uninit` | VeriFast | `Guard::drop` uses the range `..self.initialized + 1` | Rejected (possible overflow of `initialized + 1`). VeriFast stops at the overflow check, so the mutant does not exercise the drop of an uninitialized slot |
| `M16_array_chunks_next_back_rem_oob` | VeriFast | `ArrayChunks::next_back_remainder` uses `rem = iter_len % N + 1` | Rejected (`is_err` fails) |
| `M17_array_chunks_fold_closure_oob` | VeriFast | `ArrayChunks::fold::{closure#0}` accesses `i + local + 1` | Rejected (bounds check) |
| `M18_map_windows_as_array_ref_oob` | VeriFast | `Buffer::as_array_ref` reads `self.start + 1` | Rejected (pointer bounds) |
| `M19_map_windows_push_copy_oob` | VeriFast | `Buffer::push` copies from `self.start + 2` | Rejected (pointer bounds) |
| `M20_map_windows_drop_uninit_slice` | VeriFast | `Buffer::drop` passes `cast_slice(N + 1)` to `drop_in_place` | Rejected (missing `array_at_lft`) |
| `M21_shared_borrow_keeps_iter_value` | VeriFast | Two ghost assertions added to `ArrayChunks::next_back_remainder` state that `self.iter` has the same value before and after the shared borrow for `self.iter.len()` | Rejected (value unknown after `borrow_end`). This exercises the stock borrow rules, not a trusted lemma of this proof |
| `M22_len_is_function_of_iter_value` | VeriFast | A ghost assertion added to `ArrayChunks::next_back_remainder` states that the result of `self.iter.len()` equals `iter_size_hint(v).0` for the value `v` held before the borrow | Rejected (the contract of `ExactSizeIterator::len` does not relate the result to the value). This exercises that contract and the stock borrow rules, not a trusted lemma of this proof |
| `M23_spec_fold_needs_trusted_len_bound` | VeriFast | `Zip::spec_fold` precondition drops `[_]trusted_len::<A>()` | Rejected (`zip_hint_tl` needs both witnesses) |
| `M24_spec_fold_count_off_by_one` | VeriFast | `Zip::spec_fold` loop invariant lets the tokens cover one iteration fewer than remain | Rejected (`next_counted` needs `1 <= n`) |
| `M25_take_spec_fold_needs_tra_bound` | VeriFast | `Take::spec_fold` (`I: TrustedRandomAccess`) without the `[_]trusted_random_access::<I>()` precondition | Rejected (`open_tra_own` needs the bound) |
| `R01_step_by_body_tamper` | `refinement-checker` | Tamper `StepBy::original_step` to add `2` instead of `1` | Rejected (MIR mismatch) |
| `R02_closure_body_tamper` | `refinement-checker` | Tamper `ArrayChunks::SpecFold::fold::{closure#0}` `i + local` to `i` | Rejected (MIR mismatch) |
| `R03_drop_impl_tamper` | `refinement-checker` | Tamper `Buffer::drop` `cast_slice(N)` to `cast_slice(0)` | Rejected (const mismatch) |
| `R04_type_outlives_clause_tamper` | `refinement-checker` | Add spurious `where I: 'static` bound on `MapWindows::new` | Rejected (clause mismatch) |
| `R05_const_generic_branch_tamper` | `refinement-checker` | Tamper `Buffer::push` `self.start == N` to `self.start == 0` | Rejected (MIR mismatch) |
| `R06_debug_assert_msg_tamper` | `refinement-checker` | Tamper `debug_assert!` message in `Buffer::as_array_ref` | Rejected (const mismatch) |
| `T01_trusted_list_drop_next_back` | VeriFast | Remove `iter::DoubleEndedIterator::next_back` from `trusted-safe-trait-contracts.txt` | Rejected (unlisted explicit spec; message checked) |
| `T02_unlisted_provided_method_spec` | VeriFast | Add a provided method `vf_always_true` with the spec `ens result == true` to `DoubleEndedIterator` | Rejected (unlisted explicit spec; message checked) |
| `S01_copy_lemma_without_is_copy` | VeriFast | A function added to `verified/lib.rs` reads a `T` out of a shared reference with the trusted `Copy` lemmas, for an arbitrary `T` | Rejected (no `is_copy::<T>()` witness) |
| `S02_copied_get_unchecked_without_is_copy` | VeriFast | `Copied::__iterator_get_unchecked` without `[_]is_copy::<T>()` in its precondition | Rejected (the body needs the witness) |
| `S03_option_payload_overwrite` | VeriFast | A function added to `verified/lib.rs` views the payload of an `Option<T>` as `MaybeUninit<T>`, writes another value and closes the view | Rejected (the view must be given back unchanged) |

Limits of the suite:
- The suite first runs VeriFast and `refinement-checker` on the unmutated proof and stops if either rejects it. Without that step a broken proof makes every mutant look rejected.
- A mutant counts as rejected only if the tool exits with an error, its output contains the text expected for that mutant (the 5th argument of `run_mutant` in `run_negative.sh`), and the output has no rustc error (`error[E` or `aborting due to`). A mutant that does not compile is a failure of the suite.
- The expected text is a fragment of the error message without line numbers. It ties a mutant to one kind of error; it does not show that the error is at the mutated line.
- The suite runs under `-C debug-assertions=on` only.

---

## 4. Reproducing Locally or in CI

Both positive verification and negative verification run via the repository's official scripts:

```bash
bash verifast-proofs/check-verifast-proofs.sh
bash verifast-proofs/check-verifast-proofs-negative.sh
```

Or run Challenge 16 standalone (this builds and caches the patched VeriFast `26.10` binaries from `verifast-patches/`). `build-sysroot.sh` builds `core` from the `rust-src` of `nightly-2026-09-25`, while the repository's `rust-toolchain.toml` pins `nightly-2026-11-21`. `verify.sh` checks that the 13 adapter files in `original/` equal those in `library/`; the rest of `core` is the older nightly's.

```bash
bash verifast-proofs/core/iter/adapters/verify.sh
bash verifast-proofs/core/iter/adapters-negative/verify.sh
```
