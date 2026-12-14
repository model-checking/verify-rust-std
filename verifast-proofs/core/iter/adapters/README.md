# Challenge 16: Formal Verification of `core::iter::adapters` with VeriFast

- **Challenge:** [Challenge 16: Verify the safety of Iterator functions](../../../../doc/src/challenges/0016-iter.md) (Tracking issue [#280](https://github.com/model-checking/verify-rust-std/issues/280))
- **Tool:** VeriFast `26.10` (separation logic + RustBelt semantic typing) + `refinement-checker`
- **Trusted Base Audit:** See [`TRUSTED-BASE.md`](./TRUSTED-BASE.md) for a 1-to-1 audit of every patch hunk, every external contract, and every bodyless lemma.
- **Verification Guarantees:**
  - **Unbounded iterator lengths** (`0 <= len <= usize::MAX`, plus unbounded `> usize::MAX` for `TrustedLen` iterators in `Zip::spec_fold`)
  - **Fully generic types (`T`, `I`, `A`, `B`, `F`, `P`) including ZSTs (`size_of::<T>() == 0`), non-`Copy` `Drop` types, and interior mutability**: zero monomorphization
  - **Arbitrary const generic `const N: usize`** (`ArrayChunks`, `Buffer`, `SpecNextChunk`, `Filter::next_chunk_dropless`, `FilterMap::next_chunk`)
  - **Zero `assume(...)`, zero `assume_correct`, zero `#[verifast::trusted]`, zero `__VeriFast_wrapper`, zero `ignore_ref_creation`, zero bodyless lemmas in `verified/**/*.rs`**: VeriFast runs **without `-allow_assume`, without `-allow_dead_code`, and without `-allow_ignore_ref_creation`**
  - **Zero VeriFast built-in stdlib patches:** VeriFast `26.10` `bin/rust/{prelude.rsspec,prelude_core.rsspec,aliasing.rsspec,rust_belt/*,std/lib.rsspec}` remain 100% unmodified (0 lines patched); crate-local external specs live in `verified/std_extra.rsspec` (582 lines)
  - **Zero custom `refinement-checker` inliners or ignored clauses:** `02-refinement-checker-upstream-fixes.patch` (+53/-7 lines) consists of changes that are also in upstream VeriFast PRs (`#1048`, `#1062`, `#1063`, `#1076`, `#1083`, `#1087`), including strict `TypeOutlives` checking and tuple reflexivity in `values_equal`, plus two that are not proposed upstream yet (decoding `Alias` types such as `<I as Iterator>::Item`, and binding `Self` for trait methods), and a 1-line soundness hardening in `main.ml` so modified closures inside `#![feature(specialization)]` impls are always refinement-checked
  - **Byte-identical `original/iter/adapters/*.rs` copies** (all 13 files, `diff` = 0 against `library/core/src/iter/adapters/`), checked mechanically by `verify.sh` and `refinement-checker` under **both `-C debug-assertions=on` and `-C debug-assertions=off`**
  - **33/33 automated negative soundness and anti-tampering mutants** in [`../adapters-negative/`](../adapters-negative/) wired into `verifast-proofs/check-verifast-proofs-negative.sh`
  - **Zero regressions** on `verifast-proofs/alloc/raw_vec/mod.rs` (1,690 statements + dual `refinement-checker`), `verifast-proofs/alloc/collections/linked_list.rs` (1,543 statements + `refinement-checker`), and `tests/rust/purely_unsafe/arrays.rs` (112 statements)

---

## 1. Challenge 16 Target Coverage (25 / 25 Live Targets + 6 Inner Closures / Drop Guards / Helpers)

Every live target listed in `doc/src/challenges/0016-iter.md` is verified and checked (`31/31`) in `verifast -verbose 1` output by `verify.sh` (`2,462` statements verified under `debug-assertions=on`, `2,411` under `debug-assertions=off`, zero errors, zero dead code).

> **Note on removed upstream targets (`verify-rust-std#687`):** `Cloned::next_unchecked` and `Map::next_unchecked` were removed upstream from `library/core/src/iter/adapters/{cloned,map}.rs` prior to this repository snapshot. All 25 remaining live targets (8 Part 1 + 17 Part 2) are present and verified.

### Part 1: Unsafe Trait Methods (8 / 8 Live Targets)

All 8 live unsafe random-access contracts enforce the strictly linear `TrustedRandomAccessNoCoerce` (`tra_active` + single-use `tra_slot`) discipline:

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
| 21 | `zip.rs` | `<Zip<A, B> as ZipImpl<A, B>>::fold` | `Zip::new` |
| 22 | `zip.rs` | `<Zip<A, B> as ZipImpl<A, B>>::next` | `<Zip<A, B> as Iterator>::next` |
| 23 | `zip.rs` | `<Zip<A, B> as ZipImpl<A, B>>::nth` | `Zip::super_nth` |
| 24 | `zip.rs` | `<Zip<A, B> as ZipImpl<A, B>>::next_back` | `DoubleEndedIterator::next_back` linear tail-trimming contract (`#137255`) |
| 25 | `zip.rs` | `<Zip<A, B> as SpecFold>::spec_fold` | Unbounded `TrustedLen` remaining count, held in linear `trusted_len_owned` tokens (`> usize::MAX` supported) |

---

## 2. Stdlib Soundness Findings

1. **`rust-lang/rust#153803` (`Filter::next_chunk_dropless` and `FilterMap::next_chunk` with `N == 0`):** Both functions index `array.get_unchecked_mut(0)` before checking `initialized == N`, which is out-of-bounds UB if `N == 0`. Our specifications require `0 < N`, and negative mutant `M14_filter_next_chunk_n_zero_bug153803` demonstrates that VeriFast immediately rejects relaxing `0 < N` to `0 <= N`.
2. **`rust-lang/rust#153803`, second case (`EvilIter`, custom `Iterator::try_for_each`):** Both `Filter::next_chunk_dropless` and `FilterMap::next_chunk` rely on `Iterator::try_for_each` halting once the closure returns `ControlFlow::Break(())`. Because `Iterator` is a safe trait, a hostile `try_for_each` override can trigger out-of-bounds writes. This assumption is isolated explicitly in `Iterator::try_for_each` in `verified/std_extra.rsspec`.
3. **`rust-lang/rust#137255` (`ZipImpl::next_back` tail trimming):** Our strictly linear `tra_active` + `tra_slots` model tracks tail slots `[len..sz_a)` and `[len..sz_b)` and requires `DoubleEndedIterator::next_back` to consume `tra_slot(sz - 1)`, mechanically preventing double tail-trimming or double unchecked reads (verified by mutants `M10` and `M11`).
4. **Private `Zip::spec_fold` (`!is_tra`):** `Zip::spec_fold` calls `self.a.next()`, which is sound only because module-private `trait SpecFold` is never reached for TRA-mode `Zip`s (`Zip::fold` routes TRA `Zip`s to `ZipImpl::fold`).

---

## 3. Negative Soundness and Anti-Tampering Test Suite (31 / 31 Rejected)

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
| `M08_take_spec_fold_oob` | VeriFast | `Take::spec_fold` accesses `__iterator_get_unchecked(i + 1)` | Rejected (bounds check) |
| `M09_zip_get_unchecked_oob` | VeriFast | `ZipImpl::get_unchecked` accesses `self.a` at `idx + 1` | Rejected (bounds check) |
| `M10_zip_next_double_slot` | VeriFast | `ZipImpl::next` omits `self.index += 1` (double TRA slot) | Rejected (missing linear `tra_slots`) |
| `M11_zip_next_back_double_tail` | VeriFast | `ZipImpl::next_back` omits `self.len -= 1` (double tail slot) | Rejected (bounds/slot check) |
| `M12_zip_spec_fold_unwrap_none` | VeriFast | `Zip::spec_fold` calls `Option::None.unwrap_unchecked()` | Rejected (invalid unwrap) |
| `M13_copied_spec_next_chunk_oob` | VeriFast | `Copied::spec_next_chunk` copies `N + 1` elements | Rejected (overflow/OOB) |
| `M14_filter_next_chunk_n_zero_bug153803` | VeriFast | Relax `0 < N` to `0 <= N` on `Filter::next_chunk_dropless` | Rejected (`0 < int_of_const(N)`) |
| `M15_filter_map_guard_drop_uninit` | VeriFast | `Guard::drop` drops `..self.initialized + 1` (uninit slot) | Rejected (overflow/uninit) |
| `M16_array_chunks_next_back_rem_oob` | VeriFast | `ArrayChunks::next_back_remainder` uses `rem = iter_len % N + 1` | Rejected (`is_err` fails) |
| `M17_array_chunks_fold_closure_oob` | VeriFast | `ArrayChunks::fold::{closure#0}` accesses `i + local + 1` | Rejected (bounds check) |
| `M18_map_windows_as_array_ref_oob` | VeriFast | `Buffer::as_array_ref` reads `self.start + 1` | Rejected (pointer bounds) |
| `M19_map_windows_push_copy_oob` | VeriFast | `Buffer::push` copies from `self.start + 2` | Rejected (pointer bounds) |
| `M20_map_windows_drop_uninit_slice` | VeriFast | `Buffer::drop` passes `cast_slice(N + 1)` to `drop_in_place` | Rejected (missing `array_at_lft`) |
| `M21_shared_borrow_keeps_iter_value` | VeriFast | `ArrayChunks` assumes the iterator keeps its value across a shared borrow | Rejected (value unknown after `borrow_end`) |
| `M22_len_is_function_of_iter_value` | VeriFast | `ArrayChunks` assumes `len()` equals `iter_size_hint` of the value | Rejected (`len` result unconstrained) |
| `M23_spec_fold_needs_trusted_len_bound` | VeriFast | `Zip::spec_fold` precondition drops `[_]trusted_len::<A>()` | Rejected (`zip_hint_tl` needs both witnesses) |
| `M24_spec_fold_count_off_by_one` | VeriFast | `Zip::spec_fold` loop invariant lets the tokens cover one iteration fewer than remain | Rejected (`next_counted` needs `1 <= n`) |
| `M25_take_spec_fold_needs_tra_bound` | VeriFast | `Take::spec_fold` (`I: TrustedRandomAccess`) without the `[_]trusted_random_access::<I>()` precondition | Rejected (`open_tra_own` needs the bound) |
| `R01_step_by_body_tamper` | `refinement-checker` | Tamper `StepBy::original_step` to add `2` instead of `1` | Rejected (MIR mismatch) |
| `R02_closure_body_tamper` | `refinement-checker` | Tamper `ArrayChunks::SpecFold::fold::{closure#0}` `i + local` to `i` | Rejected (MIR mismatch) |
| `R03_drop_impl_tamper` | `refinement-checker` | Tamper `Buffer::drop` `cast_slice(N)` to `cast_slice(0)` | Rejected (const mismatch) |
| `R04_type_outlives_clause_tamper` | `refinement-checker` | Add spurious `where I: 'static` bound on `MapWindows::new` | Rejected (clause mismatch) |
| `R05_const_generic_branch_tamper` | `refinement-checker` | Tamper `Buffer::push` `self.start == N` to `self.start == 0` | Rejected (MIR mismatch) |
| `R06_debug_assert_msg_tamper` | `refinement-checker` | Tamper `debug_assert!` message in `Buffer::as_array_ref` | Rejected (const mismatch) |

---

## 4. Reproducing Locally or in CI

Both positive verification and negative verification run via the repository's official scripts:

```bash
bash verifast-proofs/check-verifast-proofs.sh
bash verifast-proofs/check-verifast-proofs-negative.sh
```

Or run Challenge 16 standalone (automatically builds and caches the patched VeriFast `26.10` binaries from `verifast-patches/`):

```bash
bash verifast-proofs/core/iter/adapters/verify.sh
bash verifast-proofs/core/iter/adapters-negative/verify.sh
```
