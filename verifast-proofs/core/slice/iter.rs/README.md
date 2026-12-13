# Challenge 18: Formal Verification of `core::slice::iter` with VeriFast

- **Challenge:** [Challenge 18: Verify the safety of `slice` iter functions](../../../../doc/src/challenges/0018-slice-iter.md) (Tracking issue [#282](https://github.com/model-checking/verify-rust-std/issues/282))
- **Tool:** VeriFast `26.10` (separation logic + RustBelt semantic typing) + `refinement-checker`
- **Trusted Base Audit:** See [`TRUSTED-BASE.md`](./TRUSTED-BASE.md) for a 1-to-1 audit of every patch hunk, every external contract, and every bodyless lemma.
- **Verification Guarantees:**
  - **Unbounded slice lengths** (all `0 <= len <= usize::MAX` and `len * size_of::<T>() <= isize::MAX`, no loop unrolling or length bounds)
  - **Fully generic `T` (including ZSTs `size_of::<T>() == 0`)**: zero monomorphization
  - **Arbitrary const generic `const N: usize`** (`ArrayWindows<'a, T, N>`)
  - **Zero `assume(...)`, zero `assume_correct`, zero `#[verifast::trusted]`, zero `__VeriFast_wrapper`, zero `ignore_ref_creation`**: VeriFast runs **without `-allow_assume`, without `-allow_dead_code`, and without `-allow_ignore_ref_creation`** (full Tree Borrows reference-creation checking enabled)
  - **Zero VeriFast built-in stdlib patches:** VeriFast `26.10` `bin/rust/{prelude.rsspec,prelude_core.rsspec,std/lib.rsspec}` remain 100% unmodified (0 lines patched); crate-local external specs live in `verified/std_extra.rsspec`
  - **Zero custom `refinement-checker` inliners:** all 5 `Option::map_or` sites and all 4 `ExactSizeIterator::len` sites are verified verbatim
  - **Byte-identical `original/` copies** of `library/core/src/slice/iter.rs` and `library/core/src/slice/iter/macros.rs`, checked mechanically by `verify.sh` and `refinement-checker` under **both `-C debug-assertions=on` and `-C debug-assertions=off`**
  - **27/27 automated negative soundness and anti-tampering mutants** in [`../iter.rs-negative/`](../iter.rs-negative/) wired into `verifast-proofs/check-verifast-proofs-negative.sh`
  - **Zero regressions** on all existing `verifast-proofs/alloc/` proofs (`linked_list.rs`, `linked_list.rs-negative`, `raw_vec/mod.rs`)

---

## 1. Challenge 18 Target Coverage (94 / 94 Targets + `Iter::as_slice` + `IterMut::as_slice` + Supporting Functions)

Every target listed in `doc/src/challenges/0018-slice-iter.md`, plus both public `Iter::as_slice` and `IterMut::as_slice` wrappers, is verified and explicitly checked (`96/96`) in `verifast -verbose 1` output by `verify.sh` (`5584` statements verified, zero errors, zero inconsistency warnings).

> **Note on `ArrayChunks` and `ArrayChunksMut`:** Upstream Rust removed `ArrayChunks` and `ArrayChunksMut` from `library/core/src/slice/iter.rs` prior to this repository's snapshot. `ArrayWindows` is present and fully verified (arbitrary `const N: usize`, `__iterator_get_unchecked`, `next`, `nth`, `next_back`, `nth_back`).

### Part 1: `library/core/src/slice/iter/macros.rs` (50 Verified Functions)

- **`iterator!` for `Iter<'a, T>` (16 safe + 4 unsafe helpers = 20/20):**
  `make_slice`, `ExactSizeIterator::{len, is_empty}`, `Iterator::{next, size_hint, count, nth, advance_by, last, fold, for_each, position, rposition, __iterator_get_unchecked}`, `DoubleEndedIterator::{next_back, nth_back, advance_back_by}`, `next_back_unchecked`, `post_inc_start`, `pre_dec_end`.
- **`iterator!` for `IterMut<'a, T>` (16 safe + 4 unsafe helpers = 20/20):**
  `make_slice` *(see Section 2 soundness finding below)*, `ExactSizeIterator::{len, is_empty}`, `Iterator::{next, size_hint, count, nth, advance_by, last, fold, for_each, position, rposition, __iterator_get_unchecked}`, `DoubleEndedIterator::{next_back, nth_back, advance_back_by}`, `next_back_unchecked`, `post_inc_start`, `pre_dec_end`.
- **`forward_iterator!` (8/8) + generic `GenericSplitN<I>` (2/2):**
  `SplitN::{next, size_hint}`, `RSplitN::{next, size_hint}`, `SplitNMut::{next, size_hint}`, `RSplitNMut::{next, size_hint}`, plus `GenericSplitN::{next, size_hint}` (including its `|upper| cmp::min(self.count, upper)` closure body) verified generically for all `I: SplitIter<Item = T>` with full RustBelt `.own`/`.share`/`_drop`/`_own_mono`/`_send`/`_share_mono`/`_share_full`/`_sync`/`init_ref_*` lemmas.

### Part 2A: Unsafe Function Safety Contracts (`library/core/src/slice/iter.rs`, 10/10)

All 10 `__iterator_get_unchecked` implementations have formal VeriFast safety preconditions matching `idx < self.len()` and are verified:
`Windows`, `Chunks`, `ChunksMut`, `ChunksExact`, `ChunksExactMut`, `ArrayWindows`, `RChunks`, `RChunksMut`, `RChunksExact`, `RChunksExactMut`.

### Part 2B: Safe Abstractions Containing `unsafe` (`library/core/src/slice/iter.rs`, 34/34)

| Type | Verified Safe Functions |
|---|---|
| `Iter<'a, T>` | `new`, `as_slice` (+ supporting `[T]::iter`) |
| `IterMut<'a, T>` | `new`, `into_slice`, `as_slice`, `as_mut_slice` |
| `Split<'a, T, P>` | `next`, `next_back` (+ both `\|x\| (self.pred)(x)` closures and `SplitIter::finish`) |
| `Chunks<'a, T>` | `next_back` |
| `ChunksMut<'a, T>` | `next`, `nth`, `next_back`, `nth_back` (+ supporting `size_hint`) |
| `ChunksExact<'a, T>` | `new` |
| `ChunksExactMut<'a, T>` | `new`, `next`, `nth`, `next_back`, `nth_back` (+ supporting `size_hint`) |
| `ArrayWindows<'a, T, N>` | `next`, `nth`, `next_back`, `nth_back` |
| `RChunks<'a, T>` | `next`, `next_back` |
| `RChunksMut<'a, T>` | `next`, `nth`, `last`, `next_back`, `nth_back` (+ supporting `size_hint`) |
| `RChunksExact<'a, T>` | `new` |
| `RChunksExactMut<'a, T>` | `new`, `next`, `nth`, `next_back`, `nth_back` (+ supporting `size_hint`) |

---

## 2. Stdlib Soundness Finding: `IterMut::make_slice`

In `library/core/src/slice/iter/macros.rs`, the `iterator!` macro generates the private helper:
```rust
fn make_slice(&self) -> &'a [T] {
    unsafe { from_raw_parts(self.ptr.as_ptr(), len!(self)) }
}
```
For `Iter<'a, T>`, returning `&'a [T]` from `&self` is sound because `Iter<'a, T>` owns an immutable shared slice of lifetime `'a`.
For `IterMut<'a, T>`, the signature `fn make_slice(&self) -> &'a [T]` is not individually a sound safe abstraction: its return lifetime `'a` is detached from `&self`'s borrow lifetime `'_`, so a safe caller within `core::slice::iter` could obtain `s: &'a [T] = it.make_slice()`, drop the borrow of `it`, and call `it.next()` to obtain `&'a mut T` aliasing `s` (mutable-aliasing UB).

In `core::slice::iter`, `IterMut::make_slice` is sound only because it is private (`Restricted` visibility) and its callers (`IterMut::as_slice(&self) -> &[T]` and `IterMut::Debug::fmt`) immediately shorten the returned lifetime `&'a [T]` to `&self`'s borrow lifetime.

Accordingly, in `verified/slice/iter/macros.rs` and `verified/slice/iter.rs`:
1. `Iter::make_slice` and `pub fn Iter::as_slice(&self) -> &'a [T]` remain **safe** functions verified against VeriFast's full unmodified RustBelt safe-abstraction prototype check.
2. Private `IterMut::make_slice` is marked `unsafe fn make_slice(&self) -> &'a [T]` (explicitly permitted for private functions by upstream `refinement_checker.ml`), verified with its exact sound precondition tying the returned `<[T]>.share(k, t, result)` to `&self`'s borrow lifetime `k`.
3. `IterMut_share` is strengthened (via `IterMut_share_full` using `full_borrow_unnest_m` + `array_fbc_share_full_m`) to expose `[_]array_share::<T>(k, t, s.ptr.as_ptr(), len)` for `&self`'s borrow lifetime `k`, and `pub fn IterMut::as_slice(&self) -> &[T]` is formally verified as a sound safe abstraction discharging every precondition of `unsafe { self.make_slice() }`.
4. Mutants `M04_iter_mut_make_slice_unsound_safe` and `M15_iter_mut_as_slice_lifetime_escape` confirm that VeriFast rejects both removing `unsafe` from `IterMut::make_slice` and returning `&'a [T]` from `IterMut::as_slice`.

---

## 3. Negative Soundness and Anti-Tampering Test Suite (27 / 27 Rejected)

Run via `verifast-proofs/check-verifast-proofs-negative.sh` or `bash ../iter.rs-negative/verify.sh`:

| ID | Tool | Mutation Tested | Result |
|---|---|---|---|
| `M01_iter_next_off_by_one` | VeriFast | `Iter::next` advances `ptr.add(2)` instead of `ptr.add(1)` | Rejected (pointer bounds) |
| `M02_iter_get_unchecked_oob` | VeriFast | `Iter::__iterator_get_unchecked` dereferences `add(idx + 1)` | Rejected (OOB pointer) |
| `M03_iter_mut_aliasing_next` | VeriFast | `IterMut::next` does `ptr.add(0)` (aliasing `&mut T`) | Rejected (missing `full_borrow`) |
| `M04_iter_mut_make_slice_unsound_safe` | VeriFast | Remove `unsafe` from `IterMut::make_slice(&self) -> &'a [T]` | Rejected (prototype check) |
| `M05_iter_mut_fold_oob` | VeriFast | `IterMut::fold` reads `ptr.add(i + 1)` | Rejected (pointer bounds) |
| `M06_iter_mut_nth_wrong_bounds` | VeriFast | `IterMut::nth` changes `n >= len` to `n > len` | Rejected (`1 <= len - n`) |
| `M07_windows_get_unchecked_oob` | VeriFast | `Windows::__iterator_get_unchecked` uses `add(idx + 1)` | Rejected (OOB pointer) |
| `M08_chunks_next_back_oob` | VeriFast | `Chunks::next_back` splits at `v.len() + 1` | Rejected (overflow/OOB) |
| `M09_chunks_mut_next_no_min` | VeriFast | `ChunksMut::next` omits `cmp::min` | Rejected (slice bounds) |
| `M10_chunks_exact_new_oob` | VeriFast | `ChunksExact::new` splits at `fst_len + 1` | Rejected (overflow/OOB) |
| `M11_array_windows_next_oob` | VeriFast | `ArrayWindows::next` slices `&self.v[2..]` instead of `[1..]` | Rejected (`start <= end`) |
| `M12_rchunks_mut_last_oob` | VeriFast | `RChunksMut::last` ignores remainder (`end = chunk_size`) | Rejected (`end <= len`) |
| `M13_split_next_oob` | VeriFast | `Split::next` calls `get_unchecked(idx + 2..)` | Rejected (overflow/OOB) |
| `M14_split_next_closure_ub` | VeriFast | Inject null-pointer dereference UB inside `Split::next`'s closure | Rejected (null deref) |
| `M15_iter_mut_as_slice_lifetime_escape` | VeriFast | `IterMut::as_slice` returns `&'a [T]` instead of `&[T]` | Rejected (missing `'a` share) |
| `M16_chunks_mut_size_hint_wrong_len` | VeriFast | `ChunksMut::size_hint` returns `(1, Some(1))` on empty slice | Rejected (`size_hint_post` check) |
| `M17_generic_splitn_closure_null_deref_ub` | VeriFast | Inject null-pointer dereference UB inside `GenericSplitN::size_hint`'s closure | Rejected (null deref) |
| `M18_forged_empty_slice_validity` | VeriFast | Ghost lemma closes `<[T]>.share` for an empty slice at address 0 and asks for its validity facts (`ens false`) | Rejected (no `ref_valid` for a ghost-made pointer) |
| `M19_chunks_exact_new_validity_of_input_slice` | VeriFast | `ChunksExact::new` asks for the validity facts of its input slice, which no real call has returned | Rejected (cannot prove `ref_valid`) |
| `M20_iter_new_validity_before_from_ref` | VeriFast | `Iter::new` asks for the validity facts before the `NonNull::from_ref` call | Rejected (cannot prove `ref_valid`) |
| `M21_ghost_slice_len_bound` | VeriFast | Ghost lemma claims `l.len() <= usize::MAX` for a slice pointer parameter of a lemma | Rejected (`03-slice-metadata-bounds.patch` bounds only non-ghost values) |
| `R01_macro_iter_body_tamper` | `refinement-checker` | Tamper `Iter::count` inside `iterator!` macro to return `0` | Rejected (MIR mismatch) |
| `R02_macro_fwd_body_tamper` | `refinement-checker` | Tamper `SplitNMut::next` inside `forward_iterator!` to return `None` | Rejected (MIR mismatch) |
| `R03_macro_trait_impl_tamper` | `refinement-checker` | Add `T: Copy` bound to `TrustedLen` inside `iterator!` | Rejected (clause count mismatch) |
| `R04_macro_export_rejected` | `refinement-checker` | Add `#[macro_export]` before `macro_rules! forward_iterator!` | Rejected (refused to skip) |
| `R05_closure_body_tamper` | `refinement-checker` | Tamper `Split::next` closure `(self.pred)(x)` to `!(self.pred)(x)` | Rejected (closure MIR check) |
| `R06_map_or_body_tamper` | `refinement-checker` | Tamper `GenericSplitN::size_hint` `map_or` default `self.count` to `0` | Rejected (MIR mismatch) |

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
