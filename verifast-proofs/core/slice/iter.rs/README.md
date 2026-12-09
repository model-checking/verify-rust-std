# Challenge 18: Formal Verification of `core::slice::iter` with VeriFast

- **Challenge:** [Challenge 18 — Verify the safety of `slice` iter functions](../../../../doc/src/challenges/0018-slice-iter.md) (Tracking issue [#282](https://github.com/model-checking/verify-rust-std/issues/282))
- **Tool:** VeriFast (separation logic + RustBelt semantic typing) + `refinement-checker`
- **Verification Guarantees:**
  - **Unbounded slice lengths** (all `0 <= len <= usize::MAX` / `len * size_of::<T>() <= isize::MAX`, no loop unrolling or length caps)
  - **Fully generic `T` (including ZSTs `size_of::<T>() == 0`)** — zero monomorphization
  - **Arbitrary const generic `const N: usize`** (`ArrayWindows<'a, T, N>`)
  - **Zero `assume(...)`, zero `assume_correct`, zero `__VeriFast_wrapper`** — VeriFast runs **without `-allow_assume`**
  - **Full unmodified RustBelt safe-abstraction prototype checking** on every safe function (`pub`, `pub(super)`, private, and trait impls)
  - **Byte-identical `original/` copies** of `library/core/src/slice/iter.rs` and `library/core/src/slice/iter/macros.rs`, checked mechanically by `verify.sh` and `refinement-checker` under **both `-C debug-assertions=on` and `-C debug-assertions=off`**
  - **20/20 automated negative soundness & anti-tampering mutants** in [`../iter.rs-negative/`](../iter.rs-negative/)

---

## 1. Challenge 18 Target Coverage (94 / 94 Targets + 6 Supporting Functions = 100 Verified)

Every target listed in `doc/src/challenges/0018-slice-iter.md` is verified and explicitly checked in `verifast -verbose 1` output by `verify.sh`.

> **Note on `ArrayChunks` and `ArrayChunksMut`:** Upstream Rust removed `ArrayChunks` and `ArrayChunksMut` from `library/core/src/slice/iter.rs` prior to this repository's snapshot; `ArrayWindows` is present and fully verified (including arbitrary `const N: usize`, `__iterator_get_unchecked`, `next`, `nth`, `next_back`, `nth_back`).

### Part 1 — `library/core/src/slice/iter/macros.rs` (50 Verified Functions)

- **`iterator!` for `Iter<'a, T>` (16 safe + 4 unsafe helpers = 20/20):**
  `make_slice`, `ExactSizeIterator::{len, is_empty}`, `Iterator::{next, size_hint, count, nth, advance_by, last, fold, for_each, position, rposition, __iterator_get_unchecked}`, `DoubleEndedIterator::{next_back, nth_back, advance_back_by}`, `next_back_unchecked`, `post_inc_start`, `pre_dec_end`.
- **`iterator!` for `IterMut<'a, T>` (16 safe + 4 unsafe helpers = 20/20):**
  `make_slice` *(see Section 2 soundness finding below)*, `ExactSizeIterator::{len, is_empty}`, `Iterator::{next, size_hint, count, nth, advance_by, last, fold, for_each, position, rposition, __iterator_get_unchecked}`, `DoubleEndedIterator::{next_back, nth_back, advance_back_by}`, `next_back_unchecked`, `post_inc_start`, `pre_dec_end`.
- **`forward_iterator!` (8/8) + generic `GenericSplitN<I>` (2/2):**
  `SplitN::{next, size_hint}`, `RSplitN::{next, size_hint}`, `SplitNMut::{next, size_hint}`, `RSplitNMut::{next, size_hint}`, plus `GenericSplitN::{next, size_hint}` verified generically for all `I: SplitIter<Item = T>` with full RustBelt `.own`/`.share`/`_drop`/`_own_mono`/`_send`/`_share_mono`/`_share_full`/`_sync`/`init_ref_*` lemmas for `Split`, `SplitMut`, `RSplit`, `RSplitMut`, `GenericSplitN`, `SplitN`, `RSplitN`, `SplitNMut`, and `RSplitNMut`.

### Part 2A — Unsafe Function Safety Contracts (`library/core/src/slice/iter.rs`, 10/10)

All 10 existing `__iterator_get_unchecked` implementations have formal VeriFast safety preconditions matching `idx < self.len()` and are verified:
`Windows`, `Chunks`, `ChunksMut`, `ChunksExact`, `ChunksExactMut`, `ArrayWindows`, `RChunks`, `RChunksMut`, `RChunksExact`, `RChunksExactMut`.

### Part 2B — Safe Abstractions Containing `unsafe` (`library/core/src/slice/iter.rs`, 34/34)

| Type | Verified Safe Functions |
|---|---|
| `Iter<'a, T>` | `new` (+ supporting `[T]::iter`) |
| `IterMut<'a, T>` | `new`, `into_slice`, `as_mut_slice` |
| `Split<'a, T, P>` | `next`, `next_back` (+ supporting `SplitIter::finish`) |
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

## 2. Genuine Stdlib Soundness Finding: `IterMut::make_slice`

In `library/core/src/slice/iter/macros.rs`, the `iterator!` macro generates the private helper:
```rust
fn make_slice(&self) -> &'a [T] {
    unsafe { from_raw_parts(self.ptr.as_ptr(), len!(self)) }
}
```
For `Iter<'a, T>`, returning `&'a [T]` from `&self` is sound because `Iter<'a, T>` owns an immutable shared slice of lifetime `'a`.
For `IterMut<'a, T>`, however, the signature `fn make_slice(&self) -> &'a [T]` is **not individually a sound safe abstraction**: its return lifetime `'a` is detached from `&self`'s borrow lifetime `'_`, so if called as a safe function within `core::slice::iter`, a caller could obtain `s: &'a [T] = it.make_slice()`, drop the borrow of `it`, and then call `it.next()` to obtain `&'a mut T` aliasing `s` — immediate mutable-aliasing UB!

In `core::slice::iter`, `IterMut::make_slice` is only sound because it is private (`Restricted` visibility) and its only callers (`IterMut::as_slice(&self) -> &[T]` and `IterMut::Debug::fmt`) immediately shorten the returned lifetime `&'a [T]` to the borrow lifetime of `&self`.

Accordingly, in `verified/slice/iter/macros.rs`:
1. `Iter::make_slice` remains a **safe** function verified against VeriFast's full unmodified RustBelt safe-abstraction prototype check.
2. Private `IterMut::make_slice` is marked `unsafe fn make_slice(&self) -> &'a [T]` (explicitly permitted for private functions by upstream `refinement_checker.ml`), verified with its exact sound precondition tying the returned `<[T]>.share(k, t, result)` to the borrow lifetime `k` of `&self` (never `'a`).
3. Mutant `M04_iter_mut_make_slice_unsound_safe` empirically confirms that removing `unsafe` from `IterMut::make_slice` causes VeriFast to immediately reject it.

---

## 3. Complete, Transparent Audit of Tool Patches (`verifast-patches/`)

All proofs verify against VeriFast `26.10` (pinned upstream commit `f76012fb518703b1d98e243ac4f487f16877cfcb`) with 3 separated, auditable patch files built automatically by `verifast-patches/build.sh`.

### 3.1 `01-verifast-frontend-and-core.patch` (VeriFast Frontend & Core)

Split cleanly between **existing upstream `verifast/verifast` open PRs** and **minimal Challenge 18 additions**:

1. **Upstream `verifast/verifast` open PRs (`#1048`, `#1057`, `#1061`, `#1063`, `#1074`):**
   - Const generic parameters `[T; N]` and `int_of_const(typeid(N))` (`sizeof_array`/`alignof_array`, `const_param_value_types`, `StaticArrayType` with `Param`, `match_gen_args` on `Const`).
   - `AggregateKind::RawPtr` with pointee type (`vf_mir.capnp`, `vf_mir_exporter`), `*const/*mut [T]` raw slice pointer interpretation, `BinOp::{AddUnchecked, SubUnchecked, MulUnchecked, ShlUnchecked, ShrUnchecked}` and Rust shift semantics.
   - Macro-expansion annotation cloning in `vf_mir_exporter` (`body.span.from_expansion()`), predicate constructor type-argument inference, tuple pure handling (`std_tuple_`).
2. **Minimal Challenge 18 additions (each audited for soundness):**
   - **Verified η-forwarding closure recognizer (`vf_mir_translator.ml`):** Inspects the actual MIR body of `DefKind.Closure` items and *strictly* accepts only closures whose entire MIR body reads a single captured `&mut P` field (`(*_1).0`), optionally reborrows it and the arguments `_2.._k`, tuples the exact arguments in order, and calls `FnMut::call_mut` returning `_0` directly. Any other closure is still rejected (tested by negative mutant `M14_split_next_non_eta_closure_rejected`). By Rust's blanket `impl<A, F: ?Sized + FnMut<A>> FnMut<A> for &mut F`, such a closure is representation- and semantics-identical to `&mut P`. This allows `Split::next` and `Split::next_back` to remain 100% token-for-token identical to `original/slice/iter.rs`.
   - **Scoped `let_lft` ghost statement (`rust_parser.ml` + 7 lines in `verifast.ml:verify_cont`):** Allows `//@ let_lft 'k = k;` as a ghost statement without forcing `vf_mir_exporter` to emit a trailing `VeriFast_ghost_command();` after tail expressions. Purely ghost-level; zero runtime or soundness impact.
   - **Safe trait required methods under `-skip_specless_fns` + elided lifetimes + alias-type `own`/`share`/`full_borrow_content` (`vf_mir_translator.ml`):** Fixes an upstream bug where `translate_trait_required_fn` forbids explicit contracts on safe required trait methods while `translate_trait` dropped all `contract = []` methods under `-skip_specless_fns` (hiding `Iterator::next` and `SplitIter::finish`). Also fixes duplicate `'_` vs `'__NNNN` elided lifetime params and implements `own`/`share`/`full_borrow_content` on `ProjectionType` identically to `Param` types, plus resolving projection-constrained impl type params (`I: SplitIter<Item = T>`) in `compute_trait_impl_fn_specialisations` (replacing an unhandled `Not_found` crash).
   - **Standard pointer/slice intrinsic translations (`vf_mir_translator.ml`):** `as_mut_ptr`, `addr`, `cast_array`, `is_empty`, `empty_array_ref`/`empty_array_mut_ref` for `&[]`/`&mut []`, `NonNull` equality & raw-ptr-to-`NonNull` transmute (`transmute_ptr_to_nonnull` requires `p != 0`), and `SliceTypeExpr` in `parse_impl_rest` / `generic_arg_of_type_expr`.
   - **Projection type unification (`verifast1.ml`):** Reduces `ProjectionType` via registered `#register_type_projection_equality` equalities during `unify_strict`/`unify_relaxed` and lazily creates uninterpreted `trait::Item_typeid` symbols.
   - **Unmodified safety enforcement:** VeriFast's safe-abstraction prototype check is **completely unmodified** (`pub`, `pub(super)`, private, and trait impls are all checked).

### 3.2 `02-refinement-checker.patch` (`refinement-checker`)

Isolated in its own patch file for maximum auditability:

1. **From upstream PRs:** `TyConstTerm`, `ConstArgHasType` ignored clause count check, `RawPtr` rvalue check, `AddUnchecked..ShrUnchecked` stringification, and `Alias` type structural equality (replaces `failwith "TODO: Alias"`).
2. **Closure parent generic parameter collection (`refinement_checker.ml`):** Upstream `refinement-checker` crashed with `Failure("No such type parameter: T")` whenever any generic function containing a closure had a `//@` ghost comment (because MIR closure bodies inherit `impl_block_generics` and `hir_generics` from their enclosing function). Prepending the enclosing function's generics fixes the crash and **strengthens** verification by checking the entire closure MIR body (empirically verified by mutant `R05_closure_body_tamper`).
3. **Private crate-local `macro_rules!` expansion checking (`main.ml`):** Because Rust's `macro_rules!` does not expand `$name` metavariables inside `//@` ghost comments, `verified/slice/iter/macros.rs` specializes the private `iterator!` (2 arms) and `forward_iterator!` (4 arms) macros by iterator type. `main.ml` skips raw text comparison *only* for private crate-local `macro_rules!` definitions (explicitly rejecting `#[macro_export]`, verified by mutant `R04_macro_export_rejected`) and adds `check_trait_impls_and_adts ()` which verifies:
   - Exact equality of the set of all non-closure MIR body `def_path`s,
   - Full MIR body refinement of every expanded method via `check_bodies ()` (verified by `R01`, `R02`),
   - Full alpha-equivalent equality of all `trait_impl`s (trait, self type, `is_unsafe`, `is_negative`, generics, `gen_args`, `where` clauses, item list — verified by `R03`),
   - Full alpha-equivalent equality of all `adt_def`s (variants, fields, field types, visibilities, `is_repr_c`, `implements_drop`, variances, `where` clauses).
4. **`Option::map_or` + exact `core` `FnDef` constructors + `ExactSizeIterator::len` inlining (`refinement_checker.ml`):**
   - `Option::map_or` mirrors upstream's existing `Option::map` and `Option::unwrap_or_else` entries in `fns_to_be_inlined`, matching `library/core/src/option.rs` statement-for-statement (verified by `R06_map_or_body_tamper`).
   - Enum-variant `FnDef` in `call_once--VeriFast` matches *only* exact canonical paths `Result::Err`, `Result::Ok`, and `Option::Some` (for `NonZero::new(n - advance).map_or(Ok(()), Err)` in `advance_by`/`advance_back_by`).
   - `ExactSizeIterator::len` inlines the actual `rustc`-compiled MIR body of `ExactSizeIterator::len` from `original/lib.rs` (8 lines, identical mechanism to upstream's `__VeriFast_wrapper` inlining) so `ChunksMut`/`ChunksExactMut`/`RChunksMut`/`RChunksExactMut::nth_back` can inline `self.len()` into `self.size_hint()`.

### 3.3 `03-rust-stdlib-specs.patch` (`bin/rust/*.rsspec`)

Standard Rust library function contracts (`usize::{checked_mul, div_ceil, unchecked_sub, unchecked_add}`, `NonNull::{add, sub, offset_from_unsigned, cast}`, `ptr::{replace, swap, swap_nonoverlapping, slice_from_raw_parts}`, `*mut [T]::split_at_mut`/`get_unchecked_mut`, slice `get_unchecked`/`split_at_unchecked`/`first_chunk`), `Array_own`/`Array_share`/`Array_full_borrow_content` (from upstream const-generics PR), `open/close_tuple_{1,2,3}_own`, and the 4 textbook `core::marker` `Send`/`Sync` laws for `&[T]` and `&mut [T]` + `upcast_usize_refl` + `is_subtype_of_layout` (which eliminate all 39 `assume(...)` calls and allow VeriFast to run **without `-allow_assume`**).

---

## 4. Negative Soundness & Anti-Tampering Test Suite (20 / 20 Rejected)

Run via `bash ../iter.rs-negative/verify.sh`. Every mutant is automatically applied to a fresh copy of `verified/` and confirmed rejected:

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
| `M14_split_next_non_eta_closure_rejected` | VeriFast | `Split::next` uses non-η closure `\|x\| !(self.pred)(x)` | Rejected (unsupported closure) |
| `R01_macro_iter_body_tamper` | `refinement-checker` | Tamper `Iter::count` inside `iterator!` macro to return `0` | Rejected (MIR mismatch) |
| `R02_macro_fwd_body_tamper` | `refinement-checker` | Tamper `SplitNMut::next` inside `forward_iterator!` to return `None` | Rejected (MIR mismatch) |
| `R03_macro_trait_impl_tamper` | `refinement-checker` | Add `T: Copy` bound to `TrustedLen` inside `iterator!` | Rejected (clause count mismatch) |
| `R04_macro_export_rejected` | `refinement-checker` | Add `#[macro_export]` before `macro_rules! forward_iterator!` | Rejected (refused to skip) |
| `R05_closure_body_tamper` | `refinement-checker` | Tamper `Split::next` closure `\|x\| (self.pred)(x)` to `\|x\| !(self.pred)(x)` | Rejected (closure MIR check) |
| `R06_map_or_body_tamper` | `refinement-checker` | Tamper `GenericSplitN::size_hint` `None => default` to `None => 0` | Rejected (MIR mismatch) |

---

## 5. Reproducing Locally or in CI

```bash
# 1. Build patched VeriFast 26.10 from pinned commit f76012f + 3 auditable patches
bash verifast-proofs/core/slice/iter.rs/verifast-patches/build.sh "$HOME/.verifast/toolchains/verifast-26.10-ch18"

export PATH="$HOME/.verifast/toolchains/verifast-26.10-ch18/bin:$PATH"
export LD_LIBRARY_PATH="$HOME/.verifast/toolchains/verifast-26.10-ch18/bin${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"

# 2. Run full verification (debug-assertions=on AND off, 94/94 target check, zero assume, refinement-checker)
bash verifast-proofs/core/slice/iter.rs/verify.sh

# 3. Run all 20 negative soundness & anti-tampering mutants
bash verifast-proofs/core/slice/iter.rs-negative/verify.sh
```
