# VeriFast Proof for `Vec::{extend_desugared, retain_mut, dedup_by, dedup_tail}` and `SpecExtendWith::spec_extend_with` (`default` & `TrivialClone`)

This directory contains a unified, unbounded, universally polymorphic VeriFast 26.10 proof against the real
`alloc::vec::Vec<T, A>` (backed by `alloc::raw_vec::RawVec<T, A>`) verifying all four polymorphic
user-callback / arbitrary-`Drop` loops in Challenge 23 over arbitrary generic `T`, arbitrary `Iterator` /
stateful `FnMut`, arbitrary `Drop`, and arbitrary `A: Allocator` on normal-return execution paths
(with `-ignore_unwind_paths`, matching upstream `alloc/collections/linked_list.rs` and `alloc/raw_vec/mod.rs`;
portable `retain_mut` path, excluding the `aarch64` `target_feature = "sve"` fast path):

- `Vec::extend_desugared<I: Iterator<Item = T>>` in `library/alloc/src/vec/mod.rs` (plus `Vec::{reserve, capacity, as_mut_ptr, set_len, len}`, where `Vec::reserve` and `RawVec::reserve` are verified ghost wrappers propagating capacity and element-prefix preservation with zero extra `assume`s from a single trusted `RawVecInner::reserve` spec)
- `SpecExtendWith::spec_extend_with` in `library/alloc/src/vec/spec_extend_with.rs` — both specializations verified directly:
  - `default fn SpecExtendWith::spec_extend_with<T: Clone, A: Allocator>` (`verified/spec_extend_with.rs`, plus `SetLenOnDrop::new` in `library/alloc/src/vec/set_len_on_drop.rs`, with `SetLenOnDrop::{increment_len, drop}` skipped in the unified crate and independently verified with zero `assume` in the standalone companion proof `set_len_on_drop_proof.rs` without `-allow_assume`), and
  - `impl<T: TrivialClone, A: Allocator> SpecExtendWith<T>::spec_extend_with` (`verified/spec_extend_with_trivial.rs`, staged as `$STAGE/verified_trivial/lib.rs`, `0` new `assume(...)`, verifying every copied byte across arbitrary element sizes via structural `nat` induction `ptr_add_assoc_nat`).
  - *(Note on `Vec::extend_with`: `Vec::extend_with` in `vec/mod.rs` is a 1-line trait delegator calling `self.spec_extend_with(n, value)`. VeriFast verifies both `SpecExtendWith::spec_extend_with` specializations directly and does not directly invoke the `Vec::extend_with` wrapper in the VeriFast crate; Kani verifies the `Vec::extend_with` entry point on `TrivialClone` types.)*
- `Vec::retain_mut<F: FnMut(&mut T) -> bool>` in `library/alloc/src/vec/mod.rs` (both loops + 3-way partition, proving `len1 <= len0`, exact pointer/capacity/allocation preservation, full survivor ownership, and public-API `safety_proof`)
- `Vec::dedup_by<F: FnMut(&mut T, &mut T) -> bool>` and `Vec::dedup_tail` in `library/alloc/src/vec/mod.rs` (both loops + 3-way gap-compaction partition, proving `len1 <= len0`, `len0 == 0 || len1 >= 1`, exact pointer/capacity/allocation preservation, full survivor ownership, and public-API `safety_proof`)

## Key Properties & Verification Checks

- `original/vec_mod.rs`, `original/spec_extend_with.rs`, and `original/set_len_on_drop.rs` are byte-identical to `library/alloc/src/vec/{mod.rs, spec_extend_with.rs, set_len_on_drop.rs}` (enforced by `diff` in `verify.sh`).
- `verified/raw_vec_mod.rs` is generated deterministically from the accepted Challenge 19 proof (`../../raw_vec/mod.rs/verified/raw_vec.rs`, PR `#422`) via `sync_raw_vec.py` (enforced by `python3 sync_raw_vec.py --check` in `verify.sh`):
  - replaces Ch. 19's two `assume(false)` placeholders for `verifast#610` with explicit subtype/upcast axioms (zero `assume(false)`),
  - adds a single trusted `RawVecInner::reserve` (`//@ assume_correct`) spec capturing both capacity growth (`len + additional <= capacity1`, which Ch. 19 proves in `RawVecInner::try_reserve` / `grow_amortized`, because VeriFast 26.10's preprocessor rejects specs on the nested `fn do_reserve_and_handle`) and `0..len * elem_layout.size()` byte-prefix preservation (because VeriFast 26.10's `Allocator::grow` spec returns uninitialized bytes), and proves `RawVec::reserve` (and `Vec::reserve`) on top of it with zero extra `assume`s,
  - strips 6 uncalled Ch. 19 function specs (`RawVec::{into_box, with_capacity_in, shrink_to_fit}`, `RawVecInner::{with_capacity_in, shrink_to_fit}`, `handle_error`) that remain independently verified in `verifast-proofs/alloc/raw_vec/mod.rs` and are skipped here under `-skip_specless_fns`.
- `set_len_on_drop_proof.rs` is a standalone companion proof verified by `verify.sh` **without `-allow_assume`** (`159` statements verified, strictly zero `assume` statements, including two safe-Rust non-vacuity client proofs `verifast_non_vacuity_client_set_len_on_drop` and `verifast_non_vacuity_client_set_len_on_drop_trait`). It independently proves `SetLenOnDrop<'a>` (`new_checked`, `increment_len_checked`, bound-preserving `increment_len_preserves_bound`, bounded `drop_writeback_preserves_fbc`, and exact `drop_writeback_exact` (`*s0.len |-> s0.local_len`, under a direct `*s0.len |-> _` premise) on the exact `&'a mut usize` struct) AND a full Rust `impl<'a> Drop for SetLenOnDropTrait<'a>` carrying the unified crate's exact bounded `SetLenOnDrop_fbc(s.len, bound)` ownership invariant (`0 <= bound <= usize::MAX`, `s.local_len <= bound`, `full_borrow('a, SetLenOnDrop_fbc(s.len, bound))` — storing `len: *mut usize` + invariant `PhantomData<fn(&'a ()) -> &'a ()>` because VeriFast 26.10's automatic Drop-glue check requires `<&'a mut usize>.own == full_borrow('a, usize_full_borrow_content)` on drop exit, which cannot be weakened from `SetLenOnDrop_fbc`). `verify.sh` parses and compares the complete scoped executable bodies (stripping comments/ghost blocks) of 7/8 production-derived methods against `library/alloc/src/vec/set_len_on_drop.rs` plus the 1 raw-pointer surrogate constructor `SetLenOnDropTrait::new`, and enforces zero `assume(`. In the unified `spec_extend_with` proof itself, `SetLenOnDrop::drop` (`verified/set_len_on_drop.rs:105-110`) and specless `SetLenOnDrop::increment_len` (`verified/set_len_on_drop.rs:83-85`) are skipped under `-skip_specless_fns` (due to VeriFast 26.10's `'_` drop limitation and `pub(super)` safety-proof behavior), so `spec_extend_with` relies on `SetLenOnDrop::drop` preserving `SetLenOnDrop_fbc` (`final_len <= len0 + n`) while the standalone companion independently verifies both bounded `impl<'a> Drop` writeback and exact writeback.
- `vec_get_unchecked_mut__VeriFast_wrapper` requires full initialized-prefix ownership (`array_at_lft` + `foreach(elems, own)`), an exclusive lifetime token `[q]lifetime_token(alloc_id.lft)`, and `index < len`, and hands out a scoped exclusive borrow `*result |-> nth(index, elems)` + `close_points_to_at_lft_token(1, alloc_id.lft, result, q)` restored after the callback.
- `forget_vec_guard__VeriFast_wrapper` requires caller-supplied ghost witnesses for `thread_token(t)`, a live `full_borrow(k, Vec_exact_fbc(...))`, and valid guard cursor ordering `0 <= write <= read <= orig_len` (no `req true`; the guard-to-borrow link is established at the two call sites).
- `verify.sh` stages `library/alloc/src/{raw_vec, vec}` together with version-substituted (`CURRENT_RUSTC_VERSION` -> `1.100.0`) support modules from `$VERIFAST_HOME/tests/rust/safe_abstraction/vec/original/`, compiles the no-op `safety` proc-macro stub with VeriFast's pinned `nightly-2026-09-25` toolchain, runs `verifast` on all five verification units (`0` errors each):
  1. Unified crate `$STAGE/verified/lib.rs` (`2,732` statements verified),
  2. `TrivialClone` specialization crate `$STAGE/verified_trivial/lib.rs` (`2,692` statements verified),
  3. Safe-Rust non-vacuity client crate `$STAGE/client/lib.rs` (`non_vacuity_client.rs` + `non_vacuity_client_spec_extend_with.rs`, `0` `assume`, starting from `Vec::new_in(alloc)` — `2,809` statements verified),
  4. Safe-Rust `TrivialClone` non-vacuity client crate `$STAGE/client_trivial/lib.rs` (`non_vacuity_client_trivial_spec_extend_with.rs`, `0` `assume`, starting from `Vec::new_in(alloc)` — `2,707` statements verified), and
  5. Standalone zero-`assume` companion `set_len_on_drop_proof.rs` (`159` statements verified, no `-allow_assume`, incl. 2 safe-Rust client proofs).
  It also checks scoped method-body sync (`8/8` methods: `7` production-derived + `1` surrogate constructor, `0 assume`), all three `refinement-checker` passes (`--ignore-directives`, `verified/lib.rs`, and `verified_trivial/lib.rs`), all three byte-exact upstream diffs, and `sync_raw_vec.py --check`.
- `update.sh` (registered in `verifast-proofs/patch-verifast-proofs.sh`) merges upstream `rust-lang/rust` subtree updates into `vec_mod.rs`, `spec_extend_with.rs`, `spec_extend_with_trivial.rs`, `set_len_on_drop.rs`, and `raw_vec_mod.rs`.
- `../mod.rs-negative/` runs 5 unmodified positive controls first (`verified_base`, `client`, `verified_trivial_base`, `client_trivial`, and `set_len_on_drop_proof.rs`), then runs **19 negative & non-vacuity tests**: 5 staged real-`alloc` UB mutations (`extend_desugared`, `default spec_extend_with`, `TrivialClone::spec_extend_with` copy deletion, `retain_mut`, `dedup_tail`), 2 non-overflowing companion `set_len_on_drop_proof.rs` mutations (`*self.len = usize::MAX;` against `SetLenOnDropTrait::drop`'s `<= bound` invariant + `wrapping_sub(1)` against `drop_writeback_exact`'s exact equality postcondition), and 12 mandatory non-vacuity mutants (`V1`–`V5c`) redefining key predicates (`Vec`, `Vec_own`, `RawVec`, `SetLenOnDrop_*`) and every verified target's precondition (`req`) to `false`, enforcing target-specific rejection diagnostics in `verifast` and clean `^ERROR: In function` mismatches (rejecting `Fatal error`) in `refinement-checker`.

## Local vs. Inherited Trust Boundary Notes

Across the 5 local proof files (`verified/{vec_mod.rs, spec_extend_with.rs, set_len_on_drop.rs, raw_vec_mod.rs}` and `set_len_on_drop_proof.rs`), there are **9 local ghost `assume(...)` lines**, **10 local `//@ assume_correct` directives**, **2 skipped internal `SetLenOnDrop` methods** in the unified crate, and **0 `assume(false)`**:
- **Inherited from upstream VeriFast 26.10:** `Vec_share_full` (`verified/vec_mod.rs:940`, verbatim from `$VERIFAST_HOME/tests/rust/safe_abstraction/vec/verified/vec/mod.rs:849-855`: lifetime-inclusion assumption absent from its precondition), plus VeriFast 26.10's installed `std/lib.rsspec` contracts (note: `std/lib.rsspec:304` specifies `ptr_offset_from` in byte units rather than element units; none of the 4 verified loops invoke cross-allocation `offset_from`).
- **Added / replaced by Challenge 23:** 8 explicit `verifast#610` `upcast`/subtype-monotone identity axioms (`vec_mod.rs:580,598-599`, `set_len_on_drop.rs:50`, `raw_vec_mod.rs:204,765-767` — replacing upstream's and Ch. 19's `assume(false)` placeholders), 1 trusted `RawVecInner::reserve` spec (`raw_vec_mod.rs:2690`), 9 single-line `__VeriFast_wrapper` functions (`spec_extend_with.rs:17,30`, `vec_mod.rs:5521,5531,5539,5551,5560,5613,5636`) checked for MIR refinement by `refinement-checker`, plus skipped `SetLenOnDrop::drop` (`verified/set_len_on_drop.rs:105-110`) and specless `SetLenOnDrop::increment_len` (`verified/set_len_on_drop.rs:83-85`) in the unified crate (both independently verified with 0 `assume` in `set_len_on_drop_proof.rs`).
- **Standalone Challenge 19 note:** When running repo-wide `check-verifast-proofs.sh`, the separate inherited `alloc/raw_vec/mod.rs` invocation emits a VeriFast Redux `possible axiom inconsistency` notice before its `0 errors found (1690 statements verified)` result; that notice belongs exclusively to the inherited Ch. 19 invocation and does not occur in this unified `alloc/vec/mod.rs` crate. Also note that unmodified upstream `verifast-proofs/alloc/collections/linked_list.rs-negative` (outside Ch. 23 scope) hits a pre-existing specification type mismatch in VeriFast before its refinement-checker check.

## Upstream Attribution & License Notice

This proof builds on and adapts two upstream MIT-licensed works:

1. **VeriFast 26.10** ([release 26.10](https://github.com/verifast/verifast/releases/tag/26.10), [LICENSE.md](https://github.com/verifast/verifast/blob/master/LICENSE.md)) — specifically `tests/rust/safe_abstraction/vec/verified/vec/mod.rs`, `tests/rust/safe_abstraction/vec/original/`, and `tests/rust/safe_abstraction/linked_list/verified/linked_list.rs`:
   - `verified/vec_mod.rs` adapts the core `Vec` ownership/sharing predicates and lemmas (`Vec`, `Vec_own`, `Vec_share_`, `share_Vec`, `end_share_Vec`, `Vec_share_full`, etc.) and `Vec::{len, capacity, as_mut_ptr, set_len}` specs from VeriFast 26.10's `safe_abstraction/vec/verified/vec/mod.rs`.
   - `call_fn_mut{1,2}__VeriFast_wrapper` follow VeriFast's `linked_list/verified/linked_list.rs` `call_pred__VeriFast_wrapper` idiom.
   - `verify.sh` stages unmodified non-`vec` support modules from `$VERIFAST_HOME/tests/rust/safe_abstraction/vec/original/`.
2. **Accepted Challenge 19 (`verifast-proofs/alloc/raw_vec/mod.rs`, [PR #422](https://github.com/model-checking/verify-rust-std/pull/422)):**
   - `verified/raw_vec_mod.rs` is generated deterministically from `verifast-proofs/alloc/raw_vec/mod.rs/verified/raw_vec.rs` via `sync_raw_vec.py` (dual-licensed MIT / Apache-2.0 under `model-checking/verify-rust-std`).

**New contributions authored for Challenge 23:**
- `array_at_lft_own_mono` and the structural `Vec_own_mono` proof in `verified/vec_mod.rs` (replacing upstream's `assume(false)` placeholder for `verifast#610`);
- `Vec_drop`, `array_at_lft_snoc`, `array_at_lft_uncons`, `array_at_lft_cons`, `array_at_lft_unsnoc`, `array_at_lft_snoc_own`, ZST-safe `array_at_lft_join_len`, and `Vec_exact_fbc` in `verified/vec_mod.rs`;
- `sync_raw_vec.py` plus verified zero-assume ghost wrappers for `RawVec::reserve` and `Vec::reserve`;
- Full unbounded polymorphic proofs for `Vec::extend_desugared`, both `default` and `TrivialClone` specializations of `SpecExtendWith::spec_extend_with`, `Vec::retain_mut`, `Vec::dedup_by`, and `Vec::dedup_tail` (including `verified/spec_extend_with.rs`, `verified/spec_extend_with_trivial.rs`, `verified/set_len_on_drop.rs`, and safe-Rust non-vacuity clients `non_vacuity_client*.rs`);
- Standalone zero-`assume` companion proof `set_len_on_drop_proof.rs` (incl. 2 safe-Rust non-vacuity client proofs) and scoped 8-method body-sync checker;
- `verify.sh`, `update.sh`, `safety_stub.rs`, and the 19-mutant negative & non-vacuity proof suite (with 5 positive controls) in `../mod.rs-negative/`.

### Verbatim Upstream MIT License Notice (VeriFast)

```text
VeriFast

Copyright (c) 2008-2016 Katholieke Universiteit Leuven

The MIT License

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```
