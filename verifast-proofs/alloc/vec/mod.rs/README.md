# VeriFast Proof for `Vec::extend_desugared` and `default fn SpecExtendWith::spec_extend_with`

This directory contains a unified, unbounded, polymorphic VeriFast 26.10 proof against the real
`alloc::vec::Vec<T, A>` (backed by `alloc::raw_vec::RawVec<T, A>`) verifying:

- `Vec::extend_desugared<I: Iterator<Item = T>>` in `library/alloc/src/vec/mod.rs` (plus `Vec::{reserve, capacity, as_mut_ptr, set_len, len}`, where `Vec::reserve` and `RawVec::reserve` are verified ghost wrappers propagating capacity and element-prefix preservation with zero extra `assume`s from a single trusted `RawVecInner::reserve` spec)
- `default fn SpecExtendWith::spec_extend_with<T: Clone>` in `library/alloc/src/vec/spec_extend_with.rs` (plus `SetLenOnDrop::{new, increment_len}` in `library/alloc/src/vec/set_len_on_drop.rs`)

Key properties:
- `original/vec_mod.rs`, `original/spec_extend_with.rs`, and `original/set_len_on_drop.rs` are byte-identical to `library/alloc/src/vec/{mod.rs, spec_extend_with.rs, set_len_on_drop.rs}` (enforced by `diff` in `verify.sh`).
- `verified/raw_vec_mod.rs` is generated deterministically from the accepted Challenge 19 proof (`../../raw_vec/mod.rs/verified/raw_vec.rs`) via `sync_raw_vec.py` (enforced by `python3 sync_raw_vec.py --check` in `verify.sh`):
  - replaces Ch. 19's two `assume(false)` placeholders for `verifast#610` with explicit subtype upcast axioms (zero `assume(false)`),
  - adds a single trusted `RawVecInner::reserve` (`//@ assume_correct`) spec capturing both capacity growth (`len + additional <= capacity1`, which Ch. 19 proves in `RawVecInner::try_reserve` / `grow_amortized`, because VeriFast 26.10's preprocessor rejects specs on the nested `fn do_reserve_and_handle`) and `0..len * elem_layout.size()` byte-prefix preservation (because VeriFast 26.10's `Allocator::grow` spec returns uninitialized bytes), and proves `RawVec::reserve` (and `Vec::reserve`) on top of it with zero extra `assume`s,
  - strips 6 uncalled Ch. 19 function specs (`RawVec::into_box`, `RawVec::with_capacity_in`, `RawVec::shrink_to_fit`, `RawVecInner::with_capacity_in`, `RawVecInner::shrink_to_fit`, `handle_error`) that are independently verified in `verifast-proofs/alloc/raw_vec/mod.rs` and skipped here under `-skip_specless_fns`.
- `verified/{vec_mod.rs, spec_extend_with.rs, set_len_on_drop.rs, raw_vec_mod.rs}` contain zero `assume(false)`.
- `verify.sh` stages `library/alloc/src/{raw_vec, vec}` together with version-substituted (`CURRENT_RUSTC_VERSION` -> `1.100.0`) support modules from `$VERIFAST_HOME/tests/rust/safe_abstraction/vec/original/`, compiles the no-op `safety` proc-macro stub with VeriFast's pinned `nightly-2026-09-25` toolchain, and checks `verifast` plus both `refinement-checker` passes (`--ignore-directives` and body refinement).
- `update.sh` (registered in `verifast-proofs/patch-verifast-proofs.sh`) merges upstream `rust-lang/rust` subtree updates into `vec_mod.rs`, `spec_extend_with.rs`, `set_len_on_drop.rs`, and `raw_vec_mod.rs`.
- `../mod.rs-negative/` injects 1-line out-of-bounds UB mutations into both `Vec::extend_desugared` (`base_ptr.add(len + 1)`) and `default fn SpecExtendWith::spec_extend_with` (`ptr.add(2)`) and enforces that both `verifast` (with expected spatial/bounds error diagnostics) and `refinement-checker` reject each mutant.

## Upstream Attribution & License Notice

This proof builds on and gratefully credits two upstream MIT-licensed works:

1. **VeriFast 26.10 (`tests/rust/safe_abstraction/vec/verified/vec/mod.rs` and `tests/rust/safe_abstraction/vec/original/`, MIT License, VeriFast contributors / KU Leuven):**
   - `verified/vec_mod.rs` (approximately lines 490–1024, excluding the new lemmas noted below) adapts the core `Vec` ownership/sharing predicates and lemmas (`Vec`, `Vec_own`, `Vec_share_`, `share_Vec`, `end_share_Vec`, `Vec_share_full`, etc.) from VeriFast 26.10's `tests/rust/safe_abstraction/vec/verified/vec/mod.rs`.
   - `Vec::{len, capacity, as_mut_ptr, set_len}` specifications follow the idioms from VeriFast's `safe_abstraction/vec` proof, and `verify.sh` stages unmodified non-`vec` support modules from `$VERIFAST_HOME/tests/rust/safe_abstraction/vec/original/`.
2. **Accepted Challenge 19 (`verifast-proofs/alloc/raw_vec/mod.rs`, PR `#422`):**
   - `verified/raw_vec_mod.rs` is generated deterministically from `verifast-proofs/alloc/raw_vec/mod.rs/verified/raw_vec.rs` via `sync_raw_vec.py`.

**New contributions in this Challenge 23 PR:**
- `array_at_lft_own_mono` and the structural `Vec_own_mono` proof in `verified/vec_mod.rs` (replacing upstream's `assume(false)` placeholder for `verifast#610`);
- `Vec_drop` and `array_at_lft_snoc` lemmas in `verified/vec_mod.rs`;
- `sync_raw_vec.py` (replacing Challenge 19's two `assume(false)` placeholders with explicit subtype upcast axioms and adding the single trusted `RawVecInner::reserve` spec) plus verified zero-assume ghost wrappers for `RawVec::reserve` and `Vec::reserve`;
- Full unbounded polymorphic proofs for `Vec::extend_desugared`, `default fn SpecExtendWith::spec_extend_with`, and `SetLenOnDrop::{new, increment_len}` (including `verified/spec_extend_with.rs` and `verified/set_len_on_drop.rs`);
- `verify.sh`, `update.sh`, `safety_stub.rs`, and the dual 1-line UB-mutant negative proof suite in `../mod.rs-negative/`.
