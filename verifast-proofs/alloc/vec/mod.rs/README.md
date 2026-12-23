# Proof of functions of `Vec` (Challenge 23), with VeriFast

Work in progress, local only.

## What is verified

| Function | Contract |
|---|---|
| `Vec::set_len` | `*self` is a vector (buffer, length), `new_len <= capacity`, and the first `new_len` elements are initialized (`array_at_lft` of `new_len` values, each owned as a `T`) with the rest of the buffer uninitialized memory; after, the same buffer with length `new_len`, and the same elements |
| `Vec::from_parts_in` (the challenge's `from_nonnull_in`) | the safety conditions of its documentation: an allocator, an aligned pointer, and unless the buffer has no bytes, a block of that allocator of the layout of `capacity` elements; `length <= capacity`; the first `length` elements initialized and owned as `T`, the rest of the buffer uninitialized memory. After: the RawVec of that buffer, `len == length`, `length <= capacity_` (that is, the body of the predicate `Vec`, which a caller closes), and the same elements |
| `Vec::from_raw_parts_in` (not in the challenge's list; the same with a raw pointer) | as `from_parts_in`, with `ptr != 0` |

The predicate `Vec` itself says nothing about the elements; the contracts carry them as separate chunks, so that no
ownership predicate for `Vec` is needed (see Limits). The bound `length <= capacity` is stated, and is also implied
by the chunk of the uninitialized rest, whose size `capacity - length` is a `usize`: deleting only the bound still
verifies, deleting the bound and that chunk is refused (mutant `*-req-no-len-bound`).

The bodies are the library's, unchanged. `verify.sh` checks this: `original/vec` and `original/raw_vec/mod.rs` are
`library/alloc/src/vec` and `library/alloc/src/raw_vec/mod.rs`, and the refinement checker shows that `verified/`
refines `original/` (through `with-directives/`).

## The crate

VeriFast needs the crate in which `Vec` is defined, so the proof crate is a copy of the whole `alloc` of the Rust
toolchain that VeriFast uses (nightly-2026-09-25, as in VeriFast's `tests/rust/safe_abstraction/vec/original`), with
`vec/` and `raw_vec/mod.rs` replaced by this repository's. Changes to the rest of that copy, in `original/`:
- `lib.rs` registers the tool `lint` (`#![feature(register_tool)]`, `#![register_tool(lint)]`), which this
  repository's `vec/mod.rs` uses, as this repository's `library/alloc/src/lib.rs` does.
- `alloc.rs`, `boxed.rs`, `rc.rs`, `sync.rs`: `since = "CURRENT_RUSTC_VERSION"` becomes `since = "1.100.0"` in the
  stability attributes of the feature `allocator_api`, because this repository's `vec/mod.rs` names `1.100.0`.

`verified/raw_vec/mod.rs` is the proof of RawVec from VeriFast's tests (the one that this VeriFast's own test suite
checks), with two changes: `current_memory` returns `self.ptr` as the library does, and `into_box` has no contract
(the library's body), because its contract needs a model of `Box` that is not proved.

## What is taken on trust

- VeriFast's specifications in `bin/rust` (as for every VeriFast proof here).
- In `verified/alloc.rs` and `verified/collections/mod.rs`: the contracts of `handle_alloc_error` and
  `TryReserveError::kind`, copied from VeriFast's `bin/rust/std/lib.rsspec` (where they are the contracts of the same
  functions of the toolchain's `alloc`), with `assume_correct`. RawVec's `handle_error` calls them.
- In `verified/raw_vec/mod.rs` (from VeriFast's tests): `RawVecInner_own_mono` and `RawVec_own_mono` (VeriFast issue
  610, as in this repository's proof of RawVec), and `RawVecInner_share_upcast` and `RawVec_share_upcast`, not proved.
- `std::intrinsics::ub_checks()` returns false in VeriFast's specifications, so the checks of
  `assert_unsafe_precondition!` are not verified (`-allow_dead_code`).

## Limits

- Debug assertions on only: RawVec's proof takes `elem_layout.size() % elem_layout.align() == 0`, in the
  postcondition of `layout_array`, from a `debug_assert!`, so with debug assertions off it is refused. Moving the fact
  to the preconditions (`layout_array`, `try_allocate_in`, `RawVecInner::with_capacity_in`, whose callers pass
  `T::LAYOUT`, for which `size_align::<T>()` proves it) does not work: these are safe functions, so VeriFast checks
  them for every `Layout`, and a `Layout` need not have a size that is a multiple of its alignment. For such a layout
  the code allocates `size * capacity` bytes (`repeat_packed`), while RawVec's predicates describe a block of the
  layout `repeat(capacity)`, which is padded, may differ, and may not exist. Removing the gap means changing RawVec's
  predicates (its type invariant) to describe the packed layout.
- `-ignore_unwind_paths`, as for RawVec.
- The safe functions of the challenge need an ownership predicate for `Vec`. VeriFast then asks for a lemma
  `Vec_own_mono` (and `Vec_share_upcast` if `Vec` gets a sharing predicate). They cannot be proved for the same reason
  as RawVec's (issue 610), so they would be new rules taken on trust. They are not in this proof.

## Running it

    PATH=<VeriFast>/bin:$PATH bash verify.sh
    PATH=<VeriFast>/bin:$PATH bash ../mod.rs-negative/verify.sh

VeriFast: github.com/tonygair/verifast, branch `merged-oldx-2026-12-18`, commit
cfc70522b68a5155a90811ee84c145078d2c7eb1.
