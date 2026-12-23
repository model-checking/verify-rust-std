# Proof of functions of `Vec` (Challenge 23), with VeriFast

A partial solution of Challenge 23: 4 of its 36 functions (`set_len`, `from_nonnull_in` = `from_parts_in`,
`truncate`, and `from_raw_parts_in` as the raw-pointer twin of `from_parts_in`), plus `as_mut_ptr`, which `truncate`
calls. Debug assertions on (see Limits). CI: `.github/workflows/verifast-challenge-23.yml` builds the VeriFast below
with `build-verifast.sh` and runs `verify.sh` and `../mod.rs-negative/verify.sh` (16 mutants, each refused in the
function it changes).

## What is verified

| Function | Contract |
|---|---|
| `Vec::truncate` | Safe, so its contract is checked against the one that Rust's types give (a `safety_proof`). Functionally: if `len >= length` nothing changes; otherwise the caller gives the elements `len..length` (owned), and gets back the vector with length `len` and that part of the buffer uninitialized (the elements are dropped) |
| `Vec::as_mut_ptr` | Safe (`safety_proof`); returns the buffer's pointer, the vector unchanged |
| `Vec::set_len` | `*self` is a vector (buffer, length), `new_len <= capacity`, and the first `new_len` elements are initialized (`array_at_lft` of `new_len` values, each owned as a `T`) with the rest of the buffer uninitialized memory; after, the same buffer with length `new_len`, and the same elements |
| `Vec::from_parts_in` (the challenge's `from_nonnull_in`) | the safety conditions of its documentation: an allocator, an aligned pointer, and unless the buffer has no bytes, a block of that allocator of the layout of `capacity` elements; `length <= capacity`; the first `length` elements initialized and owned as `T`, the rest of the buffer uninitialized memory. After: the RawVec of that buffer, `len == length`, `length <= capacity_` (that is, the body of the predicate `Vec`, which a caller closes), and the same elements |
| `Vec::from_raw_parts_in` (not in the challenge's list; the same with a raw pointer) | as `from_parts_in`, with `ptr != 0` |

The predicate `Vec` itself says nothing about the elements; the contracts of the unsafe functions carry them as
separate chunks. The ownership predicate `<Vec<T, A>>.own` (the buffer, the first `len` elements owned, the rest
uninitialized), used by the safe functions, is defined from them, with `Vec_own_mono` and `Vec_send` proved. The bound `length <= capacity` is stated, and is also implied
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
- In `verified/raw_vec/mod.rs` (from VeriFast's tests): `RawVecInner_share_upcast` and `RawVec_share_upcast`, not
  proved (`assume(false)`); this VeriFast asks for them (the variance of a user-written `.share`). No function of this
  proof calls them. `RawVecInner_own_mono`, `RawVec_own_mono` and `Vec_own_mono` are proved (VeriFast issue 610),
  with the lemma `points_to_at_lft_upcast` of this VeriFast's `bin/rust`.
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
- Panic paths are not checked: the proof runs with `-ignore_unwind_paths`, as for RawVec. So what happens when a
  destructor panics is not verified. For example, a `truncate` that set `len` after `drop_in_place` instead of before
  (so that a panicking destructor leaves the dropped elements in the vector, to be dropped again) would be accepted by
  VeriFast; only the refinement checker, which compares the code with the library's, refuses it.
- `swap_remove`, `remove`, `insert` and every other function that calls `len()`, `as_ptr()` or another `&self`
  method: these need a sharing predicate for `Vec` (`Vec` has no public fields, so VeriFast's default `.share` is
  `true`, and the safety proof of `len` cannot read the field). A user-written `.share` brings the obligations
  `Vec_share_upcast` (provable only through RawVec's assumed `RawVec_share_upcast`), sharing of a full borrow, and
  monotonicity in the lifetime. Not done yet.
- `verify.sh` does not compare the text of `verified/` with `original/`; the refinement checker compares the code.
  The code differs in `as_mut_ptr` (`let r = self.buf.ptr(); r`, for the ghost code after the call) and in RawVec's
  proof, as in VeriFast's tests.

## Running it

    PATH=<VeriFast>/bin:$PATH bash verify.sh
    PATH=<VeriFast>/bin:$PATH bash ../mod.rs-negative/verify.sh

VeriFast: github.com/tonygair/verifast, branch `ownmono-2026-12-23`, commit
a6dc1607bacd8fa5dd440435afb28e78440280eb (on `merged-oldx-2026-12-18`, cfc70522). `bash build-verifast.sh DIR` builds it.
