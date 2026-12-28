# Challenge 25 · VecDeque proofs

Run the following command from the repository root.

```bash
bash verifast-proofs/alloc/collections/vec_deque/mod.rs/verify.sh
```

The suite uses the stock VeriFast 26.10 distribution and its native
`refinement-checker`. The distribution defaults to
`$HOME/.verifast/toolchains/verifast-26.10`. Set `VFTOOLCHAINS` to override the
parent directory. The proc-macro stub is built with `nightly-2026-09-25`, the
Rust nightly used by this VeriFast release. The Bash scripts use standard
Unix utilities, `sha256sum`, and Git for snapshot updates.

## Source checks

- `original/` holds five byte-for-byte snapshots of `library/alloc/src/`.
- The other seven `VecDeque` files, including the cfg-gated `tests.rs`, are
  copied from the current checkout into each staged crate. The suite checks
  that both source lists cover the whole directory.
- Stage 1 compares `original` with `with-directives` using
  `--ignore-directives`. Stage 2 compares `with-directives` with `verified`
  with directives enabled. Both run across the full staged crate.
- Both tools use `-Cdebug-assertions=no -Coverflow-checks=no`. The stock
  MIR exporter runs before constant-branch optimization. The stock crate
  scaffold supplies a matching `debug_assert!` expansion for the disabled
  profile so formatted assertions expand away before MIR export. The
  one-argument form still uses the standard macro. Staging compares all
  copied deque modules and RawVec against `library/alloc/src/` byte for byte
  before giving the original crate to Stage 1.
- The suite requires both `Verifying function` and `Checking function body`
  for each listed target. It uses the current `to_wrapped_index` name. The
  Drain and iterator proof snapshots go through Stage 2 refinement.
  The original Drain snapshot is checked against the standard library
  source with both `diff -u` and `cmp`.

`bash verifast-proofs/alloc/collections/vec_deque/mod.rs/update.sh` refreshes
the snapshots from the checkout through a three-way merge. It resolves all
merges in a temporary directory before updating the proof copies. Run the
suite after refreshing the snapshots. Both scripts remove their temporary
directories on exit.

## RawVec proofs

The suite checks 45 RawVec functions covering constructors, raw-parts
reconstruction, pointer, capacity and allocator accessors, buffer growth
and shrinkage, and destruction. The exact
reservation proof preserves the old contents, keeps the logical capacity or
grows it to `len + additional`, and preserves the old buffer on error.
`RawVecInner::grow_exact` checks overflow and proves the new capacity on
success. The constructor proofs cover empty storage, zero-sized elements,
allocation success and allocation failure. The proof copy carries the
packed-layout precondition explicitly on its private allocation helpers,
and verified typed callers establish it from `T::LAYOUT`. This keeps the
layout proof independent of the disabled debug assertion.

Stock 26.10 inserts a Rust ghost command before the opening brace when a
contract is written directly on the nested `do_reserve_and_handle`.
`RawVecInner::reserve` expands the annotated cold helper with `include!`
inside its growth branch. The helper retains the nested function path and
the original growth and error dispatch. Both tools check `reserve` and
its nested helper. `-Aincomplete_include` allows the frontend's own generated
items after the included block expression during the VeriFast run.

## Audited assumptions

The staged proof crate has eleven ghost assumptions and one stock Rust intrinsic
call. The suite pins their locations and statements.

| Location | Statement |
| --- | --- |
| `raw_vec::cap_upcast_preserves_value` | Upcasting `UsizeNoHighBit` preserves its integer value. |
| `raw_vec::subtype_layout` | The types in the subtyping proof have equal layouts. |
| `RawVecInner::finish_grow` | A successful `Allocator::grow` preserves the original bytes as a prefix. |
| `ring_mask_covariant` | Decoding initialized slots from the same bytes commutes with element lifetime subtyping. |
| `usize_upcast_identity` | Upcasting `usize` to itself preserves its value. |
| `wrapped_index_upcast_identity` | Upcasting `WrappedIndex` to itself preserves its value. |
| `deque_borrow_outlives_allocator` | A full borrow of the deque is bounded by the allocator type lifetime. The share and mutable access proofs use this same assumption because stock 26.10 omits the implied bound. |
| `iter::Iter_send` | If the deque iterator is `Send`, its shared slice iterator fields are `Send` and `T` is `Sync`. |
| `iter_mut::IterMut_send` | If the mutable deque iterator is `Send`, its mutable slice iterator fields are `Send` and `T` is `Send`. |
| `Dropper_send` | The single mutable slice field is `Send` only when its element type is `Send`. |
| `drain_upcast_header` | Covariance of `VecDeque` follows the structural upcasts of its head, length, and buffer. |
| Stock `Vec::len` | `len <= T::MAX_SLICE_LEN`, the original optimizer hint in the staged stock crate. |

The two staged stock support markers are `TryReserveError::kind` and
`handle_alloc_error`. The local primitive adapters and their contracts are
pinned by name and digest.

| Adapter | Trusted behavior |
| --- | --- |
| `copy_raw` | Overlapping byte copy preserves optional bytes outside the destination and copies the original source bytes into it. |
| `copy_nonoverlapping_raw` | Copies optional bytes between disjoint intervals, including a fractional source range for a borrowed slice. |
| `split_slice` | A slice split returns the original prefix pointer and the suffix pointer advanced by the split index, with the corresponding lengths. |
| `slice_range` | The normalized bounds satisfy `start <= end <= len`. A `RangeFull` yields `0..len`. |
| `expect_capacity` | A successful `Option<usize>::expect("capacity overflow")` returns the contained capacity. The suite pins the forwarder and checks that native refinement inlines it in both infallible reservations. |
| `index_add` | Unsigned addition wraps under the suite's unchecked-overflow configuration. |
| `index_eq`, `index_le`, `index_lt`, `usize_partial_cmp` | The invoked primitive or derived comparisons use the wrapped integer values. |
| `index_lt_ref` | Compares the stored wrapped index to a capacity through the original shared references. |
| `range_contains` | Tests whether the tail is within the fresh inclusive capacity range. |
| `forget_guard` | Forwards the moved guard to `mem::forget`, which leaves the referenced deque untouched. |
| `slice_rotate_left`, `slice_rotate_right` | Rotate the initialized slice by the requested displacement and move the element ownership in the same order. |
| `slice_iter`, `slice_iter_mut` | Create a slice iterator from a shared slice or transfer the exclusive full borrow to a mutable iterator. |
| `clone_allocator` | Clone the shared allocator and return ownership of the clone. |
| `deque_allocator` | Return the allocator reference when the caller has the backing `RawVec` share. |
| `slice_suffix` | A valid unchecked suffix retains the original slice address advanced by the start index and carries the remaining length. |
| `expect_element` | A successful indexed-access expectation returns the contained exclusive reference. |
| `apply_filter` | The closure call returns a Boolean and preserves ownership of its updated captures and the exclusively borrowed element. |
| `deque_nonnull_from_mut` | The `NonNull` conversion preserves the address and provenance of the exclusive reference. |
| `drain_range_clone` | Cloning the concrete `Range<usize>` preserves both bounds. |

`primitives.rsspec` adds contracts for the stock verifier's missing
`usize::abs_diff`, `usize::wrapping_add`, `usize::unchecked_sub`,
`usize::eq`, `cmp::min::<usize>`, and `ptr::swap` entries. The swap contract
exchanges the contents of two disjoint initialized slots, preserves a
single initialized slot for identical pointers, and accepts a non-null
aligned pointer in the identical zero-sized case. The suite pins this file's
SHA-256 digest. The suite uses a byte-identical copy of the stock verifier
in its temporary directory and appends this file to a staged copy of the
stock `std/lib.rsspec`. This makes the existing opaque slice iterator types
visible to the supplemental ownership laws in the same header. The file also
defines trivial ownership of `RangeFull`, contracts for packaging shared and
mutable slice pairs, and the slice counterpart of the stock
`full_borrow_at_lft_to_full_borrow` lemma. The mutable-slice rule preserves
the lifetime bound of the allocation. Batch B adds the pure
`RangeInclusive` construction contract and a
decoder rule that relates a slot to its element-sized range of optional
bytes. The allocator uses the stock
specifications. The suite checks
normal execution paths with `-ignore_unwind_paths` and `-Cpanic=abort`.

## M2 proof coverage

The model ties RawVec to optional physical bytes and records element ownership
in a separate `foreach`. The zero-sized case retains that ownership while
the physical allocation contributes zero bytes. The single-slot contracts
support transient metadata and live-range changes. The growth and shrink
contracts describe exact byte moves, including the retained tail bytes during
shrink preparation.

`deque_open_slot` and `deque_close_slot` connect full ownership to
`partial_ring`, framed storage, and the logical sequence. The sequence's
`foreach` remains the source of element ownership even for zero-sized
elements. `deque_open_runs` and `deque_close_runs` expose the two physical
runs. `deque_share_runs` exposes the per-element share predicates for those
runs, and `deque_array_share_at` extracts a shared element at a run index.

All eleven non-iterator unsafe targets and the 21 existing support targets
pass both tools.

## M3a coverage

The suite checks `get`, `get_mut`, `swap`, `pop_front`, and `pop_back` in
both logs, bringing Challenge 25 coverage to **16 of 43**. The access
proofs locate the logical index in the two physical runs. The mutable
access proof returns ownership of the selected slot and restores the deque
when the borrow ends. The swap proof handles identical indices and
zero-sized elements as well as disjoint slots in either physical run.
The pop proofs remove one element's ownership while retaining the storage
for later writes.

## M3-1b progress

The `grow`, `as_slices`, and `as_mut_slices` proofs bring coverage to
**19 of 43** Challenge 25 targets. The `grow` proof
uses the production safe signature and accepts every valid deque.
It proves the unchanged logical length and increased capacity on normal
return. The contiguous case preserves the old slots as a prefix of the
expanded allocation. The wrapped cases reconstruct the two live runs from
their moved bytes. RawVec reports capacity overflow for zero-sized
elements before any successful growth result.

The pinned `slice_range` adapter forwards to `slice::range(range, ..len)`.
The proof copy of `slice_ranges` is an unsafe helper with the explicit
obligation `len <= capacity`. Its contract describes the two physical
ranges and the exact split for `RangeFull`. The verified
`wrapped_index_sum` adapter calls the checked `WrappedIndex::add` in the
defining module. Native refinement inlines both adapters.

`as_slices` shares the initialized runs. `as_mut_slices` splits the owning
borrow and restores the deque from the two runs when the borrow ends.
Their contracts cover the coincident addresses of zero-sized elements.
The suite checks both methods and `slice_ranges` in both logs.

## Batch A coverage

The suite checks **25 of 43** Challenge 25 targets. Batch A adds
`push_front`, `push_back`, `reserve_exact`, `reserve`,
`try_reserve_exact`, and `try_reserve`. It also checks `push_front_mut`
and `push_back_mut` as support functions in both logs.

The push proofs grow the buffer when full, insert into a spare logical
slot, and transfer ownership of the inserted element to the returned
mutable reference. Restoration uses the value present when the borrow
ends, so callers can write through the reference. The zero-sized case
uses logical slots for ownership even when their addresses coincide.

The reserve proofs reuse RawVec's exact and amortized reservation
contracts and the ring reconstruction used by `grow`. Successful
reservations preserve the existing sequence while providing the
requested capacity. On capacity overflow or allocation failure, the
fallible methods restore deque ownership with the original buffer
address, capacity, head, length, and logical sequence. The allocator
can update its internal state through a shared reference even on failure.

`VecDeque::drop`, `range`, `range_mut`, and the two iterator constructors
remain outside the Batch A coverage count. Stock 26.10 has no contracts
for the inherent slice methods `iter` and `iter_mut`. The external
specification parser also rejects the direct `impl<T> [T]` form.

An explicit contract on the original `Dropper<'_, T>` implementation
fails in stock VeriFast 26.10 because the generated Drop contract requires
matching type and lifetime parameter names. With a named lifetime and an
explicit contract returning the field, the prototype check reports a
missing `full_borrow` for the slice. The generated contract requires an
initialized `&mut [T]` borrow at return. The stock slice drop specification
consumes element ownership and returns possibly uninitialized storage.
The proof snapshot uses a one-line `Dropper::drop` shell that calls
`dropper_drop_body__VeriFast_wrapper`. VeriFast symbolically executes the
wrapper's `ptr::drop_in_place` call and checks its consumption of slice
element ownership and return of storage. The suite pins the wrapper and
requires the Stage 2 refinement log to show it inlined inside
`Dropper::drop`. The shell's generated Drop contract is outside the
VeriFast check.

## Batch B coverage

The suite checks **31 of 43** Challenge 25 targets. Batch B adds
`shrink_to`, `insert`, `remove`, `rotate_left_inner`,
`rotate_right_inner`, and `rotate_left`. It checks `insert_mut` as a
support function in both logs.

`shrink_to` keeps the existing sequence through an empty-buffer reset,
whole-run copy, overflowing-tail copy, or wrapped-head move. It also covers
an unchanged layout and the early returns when shrinking is unnecessary.
RawVec keeps the prepared prefix and the normal path consumes the local
guard with `mem::forget`.

The indexed edit proofs cover zero-length moves at the ends, shorter-side
copies, growth before insertion, and the out-of-bounds paths. The mutable
insertion restores ownership around the value in the slot when the borrow
ends. Its `buffer_write` contract carries the two sides of the gap and the
open deque borrow through the write. Removal transfers exactly one element
to `Some` and keeps ownership of the remaining sequence. Both proofs cover
zero-sized elements.

The rotation proofs preserve all element ownership and reconstruct the
rotated logical order. Each unsafe inner method requires a rotation of
at most half the deque's length. The safe dispatcher checks its index
and selects an inner method using the shorter rotation.

## Batch C coverage

The suite checks **36 of 43** Challenge 25 targets. Batch C adds
`rotate_right`, `make_contiguous`, `range`, `range_mut`, and `split_off`.
The dual logs also cover `VecDeque::new_in`, `VecDeque::with_capacity_in`,
`Iter::new`, and `IterMut::new`.

`rotate_right` checks the displacement and calls the inner method for the
shorter rotation. `make_contiguous` handles zero-sized and already
contiguous layouts, both sufficient-space moves, and both directions of
the move-and-rotate case. The proof relates each final slot to its source
slot and restores deque ownership around the slice's current elements at
the end of the mutable borrow.

`range` and `range_mut` derive slices from the two physical runs and handle
empty ranges and zero-sized elements. The mutable proof separates the
selected runs and restores the intervening and surrounding storage when
the borrow ends. Stock `std/lib.rsspec` already declares the opaque slice
iterator types and their abstract ownership predicates. The supplemental
laws shorten both iterator lifetimes, widen the shared iterator's element
type, and transfer ownership under the actual slice iterator `Send` bounds.
The suite pins the two iterator forwarders and checks their native inlining.

`split_off` keeps the prefix in the original allocation and copies the
suffix to a new deque. The checked `split_copy` forwarder uses the pinned
byte-copy primitive. The proof divides the element ownership at `at` and
closes each deque independently, including at both endpoints and for
zero-sized elements. The `VecDeque::allocator` shell forwards to the verified
`allocator_ref` body. The suite checks the shell's refinement, the body's
symbolic execution, and its native inlining. The pinned `deque_allocator`
forwarder gives `split_off` the allocator contract under the backing
`RawVec` share, which the split proof establishes before the call.

## Batch D coverage

Batch D1 adds `append`. For zero-sized elements it checks the combined
length and transfers logical element ownership without copying bytes. For
nonzero-sized elements it reserves capacity and copies both source runs
into the destination ring, including copies that wrap. It leaves the
source deque empty with head zero.

Batch D2 adds `truncate`, `retain_mut`, and `VecDeque::drain` for a
total of **40 of 43** Challenge 25 targets.
`truncate` publishes the shorter length before destruction and handles the
early return, a suffix confined to the back run, and a suffix that starts
in the front run. The back guard's ownership carries the actual wide
pointer in a witness because stock 26.10 erases slice metadata in the
generated lifetime-coercion expression. The guard body and the underlying
slice destructor have separate verification and native inlining checks.

`retain_mut` keeps every original logical slot initialized during both
loops. The mutable index loan restores ownership around the closure's
updated element. When an element is retained after a rejection, `swap`
moves its ownership into the accepted prefix. The final `truncate` drops
the rejected suffix. The pinned one-line adapter follows the callback
pattern from the Chapter 23 Vec proof. The explicit tuple in each loop
preserves the MIR evaluation order for the native inliner.

`Drain::new` publishes the source prefix and creates a borrow over the
header and the slot representations. Its restoration continuation owns
the prefix elements and allocator capability. Forgetting the iterator
therefore restores a valid shortened deque. A separate ownership
predicate tracks just the unyielded window and the tail. The yielded slots
can retain their old representations and carry zero element ownership.
The slice geometry, front and back iteration, and size reporting use this
model. The supplemental specifications admit representation-preserving
lifetime casts for the frozen header and slots, and the covariance proof
uses the existing primitive upcasts and element ownership laws.

The included cold function `join_head_and_tail_wrapping` keeps its nested
path and proves the byte movement in both compaction directions. The
verified slice destruction and length/head publication helpers are
checked through native inlining. Their contracts take the initialized
runs and the compaction result from the destructor shell. Stock 26.10
rejects a direct proof of
the nested `DropGuard::drop` shell at the generated enclosing-field
ownership check. The nested shell and the enclosing `Drain::drop` shell
remain outside symbolic execution. The suite runs with panic abort and
checks the normal execution paths of the helpers.

## Batch E clients and regressions

`client.rs` is appended to the staged Drain module for VeriFast. Its
generic clients pass element and allocator ownership through deque
operations and check what the contracts return. A byte client exercises
shared and mutable views of a wrapped deque. The drain client consumes
elements from both ends and checks the remaining window, and the
destruction client calls the verified slice, Dropper, and tail publication
helpers. The suite requires a symbolic execution record for every client
body and checks the client source for assumption markers.

`smoke.rs` runs twice with debug assertions enabled, with separate
`panic=abort` and `panic=unwind` builds. Cargo rebuilds the pinned nightly's
standard library offline using its vendored `rust-src` component and a
temporary `alloc` overlay. The suite byte-compares all twelve deque and
RawVec inputs and the `Vec::IntoIter` caller with the checkout. The unwind executable
catches the reservation overflow and a panic partway through
`resize_with`, then checks ownership and deque usability.

The [negative suite](../mod.rs-negative/) compiles isolated changes and
checks that VeriFast, native refinement or an audit rejects each one.

## Challenge 25 verification coverage

Stock VeriFast 26.10 covers **40 of 43** Challenge 25 targets generically over
`<T, A>`, plus 45 `RawVec` bodies and 36 support helpers. The suite uses
`-Cpanic=abort -ignore_unwind_paths`. The native smoke tests also exercise
panic recovery with `panic=unwind`.

The three remaining targets are `write_iter`, `write_iter_wrapping`, and
`resize_with`. Stock VeriFast 26.10 rejects their `impl Iterator` and
`impl FnMut` signatures, and spelling the arguments as explicit type
parameters fails native refinement. Kani 0.68.0 (`a45968896`) checks these
targets using symbolic-length iterator models and finite companion checks.
The representative element shapes include integers, `bool`, `NonZeroU8`,
byte arrays, over-aligned types, zero-sized types, and types with destructors.
The shape matrix remains subject to the genericity ruling in
[#734][genericity]. [#733][ub-scope] tracks how Kani-based solutions can
satisfy the requirement to rule out mutation of immutable bytes.

The **84 Challenge 25 Kani harnesses** live in `#[cfg(kani)] mod verify` in
`library/alloc/src/collections/vec_deque/mod.rs`. They include harnesses for
all **15 production unsafe contracts** (the 13 unsafe challenge targets and
the two inner rotation helpers), along with the five regressions
`check_from_exhausted_into_iter` (#162452),
`check_try_reserve_capacity_overflow`, `check_try_reserve_exact_capacity_overflow`,
`check_reserve_capacity_overflow_panics`, and
`check_reserve_exact_capacity_overflow_panics`. There are 0 false assumptions,
0 production body swaps, and 0 closure-layout raw-pointer reads.

### Iterator models and exact checks

The symbolic-length iterator harnesses use three local stub mappings:

1. `<Enumerate<SymbolicIter<u8>> as Iterator>::fold` to
   `SingleStepEnumerateFold::fold`. It invokes the real `write_iter` callback at
   the final index of a symbolic prefix using `Enumerate::nth`.
2. `VecDeque::<T>::write_iter` to `WriteIterLoopModel::<T, Global>::write_iter`.
   It advances the real iterator with `nth` and uses a loop contract around
   calls to the real `buffer_write`.
3. `<RepeatWith<fn() -> u8> as Iterator>::advance_by` to
   `SkipRepeatAdvance::advance_by`. Growth harnesses use a constant generator
   with inert destructors. Other iterator types use the default
   `try_fold` behavior.

`check_write_iter_step_*` samples a callback step at a symbolic index and
allows any destination satisfying the contiguous write preconditions.
`check_write_iter_wrapping_*` checks the modeled writes across both ring
segments. The growth harnesses include `check_resize_with_grow_in_place_u8`,
`check_resize_with_grow_realloc_u8`, and `check_resize_with_grow_empty_drop`.
The `check_resize_with_shrink_or_equal_*` harnesses run without stubs.

The five harnesses in `exact_companions` use concrete lengths.
`check_write_iter_exact_u8` and
`check_write_iter_wrapping_exact_u8` check the values written.
`check_resize_with_shrink_drop_exact` checks destructor counts.
`check_resize_with_exact_stateful_u8` checks generator state and values.
These four harnesses run the adapter loops without stubs.
`check_resize_with_grow_wrapped_exact_drop` checks wrapped in-place growth and
reallocation for a destructor-bearing shape growing from two to four elements.
It reuses the write-loop and repeat-advance models to check the resulting
length, capacity, and in-place head.

### Production contract scope

- `from_contiguous_raw_parts_in` checks executable bounds, the valid start
  range from #162452, alignment, non-nullness, layout bounds, and
  dereferenceability for the raw storage and initialized slice. VeriFast
  tracks allocator provenance, layout match, exclusive ownership transfer,
  and element ownership in its generic proof.
- `write_iter` and `write_iter_wrapping` check ring geometry and writable
  destinations. The wrapping contract also checks the logical tail and
  spare capacity. The iterator harnesses enforce yield limits and counter
  bounds through their inputs. `SpecExtend` uses the exact size hint of
  `TrustedLen` on the production `resize_with` path.
  The only supertrait of `TrustedLen` is `Iterator`. The
  `RepeatWith<F>.take(n)` iterator used by `resize_with` implements both traits.
- Earlier non-blocking diagnostics under Kani 0.68.0 reported a backend
  failure with `-Z valid-value-checks` on `check_write_iter_step_nonzero` and
  instrumentation failures with `-Z uninit-checks` on
  `exact_companions::check_write_iter_exact_u8`. The same diagnostics passed
  on `check_buffer_read_bool` and `check_buffer_read_u8`, respectively.

[genericity]: https://github.com/model-checking/verify-rust-std/issues/734
[ub-scope]: https://github.com/model-checking/verify-rust-std/issues/733

## Attribution

The scaffold, directive snapshot, and base proofs come from
`origin/challenge-23-vec-part1` at `3e3fbf27fd6f23f1f742ce759ed44d1e3042a92f`.
Constructor annotations build on the repository's Chapter 19 RawVec proof.
The staged support comes from the stock VeriFast 26.10 safe-abstraction
example. [Chapter 19 RawVec](../../../raw_vec/mod.rs/README.md) ·
[VeriFast license](LICENSE-VeriFast) ·
[Repository MIT license](../../../../../LICENSE-MIT) ·
[Repository Apache-2.0 license](../../../../../LICENSE-APACHE)
