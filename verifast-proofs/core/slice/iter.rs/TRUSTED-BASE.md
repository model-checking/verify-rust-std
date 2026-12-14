# What a reviewer has to trust: Challenge 18, `core::slice::iter` (VeriFast)

This page lists what the proof takes as true without checking it, so that a reviewer can see the whole of it in one place. `README.md` says what is
proved and how to run it; this page says what the result rests on. If a statement here and the README differ, the README is the one to correct, and
this page should be corrected with it.

For each item the page says what it states in one sentence, why we believe it, whether anything checks it, and which of the 70 functions in
`functions.txt` depend on it. Where we could not find something out, the item says "not determined".

## 0. How the lists were made

- **Which specifications are used.** We ran `verify.sh`'s VeriFast command with `-verbose 2`, which logs every contract and every lemma that VeriFast
  consumes or produces, with the file and line of the declaration, and the function it was verifying at that time. From the log (debug assertions on)
  we took each declaration in `bin/rust` and in the four `-extern_spec` files that was used, and the functions that used it. This is a list of
  uses in the run, not a proof that nothing else is needed. The line numbers are those of the patched VeriFast's files (`bin/rust/...`), which
  `build-verifast.sh` builds.
- **"Used directly by".** The function in whose verification the log shows the use. A use inside one of the proof's own lemmas (for example
  `iter_elems_split`, `init_ref_Iter`) is listed under the lemma. We did not trace those lemmas back to the functions that call them, so a function can
  depend on an item through a lemma without being named here. Not determined.
- **Added, changed, or as in release 26.10.** For each declaration we compared its lines with the lines that `verifast-26.10.patch` adds. "Added"
  means all of the declaration's lines are added by the patch, "changed" that some are, and "as in release 26.10" that none are. This tells which
  text a reviewer of the patch has to read; it is not a judgement of the text.
- **Whether something checks it.** Unless an item says otherwise, nothing checks it: it is trusted text, and VeriFast uses it as it is. A body that
  VeriFast checks on every run is listed separately (section 3).
- **What this page cannot say.** The prover's built-in rules, the unlisted definitions in the `bin/rust` files and VeriFast itself are not
  separately listed; see sections 4 and 5.

## 1. The four `-extern_spec` files

`verify.sh` passes `-extern_spec std=<file>` for each. An extern spec gives VeriFast a contract for a function of `core` or a trait that it
does not specify (or specifies differently). The body of that function is not looked at in this proof.

### `proved_ch17.rsspec`

Contracts of three functions of `<[T]>`. They are supposed to be the contracts that our separate proof for Challenge 17 verifies for the library's
own bodies. That proof is not part of this PR, ran on an earlier build of our VeriFast, and does not yet run unchanged on this one (README,
"Assumptions" 1). So here these are assumptions; nothing in this PR compares them with the contracts of that proof.

- **`<[T]>::split_at_unchecked`.** Given a share of the slice for lifetime `k`, a fraction of the lifetime token and `mid <= len`, returns two
  slices that are shared for `k` too, of lengths `mid` and `len - mid`. Why we believe it: it is the statement that Challenge 17's proof is meant
  to give for `split_at_unchecked`; the std documentation says the same (`mid <= len` is the caller's duty). Not checked here. Used by:
  `ChunksExact::new`, `RChunksExact::new`, `Chunks::next_back`, `RChunks::next`, `RChunks::next_back`.
- **`<[T]>::first_chunk`.** Given a share of the slice, returns `None` if `len < N`, and else `Some(r)` with a share of the array `r` for the same
  lifetime and thread. Why we believe it: the std documentation (`first_chunk` returns `None` only when the slice is shorter than `N`); the same
  remark as above. Used by: `ArrayWindows::next`.
- **`<[T]>::last_chunk`.** The same for the last `N` elements; this one also takes the thread token and gives it back. Used by:
  `ArrayWindows::next_back`.

All three have `on_unwind_ens false`: they are taken not to unwind.

### `proved_split.rsspec`

- **`<[T]>::split_at_mut_unchecked`.** Given a full borrow of the slice for `k`, a fraction of the lifetime token and `mid <= len`, returns
  two slices that are full borrows for `k`, of lengths `mid` and `len - mid`. Why we believe it: the file is the contract that a separate proof
  (`split/verified/lib.rs`, 195 statements) verifies for the library's body, and a script of that proof (`check.bb`) compares the two
  contracts word for word. That proof and script are not part of this PR, so a reviewer of this PR can't run them. Used by:
  `ChunksExactMut::new`, `RChunksExactMut::new`.

### `iter_len.rsspec`

- **`len` of `&mut S`** (`ExactSizeIterator for &mut S`), for the exact-size iterator types of this crate, where the library's body is
  `(**self).len()`. It needs `<S>.exact_len(it, n)` for the iterator `it`, and returns `n` and gives `<S>.len_limits(it)`. The file's comment explains
  that the default `len` of `S` is `size_hint` and an `assert_eq!`, so that if `size_hint` returns `(n, Some(n))` then `len` returns `n`. Why we
  believe it: that argument, for each type `S` that uses it. **What can go wrong:** VeriFast does not check that `exact_len` and
  `len_limits` are what `size_hint` of `S` does; with a wrong definition of either one could prove something false. The file says that
  `bodies/len` proves it for copies of the bodies and that `bodies.bb` compares those copies and the two definitions with `verified/` and upstream.
  None of that is part of this PR. (README: `size_hint` of the four chunk types "isn't checked in this proof".) Used by: `nth_back` of
  `ChunksMut`, `ChunksExactMut`, `RChunksMut` and `RChunksExactMut`.

### `double_ended.rsspec`

- **`DoubleEndedIterator::next_back`** (the trait method). VeriFast's `std` specifications don't declare the trait. The contract is the one
  that they give `Iterator::next`: for a safe method with this signature, given the thread token and the ownership of `*self`, it returns an owned
  `Option<Item>` and the ownership of `*self` again (and nothing on unwind but the same). Why we believe it: it is what the Rust type system says of a
  safe method of this signature; nothing proves that a given `next_back` meets it ("can't be proved", README "Assumptions" 2). Used by:
  `ArrayWindows::nth_back`, through `self.next_back()`. A `next_back` of this crate that has no contract of its own isn't checked against it.

## 2. Trusted specifications in the patched `bin/rust`

These are the lemmas and function contracts of VeriFast's own library files that the run used, and that have no body that VeriFast checks (a
`lem` or a `fn` with only a contract, or a `lem_auto`). VeriFast takes them as true. They are grouped by file. The files carry comments, some of
which give the justification; "std docs" below means that the contract restates what the documentation of the Rust function says and requires.

Definitions (predicates, fixpoints, inductive types, type predicates, `lem_type`s) that the contracts use are not listed one by one. They give the
words their meaning; the trust in them is the trust in the file.

#### `bin/rust/std/lib.rsspec`

- **verifast::unevaluated_constant** (line 15; changed by the patch). A use of a const item is translated to a call of this function, which returns some value of the type and promises nothing about it. Why we believe it: VeriFast's MIR translation; the contract says nothing. Used directly by: ChunksExactMut::nth_back, ChunksMut::nth_back, ChunksMut::nth, RChunksExactMut::nth_back, RChunksExactMut::nth, RChunksMut::nth_back, RChunksMut::nth.
- **hint::assert_unchecked** (line 24; changed by the patch). Requires the condition to be true; the caller must prove it. Why we believe it: std docs: calling it with `false` is undefined behavior. Used directly by: Iter::position, Iter::rposition, IterMut::position, IterMut::rposition.
- **FnMut::call_mut** (line 53; changed by the patch). Calling a closure or function value F through `&mut`, given the thread token and ownership of F and of the arguments, returns an owned result and an owned F; it also says that `fn_called` holds for those values. Why we believe it: Rust's type system: a safe function with this signature keeps ownership discipline (RustBelt's semantic typing of safe functions); `fn_called` is a VeriFast predicate the proof does not use. Used directly by: Iter::fold, Iter::for_each, Iter::position, Iter::rposition, IterMut::fold, IterMut::for_each, IterMut::position, IterMut::rposition.
- **usize::min (Ord::min for usize)** (line 262; changed by the patch). Returns the smaller of the two values. Why we believe it: std docs. Used directly by: Chunks::__iterator_get_unchecked, ChunksMut::nth_back, ChunksMut::__iterator_get_unchecked, ChunksMut::next, Iter::advance_back_by, Iter::advance_by, IterMut::advance_back_by, IterMut::advance_by.
- **usize::checked_add** (line 353; changed by the patch). Returns None if the sum overflows usize, and Some(sum) otherwise. Why we believe it: std docs. Used directly by: ChunksMut::nth_back.
- **usize::checked_mul** (line 359; added by the patch). Returns None if the product overflows usize, and Some(product) otherwise. Why we believe it: std docs. Used directly by: ChunksMut::nth, RChunksExactMut::nth, RChunksMut::nth.
- **usize::unchecked_sub** (line 376; added by the patch). Requires rhs <= self; returns self - rhs. Why we believe it: std docs: overflow is undefined behavior. Used directly by: Chunks::__iterator_get_unchecked, ChunksMut::__iterator_get_unchecked, Iter::next, IterMut::next.
- **usize::unchecked_add** (line 382; added by the patch). Requires self + rhs <= usize::MAX; returns the sum. Why we believe it: std docs: overflow is undefined behavior. Used directly by: Iter::fold, IterMut::fold.
- **usize::saturating_sub** (line 387; changed by the patch). Returns 0 if self < other, and self - other otherwise. Why we believe it: std docs. Used directly by: ArrayWindows::nth_back, RChunks::__iterator_get_unchecked, RChunks::next, RChunksMut::nth_back, RChunksMut::__iterator_get_unchecked, RChunksMut::next, RChunksMut::nth.
- **std::cmp::min for usize (the twin of usize::min)** (line 413; changed by the patch). Returns the smaller of the two values. Why we believe it: std docs. Used directly by: ArrayWindows::nth, ChunksMut::nth.
- **lemma NonZero_usize_limits** (line 483; changed by the patch). A `NonZero<usize>` has a value between 1 and usize::MAX. Why we believe it: The definition of NonZero. Used directly by: Iter::advance_back_by, Iter::advance_by, IterMut::advance_back_by, IterMut::advance_by, Windows::__iterator_get_unchecked.
- **lemma close_NonZero_usize_own** (line 489; added by the patch). Any `NonZero<usize>` value is owned (`own` asks nothing, as for usize). Why we believe it: A `NonZero<usize>` is `Copy` and has no other condition; only `own` is given, not `share`. Used directly by: Iter::advance_back_by, Iter::advance_by, IterMut::advance_back_by, IterMut::advance_by.
- **NonZero::new (usize only)** (line 499; added by the patch). Requires T to be usize; if the result is Some(nz), nz's value is the argument. Says nothing about when the result is None. Why we believe it: std docs. Used directly by: Iter::advance_back_by, Iter::advance_by, IterMut::advance_back_by, IterMut::advance_by.
- **NonZero::get** (line 505; changed by the patch). Returns the value of the NonZero. Why we believe it: std docs. Used directly by: Windows::__iterator_get_unchecked.
- **IS_ZST (T::IS_ZST)** (line 824; changed by the patch). Returns true exactly if size_of::<T>() is 0. Why we believe it: The definition of `SizedTypeProperties::IS_ZST`; VeriFast's MIR translator turns the constant into a call of this function. Used directly by: Iter::is_empty, Iter::len, Iter::advance_back_by, Iter::next_back, Iter::nth_back, Iter::advance_by, Iter::count, Iter::fold, Iter::next, Iter::nth, Iter::position, Iter::rposition, Iter::size_hint, IterMut::is_empty, IterMut::len, IterMut::advance_back_by, IterMut::next_back, IterMut::nth_back, IterMut::advance_by, IterMut::count, IterMut::fold, IterMut::next, IterMut::nth, IterMut::position, IterMut::rposition, IterMut::size_hint, Iter::make_slice, Iter::new, IterMut::as_mut_slice, IterMut::into_slice, IterMut::new; and by the proof's own lemmas and helper functions: Iter::post_inc_start, Iter::pre_dec_end, IterMut::post_inc_start, IterMut::pre_dec_end.
- **mem::replace** (line 854; changed by the patch). Writes src into *dest and returns the old value. Why we believe it: std docs. Used directly by: ChunksExactMut::nth_back.
- **ptr::without_provenance** (line 1130; added by the patch). Returns the pointer with the given address and no provenance. Why we believe it: std docs. Used directly by: Iter::new.
- **ptr::without_provenance_mut** (line 1135; changed by the patch). The same for `*mut T`. Why we believe it: std docs. Used directly by: Iter::next, IterMut::next, IterMut::new.
- **ptr::drop_in_place** (line 1174; as in release 26.10). Given the thread token and ownership of *to_drop, drops it and leaves the place uninitialized. Why we believe it: Upstream VeriFast (unchanged by the patch). Used directly by: Iter::fold, Iter::for_each, Iter::position, Iter::rposition, IterMut::fold, IterMut::for_each, IterMut::position, IterMut::rposition.
- **lemma NonNull_upcast** (line 1241; changed by the patch). Subtyping a `NonNull<T0>` to `NonNull<T1>` does not change its pointer. Why we believe it: Subtyping concerns lifetimes only, which do not exist at run time. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: IterMut_own_mono, IterMut_share_upcast, Iter_own_mono, Iter_share_upcast.
- **lemma init_ref_NonNull** (line 1245; as in release 26.10). Creating a shared reference to a `NonNull<T>` place takes part of the points-to fraction and gives `ref_initialized` and an end token. Why we believe it: Upstream VeriFast (unchanged by the patch); the model of shared references that VeriFast uses. Used directly by: Iter::is_empty, Iter::next_back, IterMut::is_empty, IterMut::next_back.
- **lemma end_ref_NonNull** (line 1249; changed by the patch). Ending that reference gives the fraction back. Why we believe it: As init_ref_NonNull. Used directly by: Iter::is_empty, Iter::next_back, IterMut::is_empty, IterMut::next_back.
- **lemma ptr_place_to_usize** (line 1270; added by the patch). A place that holds a `*T` can be read as a usize, with value the pointer's address. Why we believe it: Reference, type layout: pointers to sized types have the size and alignment of usize. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: end_or_len_open.
- **lemma usize_place_to_ptr** (line 1274; added by the patch). A place that holds a usize can be read as a `*T`, whose address is that usize. Why we believe it: As ptr_place_to_usize. Used directly by: Iter::nth_back, Iter::nth, IterMut::nth_back, IterMut::nth; and by the proof's own lemmas and helper functions: Iter::post_inc_start, Iter::pre_dec_end, IterMut::post_inc_start, IterMut::pre_dec_end.
- **lemma ptr_place_to_NonNull** (line 1280; added by the patch). A place that holds a non-null `*T` holds a `NonNull<T>` with the same pointer. Why we believe it: NonNull is `repr(transparent)` over `*const T`. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: end_or_len_open.
- **lemma NonNull_place_to_ptr** (line 1284; added by the patch). A place that holds a `NonNull<T>` holds the `*T` that it wraps. Why we believe it: As ptr_place_to_NonNull. Used directly by: Iter::nth_back, Iter::nth, IterMut::nth_back, IterMut::nth; and by the proof's own lemmas and helper functions: Iter::post_inc_start, Iter::pre_dec_end, IterMut::post_inc_start, IterMut::pre_dec_end.
- **NonNull::add** (line 1296; added by the patch). Requires count * size_of::<T>() <= isize::MAX and that self + count is within the limits of the pointer's allocation; returns self + count. Why we believe it: std docs (safety section of `NonNull::add`); the bounds are checked against the limits that VeriFast gives a pointer's provenance, as for `*mut T::add`. Used directly by: Iter::fold, Iter::next, IterMut::fold, IterMut::next; and by the proof's own lemmas and helper functions: Iter::post_inc_start, IterMut::post_inc_start.
- **NonNull::sub** (line 1303; added by the patch). The same for subtracting, and the result must not be null; returns self - count. Why we believe it: std docs. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: Iter::pre_dec_end, IterMut::pre_dec_end.
- **NonNull::offset_from_unsigned** (line 1312; added by the patch). Returns the distance in elements between two pointers into the same allocation, when the caller shows the distance; both must be within the limits of their provenance. Why we believe it: std docs. Used directly by: Iter::len, Iter::advance_back_by, Iter::nth_back, Iter::advance_by, Iter::count, Iter::fold, Iter::nth, Iter::position, Iter::rposition, Iter::size_hint, IterMut::len, IterMut::advance_back_by, IterMut::nth_back, IterMut::advance_by, IterMut::count, IterMut::fold, IterMut::nth, IterMut::position, IterMut::rposition, IterMut::size_hint, Iter::make_slice, IterMut::as_mut_slice, IterMut::into_slice.
- **NonNull PartialEq::eq** (line 1324; added by the patch). Needs read access to both NonNull values; if it returns true the two pointers have the same address, and if it returns false their origins (`ref_origin`) differ. Why we believe it: The body in core is `self.as_ptr() == other.as_ptr()`. The `false` case is what the proof uses to tell the end of an iterator from a position inside it. Used directly by: Iter::is_empty, Iter::next_back, Iter::fold, Iter::next, IterMut::is_empty, IterMut::next_back, IterMut::fold, IterMut::next.
- **NonNull::from_ref** (line 1335; added by the patch). Requires the reference to be non-null; returns the same pointer. Why we believe it: std docs: a reference is never null. Used directly by: Iter::new.
- **NonNull::from_mut** (line 1341; added by the patch). The same for a `&mut`. Why we believe it: As from_ref. Used directly by: IterMut::new.
- **NonNull::new_unchecked** (line 1346; changed by the patch). Requires a non-null pointer; returns it as a NonNull. Why we believe it: std docs: a null pointer is undefined behavior. Used directly by: Iter::is_empty, Iter::len, Iter::advance_back_by, Iter::next_back, Iter::nth_back, Iter::advance_by, Iter::count, Iter::fold, Iter::next, Iter::nth, Iter::position, Iter::rposition, Iter::size_hint, IterMut::is_empty, IterMut::len, IterMut::advance_back_by, IterMut::next_back, IterMut::nth_back, IterMut::advance_by, IterMut::count, IterMut::fold, IterMut::next, IterMut::nth, IterMut::position, IterMut::rposition, IterMut::size_hint, Iter::make_slice, IterMut::as_mut_slice, IterMut::into_slice.
- **NonNull::as_ptr** (line 1363; changed by the patch). Returns the wrapped pointer. Why we believe it: std docs. Used directly by: Iter::fold, Iter::next, Iter::nth, IterMut::fold, IterMut::next, IterMut::nth, Iter::make_slice, Iter::new, IterMut::as_mut_slice, IterMut::into_slice, IterMut::new; and by the proof's own lemmas and helper functions: Iter::next_back_unchecked, IterMut::next_back_unchecked.
- **NonNull::cast** (line 1372; changed by the patch). Returns the same pointer at another pointee type. Why we believe it: std docs. Used directly by: Iter::new, IterMut::new.
- **<*mut [T]>::is_empty** (line 1462; added by the patch). Returns whether the raw slice's length is 0. Why we believe it: std docs. Used directly by: ChunksMut::next_back, ChunksMut::next, RChunksMut::next_back, RChunksMut::last, RChunksMut::next.
- **<*mut [T]>::split_at_mut_unchecked** (line 1467; added by the patch). Requires mid <= len, mid * size_of::<T>() <= isize::MAX and the split point within the limits of the allocation; returns two raw slices, the first of length mid at the same pointer and the second of length len - mid at pointer + mid. Does not look at the elements' memory. Why we believe it: std docs. The README says that for a raw slice whose memory has been freed this is still accepted. Used directly by: ChunksMut::next_back, RChunksMut::next_back, RChunksMut::next.
- **<*mut [T]>::split_at_mut** (line 1476; added by the patch). As split_at_mut_unchecked but with the checks of the checked function: it may panic if mid > len, and otherwise returns the same two raw slices. Why we believe it: std docs. Used directly by: ChunksExactMut::next_back, ChunksExactMut::nth_back, ChunksMut::nth_back, ChunksMut::next, ChunksMut::nth, RChunksExactMut::next_back, RChunksExactMut::nth_back, RChunksExactMut::next, RChunksExactMut::nth, RChunksMut::nth_back, RChunksMut::nth.
- **<*mut [T]>::get_unchecked_mut (Range)** (line 1497; added by the patch). Requires the elements to be there (read/write permission) and 0 <= start <= end <= len; returns a raw slice starting at start with length end - start, and gives the elements back. Why we believe it: std docs. Used directly by: RChunksMut::last.
- **slice::from_raw_parts_mut** (line 1705; added by the patch). Takes the elements `data[..len]` and a valid slice pointer; returns a `&mut [T]` of length len at the same address that now holds the elements, and `slice_mut_ends`, the right to end the new slice so that `data` has the elements back. Why we believe it: std docs (the safety section of `from_raw_parts_mut`). Used directly by: ChunksExactMut::__iterator_get_unchecked, ChunksMut::__iterator_get_unchecked, RChunksExactMut::__iterator_get_unchecked, RChunksMut::__iterator_get_unchecked, IterMut::as_mut_slice, IterMut::into_slice.
- **slice::from_raw_parts** (line 1717; added by the patch). Requires the new shared slice to be set up by `precreate_slice_ref` and `slice_ref_initialized`, and a valid slice pointer; returns the slice at the precreated pointer, of length len. Why we believe it: std docs (safety section): the body is `&*slice_from_raw_parts(data, len)`, so the contract is the one of creating the reference. Used directly by: Chunks::__iterator_get_unchecked, ChunksExact::__iterator_get_unchecked, RChunks::__iterator_get_unchecked, RChunksExact::__iterator_get_unchecked, Windows::__iterator_get_unchecked, Iter::make_slice.
- **<[T]>::is_empty** (line 1897; added by the patch). Returns whether the length is 0. Why we believe it: std docs. Used directly by: Chunks::next_back, RChunks::next_back, RChunks::next.
- **<[T]>::index(RangeFrom) (`&v[i..]`)** (line 1933; added by the patch). For a slice given as `whole_slice` (read permission or a share with part of the lifetime's token) returns the sub-slice from start, with start <= len, and splits the permission or the share accordingly. Why we believe it: std docs; the README states that the shared case is only sound where T is a type parameter. Used directly by: ArrayWindows::next, ArrayWindows::nth.
- **<[T]>::index(RangeTo) (`&v[..n]`)** (line 1961; added by the patch). The same for `&v[..end]`. Why we believe it: As the RangeFrom index. Used directly by: ArrayWindows::next_back, ArrayWindows::nth_back.
- **lemma_auto is_valid_layout_size_of_align_of** (line 2622; changed by the patch). The size and alignment of any type form a valid layout. Why we believe it: Rust's layout rules (the size is a multiple of the alignment, at most isize::MAX when rounded up). Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: iter_inv_facts, ptr_add_aligned, subslice_valid.
- **process::abort** (line 3164; changed by the patch). Never returns. Why we believe it: std docs. VeriFast uses it for the division-by-zero path of `%` (with -ignore_unwind_paths the panic path is dropped). Used directly by: Chunks::next_back, ChunksMut::next_back, RChunks::next_back, RChunksMut::next_back, RChunksMut::last, ChunksExact::new, ChunksExactMut::new, RChunksExact::new, RChunksExactMut::new.
- **Option::is_some** (line 3235; changed by the patch). Reads the option; returns whether it is not None. Why we believe it: std docs. Used directly by: ArrayWindows::next_back, ArrayWindows::next.
- **Iterator::next (the trait method)** (line 3752; changed by the patch). A safe `next` on an owned self, with the thread token, returns an owned option, and keeps ownership of self. Why we believe it: Rust's type system: what a safe method with this signature must do. Used directly by: ArrayWindows::nth.

#### `bin/rust/aliasing.rsspec`

- **lemma_auto ref_init_perm_inv** (line 30; as in release 26.10). A pending permission to create a shared reference at p from x implies that p and x have the same origin. Why we believe it: Upstream VeriFast (unchanged by the patch). Used directly by: Iter::is_empty, Iter::next_back, IterMut::is_empty, IterMut::next_back; and by the proof's own lemmas and helper functions: init_ref_readonly_points_to_shared, Iter::as_slice, IterMut_sync, Iter_sync, elem_deref_start, init_ref_Iter, init_ref_IterMut, init_slice_ref_share, open_ref_init_perm_ArrayWindows, open_ref_init_perm_ChunkBy, open_ref_init_perm_ChunkByMut, open_ref_init_perm_Chunks, open_ref_init_perm_ChunksExact, open_ref_init_perm_ChunksExactMut, open_ref_init_perm_ChunksMut, open_ref_init_perm_GenericSplitN, open_ref_init_perm_Iter, open_ref_init_perm_IterMut, open_ref_init_perm_RChunks, open_ref_init_perm_RChunksExact, open_ref_init_perm_RChunksExactMut, open_ref_init_perm_RChunksMut, open_ref_init_perm_RSplit, open_ref_init_perm_RSplitMut, open_ref_init_perm_RSplitN, open_ref_init_perm_RSplitNMut, open_ref_init_perm_Split, open_ref_init_perm_SplitInclusive, open_ref_init_perm_SplitInclusiveMut, open_ref_init_perm_SplitMut, open_ref_init_perm_SplitN, open_ref_init_perm_SplitNMut, open_ref_init_perm_Windows.
- **lemma init_ref_readonly** (line 72; as in release 26.10). Creating a shared read-only reference at p to the place x with a fraction of x's points-to gives that fraction at p, `ref_initialized`, and an end token. Why we believe it: Upstream VeriFast (unchanged by the patch). Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: init_ref_readonly_points_to_shared, Iter::as_slice, init_ref_Iter, init_ref_IterMut.
- **lemma end_ref_readonly** (line 76; as in release 26.10). Ending that reference gives the fraction back to x. Why we believe it: As init_ref_readonly. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: init_ref_readonly_points_to_shared, Iter::as_slice, init_ref_Iter, init_ref_IterMut.
- **create_ref_mut** (line 82; changed by the patch). Creating a `&mut` from the place x moves the points-to from x to the new pointer and gives an end token. Why we believe it: VeriFast's model of `&mut` (with -track_ref_mut); the patch changes it. Used directly by: ArrayWindows::nth_back, ArrayWindows::nth, ChunksExactMut::nth_back, Iter::advance_back_by, Iter::next_back, Iter::nth_back, Iter::advance_by, Iter::nth, Iter::position, Iter::rposition, IterMut::advance_back_by, IterMut::next_back, IterMut::nth_back, IterMut::advance_by, IterMut::fold, IterMut::for_each, IterMut::next, IterMut::nth, IterMut::position, IterMut::rposition, RChunksExactMut::nth; and by the proof's own lemmas and helper functions: Iter::next_back_unchecked, Iter::post_inc_start, Iter::pre_dec_end, IterMut::next_back_unchecked, IterMut::post_inc_start, IterMut::pre_dec_end.
- **lemma end_ref_mut** (line 94; as in release 26.10). Ending a `&mut` (with the end token and the points-to at the new pointer) gives the points-to back to x. Why we believe it: Upstream VeriFast (unchanged by the patch). Used directly by: Iter::nth_back, Iter::nth, IterMut::nth_back, IterMut::nth; and by the proof's own lemmas and helper functions: end_slice_mut, lend_end, lend_end2, Iter::post_inc_start, Iter::pre_dec_end, IterMut::post_inc_start, IterMut::pre_dec_end.
- **lemma end_ref_mut_** (line 98; as in release 26.10). The same with the pointers inferred from the end token. Why we believe it: Upstream VeriFast (unchanged by the patch). Used directly by: ArrayWindows::nth_back, ArrayWindows::nth, ChunksExactMut::nth_back, Iter::advance_back_by, Iter::next_back, Iter::nth_back, Iter::advance_by, Iter::nth, Iter::position, Iter::rposition, IterMut::advance_back_by, IterMut::next_back, IterMut::nth_back, IterMut::advance_by, IterMut::nth, IterMut::position, IterMut::rposition, RChunksExactMut::nth; and by the proof's own lemmas and helper functions: Iter::next_back_unchecked, IterMut::next_back_unchecked.
- **lemma precreate_ref** (line 104; as in release 26.10). Returns a new pointer for a shared reference to x, with a token that the reference is precreated and permission to initialize it. Why we believe it: Upstream VeriFast (unchanged by the patch). Used directly by: Iter::is_empty, Iter::next_back, IterMut::is_empty, IterMut::next_back; and by the proof's own lemmas and helper functions: Iter::as_slice, elem_deref_start.
- **create_ref** (line 129; changed by the patch). Creating a shared reference at a precreated pointer whose `ref_initialized` is available returns that pointer, with the same origin as x. Why we believe it: VeriFast's model of shared references; the patch changes it. Used directly by: Iter::is_empty, Iter::next_back, Iter::fold, Iter::next, Iter::nth, IterMut::is_empty, IterMut::next_back; and by the proof's own lemmas and helper functions: Iter::as_slice, Iter::next_back_unchecked.
- **reborrow_ref** (line 134; changed by the patch). Creating a shared reference from an initialized shared reference returns the same pointer. Why we believe it: VeriFast's model of shared references; the patch changes it. Used directly by: Iter::fold; and by the proof's own lemmas and helper functions: Iter::as_slice.
- **lemma precreate_slice_ref** (line 171; added by the patch). Returns a new pointer for a shared slice of n elements at x, with the token, permission to initialize it and the same address and origin as x. Why we believe it: The slice version of precreate_ref; added by the patch. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: new_slice_begin.
- **create_slice_ref_for_len** (line 192; added by the patch). Makes a shared slice only to take its length (`x.len()`, `x.is_empty()` on a raw pointer or `&mut` to a slice); requires the elements and a valid slice pointer, returns the same slice. Why we believe it: Added by the patch; VeriFast uses it only where the new slice is used for nothing else. Used directly by: ChunksExactMut::new, IterMut::new, RChunksExactMut::new.
- **create_slice_ref_mut** (line 235; added by the patch). `&mut *x` of a raw slice pointer: takes the elements at x, returns a slice of the same length and address that holds them and `slice_mut_ends`. Why we believe it: The contract of `slice::from_raw_parts_mut` for x's address and length; added by the patch. Used directly by: ChunksExactMut::next_back, ChunksExactMut::nth_back, ChunksMut::next_back, ChunksMut::nth_back, ChunksMut::next, ChunksMut::nth, RChunksExactMut::next_back, RChunksExactMut::nth_back, RChunksExactMut::next, RChunksMut::next_back, RChunksMut::nth_back, RChunksMut::last, RChunksMut::next, RChunksMut::nth.
- **reborrow_slice_ref** (line 243; changed by the patch). Creating a shared slice from a shared slice (a reborrow) requires nothing (`req true`) and returns the same slice. Why we believe it: VeriFast's model of reborrowing; the patch changes it. Nothing checks it. Used directly by: ArrayWindows::next_back, ArrayWindows::nth_back, ArrayWindows::next, ArrayWindows::nth, Chunks::next_back, Chunks::__iterator_get_unchecked, ChunksExact::__iterator_get_unchecked, RChunks::next_back, RChunks::__iterator_get_unchecked, RChunks::next, RChunksExact::__iterator_get_unchecked, Windows::__iterator_get_unchecked, ChunksExact::new, Iter::make_slice, Iter::new, RChunksExact::new; and by the proof's own lemmas and helper functions: Iter::as_slice.

#### `bin/rust/list.rsspec`

- **lemma_auto length_nonnegative** (line 39; as in release 26.10). The length of a list is not negative. Why we believe it: Upstream VeriFast. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: slice_borrow_to_mut_part.
- **lemma foreach_split** (line 184; as in release 26.10). `foreach` over a list is `foreach` over its first n elements and the rest. Why we believe it: Upstream VeriFast. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: iter_elems_split.
- **lemma foreach_append** (line 188; as in release 26.10). `foreach` over two lists with the same predicate is `foreach` over the concatenation. Why we believe it: Upstream VeriFast. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: iter_elems_split.

#### `bin/rust/prelude.rsspec`

- **lemma open_tuple_0_own** (line 54; as in release 26.10). Owning `()` gives nothing. Why we believe it: Upstream VeriFast. Used directly by: Iter::for_each, IterMut::for_each.
- **lemma close_tuple_0_own** (line 58; changed by the patch). `()` is owned. Why we believe it: A value of type `()` carries nothing; the patch changes the text. Used directly by: Iter::advance_back_by, Iter::advance_by, IterMut::advance_back_by, IterMut::advance_by, ArrayWindows::next.
- **lemma close_tuple_2_own** (line 83; added by the patch). A pair is owned if both its components are. Why we believe it: The definition of `own` for tuples (the ownership of a product is the product of the ownerships); added by the patch. Used directly by: Iter::fold, Iter::size_hint, IterMut::fold, IterMut::size_hint.
- **lemma close_tuple_1_own** (line 91; added by the patch). The same for a 1-tuple. Why we believe it: As close_tuple_2_own; added by the patch. Used directly by: Iter::for_each, Iter::position, Iter::rposition, IterMut::for_each, IterMut::position, IterMut::rposition.

#### `bin/rust/prelude_core.rsspec`

- **lemma size_align** (line 55; changed by the patch). The size of a type is a multiple of its alignment. Why we believe it: Rust's layout rules; the patch changes the text. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: iter_inv_advance, ptr_add_aligned.
- **lemma mul_mono_l** (line 59; as in release 26.10). x <= y and 0 <= z imply x * z <= y * z. Why we believe it: Integer arithmetic. Upstream VeriFast. Used directly by: Chunks::__iterator_get_unchecked, ChunksExact::__iterator_get_unchecked, ChunksExactMut::__iterator_get_unchecked, ChunksMut::__iterator_get_unchecked, RChunks::__iterator_get_unchecked, RChunksExact::__iterator_get_unchecked, RChunksExactMut::__iterator_get_unchecked, RChunksMut::__iterator_get_unchecked; and by the proof's own lemmas and helper functions: chunks_down_count, chunks_down_index, chunks_up_index, iter_inv_advance, iter_inv_empty, iter_inv_facts, iter_inv_retreat, ptr_add_aligned, subslice_valid.
- **lemma div_rem_nonneg** (line 67; as in release 26.10). For 0 <= D and 0 < d: D = D/d*d + D%d, 0 <= D/d <= D and 0 <= D%d < d. Why we believe it: Integer arithmetic. Upstream VeriFast. Used directly by: ChunksExact::new, ChunksExactMut::new, RChunksExact::new, RChunksExactMut::new; and by the proof's own lemmas and helper functions: chunks_down_count, chunks_down_index, chunks_up_index, last_chunk_fits, ptr_add_aligned.
- **lemma div_rem_nonneg_unique** (line 71; as in release 26.10). If D = d*q + r with 0 <= r < d and 0 <= D then D/d = q and D%d = r. Why we believe it: Integer arithmetic. Upstream VeriFast. Used directly by: ChunksExact::new, ChunksExactMut::new, RChunksExact::new, RChunksExactMut::new; and by the proof's own lemmas and helper functions: align_up_unique, iter_len_eq, last_chunk_fits, ptr_add_aligned.
- **lemma points_to_limits** (line 360; changed by the patch). A points-to chunk has fraction at most 1 (unless the type is zero-sized) and its object is within the limits of the allocation. Why we believe it: VeriFast's memory model; the patch changes the text. Used directly by: ChunksExactMut::nth_back.
- **lemma_auto array_inv** (line 386; as in release 26.10). An array chunk of `count` elements has `count` values, at most isize::MAX bytes, and its start and end within the limits. Why we believe it: Upstream VeriFast. Used directly by: ChunksExactMut::next_back, ChunksExactMut::nth_back, ChunksExactMut::__iterator_get_unchecked, ChunksMut::next_back, ChunksMut::nth_back, ChunksMut::__iterator_get_unchecked, ChunksMut::next, ChunksMut::nth, RChunksExactMut::next_back, RChunksExactMut::nth_back, RChunksExactMut::__iterator_get_unchecked, RChunksExactMut::next, RChunksMut::next_back, RChunksMut::nth_back, RChunksMut::__iterator_get_unchecked, RChunksMut::last, RChunksMut::next, RChunksMut::nth, ChunksExactMut::new, IterMut::as_mut_slice, IterMut::into_slice, IterMut::new, RChunksExactMut::new; and by the proof's own lemmas and helper functions: lend_new_slice_end, slice_borrow_to_mut_part, end_slice_mut, lend_slice_begin, lend_slice_end, elems_borrow_to_slice, elems_fbc_send, iter_elems_one, iter_elems_split, lend_part_begin, lend_part_end, slice_borrow_to_elems.
- **lemma array_split** (line 391; as in release 26.10). An array chunk splits at any offset into the two parts. Why we believe it: Upstream VeriFast. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: iter_elems_split.
- **lemma array_join** (line 404; as in release 26.10). Two adjacent array chunks join into one. Why we believe it: Upstream VeriFast. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: iter_elems_split.
- **lemma ghost_rec_perm_top_weaken** (line 653; as in release 26.10). The permission for ghost recursion at top depth can be lowered to any depth. Why we believe it: Upstream VeriFast (termination of recursive lemmas). Used directly by: Chunks::next_back, RChunks::next_back, RChunks::next, ChunksExact::new, RChunksExact::new; and by the proof's own lemmas and helper functions: elems_fbc_send.
- **lemma ghost_rec_perm_top_unweaken** (line 657; as in release 26.10). Gives the top permission back for that token. Why we believe it: Upstream VeriFast. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: iter.

#### `bin/rust/rust_belt/aliasing.rsspec`

- **reborrow_ref_implicit** (line 6; as in release 26.10). Creating a shared reference from an implicit reborrow whose `ref_initialized` is fractionally borrowed for k returns the same pointer, given a fraction of the lifetime token for k. Why we believe it: Upstream VeriFast. Used directly by: Iter::next_back, Iter::nth_back, Iter::for_each, Iter::next, Iter::nth, Iter::position; and by the proof's own lemmas and helper functions: Iter::next_back_unchecked.

#### `bin/rust/rust_belt/general.rsspec`

- **lemma close_ref_mut_own** (line 228; changed by the patch). A full borrow of the pointee for 'a is ownership of the `&'a mut T`. Why we believe it: RustBelt's definition of the ownership of a mutable reference; the patch changes the text. Used directly by: IterMut::next_back, IterMut::nth_back, IterMut::fold, IterMut::for_each, IterMut::next, IterMut::nth, IterMut::position; and by the proof's own lemmas and helper functions: lend_part_end, open_item_gives_old_post.
- **lemma open_ref_mut_own** (line 233; added by the patch). Ownership of a `&'a mut T` (T sized) is that full borrow. Why we believe it: The converse; added by the patch. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: item_lend_begin.
- **lemma close_ref_own** (line 237; as in release 26.10). Having the thread token and a shared `share` of the pointee gives ownership of the `&'a T`. Why we believe it: RustBelt's definition of the ownership of a shared reference. Upstream VeriFast. Used directly by: Iter::fold, Iter::next, Iter::nth; and by the proof's own lemmas and helper functions: Iter::next_back_unchecked.
- **lemma open_full_borrow_content** (line 241; as in release 26.10). Opening `full_borrow_content` gives the points-to and the ownership of the value. Why we believe it: The definition of the content of a full borrow of T. Upstream VeriFast. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: lend_begin, lend_end, lend_end2, iter_elems_one.
- **lemma close_full_borrow_content** (line 245; as in release 26.10). The converse. Why we believe it: As open_full_borrow_content. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: lend_end, lend_end2, iter_elems_one.
- **lemma with_type_interp** (line 257; as in release 26.10). Runs a lemma that needs the interpretation of the type (`type_interp::<T>()`) given a ghost-recursion permission. Why we believe it: Upstream VeriFast. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: iter.
- **lemma share_mono** (line 264; as in release 26.10). Sharing for k is sharing for any shorter lifetime. Why we believe it: RustBelt: `shr` is monotone in the lifetime. Upstream VeriFast. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: array_share_subtype.
- **lemma init_ref_share** (line 277; changed by the patch). A shared reference made from a shared pointee, with a fraction of the lifetime token, shares the new pointer for the lifetime and fractionally borrows `ref_initialized`. Why we believe it: VeriFast's model of shared references (RustBelt's init_ref); the patch changes the text. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: elem_deref_start, init_slice_ref_share.
- **lemma Send::send** (line 350; as in release 26.10). A value of a Send type that a thread owns can be given to another thread. Why we believe it: The meaning of `Send`. Upstream VeriFast. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: iter.
- **lemma is_Send_slice_ref** (line 359; added by the patch). If `&[T]` is Send then T is Sync. Why we believe it: The only impl of Send for a shared reference is `unsafe impl<T: Sync> Send for &T`, and `[T]` is Sync only if T is. Added by the patch. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: ArrayWindows_send, ChunksExact_send, Chunks_send, RChunksExact_send, RChunks_send.
- **lemma Sync::sync** (line 403; changed by the patch). A value that a Sync type shares for one thread can be shared for another. Why we believe it: The meaning of `Sync`; the patch changes the text. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: array_share_sync.
- **lemma upcast_usize** (line 546; added by the patch). Subtyping does not change a usize. Why we believe it: Subtyping concerns lifetimes only. Added by the patch. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: ChunksExactMut_own_mono, RChunksExactMut_own_mono.
- **lemma share_subtype** (line 569; added by the patch). If T0 is a subtype of T1, sharing at T0 is sharing at T1. Why we believe it: RustBelt's type inclusion (equal size, inclusion of own, inclusion of shr). For a struct with a user-written `.share` the proof obligation is checked; this lemma is the general rule. Added by the patch. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: array_share_subtype.
- **lemma subtype_layout** (line 574; added by the patch). A subtype has the same size and alignment. Why we believe it: Subtyping concerns lifetimes only, which do not exist at run time. Added by the patch. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: Iter_own_mono, Iter_share_upcast, array_share_subtype, slice_share_subtype.
- **lemma points_to_upcast** (line 581; added by the patch). A place that holds v at T0 holds `upcast(v)` at a supertype T1. Why we believe it: As subtype_layout. Added by the patch. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: IterMut_share_upcast, Iter_share_upcast.
- **lemma points_to_downcast** (line 585; added by the patch). The converse. Why we believe it: As points_to_upcast. Added by the patch. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: IterMut_share_upcast, Iter_share_upcast.

#### `bin/rust/rust_belt/lifetime_logic.rsspec`

- **lemma lifetime_inclusion_glb** (line 49; as in release 26.10). If k is included in k1 and in k2 then k is included in their intersection. Why we believe it: RustBelt rule LftL-incl-glb. Upstream VeriFast. Used directly by: IterMut::as_mut_slice.
- **lemma full_borrow_mono** (line 133; as in release 26.10). A full borrow for k is a full borrow for a shorter lifetime k1. Why we believe it: RustBelt rule LftL-bor-shorten. Upstream VeriFast. Used directly by: IterMut::as_mut_slice; and by the proof's own lemmas and helper functions: IterMut_own_mono, mut_part_mono.
- **lemma open_full_borrow** (line 140; as in release 26.10). Given a fraction of the lifetime token, a full borrow of P can be opened: P and a token to close it. Why we believe it: RustBelt rule LftL-bor-acc. Upstream VeriFast. Used directly by: ChunksExactMut::next_back, ChunksMut::next_back, RChunksExactMut::next_back, RChunksMut::next_back, RChunksMut::last, ChunksExactMut::new, IterMut::as_mut_slice, IterMut::new, RChunksExactMut::new, ArrayWindows::next_back; and by the proof's own lemmas and helper functions: slice_borrow_to_elems, slice_borrow_to_mut_part.
- **lemma close_full_borrow** (line 145; as in release 26.10). Closes it again, with P restored, and gives the token fraction back. Why we believe it: RustBelt rule LftL-bor-acc. Upstream VeriFast. Used directly by: ChunksExactMut::next_back, ChunksMut::next_back, RChunksExactMut::next_back, RChunksMut::next_back, RChunksMut::last, ChunksExactMut::new, IterMut::as_mut_slice, IterMut::new, RChunksExactMut::new; and by the proof's own lemmas and helper functions: slice_borrow_to_elems, slice_borrow_to_mut_part.
- **lemma open_full_borrow_strong_** (line 169; as in release 26.10). Opens a full borrow so that it can be closed with a different Q if Q gives back P. Why we believe it: RustBelt rule LftL-bor-acc-strong. Upstream VeriFast. Used directly by: IterMut::as_mut_slice; and by the proof's own lemmas and helper functions: lend_begin, lend_slice_begin.
- **lemma close_full_borrow_strong_** (line 178; as in release 26.10). Closes it with Q, given the context and Q, and a lemma that turns Ctx and Q into P. Why we believe it: RustBelt rule LftL-bor-acc-strong. Upstream VeriFast. Used directly by: IterMut::as_mut_slice; and by the proof's own lemmas and helper functions: lend_end, lend_end2, lend_slice_end.
- **lemma full_borrow_unnest** (line 186; as in release 26.10). A full borrow for k1 of a full borrow for k is a full borrow for their intersection. Why we believe it: RustBelt rule LftL-bor-unnest. Upstream VeriFast. Used directly by: IterMut::as_mut_slice.
- **lemma full_borrow_implies** (line 215; as in release 26.10). If P and P1 imply each other (as lemmas), a full borrow of P is a full borrow of P1. Why we believe it: RustBelt (derived from LftL-bor-idx and LftL-idx-iff). Upstream VeriFast. Used directly by: IterMut::as_mut_slice; and by the proof's own lemmas and helper functions: IterMut_send, elems_borrow_to_slice, iter_elems_one, iter_elems_split, mut_part_send, slice_borrow_to_elems.
- **lemma full_borrow_split** (line 222; as in release 26.10). A full borrow of `P *&* Q` is a full borrow of P and one of Q. Why we believe it: RustBelt rule LftL-bor-split. Upstream VeriFast. Used directly by: IterMut::as_mut_slice; and by the proof's own lemmas and helper functions: iter_elems_split.
- **lemma full_borrow_into_frac** (line 267; as in release 26.10). A full borrow of P can be made a fractured borrow. Why we believe it: RustBelt rule LftL-bor-fracture. Upstream VeriFast. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: init_ref_readonly_points_to_shared.
- **lemma frac_borrow_mono** (line 273; as in release 26.10). A fractured borrow for k is one for a shorter lifetime. Why we believe it: RustBelt rule LftL-fract-shorten. Upstream VeriFast. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: IterMut_share_mono, Iter_share_mono, u32_share_mono.
- **lemma open_frac_borrow** (line 280; as in release 26.10). Opens a fractured borrow: gives some fraction of P and a token to close it. Why we believe it: RustBelt rule LftL-fract-acc. Upstream VeriFast. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: elem_deref_start, open_slice_ref, shared_read.
- **lemma close_frac_borrow** (line 285; as in release 26.10). Closes it. Why we believe it: RustBelt rule LftL-fract-acc. Upstream VeriFast. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: close_slice_ref, elem_deref_end_shared, shared_unread.
- **lemma frac_borrow_implies** (line 295; as in release 26.10). If P and Q imply each other fractionally, a fractured borrow of P is one of Q. Why we believe it: RustBelt rule frac_bor_iff. Upstream VeriFast. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: IterMut_share_upcast, Iter_share_upcast, u32_sync.
- **lemma frac_borrow_lft_incl** (line 311; as in release 26.10). If a fraction of the token for k1 is fractionally borrowed for k, then k is included in k1. Why we believe it: RustBelt rule LftL-incl-fract. Upstream VeriFast. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: init_ref_readonly_points_to_shared.
- **lemma frac_borrow_split** (line 319; as in release 26.10). A fractured borrow of `P *&* Q` is a fractured borrow of P and one of Q. Why we believe it: Not a rule of RustBelt (the file says so); VeriFast's own library. Nothing checks it. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: init_ref_readonly_points_to_shared.
- **lemma frac_borrow_sep** (line 323; as in release 26.10). Fractured borrows of P and of Q give one of `P *&* Q`. Why we believe it: As frac_borrow_split. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: init_ref_readonly_points_to_shared.
- **lemma frac_borrow_implies_scaled** (line 330; changed by the patch). A fractured borrow of `[coef]P` with 0 < coef is a fractured borrow of P. Why we believe it: The patch adds the condition 0 < coef: the file says that without it a negative fraction could be borrowed. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: init_ref_readonly_points_to_shared.
- **lemma open_frac_borrow_strong_** (line 352; as in release 26.10). Opens a fractured borrow so that it can be closed with different content. Why we believe it: RustBelt rule LftL-fract-acc-strong. Upstream VeriFast. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: init_ref_readonly_points_to_shared.
- **lemma close_frac_borrow_strong_** (line 361; as in release 26.10). Closes it. Why we believe it: As open_frac_borrow_strong_. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: init_ref_readonly_points_to_shared.
- **lemma open_full_borrow_strong_m_** (line 412; as in release 26.10). The same as open_full_borrow_strong_ inside an atomic step (mask-aware). Why we believe it: RustBelt/Iris view-shift version. Upstream VeriFast. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: IterMut_share_full, Iter_share_full.
- **lemma close_full_borrow_strong_m_** (line 416; as in release 26.10). The mask-aware closing. Why we believe it: As above. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: IterMut_share_full, Iter_share_full.
- **lemma full_borrow_into_frac_m** (line 458; as in release 26.10). The mask-aware fracturing. Why we believe it: As above. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: IterMut_share_full, Iter_share_full.
- **lemma open_frac_borrow_for_init_ref_lemma** (line 492; as in release 26.10). Opens a fractured borrow in an atomic step, for the proof of init_ref. Why we believe it: Upstream VeriFast. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: init_ref_Iter, init_ref_IterMut.
- **lemma close_frac_borrow_for_init_ref_lemma** (line 500; as in release 26.10). Closes it. Why we believe it: Upstream VeriFast. Used directly by: no function of the 70 (only by the proof's own lemmas, below); and by the proof's own lemmas and helper functions: init_ref_Iter, init_ref_IterMut.

## 3. Lemmas of the patched `bin/rust` that VeriFast proves on every run

These were used too, but they have bodies in the specification files, and VeriFast checks the bodies each time it runs, so they are not trusted
text: `align_up_unique`, `strip_pointer_metadata_field_ptr`, `strip_pointer_metadata_ptr_unsize_array`, `end_slice_mut`, `slice_mut_ends_split`,
`u32_sync`, `u32_share_mono`, `init_ref_readonly_points_to_shared`, `lend_begin`, `lend_end`, `lend_end2`, `lend_slice_begin` and `lend_slice_end`.
What they are proved from is, again, the items in section 2. The lemmas, predicates and functions in `verified/` itself are checked in the same way.

## 4. Automatic lemmas and prover rules

- **`lem_auto` lemmas.** Every `lem_auto` lemma in the loaded `bin/rust` files is available to the prover in every proof, and VeriFast applies it
  without being asked. The files declare these numbers of them: `prelude_core` 29, `list` 13, `general` 21, `aliasing` 4, `mask` 4, `nat` 3,
  `lifetime_logic` 2, `points_to_at_lifetime` 2, `std/lib` 40. The log shows that the run applied the four that are listed in section 2 (`length_nonnegative`,
  `array_inv`, `ref_init_perm_inv` and `is_valid_layout_size_of_align_of`); it does not show uses that go through the prover's own rules, so
  **we could not determine which of the other automatic lemmas the proof relies on.** They are trusted text of the same kind as section 2.
- **The prover's own rules** (the SMT solver and VeriFast's built-in handling of integers, lists and pointers). Part of VeriFast; not listed.

## 5. The patch, by part

`verifast-26.10.patch` is applied to release 26.10 by `build-verifast.sh`, which stops unless the result has the expected Git tree hash, so a
reviewer knows which text is used. It has not been reviewed by VeriFast's maintainers (README, "The changed VeriFast"). Nothing in this PR checks
that the patched parts are right, except that the proof runs on them and that the negative tests (`../iter.rs-negative/`) show that wrong variants of
the proof are refused. Where we say what a wrong part could do, that is the kind of mistake it would be, not a mistake we know of.

| Part | Lines added | What it does | What a reviewer relies on | Depends on it |
|---|---|---|---|---|
| `bin/rust` (specifications, trusted) | 2719 | Contracts of library functions, rules for mutable chunks and raw slices, rules about Rust's types | Section 2 and 4 of this page. Of the declarations that the run used, the lists there say which the patch adds or changes | The functions named in section 2 |
| `src/rust_frontend/vf_mir_exporter`, `vf_mir` | 7913 | Reads more of rustc's output; refuses programs on which VeriFast would be unsound | That the program VeriFast reads is the program rustc compiles | all 70 |
| `src/rust_frontend/vf_mir_translator` | 3455 | Associated types, contracts on trait methods, loops, `-track_ref_mut` | That the translation into VeriFast's language keeps the meaning of the Rust code | all 70 |
| `src/refinement_checker` | 2234 | Compares more than release 26.10 does | That "no refinement errors" means `verified/` does what `original/` does, which is how the proof is tied to the library's text | all 70 |
| the rest of `src` | 2736 | Support for the above in the verifier, and soundness repairs | That the verifier uses the new specifications as they are written | all 70 |

Of the `bin/rust` changes, the next point is stated in the README: for `&v[i..]` and `&v[..n]` of a shared slice the patch changes VeriFast's two contracts to take
either read permission or a shared slice with part of its lifetime's token. A separate proof, not part of this PR, checks the library's bodies for the
shared case with one helper replaced. That case is only sound where `T` is a type parameter, which VeriFast doesn't check; `ArrayWindows` is generic in
`T`. (Those two contracts are the `index` items for `RangeFrom` and `RangeTo` in section 2; they are used by `ArrayWindows::next`, `next_back`, `nth`
and `nth_back`.)

## 6. The flags, and what each gives up

`verify.sh` runs VeriFast with `-skip_specless_fns -ignore_unwind_paths -track_ref_mut` and the four `-extern_spec` files, on
`verified/lib.rs`, twice: with `-C debug-assertions=on -C overflow-checks=on` and with both `off` (and `--edition 2024`; with `VFTARGET` set,
`--target`). The first line of `verified/lib.rs` also says `verifast_options{skip_specless_fns ignore_unwind_paths}`.

- **`-skip_specless_fns`.** VeriFast verifies only the functions that have a contract. The others are not checked for undefined behavior at all; the
  only thing said about them is that `verified/` has the library's text there, which the refinement checker compares. `verify.sh` therefore checks
  that each of the 70 names in `functions.txt` appears as "Verifying function ..." in VeriFast's output. This is the point of "70 of 84": the other
  14 are listed in the README, with the reason for each. Functions of the proof's neighbourhood that have no contract (for example `Windows::next` and
  the functions of `IterMut` that make a `&mut` to an element) are in this class too. The README says what is not claimed for them.
- **`-ignore_unwind_paths`.** The paths on which a function panics are not verified. A call that panics is taken not to unwind, and what happens
  after a panic is not checked. For `new` with chunk size 0 (panics) that case is one of them (README, "What is not proved").
- **`-track_ref_mut`.** VeriFast follows a `&mut` made from another `&mut` or from a raw pointer, which the proof of the mutable iterators needs.
  What it still accepts is in the README, "Assumptions" 3: a raw slice whose memory has been freed is accepted by `split_at_mut_unchecked` of
  `*mut [T]` (as by plain pointer `add`), and a reference to freed memory is accepted when generic code makes it from a raw pointer and when a dead
  reference is borrowed again.
- **No `-allow_dead_code`.** The flag was removed. VeriFast reports no dead code in a function or in a ghost command of the functions it verifies,
  in all four runs (on/off, native/Linux target). (The one place that had dead code was four unreachable ghost branches in the `Iter` arm of `iterator!`;
  they were removed. Contracts of the trusted text and functions that VeriFast skips are not covered by this check.)
- **`ub_checks()`.** VeriFast takes `ub_checks()` to be false, also with debug assertions on, so the test inside `split_at_mut_unchecked` is treated as
  dead code (README, "What is not proved").
- **No `assume`.** There is no `assume`, no `-allow_assume`, no `-trust_fn`, and no assumed function body in `verified/`, other than the library's own
  Kani harnesses (`#[cfg(kani)]`, not compiled).

## 7. How `original/` differs from the library

`original/` is the library's `slice/iter.rs` and `slice/iter/macros.rs`, plus the changes below; `verify.sh` undoes exactly those changes and
checks that the result is the library's file, byte for byte, and that the second `iterator!` arm is a copy of the first. `original-iter.rs.diff` and
`original-macros.rs.diff` show the changes. The refinement checker then compares `verified/` with `original/`.

- **`iter.rs`:** three trait impls that only `core` itself may write (the orphan rule) are left out with `#[cfg(any())]`, and `core`'s own impls are
  used. `#[rustc_diagnostic_item = "SliceIter"]` is a doc comment.
- **`macros.rs`:** `iterator!` has a second copy of its arm, for `IterMut`, and a line that sends `IterMut` to it; the copy is the library's arm word
  for word except for its second line (`@mut struct`), and the first arm now ends with `};`. VeriFast needs the two because `Iter` and `IterMut` have
  different contracts. In `Default`, `(& $( $mut_ )? []).into_iter()` is `$name::new(& $( $mut_ )? [])`, the same call inlined.
- **`lib.rs`** (the same file for `original/` and `verified/`) is the crate root. It supplies what the two files need from the rest of `core`.
  Two stand-ins: `core::array::iter_next_chunk`, which is private to `core` and only called by `next_chunk` (not in the challenge), is a function that
  loops forever and has no contract, so no verified function can call it; and verify-rust-std's additions to `core::ub_checks`, used only by the
  `Invariant` impls (Kani contracts), return `true`. Neither is used by any of the 70 functions. (`lib.rs` also defines the macros of the `safety` crate
  as the identity, as the library does without `cfg(kani)`.)
- **`verified/` against `original/`.** `verified/` adds ghost code and contracts (comments for rustc), and a few written-out forms: the macro
  `nonnull_deref!` (the bodies of `NonNull::as_ref` and `as_mut`, so that VeriFast checks the creation of the reference; the refinement checker
  inlines the originals) and an `unsafe` `make_slice` (marked "VERIFIED COPY" in the file). What the refinement checker accepts as equal is
  therefore part of the trust (section 5).

## 8. Gaps that the README states

Only the ones in the README: VeriFast has known soundness bugs that aren't fixed, in upstream VeriFast and in our changes (README, "Assumptions"
3); the three `-track_ref_mut` cases under section 6; and that the shared `&v[i..]` / `&v[..n]` case is only sound where `T` is a type parameter
(section 5).

## 9. What we could not determine

- Which of the automatic (`lem_auto`) lemmas, apart from the four named, the proof uses through the prover's own rules (section 4).
- Which of the 70 functions depend on a trusted item only through one of the proof's own lemmas (section 0).
- Whether the contracts of `proved_ch17.rsspec` are word for word the ones that Challenge 17's proof verifies on this build (section 1); that proof is
  not part of this PR and does not run unchanged on this build.
- Whether `exact_len` and `len_limits` in `iter_len.rsspec` match what `size_hint` does for the chunk types: the files that compare them are not
  part of this PR (section 1).
