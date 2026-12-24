# What a reviewer has to trust: Challenge 18, `core::slice::iter` (VeriFast)

This page lists what the proof takes as true without checking it. `README.md` says what is proved and how to run it.

The items that belong to this proof come first (sections 1 to 4), then VeriFast's own trusted text (5 to 7), then what we could not find out (8).
Nothing checks an item unless the item says so.

In short:

| What | How much |
|---|---|
| Contracts in this folder for functions of `core` (section 1) | 7 functions, in 4 files; one of them (`split_at_mut_checked`) proved in this folder from another |
| Doubts marked in VeriFast's own files, on rules that this proof uses (section 2) | 4 |
| Lemmas and contracts of VeriFast's library that the proof uses (section 5) | 116: 45 that the patch adds or changes, 71 as in release 26.10 |
| The patch to VeriFast (section 6) | 12309 lines added, 1002 removed; 734 of the added lines are trusted specifications |

## 1. Contracts in this folder

`verify.sh` passes these four files with `-extern_spec`. Each gives VeriFast a contract for a function of `core` whose body this proof doesn't look at.

- **`proved_ch17.rsspec`: `<[T]>::split_at_unchecked`, `first_chunk`, `last_chunk`.** From a shared slice they return the two parts, or the first or last `N`
  elements as an array (`None` only if the slice is shorter than `N`), and they don't unwind. *Why we believe it:* the std documentation says the
  same, and our separate proof for Challenge 17 is meant to prove these contracts for the library's bodies. That proof isn't part of this PR, ran on an
  earlier build of our VeriFast, and doesn't run unchanged on this one. Nothing here compares the contracts with it. *Used by:* `ChunksExact::new`,
  `RChunksExact::new`, `Chunks::next_back`, `RChunks::next`, `RChunks::next_back`; `ArrayWindows::next`, `next_back`.
- **`proved_split.rsspec`: `<[T]>::split_at_mut_unchecked`.** From a mutable slice with `mid <= len` it returns two mutable slices of lengths `mid` and
  `len - mid`. *Why:* the std documentation, and a separate proof for the library's body that isn't part of this PR and that we haven't run on this
  build. *Used by:* `ChunksExactMut::new`, `RChunksExactMut::new`.
- **`proved_split.rsspec`: `<[T]>::split_at_mut_checked`.** From a mutable slice: `None` (and the borrow back) if `len < mid`, else the two mutable
  slices of lengths `mid` and `len - mid`; it never unwinds. *Why:* **proved in this folder** from the contract of `split_at_mut_unchecked` above.
  `proved_split/lib.rs` is the library's function (`library/core/src/slice/mod.rs`) with ghost lines; `verify.sh` verifies it, debug assertions on
  and off, without `-ignore_unwind_paths`, and checks on rustc's tokens that its code (every token but comments, and ghost text is a comment) is
  the library's function, found as an item, and fixed crate lines, nothing else, and that its contract is that of `proved_split.rsspec`,
  comment for comment. *What is still trusted:* that link (the checked copy is what the library compiles, and VeriFast
  gives the call in `verified/` the contract of `proved_split.rsspec`), and the contract of `split_at_mut_unchecked`. *Used by:*
  `ChunksExactMut::next`, and through it `nth`.
- **`iter_len.rsspec`: `len` of `&mut S`** for an exact-size iterator `S`. It returns the number that the proof calls `<S>.exact_len`, and it never
  panics (`on_unwind_ens false`). *Why:* the library's body is `(**self).len()` (`core/src/iter/traits/exact_size.rs:154-156`), and the default `len`
  is `size_hint` and an `assert_eq!(upper, Some(lower))` (lines 116-124); none of the four chunk types overrides `len` (`core/src/slice/iter.rs:1849`,
  2189, 2663, 3020). The premise is that when `<S>.exact_len(it, n)` holds, `size_hint` of `it` returns `(n, Some(n))` **and does not panic**; then
  the `assert_eq!` holds and `len` returns `n` without a panic. For the four chunk types `exact_len` says `0 < chunk_size`, and that is what makes
  "does not panic" true: their `size_hint` is `self.v.len() / self.chunk_size` (`ChunksExactMut`, `core/src/slice/iter.rs:2116-2118`; `RChunksExactMut`,
  2941-2943) or, for a non-empty `v`, `self.v.len().div_ceil(self.chunk_size)` (`ChunksMut`, 1748-1755; `RChunksMut`, 2568-2575). `div_ceil`
  (`core/src/num/uint_macros.rs:3898-3906`) is `self / rhs`, `self % rhs` and, if the remainder is positive, `d + 1`, which can't overflow as
  then `rhs >= 2`. On `usize`, `/` and `%` panic only when the divisor is 0. So with a chunk size that is not 0, `size_hint` does not panic.
  The proof can close `exact_len` only where it knows `0 < chunk_size`: from `own` of `ChunksExactMut` and `RChunksExactMut` (as before), and now from
  `own` of `ChunksMut` and `RChunksMut`, which says it too.
  **A trusted premise of its own: `0 < chunk_size` in `own` of `ChunksMut` and `RChunksMut`.** VeriFast does not check it. Their constructors
  `ChunksMut::new` and `RChunksMut::new` are safe, have no contract here and are skipped (`-skip_specless_fns`); given the contract their type
  implies, they would fail it, because they take any `chunk_size`. The premise rests on reading the library: the constructors are `pub(super)`,
  are called only by `chunks_mut` and `rchunks_mut`, each after `assert!(chunk_size != 0, ...)` (`core/src/slice/mod.rs:1228` and 1778),
  no other code in `core` builds these types (no `Default` or `Clone`, no other struct literal), and no code changes `chunk_size` afterwards.
  For `ChunksExactMut` and `RChunksExactMut` the same fact comes from their `new`, which the proof checks (`chunks_exact_mut` and
  `rchunks_exact_mut` assert it too, at 1319 and 1872).
  **What can go wrong:** VeriFast doesn't check that `exact_len` and `len_limits` in `verified/` are what `size_hint` of `S` does. If one of them were
  wrong, the proof could show something false. Earlier, `exact_len` did not say `0 < chunk_size`; with that text, `on_unwind_ens false` on `len` would
  have let a proof claim that a call with a chunk size of 0 never panics, which is false. *Used by:* `nth_back` of `ChunksMut`, `ChunksExactMut`,
  `RChunksMut` and `RChunksExactMut`. The premise in `own` of `ChunksMut` and `RChunksMut` is also used, without `len`, by `next_back` of
  both and by `RChunksMut::last`, which divide by `chunk_size`.
- **`double_ended.rsspec`: `DoubleEndedIterator::next_back`**, the trait method. It has the contract that VeriFast gives `Iterator::next`: ownership
  in, ownership out. *Why:* it is what Rust's types say of a safe method with this signature. It can't be proved, and a `next_back` in this crate
  without a contract of its own isn't checked against it. *Used by:* `ArrayWindows::nth_back`.

## 2. Doubts that VeriFast's own files mark

VeriFast's specification files have a few comments that say that a rule hasn't been checked, or that something is missing. We went through the files for such
comments (`TODO`, "not checked", "only sound where" and the like). These are the ones on text that this proof uses. The first two are in release 26.10 too.

1. **`reborrow_slice_ref`** (`aliasing.rsspec`, line 228), marked `TODO` at its precondition, which is `true`. It is used when a shared slice is borrowed again
   from a shared slice, and it returns the same slice. The file asks nothing of the caller and doesn't say what is missing. *Used by* 17 verified
   functions: `ArrayWindows::next`, `nth`, `next_back`, `nth_back`; `__iterator_get_unchecked` of `Windows`, `Chunks`, `ChunksExact`, `RChunks` and
   `RChunksExact`; `Chunks::next_back`; `RChunks::next`, `next_back`; `new` of `Iter`, `ChunksExact` and `RChunksExact`; `Iter::make_slice`; and
   `Iter::as_slice`, which is verified but isn't one of the 72.
2. **`open_frac_borrow_for_init_ref_lemma` and `close_frac_borrow_for_init_ref_lemma`** (`rust_belt/lifetime_logic.rsspec`, lines 492 and 500), marked "Not in
   RustBelt; TODO: check soundness!". RustBelt is the published model of Rust's types that most of that file's rules come from; these two
   aren't from it, and we know of no proof of them. *Used by* the proof's lemmas `init_ref_Iter` and `init_ref_IterMut`, that is, wherever a shared reference is made to an `Iter`
   or an `IterMut`.
3. **`slice::from_raw_parts_mut`** (`std/lib.rsspec`, line 1005; the contract is from our patch). Its comment says that VeriFast doesn't check that a `&mut [T]`
   still has its elements when it is borrowed again or moved. *Used by* `__iterator_get_unchecked` of the four mutable chunk iterators,
   `IterMut::as_mut_slice` and `into_slice`. So for these, look by eye at what happens to the new slice: each function returns it, and uses it for nothing
   else.
4. **`&v[i..]` and `&v[..n]`** (`std/lib.rsspec`, lines 1059 and 1087; the contracts are from our patch). The comment says that the case of a shared slice is only
   sound where `T` is a type parameter, and that VeriFast doesn't check that. *Used by* `ArrayWindows::next`, `nth`, `next_back`, `nth_back`, where `T` is a
   type parameter.

Marks that don't concern this proof:

- `frac_borrow_split`, `frac_borrow_implies_scaled`, `open_frac_borrow_strong_` and `close_frac_borrow_strong_` (`lifetime_logic.rsspec`, from line 315) have the same
  "TODO: check soundness!". VeriFast uses them on every run, but only to check one of its own lemmas, `init_ref_readonly_points_to_shared`, which this proof
  doesn't use. `frac_borrow_sep`, next to them, isn't used at all.
- `ub_checks()` is taken to be `false`, with a `TODO` for the other case. No function that this run verifies calls it. It does matter in the separate proof for
  `split_at_mut_unchecked` (section 1), whose body has such a test.

A rule without a mark isn't a rule that somebody has checked: except for the lemmas at the end of section 5, all of section 5 is trusted text.

## 3. The options, and what each gives up

`verify.sh` runs VeriFast on `verified/lib.rs` twice, with debug assertions and overflow checks on and off.

- **`-skip_specless_fns`.** Only functions with a contract are verified. `verify.sh` checks that each of the 72 names in `functions.txt` was. The other 12 functions of
  the challenge, and helpers without a contract, are not checked for undefined behavior; the README lists the 12 with the reasons.
- **`-ignore_unwind_paths`.** What happens after a panic isn't checked, and a failed overflow or `debug_assert!` check counts as an abort. `verify.sh`
  then checks the 70 functions of `unwind-functions.txt` (and the 6 helpers of `unwind-helpers.txt`) without it, one at a time with `-focus` (and
  `-allow_dead_code`, as everything else counts as dead code then); for those 70 this option gives up nothing. Their proofs rely on the `on_unwind_ens`
  of the library contracts they call (section 5), among them the five of "Contracts that say when a call panics" there, and on that of `len` in
  `iter_len.rsspec` (section 1). The 33 of `Iter` and `IterMut` among them need the `T::IS_ZST` fix in the patch (README, "Paths after a panic").
  For the other 2 of the 72 (`fold` of `Iter` and `IterMut`), this option gives up the paths after a panic.
- **`-track_ref_mut`.** VeriFast follows a `&mut` made from another `&mut` or from a raw pointer. The README ("Assumptions" 3) says what it doesn't cover.
- There is no `-allow_assume` or `-trust_fn`, no `-allow_dead_code` outside the focused runs, and no `assume` or assumed body in `verified/`, other than the library's own Kani harnesses, which
  aren't compiled.

## 4. How the verified text relates to the library

`original/` is the library's `slice/iter.rs` and `slice/iter/macros.rs` with the few changes that the README lists. `verify.sh` undoes those changes and checks that
the result is the library's file, byte for byte. The refinement checker then compares `verified/` with `original/`. What to trust here:

- **The refinement checker,** for what it accepts as the same program (section 6). `verified/` writes some forms out, such as `nonnull_deref!` for the bodies
  of `NonNull::as_ref` and `as_mut`, and has a copy of `make_slice` marked "VERIFIED COPY".
- **`lib.rs`,** the crate root, the same file for both. It supplies what the two files need from the rest of `core`. Two parts are stand-ins:
  `core::array::iter_next_chunk`, which is private to `core`, loops forever and has no contract, so that no verified function can call it; and the repository's
  additions to `core::ub_checks`, used only by Kani contracts, return `true`. None of the 72 functions uses either.

## 5. VeriFast's library: what this proof uses

VeriFast takes these lemmas and contracts as true. We made the list from VeriFast's own log (`-verbose 2`, debug assertions on), which names each declaration
as it is used. So it is a list of uses in a run. The numbers are lines in the files under `bin/rust/` that `build-verifast.sh` builds.
"std docs" means that the contract says what the documentation of the Rust function says. "Lemma *x*" under "Used by" is one of the proof's own lemmas.

### Added or changed by the patch (45)

All are added, except the five marked "changed", of which release 26.10 has another form.

**`std/lib.rsspec`: contracts of functions.** We believe these because of the std docs, unless another reason is given.

| Item (line) | What is taken as true | Used by |
|---|---|---|
| `usize::min` (130), `cmp::min` for `usize` (239) | The smaller value | `Iter`, `IterMut`: `advance_by`, `advance_back_by`; `Chunks`, `ChunksMut`: `__iterator_get_unchecked`; `ChunksMut::next`, `nth`, `nth_back`; `ArrayWindows::nth` |
| `usize::checked_mul` (191) | `None` on overflow, else the product | `nth` of `ChunksMut`, `RChunksMut`, `RChunksExactMut` |
| `usize::unchecked_sub` (208), `unchecked_add` (214) | The caller shows that there is no overflow; the exact result | `Iter`, `IterMut`: `next`, `fold`; `Chunks`, `ChunksMut`: `__iterator_get_unchecked` |
| `NonZero::new` for `usize` (325), `NonZero::get` (331) | The value. Nothing is said of when `new` returns `None` | `Iter`, `IterMut`: `advance_by`, `advance_back_by`; `Windows::__iterator_get_unchecked` |
| `ptr::without_provenance` (650) | A pointer with that address and no provenance | `Iter::new` |
| `ptr::without_provenance_mut` (655; changed) | The same, and it never panics (see "Contracts that say when a call panics" below) | `Iter::next`, `IterMut::next`, `IterMut::new` |
| `NonNull::add` (774), `NonNull::sub` (781) | The caller shows that the offset is at most `isize::MAX` bytes and that the result stays inside the allocation | `Iter`, `IterMut`: `next`, `fold`; lemmas `post_inc_start`, `pre_dec_end` |
| `NonNull::offset_from_unsigned` (790) | The distance, which the caller shows, between two pointers inside the allocation | `Iter`, `IterMut`: 10 functions each, and `make_slice`, `as_mut_slice`, `into_slice` |
| `NonNull ==` (802) | `true`: same address. `false`: not the same pointer (their origins differ); nothing is said of the addresses. From the body, `self.as_ptr() == other.as_ptr()` | `Iter`, `IterMut`: `is_empty`, `next`, `next_back`, `fold` |
| `NonNull::from_ref` (813), `from_mut` (819) | The same pointer | `Iter::new`, `IterMut::new` |
| `NonNull::cast` (848; changed) | The same address, and it never panics (see below) | `Iter::new`, `IterMut::new` |
| `<*mut [T]>::is_empty` (939), `<[T]>::is_empty` (1029) | Whether the length is 0 | `next`, `next_back` of `ChunksMut`, `RChunksMut`, `RChunks`; `Chunks::next_back`; `RChunksMut::last` |
| `<*mut [T]>::split_at_mut_unchecked` (944), `split_at_mut` (953) | Two raw slices of lengths `mid` and `len - mid`. The first asks for `mid <= len` and a split point inside the allocation; the second panics instead, and only if `mid > len` (see below). The README ("Assumptions" 3) says what the first doesn't check | The mutable chunk iterators: 14 functions |
| `<*mut [T]>::get_unchecked_mut` with a range (973) | The raw slice `start..end`; the caller has the elements and shows `start <= end <= len` | `RChunksMut::last` |
| `slice::from_raw_parts_mut` (1005; changed) | A `&mut [T]` that holds the elements of `data[..len]`, and the right to give them back. See section 2, item 3 | See section 2 |
| `slice::from_raw_parts` (1017) | A `&[T]` at a pointer that was set up beforehand. The body is `&*slice_from_raw_parts(data, len)`, so this is the rule for creating a reference | `__iterator_get_unchecked` of `Windows`, `Chunks`, `ChunksExact`, `RChunks`, `RChunksExact`; `Iter::make_slice` |
| `&v[i..]` (1059), `&v[..n]` (1087) | The part of the slice; a panic only if `i` or `n` is past the end (see below). See section 2, item 4 | `ArrayWindows`: `next`, `nth`, `next_back`, `nth_back` |

**Contracts that say when a call panics.** Five lines of `std/lib.rsspec` say when a call unwinds (`on_unwind_ens`). In release 26.10 and in
earlier versions of the patch, they said nothing (`true`), or had no such line, so VeriFast had to assume that the call may panic. Each line
says what the library's code does, as we read it (the file and line are in this repository's `library/`):

| Line of `std/lib.rsspec` | What it says | The library's code |
|---|---|---|
| `<*mut [T]>::split_at_mut`, 959: `on_unwind_ens self.len() < mid;` | It panics only if `mid > len` | `core/src/ptr/mut_ptr.rs:1969-1974`: `assert!(mid <= self.len())`, then `split_at_mut_unchecked`. That one's checks are `assert_unsafe_precondition!`, which is `#[rustc_nounwind]` and aborts (`core/src/ub_checks.rs:66-73`); it never unwinds |
| `&v[i..]` (`Index<RangeFrom<usize>>`), 1076: `on_unwind_ens self.len() < index.start &*& ...` | It panics only if `i > len` | `core/src/slice/index.rs:543-552`: `if self.start > slice.len() { slice_index_fail(...) }`, then no other check. `slice_index_fail` (line 39) panics and unwinds |
| `&v[..n]` (`Index<RangeTo<usize>>`), 1104: `on_unwind_ens self.len() < index.end &*& ...` | It panics only if `n > len` | `core/src/slice/index.rs:502-504` calls `(0..self.end).index(slice)`, lines 405-415: it panics (`slice_index_fail`) only if `end > len`, as the start is 0 |
| `ptr::without_provenance_mut`, 658: `on_unwind_ens false;` | It never panics | `core/src/ptr/mod.rs:996-1003`: the body is `mem::transmute(addr)`. `without_provenance` (650), which calls it, already said `false` |
| `NonNull::cast`, 851: `on_unwind_ens false;` | It never panics | `core/src/ptr/non_null.rs:558-561`: `transmute(self.as_ptr() as *mut U)`; `as_ptr` (lines 443-450) is a transmute. The `#[ensures]` on it is for Kani and adds no code otherwise (`contracts/safety/src/runtime.rs:13-15`) |

None of these depends on `T`, or on whether debug assertions or overflow checks are on. They matter only on the paths after a panic. *Used by:*
the callers listed in the rows above; with them, `ChunksMut::next`, `nth`; `ChunksExactMut::next_back`; `ArrayWindows::next`, `next_back`;
`RChunksMut::nth`; `RChunksExactMut::next`, `nth`, `next_back`; and `next` and `new` of `Iter` and `IterMut` are proved never to panic
(`on_unwind_ens false`), and `position` of `Iter` and `IterMut` is checked after a panic. The negative tests plant a `panic!()` in each of those
13 functions and check that it is refused (README, "Negative tests").

`len` of `&mut S` (`iter_len.rsspec`, section 1) now says `on_unwind_ens false` too, which is true because `exact_len` says `0 < chunk_size`
(section 1 gives the code). With it, `nth_back` of `ChunksMut`, `ChunksExactMut`, `RChunksMut` and `RChunksExactMut` are proved never to panic;
the negative tests plant a `panic!()` in each of these 4 as well. `next_back` of `ChunksMut` and `RChunksMut`, and `RChunksMut::last`, divide
by `chunk_size`, which `own` says is not 0 (section 1): they are proved never to panic, and the negative tests plant a `panic!()` in each of these 3.

**Lemmas and reference rules**

| Item (file, line) | What is taken as true, and why | Used by |
|---|---|---|
| `close_NonZero_usize_own` (`std/lib`, 315) | Any `NonZero<usize>` value is owned: it is `Copy` and owns nothing | `Iter`, `IterMut`: `advance_by`, `advance_back_by` |
| `ptr_place_to_usize` (`std/lib`, 748), `usize_place_to_ptr` (752) | A place with a `*T` can be read as a `usize`, its address, and the other way round: the Rust Reference gives them the same size and alignment. Nothing is said of provenance | `Iter`, `IterMut`: `nth`, `nth_back`; lemmas `end_or_len_open`, `post_inc_start`, `pre_dec_end` |
| `ptr_place_to_NonNull` (758), `NonNull_place_to_ptr` (762) | A place with a non-null `*T` holds a `NonNull<T>`, and the other way round: `NonNull` is `repr(transparent)` | The same |
| `precreate_slice_ref` (`aliasing`, 156) | Sets up the pointer of a new shared slice: the rule for a single value, for slices | Lemma `new_slice_begin` |
| `create_slice_ref_for_len` (`aliasing`, 177) | A shared slice that is made only to read its length is the same slice; the caller has the elements | `new` of `IterMut`, `ChunksExactMut`, `RChunksExactMut` |
| `create_slice_ref_mut` (`aliasing`, 220) | `&mut *x` of a raw slice: as `from_raw_parts_mut` | The mutable chunk iterators: 16 functions |
| `promoted_empty_array_ref` (`aliasing`, 92; new) | `&mut []` (rustc's promoted empty array; only the translator calls it) is non-null, aligned for `T` and within the limits of its provenance, and gives no permission: Rust's validity rule for references, and a pointer to the start of a zero-sized allocation is in bounds | Every `self.v = &mut []` of the mutable chunk iterators (via `mut_rest`, which now keeps that the pointer is valid for an empty slice); `ChunksExactMut::next` relies on it after `nth` |
| `close_tuple_1_own` (`prelude`, 51), `close_tuple_2_own` (47) | A tuple is owned if its parts are: the definition of ownership of tuples | `Iter`, `IterMut`: `fold`, `size_hint`, `for_each`, `position`, `rposition` |
| `points_to_limits` (`prelude_core`, 260; changed) | Memory that one has lies inside its allocation, and one has at most all of it: VeriFast's memory model | `ChunksExactMut::nth_back` |
| `close_ref_mut_own` (`rust_belt/general`, 193; changed), `open_ref_mut_own` (198) | Owning a `&'a mut T` is having a full borrow of the `T` for `'a`: RustBelt's definition | `IterMut`: 7 functions; lemmas `lend_part_end`, `open_item_gives_old_post`, `item_lend_begin` |
| `is_Send_slice_ref` (`general`, 324) | If `&[T]` is `Send` then `T` is `Sync`: the only such impl is `unsafe impl<T: Sync> Send for &T` | The `Send` lemmas of `ArrayWindows`, `Chunks`, `ChunksExact`, `RChunks`, `RChunksExact` |
| `upcast_usize` (`general`, 389), `share_subtype` (400), `subtype_layout` (405), `points_to_upcast` (412), `points_to_downcast` (416) | A type and its subtype differ only in lifetimes, so they have the same layout and values, and what is shared at one is shared at the other: RustBelt's type inclusion | The variance lemmas of `Iter`, `IterMut`, `ChunksExactMut`, `RChunksExactMut`, arrays and slices |

### As in release 26.10 (71)

- **`std/lib.rsspec`:** `verifast::unevaluated_constant` (15), `hint::assert_unchecked` (24), `FnMut::call_mut` (46), `usize::checked_add` (185), `usize::saturating_sub`
  (219), `NonZero_usize_limits` (309), `T::IS_ZST` (461), `mem::replace` (485), `ptr::drop_in_place` (665), `NonNull_upcast` (719),
  `init_ref_NonNull` (723), `end_ref_NonNull` (727), `NonNull::new_unchecked` (824), `NonNull::as_ptr` (839), `is_valid_layout_size_of_align_of`
  (1282), `process::abort` (1804), `Option::is_some` (1865), `Iterator::next` (2333).
- **`aliasing.rsspec`:** `ref_init_perm_inv` (30), `init_ref_readonly` (72), `end_ref_readonly` (76), `create_ref_mut` (82), `end_ref_mut` (94), `end_ref_mut_` (98),
  `precreate_ref` (104), `create_ref` (114), `reborrow_ref` (119), `reborrow_slice_ref` (228; section 2, item 1).
- **`list.rsspec`:** `length_nonnegative` (39), `foreach_split` (184), `foreach_append` (188). **`prelude.rsspec`:** `open_tuple_0_own` (37), `close_tuple_0_own` (41).
- **`prelude_core.rsspec`:** `size_align` (55), `mul_mono_l` (59), `div_rem_nonneg` (67), `div_rem_nonneg_unique` (71), `array_inv` (286), `array_split` (291), `array_join`
  (304), `ghost_rec_perm_top_weaken` (514), `ghost_rec_perm_top_unweaken` (518).
- **`rust_belt/aliasing.rsspec`:** `reborrow_ref_implicit` (6).
- **`rust_belt/general.rsspec`:** `close_ref_own` (202), `open_full_borrow_content` (206), `close_full_borrow_content` (210), `with_type_interp` (222), `share_mono` (229),
  `init_ref_share` (242), `Send::send` (315), `Sync::sync` (368).
- **`rust_belt/lifetime_logic.rsspec`,** the rules for lifetimes and borrows: `lifetime_inclusion_glb` (49), `borrow` (122; lemma `mut_rest_to_part`, for an empty part), `full_borrow_mono` (133), `open_full_borrow` (140), `close_full_borrow`
  (145), `open_full_borrow_strong_` (169), `close_full_borrow_strong_` (178), `full_borrow_unnest` (186), `full_borrow_implies` (215), `full_borrow_split` (222),
  `frac_borrow_mono` (273), `open_frac_borrow` (280), `close_frac_borrow` (285), `frac_borrow_implies` (295), `frac_borrow_lft_incl` (311),
  `open_full_borrow_strong_m_` (412), `close_full_borrow_strong_m_` (416), `full_borrow_into_frac_m` (458), `open_frac_borrow_for_init_ref_lemma` (492) and
  `close_frac_borrow_for_init_ref_lemma` (500; section 2, item 2).

### Also trusted, and not listed one by one

- **Definitions.** The predicates, functions and types that the contracts are written with.
- **Automatic lemmas.** VeriFast may apply any `lem_auto` lemma of the files it loads without being asked. The files have 95 of them. The log shows four
  (`length_nonnegative`, `array_inv`, `ref_init_perm_inv`, `is_valid_layout_size_of_align_of`), but not those that work as rules inside the prover.

### Proved on every run, so not trusted

`end_slice_mut`, `slice_mut_ends_split`, `lend_begin`, `lend_end`, `lend_end2`, `lend_slice_begin` and `lend_slice_end`, which this proof uses, have bodies that
VeriFast checks on every run. So have the lemmas in `verified/`.

## 6. VeriFast and the patch

The proof relies on VeriFast (release 26.10), its SMT solver, and `verifast-26.10.patch`. `build-verifast.sh` stops unless the patched source has the expected Git tree
hash, so it's certain which text is used. VeriFast's maintainers haven't reviewed the patch. Nothing in this PR checks that it is right; the negative tests
(`../iter.rs-negative/`) show that 32 wrong variants of the code are refused on this build.

| Part of the patch | Lines added | What a reviewer relies on |
|---|---|---|
| `bin/rust` (specifications) | 734 | The contracts and lemmas of section 5 |
| `src/rust_frontend/vf_mir_exporter`, `vf_mir` | 5433 | The program that VeriFast reads is the one that rustc compiles |
| `src/rust_frontend/vf_mir_translator` | 2450 | The translation into VeriFast's language keeps the meaning of the Rust code |
| `src/refinement_checker` | 1380 | "No refinement errors" means that `verified/` does what `original/` does |
| the rest of `src` | 2312 | The verifier uses the specifications as they are written |

All 72 functions depend on each part of `src`.

## 7. Known gaps in VeriFast

This VeriFast has known soundness bugs that aren't fixed, in upstream VeriFast and in our changes; see the README, "Assumptions" 3. The patch is also a cut-down
version of our full one (README, "The changed VeriFast"). We left a soundness repair out only where, as far as we could see, it concerns something that this
proof doesn't use. That is our reading of the repairs and of the log, not something that a script in this PR checks.

## 8. What we could not determine

- Which automatic lemmas, apart from the four in section 5, the proof relies on.
- Which of the 72 functions depend on an item only through one of the proof's own lemmas.
- Whether the rules in section 2, items 1 and 2, can be derived from RustBelt's model.
- Whether the contracts in `proved_ch17.rsspec` are word for word those of Challenge 17's proof, and whether `exact_len` and `len_limits` in `verified/` match
  the value that `size_hint` returns for the chunk types. The files that would show this aren't part of this PR. (That `size_hint` doesn't panic when
  `0 < chunk_size` is read off the library's code in section 1, not checked by a tool.)
