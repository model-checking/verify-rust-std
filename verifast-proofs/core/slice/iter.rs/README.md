# Challenge 18: the iterators of `core::slice` (VeriFast) — PARTIAL, 72 of 84 functions

`original/` is the library's `slice/iter.rs` and `slice/iter/macros.rs`, with the changes listed below ("How `original/` differs from the
library"); `verify.sh` checks that there are no others. `verified/` is the copy that VeriFast verifies. The refinement checker shows that
`verified/` refines `original/`. `lib.rs` supplies what the files need from the rest of `core`.

**This is a partial solution: 72 of the 84 functions in the challenge's tables, as they apply to today's library, are verified** (see "Counting").
The others are listed under "What is not proved".

## What is proved
For slices of any length and any element type `T` (no monomorphization), with debug assertions and overflow checks on, and with both off
(3420 statements, 0 errors). 70 of the 72 are also checked on the paths after a panic (see "Paths after a panic"):

| Part | Functions |
|---|---|
| 1, `Iter` (16) | `make_slice`, `len`, `is_empty`, `next`, `size_hint`, `count`, `nth`, `advance_by`, `last`, `fold`, `for_each`, `position`, `rposition`, `next_back`, `nth_back`, `advance_back_by` |
| 1, `IterMut` (15 of 16) | the same, except `make_slice` (not proved; `IterMut` has one too, from the same macro) |
| 2, unsafe `__iterator_get_unchecked` (9) | `Windows`, `Chunks`, `ChunksMut`, `ChunksExact`, `ChunksExactMut`, `RChunks`, `RChunksMut`, `RChunksExact`, `RChunksExactMut`: each with a written safety contract |
| 2, safe (32) | `new` of `Iter`, `IterMut`, `ChunksExact`, `ChunksExactMut`, `RChunksExact`, `RChunksExactMut`; `IterMut::into_slice`, `as_mut_slice`; `Chunks::next_back`; `ChunksMut::next`, `nth`, `next_back`, `nth_back`; `ChunksExactMut::next`, `nth`, `next_back`, `nth_back`; `RChunks::next`, `next_back`; `RChunksMut::next`, `nth`, `last`, `next_back`, `nth_back`; `RChunksExactMut::next`, `nth`, `next_back`, `nth_back`; `ArrayWindows::next`, `nth`, `next_back`, `nth_back` |

`functions.txt` names the 72 as VeriFast does, and `verify.sh` checks that VeriFast verifies each of them. The safe functions are proved free of
undefined behavior for any call that their Rust types allow.

The invariant of `ChunksExactMut` also says that the part still iterated is a whole number of chunks (`v.len() % chunk_size == 0`):
`new`, `next`, `nth`, `next_back` and `nth_back` are proved to keep it, with four lemmas at the end of `verified/slice/iter.rs`.

`ChunksExactMut::next` calls `<[T]>::split_at_mut_checked`, whose contract (in `proved_split.rsspec`) is proved in this folder for the library's
body: `proved_split/lib.rs` (see "Assumptions" 1). Its body in `verified/` is the library's `split_at_mut_checked(...).map(|(chunk, rest)| ...)` with
the closure written out, in the form in which the refinement checker inlines `Option::map`: the capture `&mut self.v`, the tuple bound first,
and the reborrow of the chunk. When nothing is left, `nth` sets `self.v = &mut []`; what the iterator owns then still says that the pointer is
valid for an empty slice (`mut_rest`), which this VeriFast knows of `&mut []` (see "The changed VeriFast"), so that `next` can make `&mut *self.v`
again.

## Counting
The challenge's Part 2 table lists `ChunksExact` twice and names `ArrayChunks` and `ArrayChunksMut`, which are no longer in `slice/iter.rs`. We
count the ten types that have `__iterator_get_unchecked` today, reading the second `ChunksExact` as `ChunksExactMut` and counting `ArrayWindows`
in place of the two that are gone. Part 1 has 32 functions for `Iter` and `IterMut` (16 each, `make_slice` included) and 8 for the `SplitN` family;
Part 2 has 10 unsafe and 34 safe ones: 32 + 8 + 10 + 34 = 84.

## What is not proved (12)
- **From the challenge's tables:** `IterMut::make_slice`; `next` and `size_hint` of `SplitN`, `RSplitN`, `SplitNMut` and `RSplitNMut`
  (`forward_iterator!`); `Split::next` and `next_back`; and `ArrayWindows::__iterator_get_unchecked`.
- **Why not `ArrayWindows::__iterator_get_unchecked`.** Its body is `&*self.v.as_ptr().add(idx).cast_array()`. VeriFast has no specification of
  `<*const T>::cast_array` (for raw pointers it knows `add` and `cast` of `NonNull`, not this), and the specification language cannot declare
  methods of `*const T` (only of `*const [T]` and `*mut [T]`), so a contract can't be proved here without changing VeriFast and adding trusted text.
  The function keeps the library's body and has no contract here; `-skip_specless_fns` skips it, and it isn't in `functions.txt`.
- **The results beyond safety.** The contracts don't say that a function returns the right elements; only the refinement check against the
  original does.
- **Paths after a panic, for 2 of the 72 functions** (see "Paths after a panic"). The whole-crate run has `-ignore_unwind_paths`, which also
  treats a failed overflow or `debug_assert!` check as an abort: for these 2, "overflow checks on" does not show that no overflow happens.
- **The `ub_checks()` test inside `split_at_mut_unchecked`.** VeriFast takes `ub_checks()` to be false, so it treats the test as dead code, also
  with debug assertions on.
- **`size_hint` of the four chunk types** is called by `len` (see assumption 1) and isn't checked in this proof: neither the number it returns
  nor that it doesn't panic.

## Paths after a panic
`verify.sh` also runs VeriFast without `-ignore_unwind_paths` on the 70 functions of `unwind-functions.txt`, one at a time (`-focus`, so
`-allow_dead_code` there): every path on which a call, an overflow check or a division panics is checked against the function's
`on_unwind_ens`, and against what Rust's types ask of a safe function after a caught panic (`*self` still a valid iterator, the tokens back).
Debug assertions and overflow checks on and off. The six unsafe helpers of `Iter` and `IterMut` in `unwind-helpers.txt` (`next_back_unchecked`,
`post_inc_start`, `pre_dec_end`; not among the 72) have `on_unwind_ens false` too, which the functions that call them rely on, and are checked
in the same way.

**The 33 functions of `Iter` and `IterMut` among the 70 need a VeriFast fix that the patch includes.** Without it, VeriFast cannot verify
`if T::IS_ZST` without `-ignore_unwind_paths` ("Type mismatch. Actual: fn_outcome<bool>. Expected: bool."): it used the outcome of the call
`std::mem::IS_ZST::<T>()` as its value. The fix takes the call's result, which is sound because that call's contract says it never panics.

**Five contracts of `bin/rust/std/lib.rsspec` say when a call panics** (`on_unwind_ens`): `<*mut [T]>::split_at_mut` only if `mid > len`; `&v[i..]`
and `&v[..n]` only if `i` or `n` is past the end; `std::ptr::without_provenance_mut` and `NonNull::cast` never. That is what the library's code
does; `TRUSTED-BASE.md` (section 5, "Contracts that say when a call panics") gives the code for each. Before, they didn't say, so VeriFast
had to assume that each call may panic.

| After a panic | Functions |
|---|---|
| Never panics (`on_unwind_ens false`) (56) | `__iterator_get_unchecked` of `Windows`, `Chunks`, `ChunksMut`, `ChunksExact`, `ChunksExactMut`, `RChunks`, `RChunksMut`, `RChunksExact`, `RChunksExactMut`; `RChunks::next`; `ChunksMut::next`, `nth`, `next_back`, `nth_back`; `ChunksExactMut::next`, `nth`, `next_back`, `nth_back`; `RChunksMut::next`, `nth`, `last`, `next_back`, `nth_back`; `RChunksExactMut::next`, `nth`, `next_back`, `nth_back`; `ArrayWindows::next`, `next_back`; of both `Iter` and `IterMut`: `new`, `len`, `is_empty`, `next`, `size_hint`, `count`, `nth`, `advance_by`, `last`, `next_back`, `nth_back`, `advance_back_by`; `Iter::make_slice`; `IterMut::into_slice`, `as_mut_slice` |
| Panics only if `chunk_size` is 0 (6); then `next_back` leaves the iterator as it was, and `new` gives back what it was given | `new` of `ChunksExact`, `ChunksExactMut`, `RChunksExact`, `RChunksExactMut`; `next_back` of `Chunks` and `RChunks` |
| Calls a closure, which may panic (6); then the tokens are back, and `position` and `rposition` leave a valid iterator with no more elements than at the start, `for_each` hands back the iterator (its `safety_proof` drops it) | `for_each`, `position` and `rposition` of `Iter` and `IterMut` |
| Calls a trait method whose contract may unwind (2); then the token is back and `*self` is a valid iterator, once the reborrow of `*self` has ended (see below) | `nth` and `nth_back` of `ArrayWindows` |

`ArrayWindows::nth` and `nth_back` end with `self.next()` (`self.next_back()`), which VeriFast checks against the contract of the trait
method (`Iterator::next` in VeriFast's `std` library; `next_back` in `double_ended.rsspec`). That contract may unwind, even though
`ArrayWindows::next` itself never panics. After the call `*self` is back only once `end_ref_mut_` ends the reborrow of `*self` made for
it, which is ghost code, and VeriFast runs none on the path after a panic. So the two contracts hand back the reborrow's end token and the
reborrowed iterator on both paths (`ens` and `on_unwind_ens`), and each `safety_proof` ends the reborrow after `call()`, which VeriFast
runs on both paths: that checks the function against what Rust's types ask of it, also after a panic. Before the call the two cut the
slice with `&v[idx..]` (`&v[..idx]`), with `idx` at most the length (`min`, `saturating_sub`), so that cannot panic.

The four `nth_back` of the mutable chunk types call `len` (`iter_len.rsspec`), whose contract says that it never panics. That is true because
what the proof knows of such an iterator (`exact_len`, and `own` of all four types) says that `chunk_size` is not 0, which `chunks_mut` and
the three other constructors assert; `size_hint` divides by it (`TRUSTED-BASE.md`, section 1, gives the code). `split_at_unchecked`,
`first_chunk`, `min` and the other library functions that these functions call have contracts that say they never panic.
`next_back` of `ChunksMut` and `RChunksMut`, and `RChunksMut::last`, divide by `chunk_size` (`n % s`); `last` opens `own` first, which says
that `chunk_size` is not 0, and the two `next_back` ask for `0 < chunk_size` in their precondition, which their `safety_proof` gets from `own`.

Not checked after a panic (2):
- **`fold` of `Iter` and `IterMut`.** `fold` gives each element to the closure as a reference made in the call's argument: the fraction of the
  token of 'a lent to it (`Iter`), or the half of the iterator's field that the loop holds (`IterMut`), can be given back only after the call.
  The way used for `ArrayWindows` (put what is left in a predicate before the call, end it in the `safety_proof`) gets `Iter::fold` past the
  token, but not past its by-value parameter `self`: after a panic in the loop VeriFast frees `self` from a closed points-to chunk, which
  needs ghost code there, while the call's argument reads the field `self.ptr` and so needs it open. It needs ghost code on the path after a
  panic, or the body changed.

## Assumptions
`TRUSTED-BASE.md` lists everything that a reviewer has to trust, item by item: the four `-extern_spec` files, the trusted specifications of `bin/rust`
that the run uses (with the functions that use each), the parts of the patch, the options and what each gives up, and how `original/` differs.

1. **Contracts of three library functions that this PR doesn't prove,** passed to VeriFast with `-extern_spec`:
   - `proved_ch17.rsspec`: `<[T]>::split_at_unchecked`, `first_chunk` and `last_chunk`. Our separate proof for Challenge 17 verifies these
     contracts for the library's bodies; it isn't part of this PR.
     (That proof ran on an earlier build of our VeriFast and does not yet run unchanged on this one.)
   - `proved_split.rsspec`: `<[T]>::split_at_mut_unchecked`, used by the two `new` of the exact chunk iterators. A separate proof verifies it
     for the library's body (195 statements); it isn't part of this PR either.
     The same file has the contract of `<[T]>::split_at_mut_checked`, used by `ChunksExactMut::next`. That one **is** proved here, from the one of
     `split_at_mut_unchecked`: `proved_split/lib.rs` is the library's function with ghost lines added, and `verify.sh` verifies it (104 statements,
     debug assertions on and off, also on the paths after a panic) and checks, on rustc's tokens (`rust-tokens.awk`, `rust-fn.awk`), that
     its code, every token that is not a comment (ghost text is a comment, wherever it is on a line), is the function of
     `library/core/src/slice/mod.rs` (found as an item, not by a text match) and a fixed set of crate lines and nothing else, and that its
     contract is that of `proved_split.rsspec`, comment for comment, followed by nothing but a `safety_proof`. What is trusted for it is that link
     (the copy is the library's body and its contract is the one VeriFast uses), and the contract of `split_at_mut_unchecked`.
   - `iter_len.rsspec`: `len` of `&mut S` for an exact-size iterator `S`, which the library implements as `(**self).len()` and, for these
     types, by the default `len` over `size_hint`: it returns the number that the proof calls `exact_len`, and never panics, as `exact_len`
     says that the chunk size is not 0 (`size_hint` divides by it). The file explains the reasoning; `TRUSTED-BASE.md` gives the library code.
2. **Contracts of library functions** in VeriFast's `bin/rust/std/lib.rsspec`, and the rules for mutable chunks and raw slices in this VeriFast,
   which VeriFast takes as true.
   - **`&v[i..]` and `&v[..n]` of a shared slice,** used by the four `ArrayWindows` functions. The patch changes VeriFast's two contracts so
     that they take either read permission (the old text) or a shared slice with part of its lifetime's token. For the shared case a separate
     proof checks the library's bodies, with one helper replaced; it isn't part of this PR. That case is only sound where `T` is a type parameter,
     which VeriFast doesn't check; `ArrayWindows` is generic in `T`.
   - **When five library functions panic:** `<*mut [T]>::split_at_mut`, `&v[i..]`, `&v[..n]`, `std::ptr::without_provenance_mut` and
     `NonNull::cast` (see "Paths after a panic"). These five lines are trusted text; `TRUSTED-BASE.md` shows the library's code for each.
   - `double_ended.rsspec`: `DoubleEndedIterator::next_back`, which VeriFast's specifications don't declare, used by `ArrayWindows::nth_back`.
     It has the contract that VeriFast gives `Iterator::next`, and can't be proved. A `next_back` of this crate without a contract of its own
     isn't checked.
   - `ArrayWindows::new` has no contract; what an `ArrayWindows` owns says that `N` is at least 1, as `<[T]>::array_windows` ensures.
3. **VeriFast and its refinement checker.** This VeriFast has known soundness bugs that aren't fixed, in upstream VeriFast and in our changes.
   `-track_ref_mut` makes VeriFast follow a `&mut` made from another `&mut` or a raw pointer; a raw slice whose memory has been freed is
   still accepted by `split_at_mut_unchecked` of `*mut [T]`, as by plain pointer `add`. A reference to freed
   memory is also still accepted when generic code makes it from a raw pointer, and when a dead reference is borrowed again.

There is no `assume` and no assumed function body in `verified/`, other than the library's own Kani harnesses (`#[cfg(kani)]`, not compiled).

## How `original/` differs from the library
Shown in `original-iter.rs.diff` and `original-macros.rs.diff`. `verify.sh` undoes exactly these changes and checks that the result is the
library's file, byte for byte.
- **`iter.rs`:** three trait impls that only `core` itself may write (the orphan rule) are left out with `#[cfg(any())]`; `core`'s own impls are
  used. `#[rustc_diagnostic_item = "SliceIter"]` becomes a doc comment.
- **`macros.rs`:**
  - `iterator!` has a second copy of its arm, for `IterMut`, and one line that sends `IterMut` to it. The copy is the library's arm word for
    word, except its second line (`@mut struct`); `verify.sh` checks this. The first arm now ends with `};`, as another arm follows. VeriFast needs the two because `Iter` and `IterMut` have
    different contracts.
  - In `Default`, `(& $( $mut_ )? []).into_iter()` is `$name::new(& $( $mut_ )? [])`, the same call inlined.

## Run
**This proof uses a changed VeriFast**: release 26.10 plus `verifast-26.10.patch` (see "The changed VeriFast"). To build it and check everything, on
Linux (x86_64) or macOS (arm64), in this folder:

```
bash build-verifast.sh ~/vf-ch18 && PATH=~/vf-ch18/bin:$PATH VFTARGET=aarch64-unknown-linux-gnu bash verify.sh
```

`.github/workflows/verifast-challenge-18.yml` runs the same two scripts, and then the negative tests (next section). The options for VeriFast:
`-skip_specless_fns`, `-ignore_unwind_paths`, `-track_ref_mut`, and the four `-extern_spec` files; for the paths after a panic, the same without
`-ignore_unwind_paths`, with `-focus` and `-allow_dead_code` (with `-focus`, all other code counts as dead). (The whole-crate run has no `-allow_dead_code`: VeriFast reports no dead
code, in a function or in a ghost command, in the functions it verifies. The one place that had some was the `iterator!` arm for `Iter`, which is never
used for `IterMut`: its ghost `if m { ... } else { ... }` has `m == false` there, so the `then` part was unreachable; it is left out now.)

## Negative tests
`../iter.rs-negative/` (compare `alloc/collections/linked_list.rs-negative`) shows that the checks have teeth. `bash ../iter.rs-negative/verify.sh`, run
like `verify.sh` above, makes wrong variants of `verified/` by one small edit each and runs the same VeriFast options on them. It passes only if
- the unchanged proof passes in the same harness;
- each of 27 variants in `mutants.txt` is refused by VeriFast with the message and in the function listed there. Each breaks the runtime code of one
  function (an off-by-one test, a missing bound or `min`, a wrong start or length) so that a call that the contract allows reaches undefined behavior (a pointer or an access outside the slice, or a slice that is too long) or an index underflow that the library's own test rules out;
  they are spread over `Iter`, `IterMut`, `Windows`, `ArrayWindows`, `Chunks`, `ChunksMut`, `ChunksExact`, `ChunksExactMut`, `RChunks`, `RChunksMut`,
  `RChunksExact` and `RChunksExactMut`. A variant that is accepted, or refused for another reason (a parse error, another function), fails the script;
- each of 5 variants in `refinement-mutants.txt` (a wrong element, a wrong count, a skipped element: not undefined behavior) is accepted by VeriFast and
  refused by the refinement checker;
- each of 72 variants in `postcondition-mutants.txt`, one for each function of `functions.txt`, is refused by VeriFast while it verifies that
  function, with `Cannot prove 1 = 2`. Each adds `1 == 2` to the postcondition of its function; a proof that still passed would prove nothing
  about that function;
- each of 156 variants in `unwind-mutants.txt` is refused, with the message and in the function listed there, by VeriFast without
  `-ignore_unwind_paths`, run as `verify.sh` runs it for the paths after a panic. 66 are faults planted on those paths: a false "never panics"
  (three), a wrong cause of a panic, a leaked permission (two) and a doubled one (refused by the check against the type of the safe function), state left broken before an operation that may panic (three), a missing
  `leak` after a panic in a safe caller, a reborrow of `*self` not ended by the `safety_proof` (two), a false state after a panic (two), and a `panic!()` put at the start of the body of each of 51
  functions and helpers whose `on_unwind_ens` is `false`: the 29 of `Iter` and `IterMut` that had it before, the 13 that have it because of
  the five contracts of "Paths after a panic", the 4 `nth_back` that call `len`, `next_back` of `ChunksMut` and `RChunksMut` and `RChunksMut::last`, and `ChunksExactMut::next` and `nth`. 90 add `1 == 2` to the
  postcondition (76) or to the `on_unwind_ens` (14, where it
  isn't `false`) of a function of `unwind-functions.txt` or `unwind-helpers.txt`.

Every case runs with debug assertions on and off. With `JOBS=4` the 522 cases take a few minutes. The script is not called from
`check-verifast-proofs-negative.sh`, which uses the released VeriFast; the workflow above runs it.

Earlier we also planted other faults and wrote client programs. Those ran on earlier builds of our VeriFast, not on this one, and are not included. The variants above
are new, and the script runs them all on this build.

## The changed VeriFast
Release 26.10 cannot check these files. The patch adds what is missing, and repairs soundness bugs that we found on the way. It has not been
reviewed by VeriFast's maintainers; we offered the changes to them, in a larger form, in verifast/verifast#1073. **Whoever accepts this proof also relies
on the patch.**

This patch is a cut-down version of our full one, so that there is less to review. It holds what this proof needs: the features that the proof uses, and the
soundness repairs that could matter for it. Features that the proof doesn't use, and repairs for those, are left out. So it isn't meant as a general
VeriFast: for another proof, use the full patch or a released VeriFast.

| Part of VeriFast | Lines added | What changes |
|---|---|---|
| `bin/rust` (specifications, trusted) | 734 | Contracts of library functions, rules for mutable chunks and raw slices, and rules about Rust's types |
| `src/rust_frontend/vf_mir_exporter`, `vf_mir` | 5433 | Reads more of rustc's output, and refuses programs on which VeriFast would be unsound |
| `src/rust_frontend/vf_mir_translator` | 2450 | Associated types, contracts on trait methods, loops, `-track_ref_mut`, `T::IS_ZST` on the paths after a panic, `&mut []`, uses of functions without a contract |
| `src/refinement_checker` | 1380 | Compares more than 26.10 does |
| the rest of `src` | 2312 | Support for the above in the verifier, and soundness repairs |

Together that is 12309 added and 1002 removed lines, in 45 files.

- **What is checked.** `build-verifast.sh` fetches the commit of release 26.10 from VeriFast's own repository, applies the patch, and stops unless
  the result has the expected Git tree hash. The other downloads are pinned by SHA-256 or by Git commit.
- **Where it comes from.** The patched `src` and `bin` are those of commit `0ab453150af65c972d684f68dbba918779568587` of
  https://github.com/tonygair/verifast (branch `ch18-emptymut-2026-12-24`). That is commit `f8144515a3812d3ea138e9c4572c0e2b1754343c`
  (branch `ch18-trusted-2026-12-17`) with two more changes:
  - a soundness repair: under `-skip_specless_fns`, a use in verified code of a function of the crate that has no contract is refused, whatever its
    name (before, a crate function named like an item of VeriFast's specification files could take that item's contract); `src` only;
  - `&mut []`: VeriFast's translation of it now calls `promoted_empty_array_ref` (10 lines in `bin/rust/aliasing.rsspec`, trusted; 24 lines in
    `vf_mir_translator.ml`), which says that the pointer is non-null, aligned for the element type and within the limits of its (empty)
    allocation. That is Rust's validity rule for references; it gives no access to memory. `ChunksExactMut::next` and `nth` need it.

  `f8144515` itself is commit `39bb7fca` (branch `ch18-minimal`) with two more changes: the `T::IS_ZST` fix of "Paths after a panic"
  (12 lines added and 2 removed in `vf_mir_translator.ml`) and the five `on_unwind_ens` lines of `bin/rust/std/lib.rsspec`. The tests there are still mostly
  those of the full patch, so the ones for the features that are left out fail.

The idea of building a patched VeriFast inside a solution comes from model-checking/verify-rust-std#828. Once a release has these changes, the proof
can be called from `check-verifast-proofs.sh`, and the patch, the build script and the workflow can go.
