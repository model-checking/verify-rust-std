# Challenge 31: `BinaryHeap` (VeriFast), partial: `Hole`

`original/collections/binary_heap/mod.rs` is `library/alloc/src/collections/binary_heap/mod.rs`, unchanged; `verify.sh` checks that.
`lib.rs`, `collections/mod.rs` and `vec/mod.rs` stand in for the rest of `alloc`: `vec/mod.rs` is alloc's own `Vec` and its
iterators (`pub use std::vec::*`), and `collections/mod.rs` gives alloc's `TryReserveError`. The crate is built with `--cfg test`:
without it, rustc refuses the library's `rustc_diagnostic_item` attributes in a crate of its own (alloc already has them). With it,
the file leaves out its impl of the crate-private trait `AsVecIntoIter`, which the challenge puts out of scope.

The refinement checker shows that `verified/` refines `original/`. `verify.sh` also compares the text of the code without ghost code:
the only differences are those in `verified-differences.txt`. They are:
- in `Hole::new`, `ptr::read(data.get_unchecked(pos))` is written `{ let elt_ref = data.get_unchecked(pos); ptr::read(elt_ref) }`,
  so that ghost code can take the element out of the slice's points-to between the two calls;
- in `Drop for Hole`, the two arguments of `ptr::copy_nonoverlapping` are bound to locals first, in the same order
  (`let src = &*self.elt; let dst = self.data.get_unchecked_mut(pos);`), for the same reason;
- the `{` of four functions is on a line of its own, after the contract.

## What is proved
For any `T`, zero-sized or not, debug assertions on and off, with the paths after a panic. Four functions of the challenge:

| Function | Contract |
|---|---|
| `Hole::new` | Unsafe. The caller gives the elements of `data` and `pos < data.len()` (the library's safety condition: "`pos` must be within the data slice"); it gets the elements back unchanged, and a `Hole` with `data`, `pos`, and `elt` the element at `pos` |
| `Hole::get` | Unsafe. The caller gives read access to the fields `data` and `pos` and a fraction of the elements, `index != pos` and `index < data.len()` (the library's safety condition). The result points at element `index` of a new shared view of the slice; the caller gets back half of its fraction, and the view, which it ends with `end_hole_view` to get the other half back |
| `Hole::move_to` | Unsafe. The caller gives the fields and the elements, `pos < data.len()`, `index != pos` and `index < data.len()`. Afterwards `pos == index`, and the element at the old `pos` is the one at `index` |
| `Drop for Hole` | From a `Hole` that it owns (below): the element taken out is written back at `pos`. The caller gets the fields back and the elements, each owned, with `elt` at `pos`. It never panics |

A `Hole` owns (`<Hole<'a, T>>.own`): the whole slice, initialized (the place at `pos` holds a copy of the element taken out); the
ownership of every element but the one at `pos`; and the ownership of the element taken out. So dropping a `Hole` gives each
element back exactly once. The two lemmas that VeriFast asks for such a predicate are proved: `Hole_own_mono` (the lifetime `'a` can
be shortened; `T` is invariant) and `Hole_send`.

The index conditions of the unsafe contracts are the safety conditions in the library's comments. Besides them, all three ask for
the slice's elements, and `move_to` also asks for `pos < data.len()`, which holds for every `Hole` (`Hole::new` makes it so and
`move_to` keeps it). The callers in the library, checked by hand: `sift_up`, `sift_down_range` and `sift_down_to_bottom` call
`Hole::new` with `pos < len`, and `get` and `move_to` with an index below the end of the range and not the hole's position (the
conditions of their loops). That the callers meet the contracts is not yet proved by VeriFast: they are not verified yet.

Not yet proved: the sift functions, the `TrustedLen` impls and the safe functions. They compare elements with the user's `Ord`, for
which this VeriFast has no contract (see the board page for the text that would be needed).

## Dead code
VeriFast reports code that it never reaches. `verify.sh` checks that this is exactly a known list: the failing branch of each
`debug_assert!` (proved unreachable), with debug assertions off the code inside each `debug_assert!`, and the clean-up after a panic in
`Hole::new`, which is never reached because nothing there can panic after `ptr::read`.

## The VeriFast
The proof needs VeriFast 26.10 with changes that are not yet in a release: commit 7b5439d7 of https://github.com/tonygair/verifast
(branch `ch31-heap-2026-12-23`, on `ch24-ptrspecs-2026-12-23`). That fork has many changes beyond 26.10, among them the trusted
contracts of `[T]::get_unchecked`, `[T]::get_unchecked_mut` and `[T]::as_mut_ptr` that this proof calls; each is marked TRUSTED in
`bin/rust/std/lib.rsspec`, with its reason. The paragraph below is about the last commit only. `build-verifast.sh` builds it and checks the Git tree of the source.
The workflow `.github/workflows/verifast-challenge-31.yml` builds it and runs `verify.sh` and the negative tests in `../mod.rs-negative`.
Run by hand:

    bash build-verifast.sh DIR && PATH=DIR/bin:$PATH bash verify.sh

That last commit changes VeriFast in four ways; none adds a contract or lemma that is taken on trust:
- `std::vec::IntoIter` and `std::vec::Drain` are declared in `bin/rust/std/lib.rsspec`, with nothing known about their values, so that
  the structs of `binary_heap/mod.rs` that have fields of these types can be translated.
- A `Drop` impl whose self type has an anonymous lifetime (`impl<T> Drop for Hole<'_, T>`) is accepted; contracts name that lifetime
  `'_0`.
- The contract that VeriFast generates for a `drop` asks back, after the call, the ownership of each field that needs drop, and only
  the points-to of a field that needs none (rustc's `needs_drop`: a `&mut`, a `ManuallyDrop<T>`, a `usize`). The drop glue never uses
  the ownership of such a field again, so it could only be leaked. (`Hole` writes its `ManuallyDrop<T>` back into the slice, so it no
  longer owns that `T`.)
- In the variance obligation `S_own_mono`, a field whose type mentions an invariant type parameter and no other is taken unchanged,
  rather than as `upcast::<T, T>(v.f)`, about which nothing is known.

Each has tests in `tests/rust` (`drop_anon_lifetime.rs`, and two that must fail).

## Assumptions
1. The contracts of library functions in VeriFast's `bin/rust/std/lib.rsspec` that the proof calls (`ptr::read`,
   `ptr::copy_nonoverlapping`, `[T]::get_unchecked`, `[T]::get_unchecked_mut`, `[T]::as_mut_ptr`, `[T]::len`), and the rules of
   VeriFast's library for shared views of slices and for `ManuallyDrop`.
2. VeriFast and its refinement checker.
