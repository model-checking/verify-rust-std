# Challenge 24: `vec::IntoIter` (VeriFast), partial

`original/vec/into_iter.rs` is `library/alloc/src/vec/into_iter.rs`, unchanged, and `original/raw_vec.rs` is
`library/alloc/src/raw_vec/mod.rs`, unchanged (`verified/raw_vec.rs` too: no function of RawVec has a contract here). `lib.rs`
and `vec/mod.rs` stand in for the rest of `alloc`: what `into_iter.rs` needs. The refinement checker shows that `verified/`
refines `original/`. `verify.sh` also compares the text of the code without ghost code: the only differences are those in
`verified-differences.txt`. They are:
- `next`, `next_back`, `size_hint`, `as_mut_slice` and `as_raw_mut_slice` bind their results to a local, so that ghost code can
  follow it;
- in `as_slice`, the length argument of `from_raw_parts` is the block `{ let len = self.len(); len }`, so that ghost code can run
  between `len` and `from_raw_parts`;
- in `advance_by` and `advance_back_by`, `NonZero::new(n - step_size).map_or(Ok(()), Err)` is written as the `match` that it
  means (`None => Ok(())`, `Some(left) => Err(left)`), bound to a local.

## The VeriFast
The proof needs VeriFast 26.10 with changes that are not yet in a release: commit 93507763 of
https://github.com/tonygair/verifast (branch `vrs-ch24-fixes-2026-12-24`: commit bfdcfb66 of branch `ch24-ptrspecs-2026-12-23`
with the two commits of branch `rawderef-ref-fix-2026-12-24` on top). `build-verifast.sh` builds it and checks the Git tree of
the source. The workflow `.github/workflows/verifast-challenge-24.yml` builds it and runs `verify.sh` and the negative tests in
`../into_iter.rs-negative`. Run by hand:

    bash build-verifast.sh DIR && PATH=DIR/bin:$PATH bash verify.sh

That commit adds these library specs (rules taken on trust, each with the reason written beside it in `bin/rust/std/lib.rsspec`):
- `NonNull::<T>::read`: a read of an initialized place, which is given back unchanged.
- `<*const T>::wrapping_byte_add` and `wrapping_byte_sub` (and for `*mut T`): the step is in bytes, and the provenance of the
  result is left unknown. Their addresses are given by two lemmas in `prelude_core.rsspec`.
- `ptr_place_to_NonNull_frac` and `NonNull_place_to_ptr_frac`: a place of type `*const T` read at type `NonNull<T>` through a
  shared reference (`non_null!`). `NonNull<T>` is `repr(transparent)` over `*const T`.
- `NonNull::<T>::dangling`, approved 23 Dec 2026. Its text in `bin/rust/std/lib.rsspec`, in `impl<T> NonNull<T>`, verbatim:

```
        // TRUSTED: only that core's body is as quoted. "Creates a new NonNull that is dangling, but well-aligned." The body in
        // core (ptr/non_null.rs, toolchain nightly-2026-09-25) is
        // `let align = crate::mem::Alignment::of::<T>(); NonNull::without_provenance(align.as_nonzero_usize())`.
        // This contract is what the contracts of those two calls (std::mem::Alignment::of and as_nonzero_usize, and
        // without_provenance just above) give for that body: tests/rust/nonnull_dangling.rs verifies the body against it.
        // The address is align_of::<T>() (Alignment_as_nonzero_usize_new and NonNull_as_ptr_NonNull_without_provenance), and
        // the pointer has no provenance, as without_provenance says.
        fn dangling() -> NonNull<T>;
        //@ req true;
        //@ ens result == NonNull::without_provenance(std::mem::Alignment::new(std::mem::align_of::<T>()).as_nonzero_usize());
        //@ on_unwind_ens false;
```

  The pointer has no provenance, so no memory can be read or written through it. `advance_back_by` uses it only as the
  address of zero-sized elements.

It also changes VeriFast in four ways that are not rules taken on trust:
- `==` and `!=` of raw pointers compare the addresses (and the length of a slice pointer), as in Rust. Before, VeriFast compared
  the whole pointer, provenance included, so it could not tell from `ptr != end` that the addresses differ. That is the meaning
  of the operator.
- A call of core's provided `ExactSizeIterator::len` (`self.len()` in `as_slice`, `as_raw_mut_slice`, `advance_by` and
  `advance_back_by`) is checked against core's own body of `len`, as rustc compiles it. VeriFast reads that body in the MIR and
  checks that it is exactly: call `size_hint(self)`, assert that the second part of the result is `Some` of the first, return the
  first. It then verifies the call as that body: it calls `IntoIter`'s `size_hint`, proves `r.1 == Some(r.0)`, and returns `r.0`.
  This is done only when rustc resolves the call to core's provided body (never for an impl that writes its own `len`); any other
  body is refused. No spec of `len` is added.
- A fix: `<*mut T>::cast_slice` was mapped to `std::ptr::slice_from_raw_parts_mut`, but with the paths after a panic the outcome of
  the call was used as the pointer, so every `cast_slice` was refused. Now the result of the call is taken, as for `byte_sub`. This
  is sound because the spec of `slice_from_raw_parts_mut` says that it does not panic.
- A fix: `&mut *p` through a raw pointer `p` (`&mut *self.as_raw_mut_slice()` in `as_mut_slice`) was translated as `p` itself, with
  nothing checked, so a null, dangling or freed `&mut` verified. Now it needs the memory: for a slice, the elements at `p`, and
  `p` non-null and aligned (`slice_ptr_valid`). The check gives back what it takes. This is why `as_raw_mut_slice` hands the
  elements back outside the ownership of the `IntoIter`: the check runs in the same expression as the call.

## What is proved
For any `T`, zero-sized or not, and any allocator, debug assertions on and off, with the paths after a panic. Nine functions:

| Function | Contract |
|---|---|
| `next` | The generated one (safe): from an owned `IntoIter`, an owned `IntoIter` and an owned `Option<T>` |
| `next_back` | The generated one (safe), as `next` |
| `size_hint` | The generated one (safe), plus: `result.1 == Some(result.0)`, and `result.0` is the number of elements that the fields of `*self` describe (which are held unchanged for the lifetime of the borrow) |
| `__iterator_get_unchecked` | Unsafe. The caller gives read access to element `i` alone, and `i * size_of::<T>() <= isize::MAX`; it gets that access back unchanged, and the result is the element's value. It does not get ownership of the value: the impl applies only to `T: Copy` (`TrustedRandomAccessNoCoerce`) |
| `advance_by` | The generated one (safe): from an owned `IntoIter`, an owned `IntoIter` and an owned result. If an element's `drop` panics, an owned `IntoIter` |
| `advance_back_by` | The generated one (safe), as `advance_by` |
| `as_slice` | The generated one (safe): from a shared `IntoIter`, a shared slice for the same lifetime |
| `as_mut_slice` | The generated one (safe): from a mutable borrow of an `IntoIter`, a mutable borrow of a slice for the same lifetime |
| `as_raw_mut_slice` | Private. It takes `*self` and its ownership. It gives back `*self` unchanged and the ownership opened: the `n` remaining elements at the result, each owned, and the invariant of the fields for `n`. With these the caller closes the ownership again; its `safety_proof` does so, which shows VeriFast that the contract fits the one of a safe function. The result points at `self.ptr`, and its length is the number of elements |

The contract of `__iterator_get_unchecked` asks for element `i` only, so that every caller in the library fits: the in-place
collect loop (`library/alloc/src/vec/in_place_collect.rs`) calls it after it has written over the elements before `i`, and the
other callers (`Zip`, `Copied`, `Cloned`, … through `TrustedRandomAccess`) read each index once, below the size.
`as_raw_mut_slice` is called only from `as_mut_slice` and from the guard in `Drop`, each of which holds `*self` and its ownership.

The type's invariant, `<IntoIter<T, A>>.own` and `.share`, and every obligation that VeriFast attaches to them are proved:
`IntoIter_own_mono`, `IntoIter_send`, `IntoIter_share_mono`, `IntoIter_share_full`, `IntoIter_sync`, `init_ref_IntoIter`,
`IntoIter_share_upcast`. The invariant: `ptr` and `end` describe `n` elements (`end == ptr + n`; for a zero-sized `T`, `end` is
`ptr` moved by `n` bytes, with wrapping), and the `n` values are owned. The share also holds a share of each of the `n` elements,
which is what `as_slice` gives out.

## Limits of VeriFast that the proof relies on
These are VeriFast's, not this proof's, and were there before it:
- In `as_mut_slice`, `&mut *self.as_raw_mut_slice()` makes a mutable reference from a raw pointer. VeriFast checks that the
  memory is there (see above), but it checks that no other reference aliases it only when it is run with `-track_raw_ref_mut`,
  and this proof is not. The ownership of the elements that the borrow of the result holds is proved.
- VeriFast assumes that the address of every pointer value lies within the limits of its provenance (`assume_bounds`), so it
  cannot refuse a claim that depends on a pointer being outside them.

## What is not proved, and why
- **`next_chunk`**: VeriFast's translator does not yet handle `[const { MaybeUninit::uninit() }; N]` (an array repeat whose length
  is a const parameter). After that, it would need specs of core's `array::IntoIter<T, N>` and of `[MaybeUninit<T>; N]::transpose`,
  which would be new rules taken on trust.
- **`fold`, `try_fold`**: not attempted. They call the user's closure in a loop; `fold` then frees the buffer (see `drop`), and
  `try_fold` uses the generic `Try` operations.
- **`drop`, and the deallocation in `fold`**: they need RawVec's contracts. VeriFast's proof of RawVec does not pass on this
  VeriFast: it asks for `RawVecInner_share_upcast`, which needs the variance of `Allocator_share`. The own predicate does not
  yet hold the allocation (`buf`, `cap`, `alloc`).
- **`forget_allocation_drop_remaining`, `into_vecdeque`**: left out of the crate by `--cfg no_global_oom_handling`, which the
  crate needs: `impl Clone for IntoIter` calls alloc's `[T]::to_vec_in`, whose result is alloc's own `Vec`.
- **The functions of the other files** (`extract_if.rs`, `spec_extend.rs`, `spec_from_elem.rs`, `spec_from_iter.rs`,
  `spec_from_iter_nested.rs`): they are about `Vec` itself; not started.
- **Results beyond safety**: the other results (for example the order of elements, or which `Result` `advance_by` returns) rest on
  the refinement checker, which compares `verified/` with the library's code.
