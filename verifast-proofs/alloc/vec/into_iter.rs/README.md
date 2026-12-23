# Challenge 24: `vec::IntoIter` (VeriFast), partial

`original/vec/into_iter.rs` is `library/alloc/src/vec/into_iter.rs`, unchanged, and `original/raw_vec.rs` is
`library/alloc/src/raw_vec/mod.rs`, unchanged (`verified/raw_vec.rs` too: no function of RawVec has a contract here). `lib.rs`
and `vec/mod.rs` stand in for the rest of `alloc`: what `into_iter.rs` needs. The refinement checker shows that `verified/`
refines `original/`. `verify.sh` also compares the text of the code without ghost code: the only difference is in
`verified-differences.txt` (`next`, `next_back` and `size_hint` bind their results to a local, so that ghost code can follow it).

## The VeriFast
The proof needs VeriFast 26.10 with changes that are not yet in a release: commit 5295a0e6 of
https://github.com/tonygair/verifast (branch `ptr-eq-by-address-2026-12-23`). `build-verifast.sh` builds it and checks the Git tree of
the source. The workflow `.github/workflows/verifast-challenge-24.yml` builds it and runs `verify.sh` and the negative tests in
`../into_iter.rs-negative`. Run by hand:

    bash build-verifast.sh DIR && PATH=DIR/bin:$PATH bash verify.sh

That commit adds these library specs (rules taken on trust, each with the reason written beside it in `bin/rust/std/lib.rsspec`):
- `NonNull::<T>::read`: a read of an initialized place, which is given back unchanged.
- `<*const T>::wrapping_byte_add` and `wrapping_byte_sub` (and for `*mut T`): the step is in bytes, and the provenance of the
  result is left unknown. Their addresses are given by two lemmas in `prelude_core.rsspec`.
- `ptr_place_to_NonNull_frac` and `NonNull_place_to_ptr_frac`: a place of type `*const T` read at type `NonNull<T>` through a
  shared reference (`non_null!`). `NonNull<T>` is `repr(transparent)` over `*const T`.

It also changes how VeriFast reads `==` and `!=` of raw pointers: they compare the addresses (and the length of a slice pointer), as
in Rust. Before, VeriFast compared the whole pointer, provenance included, so it could not tell from `ptr != end` that the
addresses differ. That is not a rule taken on trust: it is the meaning of the operator.

## What is proved
For any `T`, zero-sized or not, and any allocator, debug assertions on and off, with the paths after a panic:

| Function | Contract |
|---|---|
| `next` | The generated one (safe): from an owned `IntoIter`, an owned `IntoIter` and an owned `Option<T>` |
| `next_back` | The generated one (safe), as `next` |
| `size_hint` | The generated one (safe), plus: `result.1 == Some(result.0)`, and `result.0` is the number of elements that the fields of `*self` describe (which are held unchanged for the lifetime of the borrow) |
| `__iterator_get_unchecked` | Unsafe. The caller gives read access to element `i` alone, and `i * size_of::<T>() <= isize::MAX`; it gets that access back unchanged, and the result is the element's value. It does not get ownership of the value: the impl applies only to `T: Copy` (`TrustedRandomAccessNoCoerce`) |

The contract of `__iterator_get_unchecked` asks for element `i` only, so that every caller in the library fits: the in-place
collect loop (`library/alloc/src/vec/in_place_collect.rs`) calls it after it has written over the elements before `i`, and the
other callers (`Zip`, `Copied`, `Cloned`, … through `TrustedRandomAccess`) read each index once, below the size.

The type's invariant, `<IntoIter<T, A>>.own` and `.share`, and every obligation that VeriFast attaches to them are proved:
`IntoIter_own_mono`, `IntoIter_send`, `IntoIter_share_mono`, `IntoIter_share_full`, `IntoIter_sync`, `init_ref_IntoIter`,
`IntoIter_share_upcast`. The invariant: `ptr` and `end` describe `n` elements (`end == ptr + n`; for a zero-sized `T`, `end` is
`ptr` moved by `n` bytes, with wrapping), and the `n` values are owned.

## What is not proved, and why
- **`as_slice`, `as_mut_slice`, `advance_by`, `advance_back_by`, `next_chunk`, `drop`**: they call `self.len()`, which is core's
  default `ExactSizeIterator::len`. VeriFast gives it only the contract of its signature, so its result is any `usize`. A
  contract of `len` for `IntoIter` would be a new rule taken on trust; it is not in this proof.
- **`fold`, `try_fold`**: not attempted. They call the user's closure in a loop; `fold` then frees the buffer (see `drop`), and
  `try_fold` uses the generic `Try` operations.
- **`drop`, and the deallocation in `fold`**: they need RawVec's contracts. VeriFast's proof of RawVec does not pass on this
  VeriFast: it asks for `RawVecInner_share_upcast`, which needs the variance of `Allocator_share`. The own predicate does not
  yet hold the allocation (`buf`, `cap`, `alloc`).
- **`forget_allocation_drop_remaining`, `into_vecdeque`**: left out of the crate by `--cfg no_global_oom_handling`, which the
  crate needs: `impl Clone for IntoIter` calls alloc's `[T]::to_vec_in`, whose result is alloc's own `Vec`.
- **The functions of the other files** (`extract_if.rs`, `spec_extend.rs`, `spec_from_elem.rs`, `spec_from_iter.rs`,
  `spec_from_iter_nested.rs`): they are about `Vec` itself; not started.
- **Results beyond safety**: the other results (for example the order of elements) rest on the refinement checker, which compares
  `verified/` with the library's code.
