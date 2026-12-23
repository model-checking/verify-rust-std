# Challenge 24: `vec::IntoIter` (VeriFast), first stage

`original/vec/into_iter.rs` is `library/alloc/src/vec/into_iter.rs`, unchanged, and `original/raw_vec.rs` is
`library/alloc/src/raw_vec/mod.rs`, unchanged (`verified/raw_vec.rs` too: it has no specs here). `lib.rs` and `vec/mod.rs` are a
stand-in for the rest of `alloc`: what `into_iter.rs` needs. The refinement checker shows that `verified/` refines `original/`.

## What is proved
The type's invariant, and every proof obligation that VeriFast attaches to it, for any `T` (zero-sized or not) and any allocator:

- `<IntoIter<T, A>>.own`: `ptr` and `end` describe `n` elements (`end == ptr + n`; for a zero-sized `T`, `end` is `ptr` moved by
  `n` bytes, with wrapping), and the `n` values are owned.
- `<IntoIter<T, A>>.share`: read access to the fields, which satisfy the invariant.
- Proved: `IntoIter_own_mono`, `IntoIter_send`, `IntoIter_share_mono`, `IntoIter_share_full`, `IntoIter_sync`, `init_ref_IntoIter`,
  `IntoIter_share_upcast` (variance, G132).

No function of the challenge is verified yet. Each one needs something that this VeriFast lacks; see the notes of this stage.

## What is not proved
- The own predicate does not yet hold the allocation (`buf`, `cap`, `alloc`). `drop` needs it.
- The crate is built with `--cfg no_global_oom_handling`: `impl Clone for IntoIter` calls alloc's `[T]::to_vec_in`, whose result is
  alloc's own `Vec`, so the file does not compile in a crate of its own otherwise. That leaves out `forget_allocation_drop_remaining`
  and `into_vecdeque`.
