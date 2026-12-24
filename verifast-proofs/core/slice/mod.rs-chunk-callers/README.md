# Challenge 17: `split_first_chunk` and `split_first_chunk_mut`

`verified/lib.rs` has copies of two functions of `library/core/src/slice/mod.rs` that the challenge lists, and of the two
`cast_array` methods of `library/core/src/ptr/` that they call. Each of the two calls another function of the challenge:
`split_first_chunk` calls `split_at_checked`, and `split_first_chunk_mut` calls `split_at_mut_checked`. VeriFast verifies each
against its contract, with debug assertions on and off, for any `T` and any `N` (no monomorphization), and for slices of any length.

| Function | Kind | Contract, in short |
|---|---|---|
| `<[T]>::split_first_chunk` | safe | its semantic type, and more: `None` when `len < N`, else a shared `[T; N]` at the address of element 0 and a shared slice of the other `len - N` elements, at the address of element `N` |
| `<[T]>::split_first_chunk_mut` | safe | its semantic type, and more: `None` when `len < N`, else a mutably borrowed `[T; N]` at the address of element 0 and a mutably borrowed slice of the other `len - N` elements, at the address of element `N` |
| `<*const T>::cast_array`, `<*mut T>::cast_array` | safe | the result is `self` as a pointer to `[T; N]` (as in `../mod.rs`) |

## How the calls are linked to ../mod.rs-callers

As one level down (`../mod.rs-callers/README.md`), the two copies cannot be in the crate of `../mod.rs-callers`: there, a call of
`split_at_checked` would match both its copy and core's function, and rustc refuses it. So this crate has no copy of the two
functions it calls, and its calls reach core's. VeriFast then needs a contract for core's functions:
`../mod.rs-callers/linked.rsspec` gives each the contract that `../mod.rs-callers` proves for its copy of that function, whose code
is the library's, checked line for line there. It is the same file that gives core's `split_at_unchecked` and
`split_at_mut_unchecked` the contracts proved in `../mod.rs`.

`verify.sh` checks this, in this order:

1. It runs `../mod.rs-callers/verify.sh`, which runs `../mod.rs/verify.sh` first; both have to pass, in the same run and on the
   same library text.
2. It builds the expected `linked.rsspec` again, on its own, from two things only: fixed text in `verify.sh`, with one signature
   line for each function, and that function's contract lines (from `../mod.rs/contracts.txt` for the two lower functions, and the
   req, ens and on_unwind_ens lines of `../mod.rs-callers/contracts.txt`, without the `safety_proof`, for `split_at_checked` and
   `split_at_mut_checked`), unchanged but for 4 more spaces of indentation and without the lines that are only a `//` comment.
   `../mod.rs-callers/linked.rsspec` has to be equal to it, byte for byte, so it holds nothing else: no other function, no lemma,
   no predicate. Changed signature lines (a `'static` result, a wrong `&mut`, a shared part for a `&mut` one, an `unsafe`), changed
   req and ens lines, and an extra lemma are tested to be refused.
3. As in `../mod.rs`, it rebuilds the whole code of `original/lib.rs` (without comments) from a template and the library, and
   checks that the code of `verified/lib.rs` differs from it only as `verified-code.diff` says and that its contracts are those of
   `contracts.txt`; it checks that nothing is assumed in `verified/lib.rs`.
4. It runs VeriFast with `-extern_spec std=../mod.rs-callers/linked.rsspec`, and checks that without that file VeriFast has no
   contract for core's `split_at_checked`. It does not pass `-allow_dead_code`: there is no dead code. Then the refinement
   checker.

The signature lines that this proof adds to `linked.rsspec`:

    fn split_at_checked<'a>(self: &'a [T], mid: usize) -> std::option::Option<(&'a [T], &'a [T])>;
    fn split_at_mut_checked<'a>(self: &'a mut [T], mid: usize) -> std::option::Option<(&'a mut [T], &'a mut [T])>;

What this trusts, beyond what `../mod.rs-callers` trusts:

- That the function the call reaches in the library behaves as the copy in `../mod.rs-callers` does. The copy is the library's
  text, and it calls core's `split_at_unchecked` and `split_at_mut_unchecked`, as the library's does.
- That the signature line of each of the two functions in `linked.rsspec` is the right one. VeriFast compares only the number of
  arguments and of generic parameters with core's function, so a wrong `&mut` or `'static` there would not be seen by VeriFast.
  That is why `verify.sh` fixes the lines, for a reviewer to read.
- The `on_unwind_ens false;` of the two contracts: `../mod.rs-callers` runs with `-ignore_unwind_paths`, so it is not checked
  there. The two bodies call only `len` and the two functions below them.

VeriFast checks the calls against the core of its own toolchain (nightly-2026-09-25), not this repository's library, but it uses
only the contract of the function called, not that core's body.

## Code that differs from the library

`split_first_chunk` binds the new `&[T; N]` to `r`, and `split_first_chunk_mut` binds the result of `first.as_mut_ptr()` to `p`, to
give ghost code a place to run, as `first_chunk` and `first_chunk_mut` do in `../mod.rs`. The order of the calls is the library's.
Each `{` of a body is on its own line after the contract.

## The contracts

The library has no caller of `split_first_chunk` or `split_first_chunk_mut` (a grep of `library/` finds only their definitions),
so they are called from safe code only, with what their types give. Each contract asks only for that (it has a `safety_proof`),
and says more about the result.

## How to check

With the VeriFast of `../mod.rs/README.md` on the PATH, as there:

    bash verify.sh
    bash ../mod.rs-chunk-callers-negative/verify.sh

The negative suite (`../mod.rs-chunk-callers-negative/mutants.txt`) has 12 mutants, six per function: three postconditions that
also say something false, and three bugs planted in the code. VeriFast must refuse each while it verifies that function.
