# Challenge 17: functions of `core::slice` (partial: 4 of 37 here, 8 of 37 with `../mod.rs-callers` and `../mod.rs-chunk-callers`)

`verified/lib.rs` has copies of four functions of `library/core/src/slice/mod.rs` that the challenge lists, and of the two
`cast_array` methods of `library/core/src/ptr/` that two of them call. VeriFast verifies each against its contract, with debug
assertions on and off, for any `T` and any `N` (no monomorphization), and for slices of any length.

| Function | Kind | Contract, in short |
|---|---|---|
| `<[T]>::split_at_unchecked` | unsafe | `mid <= self.len()`, for a shared slice; returns two shared slices of `mid` and `len - mid` elements, at the addresses of elements 0 and `mid` |
| `<[T]>::split_at_mut_unchecked` | unsafe | `mid <= self.len()`, with the elements; they move to two new slices of `mid` and `len - mid` elements, at the same addresses, which can end to give them back (as for `slice::from_raw_parts_mut`) |
| `<[T]>::first_chunk` | safe | its semantic type: `None` when `len < N`, else a shared `[T; N]` at the address of the first element |
| `<[T]>::first_chunk_mut` | safe | its semantic type: `None` when `len < N`, else a mutably borrowed `[T; N]` at the address of the first element |
| `<*const T>::cast_array`, `<*mut T>::cast_array` | safe | the result is `self` as a pointer to `[T; N]` |

## How the copies are made

The functions are inherent methods of `[T]`, `*const T` and `*mut T`. The crate has `#![rustc_coherence_is_core]`, which lets it
define inherent methods of those types, as core does. None of the four calls another function of the challenge, so no call in a body
can reach a copy instead of core's function. (A caller cannot be in this crate: rustc refuses a call that our copy and core's both
match. `split_at_checked` and `split_at_mut_checked` are proved in `../mod.rs-callers`, whose calls reach core's
`split_at_unchecked` and `split_at_mut_unchecked` with the contracts proved here; see its README. One level up,
`split_first_chunk` and `split_first_chunk_mut` are proved in `../mod.rs-chunk-callers`, whose calls reach core's
`split_at_checked` and `split_at_mut_checked` with the contracts proved in `../mod.rs-callers`.) `cast_array` is called on the copies: core's is unstable, its feature is
off, and `unstable_name_collisions` lets rustc pick ours.

`original/lib.rs` is the library's text. `verify.sh` rebuilds its whole code (without comments) from a template: the crate attributes,
the `use` lines of slice/mod.rs that the bodies need, a copy of `assert_unsafe_precondition!` (core's is private to core), and the six
functions taken from the library, each with its attributes, signature and body. The two have to be the same, line for line, so
`original/lib.rs` has no other item. That check is tested first: a changed body and an extra item are refused.

`verified/lib.rs` adds the contracts and ghost code, and the refinement checker checks that its code refines `original/lib.rs`, with
debug assertions on and off. The code differs in two places, to give ghost code a place to run after a reference is made:

- `split_at_unchecked` binds the two slices to `r0` and `r1` before it returns the pair. The order of the calls and reborrows is the
  library's.
- `first_chunk` binds the new `&[T; N]` to `r`, and `first_chunk_mut` binds the result of `self.as_mut_ptr()` to `p`.

`verify.sh` also checks that the compile inputs are exactly the two `lib.rs` files, in plain ASCII (no NUL, control or format
characters), that nothing is assumed in `verified/lib.rs` (no `assume`, no trusted function, no lemma without a body, no `lem_auto`),
that VeriFast names each of the six functions as verified, and the statement count.

## What is proved

For each function: if the caller meets the precondition, the function has no undefined behavior that VeriFast checks (no access to
memory it has no permission for, no misaligned or dangling access, no arithmetic overflow, the preconditions of the functions it calls
hold, and each new shared reference or slice is made from elements that are shared for its lifetime), and the postcondition holds when
it returns. Each contract says that the function does not unwind; see below.

The contracts are as wide as the callers in the library need. `split_at_unchecked` is called by `split_at`, `split_at_checked` and
others on a shared slice; its contract asks only for `mid <= len`. `split_at_mut_unchecked` asks for the elements and `mid <= len`, as
VeriFast's own spec of `get_unchecked_mut` for a range does; a caller with a mutable borrow opens it for the call. The two safe
functions have the contract of their type, so they are checked for every caller.

## Scope: what is not covered

- The UB checks of `assert_unsafe_precondition!`: VeriFast's spec of `ub_checks()` says that it is false (verifast#931), so they are
  dead code. `verify.sh` runs VeriFast with `-allow_dead_code` and checks that the only dead code is in that macro and its conditions.
  The macro's inner function `precondition_check` has no contract, so `-skip_specless_fns` skips it; its body is
  `if !cond { panic_nounwind(..) }`, with no unsafe code.
- The code of `verified/lib.rs` is pinned too: `verified-code.diff` is the exact `diff` of the code (without comments and ghost
  code) of `original/lib.rs` and `verified/lib.rs`, and `verify.sh` refuses any other difference.
- The contracts are pinned in `contracts.txt` (signature and every line up to the body's `{`); `verify.sh` refuses any difference.
- Paths after a panic (`-ignore_unwind_paths`), so the `on_unwind_ens false` of the contracts is not checked. The bodies call nothing that panics outside the dead UB checks.
- The creation of a `&mut` from a raw pointer is not checked by VeriFast: `first_chunk_mut`'s `&mut *p` and the two slices of
  `split_at_mut_unchecked` (through `slice::from_raw_parts_mut`, whose VeriFast spec moves the elements to the new slice).
- The specs that VeriFast's standard library has for the functions these bodies call (`slice::from_raw_parts`,
  `slice::from_raw_parts_mut`, `<[T]>::as_mut_ptr`, `<*const T>::add`, `<*const T>::cast`, `intrinsics::unchecked_sub`) are part of
  that VeriFast, not of this proof.
- Which values the shared results hold: the contracts give lengths and addresses (and, for `split_at_mut_unchecked`, the values), as
  safety needs; the refinement checker ties the code to the library's.
- The other 33 functions of the challenge. Two of them, `split_at_checked` and `split_at_mut_checked`, are proved in
  `../mod.rs-callers`, and two more, `split_first_chunk` and `split_first_chunk_mut`, in `../mod.rs-chunk-callers`; the other 29
  are not covered.

## The VeriFast

The proof needs commit 5295a0e677b552a7afc5beed443bb52017da45ff of https://github.com/tonygair/verifast (branch
`ptr-eq-by-address-2026-12-23`), which is VeriFast 26.10 with changes that are not yet in a release, among them `N` of a const
parameter as a value (`self.len() < N`). `build-verifast.sh` builds it from source, after it checks the commit and its Git tree; the
workflow `.github/workflows/verifast-challenge-17.yml` runs it, then `verify.sh` and the negative suite.

## How to check

    bash build-verifast.sh /tmp/vf
    export PATH=/tmp/vf/bin:$HOME/.rustup/toolchains/nightly-2026-09-25-<host>/bin:$PATH
    bash verify.sh
    bash ../mod.rs-negative/verify.sh

The toolchain's `bin` has to come before any other `rustc` and `cargo` (VeriFast's Rust front end loads that toolchain's
rustc_driver). On GitHub's runner, rustup's proxies make this automatic.

The negative suite (`../mod.rs-negative/mutants.txt`) has 21 mutants, at least two per function: a postcondition that also says
something false, and bugs planted in the code or a weaker precondition. VeriFast must refuse each while it verifies that function.
