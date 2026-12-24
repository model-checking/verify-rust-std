# Challenge 17: `split_at_checked` and `split_at_mut_checked`

`verified/lib.rs` has copies of two functions of `library/core/src/slice/mod.rs` that the challenge lists. Each calls another
function of the challenge: `split_at_checked` calls `split_at_unchecked`, and `split_at_mut_checked` calls `split_at_mut_unchecked`.
VeriFast verifies each against its contract, with debug assertions on and off, for any `T` and slices of any length.

| Function | Kind | Contract, in short |
|---|---|---|
| `<[T]>::split_at_checked` | safe | its semantic type, and more: `None` when `len < mid`, else two shared slices of `mid` and `len - mid` elements, at the addresses of elements 0 and `mid` |
| `<[T]>::split_at_mut_checked` | safe | its semantic type, and more: `None` when `len < mid`, else two mutably borrowed slices of `mid` and `len - mid` elements, at the addresses of elements 0 and `mid` |

## How the calls are linked to ../mod.rs

The two copies cannot be in the crate of `../mod.rs`: there, a call of `split_at_unchecked` would match both our copy and core's
function, and rustc refuses it. So this crate has no copy of the two functions it calls, and its calls reach core's. VeriFast then
needs a contract for core's functions: `linked.rsspec` gives each the contract that `../mod.rs` proves for its copy of that
function, whose code is the library's, checked line for line there.

`verify.sh` checks this, in this order:

1. It runs `../mod.rs/verify.sh`, which has to pass, in the same run and on the same library text.
2. It builds the expected `linked.rsspec` from two things only: fixed text in `verify.sh`, with one signature line for each function,
   and that function's contract lines in `../mod.rs/contracts.txt`, unchanged but for 4 more spaces of indentation and without the
   lines that are only a `//` comment. `linked.rsspec` has to be equal to it, byte for byte, so it holds nothing else: no other
   function, no lemma, no predicate. A changed signature line, a changed contract and an extra lemma are tested to be refused.
   The file also gives core's `split_at_checked` and `split_at_mut_checked` the contracts proved here, for
   `../mod.rs-chunk-callers` (their req, ens and on_unwind_ens lines in `contracts.txt`, without the `safety_proof`, under a fixed
   signature line each). This crate does not call them. `../mod.rs-chunk-callers/verify.sh` runs this `verify.sh` first, then
   checks the file again, byte for byte, before it uses it.
3. As in `../mod.rs`, it rebuilds the whole code of `original/lib.rs` (without comments) from a template and the library, and
   checks that the code of `verified/lib.rs` differs from it only as `verified-code.diff` says and that its contracts are those of
   `contracts.txt`; it checks that nothing is assumed in `verified/lib.rs`.
4. It runs VeriFast with `-extern_spec std=linked.rsspec`, and checks that without that file VeriFast has no contract for core's
   `split_at_unchecked`. It does not pass `-allow_dead_code`: there is no dead code. Then the refinement checker.

What this trusts, beyond what `../mod.rs` trusts:

- That the function the call reaches in the library behaves as the copy in `../mod.rs` does. The copy is the library's text; core's
  `assert_unsafe_precondition!` and the copy's both stop the program, without unwinding, only when the check fails, and VeriFast
  treats the check as off.
- That the signature line of each function in `linked.rsspec` is the right one. VeriFast compares only the number of arguments and
  of generic parameters with core's function, so a wrong `&mut` or `'static` there would not be seen by VeriFast. That is why
  `verify.sh` fixes the lines, for a reviewer to read.
- The `on_unwind_ens false;` of the two contracts: `../mod.rs` runs with `-ignore_unwind_paths`, so it is not checked there. The two
  bodies call nothing that unwinds outside the UB checks, which abort.

VeriFast checks the calls against the core of its own toolchain (nightly-2026-09-25), not this repository's library, but it uses
only the contract of the function called, not that core's body.

## Code that differs from the library

`split_at_mut_checked` binds the pair that `split_at_mut_unchecked` returns to `r` before it returns `Some(r)`, to give ghost code a
place to run: it gives the two new slices to the caller as mutable borrows for the lifetime of `self` (`lend_halves`). The order of
the calls is the library's. Each `{` of a body is on its own line after the contract.

## The contracts

The contracts are as wide as the callers in the library need: `split_first_chunk`, `split_first_chunk_mut`, `split_at`,
`split_at_mut` and the iterators in `slice/iter.rs` call these with any `mid`, on a shared or mutably borrowed slice. Each contract
asks only for what the function's type gives (it has a `safety_proof`), and says more about the result.

`split_at_mut_checked`:

    //@ req thread_token(?t) &*& full_borrow(?k, <[T]>.full_borrow_content(t, self)) &*& [?q]lifetime_token(k);
    ens thread_token(t) &*& [q]lifetime_token(k) &*&
        match result {
            Option::None => self.len() < mid,
            Option::Some(r) => mid <= self.len() &*&
                full_borrow(k, <[T]>.full_borrow_content(t, r.0)) &*& full_borrow(k, <[T]>.full_borrow_content(t, r.1)) &*&
                r.0.len() == mid &*& r.1.len() == self.len() - mid &*&
                (r.0 as *T as pointer).address == (self as *T as pointer).address &*&
                (r.1 as *T as pointer).address == ((self as *T + mid) as pointer).address
        };

## How to check

With the VeriFast of `../mod.rs/README.md` on the PATH, as there:

    bash verify.sh
    bash ../mod.rs-callers-negative/verify.sh

The negative suite (`../mod.rs-callers-negative/mutants.txt`) has 10 mutants, five per function: two postconditions that also say
something false, and three bugs planted in the code. VeriFast must refuse each while it verifies that function.
