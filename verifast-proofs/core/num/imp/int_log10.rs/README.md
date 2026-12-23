# Challenge 30: the integer logarithms of `core::num::imp::int_log10`

`verified/lib.rs` is library/core/src/num/imp/int_log10.rs, made into a crate, with contracts and proofs. VeriFast verifies all 18
functions of the file against their contracts, with debug assertions on and off (504 statements), and the refinement checker checks
that `verified/` refines `original/`. A negative suite (`../int_log10.rs-negative`) has 56 mutants, false or off-by-one contracts and
bugs planted in the code, at least two for each function; VeriFast has to refuse each of them while it verifies the function that the
mutant changes.

| Function | Contract |
|---|---|
| `u8_impl`, `u16_impl`, `u32_impl`, `u64_impl`, `u128_impl` | for every input (also 0, which gives 0): the result is r for 10^r <= val < 10^(r+1), given as one range per result |
| `less_than_5` | for val < 100_000 (also 0): the same, results 0 to 4 |
| `u8`, `u16`, `u32`, `u64`, `u128`, `usize` | `is_ilog(10, val.get(), result)`: 10^result <= val < 10^(result+1), with `pow` a ghost fixpoint |
| `i8`, `i16`, `i32`, `i64`, `i128` | `None` exactly when val <= 0; otherwise `Some(r)` with `is_ilog(10, val, r)` |
| `panic_for_nonpositive_argument` | never returns; it panics |

Each function but `panic_for_nonpositive_argument` also never panics (`on_unwind_ens false`).

`is_ilog(b, n, r)` is `0 <= r && pow(b, r) <= n && n < pow(b, r + 1)`: r is the greatest r with b^r <= n. `pow(b, r)` is b multiplied by
itself r times, for 0 <= r < 128 (a recursive ghost fixpoint with 128 steps of fuel). So the wrappers' results are proved correct for
every input, and also that none of them overflows: VeriFast checks every `+`, `/` and `as` of the bodies.

The undefined behaviors that the challenge names are checked: each `assert_unchecked(result <= const { impl_fn(MAX) })` is proved
(its contract asks for the condition), the `NonZero::new_unchecked` of the `usize` wrapper is proved to get a value that is not 0, and
so is each addition and cast. The bit tricks of `u8_impl` and `less_than_5` are proved from what `>>`, `&` and `^` compute (below),
through proved lemmas: `x >> k` is x / 2^k, and the bits above the lowest k of `x & y` and `x ^ y` are the `&` and `^` of the bits of x
and y above the lowest k.

The `usize` wrapper is verified for the 64-bit configuration (the target of the repository's CI), where it calls the `u64` wrapper.
For 16 and 32 bits it calls the `u16` or `u32` wrapper, verified here too, and `val.get() as _` is then a `usize` of 16 or 32 bits,
which is not 0 because `val.get()` is not, so `new_unchecked` gets a value that is not 0 for each pointer width.

## How the crate is made

`verify.sh` checks the text of both files:

- `original/lib.rs` is the library's file, put into a module `crate::num::imp::int_log10` (so its paths `crate::num::NonZero`,
  `crate::hint::assert_unchecked` and `pub(in crate::num)` mean what they mean in core), with each invocation of the macros
  `define_unsigned_ilog10!` and `define_signed_ilog10!` replaced by its expansion (the macro's body, for each `ty => impl_fn`).
  `verify.sh` makes that text from the library and checks that `original/lib.rs` is the same, byte for byte.
- The code of `verified/lib.rs` (without comments and ghost code, indents taken off) is that of `original/lib.rs`, with four changes and
  no other: the private helper `less_than_5` is `unsafe`, so that it can have its documented domain as a precondition (VeriFast checks
  the contract of a safe function against the contract it makes from the signature, `req true`; outside its domain the helper's bit
  trick no longer gives the logarithm, and near 2^32 its additions overflow), and its three calls (in `u16_impl`, `u32_impl` and `u64_impl`) are in `unsafe` blocks. The refinement checker
  checks that this changes nothing that runs.

A call in a body resolves as in core: the helpers, the wrappers and `panic_for_nonpositive_argument` are the copies in the module.

## Callers

The helpers are private and called only in the module, each within the contract above (VeriFast checks those calls). The wrappers and
`panic_for_nonpositive_argument` are `pub(in crate::num)`; their callers in library/ are `NonZero::<uN>::ilog10` (nonzero.rs, which
passes its `NonZero`), the signed `checked_ilog10` (int_macros.rs, any value) and the `ilog`, `ilog2` and `ilog10` methods (the panic).
The contracts here ask nothing of them beyond the types.

## Scope: what is not covered yet

- **The public methods** (`ilog10`, `checked_ilog10`, `ilog2`, `checked_ilog2` of the integer types, `NonZero::ilog2` and
  `NonZero::ilog10`) are not in this crate.

## Assumptions

Nothing is assumed in this crate: no `assume`, no `assume_correct`, no automatic lemma, no VeriFast option but `skip_specless_fns`
(`verify.sh` checks this). It relies on these parts of the VeriFast named below, which are trusted:

1. What `>>`, `&` and `^` compute, one bit at a time, for values that are not negative (`bin/rust/prelude_core.rsspec`):
   `shiftright_zero`, `shiftright_step`, `bitand_uintN_zero`, `bitand_uintN_step`, `bitxor_uintN_zero`, `bitxor_uintN_step`.
2. `NonZero_u8_limits`, `NonZero_u16_limits`, `NonZero_u32_limits`, `NonZero_u64_limits`, `NonZero_u128_limits`: a `NonZero` value is
   not 0 (`bin/rust/std/lib.rsspec`, as `NonZero_usize_limits`).
3. The contract of `NonZero::<u64>::new_unchecked`: it asks for a value that is not 0, and gives a `NonZero` with that value, owned
   (as `close_NonZero_usize_own` says for usize, owning a `NonZero` takes nothing).
4. The contracts of `cast_unsigned` for `i8` to `i128` (two's complement), of `NonZero::get`, and of `hint::assert_unchecked`.
5. The contract of `core::panicking::panic_fmt` (it does not return).

## VeriFast

The proof needs commit 83a00989775786ae79a7c01c82aa7dcf62d10e28 of https://github.com/tonygair/verifast (branch
`fn-item-local-2026-12-23`), which is VeriFast 26.10 with these changes: items 1 to 4 in its specs (with tests), and a change in its MIR
exporter, so that a function item stored in a local of its own type and called through it (`let impl_fn = u64; impl_fn(...)`) is the
direct call of that function. CI builds it from source (`build-verifast.sh`, which checks the commit and its Git tree), with the Rust
toolchain nightly-2026-09-25.

    bash build-verifast.sh /some/dir
    export PATH=/some/dir/bin:$PATH
    bash verify.sh
    bash ../int_log10.rs-negative/verify.sh
