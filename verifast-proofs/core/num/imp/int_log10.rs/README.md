# Challenge 30: the integer logarithms of `core::num::imp::int_log10`

`verified/lib.rs` is library/core/src/num/imp/int_log10.rs, made into a crate, with contracts and proofs. VeriFast verifies 17 functions
against their contracts, with debug assertions on and off (496 statements), and the refinement checker checks that `verified/` refines
`original/`. A negative suite (`../int_log10.rs-negative`) has 53 mutants, false or off-by-one contracts and bugs planted in the code, at
least two for each function; VeriFast has to refuse each of them while it verifies the function that the mutant changes.

| Function | Contract |
|---|---|
| `u8_impl`, `u16_impl`, `u32_impl`, `u64_impl`, `u128_impl` | for every input (also 0, which gives 0): the result is r for 10^r <= val < 10^(r+1), given as one range per result |
| `less_than_5` | for val < 100_000 (also 0): the same, results 0 to 4 |
| `u8`, `u16`, `u32`, `u64`, `u128` | `is_ilog(10, val.get(), result)`: 10^result <= val < 10^(result+1), with `pow` a ghost fixpoint |
| `i8`, `i16`, `i32`, `i64`, `i128` | `None` exactly when val <= 0; otherwise `Some(r)` with `is_ilog(10, val, r)` |
| `panic_for_nonpositive_argument` | never returns; it panics |

`is_ilog(b, n, r)` is `0 <= r && pow(b, r) <= n && n < pow(b, r + 1)`: r is the greatest r with b^r <= n. `pow(b, r)` is b multiplied by
itself r times, for 0 <= r < 128 (a recursive ghost fixpoint with 128 steps of fuel). So the wrappers' results are proved correct for
every input, and also that none of them overflows: VeriFast checks every `+`, `/` and `as` of the bodies.

The undefined behaviors that the challenge names are checked: each `assert_unchecked(result <= const { impl_fn(MAX) })` is proved
(its contract asks for the condition), and so is each addition and cast. The bit tricks of `u8_impl` and `less_than_5` are proved from
what `>>`, `&` and `^` compute (below), through proved lemmas: `x >> k` is x / 2^k, and the bits above the lowest k of `x & y` and `x ^ y`
are the `&` and `^` of the bits of x and y above the lowest k.

## How the crate is made

`verify.sh` checks the text of both files:

- `original/lib.rs` is the library's file, put into a module `crate::num::imp::int_log10` (so its paths `crate::num::NonZero`,
  `crate::hint::assert_unchecked` and `pub(in crate::num)` mean what they mean in core), with each invocation of the macros
  `define_unsigned_ilog10!` and `define_signed_ilog10!` replaced by its expansion (the macro's body, for each `ty => impl_fn`), and
  without the function `usize` (below). `verify.sh` makes that text from the library and checks that `original/lib.rs` is the same,
  byte for byte.
- The code of `verified/lib.rs` (without comments and ghost code, indents taken off) is that of `original/lib.rs`, with four changes and
  no other: the private helper `less_than_5` is `unsafe`, so that it can have its documented domain as a precondition (VeriFast checks
  the contract of a safe function against the contract it makes from the signature, `req true`, and outside its domain the helper's
  additions overflow), and its three calls (in `u16_impl`, `u32_impl` and `u64_impl`) are in `unsafe` blocks. The refinement checker
  checks that this changes nothing that runs.

A call in a body resolves as in core: the helpers, the wrappers and `panic_for_nonpositive_argument` are the copies in the module.

## Callers

The helpers are private and called only in the module, each within the contract above (VeriFast checks those calls). The wrappers and
`panic_for_nonpositive_argument` are `pub(in crate::num)`; their callers in library/ are `NonZero::<uN>::ilog10` (nonzero.rs, which
passes its `NonZero`), the signed `checked_ilog10` (int_macros.rs, any value) and the `ilog`, `ilog2` and `ilog10` methods (the panic).
The contracts here ask nothing of them beyond the types.

## Scope: what is not covered yet

- **The wrapper `usize`.** It stores a function item in a local (`let impl_fn = u64;`) and calls it through the local. VeriFast's MIR
  translator does not translate a function item used as a value ("Invalid operand translation for Rvalue"), so the function is left out
  of both crates. It needs a change in the translator.
- **The public methods** (`ilog10`, `checked_ilog10`, `ilog2`, `checked_ilog2` of the integer types, `NonZero::ilog2` and
  `NonZero::ilog10`) are not in this crate.

## Assumptions

Nothing is assumed in this crate: no `assume`, no `assume_correct`, no automatic lemma, no VeriFast option but `skip_specless_fns`
(`verify.sh` checks this). It relies on these parts of the VeriFast named below, which are trusted:

1. What `>>`, `&` and `^` compute, one bit at a time, for values that are not negative (`bin/rust/prelude_core.rsspec`):
   `shiftright_zero`, `shiftright_step`, `bitand_uintN_zero`, `bitand_uintN_step`, `bitxor_uintN_zero`, `bitxor_uintN_step`.
2. `NonZero_u8_limits`, `NonZero_u16_limits`, `NonZero_u32_limits`, `NonZero_u64_limits`, `NonZero_u128_limits`: a `NonZero` value is
   not 0 (`bin/rust/std/lib.rsspec`, as `NonZero_usize_limits`).
3. The contracts of `cast_unsigned` for `i8` to `i128` (two's complement), of `NonZero::get`, and of `hint::assert_unchecked`.
4. The contract of `core::panicking::panic_fmt` (it does not return).

## VeriFast

The proof needs commit b351cc509f8bb2156797a2d502d7005a757192e4 of https://github.com/tonygair/verifast (branch
`ch30-specs-2026-12-23`), which adds items 1 and 2 and the `cast_unsigned` contracts to VeriFast 26.10's specs, with tests. (It also
adds a contract for `NonZero::<u64>::new_unchecked`, for the wrapper `usize`, which this crate does not use yet.) CI builds
it from source (`build-verifast.sh`, which checks the commit and its Git tree), with the Rust toolchain nightly-2026-09-25.

    bash build-verifast.sh /some/dir
    export PATH=/some/dir/bin:$PATH
    bash verify.sh
    bash ../int_log10.rs-negative/verify.sh
