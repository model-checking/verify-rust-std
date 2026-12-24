# Challenge 30: the integer logarithms of `core::num::imp::int_log10`, and `NonZero::ilog10` and signed `checked_ilog10`

`verified/lib.rs` is library/core/src/num/imp/int_log10.rs, made into a crate, with copies of 12 methods of core that call it, with
contracts and proofs. VeriFast verifies 30 functions against their contracts, with debug assertions on and off (541 statements): all 18
functions of int_log10.rs, `NonZero::<T>::ilog10` for the six unsigned T, and `checked_ilog10` of the six signed types. The refinement
checker checks that `verified/` refines `original/`. A negative suite (`../int_log10.rs-negative`) has 91 mutants, false or off-by-one
contracts and bugs planted in the code, at least two for each function; VeriFast has to refuse each of them while it verifies the
function that the mutant changes.

| Method (copy) | Contract |
|---|---|
| `NonZero::<T>::ilog10`, T = u8, u16, u32, u64, u128, usize | `is_ilog(10, self.get(), result)`; never panics |
| `T::checked_ilog10`, T = i8, i16, i32, i64, i128, isize | `None` exactly when self <= 0; otherwise `Some(r)` with `is_ilog(10, self, r)`; never panics |

Each method is the method of a local trait (`NonZeroIlog10`, `SignedCheckedIlog10`) implemented for the type, with core's body
(core's methods are inherent methods of core's types, which another crate cannot define). `verify.sh` takes the body from
library/core/src/num/nonzero.rs and int_macros.rs, with `$Int` and `$ActualT` replaced (the `ActualT` of each signed type as
library/core/src/num/mod.rs gives it; for `isize`, that of 64-bit targets, `i64`). For 16- and 32-bit targets, `isize::checked_ilog10`
is argued, not verified: there its `ActualT` is `i16` or `i32`, of the same width as `isize`, so `self as $ActualT` keeps the value, and
the `i16` and `i32` wrappers are verified here. The bodies' calls `imp::int_log10::...` are the
copies of the module, as in core.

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
The 16- and 32-bit paths are argued here, not verified (the challenge allows this): there it calls the `u16` or `u32` wrapper,
verified here too, and `val.get() as _` is then a cast from `usize` to a type of the same width, so it keeps the value, which is not
0 because `val.get()` is not; so `new_unchecked` gets a value that is not 0 for each pointer width. (VeriFast here has a contract of
`new_unchecked` only for `u64`.)

## How the crate is made

`verify.sh` checks the text of both files:

- `original/lib.rs` is the library's file, put into a module `crate::num::imp::int_log10` (so its paths `crate::num::NonZero`,
  `crate::hint::assert_unchecked` and `pub(in crate::num)` mean what they mean in core), with each invocation of the macros
  `define_unsigned_ilog10!` and `define_signed_ilog10!` replaced by its expansion (the macro's body, for each `ty => impl_fn`), and
  after the module, in `crate::num`, the two traits and their 12 impls with core's method bodies (above). `verify.sh` makes that text
  from the library and checks that `original/lib.rs` is the same, byte for byte.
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

- **The other public methods**: `ilog10`, `checked_ilog10`, `ilog2`, `checked_ilog2` of the unsigned types, `ilog10`, `ilog2` and
  `checked_ilog2` of the signed types, and `NonZero::ilog2`. Their bodies call core's own methods (`self.checked_ilog10()`,
  `NonZero::new(self)`, `x.ilog2()`, `self.leading_zeros()`) or the intrinsic `ctlz_nonzero`, which resolve to core, not to copies,
  so VeriFast needs contracts for those. `NonZero::new` is generic over the integer type, and VeriFast's contract language cannot yet
  compare a value of a type parameter with 0; `leading_zeros` and `ctlz_nonzero` have no contract about their result in VeriFast.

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
