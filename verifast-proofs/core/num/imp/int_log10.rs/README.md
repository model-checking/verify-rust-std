# Challenge 30: safety and correctness of the integer logarithms

`verified/lib.rs` is library/core/src/num/imp/int_log10.rs, made into a crate, with copies of the 60 public methods of the challenge,
with contracts and proofs. VeriFast verifies 78 functions against their contracts, with debug assertions on and off (1321 statements):

- all 18 functions of int_log10.rs: the helpers `u8_impl`, `less_than_5`, `u16_impl`, `u32_impl`, `u64_impl`, `u128_impl`, the wrappers
  `u8`, `u16`, `u32`, `u64`, `u128`, `usize`, `i8`, `i16`, `i32`, `i64`, `i128`, and `panic_for_nonpositive_argument`;
- `ilog10`, `checked_ilog10`, `ilog2` and `checked_ilog2` of the twelve integer types (u8 .. u128, usize, i8 .. i128, isize);
- `NonZero::<T>::ilog10` and `NonZero::<T>::ilog2` for the six unsigned T.

The refinement checker checks that `verified/` refines `original/`. A negative suite (`../int_log10.rs-negative`) has 193 mutants, false or
off-by-one contracts and bugs planted in the code, at least two for each function; VeriFast has to refuse each of them while it verifies
the function that the mutant changes.

## What is proved

`std::num::is_ilog(b, n, r)` means `0 <= r && r < 255 && b^r <= n && n < b^(r+1)`: r is the greatest r with b^r <= n, with powers
taken mathematically (`std::num::ilog_pow`, a recursive definition, by squaring, which is b^r for r < 256; every logarithm of an integer
type is at most 127).

| Function | Contract |
|---|---|
| `checked_ilog10`, `checked_ilog2` (unsigned) | `None` exactly when self is 0; otherwise `Some(r)` with `is_ilog(10 or 2, self, r)`; never panics |
| `checked_ilog10`, `checked_ilog2` (signed) | `None` exactly when self <= 0; otherwise `Some(r)` with `is_ilog(10 or 2, self, r)`; never panics |
| `ilog10`, `ilog2` | if it returns, self > 0 and `is_ilog(10 or 2, self, result)`; if it panics, self <= 0 (unsigned: self is 0) |
| `NonZero::<T>::ilog10`, `ilog2` | `is_ilog(10 or 2, self.get(), result)`; never panics |
| int_log10.rs wrappers `u8` .. `usize` | `is_ilog(10, val.get(), result)`; never panics |
| int_log10.rs wrappers `i8` .. `i128` | `None` exactly when val <= 0; otherwise `Some(r)` with `is_ilog(10, val, r)`; never panics |
| `u8_impl` .. `u128_impl` | for every input (also 0, which gives 0): the result is r for 10^r <= val < 10^(r+1), as one range per result |
| `less_than_5` | for val < 100_000 (also 0): the same, results 0 to 4 |
| `panic_for_nonpositive_argument` | never returns; it panics |

VeriFast also checks every arithmetic operation of the bodies (no overflow or underflow) and the safety conditions of the unsafe
operations: each `assert_unchecked(result <= const { impl_fn(MAX) })`, the `NonZero::new_unchecked` of the `usize` wrapper (its value is
not 0), and the `ctlz_nonzero` of the signed `checked_ilog2` (its argument is not 0). The bit tricks of `u8_impl` and `less_than_5` are
proved from what `>>`, `&` and `^` compute (below), through proved lemmas: `x >> k` is x / 2^k, and the bits above the lowest k of `x & y`
and `x ^ y` are the `&` and `^` of the bits of x and y above the lowest k.

Pointer width: the repository's CI targets 64 bits, and so does the proof. For 16 and 32 bits it is argued, not verified: there the
`usize` wrapper calls the `u16` or `u32` wrapper (verified here), `isize`'s `ActualT` is `i16` or `i32` (verified here), and
`val.get() as _` and `self as $ActualT` are casts between types of the same width, which keep the value (not 0 for `NonZero::new_unchecked`).

## How the crate is made

`verify.sh` checks the text of both files:

- `original/lib.rs` is the library's int_log10.rs, put into a module `crate::num::imp::int_log10` (so that its paths
  `crate::num::NonZero`, `crate::hint::assert_unchecked` and `pub(in crate::num)` mean what they mean in core), with each invocation of
  `define_unsigned_ilog10!` and `define_signed_ilog10!` replaced by its expansion; then the 60 methods. core's methods are inherent
  methods of core's types, which another crate cannot define, so each copy is the method of a local trait implemented for the type
  (`NonZeroIlog10`, `SignedCheckedIlog10`, ...), with core's body, which `verify.sh` takes from library/core/src/num/uint_macros.rs,
  int_macros.rs and nonzero.rs, with `$Int` and `$ActualT` replaced (`ActualT` as library/core/src/num/mod.rs gives it; for `isize`,
  that of 64-bit targets). In their bodies, `imp::int_log10::...` is the module and `intrinsics` is core's, as in core. The unsigned
  `checked_ilog10` and `checked_ilog2` are at the crate root (VeriFast's ghost commands after an expression work there only; their bodies
  name only `NonZero`). `verify.sh` makes that text from the library and checks that `original/lib.rs` is the same, byte for byte.
- The code of `verified/lib.rs` (without comments and ghost code; indents, and blanks before a line-ending `,`, taken off) is that of
  `original/lib.rs`, with four changes and no other: the private helper `less_than_5` is `unsafe`, so that it can have its documented
  domain as a precondition (VeriFast checks the contract of a safe function against the one it makes from the signature, `req true`;
  outside its domain the bit trick no longer gives the logarithm, and near 2^32 its additions overflow), and its three calls are in
  `unsafe` blocks. The refinement checker checks that this changes nothing that runs.

A call in a copy's body of another method of core's type (`self.checked_ilog10()`, `x.ilog10()`, `x.ilog2()`) resolves, as in core, to
core's method, not to the copy. So VeriFast's specs have a contract for each of these core methods (36), and `verify.sh` checks that
each is, line for line, the contract proved here for the copy of that method (for `NonZero::ilog10` and `ilog2`, with `req true` in place
of the ownership of `self` that the copies, safe methods, ask for; owning a `NonZero` takes nothing). So no contract of these methods is
used that is not proved here.

Not checked by `verify.sh`: that each method's text sits in the macro arm (signed, unsigned) its file name implies, and that `imp` in
nonzero.rs is `crate::num::imp`; each signature is required to be in its file once.

## Assumptions

Nothing is assumed in this crate: no `assume`, no `assume_correct`, no automatic lemma, no VeriFast option but `skip_specless_fns`
(`verify.sh` checks this). It relies on these parts of the VeriFast named below, which are trusted:

1. What `>>`, `&` and `^` compute, one bit at a time, for values that are not negative (`bin/rust/prelude_core.rsspec`).
2. `NonZero_<T>_limits` and `close_NonZero_<T>_own` for the unsigned T (a `NonZero` value is not 0; owning one takes nothing), as the
   existing ones for `usize`.
3. The contracts of `NonZero::new` (for the unsigned types: `None` exactly when the value is 0), `NonZero::get`,
   `NonZero::<u64>::new_unchecked`, `NonZero::<T>::leading_zeros` (r leading zeros: `is_ilog(2, self.get(), BITS - 1 - r)`),
   `intrinsics::ctlz_nonzero` (the same, for a positive value of a signed type), `cast_unsigned` for `i8` .. `i128` (two's complement),
   `hint::assert_unchecked` and `panicking::panic_fmt`.
4. The definitions `ilog_pow` (recursive) and `is_ilog` (a new symbol, defined by the two lemmas `is_ilog_intro` and `is_ilog_elim`).
5. The 36 contracts of core's methods above, each checked by `verify.sh` against the one proved here.

## VeriFast

The proof needs commit c014670160db02e47ff9b416cf47f24ca8386935 of https://github.com/tonygair/verifast (branch
`ch30-methods-specs-2026-12-23`), which is VeriFast 26.10 with these changes, with tests: the specs above, and a change in its MIR
exporter so that a function item stored in a local of its own type and called through it (`let impl_fn = u64; impl_fn(...)`) is the
direct call of that function. CI builds it from source (`build-verifast.sh`, which checks the commit and its Git tree), with the Rust
toolchain nightly-2026-09-25.

    bash build-verifast.sh /some/dir
    export PATH=/some/dir/bin:$PATH
    bash verify.sh
    bash ../int_log10.rs-negative/verify.sh
