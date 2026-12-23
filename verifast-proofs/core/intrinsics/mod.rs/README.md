# Challenge 2: methods of core that call `ptr_offset_from`, `ptr::copy`, `ptr::copy_nonoverlapping` and `ptr::write_bytes`

`verified/lib.rs` has copies of 15 methods of core. VeriFast verifies each against its contract, with debug assertions on and off.

| Method | core | calls |
|---|---|---|
| `<*const T>::offset_from` | ptr/const_ptr.rs | the intrinsic `ptr_offset_from` |
| `<*const T>::copy_to`, `copy_to_nonoverlapping` | ptr/const_ptr.rs | `ptr::copy`, `ptr::copy_nonoverlapping` |
| `<*mut T>::offset_from` | ptr/mut_ptr.rs | `<*const T>::offset_from` |
| `<*mut T>::copy_to`, `copy_to_nonoverlapping`, `copy_from`, `copy_from_nonoverlapping`, `write_bytes` | ptr/mut_ptr.rs | `ptr::copy`, `ptr::copy_nonoverlapping`, `ptr::write_bytes` |
| `NonNull::offset_from` | ptr/non_null.rs | `<*mut T>::offset_from` |
| `NonNull::copy_to`, `copy_to_nonoverlapping`, `copy_from`, `copy_from_nonoverlapping`, `write_bytes` | ptr/non_null.rs | `ptr::copy`, `ptr::copy_nonoverlapping`, `ptr::write_bytes` |

## How the copies are made

core's methods are inherent methods of `*const T`, `*mut T` and `NonNull<T>`. Another crate cannot define those, so each copy is the
method of a local trait (`ConstPtr`, `MutPtr`, `NonNullPtr`) implemented for that type. `verify.sh` checks that each copy has core's
signature (without `pub const`, which a trait method cannot have), where clause and body, compared without comments, with the files of
`library/core/src/ptr/`. A call in a body resolves as it does in core: an inherent method of core's type comes before a trait method,
and `copy`, `copy_nonoverlapping` and `write_bytes` are core's `ptr::` functions. (The mutant `S-mut-offset_from-zst` of the negative
suite shows that the call in `<*mut T>::offset_from` is to core's `<*const T>::offset_from`, not to the copy.)

`original/lib.rs` is `verified/lib.rs` without its ghost code; `verify.sh` checks that, and runs the refinement checker on the two.

## What is proved

For each method: if the caller meets the precondition, the method has no undefined behavior that VeriFast checks (no access to memory
it has no permission for, no misaligned or dangling access, no arithmetic overflow, the preconditions of the functions it calls hold),
and the postcondition holds when it returns. `<*const T>::offset_from` panics exactly when T is zero-sized (its `on_unwind_ens`), and for
every other T returns the distance in units of T. The other methods never panic.

The contracts are as wide as the bodies allow, given the contracts of what they call:

- `<*const T>::offset_from` asks nothing for a zero-sized T, as core's body panics before the intrinsic. For any other T it asks what
  `ptr_offset_from` asks.
- `<*mut T>::offset_from` and `NonNull::offset_from` ask for a T that is not zero-sized: they call core's `<*const T>::offset_from`,
  which VeriFast's MIR translator reads as the intrinsic `ptr_offset_from`. Every caller of these in library/ (dec2flt's parser on
  `u8`, `byte_offset_from` through `cast::<u8>()`, the Kani harnesses) uses a T that is not zero-sized.
- The other twelve ask what `ptr::copy`, `ptr::copy_nonoverlapping` or `ptr::write_bytes` asks, for the same pointers.

## Assumptions

Nothing is assumed in this crate: no `assume`, no `assume_correct`, no lemma of its own. It relies on these parts of the VeriFast named
below (std/lib.rsspec and the MIR translator), which are trusted:

1. The contract of the intrinsic `std::intrinsics::ptr_offset_from`.
2. The contracts of `std::ptr::copy`, `std::ptr::copy_nonoverlapping` and `std::ptr::write_bytes` (core's functions that wrap the
   intrinsics `copy`, `copy_nonoverlapping` and `write_bytes`).
3. The MIR translator reads a call of `<*const T>::offset_from` or `<*mut T>::offset_from` as a call of `ptr_offset_from`.
4. The contracts of `NonNull::as_ptr`, `mem::size_of`, and the prelude lemmas `is_valid_layout_size_of_align_of`,
   `is_power_of_2_pos` and `div_rem_nonneg` (that the size of a type is at most `isize::MAX`).

A note on the contracts of `copy_to` and `copy_from`: like that of `ptr::copy`, the postcondition is written in the cases of the
precondition (`ens` inside `req`). VeriFast checks those, and neither checks nor gives to a caller the `ens` after `req`, which is only
`true` here. The negative suite's `P-*-copy_to` and `P-*-copy_from` mutants therefore change the `ens` inside the precondition.

## VeriFast

This proof needs a VeriFast that is not a release: the public branch `ptr-eq-by-address-2026-12-23` of
https://github.com/tonygair/verifast, commit `5295a0e6`, with the toolchain nightly-2026-09-25. Put its `bin` directory on the PATH,
and the toolchain's `bin` before any other `rustc` (VeriFast's Rust front end loads that toolchain's rustc_driver):

    export PATH=<verifast>/bin:$HOME/.rustup/toolchains/nightly-2026-09-25-<host>/bin:$PATH
    bash verify.sh
    bash ../mod.rs-negative/verify.sh

## Negative tests

`../mod.rs-negative/mutants.txt` lists 32 mutants: for each of the 15 methods, a false postcondition (`P-*`) and a planted bug in the
body (`M-*`); a false claim that `<*const T>::offset_from` never panics (`U-*`); and the precondition of `<*mut T>::offset_from` without
the condition that T is not zero-sized (`S-*`). Each has to be refused by VeriFast while it verifies the method it changes.
