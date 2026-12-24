# Challenge 29 (partial): functions of `alloc::boxed`

VeriFast verifies four of the nine unsafe functions of the challenge against their contracts, with debug assertions on and off, and
with the paths after a panic:

| Function | library/alloc/src/boxed.rs | body |
|---|---|---|
| `Box<T, A>::from_raw_in` | `impl<T: ?Sized, A: Allocator> Box<T, A>` | `Box(BoxRaw::new_unchecked(raw), alloc)` |
| `Box<T, A>::from_non_null_in` | `impl<T: ?Sized, A: Allocator> Box<T, A>` | calls `from_raw_in` |
| `Box<T>::from_raw` | `impl<T: ?Sized> Box<T>` | calls `from_raw_in` with `Global` |
| `Box<T>::from_non_null` | `impl<T: ?Sized> Box<T>` | calls `from_raw` |

It also verifies the private helper `BoxRaw::<T>::new_unchecked`, which they call. `T` is any type, sized or not (a slice, `str`, a
trait object), and `A` any allocator.

## How the crate is made

`Box` is the compiler's lang item `owned_box`, so its functions can only be compiled in the crate that defines it. The crate in
`original/` and `verified/` is therefore a whole `alloc`: the copy of the `alloc` of Rust nightly-2026-09-25 (the toolchain of
VeriFast) that VeriFast keeps in its own tests (`tests/rust/safe_abstraction/vec/original`, without its annotations), in which
`boxed.rs` and `boxed/` are this repository's `library/alloc/src/boxed.rs` and `library/alloc/src/boxed/`. `verify.sh` checks all of
this, file by file and line by line:

- `original/boxed.rs` and `original/boxed/` are the library's files with exactly the changes in `library-edits.txt`. The library
  follows a newer toolchain (nightly-2026-11-21), and these are what the older compiler does not accept: six attribute lines it does
  not know (`#[rustc_assert_variance(covariant)]`, `#[lint::as_ptr]`, `#[lint::never_returns_null_ptr]`), which change no code; and,
  in the private `downcast_error` of `boxed/convert.rs`, the call of `core::error::error_type_id`, which its core does not have.
  `downcast_error` and the three `<dyn Error>::downcast` that call it are therefore not claimed.
- The rest of `original/` is VeriFast's copy with exactly the changes in `copy-edits.txt`: in four files, the version in
  `#[stable(feature = "allocator_api" / "smart_pointer_map", since = ...)]` is the library's `1.100.0`, as in its `boxed.rs`.
- `verified/` is `original/` but for `boxed.rs`, and the code of `verified/boxed.rs` (without comments and ghost code) is that of
  `original/boxed.rs`, character for character; the only change of layout is that the `{` of a body with a contract is on a line of
  its own. The refinement checker compares the compiled bodies of the two crates too.

The `Box` of the library is `Box(BoxRaw<T>, A)`, with `BoxRaw { pointer: NonNull<T>, _marker: PhantomData<T> }`; the older compiler
compiles it, as `Box.0.0.0` is still the pointer.

## What is proved

For each function: if the caller meets the precondition, the function has no undefined behavior that VeriFast checks and never
panics, and the postcondition holds. The contracts are in `contracts.txt`, which `verify.sh` checks is exactly the ghost text of
`verified/boxed.rs`.

- Precondition: `raw` is not null (for the `NonNull` versions VeriFast knows it) and aligned for its value (`align_of_val`); the
  caller has the value at `raw` (`points_to_at_lft(k, raw, value)`) for a lifetime `k` that is alive (a fraction of its
  `lifetime_token`); and unless the value is zero-sized, `raw` is the start of a block of an allocator, of the layout
  `Layout::for_value(raw)`. A `Box` that is dangling, misaligned or points to an invalid value is itself an invalid value, so these
  are part of what the functions need, not only of what a box needs later.
- Postcondition: the box points to `raw` (and, for the `_in` versions, holds `alloc`), the lifetime token is given back, and the
  value and the block are given back as `Box_owns(raw, raw as *u8, k, value)` (defined in `verified/boxed.rs`; `from_raw_in`
  closes it).

`Box_owns` is a record of what the new box owns, not a guard: nothing here stops a caller from opening it and using the memory again
(for instance to make a second box of the same pointer), or from ending the lifetime `k` later. Saying that a box keeps what it owns
for as long as it lives takes VeriFast's meaning of a valid `Box` (its `own` predicate), which is not defined here (see "Scope").
So what is proved is that these four functions themselves have no undefined behavior and make a box that, when it is made, points
to an aligned valid value in its block; not what a caller does with it afterwards.

What the bodies use is only that `raw` is not null, and, for `from_raw` and the `NonNull` versions, that they can give `from_raw_in`
what it asks for. The alignment and the lifetime token are the documented condition and are held only by `contracts.txt`; the
mutants `V-...` and `B-...` show that the value and the block cannot be left out where a callee needs them.

The contracts do not name the allocator of the block (that would take an `Allocator` chunk for `alloc`, and for `Global` this crate
has no lemma that makes one, so a caller of `from_raw` could not give it). For a zero-sized value the caller still needs a points-to
chunk at `raw` and a proof that `raw` is aligned (for an aligned dangling pointer to an empty `[u32]` both can be given; for an
empty `[u8]` at a dangling address VeriFast cannot show the alignment, although the call is valid in Rust; for other zero-sized types
and for `dyn` values this was not tried). There the contracts are narrower than the documentation. The library's calls of these functions (in boxed.rs, boxed/convert.rs, str.rs, byte_str.rs, raw_vec, io/error.rs and Arc)
were read, not proved: they pass pointers from a box or from an allocation of their own.

The only undefined behavior in the bodies themselves is `NonNull::new_unchecked` of a null pointer. The negative suite in
`../boxed.rs-negative` (18 mutants, each refused while VeriFast verifies the function it changes) shows that the non-null condition is
needed (`R-...`), that each postcondition is checked (`P-...`, `E-...`, `G-...`), and that the whole value and the block have to be
given (`V-...`, `B-...`).

## Scope: what is not covered

- **The other five unsafe functions.** `Box<[MaybeUninit<T>], A>::assume_init` calls `into_raw_with_allocator`, whose body uses the
  built-in dereference of a `Box`; inside `alloc` itself, this VeriFast reads that dereference as a call of the contract of
  `std::boxed::Box::as_mut_ptr`, which is for another type, and it does not take the outcome of that call when the paths after a
  panic are checked. That takes a change of VeriFast. `Box<MaybeUninit<T>, A>::assume_init` is a `transmute_unchecked` of the box,
  which VeriFast refuses (an unknown transmute). The three `downcast_unchecked` are not done yet.
- **The safe functions.** VeriFast checks a safe function against the meaning of its types, which for `Box` takes a definition of
  what a valid box owns (`<Box<T, A>>.own`), and with it two facts that this VeriFast cannot prove for an unsized `T`: that `Box` is
  covariant, and that it is `Send` when `T` and `A` are.
- **What a box owns, for the rest of the library.** `Box_owns` ties the value and the block to the box's pointer only. VeriFast's
  meaning of a valid `Box<T, A>` (its `own` predicate, which the safe functions need) is not defined here; see above.

## Assumptions

Nothing is assumed in this crate: no `assume`, no `assume_correct`, no lemma of its own, and VeriFast runs without `-allow_assume`.
VeriFast runs with `-allow_dead_code`, as the cleanup after a panic in `from_raw_in` and `from_non_null_in` (it drops `alloc`) is never
reached; `verify.sh` first runs VeriFast without it and checks that these are the only unreachable blocks. The proof relies on these
trusted parts of the VeriFast named below (std/lib.rsspec and the MIR translator):

1. The contract of `NonNull::new_unchecked` (it asks for a non-null pointer; the result's `as_ptr()` is that pointer).
2. The translation of the crate's MIR, and of the Box layout above, by VeriFast's MIR exporter and translator.

## VeriFast

Commit `5295a0e677b552a7afc5beed443bb52017da45ff` of https://github.com/tonygair/verifast (branch `ptr-eq-by-address-2026-12-23`),
VeriFast 26.10 with changes that are not yet in a release, the same as the proof of Challenge 2. `build-verifast.sh` builds it from
source, checking the commit and its Git tree, and the workflow `.github/workflows/verifast-challenge-29.yml` runs `verify.sh` and the
negative suite in `../boxed.rs-negative` with it.

    bash build-verifast.sh <dir>
    export PATH=<dir>/bin:$HOME/.rustup/toolchains/nightly-2026-09-25-<host>/bin:$PATH
    bash verify.sh
    bash ../boxed.rs-negative/verify.sh
