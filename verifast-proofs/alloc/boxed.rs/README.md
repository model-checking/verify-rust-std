# Challenge 29 (partial): functions of `alloc::boxed`

VeriFast verifies four of the nine unsafe functions of the challenge against their contracts, and one of its safe functions, with
debug assertions on and off, and with the paths after a panic:

| Function | library/alloc/src/boxed.rs | body |
|---|---|---|
| `Box<T, A>::from_raw_in` | `impl<T: ?Sized, A: Allocator> Box<T, A>` | `Box(BoxRaw::new_unchecked(raw), alloc)` |
| `Box<T, A>::from_non_null_in` | `impl<T: ?Sized, A: Allocator> Box<T, A>` | calls `from_raw_in` |
| `Box<T>::from_raw` | `impl<T: ?Sized> Box<T>` | calls `from_raw_in` with `Global` |
| `Box<T>::from_non_null` | `impl<T: ?Sized> Box<T>` | calls `from_raw` |
| `Box<T, A>::into_raw_with_allocator` (safe) | `impl<T: ?Sized, A: Allocator> Box<T, A>` | `&raw mut **b` of a `ManuallyDrop` of the box, and a `ptr::read` of its allocator |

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
(for instance to make a second box of the same pointer), or from ending the lifetime `k` later. So what is proved for these four
functions is that they themselves have no undefined behavior and make a box that, when it is made, points to an aligned valid value
in its block; not what a caller does with it afterwards. (They are unsafe, so VeriFast checks them against their contracts only.)

`into_raw_with_allocator` is safe, so VeriFast checks it against the meaning of its types: for any valid `Box<T, A>` it must give a
valid `(*mut T, A)`. A valid box is defined in `verified/boxed.rs` as `<Box<T, A>>.own(t, b)`: the allocator `b.1` (its `Allocator`
chunk, with its `alloc_id`); the value at the box's pointer for the allocator's lifetime (`points_to_at_lft(alloc_id.lft, ...)`) and
the value's own validity (`<T>.own`); the pointer aligned for the value (`align_of_val`); and, unless the value is zero-sized, the
allocator's block at that pointer, of the layout `Layout::for_value`. Its contract says that it gives back the box's own pointer
(`result.0 == b.0.pointer.as_ptr()`), the allocator, and the value and the block, which the caller is then responsible for; its
`safety_proof` shows that this is a valid `(*mut T, A)` (the pointer is a raw pointer, the allocator is valid, and the value and the
block are leaked, as the function itself does).

What the bodies use is only that `raw` is not null, and, for `from_raw` and the `NonNull` versions, that they can give `from_raw_in`
what it asks for. The alignment and the lifetime token are the documented condition and are held only by `contracts.txt`; the
mutants `V-...` and `B-...` show that the value and the block cannot be left out where a callee needs them.

The contracts do not name the allocator of the block (that would take an `Allocator` chunk for `alloc`, and for `Global` this crate
has no lemma that makes one, so a caller of `from_raw` could not give it). For a zero-sized value the caller still needs a points-to
chunk at `raw` and a proof that `raw` is aligned (for an aligned dangling pointer to an empty `[u32]` both can be given; for an
empty `[u8]` at a dangling address VeriFast cannot show the alignment, although the call is valid in Rust; for other zero-sized types
and for `dyn` values this was not tried). There the contracts are narrower than the documentation. The library's calls of these functions (in boxed.rs, boxed/convert.rs, str.rs, byte_str.rs, raw_vec, io/error.rs and Arc)
were read, not proved: they pass pointers from a box or from an allocation of their own.

The only undefined behavior in the bodies of the four unsafe functions is `NonNull::new_unchecked` of a null pointer. The negative
suite in `../boxed.rs-negative` (27 mutants) shows that the non-null condition is needed (`R-...`), that each postcondition is checked
(`P-...`, `E-...`, `G-...`), and that the whole value and the block have to be given (`V-...`, `B-...`); for
`into_raw_with_allocator`, also that it cannot claim to give the allocator twice (`A-...`) or a block for a zero-sized value
(`Z-...`). Each of these is refused by VeriFast while it verifies the function it changes, or, for `into_raw_with_allocator`, while it
checks that function's contract against the meaning of its types. (No planted bug in the code of `into_raw_with_allocator` is
used: it is a `const fn`, so rustc refuses any change that drops a value, and its pointer is of an unsized type, for which VeriFast
has no pointer arithmetic.) Three `W-...` mutants make a trusted lemma stronger, and false (see "Assumptions"); VeriFast accepts them, so they
are refused by `verify.sh` instead. A fourth, `W-own`, makes the definition `<Box<T, A>>.own` weaker, and `verify.sh` refuses it too.

## Scope: what is not covered

- **The other five unsafe functions.** `Box<[MaybeUninit<T>], A>::assume_init` calls `into_raw_with_allocator` (now verified), and
  then needs to turn the value at a `*[MaybeUninit<T>]` into the value at a `*[T]`, which this VeriFast has for arrays but not for a
  slice's points-to; not tried further. `Box<MaybeUninit<T>, A>::assume_init` is a `transmute_unchecked` of the box, which VeriFast
  refuses (an unknown transmute). The three `downcast_unchecked` need VeriFast to know the type behind a `dyn Any` or `dyn Error`,
  and VeriFast does not support `dyn` types.
- **The other safe functions.** Each is checked against the meaning of its types, now that a valid box is defined. Some need more
  trusted text in VeriFast's specification of the standard library than it has, and are not done:
  `into_non_null` and `into_non_null_with_allocator` make a `NonNull<T>` for an unsized `T`, whose validity VeriFast's
  `close_NonNull_own` gives only for a sized `T`; `leak` makes a `&'a mut T`, for which `full_borrow_at_lft_to_full_borrow` is
  likewise only for a sized `T`; `into_pin` calls `Pin::new_unchecked`, which has no contract there. The others are not done yet.
- **`Box_owns` and the unsafe functions.** The contracts of the four unsafe functions give `Box_owns`, which ties the value and the
  block to the box's pointer, not the box's `own`; they are as they were before `own` was defined.

## Assumptions

Two lemmas of this crate are assumed, not proved: their bodies are `assume(false);`, so VeriFast runs with `-allow_assume`. VeriFast
asks for both (`Lemmas boxed::Box_own_mono, boxed::Box_send should be proven`) as soon as the crate defines `<Box<T, A>>.own`, and
this VeriFast cannot prove either for an unsized `T` (a slice, `str`, `dyn`), which `Box` allows:

1. **`Box_own_mono`**: a valid `Box<T0, A0>` is a valid `Box<T1, A1>` when `T0` is a subtype of `T1` and `A0` of `A1` (covariance).
   - *Why it is true in Rust:* `Box<T, A>` is covariant in `T` (the library asserts it with `#[rustc_assert_variance(covariant)]` on
     `T`, one of the attribute lines that `library-edits.txt` takes out for the older compiler) and in `A`, which is a by-value field.
     Subtyping in Rust changes only lifetimes, never the layout or the address, so the value, the block and its layout are the same
     bytes under both types.
   - *Why VeriFast cannot prove it:* that takes an upcast of `points_to_at_lft`, which VeriFast does not have
     (https://github.com/verifast/verifast/issues/610), the pointer of the upcast `BoxRaw`, and an upcast of `<T>.own` for an
     unsized `T`. (VeriFast does have the upcast of the allocator's predicate: `std::alloc::Allocator_upcast`.)
   - *Precedent:* VeriFast's own proof of `Vec` trusts the same kind of lemma for `RawVec` and `RawVecInner`
     (`tests/rust/safe_abstraction/vec/verified/raw_vec/mod.rs`, `RawVec_own_mono`, `RawVecInner_own_mono`, citing issue 610), for a
     sized `T` only and without a `<T>.own`; so `Box_own_mono` is a broader trust than that precedent.
2. **`Box_send`**: what a box owns can move to another thread when `Box<T, A>` is `Send`.
   - *Why it is true in Rust:* `Box<T, A>` is `Box(BoxRaw<T>, A)`, with `unsafe impl<T: ?Sized + Send> Send for BoxRaw<T>`, so
     `Box<T, A>: Send` holds exactly when `T: Send` and `A: Send`. Then `<T>.own` and the allocator's predicate can each move threads,
     by the meaning of `Send`; the points-to and the block are not tied to a thread.
   - *Why VeriFast cannot prove it:* VeriFast does derive `T: Send` and `A: Send` from `Box<T, A>: Send`, and for a sized `T` the lemma
     can be proved with no assumption (open the `own`, `std::alloc::Allocator_send`, `Send::send`, close it). What is missing is only
     `Send::send` for an unsized `T`, which VeriFast has for sized types only. So what `Box_send` trusts is exactly that the value of
     an unsized `T: Send` can move threads, which is the meaning of `Send`. VeriFast's proof of `Vec` proves its `RawVec_send`; there
     is no precedent there for assuming it.

VeriFast checks a written lemma only against the obligation it generates, by implication, so it would also accept a stronger, false
version (for instance without `is_subtype_of::<A0, A1>() == true` or without `is_Send(typeid(Box<T, A>)) == true` in the
precondition). `verify.sh` therefore pins the whole text of both lemmas, and of the definition `<Box<T, A>>.own` that gives them
their meaning (`TRUSTED_LEMMAS`, and `contracts.txt`), checks that the
crate's only `assume` tokens in ghost code are their two bodies and that it has no other lemma, and the `W-...` mutants show that it
refuses each of the three weakenings of a lemma, and one of `own`. Neither lemma is called by the proof; they are there because VeriFast refuses the crate without
them. VeriFast also generates `Box_upcast` (the upcast of a `Box` is the `Box` of the upcasts of its fields), as it does for any struct
whose `own` a crate defines; that lemma and its body, which VeriFast assumes, are VeriFast's own (its MIR translator, item 3 below),
not text of this crate.

VeriFast runs with `-allow_dead_code`, as the cleanup after a panic in `from_raw_in` and `from_non_null_in` (it drops `alloc`) and in
`into_raw_with_allocator` (it drops `b`) is never reached; `verify.sh` first runs VeriFast without it and checks that these are the
only unreachable blocks. The proof relies on these trusted parts of the VeriFast named below (std/lib.rsspec and the MIR translator):

1. The contract of `NonNull::new_unchecked` (it asks for a non-null pointer; the result's `as_ptr()` is that pointer).
2. The specification of `Allocator` in std/lib.rsspec (`Allocator_to_own`, which `into_raw_with_allocator`'s `safety_proof` uses).
3. The translation of the crate's MIR, and of the Box layout above, by VeriFast's MIR exporter and translator.
4. **The built-in dereference of a crate-defined `Box`** (the change in the VeriFast named below; its rule is marked TRUSTED in
   `vf_mir_translator.ml`). Inside `alloc`, `Box` is defined by the crate itself, and the built-in dereference `*b` of such a box
   is read as the box's own pointer, `NonNull::as_ptr((b.0).pointer)`. The rule applies only when the cast is a transmute to a raw
   pointer and field 0 is a struct of this crate whose only field other than `PhantomData` is `pointer: NonNull<_>`, with no
   `align(N)` or `repr(simd)`; then field 0 is that pointer, at offset 0. Any other shape is treated as before, and refused.
   (Before this change VeriFast read `*b` through the contract of std's own `Box`, a different type, and refused
   `into_raw_with_allocator`.) `into_raw_with_allocator`'s `&raw mut **b` uses it.

VeriFast also reports 20 `Allocator` implementations in this crate as UNCHECKED: `allocate`, `allocate_zeroed`, `deallocate`, `grow`
and `shrink` of `Global`, `Box<T, A>`, `Rc<T, A>` and `Arc<T, A>`. They have no contract of their own, so VeriFast does not check
their bodies against the trait's contract, although generic code is still given that contract for them. None of the proved functions
(the five in the table above and `BoxRaw::new_unchecked`) calls any of them.

## VeriFast

Commit `136c553263ea157dbbbee721f57e67e452b954ca` of https://github.com/tonygair/verifast (branch `box-deref-in-alloc-2026-12-23`),
VeriFast 26.10 with changes that are not yet in a release: the commit `5295a0e677b552a7afc5beed443bb52017da45ff` that the proof of
Challenge 2 uses, and on it the built-in dereference of a crate-defined `Box` (see "Assumptions"). `build-verifast.sh` builds it from
source, checking the commit and its Git tree, and the workflow `.github/workflows/verifast-challenge-29.yml` runs `verify.sh` and the
negative suite in `../boxed.rs-negative` with it.

    bash build-verifast.sh <dir>
    export PATH=<dir>/bin:$HOME/.rustup/toolchains/nightly-2026-09-25-<host>/bin:$PATH
    bash verify.sh
    bash ../boxed.rs-negative/verify.sh
