# Rust: struct alignment computed by rustc

VeriFast's `alignof` for structs is uninterpreted, so a proof cannot show that a
`#[repr(C, align(2))]` struct, or `AtomicU16`, is 2-aligned. For generic structs,
the alignment depends on the type arguments.

**Change.**
* For non-generic local structs, the exporter sends rustc's ABI alignment
  (`knownAlignment`). VeriFast asserts it through a `RustcAbiAlignment` struct
  attribute.
* For generic local structs, the exporter collects each instance that occurs in
  the signature of a local function (such as `Atomic<i16>` or `Atomic<*mut T>`),
  asks rustc for its layout, and sends it (`instanceAlignments`). VeriFast
  asserts the alignment of a concrete instance, and a fact quantified over the
  function's type parameters for an instance that mentions them.
* Rustc computes the layout in an environment with only the `Sized` bounds on
  the function's type parameters. A bound on another type, such as
  `T::Tail: Sized`, is dropped, because a sized `T` need not satisfy it. A bound such as `T: Trait` or `T: Trait<Assoc = u8>` can select the
  impl that fixes the layout of a field of type `<T as Trait>::Assoc`.
* The quantified fact keeps the `Sized` bounds: it requires
  `rust_type_is_sized(T)` for each quantified parameter. VeriFast assumes that
  only for the `Sized` type parameters of the Rust function being verified,
  whose callers rustc has checked, and not in lemmas. An impl can give
  `*mut T` for sized `T` and `*mut Bytes` for an unsized `Bytes` different
  layouts, and `Stored<*mut Bytes>` exists because the pointer itself is sized.
* VeriFast gives `*const X` and `*mut X` the same type, so a fact about
  `Holder<*mut u8>` is also a fact about `Holder<*const u8>`. A trait can give
  the two different layouts. An instance whose arguments contain raw pointers
  therefore gets a fact only if every variant with some pointer mutabilities
  changed has the same alignment, or cannot exist because the struct's bounds
  cannot hold for it. Each occurrence of a pointer counts separately, so in
  `Second<*const u8, *const u8>` changing only the second one is checked. `Atomic<*mut T>` keeps its fact because
  `AtomicPrimitive` is implemented for `*mut T` only. Instances whose arguments
  contain function pointers, function items, closures or trait objects, which
  VeriFast also cannot always tell apart, get no fact.
* No fact is produced if rustc cannot compute the layout generically, for
  lifetime or const arguments, for projections in the arguments, or for types
  VeriFast does not know or cannot translate, such as `Wrap<Tag<'x'>>` with a
  `char` const argument. VeriFast's own `vec` proof exercises these cases and
  still verifies the same statements.
* The exporter collects the instances of all generic local structs in one pass
  over the function signatures, indexed by struct definition. Nongeneric
  structs get their alignment from `knownAlignment`.

**Soundness note.** The facts are as trusted as the existing size and offset
facts.

**Test.** `tests/rust/instance_alignment.rs` covers concrete and generic
instances, and an instance that never appears in a signature, which must stay
unknown. These must not prove their alignment:
* `narrowed` (`Storage = u8`) and `widened` (`Storage = u64`), for every `T`;
* `unmarked`, where a fact derived under `T: Marker` would also cover a type
  that is not `Marker`;
* `holder_const` and `holder_mut`, whose instances differ only in pointer
  mutability and have alignments 1 and 8. Without the check, VeriFast proved
  `align_of::<Holder<*mut u8>>() == 1`;
* `second_mixed`, where the instance `Second<*const u8, *const u8>` of another
  function differs only in its second pointer;
* `stored_bytes`, where the fact for `Stored<*mut T>` computed for sized `T`
  would cover the unsized `Bytes`; and `stored_lemma`, a lemma, which may not
  assume that its `T` is sized.

`mut_only` and `stored` check that a Rust function still gets the fact for an
instance like `Atomic<*mut T>`, whose `*const` variant cannot exist.

`tests/rust/instance_alignment_const_arg.rs` checks that an unannotated function
whose signature mentions `Wrap<Tag<'x'>>` does not stop verification under
`-skip_specless_fns`. Before, VeriFast failed with
`Failure("Unsupported constant type or size")`.
