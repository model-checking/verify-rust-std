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
* VeriFast also gives `UnsafeCell<X>` and `ManuallyDrop<X>` the type of `X`, and
  closures the type `()`, and asserts a fact for every Rust type with the same
  VeriFast type, whether or not it occurs in a signature. A trait can tell these
  types apart: with `Sel<T: Pick>(T::Out)`, `Sel<u8>`, `Sel<UnsafeCell<u8>>` and
  `Sel<ManuallyDrop<u8>>` have alignments 1, 4 and 8. Therefore:
  * An instance whose arguments contain `UnsafeCell`, `ManuallyDrop` or `()`
    gets no fact.
  * If some struct in the instance, or in its field types, has a field type
    with an associated type, the fact requires that no wrapped variant can
    exist. Such a variant has an outermost wrapper at some position of the
    arguments that is not a type parameter. For each position, the instance
    with a wrapper of an unknown type there, unknown types
    elsewhere and either mutability for raw pointers on the path must not be
    well formed. Wrappers at or under a type parameter are covered by the
    quantified fact. `Atomic<*mut T>` keeps its fact, because `AtomicPrimitive`
    has no impl for the wrappers.
  * Otherwise the layout depends only on the layouts of the arguments. Both
    wrappers are `repr(transparent)`, but `UnsafeCell` hides the niche of the
    wrapped type, which can change an enum's tag: with `P` a packed struct
    holding a `char`, and `Big<T>` an enum with `V(T)` and 300 unit variants,
    `Niched<P>(Big<P>)` has alignment 1 and `Niched<UnsafeCell<P>>` alignment 2.
    The fact therefore requires the same alignment with `UnsafeCell` around
    each set of positions of the arguments that are not type parameters (at
    most six). `ManuallyDrop` keeps niches, and nested `UnsafeCell`s add
    nothing.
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

`tests/rust/instance_alignment_wrappers.rs` covers `Sel` in both directions:
the fact for `Sel<u8>` must not be provable, since it would cover the wrapped
instances, and neither must the facts for the wrapped instances, or `false`
with all three in one signature. Without the check, VeriFast proved
`align_of::<Sel<u8>>() == 1` for all three. It also covers a wrapper under a
pointer (`Sel<*mut u8>`), a closure (`Plain<()>`), the hidden niche
(`Niched<P>`, which VeriFast proved 1-aligned before), and a struct whose layout
does not depend on a trait and has no niche, which keeps its fact.

`tests/rust/instance_alignment_const_arg.rs` checks that an unannotated function
whose signature mentions `Wrap<Tag<'x'>>` does not stop verification under
`-skip_specless_fns`. Before, VeriFast failed with
`Failure("Unsupported constant type or size")`.
