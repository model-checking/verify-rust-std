# Rust: sized associated-type projections, and `Self` in inherent impls

## Sized associated-type projections

`struct Atomic<T: AtomicPrimitive> { v: UnsafeCell<T::Storage> }` makes 26.10 stop
with `sizedness_of_type: TODO: projection types`. Typeid functions of
projections are also never declared when the trait is in the crate being
verified.

**Change.**
* The exporter sends, for each local trait without generic parameters, the
  associated types whose item bounds include `Sized` (`sizedAssocTypes`).
* The translator declares `Trait::Assoc_typeid` for them, as `rust_parser.ml`
  already does for `type Assoc;` in `.rsspec` traits.
* `sizedness_of_type` treats a projection as sized exactly when that typeid is
  declared. `?Sized` associated types are still rejected (fail-closed).
* Associated types of traits in imported `.rsspec` files, such as
  `<I as Iterator>::Item`, are also sized. A `.rsspec` trait cannot declare a
  `?Sized` associated type, so each one denotes a `Sized` type. This holds for
  the three that exist today: `FnOnce::Output`, `Iterator::Item` and
  `AtomicPrimitive::AtomicInner`. Adding a `.rsspec` trait whose Rust
  associated type is `?Sized`, such as `Deref::Target`, would need a way to say
  so first.

**Test.** `tests/rust/assoc_type_projection.rs` covers implicit and explicit
`Sized` bounds, and a projection of `Iterator::Item`, also as the last field of
a struct, which is the field the sizedness check inspects.

## `Self` in ghost code of inherent impls

Ghost code in `impl Foo { ... }` cannot name `Self`, which is awkward in
macro-generated impls, where the type has no other name in the macro body.

**Change.** The exporter sends the impl's self type for functions in inherent
impls (`isInherentImplFn`, `inherentImplSelfTy`). The translator declares a
type alias for it, generic over the impl's parameters. When the annotation
parser lexes that function's annotations, it replaces each `Self` token with the
tokens of the alias applied to those parameters. Trait methods are unchanged.
* The replacement tokens get the location of the `Self` token, so every other
  token keeps its source location, and errors after `Self` are reported at the
  right column.
* The lexer decides what is a `Self` token, so `"Self"` in a string literal,
  comments, and identifiers such as `Self$tag`, `éSelf` or `Self'` are left
  alone.
* A self type that ghost code cannot name, such as one with a lifetime
  argument, or that the translator cannot translate, such as one with a `char`
  const argument, gets no alias. The impl's methods verify as before, and ghost
  code that uses `Self` there reports an unknown type.
* The alias is named `Self$<n>`. Rust identifiers cannot contain `$`, so it
  cannot clash with a type in the source.

**Test.** `tests/rust/self_in_ghost.rs` covers concrete, generic and
macro-generated impls, a wrong size claim that must still fail, `"Self"` in a
string literal, an impl of an enum with a lifetime argument, an impl of
`Tag<'x'>` with a `char` const argument, a source struct named `Self__0`, and
the ghost identifiers `Self$tag`, `éSelf` and `Self'`.
`tests/rust/self_in_ghost_error_loc.rs` checks, with `-expect_json_result`, the
location of an unknown name that follows two uses of `Self` on the same line.
Before, the reported columns were shifted right by the extra length of the
alias.
