# Source composition for the string range wrapper

The checked source is pinned to commit `f94155ef2983580c9c012740b75793df2922d2e5`. `SUPPORT_SOURCE_BINDING.json` binds the actual `str::get_unchecked` wrapper, the `Range<usize>` implementation in `str/traits.rs`, and the raw-slice `as_ptr` implementation. It also checks the exact range guard and pointer expressions.

## Native results

`str_range_raw.rs` passes 67 statements on the frozen integrated runtime. It checks the source raw range implementation for arbitrary representable lengths under live byte ownership and `0 <= start <= end <= length`. The optional source UB-check gate is exposed as an arbitrary Boolean. Both cases are checked. If enabled, the exact source predicate is true. The source `unchecked_sub`, pointer addition, `cast_slice` and cast to a raw string pointer return the data pointer plus `start` and metadata `end-start`, preserving the allocation and bytes. The local `as_ptr` helper is the exact source cast.

`str_range_checked.rs` passes 133 statements on the same runtime. It includes the raw proof and checks the source `&*pointer` wrapper under valid UTF-8, a non-null input string pointer, and the two boundary conditions. Its checked UTF-8 lemmas establish that the selected bytes are valid before reference formation. It proves memory safety, unchanged split byte spans, returned length `end-start`, and no unwind. Native refinement passes for lifting the raw-pointer call into a temporary before `&*pointer`.

The `cast_slice` frontend correction returns a function outcome rather than pretending that an outcome-valued call already has the pointer type. It changes neither the constructor's metadata contract nor the pointer-validity rules.

## Explicit semantic boundary

The conservative VeriFast `create_str_ref` contract deliberately exports length but no returned data-pointer identity. Therefore **the native wrapper certificate does not prove the complete imported `str::get_unchecked` pointer postcondition**. The shipped frozen `create_str_ref` contract makes this limit explicit.

The remaining source composition uses the Rust reference-expression rule: `&*p`, when valid, refers to the place designated by `p`; it does not select a different address or length. The raw source component proves that place's exact address and length, and the native wrapper proof establishes that reference formation is valid for this UTF-8 range. Applying that language rule supplies the imported returned data-pointer identity. This is a source-level semantic step, not a fictional successful native pointer-identity check.

The native wrapper preconditions are stronger than the general imported specification, which intentionally accommodates temporarily invalid bytes in unrelated callers such as `String::retain`. Challenge 20's callers operate on their invariant's valid haystack. Exporting this certificate therefore requires checking that invariant and the source reference's non-null validity at each relevant call. It does not justify the weaker imported specification for arbitrary fabricated invalid raw-string states.

## Base model dependencies

The proof uses the verifier's primitive model of raw slice pointer construction and pointer addition; the exact raw-slice `as_ptr` body is checked. Array/list and UTF-8 arithmetic lemmas are checked or are the ordinary verifier mathematical infrastructure. No local `assume` or `assume_correct` is enabled for either range unit.

## Final integrated caller gate

The delivered main runtime strengthens the imported range precondition to require valid UTF-8 and a non-null input data pointer. Its `str_share` definition and C20 `str_bytes` invariant explicitly retain that ordinary Rust-reference validity property, including empty strings. The final main native replay checks these preconditions at every use. The earlier weaker-general-contract limitation therefore does not apply to the delivered C20 caller interface. Returned-reference pointer identity remains the explicit source-composition step above.
