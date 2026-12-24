# Concrete UTF-8 encoder foundation and arithmetic trust boundary

## Native result

`encoder_concrete.rs` verifies **269 statements**, with no errors, for the AArch64 LP64 target and `panic=unwind`. The unmodified native refinement checker also accepts `encoder_original.rs` versus the proof unit. The proof uses no `assume`, `assume_correct`, ignored-unwind flag, ignored-reference-creation flag, or challenge-specific validity axiom.

The native proof establishes the actual encoder byte list: the private prelude defines `char_utf8_from_u32` by the exact source branches, and `char_utf8(c)` calls that definition. `CONCRETE_CHAR_MODEL.patch` supplies the exact definition change for integration, separately from the executable profiles.

For every Unicode scalar value and allocated mutable byte buffer whose length is at least the source `char_len_utf8`, the public-wrapper proof establishes exact output bytes, unchanged buffer tail, returned data pointer and encoded length, recursive `is_valid_utf8`, lead-byte sequence length equal to encoded length, and no unwind. A four-byte allocated buffer meets the size condition for every Unicode scalar. The raw unchecked encoder additionally has an exact-byte memory-safety proof for all u32 values under its length precondition; UTF-8 validity is claimed only for Unicode scalars.

## Exact source composition

The source commit is `f94155ef2983580c9c012740b75793df2922d2e5` in `model-checking/verify-rust-std`. Exact fetched files, URLs, hashes and retrieval receipts are in `ENCODER_SOURCE_BINDING.json`. The binding script checks seven source constants and all five bodies: `len_utf8`, `encode_utf8_raw_unchecked`, `encode_utf8_raw`, `char::encode_utf8`, and mutable `from_utf8_unchecked_mut`.

Two `dst.as_mut_ptr()` expressions are lifted to fresh local variables so ghost splitting/joining can occur between existing operations. Native refinement establishes equivalence to the exact source-expression projection. The public method's `self` is alpha-renamed to `value`, and `slice::from_raw_parts_mut` receives the fully qualified `core::slice` path.

The source safe entry points become unsafe **standalone proof entry points** to state a sufficient-buffer partial contract without claiming a safe-call contract for every possible slice. Their runtime bodies are otherwise source-bound. The local `const_panic!` invocation is preserved, but its expansion is simplified to the first panic message. The checked precondition makes that branch unreachable. This artifact does not prove short-buffer panic formatting/behavior or whole-crate equivalence. Native refinement compares the explicitly documented standalone source projection with the annotated proof unit.

The mutable UTF-8 conversion body is the exact pinned cast `&mut *(v as *mut [u8] as *mut str)`. Its validation precondition is proved by the encoder lemma before the public wrapper calls it.

## Three explicit generic arithmetic primitives

VeriFast's shipped C `bin/bitops.gh` contains generic laws relating integer bit operations to a structural signed-bit representation. The Rust prelude did not expose the three needed laws. `bitops_port.rsspec` ports these laws and their definitions to Rust specification syntax:

| Primitive | Preserved precondition | Preserved conclusion |
|---|---|---|
| `bitor_def(x1,z1,x2,z2)` | `x1=int_of_Z(z1)` and `x2=int_of_Z(z2)` | `(x1 | x2)=int_of_Z(Z_or(z1,z2))` |
| `shiftright_def(x,z,n)` | `x=int_of_Z(z)` | `(x >> int_of_nat(n))=int_of_Z(Z_shiftright(z,n))` |
| `bitand_pow_nat(x,n)` | `0<=x` | `(x & (2^n-1))=x % 2^n` |

These are **bodyless generic mathematical laws** and therefore part of the proof's explicit arithmetic trusted base. Their ports are not presented as newly proved native lemmas. They do not state any property of characters, encoders, UTF-8, source buffers, or this challenge. Their guards and semantics are unchanged from the pinned shipped header. Ghost integer expressions use the verifier's mathematical arithmetic; unsigned-machine range restrictions are established in the consuming helper lemmas.

`Z`, `int_of_Z`, `Z_or`, `Z_shiftright`, and `pow_nat` are structural definitions copied in meaning from that header. The private Rust `nat.rsspec` replaces opaque `int_of_nat` with its exact structural definition from shipped `nat.gh`: zero maps to zero; successor maps to one plus the predecessor. No extra arithmetic axiom is added by that definition. The existing standard `int_of_nat_of_int` primitive and generic division/remainder laws remain part of the original verifier arithmetic base.

The native unit proves all remaining steps with bodies: representation of bounded nonnegative integers; shifting as division by powers of two; masking six low bits; continuation/head-byte tag equations; overlong-encoding exclusions; surrogate exclusion; maximum-codepoint bounds; and recursive UTF-8 validity/length. **The encoder theorem itself is not a trusted contract.**

## Controls and independent corroboration

`receipts/RESULT.json` records exact commands, input and binary hashes, all loaded Rust specification hashes, and output hashes. Native positive269 and source refinement pass. Changing the runtime two-byte head tag while retaining the concrete specification is rejected at the encoder postcondition. Allowing surrogate inputs in the validity lemma is rejected.

`validate_bitops_z3.py` separately checks fixed-width relationships with the same dependency cohort's native Z3 C API, with satisfiable controls. These results are corroborating machine arithmetic evidence; they are not injected native axioms or a proof of Z3 or VeriFast itself.

The foundation executable is the frozen derived verifier (SHA-256 `a5f31a5fd08675721f628037bec510bcd8fb4fca3103fb445907513760d3f116`); proofmode routing is not needed here. Refinement executable SHA-256 is `9a6451d95d8831fadead70dd3d70305e34d68d8391ffc9637b276b36cb5ce1dc`. The general trusted base still includes the Rust compiler/MIR exporter, VeriFast implementation and solver, and standard primitive memory/arithmetic contracts. This report isolates the additional arithmetic surface rather than claiming those tools have themselves been formally verified.

## Replay with the integrated final specification set

The same unchanged encoder proof was independently rerun using the root integration's frozen `complete_native/input/runtime`: **269 statements, zero errors**. `receipts/root_final_runtime/RESULT.json` records that command, the complete specification-hash inventory, and confirms that none of those files changed during the run. The verifier is the array-support profile (`3698ff9e8d6df42608427c2d37a7ec79c96e0fdec30df5d4457ccbc2c1f3e37a`). The final std specification is `5160288faf119526da7ce5defbdc7d7c40a89f58aa2a215582b6e6fbff97d9b1`; the concrete prelude is `0b72a3539842d2cef8090c7bde2946bc03ddb3f6003615c3ecbbf33930038783`.

That integrated arithmetic file (`13d7cf8d0ed767c8a90f0e99c61c562fa1f06892401a5ba0c7d4f513e57d0389`) also contains the generic `bitxor_def` law used by the separately proved scalar conversion foundation. The encoder uses the three laws documented above. Thus the integrated proof's arithmetic trusted base contains four generic bit-operation laws, with no imported UTF-8 theorem. The native source-refinement and explicit sufficient-buffer/panic-expansion scope remain as recorded above.
