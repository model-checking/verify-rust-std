# Challenge 20 foundation and source-fidelity delivery

## Selected current native evidence

All selected runs use `panic=unwind`, no unwind suppression, and no specless-function skipping. Counts are per invocation and overlap; they must not be added as independent obligations.

| Selected unit | Native statements | Exact scope |
|---|---:|---|
| `accessor_bridge.rs` | 113 | Actual getters, `from_utf8_unchecked` transmute, and both expressions underlying all8 callsite substitutions |
| `iterators_bridge.rs` | 161 | Both directions of Chars/CharIndices, two constructors, live bytes, preserved offset bound, forward/reverse remaining UTF8 |
| `reverse_closure_bridge.rs` | 63 | Actual reverse callback plus exact Option::map body specialized to that callback |
| `scalar_foundations.rs` | 56 | Exact char length helper/method; generic Result::expect Ok branch |
| `scalar_conversion_final.rs` | 304 | Scalar guard arithmetic without extra hypotheses, both optional-check states, scalar transmute and identity |
| `str_primitives.rs` | 50 | Exact str::as_bytes transmute, len and is_empty bodies |
| `numeric_conversions.rs` | 68 | u8→usize and usize→u8 source macro bodies and concrete blanket wrappers; both numeric branches |
| `option_control_flow.rs` | 53 | Exact Option branch; actual None residual |
| `str_range_raw.rs` | 67 | Actual raw Range<usize> source pointer computation, optional bounds check, exact pointer/length |
| `str_range_checked.rs` | 133 | Raw computation plus source reference wrapper safety, UTF8 window proof, unchanged bytes and returned length |

These selected units replay against `../receipts/complete_native/input/runtime`, the same frozen runtime as the integrated searcher proof. Getter/iterator units explicitly fold and unfold `slice::elems_alive(ReadAccess(...))`; their earlier private byte-only slice specifications are no longer needed. The source-owned encoder lane additionally proves the exact public encoder and concrete `char_utf8` model; root's common-runtime run records269 statements for that unit.

## Official-source chain

`source_binding.py` / `SOURCE_BINDING.json` binds all8 accessor substitutions. Reversing them restores the official pinned pattern file byte for byte, SHA256 `f398ddcfc9e1f30afe5c94ece213cc475a2fffa989f84968869f8f84fc234586`, at commit `f94155ef2983580c9c012740b75793df2922d2e5`. It also binds actual iterator field layouts, getter bodies, and conversion body.

Current native MIR refinement passes cover the getter/conversion unit, the three supported iterator methods and two constructors, and the raw-pointer-call lift in the checked string range wrapper. The encoder lane supplies its own source projection/refinement. The binding scripts identify the exact bodies; native verification and the explicitly stated compositions establish their semantics. A hash comparison alone is never called semantic equivalence.

`REPRESENTATION_MAP.json` records actual imported symbols, selected units and receipts, required invariants, the frozen std/prelude hashes, and the explicit composition boundaries. `SUPPORT_SOURCE_BINDING.json` covers the new numeric, Option and string primitive units. The `sources/` files contain exact pinned bytes and companion URL/hash metadata.

## Explicit proof boundaries

1. **Captured reverse closure.** The original captured `map` shape is rejected even on the latest binary: function calls passing these closures are unsupported. The actual callback and exact specialized map match body pass natively. `REVERSE_COMPOSITION.md` supplies the source-level environment/dispatch argument. No whole-method MIR pass is claimed.
2. **Raw string reference identity.** The actual raw range body proves exact data pointer and length. The wrapper's native proof proves valid reference formation, bytes and length under the C20 valid-string invariant. `create_str_ref` intentionally omits result pointer identity, so the complete imported reference pointer postcondition uses the Rust `&*p` rule as documented in `STR_RANGE_COMPOSITION.md`. This is not a native full-pointer-postcondition success. It must not be exported for arbitrary invalid raw-string states.
3. **Optional UB checks.** Scalar and raw-range units check both values of the optional gate, with the original guard true whenever it executes. Binding that Boolean to the compiler's UB-check intrinsic and binding the source macro's unreachable panic arm remain explicit source compositions.
4. **Result/Option/numeric exceptional branches.** Result::expect is Ok-only, sufficient for C20's UTF8 length conversion. The Option residual is None, as its checked branch exports. Numeric conversion checks both numeric outcomes but does not separately prove the abstract std error-ownership model; C20's narrowing input is at most4, so that error arm is unreachable.
5. **Representation and logical infrastructure.** These are modular extracted source proofs with an explicit representation relation, not a fully mechanized theorem connecting an entire std crate to every opaque imported declaration. Standard pointer, lifetime, reference, array and list semantics remain in the verifier TCB. The parent records inherited unproved logical lemmas and tool limitations separately.

## Allowed assumptions and mathematics

Only the iterator unit allows5 `assume_correct` bodies, each byte-bound to the challenge-permitted `str/validations.rs`: the2 decoders and3 helpers. No other selected unit uses local assumption permission. Slice-layer functions are permitted by the challenge.

The scalar proof now closes its XOR arithmetic natively. The old67-statement conditional probe and independent Z3 cross-check are historical evidence, not the current result. The four generic bit-operation primitive ports are from the shipped `bitops.gh`; no UTF8-specific theorem is assumed. The integrated `char_utf8` definition is concrete and matches the encoder lane fragment exactly.

## Selected replay files

Keep the selected proof units above, their original/refinement counterparts, all `*_source_binding.py` scripts plus `source_binding.py`, `representation_map.py`, their JSON outputs, the two composition documents, the exact `sources/` directory, `allowed_validations/included.rs`, and the selected receipts named by `REPRESENTATION_MAP.json`. `FOUNDATION_ADDITIONS.json` proposes the additional common-runtime driver cases without editing the parent's plan.

`run_unit.py` and `run_refinement.py` record source/spec/executable hashes, command line, unwind mode, exit status, output hashes and counts. Final root packaging owns portability and persistence. Experimental failing probes are preserved outside the selected deliverable list so failures are not mislabeled as successes.
