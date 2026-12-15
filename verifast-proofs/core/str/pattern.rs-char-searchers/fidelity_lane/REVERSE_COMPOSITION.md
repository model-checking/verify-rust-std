# Conditional source composition for CharIndices::next_back

This argument composes checked source components. It is **not** a successful whole-method invocation of the native MIR refinement checker. That checker refuses unconditional inlining of the captured callback; the refusal is retained in the receipts.

## State relation

Write the original iterator as `(o, I)`, where `o` is `front_offset`, and `I` is its nested `Chars` byte iterator. Let the remaining byte window be `W`, length `n`. The required invariant is:

- The iterator object and both captured fields are live and readable.
- The bytes of `W` are live and form valid UTF-8.
- `o + n <= usize::MAX`.

The local source representation binds `o` to the actual field and `W` to the slice iterator's actual remaining view. This is the representation relation used by `iterators_bridge.rs` and `reverse_closure_bridge.rs`.

## Original source control flow

The pinned original body first calls `self.iter.next_back()`, then constructs a closure capturing shared references to `self.front_offset` and `self.iter.iter`. It calls `Option::map` with that closure. The closure computes `self.front_offset + self.iter.iter.len()` and returns the index and decoded character.

Inspection of the pinned source and MIR confirms those two captured shared references. There is no captured user callback, box, mutable reference, or value with custom drop behavior.

## Composition

1. The source `Chars::next_back` component has a native checked body and a native source refinement certificate. Under the invariant, it cannot unwind, preserves the original byte memory and yields either no character or a decoded scalar. It leaves the front offset untouched and shrinks only the remaining length.
2. The resulting fields remain live. Constructing the original shared captures is therefore valid even in the `None` case. The bound `o + new_length <= usize::MAX` follows from the decoder's decrease and the incoming bound; the 161-statement iterator unit proves it explicitly.
3. If the decoder returns `None`, the source `Option::map` does not invoke its callback. Its captured shared references have no drop effects. The normalized `match` also returns `None` with the same iterator state.
4. If it returns `Some(c)`, the 63-statement native callback and specialized Option::map unit applies to exactly those two captured field values and their live byte span. It proves that the callback returns `(o + new_length, c)`, preserves the captured fields and bytes, and cannot unwind. The normalized `match` computes the same expression under the same invariant, as independently checked by the 161-statement iterator unit.
5. The callback has no writes or intervening user code. The additional protection of the original shared captures cannot be invalidated during its execution under the checked memory preconditions. Creating and ending those shared captures has no externally visible operation here. Both cases therefore have the same normal result, resulting iterator state and unwind behavior under the stated invariant.

The conditional character of this argument matters. It does not declare `slice::Iter::len` globally pure for arbitrary invalid iterators constructed through unsafe code, and it does not modify the unconditional readonly analyzer.

## Evidence and remaining mechanization boundary

- `iterators_bridge.rs`, receipt `iterators_uniform_runtime_complete`: native 161-statement pass.
- `iterators_three_original.rs` / `iterators_three_verified.rs`, receipt `iterators_uniform_refinement`: native source refinement pass for the decoder component and the other supported methods.
- `reverse_closure_bridge.rs`, receipt `reverse_callback_and_map_uniform`: native 63-statement callback and Option::map specialization pass.
- `ITERATOR_SOURCE_BINDING.json`: exact pinned source bodies and representation fields.
- `REVERSE_SOURCE_BINDING.json`: callback expression under the captured-field parameter substitution.
- The unconditional whole-method refinement is not a successful certificate in this delivery.

The exact captured map shape was also attempted directly with the latest native binary after preparing both captured references. It is rejected with `Function calls that pass closures are not yet supported`. The source `Option::map` match body has now been independently specialized to the checked callback and verified in the 63-statement unit. The remaining composition is closure-environment formation and callback dispatch, rather than an unchecked case split. This source composition and its application at the final target boundary remain explicit review items rather than being represented as a fictitious whole-method MIR success.
