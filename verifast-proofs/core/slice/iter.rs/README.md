# Mutable chunks and slice cursors

Run `bash verifast-proofs/core/slice/iter.rs/verify.sh` from the repository root.
The script runs the repository installer in a subshell before compiling the
first crate. On a clean Ubuntu runner it sets up VeriFast 26.10 and rustup
nightly-2026-09-25. The proof uses Redux and LP64. The proc-macro library
extension is `.so` on Linux and `.dylib` on Darwin.

Run `bash verifast-proofs/core/slice/iter.rs-negative/verify.sh` to repeat
the baseline and check seven mutations. Five compile before VeriFast rejects
them for escaping views (`make_slice`, `as_slice`), a stale cursor (`next`),
missing allocation liveness (`post_inc_start`) or overflow (`nth_back`).
Two change a comparison in the snapshot or projected body. Each rejection
must have exit status 1, the expected function and the full diagnostic.
Both suites use Bash and Perl. The negative mutations use GNU sed. Compiler
outputs and mutated sources live in a temporary directory.

## Coverage

`targets.txt` requires exactly one verbose verification event per method and
handwritten lemma. The 63 production methods use generic sized `T`, symbolic
slice lengths and 64-bit indices. Both zero-sized and nonzero-sized elements
are included.

| Type | Methods |
| --- | --- |
| Both `Iter` and `IterMut` | `new`, `as_slice`, `make_slice`, `len`, `is_empty`, `size_hint`, `count`, `next`, `next_back`, `nth`, `nth_back`, `advance_by`, `advance_back_by`, `post_inc_start`, `pre_dec_end`, `next_back_unchecked`, `__iterator_get_unchecked` |
| Additional `IterMut` | `as_mut_slice`, `into_slice` |
| `ChunksMut`, `RChunksMut`, `ChunksExactMut`, `RChunksExactMut` | `size_hint`, `next`, `next_back`, `nth`, `nth_back`, `__iterator_get_unchecked` |
| Both exact types | `new` |
| Additional `RChunksMut` | `last` |

Four helper implementations of the default `len` use `size_hint().0`.
The proofs of both bounds discharge the equality checked by the actual
`ExactSizeIterator` default. The 22 handwritten lemmas include Euclidean bounds,
the two checked-multiply index equivalences, splitting of linear element
borrows, `live_subregion` and the random-access protocol. This gives 88
entries in `targets.txt`. Trusted declarations are excluded from that count.

`chunk_pair_borrows` splits a `window` into two distinct getter permissions
and retains the duplicable liveness fact for all of `v`. Each getter offsets
from the base of `v` and needs exclusive access only to its selected cells.
If the second index is the last index, `next_back` can use that permission
and the same liveness fact with the returned lifetime token. The earlier
result and the separately borrowed exact remainder stay in the caller's
frame. Chunk `len` and `size_hint` inspect only metadata.

## Connection to core

1. Compare both files in `original/slice` byte-for-byte with the working tree.
   Type-check both crates, then expand each independently with the same rustc.
   Direct comparison of identical macro spans in 26.10 hits unsupported
   `RawPtr` commands. Run the native refinement checker on the expanded
   `original/lib.rs` and `verified/lib.rs`. It inlines the one `Option::map`
   changed to a match in `ChunksExactMut::next`, including its slot capture.
2. Run the checker again against the annotated methods placed back into the
   complete impls. `project.pl` prepares this input from rustc expansions,
   checking the six layouts, method set, receiver lifetimes and signatures.
   It resolves `Self::Item`, restores the empty literal and removes specified
   tail temporaries and unit semicolons needed for ghost steps. This small
   source adapter and the bindings of the isolated proof crate are trusted.
   The negative suite tests body tampering on both paths.
3. Verify `verified/proof.rs`, `cursors.rs` and `chunks.rs` under explicit
   separation-logic contracts. Private unsafe entry points permit these
   contracts on otherwise safe methods. They prove the stated obligations
   for valid input states. They do not establish all Rust type invariants for
   arbitrary callers. Unwinding, closure loops, split predicates, array
   windows and unlisted methods are outside this proof.

## Trusted interfaces and lifetime audit

The four safety attributes are inert. The no-core shim supplies type checking
only and is never executed. The full snapshot uses the name `std` so the
checker recognizes `std::option::Option::map`. With `vf_proof`, extension
traits name primitive operations and a marker specializes the function
operand in `map_or(Ok(()), Err)`. `verified/chunks.rsspec` declares the four
layouts because 26.10 cannot generate borrow contents for raw slice fields.

`vf_core_deps.rsspec` trusts the primitive arithmetic, comparison, non-null
pointer representation, pointer-word reinterpretations, typed transmute,
slice construction, empty literal, raw splits and replacement contracts.
`region` requires a non-null aligned base, an isize-bounded byte span, common
provenance and both endpoints within limits, even for empty slices. A shared
empty slice alone cannot supply these facts. Element ownership uses stock
RustBelt borrows and `T.share`, allowing interior mutability.

### Allocation liveness (VF-01)

`region` describes addresses and bounds. It remains true after deallocation.
Three trusted lemmas connect `live_alloc(k, p, n)` to RustBelt.
`borrow_live_alloc` preserves the full borrow of the cells, and
`share_live_alloc` uses an array share. Both require `region`.
`live_alloc_subregion` restricts the fact to a bounded subrange.
The verified `live_subregion` lemma proves the corresponding address bounds
and carries the liveness fact to the same subrange. This fact is duplicable
and grants no read or write access.

For a nonzero byte span, a pointer operation also needs a fraction of
`lifetime_token(k)` for the same lifetime. The branch-local `ens` returns
that fraction and the result. The default postcondition covers a zero-byte
span, including ZST arithmetic, without either liveness resource.

| Operation | Span in elements |
| --- | --- |
| `Address::add`, `NonNull::add` | `n` from the source |
| `NonNull::sub` | `n` from the result |
| `NonNull::offset_from_unsigned` | Distance from `start` to `self` for non-ZSTs, zero for equal pointers |
| Both raw splits | `mid` from the slice base |
| `Raw::get_unchecked_mut` | The input slice, which must be dereferenceable |

Cursor constructors derive liveness from the input borrow before forming
the end pointer. The cursor helpers require it for the prefix or suffix
they traverse. Operations that form references retain their separate
borrow and lifetime obligations even for ZSTs. The liveness mutation
removes the nonzero-span branch of `IterMut::post_inc_start` while keeping
the pointer bounds and cursor update. VeriFast must report the missing
`live_alloc` at `self.ptr.add(offset)`.

### Shared views

The private `IterMut::make_slice(&'b self) -> &'a [T]` can expose a shared
view past the receiver borrow if used as a public contract. A later mutable
step could then alias that view. The proof grants only the share for `'b`.
`as_slice` reborrows for `'b` and returns that shorter view. `AsRef::as_ref`
delegates to it. The other production caller, `Debug::fmt`, passes a temporary
view to `field`. This call was audited only. The frontend could not establish
reference initialization for the temporary double reference.

Run `bash update.sh` in this directory to merge upstream snapshot changes.
Reconcile changes in the proof methods and rerun both suites after updating.
