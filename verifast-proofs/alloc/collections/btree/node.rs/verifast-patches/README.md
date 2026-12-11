# B-tree VeriFast 26.10 patches

The proof driver builds VeriFast `26.10` from pinned revision
`f76012fb518703b1d98e243ac4f487f16877cfcb` with Rust `nightly-2026-09-25`.
Patches apply in filename order on a temporary checkout; stock `bin/rust/` is
copied untouched and overlaid only in a disposable workspace via
`-rust_spec_dir` + `specs/*.patch`.

## Patch inventory

| Patch | Purpose | Soundness / upstream notes |
| --- | --- | --- |
| `0010` | Merge fractional permissions cleanly across reborrows | Proof-engineering usability; preserves fractional conservation |
| `0200` | External Rust `.rsspec` loading and MIR call translation | Connects `specs/` overlays without modifying stock `bin/rust/` |
| `0210` | Strict refinement of unwind and MIR `Drop` edges | Strengthens `refinement-checker --check-unwind` |
| `0215` | Preserve and verify Rust integer overflow checks | Strengthens verification (`preserve-overflow-checks`) |
| `0216` | Refinement of raw pointer projections (`&raw const`/`&raw mut`) | Required for `ValMut` raw field projections |
| `0220` | Checked local `Drop` contracts (`-rust_local_drop`) | Verifies `PanicGuard`, `Dropper`, `DropGuard` drop semantics |
| `0230` | Closure specs and cleanup ownership (`--vf-rust-mir-exporter:closure-specs`) | Enables verified closures (`take_mut`, `ascend`, `push_internal_level`, `merge_tracking_*`, `insert_recursing`) |
| `0231` | Closure borrowed captures | Supports capturing `&` / `&mut` references in closures |
| `0232` | `Box` deref unwind modeling | Models `Box<MaybeUninit<T>, A>` allocation/deallocation paths |
| `0233` | Preserve fixed-size array values in Rust MIR translation | Prevents array value erasure in `LeafNode`/`InternalNode` |
| `0234` | Fixed-array MIR projections and constant indices | Translates `[MaybeUninit<T>; CAPACITY]` field indexing |
| `0235` | External macro callsite spans | Maps proc-macro/contract spans without corrupting line info |
| `0236` | Restricted function contracts (`-rust_restricted_contracts`) | Allows non-`safety_proof` contracts on crate-internal `pub(super)`/`fn` items while preserving `safety_proof` on safe APIs |
| `0237` | Trivially-droppable type checks and slice indexing | Recognizes `Copy`/no-`Drop` types and slice range indexing |
| `0238` | Mutable annotation clauses, closure clauses, debug flag | Handles `debug_assert!` parity across `debug-assertions={on,off}` |
| `0239` | Nested struct field auto-close and non-mut ADT refs | Reduces boilerplate on `InternalNode { data: LeafNode, edges }` |
| `0240` | Infer call lifetime and type arguments | Eliminates ambiguous turbofish gaps on generic methods |
| `0241` | `PhantomData` field references | Translates zero-sized `PhantomData` marker fields |
| `0242` | `Copy` trait bound handling | Supports `Copy` markers (`Immut`, `Owned`, `Leaf`, `Internal`) |
| `0243` | `for` loop invariant support | Translates `for i in a..b` invariants (`correct_childrens_parent_links`, `drop_kvs`) |
| `0244` | Backtrack inferred type state | Fixes type-inference backtracking during symbolic execution |
| `0245` | `Option::map` closure support | Verifies `NodeRef::ascend` and `merge_tracking_*` `Option::map` callbacks |
| `0246` | `FnOnce` closure contract obligations | Generates checked `__fn_once_call_check` & `__fn_once_drop_check` bridge lemmas (see `#assume` audit below) |
| `0247` | Trivially-droppable no-unwind contracts | Synthesizes no-unwind `drop` contracts for provably trivial types (see `#assume` audit below) |
| `0248` | `Freeze` / cursor shared-reference translation | Preserves shared-borrow soundness for `!Freeze` keys/values |
| `0249` | `own`-drop subsumption | Connects generic `<T>.own` to MIR `drop_in_place::<T>` |
| `0250` | Rust loop-scoped locals and `Handle` identifiers | Tracks loop-local MIR bindings cleanly across iterations |
| `0251` | Projection type inferred unfolding | Unfolds associated/projected types during type checking |
| `0252` | Type expression fold inferred | Complementary type folding for generic projections |
| `0253` | Named `ens \|res\|` return binder | Avoids collision when a function parameter is named `result` (e.g., `do_merge`) |
| `0254` | Closure ADT erased-lifetime restoration | Restores lifetime arguments in closure ADT types |
| `0255` | `PhantomData` field move translation | Handles moving `PhantomData` fields out of `Handle`/`NodeRef` |
| `0256` | Simplex solver skip-zero-coefficient bugfix | Fixes an upstream VeriFast Simplex solver crash/bug when a linear row has a zero coefficient |
| `0257` | Nested struct auto-open | Auto-opens nested `InternalNode`/`LeafNode` projections |
| `0258` | Loop checked-op temporaries and `Send` impl | Preserves overflow-check temporaries in loops and `Send` impl checks |
| `0259` | Restricted local drop contract | Extends `-rust_restricted_contracts` to local `Drop` guards (`PanicGuard`, `Dropper`, `DropGuard`) |

## Spec overlay soundness audit (`specs/prelude_core.rsspec.patch`)

Stock VeriFast 26.10 `prelude_core.rsspec` declares an auto-lemma
`field_ptr_provenance_injective` asserting that
`field_ptr_provenance_parent(field_ptr_provenance(p, structTypeid, fieldOffset), fieldOffset) == p`,
ignoring `structTypeid`. When two nested `#[repr(C)]` types share offset `0`
(e.g., `InternalNode.data` at offset 0 and `LeafNode.parent` at offset 0),
Redux detects an axiom inconsistency (`Detected an inconsistency in the axioms`).
`specs/prelude_core.rsspec.patch` removes this unsound upstream auto-lemma in
the disposable spec tree; `verify.sh` actively greps every VeriFast log to
fail if any axiom inconsistency ever appears.

## `#assume` audit in compiler patches `0246` and `0247`

There are **zero** `assume(...)` calls in any user proof file (`verified/`,
`callers/`, or `specs/`). The two internal `#assume(false)` nodes emitted by
patches `0246` and `0247` exist strictly in unreachable tool-synthesized stub
bodies:

1. `0246-fnonce-contract.patch` (line 278): emits `__fn_once_pack` as a
   trusted primitive axiom-lemma converting a closure's verified
   `fn_once_contract` (whose call and drop obligations are **actually verified**
   by the two sibling checked lemmas `__fn_once_call_check` and
   `__fn_once_drop_check`, neither of which contains `#assume`) into the
   existential `std::ops::fn_once_spec` predicate.
2. `0247-trivially-droppable-no-unwind.patch` (line 46): synthesizes the
   `drop` contract body for Rust-compiler-certified trivially-droppable types
   (`needs_drop == false`, e.g., `NonNull`, `PhantomData`, `Range<usize>`,
   primitives) whose MIR destructor is a no-op that can never unwind.

Both patches (along with `0256` and the `field_ptr_provenance_injective` fix)
are candidates for upstreaming to `verifast/verifast`.

## Building

Run `bash verify.sh --ci` from `verifast-proofs/alloc/collections/btree/node.rs`
for a self-contained build and verification, or pass cached offline paths:

```bash
VERIFAST_OFFLINE=1 \
VERIFAST_SOURCE=/tmp/ch4-vf2610-dev/verifast \
VERIFAST_DEPS=/tmp/vfdeps-adf88dc \
VERIFAST_DECODER_BIN=/tmp/ch4-vf2610-dev/decoder/bin \
VERIFAST_CARGO_TARGET_DIR=/tmp/ch4-vf2610-dev/wave1c-cache/target \
bash verifast-proofs/alloc/collections/btree/node.rs/verifast-patches/build.sh /tmp/ch4-phase0/tool
```
