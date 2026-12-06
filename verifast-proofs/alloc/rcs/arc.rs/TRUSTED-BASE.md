# Challenge 27 — Arc and Weak trusted base

On 2026-12-06 in the `35314999f0ae` worktree, the x86-64 Linux gate reported **0 errors found (4753 statements verified)**, **54/54 target bodies**, **149/149 project lemmas**, and zero axiom-inconsistency diagnostics. All 47 prior targets and seven Priority 2 targets passed. Both checkers rejected **10/10** production mutations. [Positive gate](verify.sh) · [Negative gate](../arc.rs-negative/verify.sh)

| Verified targets | Methods |
| --- | --- |
| Arc construction and representation | `new`, `new_in`, `From<T>::from`, `from_inner`, `from_inner_in`, `from_ptr_in`, `into_inner_with_allocator` |
| Arc construction, Priority 2 | `try_new`, `try_new_in`, `pin`, `pin_in`, `try_pin`, `try_pin_in`, `<Arc<T> as Default>::default` |
| Arc sharing and retirement | `inner`, `deref`, `clone`, `downgrade`, `drop`, `drop_slow`, `try_unwrap`, `into_inner` |
| Arc uniqueness | `is_unique`, `get_mut`, `get_mut_unchecked` |
| Weak | `new`, `new_in`, `inner`, `clone`, `upgrade`, `upgrade::checked_increment`, `drop` |
| Initialization | `Arc<MaybeUninit<T>, A>::assume_init`, `Arc<[MaybeUninit<T>], A>::assume_init` |
| Arc raw owners | `into_raw`, `into_raw_with_allocator`, `from_raw`, `from_raw_in`, `increment_strong_count`, `increment_strong_count_in`, `decrement_strong_count`, `decrement_strong_count_in` |
| Weak raw owners | `into_raw`, `into_raw_with_allocator`, `from_raw`, `from_raw_in` |
| UniqueArc | `new`, `new_in`, `into_arc`, `downgrade`, `Deref::deref`, `DerefMut::deref_mut`, `Drop::drop` |
| UniqueArcUninit | `data_ptr` |

The Challenge 27 census is **11/12 public unsafe** (`downcast_unchecked` remains open) and **29/58 listed safe**. The safe total comprises the seven Priority 2 entries above, 11 earlier Arc methods (`into_inner_with_allocator`, `new`, `new_in`, `try_unwrap`, `into_inner`, `into_raw_with_allocator`, `as_ptr`, `inner`, `clone`, `get_mut`, `drop`), five Weak methods (`as_ptr`, `into_raw_with_allocator`, `upgrade`, `inner`, `drop`), all five listed UniqueArc methods, and `UniqueArcUninit::data_ptr`. The two UniqueArc constructors are supporting proofs. [Challenge function lists](../../../../doc/src/challenges/0027-arc.md#L36)

The gate also requires verification entries for both `as_ptr` methods, `data_offset`, `data_offset_alignment`, `rc::is_dangling`, and the `drop_with_weak` wrapper. Native refinement reported `No refinement errors found`, the production diff was empty and the inline Kani module matched in all 129377 bytes. [Proof](verified/arc.rs) · [Production snapshot](original/arc.rs)

## Proof and trust boundaries

- Whole-crate verification uses `-Cpanic=unwind -ignore_unwind_paths`. The positive gate separately checks unwind paths for all 16 Group A bodies, including all seven Priority 2 additions. Allocator ownership and sharing cover `Global`, `System` and borrowed handles to them. rustc checks variance on both crate roots. The private RustBelt specs supply representation-preserving lifetime subtyping, typed borrows and DST layout. [Challenge scope](../../../../doc/src/challenges/0027-arc.md#L119) · [Prepared specs](prepare-verifier.sh)
- `Box::try_new` and `try_new_in` consume the ability to drop the input. Only success returns it with a box containing that same value in the requested allocator. Failure returns an owned `AllocError`. The Arc proofs check both counters, preserve the input payload, and use the stock `Result` rules for `?`. [Box rules](arc_atomics.rsspec#L793) · [Fallible allocation](../../../../library/alloc/src/boxed.rs#L579)
- The private `Pin::new_unchecked` rule consumes the initialized header, payload and matching allocation with both counters one. The proof derives a `'static` allocation lifetime from that allocator. The gate checks the sole Arc specialization, the production `PinSafePointer` implementation and both `StaticAllocator` bounds. The shared-pin control supplies an ordinary owned Arc and fails the freshness obligation. [Pin rule](arc_atomics.rsspec#L847) · [Fresh allocation](verified/arc.rs#L2895) · [Arc pinning contract](original/arc.rs#L2649)
- `Box::new_uninit` returns a droppable box of `MaybeUninit`. `T::default()` may unwind while this box is live. On return it supplies an owned `T`. The non-unwinding `Box::write` rule records the exact initialized value, and `global_box` converts the allocator-indexed representation of a global box to the form consumed by `into_non_null`. [Box and Default rules](arc_atomics.rsspec#L803) · [Box write](../../../../library/alloc/src/boxed.rs#L1371)
- The focused UniqueArc destructor proof uses the existing payload-drop helper contract. Checking that helper separately with unwind enabled reports missing ownership of the implicit Weak during cleanup after a payload panic. The whole-crate run verifies the helper on normal return. [Drop helper](verified/arc.rs#L8169)
- Refcount histories model Release sequences, Acquire reclamation and the checked upgrade callback. Overflow assumes fewer than `usize::MAX - MAX_REFCOUNT - 1` concurrent post-increment abort windows. The gate binds static registration to the concrete permanent strong root. Synchronized owned Send transfers the generation, count ticket and visible creation write. [Atomic rules](arc_atomics.rsspec) · [Static registration](arc_static.rsspec)
- Exclusive heap mutation requires the receiver's full count ticket and a fresh successful weak-lock, strong-Acquire and weak-Release sequence. Recovery consumes that observation once, retires the payload lifetime, and lends the full borrow. Shared observation and the immortal static root retain their read permissions. [Ownership proof](verified/arc.rs) · [Coherence rules](arc_atomics.rsspec)
- Sized `assume_init` requires the caller's allocation, the full initialized header with both counts one, `header.data.inner() == some(value)` and `<T>.own(t, value)`. The layout rule identifies the two atomic fields, tail address, size and alignment across the repr(C) cast. RustBelt opens the initialized slot before the proof publishes an owned `Arc<T, A>`. Shared-handle conversions are outside this contract. [Sized conversion](verified/arc.rs) · [Layout rules](arc_static.rsspec)
- Slice initialization consumes an exclusive header with both counts one and exactly the number of slots in its metadata. Every slot holds `some(v)` and `T.own(t,v)`. The recursive proof converts those permissions to the typed slice, including length zero. The repr(C) rule preserves the two counters, tail address, metadata and allocation layout. [Representation rules](arc_static.rsspec)
- A UniqueArc starts with strong zero, an implicit weak slot, exclusive payload ownership and half of the pre-publication phase cell. A Weak can access the atomic words under its ticket. Reading the payload requires publication. The real Release store changes the phase, creates the first strong ticket and publishes the initialized payload. The relaxed increment creates an independent weak ticket and incurs the same overflow obligation as Weak cloning. A mutable borrow lends only the tail. Dropping the builder retires its payload and discharges its implicit weak through the checked drop wrapper. [Proof](verified/arc.rs) · [Atomic rules](arc_atomics.rsspec)
- The external sharing rules model a persistent implication and atomic access during a live allocation lifetime. The latter requires a checked callback that exhibits the physical word on every inspection. The forwarding directive on `strong.store` follows a separately verified reference to exactly `(*packed.ptr.as_ptr()).strong`. The gate audits both statements. [Atomic rules](arc_atomics.rsspec) · [Receiver audit](verify.sh)
- The uninitialized guard owns its allocator, allocation token and raw bytes. The guard records the requested header alignment and padded size. The offset proof uses the dynamic tail layout, repr(C) padding and the byte-add bound. The private `*mut T::byte_add` binding retains the byte permission, provenance and metadata. The September and November sysroots implement `Layout::alignment` as a single field read, which justifies its non-unwinding spec. The Option and Layout upcasts preserve the corresponding Rust representations. [Pointer binding](prepare-verifier.sh) · [Layout rules](arc_static.rsspec)
- Raw round trips cover the same payload type and metadata. The projection records the repr(C) displacement and DST alignment. Reversing it with `byte_sub` requires a live count ticket of the recorded generation. The dangling Weak takes its sentinel branch. Returning an owner also checks allocator identity. [Raw ownership](verified/arc.rs) · [Pointer primitives](arc_static.rsspec)
- The exporter erases `ManuallyDrop`. Its one-field derived Clone forwards the checked `Arc::clone` pointer postcondition while the source borrow is live. The generic Clone rule supplies the returned owned handle. The gate checks the pinned wrapper definition and its sole Arc specialization. Sharing a standard allocator field requires a real borrow of the allocator and a field fraction. [Clone rule](arc_atomics.rsspec) · [Increment proof](verified/arc.rs)
- Native 26.10 cannot compare a MIR `RawPtr` field projection after entering a changed function span. Both authored `as_ptr` definitions match production byte for byte. For VeriFast, Bash moves their adjacent contract comments into the signatures. Native refinement reads the authored source directly, including each mutated input. [Source preparation](prepare-verifier.sh)

## Production mutations

Each patch applies to a temporary copy with `patch --batch --forward --fuzz=0`. Each row requires the indicated semantic failure from VeriFast and a production-body difference from the native refinement checker. [Patches](../arc.rs-negative/mutations/) · [Diagnostic checks](../arc.rs-negative/verify.sh)

| Method | Production change | Failed VeriFast obligation |
| --- | --- | --- |
| `Arc::drop` | Remove final Acquire fence | Last strong release undelivered |
| `Arc::drop` | Change decrement from Release to Relaxed | Decrement requires Release |
| `Weak::drop` | Remove final Acquire fence | Last weak release undelivered |
| `Arc::try_unwrap` | Remove Acquire fence | Strong reclamation permission missing |
| `Arc::into_inner` | Remove Acquire fence | Strong reclamation permission missing |
| `Weak::upgrade::checked_increment` | Remove the zero guard | The callback would return `Some(1)` for zero |
| `Arc::is_unique` | Change the strong Acquire load to Relaxed | Missing Acquire observation after the weak lock |
| Sized `assume_init` | Write `MaybeUninit::uninit()` before the cast | Slot contents may be `none` |
| `UniqueArc::into_arc` | Change Release store to Relaxed | `Ordering::Relaxed = Ordering::Release` fails |
| Slice `assume_init` | Clear the first slot of a nonempty slice | `MaybeUninit::inner(...) = some(v)` fails |

## Frozen frontend exclusions

| Requested methods | Reproduced obstacle with the nine patches |
| --- | --- |
| `new_uninit`, `new_uninit_in`, `new_zeroed`, `new_zeroed_in` | Each real `allocate_for_layout` call reports `Function calls that pass closures are not yet supported`. [Constructors](original/arc.rs#L535) |
| `new_cyclic_in`, `new_cyclic` | 26.10 leaves the higher-ranked callback's `FnOnce<(&Weak<T,A>,)>::Output` unequal to `T`. Native refinement also fails on the callback argument tuple when this body is annotated. The Global method delegates. Publication uses `fetch_add(1, Release)`. The callback constructor remains open. [Callback and publication](original/arc.rs#L829) |
| `make_mut` | The clone and weak-dissociation branches both reach `UniqueArcUninit::new`, whose allocator closure call produces the same frontend error even for a sized tail. The three-branch copy-on-write proof remains open. [Branches](original/arc.rs#L2719) · [Allocation helper](original/arc.rs#L4622) |
| `UniqueArcUninit::drop` (required, open) | Its deallocation calls `arcinner_layout_for_value_layout`. With a specification for `Layout::extend`, VeriFast reaches the capture-free panic callback and reports `Function calls that pass closures are not yet supported`. Native refinement also rejects substituting a function item. [Guard drop](original/arc.rs#L4673) · [Exact expression](original/arc.rs#L421) |
| `From<Arc<str>> for Arc<[u8]>` | `verified/arc.rs(11121,13-15): error: Str types are not yet supported` at the input parameter. [Production method](original/arc.rs#L4384) |
| `Arc<[T], A>::into_array` | `verified/arc.rs(6886,48-76): error: Todo: ConstKind::Param` at the return type. [Production method](original/arc.rs#L1456) |
| `TryFrom<Arc<[T], A>> for Arc<[T; N], A>` | `verified/arc.rs(11131,46-71): error: Todo: ConstKind::Param` at the return type. [Production method](original/arc.rs#L4394) |

Run `bash verifast-proofs/alloc/rcs/arc.rs/verify.sh --diagnostics NAME` with `str-bytes`, `into-array` or `try-from-array` to reproduce each Priority 2 diagnostic. Each exits 1 during signature translation. The `uninit-drop-layout` probe adds a frame-only `Layout::extend` spec to the temporary verifier and exits 1 at the panic callback.

The frozen verifier rejects reachable calls marked `#verifast_call_with_closure_genargs` (`verifast-26.10/src/verify_expr.ml:2879-2880`). The accompanying Kani suite in [`library/alloc/src/rcs/arc.rs`](../../../../library/alloc/src/rcs/arc.rs) verifies **492 / 492** harnesses (**12/12** public unsafe contracts and **57/58** listed safe functions, **97/97** `kani::cover` properties satisfied), covering all 29 safe functions and `downcast_unchecked` left outside VeriFast's frozen frontend.

## Reproduction and controls

Run from the repository root (scripts automatically fetch/verify pinned toolchains and source tarballs on a clean Linux x86-64 host; set `VF_ARC_SOURCE_ARCHIVE`, `VF_ARC_DECODER`, and `CARGO_NET_OFFLINE=true` for offline reproduction):

```bash
bash verifast-proofs/check-verifast-proofs.sh
bash verifast-proofs/check-verifast-proofs-negative.sh
```

To run the Arc suite standalone:

```bash
bash verifast-proofs/alloc/rcs/arc.rs/verify.sh
bash verifast-proofs/alloc/rcs/arc.rs-negative/verify.sh
```

The build pins VeriFast 26.10 source SHA-256 `d8ac9f2f744216460c440560e2b23de81d57fcdf5384689e4983adca0fadc37a`, `capnpc-ocaml-decoder` commit `2d6606d9b59cd0c88a66729f3f076c10c0c8e0b2` (SHA-256 `29c8025b7fbf96213db5a07fef707e214a4f7547b84a89faf9816cd0ad117b59`), the September 25 MIR exporter and the November 21 repository rustc. All nine retained patches (`01`–`09`) were individually ablated to confirm each is strictly necessary. [Build](build-verifast.sh) · [Patches](patches/verifast-26.10/)

| Ablation | First failing check without the indicated patch |
| --- | --- |
| MIR and specification parsing | `01` variance and nested Rust syntax, `02` function-item operands, `05` reference specialization, `06` const pointer impl |
| Static addresses | `03` native refinement of a static pointer, `04` nonzero address of the named static |
| Ownership | `07` RustBelt lemma type arguments, `08` allocator pair ownership, `09` packed Arc field borrow |

The positive gate audits all eleven receiver directives, checks project dead code, and rejects nine focused controls, including loss of payload validity, loss of a raw count and pinning with ordinary Arc ownership. The heap write and republication proof verified 37 statements with unwind checking. The 13 control files yielded 11 positive VeriFast checks, 26 expected rejections (22 VeriFast, three rustc, one native refinement), one positive native refinement, and the runtime heap/static handoff check. [Gate](verify.sh) · [Controls](tests/controls.sh)
