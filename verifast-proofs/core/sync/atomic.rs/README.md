# Challenge 7: `core::sync::atomic` (VeriFast)

`original/sync/atomic.rs` is `library/core/src/sync/atomic.rs` (main f94155ef) with four attribute lines
prepared (P1 below). `verified/sync/atomic.rs` is the same file with VeriFast annotations. The refinement
checker shows that `verified/` refines `original/`.

Run: `bash verify.sh` (on x86_64, `VFTARGET=aarch64-unknown-linux-gnu bash verify.sh`, so that the 128-bit
`from_ptr` methods are compiled).

## What is proved

- **Part 1:** all `from_ptr` methods: `AtomicBool`, `AtomicPtr<T>` (for every `T`), `AtomicI8` to
  `AtomicU128`, `AtomicIsize`, `AtomicUsize`. Contract (RustBelt style, as in VeriFast's own atomics test):
  ```
  req [?q]lifetime_token('a) &*& full_borrow('a, <slot>_full_borrow_content(currentThread, ptr)) &*&
      ptr as usize % std::mem::align_of::<Atomic<T>>() == 0;
  ens [q]lifetime_token('a) &*& [_](<Atomic<T>>.share('a, currentThread, result));
  ```
  The alignment is a condition of its own because an `Atomic<T>` can be more aligned than a `T` (`AtomicU64` on
  32-bit x86). The share predicate says that the address is valid for a reference, and holds a fractured borrow
  of `atomic_points_to(slot, 1, atomic_inv_true)`. While the
  reference lives, the slot can only be accessed atomically, so there are no data races and no mixed-size
  accesses. The permission comes back when `'a` ends.
- **Part 2:** `atomic_store`, `atomic_load`, `atomic_swap`, `atomic_add`, `atomic_sub`,
  `atomic_compare_exchange`, `atomic_compare_exchange_weak`, `atomic_and`, `atomic_nand`, `atomic_or`,
  `atomic_xor`, `atomic_max`, `atomic_min`, `atomic_umax`, `atomic_umin`. All of them need an
  atomic slot that was made from the full permission for the memory. That includes `atomic_load`: std asks for memory that is valid for writes there
  too, because an atomic load from read-only memory can be undefined behaviour.
- **Part 3:** the contracts of the intrinsics they call (A1-A5 below).
- 29 functions of `atomic.rs`: 14 `from_ptr` methods and 15 helpers. VeriFast also checks 70 lemmas (proof steps,
  most of them generated). 645 statements, 0 errors. Refinement checker clean.

## Trust list

- **A1-A5, intrinsic specifications** (in VeriFast's `bin/rust/std/lib.rsspec`; intrinsics have no body to
  verify):
  - A1 `atomic_store`: needs `[f]atomic_points_to(dst, 1, inv)` and `inv(val)`; ordering Relaxed, Release or SeqCst.
  - A2 `atomic_load`: needs `[f]atomic_points_to(src, 1, inv)`; returns `v` with `inv(v)`; ordering
    Relaxed, Acquire or SeqCst.
  - A3 `atomic_xchg`: needs the full fraction and `inv(val)`; returns `v` with `inv(v)`; any ordering.
  - A4 `atomic_xadd/xsub/and/nand/or/xor/max/min/umax/umin`: need the full fraction on a slot whose
    invariant is `atomic_inv_true` (every value valid: integers, raw pointers); any ordering.
  - A5 `atomic_cxchg/cxchgweak`: need the full fraction and `inv(new)`; return the old value with
    `inv(old)`; the failure ordering is not Release or AcqRel.
  Each precondition is at least std's documented one; postconditions claim nothing beyond the model.
- **T7a-T7d, `Atomic<T>` storage is a slot of type `T`** (the 4 `assume(false)` lemma bodies right after
  `struct Atomic<T>`; `verify.sh` checks they are the only assume statements). They are justified by the safety
  contract of the sealed trait `AtomicPrimitive` (`pub impl(self) unsafe trait`, implemented only by the
  `impl_atomic_primitive!` lines, each with `Storage = AlignN<integer or raw pointer>`), quoted from the file:
  "The associated `Self::Storage` type must have the same size, but may have fewer validity invariants or a
  higher alignment requirement than `Self`."
  - T7a: an `Atomic<T>` whose storage is valid as `T` gives a `T` at the same address, aligned for atomic access.
  - T7b: the reverse, if the address is aligned for `Atomic<T>`.
  - T7c: the storage's ownership predicate holds for any value (every `Storage` wraps an integer or raw pointer).
  - T7d: for `p: *T`, the slot of `p as *Atomic<T>` is `p`.
- **B:** VeriFast's own `atomic_points_to` model (unchanged).
- **C1/C2:** `-ignore_unwind_paths` (as in the LinkedList and RawVec proofs) and `-skip_specless_fns`.
- **P1:** the four `#[rustc_diagnostic_item = ...]` attributes become `#[doc = "PREP: ..."]` in both copies,
  because they clash with `core`'s items when the file is compiled as its own crate. `verify.sh` checks that
  nothing else differs from `library/`.

## Dependencies

This needs a VeriFast with changes that are not yet released (see the PR description). It is therefore not
yet called from `check-verifast-proofs.sh`.
