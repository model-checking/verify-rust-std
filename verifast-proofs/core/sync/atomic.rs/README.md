# Challenge 7: atomic types and intrinsics, verified with VeriFast

This directory verifies the unmodified `library/core/src/sync/atomic.rs` against
[Challenge 7](../../../../doc/src/challenges/0007-atomic-types.md), for
`x86_64-unknown-linux-gnu` and `aarch64-unknown-linux-gnu`. It uses VeriFast
master `0a83dba` with [`verifast-26.10.patch`](verifast-26.10.patch). The
contracts of the atomic intrinsics are trusted; see [Trusted base](#trusted-base).

## Results

| Challenge 7 criterion | Result | Where |
| --- | --- | --- |
| Part 1: safety contracts for the 12 `from_ptr` methods, verified for all values of the pointee | Verified | `AtomicBool::from_ptr`, `AtomicPtr::from_ptr` and `from_ptr` in `atomic_int!`. All 10 integer expansions on x86-64 and all 12 on AArch64 are verified, including `AtomicIsize` and `AtomicUsize`. `AtomicPtr<T>` is verified for every `Sized` `T` at once, which includes the required pointee sizes. |
| Part 2: safety contracts for the 14 unsafe helpers | Verified | `atomic_store` to `atomic_umin`, plus `atomic_min`, at the end of `verified/atomic.rs`. The contracts are generic in `T` and verified once for all instantiations. |
| Part 3: safety contracts for the 91 intrinsic ordering variants | Specified (trusted) | `lib.rsspec` in the patch. The current library declares one const-generic intrinsic per operation, such as `atomic_load::<T, ORD, VOLATILE>`, instead of one function per ordering. The verifier decodes `ORD` and dispatches each legal ordering to its contract. Illegal orderings are static errors. |
| Part 2 (optional): no panics in the public safe methods | Unclaimed | The public safe methods get no contracts. For the helpers, `atomic_store`, `atomic_load` and both compare-exchange helpers state in `on_unwind_ens` what the permission is after an invalid ordering panics. The other helpers have `on_unwind_ens false`, because their bodies accept every ordering. |

The required `VeriFast Challenge 7` workflow runs these checks:

* On x86-64 and AArch64, `verify.sh` verifies `verified/` and checks with
  `refinement-checker` that `original/` refines `verified/`. It also diffs
  `original/` against `library/` and runs `check-intrinsics.py`, which compares
  `AtomicOrdering` and the 15 intrinsics used by the verified helpers.
* On x86-64 and AArch64, `check-module.py` checks that the 14 constructors and
  15 helpers are reported verified, and verifies the two composition clients
  below.
* On x86-64 only, `check-module.py` checks that 11 weakened proofs are rejected
  with their expected diagnostics.

## Why `from_ptr` is sound: ownership

The safety section of `from_ptr` requires that `ptr` is aligned, valid for
reads and writes for `'a`, and that the caller follows the
[memory model for atomic accesses](../../../../library/core/src/sync/atomic.rs).
That model forbids only *non-synchronized* conflicting accesses:

* a data race, where two accesses overlap, at least one writes, at least one is
  non-atomic, and neither happens-before the other;
* a mixed-size race, where two atomic accesses partially overlap, at least one
  writes, and neither happens-before the other.

Overlapping reads are always allowed, and conflicting accesses are allowed
when synchronization orders them.

The contract enforces a stricter rule that implies this one. It turns the
location into ownership that is lent for all of `'a`:

```rust
pub const unsafe fn from_ptr<'a>(ptr: *mut bool) -> &'a AtomicBool
/*@
req atomic_mask(MaskTop) &*& [?q]lifetime_token('a) &*&
    ptr as usize % std::mem::align_of::<Self>() == 0 &*&
    exists::<bool>(?fresh) &*&
    if fresh { *ptr |-> ?value } else { [_]frac_borrow('a, atomic_slot(ptr as *u8, std::intrinsics::atomic_bool_byte)) };
@*/
/*@
ens atomic_mask(MaskTop) &*& [q]lifetime_token('a) &*&
    ref_origin(result) == ref_origin(ptr as *Self) &*&
    [_]frac_borrow('a, atomic_slot(ptr as *u8, std::intrinsics::atomic_bool_byte)) &*& [_]frac_borrow('a, ref_initialized_(result)) &*&
    if fresh { borrow_end_token('a, initialized(ptr)) } else { true };
@*/
```

with

```
pred_ctor atomic_slot<T>(p: *T, inv_: fix(T, bool))(;) = std::intrinsics::atomic_points_to(p, 1, inv_);
pred_ctor initialized<T>(p: *T)() = *p |-> ?v;
```

**What `from_ptr` borrows.** A *fresh* call takes the caller's ownership
`*ptr |-> value` of an initialized value at an aligned address, and lends it to
`'a` (`atomic_slot_new_bool`). Inside the borrow the proof converts it, with
VeriFast's `close_atomic_points_to` lemma, into `atomic_points_to(ptr, 1, inv_)`:
the permission to access the location atomically at one operand type, owning
all (`1`) of its bytes, where every stored value satisfies `inv_`. For
`AtomicBool` the slot is the storage byte and `inv_` is `atomic_bool_byte` (0 or
1); it holds because ownership of a `bool` implies a 0 or 1 byte. For the
integers `inv_` admits every value. For `AtomicPtr` it admits every address, and
the slot grants nothing about the pointee. A *reused* call
(`fresh == false`) needs an existing atomic view of the location for `'a`; that
is how several references to one location are created.

**How conflicting access is excluded during `'a`.** The caller gets back only
`[_]frac_borrow('a, atomic_slot(...))`, a duplicable share that any thread can
open with a fraction of `'a`'s lifetime token to obtain
`[f]atomic_points_to(ptr, 1, inv_)`. The proof's rule is that, until `'a` ends,
the location is reached only through this slot:

* A non-atomic read or write needs `*ptr |-> _`, which is inside the borrow
  until `'a` ends. No thread can perform one through that ownership while the
  reference lives, even one that synchronization would order.
* Every atomic access needs a share of the slot. The slot covers all bytes at
  one type, so a differently sized or partial atomic access cannot be formed,
  even a read.
* Concurrent atomic accesses through shares are allowed: atomic accesses of the
  same size never race. VeriFast checks each thread's resources separately, and
  the shares reach other threads through the `Sync` reference.

Every program that verifies is therefore free of data races and mixed-size
races on the location. This discipline also excludes some legal Rust programs,
including concurrent atomic and ordinary reads, and conflicting accesses
ordered by synchronization.

The same ownership excludes the other listed undefined behaviors:

* **Dangling or misaligned access.** The slot is created only from a live,
  aligned location, and lives no longer than `'a`.
* **Uninitialized reads.** The slot is created only from an initialized value.
* **Invalid values.** Every value read satisfies the slot invariant, so a byte
  read as `bool` is 0 or 1.
* **Intrinsic UB.** Illegal orderings do not verify. Loads and writes need full
  byte permission, so read-only memory is excluded except where the docs allow
  it (Part 3 below).

**How ownership returns.** The borrow is created with a restore lemma that turns
the slot back into `*ptr |-> v` (`open_atomic_points_to`). After the last use of
the reference the caller ends `'a` and exchanges `borrow_end_token('a,
initialized(ptr))` for ordinary ownership `*ptr |-> ?v` of an initialized
value. The contract records no write history.

The integer constructors in `atomic_int!` and `AtomicPtr::from_ptr` have the
same contract, with the unrestricted invariant. A VeriFast bug that skipped the
annotations of every macro expansion after the first is fixed by the patch, and
`check-module.py` checks that each expansion is reported as verified.

## The unsafe helpers

```rust
const unsafe fn atomic_store<T: Copy, const VOLATILE: bool>(dst: *mut T, val: T, order: Ordering)
//@ req thread_token(currentThread) &*& [?f]std::intrinsics::atomic_points_to(dst, 1, ?valid) &*& valid(val) == true;
//@ ens thread_token(currentThread) &*& [f]std::intrinsics::atomic_points_to(dst, 1, valid);
//@ on_unwind_ens thread_token(currentThread) &*& [f]std::intrinsics::atomic_points_to(dst, 1, valid);
```

Each helper needs a share of a slot that owns all of its bytes: exactly what
opening the `frac_borrow` from `from_ptr` gives. Writes require the value to
satisfy the slot invariant, and reads return a value that does. Arithmetic
helpers and `atomic_nand` need a slot that admits every value.

`AtomicBool` reaches `atomic_and`, `atomic_or` and `atomic_xor` with the
narrower `atomic_bool_byte` invariant. These three helpers therefore take any
slot and operand that satisfy `atomic_bitwise_allowed` from the patched
`lib.rsspec`: a slot that admits every value, or a `u8` slot holding 0 or 1
with a `u8` operand of 0 or 1. Because the helpers are generic, the patch states
the Boolean case through `atomic_bool_byte_at::<T>()`, which is specified only at
`u8`; a caller with the `AtomicBool` slot calls `atomic_bool_byte_at_u8` once.

### Composition with `from_ptr`

`check-module.py` appends two clients to the module and verifies them on both
targets. Each creates an `AtomicBool` with `from_ptr`, opens the returned slot,
and calls the actual `atomic_and`, `atomic_or` and `atomic_xor` helpers with a
Boolean operand:

* `challenge_7_bool_bitwise_client` passes the original pointer, cast to
  `*mut u8`. It uses the fresh-storage case of `from_ptr` and supplies the
  `thread_token` the helpers need, and it needs no pointer-origin premise.
* `challenge_7_bool_receiver_client` passes `atomic.v.get().cast::<u8>()`, the
  pointer `AtomicBool::fetch_and`, `fetch_or` and `fetch_xor` use. VeriFast models
  a pointer derived from a reference as `ref_origin` of that reference, and
  `from_ptr` guarantees `ref_origin(result) == ref_origin(ptr)`, but the slot is
  keyed on `ptr` itself. This client therefore also assumes
  `ref_origin(ptr) == ptr`, the premise VeriFast's own `AtomicBool::from_ptr`
  example (`tests/rust/safe_abstraction/atomic.rs`) and its `share_full_borrow`
  lemmas use. VeriFast cannot derive it, not even for the address of a local. A
  control checks that the client fails without it.

So the composition claim is: through the original pointer, under the existing
preconditions; through the receiver, under VeriFast's pointer-origin premise.

## The intrinsics

The intrinsics have no bodies, so their contracts in `bin/rust/std/lib.rsspec`
are trusted:

* Loads need `[f]atomic_points_to(src, 1, valid)` and return a valid value.
  The exception is `atomic_load_relaxed_up_to_eight_bytes`, which accepts any
  byte fraction. On the two verified targets, `x86_64` and `aarch64`, the
  verifier uses it only for a Relaxed load with a literal `VOLATILE = false`
  of at most 8 bytes. That load is aligned, because the slot requires
  `atomic_align_of`. These are the loads that the module docs guarantee to work
  on read-only memory on those targets. Other architectures have their own
  limits of 4 or 8 bytes by `target_arch`, listed in the table under "Atomic
  accesses to read-only memory" in
  [the module docs](../../../../library/core/src/sync/atomic.rs). Targets that
  table does not list have no guarantee. This proof checks no other target.
* Stores, exchanges, both compare-exchange forms, min and max need full byte
  permission and valid operands, and return a valid value. The expected value
  of a compare-exchange need not be valid.
* Add, sub and nand need full byte permission to a slot that admits every
  value. And, or and xor also accept the Boolean byte slot, as above.

The verifier rejects, at verification time, Release or AcqRel loads, Acquire or
AcqRel stores, a Release or AcqRel compare-exchange failure ordering, literal
volatile accesses, wide pointers, arithmetic operands of different types, and
min or max whose signedness does not match the operand. A generic `VOLATILE`
parameter, as in the helpers, gets the ordinary contract, which requires
writable storage and is at least as strong as a volatile access needs.

## Trusted base

1. **VeriFast with `verifast-26.10.patch`.** The patch applies to VeriFast
   master commit `0a83dba`. `build-verifast.sh` pins that commit for both the
   archive download and the Git fallback, and fails unless the patched source
   has tree `0fbb82ca`, the tree of the last commit of the upstream patch series.
   The 26.10 release supplies the remaining runtime files; master differs from
   26.10 in no file under `bin/`. [`verifast-upstream.md`](verifast-upstream.md)
   explains each change. The patch adds a VeriFast regression test for each
   change, and VeriFast's Rust and refinement-checker test suites pass with it.
   Once a VeriFast release includes it, `verify.sh` can join
   `../../../check-verifast-proofs.sh` and the separate workflow can go.
2. **The intrinsic contracts** in the patched `lib.rsspec`, and VeriFast's
   existing atomic-permission lemmas. VeriFast reads the intrinsic declarations
   from the toolchain it runs with (`nightly-2026-09-25`), not from this
   repository's library. `check-intrinsics.py` fails if `AtomicOrdering`, its
   discriminants or any of the 15 intrinsics used by the verified helpers is
   declared differently in `library/core/src/intrinsics/mod.rs`.
3. **VeriFast's known limitations.** VeriFast 26.10 does not fully check
   mutable-reference and `Box` aliasing ([Rust soundness notes](https://github.com/verifast/verifast/blob/f76012fb518703b1d98e243ac4f487f16877cfcb/tests/rust/README.md)).
   The constructors create shared references from raw pointers, and their
   contracts keep the location lent for the reference lifetime.
4. **Targets.** x86-64 and AArch64 Linux; AArch64 also has the 128-bit atomics.

The contracts cover ordinary (non-volatile) atomic accesses. They do not
describe value histories or synchronization, which the challenge does not ask
for.

## Files

| File | Role |
| --- | --- |
| `original/atomic.rs` | The library file. Four `#[rustc_diagnostic_item]` attributes become `#[doc]` attributes, because the proof crate cannot redefine core's diagnostic items. |
| `verified/atomic.rs` | The same file with VeriFast annotations. The only code change is `let result = ...; result` in the three `from_ptr` bodies, so that a ghost command can follow the reference creation. |
| `verify.sh`, `check-intrinsics.py`, `check-module.py` | The required checks described under [Results](#results). |
| `verifast-26.10.patch`, `build-verifast.sh` | The VeriFast changes and the pinned build. |
| `verifast-upstream.md` | What each VeriFast change does and why. |
| `update.sh` | Merges library changes into `verified/atomic.rs` after a toolchain update. |

## Running the proof

```sh
proof=verifast-proofs/core/sync/atomic.rs
rustup toolchain install nightly-2026-09-25 --profile minimal \
  --component rustc-dev,rust-src --target aarch64-unknown-linux-gnu
bash "$proof/build-verifast.sh" /tmp/verifast-c7
export PATH=/tmp/verifast-c7/verifast-26.10/bin:$PATH RUSTUP_TOOLCHAIN=nightly-2026-09-25
export LD_LIBRARY_PATH="/tmp/verifast-c7/verifast-26.10/bin:/tmp/verifast-c7/vfdeps-adf88dc/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
bash "$proof/verify.sh"
python3 "$proof/check-module.py"
```

## Further material

These are not part of the submission and are kept at fixed commits:

* The VeriFast changes split into five pull requests, each with a description:
  [`upstream/`](https://github.com/taylorelley/verify-rust-std/tree/5bd3a483258c6eb50daa964f457a3c3d59fc4366/verifast-proofs/core/sync/atomic.rs/upstream),
  and as branches ending at
  [`724abf10`](https://github.com/taylorelley/verifast/commit/724abf106f3a28fba654d5be82c0bfb177df7bb9)
  on the VeriFast fork.
* Exploratory evidence:
  [`supplementary/`](https://github.com/taylorelley/verify-rust-std/tree/5bd3a483258c6eb50daa964f457a3c3d59fc4366/verifast-proofs/core/sync/atomic.rs/supplementary).
  It has per-operation proofs of the public methods, native and Miri client
  tests, LLVM dispatch comparisons and scoped-thread analyses. It also has a
  stricter version of the optional panic criterion for the helpers:
  [Generic unsafe helpers](https://github.com/taylorelley/verify-rust-std/blob/5bd3a483258c6eb50daa964f457a3c3d59fc4366/verifast-proofs/core/sync/atomic.rs/supplementary/README.md#generic-unsafe-helpers)
  adds preconditions that exclude the panicking orderings and proves
  `on_unwind_ens false`.

## Credits

The constructor permission proofs build on the earlier VeriFast attempt by
jellllly420 ([#675](https://github.com/model-checking/verify-rust-std/pull/675)),
and on the `atomic_store` specifications that btj added to VeriFast.
