# Challenge 7: `core::sync::atomic` (VeriFast)

`original/sync/atomic.rs` is `library/core/src/sync/atomic.rs` (main f94155ef) with four attribute lines
prepared (P1 below). `verified/sync/atomic.rs` is the same file with VeriFast annotations. The refinement
checker shows that `verified/` refines `original/`.

## Run

**This proof uses a changed VeriFast**: release 26.10 plus `verifast-26.10.patch` (see "The changed VeriFast"). To
build it and check everything, on Linux (x86_64) or macOS (arm64), in this folder:

```
bash build-verifast.sh ~/vf-ch7 && PATH=~/vf-ch7/bin:$PATH VFTARGET=aarch64-unknown-linux-gnu bash verify.sh
```

`VFTARGET` makes sure that the 128-bit `from_ptr` methods are compiled. `.github/workflows/verifast-challenge-7.yml`
runs the same two scripts. On a Mac, `gcc` must be Apple's: the build fails if a GNU `gcc` comes first on the PATH.
Expected: 0 errors, 686 statements verified (792 with the clients, see "Panics" and Part 2), no refinement errors. `verify.sh` checks
everything twice, with debug assertions on and off, and gets the same numbers.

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
  `atomic_and`, `atomic_or` and `atomic_xor` also accept a slot with any invariant on the values, if the caller proves that the
  operation keeps it; they then also say that the old value they return satisfies it. That covers `AtomicBool::fetch_and`,
  `fetch_or` and `fetch_xor`, which call them on the bool's byte, which has to stay 0 or 1. For a slot whose invariant is
  `atomic_inv_true` (integers, raw pointers) nothing more is asked than before. `client/and_or_xor.rs` calls the three as
  `AtomicBool` does, and takes an ordinary `bool` through atomic use and back. Callers that put 2 into the byte, use the
  proof for one operation for another, prove nothing, or use `atomic_add` on the byte are refused (the negative tests `C-*`).
- **Part 3:** the contracts of the intrinsics they call (A1-A5 below).
- 29 functions of `atomic.rs`: 14 `from_ptr` methods and 15 helpers. VeriFast also checks 70 lemmas (proof steps,
  most of them generated; counted on an earlier VeriFast version). 686 statements, 0 errors. Refinement checker
  clean. `verify.sh` fails unless exactly 686 statements are verified, because a function that loses its contract is
  skipped without a message.

## Panics

Paths after a panic are checked, for all 29 functions, with `-C panic=unwind`. Stack overflow, running out of memory and
aborts do not count as panics here.

| Function | Panics | State after the panic |
|---|---|---|
| the 14 `from_ptr` methods | never | |
| `atomic_swap`, `atomic_add`, `atomic_sub`, `atomic_and`, `atomic_nand`, `atomic_or`, `atomic_xor`, `atomic_max`, `atomic_min`, `atomic_umax`, `atomic_umin` | never, for any ordering | |
| `atomic_store` | if and only if `order` is `Acquire` or `AcqRel` | nothing was written; the caller has all its permissions again |
| `atomic_load` | if and only if `order` is `Release` or `AcqRel` | the same |
| `atomic_compare_exchange`, `atomic_compare_exchange_weak` | if and only if `failure` is `Release` or `AcqRel`, whatever `success` is | the same |

- **How the contracts say it.** "Never" is `on_unwind_ens false`. For the other four, `ens` says that the ordering is not one
  of those in the table, and `on_unwind_ens` says that it is one of them. "If and only if" is meant for calls that end:
  termination is not proved.
- **Nothing has changed.** The contracts are about a slot `[f]atomic_points_to(dst, 1, inv)`, which does not name the
  current value, because other threads may change it. The caller gets the same slot back, with the same `f` and `inv`. The contracts
  of `atomic_store` and the two `atomic_compare_exchange` ask for `inv(val)` (or `inv(new)`) only if the ordering does not
  make them panic, so they cannot write that value when they do. This is the one precondition that changed, and it
  became weaker. `client/after_panic.rs` takes "the value is `v0`" as `inv`, with the whole slot, and shows for each of the four
  functions that the value is still `v0` after the panic, whatever new value was passed.
- **Using the memory again.** The last function of the client starts from that state, reads `v0` atomically, and then
  writes the memory as ordinary memory. The client models the panic; it does not catch it, because VeriFast has no contract for
  `catch_unwind`.
- **Not covered.** The safe methods that call these helpers (such as `AtomicBool::store`, and `compare_exchange`) have no
  contract here, as before. So this proof does not say when they panic.
- **The refinement checker does not compare what happens while unwinding.** So `verify.sh` also compares the program text of
  `verified/` and `original/`, with macros expanded and comments removed. They are identical except in `from_ptr`, where
  `&*ptr.cast()` is written `let r = &*ptr.cast(); r`, to make room for proof steps. That changes nothing after a panic:
  nothing there can panic, and a reference has no destructor.
- **Library functions taken not to panic** (trusted, in VeriFast's `bin/rust`; lines are those of `library/core/src`): the
  atomic intrinsics A1-A5, each marked `#[rustc_nounwind]` (`intrinsics/mod.rs:153-492`), and `fmt::Arguments::from_str`,
  which makes the panic message (`fmt/mod.rs:815`: two conversions, no call that can panic). `panic_fmt` itself is taken to
  unwind always, and to give the thread token back.
- **Tests of the contracts**, with debug assertions on and off. `assert false` after a call is refused for each of the 15
  helpers and for `from_ptr` of `AtomicBool`, `AtomicPtr<T>` and `AtomicU64`; `false` on the path after the panic is refused
  for each of the four that can panic. Ten planted faults were refused, each for the expected reason: the claims that
  `atomic_store` never panics, or only for `AcqRel`; a clause that loses the thread token, one that loses the slot, and one
  that gives the slot back twice; a store that writes before it panics; a load that returns for `Release`; a swap that panics
  for `SeqCst`; the claim that `success` makes `atomic_compare_exchange` panic; and a `Release` store of a value that may break the
  invariant. The negative tests in `../atomic.rs-negative` are run by CI; for `atomic_and`, `atomic_or` and `atomic_xor` they
  include `false` after a call on a bool's byte (`V-*`).

## Trust list

- **A1-A5, intrinsic specifications** (in VeriFast's `bin/rust/std/lib.rsspec`; intrinsics have no body to
  verify):
  - A1 `atomic_store`: needs `[f]atomic_points_to(dst, 1, inv)` and `inv(val)`; ordering Relaxed, Release or SeqCst.
  - A2 `atomic_load`: needs `[f]atomic_points_to(src, 1, inv)`; returns `v` with `inv(v)`; ordering
    Relaxed, Acquire or SeqCst.
  - A3 `atomic_xchg`: needs the full fraction and `inv(val)`; returns `v` with `inv(v)`; any ordering.
  - A4 `atomic_xadd/xsub/and/nand/or/xor/max/min/umax/umin`: need the full fraction on a slot whose
    invariant is `atomic_inv_true` (every value valid: integers, raw pointers); any ordering. In this VeriFast,
    `atomic_and`, `atomic_or` and `atomic_xor` also accept a slot with another invariant if a fact
    `is_atomic_op_keeps` shows that the operation keeps it. The helpers `atomic_and`, `atomic_or` and `atomic_xor` pass this
    on to their callers. The three rules `atomic_and_value_bit`, `atomic_or_value_bit` and `atomic_xor_value_bit` say what the
    operations give for 0 and 1; only the client uses them. These texts are in the patch unchanged from VeriFast commit
    `4d12cf95` of https://github.com/tonygair/verifast.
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
- **C2:** `-skip_specless_fns`. (C1 was `-ignore_unwind_paths`, which is no longer used.) The run with the client also has
  `-allow_dead_code`, because four of the client's functions never return.
- **P1:** the four `#[rustc_diagnostic_item = ...]` attributes become `#[doc = "PREP: ..."]` in both copies,
  because they clash with `core`'s items when the file is compiled as its own crate. `verify.sh` checks that
  nothing else differs from `library/`.

## The changed VeriFast

Release 26.10 cannot check this file. The patch adds what is missing, and repairs soundness bugs that we found on the
way. It has not been reviewed by VeriFast's maintainers; we offered the changes to them in verifast/verifast#1073.
**Whoever accepts this proof also relies on the patch.**

| Part of VeriFast | Lines added | What changes |
|---|---|---|
| `bin/rust` (specifications, trusted) | 2602 | Contracts of library functions, and rules about Rust's types. This proof uses A1-A5 and the basic rules; many of the others are for other proofs |
| `src/rust_frontend/vf_mir_exporter`, `vf_mir` | 7719 | Reads more of rustc's output, and refuses programs on which VeriFast would be unsound |
| `src/rust_frontend/vf_mir_translator` | 3354 | Const generic arguments, associated types, contracts on trait methods, loops, references into enum variants |
| `src/refinement_checker` | 2234 | Compares more than 26.10 does, among it functions with const generic parameters |
| the rest of `src` | 2853 | Support for the above in the verifier, and soundness repairs |

- **Why the patch is this large.** Most of the lines are soundness repairs, and support for other proofs. We chose the
  version that has had the most testing over the shortest one.
- **What is checked.** `build-verifast.sh` fetches the commit of release 26.10 from VeriFast's own repository, applies
  the patch, and stops unless the result has the expected Git tree hash. The other downloads (the Rust toolchain,
  VeriFast's package of OCaml and Z3, and one code generator) are pinned by SHA-256 or by Git commit.
- **Where it comes from.** The patched `src` and `bin` are those of commit
  `8a38b346306bdf6c69e8988100508fa8cad2d592` of https://github.com/tonygair/verifast (branch
  `ch7-oldx-2026-12-18`), which has the history and the tests. Nothing is downloaded from there. That commit is
  `204888d5` (branch `integration/repairs-2026-12-11`) plus a soundness repair of requires/ensures loops: a loop's
  `old_x` values no longer reach past the loop, and the loop body may not assign them. The proof was written on the
  earlier commit `9054500d`, and passes unchanged on `204888d5` and on this one; the panic clauses were written on
  `204888d5`.

The idea of building a patched VeriFast inside a solution comes from model-checking/verify-rust-std#828. Once a release
has these changes, the proof can be called from `check-verifast-proofs.sh`, and the patch, the build script and the
workflow can go.
