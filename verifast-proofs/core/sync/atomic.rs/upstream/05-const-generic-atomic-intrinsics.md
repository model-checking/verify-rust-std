# Rust: const-generic atomic intrinsics

Since mid-2025, the standard library declares one intrinsic per atomic
operation with the ordering as a const generic, for example
`atomic_load::<T, const ORD: AtomicOrdering, const VOLATILE: bool>`. VeriFast
26.10 stops with `Unsupported constant value tree` at any call, so no code that
uses atomics can be verified on a current toolchain. That includes
`core::sync::atomic`, `Arc` and locks.

## Translator

`specialize_atomic_access` decodes the `AtomicOrdering` argument at calls to
`atomic_load`, `atomic_store`, `atomic_xchg`, `atomic_cxchg`, `atomic_cxchgweak`,
`atomic_xadd`, `atomic_xsub`, `atomic_and`, `atomic_nand`, `atomic_or`,
`atomic_xor`, `atomic_max`, `atomic_min`, `atomic_umax` and `atomic_umin`, and
maps each call to a contract in `lib.rsspec`. These are static errors:
* Release or AcqRel loads, Acquire or AcqRel stores, and a Release or AcqRel
  compare-exchange failure ordering. These mirror the library's panics.
* A literal `VOLATILE = true` (not modeled).
* Wide pointers, arithmetic with mismatched operand types, and min or max whose
  signedness does not match the operand.

Generic operands and a generic `VOLATILE` use the parametric contracts below.
The exporter decides pointer thinness in the function's typing environment,
so `*mut T` with `T: Sized` is accepted and `T: ?Sized` is rejected.

## Specifications (`lib.rsspec`)

The contracts use the existing `atomic_points_to` predicate and generalize the
existing `atomic_store_*` specifications:

* **Loads** return a value satisfying the slot invariant and need byte
  permission `1`. Atomic accesses to read-only memory are UB ("Atomic accesses to
  read-only memory" in the `core::sync::atomic` docs), and a load may be
  implemented with a compare-exchange. The one exception follows those docs: a
  Relaxed load with a literal `VOLATILE = false` whose concrete operand fits the
  target's size limit goes to `atomic_load_relaxed_up_to_eight_bytes`, which
  accepts any fraction. The limit is 4 bytes for `target_arch` `x86`, `arm`,
  `loongarch32`, `mips`, `mips32r6`, `powerpc`, `riscv32`, `sparc` and
  `hexagon`; 8 bytes for `x86_64`, `aarch64`, `loongarch64`, `mips64`,
  `mips64r6`, `powerpc64`, `riscv64`, `sparc64` and `s390x`; and there is no
  exception on other targets, such as `arm64ec`. Fixed-width integers use their
  width, and `isize`, `usize` and thin raw pointers use rustc's pointer width.
  The exporter sends rustc's `target_arch` (`targetArch`): the LLVM triple would
  not do, because Apple's `aarch64` triples begin with `arm64`, and so does
  Windows ARM64EC.
* **Stores, exchanges, both compare-exchange forms, min and max** need byte
  permission `1` and operands that satisfy the invariant, and return a value
  that satisfies it. The expected value of a compare-exchange need not satisfy
  the invariant: if the comparison succeeds, it equals the current value, which
  does.
* **Add, sub and nand** need a slot that admits every value. **And, or and
  xor** also accept a `u8` slot with the 0-or-1 invariant and a 0-or-1 `u8`
  operand, which is what `AtomicBool` needs. The generic contract states this
  with `atomic_bitwise_allowed`, so that a helper that is generic in the operand
  type, such as `atomic_and` in `core::sync::atomic`, can keep the invariant. It
  refers to `atomic_bool_byte_at::<T>()`, which the lemma
  `atomic_bool_byte_at_u8` specifies at `u8` only.
* `atomic_align_of` facts for every integer width and thin pointers, and
  `usize::wrapping_mul`.

These are trusted specifications and deserve the closest review.

**Tests.** `tests/rust/purely_unsafe/atomic_intrinsics.rs` covers:
* concrete and generic loads, stores and exchanges;
* both compare-exchange forms, including a comparison of a 0-or-1 byte with 2,
  which fails and leaves the slot unchanged;
* integer and pointer arithmetic;
* signed and unsigned min and max;
* the byte AND, OR and XOR with a 0-or-1 slot, directly and through a helper
  that is generic in the operand type, and NAND, which needs an unrestricted
  slot. The generic helper rejects an operand of 2 and the Boolean invariant at
  `u16`.

It checks that a small Relaxed load works with a read fraction. It also checks
that these fail with one: a store, an Acquire load, a 128-bit Relaxed load, and
a load whose volatility is a parameter. These must be rejected:
* `atomic_intrinsics_bad_ordering.rs`, a Release load, with full permission so
  that the ordering is the only reason it fails;
* `atomic_intrinsics_wide_ptr.rs`, a `?Sized` pointee;
* `atomic_intrinsics_mismatched_operands.rs`, a `u32` delta on a `u16` slot;
* `atomic_intrinsics_extrema_signedness.rs`, signed max on `u8`.

`check_atomic_relaxed_targets.py` checks the size limits. It verifies the
read-only Relaxed loads of `atomic_relaxed_target.rs` one at a time for other
targets: i686 accepts `u32` and `usize` and requires byte permission `1` for
`u64`; riscv64gc accepts `u64` and a thin raw pointer; Apple aarch64 accepts
`u64`; and ARM64EC requires byte permission `1` for `u32`. It needs those
targets' standard libraries, so it is not in `testsuite.mysh`; the
`build_ubuntu` job installs them and runs it after the build.
