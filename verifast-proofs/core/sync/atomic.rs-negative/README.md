# Challenge 7: negative tests

Each file in `mutants/` is a patch to `../atomic.rs/verified/` that breaks the proof or the code. `verify.sh` checks that every one
of them is refused, with debug assertions on and with them off:

- First, the proof without mutants has to pass, with the same VeriFast, the same refinement checker and the same options. Otherwise a
  mutant could fail for a reason of its own.
- A mutant marked `Refused-by: verifast` has to be refused by VeriFast **while it verifies the function named in its header**. A parse
  or type error, or an error in another function, counts as a failure of the test.
- A mutant marked `Refused-by: refinement-checker` has to be refused by the refinement checker. These change what the code does but
  keep it safe, so VeriFast accepts them. Only the comparison with `original/` catches them.

The options are those of `../atomic.rs/verify.sh`: paths after a panic included (no `-ignore_unwind_paths`). Like that script, this
needs the changed VeriFast that `../atomic.rs/README.md` names, so it is run by `.github/workflows/verifast-challenge-7.yml` and is
not called from `check-verifast-proofs-negative.sh`. With release 26.10, every mutant would fail, but for the wrong reason.

## The mutants

**`P-*` (18): a false postcondition.** The postcondition of the function also says `1 == 2`. A proof that still passed would prove
nothing. One for each function with a contract: the three `from_ptr` bodies (the one for the integer types is a macro, verified for
12 types; the first of them, `AtomicI8`, is the one refused) and the 15 helpers `atomic_store` to `atomic_umin`.

**`U-*` (4): a false postcondition after a panic.** The same, in `on_unwind_ens`, for the four helpers that may panic
(`atomic_store`, `atomic_load`, `atomic_compare_exchange`, `atomic_compare_exchange_weak`). A proof that still passed would not reach
the paths after a panic. The other functions say `on_unwind_ens false`, which `1 == 2 &*& false` would not change.

**`M-*` (10): a mutated body.**
- `M-add-panics`: atomic_add panics for SeqCst, where its contract says that it never panics. Refused by VeriFast.
- `M-add-weaker-ordering`: atomic_add does a Relaxed add when asked for SeqCst: safe, but not the original. Refused by the refinement checker.
- `M-bool-from-ptr-next`: AtomicBool::from_ptr makes a reference to the byte after the one it was given. Refused by VeriFast.
- `M-cxchg-release-failure`: atomic_compare_exchange returns for a Release failure ordering, where its contract says that it panics. Refused by VeriFast.
- `M-cxchg-weak-release-failure`: atomic_compare_exchange_weak returns for a Release failure ordering, where its contract says that it panics. Refused by VeriFast.
- `M-int-from-ptr-next`: The integer from_ptr makes a reference to the integer after the one it was given. Refused by VeriFast.
- `M-load-relaxed-panics`: atomic_load panics for Relaxed, where its contract says that it returns. Refused by VeriFast.
- `M-ptr-from-ptr-next`: AtomicPtr::from_ptr makes a reference to the pointer after the one it was given. Refused by VeriFast.
- `M-store-acquire-no-panic`: atomic_store returns for Acquire, where its contract says that it panics. Refused by VeriFast.
- `M-sub-adds`: atomic_sub adds: safe, but not the original. Refused by the refinement checker.

**`K-*` (4): `atomic_and`, `atomic_or` or `atomic_xor` asks for less than the intrinsic needs.** These three accept a slot with
any invariant if the caller proves that the operation keeps it (for an `AtomicBool`: the byte stays 0 or 1).
- `K-and-no-keeps`, `K-or-no-keeps`, `K-xor-no-keeps`: the helper no longer asks for that proof. Refused by VeriFast.
- `K-xor-asks-and-rule`: `atomic_xor` asks for the proof about AND. Refused by VeriFast.

**`C-*` (4): a wrong caller**, added to the end of the file, refused while VeriFast verifies it.
- `C-or-two`: ORs 2 into a bool's byte. `C-xor-with-and-rule`: proves that AND keeps the bit, then calls XOR.
  `C-and-no-proof`: calls AND on a bool's byte with no proof. `C-add-on-bit`: uses `atomic_add`, which was not widened, on a bool's byte.

**`V-*` (3): `false` after a call** of `atomic_and`, `atomic_or` or `atomic_xor` on a bool's byte, with the proof that the bit is
kept. A proof that still passed would show that the wider contracts can prove anything.

**`N-*` (6): the wider `from_ptr` and the I/O memory of `atomic_load` and `atomic_store` ask for less than they need.**
- `N-store-io-any-volatile`, `N-load-io-any-volatile`: the helper lets I/O memory be used without asking that `VOLATILE` is true
  (a non-volatile access to I/O memory). Refused by VeriFast.
- `N-int-from-ptr-no-marker`: the integer `from_ptr` without `//~atomic_place_ref`, so the reference needs memory that the
  `shared_slot` form doesn't have. Refused by VeriFast.
- `N-shared-slot-no-valid-address`, `N-shared-slot-other-size`, `N-shared-slot-no-origin`: the `shared_slot` form without a valid
  address for the `Atomic<T>`, without `size_of::<Atomic<T>>() == size_of::<T>()`, or without `ptr` being its own origin. Refused by
  VeriFast.

49 mutants, so 98 cases (debug assertions on and off).

Each patch was made from `../atomic.rs/verified/` by changing one line (or adding a caller) and running `diff -u`; its header says
what it breaks.
The whole run takes a few seconds.
