# Verification of `core::slice::sort::shared::smallsort` with VeriFast (Challenge 8)

With the [caveats and trust base](#caveats) documented below, this proof verifies **normal-return soundness (absence of undefined behavior)** and **partial functional sorting correctness** (`sorted_by` and multiset permutation `is_perm` for any strict weak ordering on normal return) for `library/core/src/slice/sort/shared/smallsort.rs` (**Verify Rust Std Lib — Challenge 8, Issue #56**).

## Verified scope

- **Verified:** All 7 Challenge 8 public/crate-visible targets — including both the specialized and `default` `min_specialization` trait implementations — and all internal helpers and drop guards in `smallsort.rs`. Concretely, all 29 function bodies in the module are verified across `verified/` and `verified-defaults/`:
  - 6 specialized trait impl methods (`verified/`) and 6 `default` trait impl methods (`verified-defaults/`) across `StableSmallSortTypeImpl`, `UnstableSmallSortTypeImpl`, and `UnstableSmallSortFreezeTypeImpl`;
  - 16 free functions (`swap_if_less`, `insertion_sort_shift_left`, `sort4_stable`, `has_efficient_in_place_swap`, `panic_on_ord_violation`, `merge_up`, `merge_down`, `insert_tail`, `sort8_stable`, `sort9_optimal`, `sort13_optimal`, `bidirectional_merge`, `small_sort_fallback`, `small_sort_general_with_scratch`, `small_sort_general`, `small_sort_network`) and `CopyOnDrop::drop` (`verified/`; `small_sort_fallback` is also verified in `verified-defaults/`).
- **Excluded / out of scope:**
  - Unwind/panic paths (`-ignore_unwind_paths`);
  - Total termination (partial correctness allows aborts, panics, and safe divergence such as the ZST loop in `small_sort_network` for lengths `18..=32`);
  - Release-mode wrapping arithmetic (`overflow-checks=off`) on the two extreme overflow edge cases documented below (`len > usize::MAX - 16` for ZSTs and `size_of::<T>() > usize::MAX / 48`).

## Verified targets

### Challenge 8 targets (7 / 7)

| Target | Normal-return UB-freedom (arbitrary `T`, `FnMut`, ZST†) | Partial functional correctness (`sorted_by` + `is_perm` on return) | Where verified |
|---|---|---|---|
| `<T as StableSmallSortTypeImpl>::small_sort` (+ `small_sort_threshold`) | Verified (`safety_proof`)† | Verified (`T: FreezeMarker` and default `T`)† | `verified/` (specialized), `verified-defaults/` (default) |
| `<T as UnstableSmallSortTypeImpl>::small_sort` (+ `small_sort_threshold`) | Verified (`safety_proof`)† | Verified (`T: FreezeMarker` and default `T`)\*† | `verified/` (specialized), `verified-defaults/` (default) |
| `<T as UnstableSmallSortFreezeTypeImpl>::small_sort` (+ `small_sort_threshold`) | Verified (`safety_proof`)† | Verified (`T: FreezeMarker + CopyMarker` and default `T: FreezeMarker`)\*† | `verified/` (specialized), `verified-defaults/` (default) |
| `swap_if_less` | Verified | Verified (2-element conditional swap) | `verified/` |
| `insertion_sort_shift_left` | Verified (`safety_proof`) | Verified (arbitrary `offset`, arbitrary `T`, including interior-mutable types) | `verified/` |
| `sort4_stable` | Verified | Verified (4-element sorting network into disjoint `dst`) | `verified/` |
| `has_efficient_in_place_swap` | Verified | Verified (`result == (size_of::<T>() <= 8)`) | `verified/` |

\* *For ZST slices of length `18..=32`, the specialized `CopyMarker` path enters `small_sort_network` and diverges safely without UB (so the sorting postcondition holds vacuously on that non-terminating path; see [Stdlib edge cases](#stdlib-edge-cases-uncovered-during-verification)).*
† *All proofs are non-vacuous for every non-ZST `T` (`size_of::<T>() > 0`), and all non-`MaybeUninit<T>` functions (`insertion_sort_shift_left`, `swap_if_less`, `sort4_stable`, `small_sort_fallback`, `bidirectional_merge`, `small_sort_network`) are non-vacuous for ZSTs as well; on the `size_of::<T>() == 0` branch, functions taking or creating `&mut [MaybeUninit<T>]` (`StableSmallSortTypeImpl::small_sort`, `small_sort_general_with_scratch`, and the `small_sort_general` path) are affected by upstream VeriFast 26.10 issue [verifast#1045](https://github.com/verifast/verifast/issues/1045) (see [General VeriFast caveats](#general-verifast-caveats)).*

### Internal helpers & drivers (all verified in `verified/`)

- `panic_on_ord_violation`
- `CopyOnDrop::drop`
- `merge_up` and `merge_down`
- `insert_tail`
- `sort8_stable`
- `sort9_optimal` and `sort13_optimal`
- `bidirectional_merge`
- `small_sort_fallback` (also verified in `verified-defaults/`)
- `small_sort_general_with_scratch` (and inner loop helper `ssg_insert_rest__VeriFast_wrapper`)
- `small_sort_general`
- `small_sort_network`

## Directory layout & refinement chain

- `original/` — unmodified copy of `library/core/src/slice/sort/shared/smallsort.rs` plus a minimal `#![no_std]` crate harness (`lib.rs`).
- `with-directives/` — `original/` plus two `/*@~mut@*/` directives (`v_b_swap_tmp` in `swap_if_less` and `tmp` in `insert_tail`, following VeriFast's `vec` proof convention so ghost commands can take `&tmp`).
- `rewritten/` — `with-directives/` with the 2-line `insert_tail_drop.diff` rewrite in `insert_tail` (see [Proof-specific caveats](#proof-specific-caveats--soundness-arguments)).
- `verified/` — full VeriFast proof for all 6 specialized trait impl methods, 16 free functions, and `CopyOnDrop::drop`.
- `verified-defaults/` — VeriFast proof placing contracts directly on all 6 `default fn` trait impl methods (plus `small_sort_fallback`).
- `std_extra.rsspec` — 1 minimal `std::array` axiom (`array__to_Array_` with non-zero length / non-null / alignment guards) plus the abstract `std::array::IntoIter` type/model not yet shipped in VeriFast 26.10's built-in `std/lib.rsspec`.
- `non_vacuity_client.rs` — caller-side contract checks (18 checks: 1 lemma + 17 client functions, verified in `verify.sh` **without** `-allow_assume`) constructively proving `strict_weak_order` via `produce_lem_ptr_chunk` and invoking the verified targets in both `ord == none` (UB-freedom, safe callers with zero abstract predicates) and `ord == some(lt)` (sorting) modes, including ZST `()`.
- `../smallsort.rs-negative/` — negative mutation and tamper-resistance suite (2 positive controls + 6 UB mutants + 6 sorting mutants across `verified/` and `verified-defaults/` + 2 `refinement-checker` tamper tests, wired into `verifast-proofs/check-verifast-proofs-negative.sh`).
- `verify.sh` — runs VeriFast, `refinement-checker`, all consistency/trust-base/upstream `diff` checks, and all 18 `non_vacuity_client.rs` checks.
- `update.sh` — three-way merges upstream updates from `library/core/src/slice/sort/shared/smallsort.rs` into all derived copies.

**What a passing `verify.sh` proves across the refinement chain:**
1. `original/smallsort.rs` is byte-for-byte identical to `library/core/src/slice/sort/shared/smallsort.rs`.
2. `original/lib.rs` refines `with-directives/lib.rs` (checked by `refinement-checker --ignore-directives`).
3. The *only* difference between `with-directives/` and `rewritten/` is the pinned 2-line `insert_tail_drop.diff` in `insert_tail` (manual trust boundary; `with-directives/lib.rs == rewritten/lib.rs`).
4. `rewritten/lib.rs` refines both `verified/lib.rs` and `verified-defaults/lib.rs` (both checked by `refinement-checker`).
5. `verified/lib.rs` is identical to `verified-defaults/lib.rs`, and the shared specification definitions (`SHARED_SPEC_BEGIN..END`) plus all three cross-file callee contracts (`usize_checked_mul_48`, `small_sort_general`, `insertion_sort_shift_left`) are byte-for-byte identical between `verified/smallsort.rs` and `verified-defaults/smallsort.rs`.
6. The `dispatch_unstable_freeze_{threshold,small_sort}__VeriFast_wrapper` contracts are byte-for-byte identical to **both** independently verified `UnstableSmallSortFreezeTypeImpl` impls (`verified/` and `verified-defaults/`).
7. A mechanical trust-base audit enforces that no `assume_correct` or `assume(` appears anywhere outside the documented trusted sections (`TRUSTED_WRAPPERS`, `TRUSTED_FREEZE_DISPATCH`, the 3 diff-checked `CALLEE_SPEC` stubs in `verified-defaults/`, and `verified/lib.rs`), that `std_extra.rsspec` contains only 1 axiom (`array__to_Array_`), and that `non_vacuity_client.rs` contains zero assumes.
8. All 18 `non_vacuity_client.rs` checks pass under VeriFast **without** `-allow_assume`, confirming caller-side satisfiability of `strict_weak_order`, `comparator`, and all verified target contracts.

## Tour of the proof

### Core specification predicates

All sorting contracts share a small set of constructive definitions (kept identical across `verified/smallsort.rs` and `verified-defaults/smallsort.rs` via `SHARED_SPEC_BEGIN..END`):

```rust
/*@
lem_type swo_witness<t>(lt: fix(t, t, bool)) = lem(x: t, y: t, z: t);
    req true;
    ens !lt(x, x) &*&
        (!(lt(x, y) && lt(y, z)) || lt(x, z)) &*&
        (!(!lt(x, y) && !lt(y, x) && !lt(y, z) && !lt(z, y)) || (!lt(x, z) && !lt(z, x)));

pred strict_weak_order<t>(lt: fix(t, t, bool), w: *_) =
    is_swo_witness::<t>(w, lt);

fix sorted_by<t>(lt: fix(t, t, bool), xs: list<t>) -> bool {
    match xs {
        nil => true,
        cons(x, xs0) =>
            match xs0 {
                nil => true,
                cons(y, ys0) => !lt(y, x) && sorted_by(lt, xs0)
            }
    }
}

fix is_perm<t>(xs: list<t>, ys: list<t>) -> bool {
    match xs {
        nil => ys == nil,
        cons(x, xs0) =>
            match remove_one(x, ys) {
                none => false,
                some(ys0) => is_perm(xs0, ys0)
            }
    }
}

pred is_less_model<T, F>(f: F, lt: fix(T, T, bool));

pred comparator<T, F>(t: thread_id_t, is_less: *mut F, ord: option<fix(T, T, bool)>, swo_w: *_) =
    *is_less |-> ?f &*& <F>.own(t, f) &*&
    match ord {
        none => swo_w == 0 as *_,
        some(lt) => is_less_model::<T, F>(f, lt) &*& strict_weak_order::<T>(lt, swo_w)
    };
@*/
```

- **`strict_weak_order<t>(lt, w)`** encodes irreflexivity, transitivity, and transitivity of incomparability constructively via a single VeriFast `lem_type` witness `swo_witness`, without quantifier axioms. Preserving the pointer identity `w` lets callers construct `strict_weak_order` with `produce_lem_ptr_chunk` and cleanly exit its scope after the sort call returns.
- **`sorted_by` and `is_perm`** are pure recursive fixpoints: `sorted_by(lt, xs)` asserts `!lt(y, x)` for every adjacent pair `(x, y)`, and `is_perm(xs, ys)` checks multiset equality by removing elements one at a time (`remove_one`).
- **`is_less_model<T, F>(f, lt)`** is intentionally an **abstract predicate** with no body: it represents the assumption that calling comparator `f: F` on `(&a, &b)` returns `lt(a, b)` without mutating `T` values. The trusted comparator wrappers (`call_is_less`, `call_is_less_freeze`) link this predicate to the runtime call `is_less(a, b)`. Accordingly, the functional sorting guarantee holds for any comparator `F` whose caller can supply `is_less_model(f, lt)` for a strict weak order `lt`.

### Worked example: `insertion_sort_shift_left`

Every safe sorting entry point uses the same dual-mode pattern via `comparator`:

```rust
pub fn insertion_sort_shift_left<T, F: FnMut(&T, &T) -> bool>(
    v: &mut [T],
    offset: usize,
    is_less: &mut F,
)
/*@
req
    thread_token(?t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs &*&
    foreach(vs, own::<T>(t)) &*&
    comparator::<T, F>(t, is_less, ?ord, ?swo_w) &*&
    match ord {
        none => true,
        some(lt) => offset == 0 || offset > v.len() || sorted_by(lt, take(offset, vs)) == true
    };
@*/
/*@
ens
    thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<T>(t)) &*&
    length(vs1) == v.len() &*&
    comparator::<T, F>(t, is_less, ord, swo_w) &*&
    match ord {
        none => true,
        some(lt) =>
            sorted_by(lt, vs1) == true &*&
            is_perm(vs1, vs) == true
    };
@*/
/*@
safety_proof {
    close comparator::<T, F>(_t, is_less, none, 0 as *_);
    call();
    open comparator::<T, F>(_t, is_less, none, 0 as *_);
}
@*/
```

- **Mode 1 (`ord == none`) — normal-return soundness / UB-freedom:**
  VeriFast checks every safe function against its generated RustBelt semantic well-typedness contract via `safety_proof`. Closing `comparator(..., none, 0 as *_)` requires **only** `*is_less |-> ?f &*& <F>.own(_t, f)` — no `is_less_model`, no `strict_weak_order`, and no sorted-prefix assumption. In this mode `is_less` may be stateful, non-transitive, interior-mutating (e.g., `T = Cell<i32>`), or return arbitrary booleans; the proof still guarantees memory safety, aliasing safety, and valid `<T>.own` ownership of every element on normal return.
- **Mode 2 (`ord == some(lt)`) — partial functional sorting correctness:**
  When the caller supplies `is_less_model(f, lt)` and `strict_weak_order(lt, swo_w)` (plus `sorted_by(lt, take(offset, vs))` when `1 <= offset <= v.len()`), the same proof establishes `sorted_by(lt, vs1) == true` and `is_perm(vs1, vs) == true` on normal return for arbitrary slice lengths (`v.len()` is completely unbounded).
- **Partial correctness:** All contracts establish **partial correctness** (safety and postconditions on normal return). Early aborts (`intrinsics::abort_immediate`, e.g., out-of-range `offset` or insufficient scratch buffer), panics (`panic_on_ord_violation`, comparator panics, or checked-arithmetic overflow panics under `overflow-checks=on`), and safe non-termination (see the ZST finding in `small_sort_network` below) are permitted outcomes without UB.
- **Freeze vs. non-Freeze types:**
  `insertion_sort_shift_left`, `small_sort_fallback`, and the default `StableSmallSortTypeImpl` / `UnstableSmallSortTypeImpl` impls are verified for arbitrary `T` (including interior-mutable types like `Cell<T>`). `FreezeMarker`-bounded functions (`sort8_stable`, `bidirectional_merge`, `small_sort_general*`, `small_sort_network`, and specialized trait impls) rely on `T: core::marker::Freeze` (witnessed by `freeze_marker_witness__VeriFast_wrapper`) for read-only inline bytes across comparator calls.

## Stdlib edge cases uncovered during verification

1. **`small_sort_network` infinite loop on ZST slices with `18 <= len <= 32`:**
   The loop termination check `if region.as_ptr() != v_base { break; }` compares raw pointers after `v_base.add(len_div_2)`. When `size_of::<T>() == 0`, `v_base.add(len_div_2) == v_base`, so the loop diverges safely (no UB). Top-level `slice::sort_unstable` guards against this via `if T::IS_ZST { return; }`; VeriFast proves partial correctness and UB-freedom unconditionally.
2. **Arithmetic overflow under `overflow-checks=off` (release std builds):**
   - In `small_sort_general_with_scratch`, `scratch.len() < len + 16` (and `scratch_base.add(len + 8)`) can overflow `usize` only for ZST slices with `len > usize::MAX - 16`. For every non-ZST `T`, slice validity guarantees `len * size_of::<T>() <= isize::MAX`, so `len <= isize::MAX <= usize::MAX - 16` and `len + 16` never overflows regardless of `overflow-checks`.
   - In `UnstableSmallSortFreezeTypeImpl`, `size_of::<T>() * 48` can overflow `usize` for types with `size_of::<T>() > usize::MAX / 48`. Under `overflow-checks=off`, if `(size_of::<T>() * 48) % 2^64 <= 4096`, `small_sort_threshold()` wraps and returns `32`, while `small_sort()` enters `small_sort_general` where instantiating `[T; 48]` fails at monomorphization (`> isize::MAX`).

## Caveats

### General VeriFast caveats

First of all, this proof was performed with the following VeriFast command-line flags (aliasing and overflow checks remain **enabled**):
- `-skip_specless_fns`: VeriFast ignores functions that do not have a `req` or `ens` clause (used here to split specialized vs. default trait impls across `verified/` and `verified-defaults/` and to skip body-less trait method declarations).
- `-ignore_unwind_paths`: This proof ignores code that is reachable only when unwinding (sound for `-C panic=abort`; `CopyOnDrop::drop` itself is verified independently).
- `-allow_assume`: This proof uses `assume` ghost statements and `assume_correct` clauses (enumerated in full in the [trust base table](#complete-trust-base) below). These must be carefully audited.

Secondly, since VeriFast uses the `rustc` frontend, which assumes a particular target architecture and particular [configuration options](https://doc.rust-lang.org/reference/conditional-compilation.html#set-configuration-options) (such as [`debug_assertions`](https://doc.rust-lang.org/reference/conditional-compilation.html#debug_assertions) and `overflow-checks`), VeriFast's results are **not** architecture- or configuration-independent: they hold only for the used Rust toolchain's target architecture and configuration options. When VeriFast reports "0 errors found", it reports the targeted architecture as well (e.g. `0 errors found (3034 statements verified) (target: x86_64-unknown-linux-gnu (LP64))`).

Thirdly, VeriFast has a number of [known unsoundnesses](https://github.com/verifast/verifast/issues?q=is%3Aissue+is%3Aopen+label%3Aunsoundness) (reasons why VeriFast might in some cases incorrectly accept a program), including the following:
- VeriFast does not yet fully verify compliance with Rust's [pointer aliasing rules](https://doc.rust-lang.org/reference/behavior-considered-undefined.html).
- VeriFast does not yet properly verify compliance of custom type interpretations with Rust's [variance](https://doc.rust-lang.org/reference/subtyping.html#variance) rules.
- **Zero-sized `MaybeUninit<T>` vacuity ([verifast/verifast#1045](https://github.com/verifast/verifast/issues/1045)):** VeriFast 26.10 emits a C-style `0 < size_of::<S>()` axiom for struct types including `MaybeUninit<T>`. Together with `size_of::<MaybeUninit<T>>() == size_of::<T>()`, paths that mention `size_of::<MaybeUninit<T>>()` become vacuous on the `size_of::<T>() == 0` branch. In this proof, all functions are non-vacuous for all non-ZST `T` (`size_of::<T>() > 0`), and `insertion_sort_shift_left`, `swap_if_less`, `sort4_stable`, `small_sort_fallback`, `bidirectional_merge`, and `small_sort_network` are non-vacuous for ZSTs as well; only `small_sort_general_with_scratch`, `StableSmallSortTypeImpl::small_sort`, and `small_sort_general` (once `&mut [MaybeUninit<T>]` is constructed) are affected on the ZST branch (upstream `core::slice::sort` returns early for ZSTs before entering `smallsort`).
- **`/*@~mut@*/` annotations ([verifast/verifast#837](https://github.com/verifast/verifast/issues/837)):** VeriFast does not yet verify that `/*@~mut@*/` on non-`mut` locals is applied only when sound (`with-directives/smallsort.rs` uses two `/*@~mut@*/` directives: `v_b_swap_tmp` in `swap_if_less` and `tmp` in `insert_tail`, neither of which is mutated through `&mut`).

Fourthly, unlike foundational tools such as [RefinedRust](https://plv.mpi-sws.org/refinedrust/), VeriFast has not itself been verified, so there are undoubtedly also unknown unsoundnesses. Such unsoundnesses might exist in VeriFast's [symbolic execution engine](https://github.com/model-checking/verify-rust-std/issues/213#issuecomment-2531006855) [itself](https://github.com/model-checking/verify-rust-std/issues/213#issuecomment-2534922580), in its [prelude](https://github.com/verifast/verifast/tree/master/bin/rust), or in the [specifications](https://github.com/verifast/verifast/blob/master/bin/rust/std/lib.rsspec) it uses for Rust standard library functions.

### Proof-specific caveats & soundness arguments

1. **Checked-arithmetic assumption (`overflow-checks=on`):** `usize_checked_add_16__VeriFast_wrapper` and `usize_checked_mul_48__VeriFast_wrapper` assume checked arithmetic (`overflow-checks=on`), where overflow panics (ignored under `-ignore_unwind_paths`). Standard library release builds ship with `overflow-checks=off`, where those two extreme ZST / huge-`T` cases wrap instead of panicking (see the edge-case notes above; non-ZST `len + 16` never overflows under either mode).
2. **Comparator call wrappers (`call_is_less` and `call_is_less_freeze`):**
   - `call_is_less__VeriFast_wrapper`: In `ord == none` mode, its specification matches VeriFast's built-in `std::ops::FnMut::call_mut` contract (`std/lib.rsspec`). It must be `assume_correct` because VeriFast 26.10 does not normalize the associated type `<F as FnOnce<(&T, &T)>>::Output` to `bool` (`Type mismatch` error on `is_less(a, b)`). In `ord == some(lt)` mode, it additionally links the abstract `is_less_model(f, lt)` predicate to `result == lt(va, vb)`.
   - `call_is_less_freeze__VeriFast_wrapper` — **why this is sound (including shallow `Freeze`):**
     Used only in `merge_up` and `merge_down`, which are called exclusively from `bidirectional_merge<T: FreezeMarker>`. At every call site in `bidirectional_merge`, `left_src` (`0..len_div_2`) and `right_src` (`len_div_2..len`) point to two disjoint initialized slots of `v` whose values `va, vb` we own (`<T>.own(t, va)` and `<T>.own(t, vb)`), and no other live `&mut` references to those slots exist. Because `FreezeMarker` is implemented only for `T: core::marker::Freeze`, `T` contains **no `UnsafeCell` directly in its inline bytes**. Therefore, temporarily sharing `a: &T` and `b: &T` across a safe `is_less(a, b)` call cannot modify the inline bit representations `va` and `vb`. Even for shallow-`Freeze` types like `Box<Cell<i32>>` — where `is_less` may mutate the heap `Cell` behind the pointer — the inline `Box` pointer bytes remain identical (`va`, `vb` unchanged), and ending the short shared borrow immediately upon return restores full ownership `<T>.own(t, va)` and `<T>.own(t, vb)` of the (possibly heap-mutated) values. Finally, `bidirectional_merge` checks `left == left_rev + 1 && right == right_rev + 1` before returning (calling `panic_on_ord_violation()` otherwise), guaranteeing that every element from `v` is moved into `dst` exactly once.
3. **Tree Borrows provenance read in `insert_tail` (`copy_from_shared_origin__VeriFast_wrapper`) — why this is sound:**
   All lifetime and borrow-ending steps in `insert_tail` (`end_lifetime(k_tmp)`, `borrow_end`, `open_full_borrow_content`) are formally proven by VeriFast. The wrapper only bridges the remaining aliasing-provenance step: before the loop, `gap_guard.src` is initialized as `&*tmp as *const T` (`ref_origin(gap_guard.src) == ref_origin(&tmp)`), creating a `Frozen` / shared-reference tag derived from `tmp`. During the loop, `tmp` is never written through `&mut tmp` or any unique tag — it is only passed as `&tmp` to `is_less` (sibling shared-reference / `UnsafeCell` accesses). Under Tree Borrows, sibling shared reads and `UnsafeCell` interior mutations never disable `gap_guard.src`'s read tag, and `points_to_::<T>(dst, _)` separates `dst` from `origin`, so `ptr::copy_nonoverlapping(gap_guard.src, gap_guard.dst, 1)` after the loop is valid and non-overlapping. VeriFast's `init_ref_share` simply does not return a `ref_end_token` to re-derive `*(gap_guard.src) |-> v` from `*(&tmp) |-> v`.
4. **Unchecked 2-line rewrite in `insert_tail` (`insert_tail_drop.diff`):**
   `rewritten/smallsort.rs` replaces the implicit normal-exit drop of `gap_guard` at the end of `insert_tail`'s `unsafe` block with:
   ```rust
   ptr::copy_nonoverlapping(gap_guard.src, gap_guard.dst, gap_guard.len);
   mem::forget(gap_guard);
   ```
   This is not checked by `refinement-checker` (only pinned via `insert_tail_drop.diff`). It is necessary because VeriFast lowers every implicit scope-exit drop to `std::ptr::drop_in_place`, whose specification (`ens thread_token(t) &*& *to_drop |-> _`) erases the concrete `CopyOnDrop::drop` side effect that `insert_tail`'s normal-exit postcondition depends on. Semantically, the rewrite executes the exact body of `CopyOnDrop::drop` on normal exit while leaving `gap_guard` live for unwinds inside the loop.
5. **Specialization & trait dispatch (`verified-defaults/` and `dispatch_unstable_freeze_*`):**
   - VeriFast 26.10 maps overlapping `min_specialization` `impl` blocks for the same trait to the same symbol name, and does not yet support explicit contracts on safe trait required methods (`An explicit spec on a safe trait required function is not yet supported`).
   - Specialized trait impls are verified in `verified/smallsort.rs`; all 6 `default fn` impl methods are verified directly in `verified-defaults/smallsort.rs` (with `-skip_specless_fns` skipping only the already-verified specialized impls and helper bodies whose contracts are mechanically diff-checked against `verified/smallsort.rs`).
   - Inside `impl<T: FreezeMarker> UnstableSmallSortTypeImpl for T`, `dispatch_unstable_freeze_threshold__VeriFast_wrapper` and `dispatch_unstable_freeze_small_sort__VeriFast_wrapper` bridge the trait call `<T as UnstableSmallSortFreezeTypeImpl>::*` using the common contract proven for **both** exhaustive impls of `UnstableSmallSortFreezeTypeImpl` (default in `verified-defaults/`, specialized in `verified/`); `verify.sh` mechanically diffs both wrapper contracts against both verified impls.

### Complete trust base

| Kind | Count | Items |
|---|---|---|
| `assume_correct` fns in `verified/smallsort.rs` | 23 | `select_unpredictable_ptr_{mut,const}`, `call_is_less`, `call_is_less_freeze`, `ptr_const_wrapping_sub`, `copy_from_shared_origin`, `forget_copy_on_drop`, `slice_as_{mut_,}ptr`, `intrinsics_assume`, `freeze_marker_witness`, `ptr_const_wrapping_add_one`, `usize_is_multiple_of_2`, `usize_checked_add_16`, `usize_checked_mul_48`, `array2_into_iter_0`, `array2_iter_next`, `mu_uninit_{48,32}`, `mu_as_mut_ptr_{48,32}`, `dispatch_unstable_freeze_{threshold,small_sort}` |
| `assume_correct` fns in `verified/lib.rs` (shared with `verified-defaults/lib.rs`) | 2 | `intrinsics::abort_immediate`, `slice::from_raw_parts` shim |
| `assume_correct` cross-file callee stubs in `verified-defaults/smallsort.rs` | 3 | `usize_checked_mul_48`, `small_sort_general`, `insertion_sort_shift_left` (all mechanically diff-checked against `verified/smallsort.rs` in `verify.sh`; the latter two are verified without `assume_correct` in `verified/smallsort.rs`) |
| Lemmas proven with `assume(false)` | 1 | `MaybeUninit_own_intro` (RustBelt bridge for `std/lib.rsspec`'s opaque `struct MaybeUninit<T>`) |
| Body-less axioms in `std_extra.rsspec` | 1 | `array__to_Array_` (guarded by `0 < N`, non-null, and alignment) |
| Abstract predicates | 2 | `is_freeze<T>`, `is_less_model<T, F>` |
| Unchecked source rewrite | 1 | `insert_tail_drop.diff` (2 lines in `insert_tail`) |
| VeriFast flags | — | `-skip_specless_fns`, `-ignore_unwind_paths`, `-allow_assume` (aliasing and overflow checks remain **enabled**) |

## Running locally

From the `verify-rust-std` repository root (with VeriFast 26.10 on `PATH` or auto-fetched by `setup-verifast-home`):

```bash
cd verifast-proofs/core/slice/sort/shared/smallsort.rs
PATH="$PWD/../../../../..:$PATH" bash verify.sh

# Optional: run the negative mutation and refinement-tamper suite (~17s)
cd ../smallsort.rs-negative
PATH="$PWD/../../../../..:$PATH" bash verify.sh
```
