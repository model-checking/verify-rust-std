# Trusted Atomic & Concurrency Model for `alloc::sync::Arc` / `Weak` (Challenge 27)

This directory (`verifast-proofs/alloc/rcs/arc.rs/atomic_model/`) provides a sound concurrent separation-logic specification for `core::sync::atomic` operations used by `library/alloc/src/rcs/arc.rs` together with a complete, mechanically verified 6-state protocol for `ArcInner<T>` (`arc_weak_test.rs`, **1,170 statements verified, 0 errors** in VeriFast 26.10).

---

## 1. Why a Custom `-extern_spec` Is Required in VeriFast 26.10

VeriFast 26.10's built-in `bin/rust/std/lib.rsspec` (L1814–1917):
- Only declares `Ordering::{Relaxed, SeqCst}` (missing `Acquire`, `Release`, `AcqRel`).
- Hardcodes `Ordering::SeqCst` (`Relaxed => false`) on `AtomicUsize::{load, fetch_add, fetch_sub, compare_exchange}`.
- Omits `atomic::fence`, `AtomicUsize::{store, compare_exchange_weak, try_update}`, and `core::hint::spin_loop`.

Rather than modifying the VeriFast toolchain or altering `library/alloc/src/rcs/arc.rs`, we attach trusted specifications via VeriFast's official `-extern_spec` mechanism on tiny zero-cost re-export crates:
- **`arc_atomic.rs` + `arc_atomic.rsspec`**: re-exports `core::sync::atomic::{Atomic, AtomicUsize, Ordering, fence}` and `core::hint::spin_loop`. Compatible with `std::alloc::Allocator` and all non-CAS functions in `arc.rs`.
- **`arc_atomic_cas.rs` + `arc_atomic_cas.rsspec`**: additionally re-exports `core::result::Result` to specify `compare_exchange`, `compare_exchange_weak`, and `try_update`.

> **VeriFast 26.10 Limitations Documented for Integration:**
> 1. **`-extern_spec` isolation from `std/lib.rsspec`:** VeriFast 26.10 typechecks `-extern_spec` files against `prelude.rsspec` only, so an `.rsspec` file cannot name `std::result::Result`. Re-exporting `Result` in `arc_atomic_cas` enables `compare_exchange` / `compare_exchange_weak` / `try_update`, but clashes with `std::alloc::Allocator::allocate` if both are verified in the same pass. In `verify.sh`, all non-CAS functions verify in one pass under `arc_atomic`, and the 5 CAS functions (`try_unwrap`, `downgrade`, `make_mut`, `is_unique`/`get_mut`, `Weak::upgrade`) verify under `arc_atomic_cas` via `-focus <file>:<line> -allow_dead_code`.
> 2. **`try_update(..., checked_increment)` (`Weak::upgrade` L3460):** VeriFast 26.10's MIR translator aborts on `fn`-item operands (`Todo: Functions as operand in rvalues are not supported yet`). Passing a closure `|n| checked_increment(n)` avoids the crash, or expanding `try_update` to its standard `load(Relaxed)` + `compare_exchange_weak(Acquire, Relaxed)` CAS loop (as done in `arc_weak_test.rs`) verifies every step directly without any trusted `try_update` axiom.
> 3. **Reference creation (`-ignore_ref_creation`):** Like VeriFast's own `tests/rust/safe_abstraction/arc.rs`, verifying shared references to `AtomicUsize` fields inside an `atomic_space` requires `-ignore_ref_creation`, and VeriFast's boilerplate `*_own_mono` / `init_ref_*` lemmas use `assume(false)`.

---

## 2. Concurrent Separation-Logic Protocol for `ArcInner<T>`

Every heap-allocated `ArcInner<T>` (aligned to at least 2 bytes, guaranteeing `ptr as usize != usize::MAX`) is governed by an Iris-style atomic invariant `Arc_inv<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)` inside `atomic_space(Marc, ...)`.

### Fixed Ghost State
| Ghost Cell / Counter | Role |
|---|---|
| `inv_gid: arc_mode` | Current protocol phase (6 states below); split `[1/2]` in `Arc_inv` and `[1/2]` in the unique `Arc` when exclusive. |
| `sgid` (`counting(dlft_pred, sgid, s_cnt, dk_opt)`) | Strong-reference tickets anchored at a **single fixed** `sgid`. Holds `some(dk)` + `lifetime_token(dk)` in `ModeShared(dk)`, and `none` otherwise. |
| `wgid` (`counting(weak_pred, wgid, w_cnt, dealloced)`) | Explicit `Weak` tickets (`w_cnt >= 0`). Holding any explicit `Weak` ticket mechanically proves `dealloced == false` and `w_cnt >= 1`, which rules out `ModeExclusive`, `ModeDealloced`, and the `usize::MAX` weak lock (`locked == true`). |
| `lock_gid: weak_lock_state` (`LockFree \| LockExcl \| LockShared(lf)`) | Models the `usize::MAX` weak-count lock in `Arc::is_unique`. In `LockShared(lf)`, the locking thread deposits `[lf]ghost_cell(sgid, some(dk))` into `Arc_inv`, which mechanically proves that `Arc::drop` cannot drop `strong` to `0` while the lock is held. |
| `imp_gid: i32` (`0 \| 1 \| 2`) | Tracks the single implicit weak reference held collectively by strong references (`0`), materialized when `strong: 1 -> 0` (`1`, split `[1/2]` in `Arc_inv` and `[1/2]` in the dropping thread), and dropped after `drop_in_place`/`ptr::read` returns `(*ptr).data \|-> _` (`2`). |

### The 6-State Machine (`arc_mode`)
1. **`ModeShared(dk)`**: `strong == s_cnt >= 1`, `weak == usize::MAX` (if locked, forcing `w_cnt == 0`) or `w_cnt + 1 < usize::MAX`. `Arc_inv` owns `borrow_end_token(dk, <T>.full_borrow_content)` and `[_]<T>.share(dk, default_tid, &data)`.
2. **`ModeExclusive`**: `strong == 1`, `weak == 1`, `s_cnt == 0`, `w_cnt == 0`, `lock_gid == LockFree`. The sole `Arc` owns `[1/2]ghost_cell(inv_gid, ModeExclusive)` and `<T>.full_borrow_content(default_tid, &data)` directly. Entered by `Arc::new` and by `Arc::get_mut` (allowing empty-mask `full_borrow_convert_strong` restoration when `&mut T` ends!); transitions back to `ModeShared(dk')` with a fresh lifetime `dk'` in `Arc_share_full`.
3. **`ModeExclusiveLocked`**: Transient state inside `Arc::is_unique` between `weak.compare_exchange(1, usize::MAX, Acquire, Relaxed)` and `weak.store(1, Release)` when unique.
4. **`ModeDataOut`**: `strong == 0`, `weak == w_cnt + 1`, `lock_gid == LockFree`, `imp_gid == 1` (`[1/2]` in `Arc_inv`, `[1/2]` in the winning thread). Also re-usable for:
   - **`Arc::new_cyclic_in`**: initializes `ArcInner` in `ModeDataOut` (`strong == 0`, `weak == 1`, `[1/2]ghost_cell(imp_gid, 1)` held by the constructor), constructs `T` while `&Weak` can observe `strong == 0`, writes `data`, and publishes `ModeDataOut -> ModeShared(dk)` via `strong.fetch_add(1, Release)`.
   - **`Arc::make_mut`**: transitions `ModeShared -> ModeDataOut` via `strong.compare_exchange(1, 0, Acquire, Relaxed)`, then either transitions back `ModeDataOut -> ModeShared(dk')` via `strong.store(1, Release)` (if `weak == 1`) or drops the implicit weak after moving `data` out.
5. **`ModeDataDropped`**: `strong == 0`, `weak == w_cnt >= 1`, `imp_gid == 2`. The implicit weak reference has finished and deposited `(*ptr).data |-> _` back into `Arc_inv` so the last explicit `Weak::drop` can call `dealloc`.
6. **`ModeDealloced`**: `strong == 0`, `weak == 0`, `dealloced == true`. All physical resources (`strong`, `weak`, `data`, padding, `alloc_block`) have been extracted and deallocated exactly once.

### Data-Race & UB Absence Guarantees
- **No data races:** All concurrent accesses to `strong` and `weak` occur via `AtomicUsize` inside `Arc_inv`. All reads of `data` occur under `[_]<T>.share(dk, ...)` while `dk` is alive (`strong >= 1`). Any mutation (`get_mut`), move (`try_unwrap`), or destruction (`drop_in_place`) of `data` occurs only after `dk` has ended (all strong tickets destroyed -> `s_cnt == 0`) and `Acquire` synchronization has completed.
- **No dangling/misaligned access:** Every non-dangling `Arc`/`Weak` proves `dealloced == false` via its counting ticket before accessing `ArcInner`. `Weak::new()` uses the `usize::MAX` sentinel and is explicitly guarded by `is_dangling(ptr)` before every dereference.
- **No double-drop / double-free / mutating immutable bytes / invalid values:** Enforced linearly by `<T>.full_borrow_content`, `imp_gid`, `alloc_block`, and RustBelt's `own`/`share` type invariants.

---

## 3. Soundness Assumptions in the Trusted Atomic Specification

### 3.1 Ordering Validity & Release-Acquire-Fence Enforcement (Mechanically Checked)
Our specs (`arc_atomic.rsspec`, `arc_atomic_cas.rsspec`) contain **zero inconsistent axioms** (no global refcount-wrap axiom) and strictly enforce:
- **Rust ordering preconditions:**
  - `load`: forbids `Release`/`AcqRel` (`valid_load_order(order) == true`).
  - `store`: forbids `Acquire`/`AcqRel` (`valid_store_order(order) == true`) and requires `has_release(order) == true`.
  - `fetch_sub`: requires `has_release(order) == true` (rejecting `fetch_sub(1, Relaxed)`).
  - `fetch_add`: split by ordering:
    - `has_release(order) == true`: uses `AtomicUsize_fetch_add_ghop(self, val, pre, post_imm, post_acq)` (may publish/release physical ownership into an invariant, e.g. `Arc::new_cyclic_in`; `post_acq` is locked in `pending_acquire` unless `has_acquire(order)`).
    - `order == Ordering::Relaxed`: requires `val > 0` and uses `AtomicUsize_fetch_add_relaxed_ghop(self, val, frame, ghost_post)`, which **preserves `frame()` identically** (cannot consume/release physical ownership into an invariant; restricted to ghost ticket minting as in `Arc::clone` / `Weak::clone`).
  - `compare_exchange` / `compare_exchange_weak` / `try_update`: forbid `Release`/`AcqRel` on failure (`valid_load_order(failure) == true`).
  - `fence`: forbids `Relaxed` (`valid_fence_order(order) == true`).
- **Acquire-fence enforcement via `pending_acquire(P)` on BOTH success and failure paths:**
  - `load(Relaxed)`: preserves `frame()` identically, exposes pure boolean facts `pure_post(result) == true` about the loaded atomic word itself (e.g. `cnt >= 1` for upstream `Arc::weak_count`'s `if cnt == usize::MAX { 0 } else { cnt - 1 }`), and locks any newly extracted heap resources inside `pending_acquire(app_usize(post_acq, result))`.
  - `fetch_sub(Release)`: locks its postcondition in `pending_acquire(...)` until `atomic::fence(Acquire)` executes.
  - `compare_exchange` / `compare_exchange_weak` / `try_update`:
    - On `Ok(v)`: locks `post_ok(v)` in `pending_acquire(...)` unless `has_acquire(success)`.
    - On `Err(v)`: preserves `pre()` identically and locks `post_err_acq(v)` in `pending_acquire(...)` unless `has_acquire(failure)`.
- **Adversarial spurious failure:** `compare_exchange_weak` universally quantifies `spurious: bool` in `_op`, forcing `Arc::downgrade` and `Weak::upgrade` to retry cleanly even when `v0 == current`.

**Six negative soundness checks verified directly against our specs (all rejected by VeriFast):**
1. Removing `atomic::fence(Acquire)` in `Arc::drop` -> **rejected** (`No matching heap chunks: app_usize(Post, ...)()`).
2. Weakening `fetch_sub(1, Release)` to `Relaxed` in `Arc::drop` -> **rejected** (`Cannot prove has_release(Relaxed) <==> true`).
3. Weakening `strong.load(Acquire)` to `Relaxed` in `Arc::is_unique_and_take` -> **rejected** (`No matching heap chunks: is_AtomicUsize_load_relaxed_ghop(...)`).
4. Weakening `weak.store(1, Release)` to `Relaxed` in `Arc::is_unique_and_take` -> **rejected** (`Cannot prove has_release(Relaxed) <==> true`).
5. Smuggling a heap resource out of an invariant via CAS `Err` under `failure == Relaxed` without `fence(Acquire)` -> **rejected** (`No matching heap chunks: PostErrAcq(v)` — locked in `pending_acquire`).
6. Weakening `fetch_add(1, Release)` to `Relaxed` when publishing physical ownership into an invariant -> **rejected** (`No matching heap chunks: is_AtomicUsize_fetch_add_relaxed_ghop(...)`).

### 3.2 Justification Under C++20 / Rust Weak Memory (RustBelt Relaxed)
VeriFast's underlying `atomic_space` logic does not include Iris/GPS view modalities (`▽`/`△`), so our `.rsspec` encodes Release-Acquire-Fence discipline structurally via `pending_acquire` + ordering preconditions, complemented by two lightweight syntactic audit conditions checked on every atomic proof site:
1. **Non-Acquire acquisition rule:** non-Acquire operations (`store(Release)`, `fetch_add(Release)`'s `post_imm`, `fetch_add(Relaxed)`'s `ghost_post`, and non-Acquire CAS `Ok` paths) must not extract physical heap `|->` resources out of `Arc_inv` outside `pending_acquire`.
2. **Non-Release CAS publication rule:** `compare_exchange` / `compare_exchange_weak` / `try_update` with `!has_release(success)` do not enforce `has_release(success)` on `Ok(v)` in the `.rsspec`, so their `Ok` ghost updates must not publish (release) physical heap `|->` resources from `pre()` into `Arc_inv`.

Both rules hold trivially across `arc_weak_test.rs` and all 5 CAS sites in `library/alloc/src/rcs/arc.rs` (`downgrade`, `is_unique`, `try_unwrap`, `make_mut`, `Weak::upgrade`), which only perform ghost-ticket, weak-lock, or `ModeShared -> ModeDataOut` transitions on non-Release CAS `Ok` paths (never publishing physical heap ownership into `Arc_inv` without a `Release` `store`/`fetch_add`/`fetch_sub`).

Soundness of the `Arc`/`Weak` synchronization protocol under C++20/Rust weak memory follows the mechanized Coq/Iris proof of Rust's `Arc` in **RustBelt Relaxed** (Dang, Jourdan, Kaiser, Dreyer, *POPL 2020*, "RustBelt Meets Relaxed Memory", §6):
- **`Arc::clone` / `Weak::clone` (`fetch_add(1, Relaxed)`):** Caller already holds `&Arc`/`&Weak`, which has already synchronized-with `Arc::new`/`downgrade`; incrementing the counter adds no new non-atomic ownership transfer and forms part of the release sequence on `strong`/`weak`.
- **`Arc::drop` / `Arc::into_inner` (`fetch_sub(1, Release)` + `fence(Acquire)`):** Every prior non-last `Arc::drop` releases its accesses to `data` into the release sequence on `strong`. The last `Arc::drop` (observing `1 -> 0`) executes `fence(Acquire)`, synchronizing-with all prior `Release` decrements on `strong` before calling `drop_in_place` / `ptr::read`.
- **`Weak::drop` (`fetch_sub(1, Release)` + `fence(Acquire)`):** Same release-sequence argument on `weak` (including the implicit weak decrement after `drop_in_place`/`ptr::read`), ensuring all accesses to `ArcInner` happen-before `dealloc`.
- **`Arc::try_unwrap` (`compare_exchange(1, 0, Relaxed, Relaxed)` + `fence(Acquire)`):** Observing `strong == 1` on `Ok` and executing `fence(Acquire)` synchronizes-with all prior `Release` decrements of `strong` before `ptr::read(&data)`.
- **`Arc::is_unique` (`weak.compare_exchange(1, usize::MAX, Acquire, Relaxed)` -> `strong.load(Acquire)` -> `weak.store(1, Release)`):** `weak` CAS (`Acquire`) synchronizes with prior `Weak::drop` (`Release`); `strong.load(Acquire)` synchronizes with prior `Arc::drop` (`Release`); `weak.store(1, Release)` synchronizes with `Arc::downgrade`'s `weak.compare_exchange_weak(..., Acquire, Relaxed)`.
- **`Weak::upgrade` (`compare_exchange_weak(n, n + 1, Acquire, Relaxed)`):** `Acquire` on success synchronizes with `Arc::new_cyclic`'s `Release` initialization of `strong`.

### 3.3 Localized Refcount-Overflow Wrap Assumption (Clone Only)
Both `Arc::clone` (`arc.rs` L2526–2544) and `Weak::clone` (`arc.rs` L3594–3599) execute `fetch_add(1, Relaxed)` *before* checking `if old_size > MAX_REFCOUNT { abort(); }`. As documented in `library/alloc/src/rcs/arc.rs` L2536–2542, wrapping past `usize::MAX` (or colliding with the `usize::MAX` weak-lock sentinel) would require `>= isize::MAX - 1` (`2^63 - 2` on 64-bit platforms) threads concurrently paused between `fetch_add` and `abort()`.

Rather than adding a globally inconsistent axiom to `.rsspec`, this standard Rust assumption is **strictly localized** to the aborting `v0 > isize::MAX as usize` branch inside `Arc::clone` (`assume(v0 < usize::MAX)`) and `Weak::clone` (`assume(v0 < usize::MAX - 1)`). `Arc::downgrade` and `Weak::upgrade` check `cur > MAX_REFCOUNT` *before* their CAS and use **no** `assume` at all.

### 3.4 `try_update` Closure Soundness
In `arc_atomic_cas.rsspec`, `AtomicUsize::try_update` requires an abstract witness predicate `try_update_fn::<F>(f, step)` binding the closure `f` to its pure partial step function `step: fix(usize, option<usize>)`. No caller can forge an arbitrary `step` unrelated to `f`. Wherever possible (as in `arc_weak_test.rs`), expanding `try_update` to its explicit `load(Relaxed)` + `compare_exchange_weak(Acquire, Relaxed)` loop eliminates even this predicate.
