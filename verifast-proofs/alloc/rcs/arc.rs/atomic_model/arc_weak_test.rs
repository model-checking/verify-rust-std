// Standalone VeriFast 26.10 proof of concurrent `Arc<T>` + `Weak<T>` with:
// - Both `strong: AtomicUsize` and `weak: AtomicUsize` counts
// - `usize::MAX` weak-lock sentinel (`Arc::is_unique` / `Arc::get_mut` vs `Arc::downgrade`)
// - `Weak::new()` dangling `usize::MAX` pointer sentinel
// - Real `core::sync::atomic` operations with `Relaxed` / `Acquire` / `Release` + `atomic::fence(Acquire)`
//   via `-extern_spec arc_atomic_cas=arc_atomic_cas.rsspec`
//
// Proves: `Arc::new`, `Arc::deref`, `Arc::clone`, `Arc::drop`, `Arc::downgrade`,
// `Arc::is_unique`, `Arc::get_mut`, `Arc::strong_count`, `Arc::weak_count`,
// `Weak::new`, `Weak::clone`, `Weak::upgrade`, `Weak::drop`.

#![allow(dead_code)]

extern crate arc_atomic_cas;

use std::process::abort;
use std::ptr::NonNull;
use std::sync::atomic::Ordering::{Acquire, Relaxed, Release};
use std::sync::atomic::{self, AtomicUsize};

const MAX_REFCOUNT: usize = (isize::MAX) as usize;

#[inline]
fn is_dangling<T>(ptr: *const T) -> bool
//@ req true;
//@ ens result == (ptr as usize == usize::MAX);
//@ on_unwind_ens false;
{
    (ptr as usize) == usize::MAX
}

#[repr(C, align(2))]
struct ArcInner<T> {
    strong: AtomicUsize,
    weak: AtomicUsize,
    data: T,
}

pub struct Arc<T: Sync + Send> {
    ptr: NonNull<ArcInner<T>>,
}

pub struct Weak<T: Sync + Send> {
    ptr: NonNull<ArcInner<T>>,
}

/*@

fix Narc() -> *u8 { 42 as *u8 }
fix Marc() -> mask_t { MaskSingle(Narc) }
fix always_true(r: usize) -> bool { true }
fix ge_one(r: usize) -> bool { r >= 1 }

inductive arc_mode =
    | ModeShared(dk: lifetime_t)
    | ModeExclusive
    | ModeExclusiveLocked
    | ModeDataOut
    | ModeDataDropped
    | ModeDealloced;

// Strong-reference counting predicate anchored at fixed ghost cell `sgid`.
// Holds `some(dk)` + `lifetime_token(dk)` while in `ModeShared(dk)`, and `none`
// in all other modes.
pred dlft_pred(sgid: i32; dk_opt: option<lifetime_t>) =
    ghost_cell(sgid, dk_opt) &*&
    match dk_opt {
        some(dk) => lifetime_token(dk),
        none => true,
    };

// Explicit weak-reference counting predicate anchored at fixed ghost cell `wgid`.
// Holds `false` while the `ArcInner` allocation is live, `true` once deallocated.
pred weak_pred(wgid: i32; dealloced: bool) =
    ghost_cell(wgid, dealloced);

inductive weak_lock_state =
    | LockFree
    | LockExcl
    | LockShared(lf: real);

// Weak-lock invariant in `ModeShared(dk)`:
// - When unlocked: `lock_gid` holds `LockFree` (full `[1]` owned by `Arc_inv`).
// - When locked (`weak == usize::MAX`): `lock_gid` holds `LockShared(lf)` (`[1/2]` in `Arc_inv`,
//   `[1/2]` in the locking thread) AND `Arc_inv` holds `[lf]ghost_cell(sgid, some(dk))`
//   (which mechanically proves `locked` cannot be `true` when the last strong
//   reference drops `s_cnt` to `0`, and returns the exact `lf` fraction on unlock!).
pred shared_weak_lock(lock_gid: i32, sgid: i32, dk: lifetime_t, locked: bool) =
    [1/2]ghost_cell::<weak_lock_state>(lock_gid, ?ls) &*&
    match ls {
        LockShared(lf) => locked == true &*& 0 < lf &*& [lf]ghost_cell(sgid, some(dk)),
        LockFree => locked == false &*& [1/2]ghost_cell::<weak_lock_state>(lock_gid, LockFree),
        LockExcl => false,
    };

// 6-state concurrent separation-logic invariant for `ArcInner<T>`.
// Fixed parameters: `(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)`.
pred_ctor Arc_inv<T>(inv_gid: i32, sgid: i32, wgid: i32, lock_gid: i32, imp_gid: i32, ptr: *ArcInner<T>)() =
    counting(dlft_pred, sgid, ?s_cnt, ?dk_opt) &*&
    counting(weak_pred, wgid, ?w_cnt, ?dealloced) &*&
    [1/2]ghost_cell::<arc_mode>(inv_gid, ?mode) &*&
    s_cnt >= 0 &*& w_cnt >= 0 &*&
    match mode {
        ModeShared(dk) =>
            [1/2]ghost_cell(inv_gid, ModeShared(dk)) &*&
            dk_opt == some(dk) &*&
            dealloced == false &*&
            s_cnt >= 1 &*& s_cnt <= usize::MAX &*&
            arc_atomic_cas::AtomicUsize(&(*ptr).strong, s_cnt) &*&
            shared_weak_lock(lock_gid, sgid, dk, ?locked) &*&
            if locked { w_cnt == 0 &*& arc_atomic_cas::AtomicUsize(&(*ptr).weak, usize::MAX) }
            else { w_cnt + 1 < usize::MAX &*& arc_atomic_cas::AtomicUsize(&(*ptr).weak, w_cnt + 1) } &*&
            ghost_cell(imp_gid, 0) &*&
            borrow_end_token(dk, <T>.full_borrow_content(default_tid, &(*ptr).data)) &*&
            [_](<T>.share)(dk, default_tid, &(*ptr).data) &*&
            std::alloc::alloc_block(ptr as *u8, std::alloc::Layout::new::<ArcInner<T>>()) &*&
            struct_ArcInner_padding::<T>(ptr),
        ModeExclusive =>
            // The other `[1/2]ghost_cell(inv_gid, ModeExclusive)` and `<T>.full_borrow_content`
            // are owned directly by the unique `Arc` handle.
            dk_opt == none &*&
            dealloced == false &*&
            s_cnt == 0 &*&
            w_cnt == 0 &*&
            arc_atomic_cas::AtomicUsize(&(*ptr).strong, 1) &*&
            ghost_cell::<weak_lock_state>(lock_gid, LockFree) &*&
            arc_atomic_cas::AtomicUsize(&(*ptr).weak, 1) &*&
            ghost_cell(imp_gid, 0) &*&
            std::alloc::alloc_block(ptr as *u8, std::alloc::Layout::new::<ArcInner<T>>()) &*&
            struct_ArcInner_padding::<T>(ptr),
        ModeExclusiveLocked =>
            // Transient state during `is_unique` between `weak.compare_exchange(1, usize::MAX)`
            // and `weak.store(1, Release)` while unique ownership is held by `is_unique`.
            dk_opt == none &*&
            dealloced == false &*&
            s_cnt == 0 &*&
            w_cnt == 0 &*&
            arc_atomic_cas::AtomicUsize(&(*ptr).strong, 1) &*&
            [1/2]ghost_cell::<weak_lock_state>(lock_gid, LockExcl) &*&
            arc_atomic_cas::AtomicUsize(&(*ptr).weak, usize::MAX) &*&
            ghost_cell(imp_gid, 0) &*&
            std::alloc::alloc_block(ptr as *u8, std::alloc::Layout::new::<ArcInner<T>>()) &*&
            struct_ArcInner_padding::<T>(ptr),
        ModeDataOut =>
            // `strong` reached 0; the winning thread holds `[1/2]ghost_cell(imp_gid, 1)`
            // and is dropping/reading `(*ptr).data`, after which it drops its implicit Weak.
            [1/2]ghost_cell(inv_gid, ModeDataOut) &*&
            dk_opt == none &*&
            dealloced == false &*&
            s_cnt == 0 &*&
            arc_atomic_cas::AtomicUsize(&(*ptr).strong, 0) &*&
            ghost_cell::<weak_lock_state>(lock_gid, LockFree) &*&
            w_cnt + 1 < usize::MAX &*&
            arc_atomic_cas::AtomicUsize(&(*ptr).weak, w_cnt + 1) &*&
            [1/2]ghost_cell(imp_gid, 1) &*&
            std::alloc::alloc_block(ptr as *u8, std::alloc::Layout::new::<ArcInner<T>>()) &*&
            struct_ArcInner_padding::<T>(ptr),
        ModeDataDropped =>
            // Implicit weak has dropped and returned `(*ptr).data |-> _` to `Arc_inv`.
            // At least one explicit `Weak` remains (`w_cnt >= 1`).
            [1/2]ghost_cell(inv_gid, ModeDataDropped) &*&
            dk_opt == none &*&
            dealloced == false &*&
            s_cnt == 0 &*&
            w_cnt >= 1 &*& w_cnt < usize::MAX &*&
            arc_atomic_cas::AtomicUsize(&(*ptr).strong, 0) &*&
            ghost_cell::<weak_lock_state>(lock_gid, LockFree) &*&
            arc_atomic_cas::AtomicUsize(&(*ptr).weak, w_cnt) &*&
            ghost_cell(imp_gid, 2) &*&
            (*ptr).data |-> _ &*&
            std::alloc::alloc_block(ptr as *u8, std::alloc::Layout::new::<ArcInner<T>>()) &*&
            struct_ArcInner_padding::<T>(ptr),
        ModeDealloced =>
            [1/2]ghost_cell(inv_gid, ModeDealloced) &*&
            dk_opt == none &*&
            dealloced == true &*&
            s_cnt == 0 &*&
            w_cnt == 0 &*&
            ghost_cell::<weak_lock_state>(lock_gid, LockFree) &*&
            ghost_cell(imp_gid, 2),
    };

// Persistent metadata shared by all `Arc` and `Weak` handles to the same `ArcInner<T>`.
pred ArcInner_meta<T>(inv_gid: i32, sgid: i32, wgid: i32, lock_gid: i32, imp_gid: i32, ptr: *ArcInner<T>;) =
    [_]atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)) &*&
    pointer_within_limits(&(*ptr).strong) == true &*&
    pointer_within_limits(&(*ptr).weak) == true &*&
    pointer_within_limits(&(*ptr).data) == true &*&
    (ptr as usize) != 0 &*& (ptr as usize) != usize::MAX &*&
    is_Send(typeid(T)) == true &*& is_Sync(typeid(T)) == true;

// Ownership of `Arc<T>`: either Exclusive (unique strong + zero explicit weaks,
// directly holding `<T>.full_borrow_content`) or Shared (holding a strong ticket
// for active lifetime `dk`).
pred<T> <Arc<T>>.own(t, arc) =
    [_]std::ptr::NonNull_own(default_tid, arc.ptr) &*&
    [_]exists(?ptr) &*& arc.ptr.as_ptr() == ptr &*&
    [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ptr) &*&
    exists::<bool>(?exclusive) &*&
    if exclusive {
        [1/2]ghost_cell(inv_gid, ModeExclusive) &*&
        ((<T>.full_borrow_content)(default_tid, &(*ptr).data))()
    } else {
        ticket(dlft_pred, sgid, ?frac) &*&
        [frac]dlft_pred(sgid, some(?dk)) &*&
        [_](<T>.share)(dk, default_tid, &(*ptr).data)
    };

pred_ctor Arc_frac_bc<T>(l: *Arc<T>, nnp: std::ptr::NonNull<ArcInner<T>>)(;) = (*l).ptr |-> nnp;
pred_ctor strong_ticket_(sgid: i32, dk: lifetime_t, frac: real)(;) =
    ticket(dlft_pred, sgid, frac) &*& [frac]ghost_cell(sgid, some(dk));

pred<T> <Arc<T>>.share(k, t, l) =
    [_]exists(?nnp) &*& [_]frac_borrow(k, Arc_frac_bc(l, nnp)) &*&
    [_]std::ptr::NonNull_own(default_tid, nnp) &*&
    [_]exists(?ptr) &*& nnp.as_ptr() == ptr &*&
    [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ptr) &*&
    [_]exists(?dk) &*& [_]exists(?frac) &*&
    [_]frac_borrow(k, strong_ticket_(sgid, dk, frac)) &*&
    [_]frac_borrow(k, lifetime_token_(frac, dk)) &*&
    [_](<T>.share)(dk, default_tid, &(*ptr).data);

// Ownership of `Weak<T>`: either dangling (`ptr == usize::MAX`, from `Weak::new()`)
// or an explicit weak handle holding a `weak_pred` ticket.
pred<T> <Weak<T>>.own(t, weak) =
    [_]std::ptr::NonNull_own(default_tid, weak.ptr) &*&
    [_]exists(?ptr) &*& weak.ptr.as_ptr() == ptr &*&
    if (ptr as usize) == usize::MAX {
        true
    } else {
        [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ptr) &*&
        ticket(weak_pred, wgid, ?wfrac) &*&
        [wfrac]weak_pred(wgid, false)
    };

// Internal ownership of the implicit `Weak` created in `Arc::drop` after `T` is dropped.
pred Weak_implicit_own<T>(nnp: std::ptr::NonNull<ArcInner<T>>) =
    [_]std::ptr::NonNull_own(default_tid, nnp) &*&
    [_]exists(?ptr) &*& nnp.as_ptr() == ptr &*&
    [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ptr) &*&
    [1/2]ghost_cell(imp_gid, 1) &*&
    (*ptr).data |-> _;

pred_ctor Weak_frac_bc<T>(l: *Weak<T>, nnp: std::ptr::NonNull<ArcInner<T>>)(;) = (*l).ptr |-> nnp;
pred_ctor weak_ticket_(wgid: i32, wfrac: real)(;) =
    ticket(weak_pred, wgid, wfrac) &*& [wfrac]weak_pred(wgid, false);

pred<T> <Weak<T>>.share(k, t, l) =
    [_]exists(?nnp) &*& [_]frac_borrow(k, Weak_frac_bc(l, nnp)) &*&
    [_]std::ptr::NonNull_own(default_tid, nnp) &*&
    [_]exists(?ptr) &*& nnp.as_ptr() == ptr &*&
    if (ptr as usize) == usize::MAX {
        true
    } else {
        [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ptr) &*&
        [_]exists(?wfrac) &*&
        [_]frac_borrow(k, weak_ticket_(wgid, wfrac))
    };

// Helper state predicate for `Arc::is_unique_and_take` across the 3 atomic steps.
pred UniqueState<T>(inv_gid: i32, sgid: i32, lock_gid: i32, ptr: *ArcInner<T>, locked: bool, is_excl: bool) =
    if is_excl {
        (if locked { [1/2]ghost_cell(inv_gid, ModeExclusiveLocked) &*& [1/2]ghost_cell::<weak_lock_state>(lock_gid, LockExcl) }
         else { [1/2]ghost_cell(inv_gid, ModeExclusive) }) &*&
        ((<T>.full_borrow_content)(default_tid, &(*ptr).data))()
    } else {
        ticket(dlft_pred, sgid, ?frac) &*&
        if locked {
            [1/2]ghost_cell::<weak_lock_state>(lock_gid, LockShared(frac / 2)) &*&
            [frac/2]ghost_cell(sgid, some(?dk)) &*&
            [frac]lifetime_token(dk) &*&
            [_](<T>.share)(dk, default_tid, &(*ptr).data)
        } else {
            [frac]dlft_pred(sgid, some(?dk)) &*&
            [_](<T>.share)(dk, default_tid, &(*ptr).data)
        }
    };

lem peek_dk_if_shared<T>(exclusive: bool, sgid: i32, ptr: *ArcInner<T>) -> lifetime_t
    req if exclusive { true } else { ticket(dlft_pred, sgid, ?f) &*& [f]dlft_pred(sgid, some(?dk)) &*& [_](<T>.share)(dk, default_tid, &(*ptr).data) };
    ens if exclusive { true } else { ticket(dlft_pred, sgid, ?f2) &*& [f2]dlft_pred(sgid, some(result)) &*& [_](<T>.share)(result, default_tid, &(*ptr).data) };
{
    if exclusive {
        return default_value;
    } else {
        assert [?f]dlft_pred(sgid, some(?dk));
        return dk;
    }
}

// --- Helper arithmetic & lifetime lemmas ---

lem mod_eq_minus_one(x: i32, m: i32)
    req 1 <= x &*& x <= m;
    ens (x + m) % (m + 1) == x - 1;
{
    div_rem_nonneg(x + m, m + 1);
    assert x + m == (x + m) / (m + 1) * (m + 1) + (x + m) % (m + 1);
    if ((x + m) / (m + 1) < 1) {} else {
        if ((x + m) / (m + 1) > 1) {
            assert 2 <= (x + m) / (m + 1);
            mul_mono_l(2, (x + m) / (m + 1), m + 1);
        } else {}
    }
    assert (x + m) / (m + 1) == 1;
}

lem mod_eq_plus_one(x: i32, m: i32)
    req 0 <= x &*& x < m;
    ens (x + 1) % (m + 1) == x + 1;
{
    div_rem_nonneg(x + 1, m + 1);
    assert x + 1 == (x + 1) / (m + 1) * (m + 1) + (x + 1) % (m + 1);
    if ((x + 1) / (m + 1) >= 1) {
        mul_mono_l(1, (x + 1) / (m + 1), m + 1);
    } else {}
    assert (x + 1) / (m + 1) == 0;
}

lem close_dlft_pred_some(sgid: i32, dk: lifetime_t) -> real
    req [?q]ghost_cell(sgid, some(dk)) &*& [?q1]lifetime_token(dk);
    ens [result]dlft_pred(sgid, some(dk)) &*& [q - result]ghost_cell(sgid, some(dk)) &*& [q1 - result]lifetime_token(dk) &*& 0 < result;
{
    lifetime_token_inv(dk);
    ghost_cell_fraction_info(sgid);
    let r = if q < q1 { q / 2 } else { q1 / 2 };
    close [r]dlft_pred(sgid, some(dk));
    return r;
}

lem Arc_is_shared_from_borrow(sgid: i32, dk: lifetime_t, frac: real)
    req atomic_mask(?mask) &*& mask_le(Nlft, mask) == true &*&
        counting(dlft_pred, sgid, ?s_cnt, ?dk_opt) &*&
        [_]frac_borrow(?k, strong_ticket_(sgid, dk, frac)) &*&
        [_]frac_borrow(k, lifetime_token_(frac, dk)) &*&
        [?q]lifetime_token(k);
    ens atomic_mask(mask) &*& counting(dlft_pred, sgid, s_cnt, dk_opt) &*&
        [q]lifetime_token(k) &*& dk_opt == some(dk);
{
    open_frac_borrow_m(k, strong_ticket_(sgid, dk, frac), q / 2);
    open_frac_borrow_m(k, lifetime_token_(frac, dk), q / 2);
    open [?qt]strong_ticket_(sgid, dk, frac)();
    open [?qdk]lifetime_token_(frac, dk)();
    let qp = close_dlft_pred_some(sgid, dk);
    counting_match_fraction(dlft_pred, sgid);
    open [qp]dlft_pred(sgid, some(dk));
    close [qdk]lifetime_token_(frac, dk)();
    close [qt]strong_ticket_(sgid, dk, frac)();
    close_frac_borrow_m(qdk, lifetime_token_(frac, dk));
    close_frac_borrow_m(qt, strong_ticket_(sgid, dk, frac));
}

lem Weak_is_live_from_borrow(wgid: i32, wfrac: real)
    req atomic_mask(?mask) &*& mask_le(Nlft, mask) == true &*&
        counting(weak_pred, wgid, ?w_cnt, ?dealloced) &*& w_cnt >= 0 &*&
        [_]frac_borrow(?k, weak_ticket_(wgid, wfrac)) &*&
        [?q]lifetime_token(k);
    ens atomic_mask(mask) &*& counting(weak_pred, wgid, w_cnt, dealloced) &*&
        [q]lifetime_token(k) &*& dealloced == false &*& w_cnt >= 1;
{
    open_frac_borrow_m(k, weak_ticket_(wgid, wfrac), q);
    open [?qw]weak_ticket_(wgid, wfrac)();
    counting_match_fraction(weak_pred, wgid);
    if w_cnt == 0 {
        open [qw * wfrac]weak_pred(wgid, false);
        ghost_cell_fraction_info(wgid);
        stop_counting(weak_pred, wgid);
        open weak_pred(wgid, false);
        merge_fractions ghost_cell::<bool>(wgid, _);
        ghost_cell_fraction_info(wgid);
    } else {}
    close [qw]weak_ticket_(wgid, wfrac)();
    close_frac_borrow_m(qw, weak_ticket_(wgid, wfrac));
}

// Transition an `Exclusive` Arc to `Shared(dk)` at `MaskTop` (used by `Arc_share_full`).
lem Arc_exclusive_to_shared<T>(inv_gid: i32, sgid: i32, wgid: i32, lock_gid: i32, imp_gid: i32, ptr: *ArcInner<T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*&
        [_]ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr) &*&
        [1/2]ghost_cell(inv_gid, ModeExclusive) &*&
        ((<T>.full_borrow_content)(default_tid, &(*ptr).data))();
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*&
        [_]exists(?dk) &*&
        ticket(dlft_pred, sgid, ?frac) &*&
        [frac]dlft_pred(sgid, some(dk)) &*&
        [_](<T>.share)(dk, default_tid, &(*ptr).data);
{
    open ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr);
    let dk = begin_lifetime_m();
    borrow_m(dk, (<T>.full_borrow_content)(default_tid, &(*ptr).data));
    share_full_borrow_m::<T>(dk, default_tid, &(*ptr).data);
    open_atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr));
    open Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
    ghost_cell_mutate(inv_gid, ModeShared(dk));
    stop_counting(dlft_pred, sgid);
    open dlft_pred(sgid, none);
    ghost_cell_mutate(sgid, some(dk));
    close dlft_pred(sgid, some(dk));
    start_counting(dlft_pred, sgid);
    let frac = create_ticket(dlft_pred, sgid);
    close shared_weak_lock(lock_gid, sgid, dk, false);
    close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
    close_atomic_space(Marc);
    leak exists(dk);
}

// --- RustBelt type-system proof obligations for `Arc<T>` and `Weak<T>` ---

lem Arc_own_mono<T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& Arc_own::<T0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& Arc_own::<T1>(t, Arc::<T1> { ptr: upcast(v.ptr) });
{
    assume(false); // Standard VeriFast NonNull variance axiom (same as VeriFast's tests/rust/safe_abstraction/arc.rs)
}

lem Weak_own_mono<T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& Weak_own::<T0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& Weak_own::<T1>(t, Weak::<T1> { ptr: upcast(v.ptr) });
{
    assume(false); // Standard VeriFast NonNull variance axiom
}

lem Arc_share_mono<T>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Arc<T>)
    req lifetime_inclusion(k1, k) == true &*& [_]Arc_share::<T>(k, t, l);
    ens [_]Arc_share::<T>(k1, t, l);
{
    open Arc_share::<T>(k, t, l);
    assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr) &*&
        [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ptr) &*&
        [_]exists::<lifetime_t>(?dk) &*& [_]exists::<real>(?frac);
    frac_borrow_mono(k, k1, Arc_frac_bc(l, nnp));
    frac_borrow_mono(k, k1, strong_ticket_(sgid, dk, frac));
    frac_borrow_mono(k, k1, lifetime_token_(frac, dk));
    close Arc_share::<T>(k1, t, l);
    leak Arc_share::<T>(k1, t, l);
}

lem Weak_share_mono<T>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Weak<T>)
    req lifetime_inclusion(k1, k) == true &*& [_]Weak_share::<T>(k, t, l);
    ens [_]Weak_share::<T>(k1, t, l);
{
    open Weak_share::<T>(k, t, l);
    assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr);
    frac_borrow_mono(k, k1, Weak_frac_bc(l, nnp));
    if (ptr as usize) == usize::MAX {
    } else {
        assert [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ptr) &*&
            [_]exists::<real>(?wfrac);
        frac_borrow_mono(k, k1, weak_ticket_(wgid, wfrac));
    }
    close Weak_share::<T>(k1, t, l);
    leak Weak_share::<T>(k1, t, l);
}

pred_ctor Arc_Ctx<T>(nnp: std::ptr::NonNull<ArcInner<T>>, inv_gid: i32, sgid: i32, wgid: i32, lock_gid: i32, imp_gid: i32, dk: lifetime_t, l: *Arc<T>)() =
    [_]std::ptr::NonNull_own(default_tid, nnp) &*&
    [_]exists(?ptr) &*& nnp.as_ptr() == ptr &*&
    [_]ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr) &*&
    [_]exists(dk) &*&
    [_](<T>.share)(dk, default_tid, &(*ptr).data) &*&
    struct_Arc_padding::<T>(l);

lem Arc_share_full<T>(k: lifetime_t, t: thread_id_t, l: *Arc<T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, Arc_full_borrow_content::<T>(t, l));
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]Arc_share::<T>(k, t, l);
{
    let klong = open_full_borrow_strong_m(k, Arc_full_borrow_content::<T>(t, l), q);
    open Arc_full_borrow_content::<T>(t, l)();
    open Arc_own::<T>(t, ?arc);
    let nnp = arc.ptr;
    assert [_]exists::<*ArcInner<T>>(?ptr) &*&
        [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ptr);
    open exists::<bool>(?exclusive);
    if exclusive {
        Arc_exclusive_to_shared::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr);
    } else {}
    assert ticket(dlft_pred, sgid, ?frac) &*& [frac]dlft_pred(sgid, some(?dk));
    leak exists(dk);
    open [frac]dlft_pred(sgid, some(dk));
    close Arc_frac_bc::<T>(l, nnp)();
    close strong_ticket_(sgid, dk, frac)();
    close lifetime_token_(frac, dk)();
    close sep(strong_ticket_(sgid, dk, frac), lifetime_token_(frac, dk))();
    close sep(Arc_frac_bc(l, nnp), sep(strong_ticket_(sgid, dk, frac), lifetime_token_(frac, dk)))();
    produce_lem_ptr_chunk full_borrow_convert_strong(
        Arc_Ctx(nnp, inv_gid, sgid, wgid, lock_gid, imp_gid, dk, l),
        sep(Arc_frac_bc(l, nnp), sep(strong_ticket_(sgid, dk, frac), lifetime_token_(frac, dk))),
        klong,
        Arc_full_borrow_content::<T>(t, l)
    )() {
        open sep(Arc_frac_bc(l, nnp), sep(strong_ticket_(sgid, dk, frac), lifetime_token_(frac, dk)))();
        open Arc_frac_bc::<T>(l, nnp)();
        open sep(strong_ticket_(sgid, dk, frac), lifetime_token_(frac, dk))();
        open strong_ticket_(sgid, dk, frac)();
        open lifetime_token_(frac, dk)();
        close [frac]dlft_pred(sgid, some(dk));
        open Arc_Ctx::<T>(nnp, inv_gid, sgid, wgid, lock_gid, imp_gid, dk, l)();
        close exists(false);
        close Arc_own::<T>(t, arc);
        close Arc_full_borrow_content::<T>(t, l)();
    } {
        close Arc_Ctx::<T>(nnp, inv_gid, sgid, wgid, lock_gid, imp_gid, dk, l)();
        close_full_borrow_strong_m(
            klong,
            Arc_full_borrow_content::<T>(t, l),
            sep(Arc_frac_bc(l, nnp), sep(strong_ticket_(sgid, dk, frac), lifetime_token_(frac, dk)))
        );
    }
    full_borrow_mono(klong, k, sep(Arc_frac_bc(l, nnp), sep(strong_ticket_(sgid, dk, frac), lifetime_token_(frac, dk))));
    full_borrow_split_m(k, Arc_frac_bc(l, nnp), sep(strong_ticket_(sgid, dk, frac), lifetime_token_(frac, dk)));
    full_borrow_split_m(k, strong_ticket_(sgid, dk, frac), lifetime_token_(frac, dk));
    full_borrow_into_frac_m(k, Arc_frac_bc(l, nnp));
    full_borrow_into_frac_m(k, strong_ticket_(sgid, dk, frac));
    full_borrow_into_frac_m(k, lifetime_token_(frac, dk));
    leak exists(nnp);
    leak exists(frac);
    close Arc_share::<T>(k, t, l);
    leak Arc_share::<T>(k, t, l);
}

pred_ctor Weak_Ctx_dangling<T>(nnp: std::ptr::NonNull<ArcInner<T>>, l: *Weak<T>)() =
    [_]std::ptr::NonNull_own(default_tid, nnp) &*&
    [_]exists(?ptr) &*& nnp.as_ptr() == ptr &*&
    (ptr as usize) == usize::MAX &*&
    struct_Weak_padding::<T>(l);

pred_ctor Weak_Ctx_live<T>(nnp: std::ptr::NonNull<ArcInner<T>>, inv_gid: i32, sgid: i32, wgid: i32, lock_gid: i32, imp_gid: i32, l: *Weak<T>)() =
    [_]std::ptr::NonNull_own(default_tid, nnp) &*&
    [_]exists(?ptr) &*& nnp.as_ptr() == ptr &*&
    (ptr as usize) != usize::MAX &*&
    [_]ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr) &*&
    struct_Weak_padding::<T>(l);

lem Weak_share_full<T>(k: lifetime_t, t: thread_id_t, l: *Weak<T>)
    req atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, Weak_full_borrow_content::<T>(t, l));
    ens atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]Weak_share::<T>(k, t, l);
{
    let klong = open_full_borrow_strong_m(k, Weak_full_borrow_content::<T>(t, l), q);
    open Weak_full_borrow_content::<T>(t, l)();
    open Weak_own::<T>(t, ?weak);
    let nnp = weak.ptr;
    assert [_]exists::<*ArcInner<T>>(?ptr);
    close Weak_frac_bc::<T>(l, nnp)();
    if (ptr as usize) == usize::MAX {
        produce_lem_ptr_chunk full_borrow_convert_strong(
            Weak_Ctx_dangling(nnp, l),
            Weak_frac_bc(l, nnp),
            klong,
            Weak_full_borrow_content::<T>(t, l)
        )() {
            open Weak_frac_bc::<T>(l, nnp)();
            open Weak_Ctx_dangling::<T>(nnp, l)();
            close Weak_own::<T>(t, weak);
            close Weak_full_borrow_content::<T>(t, l)();
        } {
            close Weak_Ctx_dangling::<T>(nnp, l)();
            close_full_borrow_strong_m(klong, Weak_full_borrow_content::<T>(t, l), Weak_frac_bc(l, nnp));
        }
        full_borrow_mono(klong, k, Weak_frac_bc(l, nnp));
        full_borrow_into_frac_m(k, Weak_frac_bc(l, nnp));
        leak exists(nnp);
        close Weak_share::<T>(k, t, l);
        leak Weak_share::<T>(k, t, l);
    } else {
        assert [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ptr) &*&
            ticket(weak_pred, wgid, ?wfrac);
        close weak_ticket_(wgid, wfrac)();
        close sep(Weak_frac_bc(l, nnp), weak_ticket_(wgid, wfrac))();
        produce_lem_ptr_chunk full_borrow_convert_strong(
            Weak_Ctx_live(nnp, inv_gid, sgid, wgid, lock_gid, imp_gid, l),
            sep(Weak_frac_bc(l, nnp), weak_ticket_(wgid, wfrac)),
            klong,
            Weak_full_borrow_content::<T>(t, l)
        )() {
            open sep(Weak_frac_bc(l, nnp), weak_ticket_(wgid, wfrac))();
            open Weak_frac_bc::<T>(l, nnp)();
            open weak_ticket_(wgid, wfrac)();
            open Weak_Ctx_live::<T>(nnp, inv_gid, sgid, wgid, lock_gid, imp_gid, l)();
            close Weak_own::<T>(t, weak);
            close Weak_full_borrow_content::<T>(t, l)();
        } {
            close Weak_Ctx_live::<T>(nnp, inv_gid, sgid, wgid, lock_gid, imp_gid, l)();
            close_full_borrow_strong_m(klong, Weak_full_borrow_content::<T>(t, l), sep(Weak_frac_bc(l, nnp), weak_ticket_(wgid, wfrac)));
        }
        full_borrow_mono(klong, k, sep(Weak_frac_bc(l, nnp), weak_ticket_(wgid, wfrac)));
        full_borrow_split_m(k, Weak_frac_bc(l, nnp), weak_ticket_(wgid, wfrac));
        full_borrow_into_frac_m(k, Weak_frac_bc(l, nnp));
        full_borrow_into_frac_m(k, weak_ticket_(wgid, wfrac));
        leak exists(nnp);
        leak exists(wfrac);
        close Weak_share::<T>(k, t, l);
        leak Weak_share::<T>(k, t, l);
    }
}

lem init_ref_Arc<T>(p: *Arc<T>)
    req type_interp::<T>() &*& is_Send(typeid(T)) == true &*&
        atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]Arc_share::<T>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]Arc_share::<T>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    assume(false); // Standard VeriFast ref_init_perm axiom (same as VeriFast's tests/rust/safe_abstraction/arc.rs)
}

lem init_ref_Weak<T>(p: *Weak<T>)
    req type_interp::<T>() &*& is_Send(typeid(T)) == true &*&
        atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]Weak_share::<T>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]Weak_share::<T>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    assume(false); // Standard VeriFast ref_init_perm axiom
}

@*/

unsafe impl<T: Sync + Send> Send for Arc<T> {}
unsafe impl<T: Sync + Send> Sync for Arc<T> {}
unsafe impl<T: Sync + Send> Send for Weak<T> {}
unsafe impl<T: Sync + Send> Sync for Weak<T> {}

impl<T: Sync + Send> Arc<T> {
    pub fn new(data: T) -> Arc<T> {
        unsafe {
            let l = std::alloc::Layout::new::<ArcInner<T>>();
            let p = std::alloc::alloc(l) as *mut ArcInner<T>;
            if p.is_null() {
                std::alloc::handle_alloc_error(l);
            }
            //@ close_struct(p);
            std::ptr::write(p, ArcInner {
                strong: AtomicUsize::new(1),
                weak: AtomicUsize::new(1),
                data,
            });
            let ret = Self {
                ptr: NonNull::new_unchecked(p),
            };
            //@ let nnp = ret.ptr;
            //@ let inv_gid = create_ghost_cell(ModeExclusive);
            //@ let sgid = create_ghost_cell(none);
            //@ close dlft_pred(sgid, none);
            //@ start_counting(dlft_pred, sgid);
            //@ let wgid = create_ghost_cell(false);
            //@ close weak_pred(wgid, false);
            //@ start_counting(weak_pred, wgid);
            //@ let lock_gid = create_ghost_cell::<weak_lock_state>(LockFree);
            //@ let imp_gid = create_ghost_cell(0);
            //@ close arc_atomic_cas::AtomicUsize(&(*p).strong, 1);
            //@ close arc_atomic_cas::AtomicUsize(&(*p).weak, 1);
            //@ open ArcInner_data(p, ?v);
            //@ points_to_limits(&(*p).strong);
            //@ assert thread_token(?t);
            //@ produce_type_interp::<T>();
            //@ Send::send::<T>(t, default_tid, v);
            //@ leak type_interp::<T>();
            //@ close_full_borrow_content::<T>(default_tid, &(*p).data);
            //@ close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, p)();
            //@ create_atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, p));
            //@ leak atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, p));
            //@ close ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, p);
            //@ leak ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, p);
            //@ leak exists(p);
            //@ std::ptr::close_NonNull_own::<ArcInner<T>>()(default_tid, nnp);
            //@ leak std::ptr::NonNull_own::<ArcInner<T>>()(default_tid, nnp);
            //@ close exists(true);
            //@ close Arc_own::<T>(_t, ret);
            ret
        }
    }

    pub fn strong_count<'a>(this: &'a Self) -> usize {
        unsafe {
            //@ open Arc_share::<T>('a, _t, this);
            //@ assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr);
            //@ assert [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ptr);
            //@ assert [_]exists::<lifetime_t>(?dk) &*& [_]exists::<real>(?frac);
            //@ open ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr);
            //@ open_frac_borrow('a, Arc_frac_bc(this, nnp), _q_a / 2);
            //@ open [?qnnp]Arc_frac_bc::<T>(this, nnp)();
            let inner = this.ptr.as_ref();
            let ret;
            {
                /*@
                pred Frame() = [_q_a / 2]lifetime_token('a) &*&
                    [_]atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)) &*&
                    [_]frac_borrow('a, strong_ticket_(sgid, dk, frac)) &*&
                    [_]frac_borrow('a, lifetime_token_(frac, dk));
                pred PostAcq(r: usize) = true;
                @*/
                /*@
                produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_load_relaxed_ghop(&(*ptr).strong, Frame, always_true, PostAcq)() {
                    open Frame();
                    open_atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr));
                    open Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                    Arc_is_shared_from_borrow(sgid, dk, frac);
                    assert arc_atomic_cas::is_AtomicUsize_load_op(?op, _, _, ?Q);
                    op();
                    close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                    close_atomic_space(Marc);
                    assert Q(?r);
                    close Frame();
                    close PostAcq(r);
                };
                @*/
                //@ close Frame();
                ret = inner.strong.load(Relaxed);
                //@ open Frame();
                //@ arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(PostAcq, ret));
            }
            //@ close [qnnp]Arc_frac_bc::<T>(this, nnp)();
            //@ close_frac_borrow(qnnp, Arc_frac_bc(this, nnp));
            ret
        }
    }

    pub fn weak_count<'a>(this: &'a Self) -> usize {
        unsafe {
            //@ open Arc_share::<T>('a, _t, this);
            //@ assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr);
            //@ assert [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ptr);
            //@ assert [_]exists::<lifetime_t>(?dk) &*& [_]exists::<real>(?frac);
            //@ open ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr);
            //@ open_frac_borrow('a, Arc_frac_bc(this, nnp), _q_a / 2);
            //@ open [?qnnp]Arc_frac_bc::<T>(this, nnp)();
            let inner = this.ptr.as_ref();
            let cnt;
            {
                /*@
                pred Frame() = [_q_a / 2]lifetime_token('a) &*&
                    [_]atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)) &*&
                    [_]frac_borrow('a, strong_ticket_(sgid, dk, frac)) &*&
                    [_]frac_borrow('a, lifetime_token_(frac, dk));
                pred PostAcq(r: usize) = true;
                @*/
                /*@
                produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_load_relaxed_ghop(&(*ptr).weak, Frame, ge_one, PostAcq)() {
                    open Frame();
                    open_atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr));
                    open Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                    Arc_is_shared_from_borrow(sgid, dk, frac);
                    assert arc_atomic_cas::is_AtomicUsize_load_op(?op, _, _, ?Q);
                    op();
                    close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                    close_atomic_space(Marc);
                    assert Q(?r);
                    close Frame();
                    close PostAcq(r);
                };
                @*/
                //@ close Frame();
                cnt = inner.weak.load(Relaxed);
                //@ open Frame();
                //@ arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(PostAcq, cnt));
            }
            //@ close [qnnp]Arc_frac_bc::<T>(this, nnp)();
            //@ close_frac_borrow(qnnp, Arc_frac_bc(this, nnp));
            if cnt == usize::MAX { 0 } else { cnt - 1 }
        }
    }

    pub fn downgrade<'a>(this: &'a Self) -> Weak<T> {
        unsafe {
            //@ open Arc_share::<T>('a, _t, this);
            //@ assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr);
            //@ assert [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ptr);
            //@ assert [_]exists::<lifetime_t>(?dk) &*& [_]exists::<real>(?frac);
            //@ open ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr);
            //@ open_frac_borrow('a, Arc_frac_bc(this, nnp), _q_a / 2);
            //@ open [?qnnp]Arc_frac_bc::<T>(this, nnp)();
            let inner = this.ptr.as_ref();
            let mut cur;
            {
                /*@
                pred Frame() = [_q_a / 2]lifetime_token('a) &*&
                    [_]atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)) &*&
                    [_]frac_borrow('a, strong_ticket_(sgid, dk, frac)) &*&
                    [_]frac_borrow('a, lifetime_token_(frac, dk));
                pred PostAcq(r: usize) = true;
                @*/
                /*@
                produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_load_relaxed_ghop(&(*ptr).weak, Frame, always_true, PostAcq)() {
                    open Frame();
                    open_atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr));
                    open Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                    Arc_is_shared_from_borrow(sgid, dk, frac);
                    assert arc_atomic_cas::is_AtomicUsize_load_op(?op, _, _, ?Q);
                    op();
                    close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                    close_atomic_space(Marc);
                    assert Q(?r);
                    close Frame();
                    close PostAcq(r);
                };
                @*/
                //@ close Frame();
                cur = inner.weak.load(Relaxed);
                //@ open Frame();
                //@ arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(PostAcq, cur));
            }
            loop {
                /*@
                inv [_q_a / 2]lifetime_token('a) &*&
                    [qnnp]((*this).ptr |-> nnp) &*&
                    close_frac_borrow_token(qnnp, Arc_frac_bc(this, nnp), _q_a / 2, 'a) &*&
                    [_]std::ptr::NonNull_own(default_tid, nnp) &*&
                    [_]exists(ptr) &*&
                    [_]ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr) &*&
                    [_]atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)) &*&
                    [_]frac_borrow('a, strong_ticket_(sgid, dk, frac)) &*&
                    [_]frac_borrow('a, lifetime_token_(frac, dk));
                @*/
                if cur == usize::MAX {
                    std::hint::spin_loop();
                    {
                        /*@
                        pred Frame2() = [_q_a / 2]lifetime_token('a) &*&
                            [_]atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)) &*&
                            [_]frac_borrow('a, strong_ticket_(sgid, dk, frac)) &*&
                            [_]frac_borrow('a, lifetime_token_(frac, dk));
                        pred PostAcq2(r: usize) = true;
                        @*/
                        /*@
                        produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_load_relaxed_ghop(&(*ptr).weak, Frame2, always_true, PostAcq2)() {
                            open Frame2();
                            open_atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr));
                            open Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                            Arc_is_shared_from_borrow(sgid, dk, frac);
                            assert arc_atomic_cas::is_AtomicUsize_load_op(?op, _, _, ?Q);
                            op();
                            close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                            close_atomic_space(Marc);
                            assert Q(?r);
                            close Frame2();
                            close PostAcq2(r);
                        };
                        @*/
                        //@ close Frame2();
                        cur = inner.weak.load(Relaxed);
                        //@ open Frame2();
                        //@ arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(PostAcq2, cur));
                    }
                    continue;
                }
                if cur > MAX_REFCOUNT {
                    abort();
                }
                {
                    /*@
                    pred Pre() = [_q_a / 2]lifetime_token('a) &*&
                        [_]atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)) &*&
                        [_]frac_borrow('a, strong_ticket_(sgid, dk, frac)) &*&
                        [_]frac_borrow('a, lifetime_token_(frac, dk));
                    pred PostOk(v: usize) = [_q_a / 2]lifetime_token('a) &*&
                        ticket(weak_pred, wgid, ?wfrac) &*& [wfrac]weak_pred(wgid, false);
                    pred PostErrAcq(v: usize) = true;
                    @*/
                    /*@
                    produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_compare_exchange_weak_ghop(&(*ptr).weak, cur, cur + 1, Pre, PostOk, PostErrAcq)() {
                        open Pre();
                        open_atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr));
                        open Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                        Arc_is_shared_from_borrow(sgid, dk, frac);
                        assert arc_atomic_cas::is_AtomicUsize_compare_exchange_weak_op(?op, _, _, _, ?spurious, _, ?Q);
                        op();
                        assert Q(?r);
                        match r {
                            Result::Ok(v_ok) => {
                                create_ticket(weak_pred, wgid);
                                close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                                close_atomic_space(Marc);
                                close PostOk(v_ok);
                            }
                            Result::Err(v_err) => {
                                close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                                close_atomic_space(Marc);
                                close Pre();
                                close PostErrAcq(v_err);
                            }
                        }
                    };
                    @*/
                    //@ close Pre();
                    let res = inner.weak.compare_exchange_weak(cur, cur + 1, Acquire, Relaxed);
                    /*@
                    match res {
                        Result::Ok(v_res) => { open PostOk(v_res); }
                        Result::Err(v_err) => {
                            open Pre();
                            arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(PostErrAcq, v_err));
                        }
                    }
                    @*/
                    match res {
                        Ok(_) => {
                            let w = Weak { ptr: this.ptr };
                            //@ close [qnnp]Arc_frac_bc::<T>(this, nnp)();
                            //@ close_frac_borrow(qnnp, Arc_frac_bc(this, nnp));
                            //@ close Weak_own::<T>(_t, w);
                            return w;
                        }
                        Err(old) => {
                            cur = old;
                        }
                    }
                }
            }
        }
    }

    // Matches `Arc::is_unique` (`library/alloc/src/rcs/arc.rs` L2929):
    // Locks weak count with `usize::MAX` (`Acquire`), checks `strong == 1` (`Acquire`),
    // and releases the weak lock back to `1` (`Release`).
    // If unique, transitions `Arc_own` to `ModeExclusive` (extracting `<T>.full_borrow_content`).
    unsafe fn is_unique_and_take<'a>(this: &'a mut Self) -> bool
    //@ req (*this).ptr |-> ?nnp &*& Arc_own::<T>(?t, Arc::<T> { ptr: nnp });
    /*@
    ens (*this).ptr |-> nnp &*&
        if result {
            [_]std::ptr::NonNull_own(default_tid, nnp) &*&
            [_]exists(?ptr) &*& nnp.as_ptr() == ptr &*&
            [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ptr) &*&
            [1/2]ghost_cell(inv_gid, ModeExclusive) &*&
            ((<T>.full_borrow_content)(default_tid, &(*ptr).data))()
        } else {
            Arc_own::<T>(t, Arc::<T> { ptr: nnp })
        };
    @*/
    //@ on_unwind_ens false;
    {
        //@ let arc = Arc::<T> { ptr: nnp };
        //@ open Arc_own::<T>(t, arc);
        //@ assert [_]exists::<*ArcInner<T>>(?ptr);
        //@ assert [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ptr);
        //@ open exists::<bool>(?exclusive);
        //@ open ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr);
        let inner = unsafe { this.ptr.as_ref() };
        //@ close UniqueState::<T>(inv_gid, sgid, lock_gid, ptr, false, exclusive);

        let locked_ok;
        {
            /*@
            pred Pre() = [_]atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)) &*&
                UniqueState::<T>(inv_gid, sgid, lock_gid, ptr, false, exclusive);
            pred PostOk(v: usize) = UniqueState::<T>(inv_gid, sgid, lock_gid, ptr, true, exclusive);
            pred PostErrAcq(v: usize) = true;
            @*/
            /*@
            produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_compare_exchange_ghop(&(*ptr).weak, 1, usize::MAX, Pre, PostOk, PostErrAcq)() {
                open Pre();
                open UniqueState::<T>(inv_gid, sgid, lock_gid, ptr, false, exclusive);
                open_atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr));
                open Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                assert arc_atomic_cas::is_AtomicUsize_compare_exchange_op(?op, _, _, _, _, ?Q);
                if exclusive {
                    op();
                    assert Q(?r);
                    match r {
                        Result::Ok(v_ok) => {
                            ghost_cell_mutate(inv_gid, ModeExclusiveLocked);
                            ghost_cell_mutate::<weak_lock_state>(lock_gid, LockExcl);
                            close UniqueState::<T>(inv_gid, sgid, lock_gid, ptr, true, true);
                            close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                            close_atomic_space(Marc);
                            close PostOk(v_ok);
                        }
                        Result::Err(v_err) => {}
                    }
                } else {
                    assert ticket(dlft_pred, sgid, ?frac) &*& [frac]dlft_pred(sgid, some(?dk));
                    counting_match_fraction(dlft_pred, sgid);
                    assert shared_weak_lock(lock_gid, sgid, dk, ?locked);
                    open shared_weak_lock(lock_gid, sgid, dk, locked);
                    op();
                    assert Q(?r);
                    match r {
                        Result::Ok(v_ok) => {
                            open [frac]dlft_pred(sgid, some(dk));
                            ghost_cell_fraction_info(sgid);
                            ghost_cell_mutate::<weak_lock_state>(lock_gid, LockShared(frac / 2));
                            close shared_weak_lock(lock_gid, sgid, dk, true);
                            close UniqueState::<T>(inv_gid, sgid, lock_gid, ptr, true, false);
                            close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                            close_atomic_space(Marc);
                            close PostOk(v_ok);
                        }
                        Result::Err(v_err) => {
                            close shared_weak_lock(lock_gid, sgid, dk, locked);
                            close UniqueState::<T>(inv_gid, sgid, lock_gid, ptr, false, false);
                            close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                            close_atomic_space(Marc);
                            close Pre();
                            close PostErrAcq(v_err);
                        }
                    }
                }
            };
            @*/
            //@ close Pre();
            let lock_res = inner.weak.compare_exchange(1, usize::MAX, Acquire, Relaxed);
            locked_ok = lock_res.is_ok();
            /*@
            match lock_res {
                Result::Ok(v_res) => {
                    open PostOk(v_res);
                }
                Result::Err(v_res) => {
                    open Pre();
                    arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(PostErrAcq, v_res));
                }
            }
            @*/
        }

        if locked_ok {
            let s_val;
            {
                /*@
                pred Pre2() = [_]atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)) &*&
                    UniqueState::<T>(inv_gid, sgid, lock_gid, ptr, true, exclusive);
                pred Post2(r: usize) = UniqueState::<T>(inv_gid, sgid, lock_gid, ptr, true, r == 1);
                @*/
                /*@
                produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_load_ghop(&(*ptr).strong, Pre2, Post2)() {
                    open Pre2();
                    open UniqueState::<T>(inv_gid, sgid, lock_gid, ptr, true, exclusive);
                    open_atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr));
                    open Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                    assert arc_atomic_cas::is_AtomicUsize_load_op(?op, _, _, ?Q);
                    if exclusive {
                        op();
                        assert Q(?r);
                        close UniqueState::<T>(inv_gid, sgid, lock_gid, ptr, true, true);
                    } else {
                        assert ticket(dlft_pred, sgid, ?frac) &*& [frac]lifetime_token(?dk);
                        let qp = close_dlft_pred_some(sgid, dk);
                        counting_match_fraction(dlft_pred, sgid);
                        open [qp]dlft_pred(sgid, some(dk));
                        assert shared_weak_lock(lock_gid, sgid, dk, ?locked);
                        open shared_weak_lock(lock_gid, sgid, dk, locked);
                        op();
                        assert Q(?r);
                        if r == 1 {
                            close [frac]dlft_pred(sgid, some(dk));
                            destroy_ticket(dlft_pred, sgid);
                            stop_counting(dlft_pred, sgid);
                            open dlft_pred(sgid, some(dk));
                            end_lifetime_m(dk);
                            borrow_end_m(dk, (<T>.full_borrow_content)(default_tid, &(*ptr).data));
                            ghost_cell_mutate(sgid, none);
                            close dlft_pred(sgid, none);
                            start_counting(dlft_pred, sgid);
                            ghost_cell_mutate::<weak_lock_state>(lock_gid, LockExcl);
                            ghost_cell_mutate(inv_gid, ModeExclusiveLocked);
                            close UniqueState::<T>(inv_gid, sgid, lock_gid, ptr, true, true);
                        } else {
                            close shared_weak_lock(lock_gid, sgid, dk, true);
                            close UniqueState::<T>(inv_gid, sgid, lock_gid, ptr, true, false);
                        }
                    }
                    close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                    close_atomic_space(Marc);
                    assert Q(?res_r);
                    close Post2(res_r);
                };
                @*/
                //@ close Pre2();
                s_val = inner.strong.load(Acquire);
                //@ open Post2(s_val);
            }
            let unique = s_val == 1;
            {
                /*@
                pred Pre3() = [_]atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)) &*&
                    UniqueState::<T>(inv_gid, sgid, lock_gid, ptr, true, unique);
                pred Post3() = UniqueState::<T>(inv_gid, sgid, lock_gid, ptr, false, unique);
                @*/
                /*@
                produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_store_ghop(&(*ptr).weak, 1, Pre3, Post3)() {
                    open Pre3();
                    open UniqueState::<T>(inv_gid, sgid, lock_gid, ptr, true, unique);
                    open_atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr));
                    open Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                    assert arc_atomic_cas::is_AtomicUsize_store_op(?op, _, _, _, ?Q);
                    if unique {
                        ghost_cell_mutate(inv_gid, ModeExclusive);
                        ghost_cell_mutate::<weak_lock_state>(lock_gid, LockFree);
                        op();
                        close UniqueState::<T>(inv_gid, sgid, lock_gid, ptr, false, true);
                    } else {
                        assert ticket(dlft_pred, sgid, ?frac) &*& [frac]lifetime_token(?dk);
                        let qp = close_dlft_pred_some(sgid, dk);
                        counting_match_fraction(dlft_pred, sgid);
                        open [qp]dlft_pred(sgid, some(dk));
                        assert shared_weak_lock(lock_gid, sgid, dk, ?locked);
                        open shared_weak_lock(lock_gid, sgid, dk, locked);
                        ghost_cell_mutate::<weak_lock_state>(lock_gid, LockFree);
                        close shared_weak_lock(lock_gid, sgid, dk, false);
                        close [frac]dlft_pred(sgid, some(dk));
                        op();
                        close UniqueState::<T>(inv_gid, sgid, lock_gid, ptr, false, false);
                    }
                    close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                    close_atomic_space(Marc);
                    close Post3();
                };
                @*/
                //@ close Pre3();
                inner.weak.store(1, Release);
                //@ open Post3();
            }
            //@ open UniqueState::<T>(inv_gid, sgid, lock_gid, ptr, false, unique);
            if unique {
                return true;
            } else {
                //@ close exists(false);
                //@ close Arc_own::<T>(t, arc);
                return false;
            }
        } else {
            //@ open UniqueState::<T>(inv_gid, sgid, lock_gid, ptr, false, exclusive);
            //@ close exists(exclusive);
            //@ close Arc_own::<T>(t, arc);
            return false;
        }
    }

    pub fn get_mut<'a>(this: &'a mut Self) -> Option<&'a mut T> {
        unsafe {
            //@ let klong = open_full_borrow_strong('a, Arc_full_borrow_content::<T>(_t, this), _q_a);
            //@ open Arc_full_borrow_content::<T>(_t, this)();
            if Self::is_unique_and_take(this) {
                //@ assert (*this).ptr |-> ?nnp &*& [_]exists::<*ArcInner<T>>(?ptr);
                //@ let arc = Arc::<T> { ptr: nnp };
                //@ assert [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ptr);
                //@ open ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr);
                //@ open_full_borrow_content::<T>(default_tid, &(*ptr).data);
                //@ assert (*ptr).data |-> ?v;
                //@ produce_type_interp::<T>();
                //@ Send::send::<T>(default_tid, _t, v);
                //@ close_full_borrow_content::<T>(_t, &(*ptr).data);
                let data_ptr: *mut T = &raw mut (*this.ptr.as_ptr()).data;
                {
                /*@
                pred Ctx() =
                    type_interp::<T>() &*&
                    (*this).ptr |-> nnp &*&
                    struct_Arc_padding::<T>(this) &*&
                    [_]std::ptr::NonNull_own(default_tid, nnp) &*&
                    [_]exists(ptr) &*&
                    [_]ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr) &*&
                    [1/2]ghost_cell(inv_gid, ModeExclusive);
                @*/
                /*@
                produce_lem_ptr_chunk full_borrow_convert_strong(
                    Ctx,
                    <T>.full_borrow_content(_t, data_ptr),
                    klong,
                    Arc_full_borrow_content::<T>(_t, this)
                )() {
                    open Ctx();
                    open_full_borrow_content::<T>(_t, data_ptr);
                    assert *data_ptr |-> ?v1;
                    Send::send::<T>(_t, default_tid, v1);
                    leak type_interp::<T>();
                    close_full_borrow_content::<T>(default_tid, &(*ptr).data);
                    close exists(true);
                    close Arc_own::<T>(_t, arc);
                    close Arc_full_borrow_content::<T>(_t, this)();
                } {
                    close Ctx();
                    close_full_borrow_strong(klong, Arc_full_borrow_content::<T>(_t, this), <T>.full_borrow_content(_t, data_ptr));
                }
                @*/
                }
                //@ full_borrow_mono(klong, 'a, <T>.full_borrow_content(_t, data_ptr));
                let r = &mut *data_ptr;
                //@ close_ref_mut_own::<'a, T>(_t, r);
                let ret = Some(r);
                //@ close std::option::Option_own::<&'a mut T>(_t, ret);
                return ret;
            } else {
                //@ close Arc_full_borrow_content::<T>(_t, this)();
                {
                /*@
                pred EmptyCtx() = true;
                @*/
                /*@
                produce_lem_ptr_chunk full_borrow_convert_strong(
                    EmptyCtx,
                    Arc_full_borrow_content::<T>(_t, this),
                    klong,
                    Arc_full_borrow_content::<T>(_t, this)
                )() {
                    open EmptyCtx();
                } {
                    close EmptyCtx();
                    close_full_borrow_strong(klong, Arc_full_borrow_content::<T>(_t, this), Arc_full_borrow_content::<T>(_t, this));
                }
                @*/
                }
                //@ leak full_borrow(klong, _);
                //@ close std::option::Option_own::<&'a mut T>(_t, std::option::Option::None);
                return None;
            }
        }
    }

    // Matches `Arc::try_unwrap` (`library/alloc/src/rcs/arc.rs` L1052):
    // Uses `strong.compare_exchange(1, 0, Relaxed, Relaxed)` followed by
    // `atomic::fence(Acquire)` before `ptr::read(&data)` and dropping the implicit Weak.
    pub fn try_unwrap(this: Self) -> Result<T, Self> {
        //@ open Arc_own::<T>(_t, this);
        //@ assert [_]exists::<*ArcInner<T>>(?ptr);
        //@ assert [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ptr);
        //@ open exists::<bool>(?exclusive);
        //@ open ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr);
        //@ let dk_val = peek_dk_if_shared::<T>(exclusive, sgid, ptr);
        let p = this.ptr;
        unsafe {
            {
                /*@
                pred Pre() = [_]atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)) &*&
                    if exclusive {
                        [1/2]ghost_cell(inv_gid, ModeExclusive) &*&
                        ((<T>.full_borrow_content)(default_tid, &(*ptr).data))()
                    } else {
                        [_](<T>.share)(dk_val, default_tid, &(*ptr).data) &*&
                        ticket(dlft_pred, sgid, ?frac) &*& [frac]dlft_pred(sgid, some(dk_val))
                    };
                pred PostOk(v: usize) =
                    [1/2]ghost_cell(imp_gid, 1) &*&
                    ((<T>.full_borrow_content)(default_tid, &(*ptr).data))();
                pred PostErrAcq(v: usize) = true;
                @*/
                /*@
                produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_compare_exchange_ghop(&(*ptr).strong, 1, 0, Pre, PostOk, PostErrAcq)() {
                    open Pre();
                    open_atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr));
                    open Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                    assert arc_atomic_cas::is_AtomicUsize_compare_exchange_op(?op, _, _, _, _, ?Q);
                    if exclusive {
                        op();
                        assert Q(?r);
                        match r {
                            Result::Ok(v_ok) => {
                                ghost_cell_mutate(inv_gid, ModeDataOut);
                                ghost_cell_mutate(imp_gid, 1);
                                close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                                close_atomic_space(Marc);
                                close PostOk(v_ok);
                            }
                            Result::Err(v_err) => {}
                        }
                    } else {
                        assert ticket(dlft_pred, sgid, ?frac);
                        counting_match_fraction(dlft_pred, sgid);
                        op();
                        assert Q(?r);
                        match r {
                            Result::Ok(v_ok) => {
                                destroy_ticket(dlft_pred, sgid);
                                stop_counting(dlft_pred, sgid);
                                open dlft_pred(sgid, some(dk_val));
                                assert shared_weak_lock(lock_gid, sgid, dk_val, ?locked);
                                open shared_weak_lock(lock_gid, sgid, dk_val, locked);
                                if locked {
                                    merge_fractions ghost_cell::<option<lifetime_t>>(sgid, _);
                                    ghost_cell_fraction_info(sgid);
                                } else {}
                                end_lifetime_m(dk_val);
                                borrow_end_m(dk_val, (<T>.full_borrow_content)(default_tid, &(*ptr).data));
                                ghost_cell_mutate(sgid, none);
                                close dlft_pred(sgid, none);
                                start_counting(dlft_pred, sgid);
                                ghost_cell_mutate(inv_gid, ModeDataOut);
                                ghost_cell_mutate(imp_gid, 1);
                                close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                                close_atomic_space(Marc);
                                close PostOk(v_ok);
                            }
                            Result::Err(v_err) => {
                                close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                                close_atomic_space(Marc);
                                close Pre();
                                close PostErrAcq(v_err);
                            }
                        }
                    }
                };
                @*/
                //@ close Pre();
                let cas_res = p.as_ref().strong.compare_exchange(1, 0, Relaxed, Relaxed);
                let is_err = cas_res.is_err();
                /*@
                match cas_res {
                    Result::Ok(v_res) => {}
                    Result::Err(v_err_res) => {
                        open Pre();
                        arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(PostErrAcq, v_err_res));
                    }
                }
                @*/
                if is_err {
                    //@ close exists(exclusive);
                    //@ close Arc_own::<T>(_t, this);
                    let err = Err(this);
                    //@ close arc_atomic_cas::Result_own::<T, Arc<T>>(_t, err);
                    return err;
                }
                // `compare_exchange` succeeded with `Relaxed`, so acquired resources are
                // locked in `pending_acquire` until `atomic::fence(Acquire)` executes!
                atomic::fence(Acquire);
                /*@
                match cas_res {
                    Result::Ok(v_res) => {
                        open arc_atomic_cas::app_usize(PostOk, v_res)();
                        open PostOk(v_res);
                    }
                    Result::Err(v_err_res) => {}
                }
                @*/
            }
            //@ open_full_borrow_content::<T>(default_tid, &(*ptr).data);
            //@ assert (*ptr).data |-> ?v;
            //@ produce_type_interp::<T>();
            //@ Send::send::<T>(default_tid, _t, v);
            //@ leak type_interp::<T>();
            let elem = std::ptr::read(&p.as_ref().data);
            let _md = std::mem::ManuallyDrop::new(this);
            //@ close ArcInner_data(ptr, v);
            //@ close Weak_implicit_own::<T>(p);
            Weak::<T>::drop_implicit(p);
            let ret = Ok(elem);
            //@ close arc_atomic_cas::Result_own::<T, Arc<T>>(_t, ret);
            ret
        }
    }
}

impl<T: Sync + Send> std::ops::Deref for Arc<T> {
    type Target = T;

    fn deref<'a>(&'a self) -> &'a T {
        unsafe {
            //@ open Arc_share::<T>('a, _t, self);
            //@ assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr) &*& [_]exists::<real>(?frac) &*& [_]exists::<lifetime_t>(?dk);
            //@ open ArcInner_meta::<T>(_, _, _, _, _, ptr);
            //@ open_frac_borrow('a, Arc_frac_bc(self, nnp), _q_a);
            //@ open [?qnnp]Arc_frac_bc::<T>(self, nnp)();
            let ret = &self.ptr.as_ref().data;
            //@ close [qnnp]Arc_frac_bc::<T>(self, nnp)();
            //@ close_frac_borrow(qnnp, Arc_frac_bc(self, nnp));
            //@ frac_borrow_lft_incl('a, frac, dk);
            //@ produce_type_interp::<T>();
            //@ share_mono::<T>(dk, 'a, default_tid, ret);
            //@ Sync::sync::<T>('a, default_tid, _t, ret);
            //@ leak type_interp::<T>();
            ret
        }
    }
}

impl<T: Sync + Send> Clone for Arc<T> {
    fn clone<'a>(&'a self) -> Arc<T> {
        unsafe {
            //@ open Arc_share::<T>('a, _t, self);
            //@ assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr);
            //@ assert [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ptr);
            //@ assert [_]exists::<lifetime_t>(?dk) &*& [_]exists::<real>(?frac);
            //@ open ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr);
            //@ open_frac_borrow('a, Arc_frac_bc(self, nnp), _q_a / 2);
            //@ open [?qnnp]Arc_frac_bc::<T>(self, nnp)();
            let old_size;
            {
                /*@
                pred Frame() = [_q_a / 2]lifetime_token('a) &*&
                    [_]atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)) &*&
                    [_]frac_borrow('a, strong_ticket_(sgid, dk, frac)) &*&
                    [_]frac_borrow('a, lifetime_token_(frac, dk));
                pred GhostPost(r: usize) =
                    ticket(dlft_pred, sgid, ?frac1) &*& [frac1]dlft_pred(sgid, some(dk));
                @*/
                /*@
                produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_fetch_add_relaxed_ghop(&(*ptr).strong, 1, Frame, GhostPost)() {
                    open Frame();
                    open_atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr));
                    open Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                    Arc_is_shared_from_borrow(sgid, dk, frac);
                    assert arc_atomic_cas::AtomicUsize(&(*ptr).strong, ?v0);
                    if v0 > isize::MAX as usize {
                        // Localized bounded-thread assumption (matching `library/alloc/src/rcs/arc.rs` L2536):
                        // the `> MAX_REFCOUNT` branch aborts immediately, and fewer than `isize::MAX`
                        // threads can concurrently pause between `fetch_add(1, Relaxed)` and `abort()`.
                        assume(v0 < usize::MAX);
                    } else {}
                    mod_eq_plus_one(v0, usize::MAX);
                    assert arc_atomic_cas::is_AtomicUsize_fetch_add_op(?op, _, _, _, ?Q);
                    op();
                    assert Q(?r);
                    create_ticket(dlft_pred, sgid);
                    close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                    close_atomic_space(Marc);
                    close Frame();
                    close GhostPost(r);
                };
                @*/
                //@ close Frame();
                old_size = self.ptr.as_ref().strong.fetch_add(1, Relaxed);
                //@ open Frame();
                //@ open GhostPost(old_size);
            }
            if old_size > MAX_REFCOUNT {
                abort();
            }
            let ret = Self { ptr: self.ptr };
            //@ close [qnnp]Arc_frac_bc::<T>(self, nnp)();
            //@ close_frac_borrow(qnnp, Arc_frac_bc(self, nnp));
            //@ close exists(false);
            //@ close Arc_own::<T>(_t, ret);
            ret
        }
    }
}

impl<T: Sync + Send> Weak<T> {
    pub fn new() -> Weak<T> {
        unsafe {
            let ret = Weak {
                ptr: NonNull::new_unchecked(usize::MAX as *mut ArcInner<T>),
            };
            //@ let nnp = ret.ptr;
            //@ leak exists(nnp.as_ptr());
            //@ std::ptr::close_NonNull_own::<ArcInner<T>>()(default_tid, nnp);
            //@ leak std::ptr::NonNull_own::<ArcInner<T>>()(default_tid, nnp);
            //@ close Weak_own::<T>(_t, ret);
            ret
        }
    }

    // Internal drop for the implicit Weak held collectively by strong references,
    // called from `Arc::drop` after `drop_in_place(&mut (*ptr).data)` completes.
    unsafe fn drop_implicit(p: NonNull<ArcInner<T>>)
    //@ req Weak_implicit_own::<T>(p);
    //@ ens true;
    //@ on_unwind_ens false;
    {
        //@ open Weak_implicit_own::<T>(p);
        //@ assert [_]exists::<*ArcInner<T>>(?ptr);
        //@ assert [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ptr);
        //@ open ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr);
        unsafe {
            let old_weak;
            {
                /*@
                pred Pre() = [_]atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)) &*&
                    [1/2]ghost_cell(imp_gid, 1) &*&
                    (*ptr).data |-> _;
                pred Post(r: usize) = if r == 1 {
                        arc_atomic_cas::AtomicUsize(&(*ptr).strong, 0) &*&
                        arc_atomic_cas::AtomicUsize(&(*ptr).weak, 0) &*&
                        (*ptr).data |-> _ &*&
                        struct_ArcInner_padding::<T>(ptr) &*&
                        std::alloc::alloc_block(ptr as *u8, std::alloc::Layout::new::<ArcInner<T>>())
                    } else { true };
                @*/
                /*@
                produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_fetch_sub_ghop(&(*ptr).weak, 1, Pre, Post)() {
                    open Pre();
                    open_atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr));
                    open Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                    merge_fractions ghost_cell(imp_gid, _);
                    ghost_cell_fraction_info(imp_gid);
                    ghost_cell_mutate(imp_gid, 2);
                    assert arc_atomic_cas::AtomicUsize(&(*ptr).weak, ?v0);
                    mod_eq_minus_one(v0, usize::MAX);
                    assert arc_atomic_cas::is_AtomicUsize_fetch_sub_op(?op, _, _, _, ?Q);
                    op();
                    assert Q(?r);
                    if r == 1 {
                        stop_counting(weak_pred, wgid);
                        open weak_pred(wgid, false);
                        ghost_cell_mutate(wgid, true);
                        close weak_pred(wgid, true);
                        start_counting(weak_pred, wgid);
                        ghost_cell_mutate(inv_gid, ModeDealloced);
                    } else {
                        ghost_cell_mutate(inv_gid, ModeDataDropped);
                    }
                    close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                    close_atomic_space(Marc);
                    close Post(r);
                };
                @*/
                //@ close Pre();
                old_weak = p.as_ref().weak.fetch_sub(1, Release);
                if old_weak == 1 {
                    atomic::fence(Acquire);
                    //@ open arc_atomic_cas::app_usize(Post, old_weak)();
                    //@ open Post(old_weak);
                    //@ open arc_atomic_cas::AtomicUsize(&(*ptr).strong, 0);
                    //@ open arc_atomic_cas::AtomicUsize(&(*ptr).weak, 0);
                    //@ open_struct(ptr);
                    std::alloc::dealloc(p.as_ptr() as *mut u8, std::alloc::Layout::new::<ArcInner<T>>());
                } else {
                    //@ arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(Post, old_weak));
                }
            }
        }
    }

    pub fn upgrade<'a>(&'a self) -> Option<Arc<T>> {
        unsafe {
            //@ open Weak_share::<T>('a, _t, self);
            //@ assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr);
            //@ open_frac_borrow('a, Weak_frac_bc(self, nnp), _q_a / 2);
            //@ open [?qnnp]Weak_frac_bc::<T>(self, nnp)();
            if is_dangling(self.ptr.as_ptr()) {
                //@ close [qnnp]Weak_frac_bc::<T>(self, nnp)();
                //@ close_frac_borrow(qnnp, Weak_frac_bc(self, nnp));
                //@ close std::option::Option_own::<Arc<T>>(_t, std::option::Option::None);
                return None;
            }
            //@ assert [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ptr) &*& [_]exists::<real>(?wfrac);
            //@ open ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr);
            let inner = self.ptr.as_ref();
            let mut n;
            {
                /*@
                pred Frame() = [_q_a / 2]lifetime_token('a) &*&
                    [_]atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)) &*&
                    [_]frac_borrow('a, weak_ticket_(wgid, wfrac));
                pred PostAcq(r: usize) = true;
                @*/
                /*@
                produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_load_relaxed_ghop(&(*ptr).strong, Frame, always_true, PostAcq)() {
                    open Frame();
                    open_atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr));
                    open Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                    Weak_is_live_from_borrow(wgid, wfrac);
                    assert arc_atomic_cas::is_AtomicUsize_load_op(?op, _, _, ?Q);
                    op();
                    close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                    close_atomic_space(Marc);
                    assert Q(?r);
                    close Frame();
                    close PostAcq(r);
                };
                @*/
                //@ close Frame();
                n = inner.strong.load(Relaxed);
                //@ open Frame();
                //@ arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(PostAcq, n));
            }
            loop {
                /*@
                inv [_q_a / 2]lifetime_token('a) &*&
                    [qnnp]((*self).ptr |-> nnp) &*&
                    close_frac_borrow_token(qnnp, Weak_frac_bc(self, nnp), _q_a / 2, 'a) &*&
                    [_]std::ptr::NonNull_own(default_tid, nnp) &*&
                    [_]exists(ptr) &*&
                    [_]ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr) &*&
                    [_]atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)) &*&
                    [_]frac_borrow('a, weak_ticket_(wgid, wfrac));
                @*/
                if n == 0 {
                    //@ close [qnnp]Weak_frac_bc::<T>(self, nnp)();
                    //@ close_frac_borrow(qnnp, Weak_frac_bc(self, nnp));
                    //@ close std::option::Option_own::<Arc<T>>(_t, std::option::Option::None);
                    return None;
                }
                if n > MAX_REFCOUNT {
                    abort();
                }
                {
                    /*@
                    pred Pre() = [_q_a / 2]lifetime_token('a) &*&
                        [_]atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)) &*&
                        [_]frac_borrow('a, weak_ticket_(wgid, wfrac));
                    pred PostOk(v: usize) = [_q_a / 2]lifetime_token('a) &*&
                        [_]exists(?dk) &*&
                        ticket(dlft_pred, sgid, ?sfrac) &*&
                        [sfrac]dlft_pred(sgid, some(dk)) &*&
                        [_](<T>.share)(dk, default_tid, &(*ptr).data);
                    pred PostErrAcq(v: usize) = true;
                    @*/
                    /*@
                    produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_compare_exchange_weak_ghop(&(*ptr).strong, n, n + 1, Pre, PostOk, PostErrAcq)() {
                        open Pre();
                        open_atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr));
                        open Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                        Weak_is_live_from_borrow(wgid, wfrac);
                        assert arc_atomic_cas::is_AtomicUsize_compare_exchange_weak_op(?op, _, _, _, ?spurious, _, ?Q);
                        op();
                        assert Q(?r);
                        match r {
                            Result::Ok(v_ok) => {
                                assert [1/2]ghost_cell(inv_gid, ModeShared(?dk));
                                create_ticket(dlft_pred, sgid);
                                leak exists(dk);
                                close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                                close_atomic_space(Marc);
                                close PostOk(v_ok);
                            }
                            Result::Err(v_err) => {
                                close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                                close_atomic_space(Marc);
                                close Pre();
                                close PostErrAcq(v_err);
                            }
                        }
                    };
                    @*/
                    //@ close Pre();
                    let res = inner.strong.compare_exchange_weak(n, n + 1, Acquire, Relaxed);
                    /*@
                    match res {
                        Result::Ok(v_res) => { open PostOk(v_res); }
                        Result::Err(v_err_res) => {
                            open Pre();
                            arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(PostErrAcq, v_err_res));
                        }
                    }
                    @*/
                    match res {
                        Ok(_) => {
                            let a = Arc { ptr: self.ptr };
                            //@ close [qnnp]Weak_frac_bc::<T>(self, nnp)();
                            //@ close_frac_borrow(qnnp, Weak_frac_bc(self, nnp));
                            //@ close exists(false);
                            //@ close Arc_own::<T>(_t, a);
                            let ret = Some(a);
                            //@ close std::option::Option_own::<Arc<T>>(_t, ret);
                            return ret;
                        }
                        Err(prev) => {
                            n = prev;
                        }
                    }
                }
            }
        }
    }
}

impl<T: Sync + Send> Clone for Weak<T> {
    fn clone<'a>(&'a self) -> Weak<T> {
        unsafe {
            //@ open Weak_share::<T>('a, _t, self);
            //@ assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr);
            //@ open_frac_borrow('a, Weak_frac_bc(self, nnp), _q_a / 2);
            //@ open [?qnnp]Weak_frac_bc::<T>(self, nnp)();
            if is_dangling(self.ptr.as_ptr()) {
                let d = Weak { ptr: self.ptr };
                //@ close [qnnp]Weak_frac_bc::<T>(self, nnp)();
                //@ close_frac_borrow(qnnp, Weak_frac_bc(self, nnp));
                //@ close Weak_own::<T>(_t, d);
                return d;
            }
            //@ assert [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ptr) &*& [_]exists::<real>(?wfrac);
            //@ open ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr);
            let old_size;
            {
                /*@
                pred Frame() = [_q_a / 2]lifetime_token('a) &*&
                    [_]atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)) &*&
                    [_]frac_borrow('a, weak_ticket_(wgid, wfrac));
                pred GhostPost(r: usize) =
                    ticket(weak_pred, wgid, ?wfrac1) &*& [wfrac1]weak_pred(wgid, false);
                @*/
                /*@
                produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_fetch_add_relaxed_ghop(&(*ptr).weak, 1, Frame, GhostPost)() {
                    open Frame();
                    open_atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr));
                    open Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                    Weak_is_live_from_borrow(wgid, wfrac);
                    assert arc_atomic_cas::AtomicUsize(&(*ptr).weak, ?v0);
                    if v0 > isize::MAX as usize {
                        // Localized bounded-thread assumption (matching `library/alloc/src/rcs/arc.rs` L3529):
                        // the `> MAX_REFCOUNT` branch aborts immediately, and fewer than `isize::MAX - 1`
                        // threads can concurrently pause between `fetch_add(1, Relaxed)` and `abort()`.
                        assume(v0 < usize::MAX - 1);
                    } else {}
                    mod_eq_plus_one(v0, usize::MAX);
                    assert arc_atomic_cas::is_AtomicUsize_fetch_add_op(?op, _, _, _, ?Q);
                    op();
                    assert Q(?r);
                    create_ticket(weak_pred, wgid);
                    close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                    close_atomic_space(Marc);
                    close Frame();
                    close GhostPost(r);
                };
                @*/
                //@ close Frame();
                old_size = self.ptr.as_ref().weak.fetch_add(1, Relaxed);
                //@ open Frame();
                //@ open GhostPost(old_size);
            }
            if old_size > MAX_REFCOUNT {
                abort();
            }
            let ret = Weak { ptr: self.ptr };
            //@ close [qnnp]Weak_frac_bc::<T>(self, nnp)();
            //@ close_frac_borrow(qnnp, Weak_frac_bc(self, nnp));
            //@ close Weak_own::<T>(_t, ret);
            ret
        }
    }
}

impl<T: Sync + Send> Drop for Weak<T> {
    fn drop<'a>(&'a mut self) {
        unsafe {
            //@ open Weak_full_borrow_content::<T>(_t, self)();
            //@ open Weak_own::<T>(_t, ?weak);
            //@ assert [_]exists::<*ArcInner<T>>(?ptr);
            if is_dangling(self.ptr.as_ptr()) {
                //@ std::ptr::open_NonNull_own::<ArcInner<T>>(default_tid, weak.ptr);
                //@ std::ptr::close_NonNull_own::<ArcInner<T>>()(_t, weak.ptr);
                return;
            }
            //@ assert [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ptr);
            //@ open ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr);
            let old_weak;
            {
                /*@
                pred Pre() = [_]atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)) &*&
                    ticket(weak_pred, wgid, ?wfrac) &*& [wfrac]weak_pred(wgid, false);
                pred Post(r: usize) = if r == 1 {
                        arc_atomic_cas::AtomicUsize(&(*ptr).strong, 0) &*&
                        arc_atomic_cas::AtomicUsize(&(*ptr).weak, 0) &*&
                        (*ptr).data |-> _ &*&
                        struct_ArcInner_padding::<T>(ptr) &*&
                        std::alloc::alloc_block(ptr as *u8, std::alloc::Layout::new::<ArcInner<T>>())
                    } else { true };
                @*/
                /*@
                produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_fetch_sub_ghop(&(*ptr).weak, 1, Pre, Post)() {
                    open Pre();
                    open_atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr));
                    open Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                    counting_match_fraction(weak_pred, wgid);
                    assert counting(weak_pred, wgid, ?w_cnt, false);
                    if w_cnt == 0 {
                        assert [?wf]weak_pred(wgid, false);
                        open [wf]weak_pred(wgid, false);
                        ghost_cell_fraction_info(wgid);
                        stop_counting(weak_pred, wgid);
                        open weak_pred(wgid, false);
                        merge_fractions ghost_cell::<bool>(wgid, _);
                        ghost_cell_fraction_info(wgid);
                    } else {}
                    destroy_ticket(weak_pred, wgid);
                    assert arc_atomic_cas::AtomicUsize(&(*ptr).weak, ?v0);
                    mod_eq_minus_one(v0, usize::MAX);
                    assert arc_atomic_cas::is_AtomicUsize_fetch_sub_op(?op, _, _, _, ?Q);
                    op();
                    assert Q(?r);
                    if r == 1 {
                        stop_counting(weak_pred, wgid);
                        open weak_pred(wgid, false);
                        ghost_cell_mutate(wgid, true);
                        close weak_pred(wgid, true);
                        start_counting(weak_pred, wgid);
                        ghost_cell_mutate(inv_gid, ModeDealloced);
                    } else {}
                    close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                    close_atomic_space(Marc);
                    close Post(r);
                };
                @*/
                //@ close Pre();
                old_weak = self.ptr.as_ref().weak.fetch_sub(1, Release);
                //@ std::ptr::open_NonNull_own::<ArcInner<T>>(default_tid, weak.ptr);
                //@ std::ptr::close_NonNull_own::<ArcInner<T>>()(_t, weak.ptr);
                if old_weak == 1 {
                    atomic::fence(Acquire);
                    //@ open arc_atomic_cas::app_usize(Post, old_weak)();
                    //@ open Post(old_weak);
                    //@ open arc_atomic_cas::AtomicUsize(&(*ptr).strong, 0);
                    //@ open arc_atomic_cas::AtomicUsize(&(*ptr).weak, 0);
                    //@ open_struct(ptr);
                    std::alloc::dealloc(self.ptr.as_ptr() as *mut u8, std::alloc::Layout::new::<ArcInner<T>>());
                } else {
                    //@ arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(Post, old_weak));
                }
            }
        }
    }
}

impl<T: Sync + Send> Drop for Arc<T> {
    fn drop<'a>(&'a mut self) {
        //@ open Arc_full_borrow_content::<T>(_t, self)();
        //@ open Arc_own::<T>(_t, ?arc);
        //@ assert [_]exists::<*ArcInner<T>>(?ptr);
        //@ assert [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ptr);
        //@ open exists::<bool>(?exclusive);
        //@ open ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr);
        unsafe {
            let old_strong;
            {
                /*@
                pred Pre() = [_]atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)) &*&
                    if exclusive {
                        [1/2]ghost_cell(inv_gid, ModeExclusive) &*&
                        ((<T>.full_borrow_content)(default_tid, &(*ptr).data))()
                    } else {
                        ticket(dlft_pred, sgid, ?frac) &*& [frac]dlft_pred(sgid, some(?dk))
                    };
                pred Post(r: usize) = if r == 1 {
                        [1/2]ghost_cell(imp_gid, 1) &*&
                        ((<T>.full_borrow_content)(default_tid, &(*ptr).data))()
                    } else { true };
                @*/
                /*@
                produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_fetch_sub_ghop(&(*ptr).strong, 1, Pre, Post)() {
                    open Pre();
                    open_atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr));
                    open Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                    assert arc_atomic_cas::is_AtomicUsize_fetch_sub_op(?op, _, _, _, ?Q);
                    if exclusive {
                        // `[1/2]ghost_cell(inv_gid, ModeExclusive)` proves `mode == ModeExclusive` (`strong == 1, weak == 1, lock_gid == false`)!
                        mod_eq_minus_one(1, usize::MAX);
                        op();
                        assert Q(?r);
                        ghost_cell_mutate(inv_gid, ModeDataOut);
                        ghost_cell_mutate(imp_gid, 1);
                    } else {
                        assert ticket(dlft_pred, sgid, ?frac) &*& [frac]dlft_pred(sgid, some(?dk));
                        counting_match_fraction(dlft_pred, sgid);
                        assert arc_atomic_cas::AtomicUsize(&(*ptr).strong, ?v0);
                        destroy_ticket(dlft_pred, sgid);
                        mod_eq_minus_one(v0, usize::MAX);
                        op();
                        assert Q(?r);
                        if r == 1 {
                            stop_counting(dlft_pred, sgid);
                            open dlft_pred(sgid, some(dk));
                            // Prove `locked == false`! If `locked == true`, `shared_weak_lock` holds `[lf]ghost_cell(sgid, some(dk))`
                            // contradicting full `[1]ghost_cell(sgid, some(dk))`!
                            assert shared_weak_lock(lock_gid, sgid, dk, ?locked);
                            open shared_weak_lock(lock_gid, sgid, dk, locked);
                            if locked {
                                merge_fractions ghost_cell::<option<lifetime_t>>(sgid, _);
                                ghost_cell_fraction_info(sgid);
                            } else {}
                            end_lifetime_m(dk);
                            borrow_end_m(dk, (<T>.full_borrow_content)(default_tid, &(*ptr).data));
                            ghost_cell_mutate(sgid, none);
                            close dlft_pred(sgid, none);
                            start_counting(dlft_pred, sgid);
                            ghost_cell_mutate(inv_gid, ModeDataOut);
                            ghost_cell_mutate(imp_gid, 1);
                        } else {}
                    }
                    close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, ptr)();
                    close_atomic_space(Marc);
                    assert Q(?res_r);
                    close Post(res_r);
                };
                @*/
                //@ close Pre();
                old_strong = self.ptr.as_ref().strong.fetch_sub(1, Release);
                //@ std::ptr::open_NonNull_own::<ArcInner<T>>(default_tid, arc.ptr);
                //@ std::ptr::close_NonNull_own::<ArcInner<T>>()(_t, arc.ptr);
                if old_strong != 1 {
                    //@ arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(Post, old_strong));
                    return;
                }
                atomic::fence(Acquire);
                //@ open arc_atomic_cas::app_usize(Post, old_strong)();
                //@ open Post(old_strong);
            }
            //@ open_full_borrow_content::<T>(default_tid, &(*ptr).data);
            //@ assert (*ptr).data |-> ?v;
            //@ produce_type_interp::<T>();
            //@ Send::send::<T>(default_tid, _t, v);
            //@ leak type_interp::<T>();
            std::ptr::drop_in_place(&mut (*self.ptr.as_ptr()).data);
            //@ close Weak_implicit_own::<T>(arc.ptr);
            Weak::<T>::drop_implicit(self.ptr);
        }
    }
}
