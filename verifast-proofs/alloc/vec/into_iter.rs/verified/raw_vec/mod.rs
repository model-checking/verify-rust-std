#![unstable(feature = "raw_vec_internals", reason = "unstable const warnings", issue = "none")]
#![cfg_attr(test, allow(dead_code))]

//@ use std::num::{niche_types::UsizeNoHighBit, NonZero};
//@ use std::mem::Alignment;
//@ use std::ptr::{NonNull, NonNull_ptr, Unique};
//@ use std::alloc::{Layout, alloc_id_t, Allocator, alloc_block_in};
//@ use std::option::Option;

// Note: This module is also included in the alloctests crate using #[path] to
// run the tests. See the comment there for an explanation why this is the case.

use core::marker::{Destruct, PhantomData};
use core::mem::{Alignment, ManuallyDrop, MaybeUninit, SizedTypeProperties};
use core::panic::UnwindSafe;
use core::ptr::{self, NonNull};
use core::{cmp, hint};

#[cfg(not(no_global_oom_handling))]
use crate::alloc::handle_alloc_error;
use crate::alloc::{Allocator, Global, Layout};
use crate::boxed::Box;
use crate::collections::TryReserveError;
use crate::collections::TryReserveErrorKind::*;

//@ use collections::{TryReserveError, TryReserveErrorKind};

#[cfg(test)]
mod tests;

/*@

lem mul_zero(x: i32, y: i32)
    req 0 <= x &*& 0 <= y;
    ens (x * y == 0) == (x == 0 || y == 0);
{
    if x == 0 {
        if y == 0 {
        } else {
        }
    } else {
        if y == 0 {
        } else {
            mul_mono_l(1, y, x);
        }
    }
}

@*/

// One central function responsible for reporting capacity overflows. This'll
// ensure that the code generation related to these panics is minimal as there's
// only one location which panics rather than a bunch throughout the module.
#[cfg(not(no_global_oom_handling))]
#[cfg_attr(not(panic = "immediate-abort"), inline(never))]
const fn capacity_overflow() -> !
//@ req thread_token(?t);
//@ ens false;
//@ on_unwind_ens thread_token(t);
{
    panic!("capacity overflow");
}

enum AllocInit {
    /// The contents of the new memory are uninitialized.
    Uninitialized,
    #[cfg(not(no_global_oom_handling))]
    /// The new memory is guaranteed to be zeroed.
    Zeroed,
}

type Cap = core::num::niche_types::UsizeNoHighBit;

//@ fix Cap::new(n: usize) -> UsizeNoHighBit { UsizeNoHighBit::new(n) }

const ZERO_CAP: Cap = unsafe { Cap::new_unchecked(0) };

/// `Cap(cap)`, except if `T` is a ZST then `Cap::ZERO`.
///
/// # Safety: cap must be <= `isize::MAX`.
const unsafe fn new_cap<T>(cap: usize) -> Cap
//@ req std::mem::size_of::<T>() == 0 || cap <= isize::MAX;
//@ ens result == if std::mem::size_of::<T>() == 0 { Cap::new(0) } else { Cap::new(cap) };
//@ on_unwind_ens false;
{
    if T::IS_ZST { ZERO_CAP } else { unsafe { Cap::new_unchecked(cap) } }
}

/// A low-level utility for more ergonomically allocating, reallocating, and deallocating
/// a buffer of memory on the heap without having to worry about all the corner cases
/// involved. This type is excellent for building your own data structures like Vec and VecDeque.
/// In particular:
///
/// * Produces `NonNull::dangling()` on zero-sized types.
/// * Produces `NonNull::dangling()` on zero-length allocations.
/// * Avoids freeing `NonNull::dangling()`.
/// * Catches all overflows in capacity computations (promotes them to "capacity overflow" panics).
/// * Guards against 32-bit systems allocating more than `isize::MAX` bytes.
/// * Provides niches for capacities greater than `isize::MAX`.
/// * Guards against overflowing your length.
/// * Calls `handle_alloc_error` for fallible allocations.
/// * Implements `Send`, `Sync` and `UnwindSafe` iff `(T, A)` does.
/// * Carries `PhantomData<T>` for auto trait and `may_dangle` correctness.
/// * Uses the excess returned from the allocator to use the largest available capacity.
///
/// This type does not in anyway inspect the memory that it manages. When dropped it *will*
/// free its memory, but it *won't* try to drop its contents. It is up to the user of `RawVec`
/// to handle the actual things *stored* inside of a `RawVec`.
///
/// Note that the excess of a zero-sized types is always infinite, so `capacity()` always returns
/// `usize::MAX`. This means that you need to be careful when round-tripping this type with a
/// `Box<[T]>`, since `capacity()` won't yield the length.
#[allow(missing_debug_implementations)]
pub(crate) struct RawVec<T, A: Allocator = Global> {
    inner: RawVecInner<A>,
    _marker: PhantomData<T>,
}

/// Like a `RawVec`, but only generic over the allocator, not the type.
///
/// As such, all the methods need the layout passed-in as a parameter.
///
/// Having this separation reduces the amount of code we need to monomorphize,
/// as most operations don't need the actual type, just its layout.
#[allow(missing_debug_implementations)]
struct RawVecInner<A: Allocator = Global> {
    ptr: NonNull<u8>,
    /// Never used for ZSTs; it's `capacity()`'s responsibility to return usize::MAX in that case.
    ///
    /// # Safety
    ///
    /// `cap` must be in the `0..=isize::MAX` range.
    cap: Cap,
    alloc: A,
}

// FIXME: Consider moving these impls to `RawVec`, once #162850 is resolved.
unsafe impl<A: Allocator + Send> Send for RawVecInner<A> {}
unsafe impl<A: Allocator + Sync> Sync for RawVecInner<A> {}
impl<A: Allocator + UnwindSafe> UnwindSafe for RawVecInner<A> {}

/*@

fix logical_capacity(cap: UsizeNoHighBit, elem_size: usize) -> usize {
    if elem_size == 0 { usize::MAX } else { cap.as_inner() }
}

pred RawVecInner<A>(t: thread_id_t, self: RawVecInner<A>, elemLayout: Layout, alloc_id: alloc_id_t, ptr: *u8, capacity: usize) =
    Allocator(t, self.alloc, alloc_id) &*&
    capacity == logical_capacity(self.cap, elemLayout.size()) &*&
    ptr == self.ptr.as_ptr() &*&
    ptr as usize % elemLayout.align() == 0 &*&
    pointer_within_limits(ptr) == true &*&
    elemLayout.repeat(capacity) == some(pair(?allocLayout, ?stride)) &*&
    if capacity * elemLayout.size() == 0 {
        true
    } else {
        alloc_block_in(alloc_id, ptr, allocLayout)
    };

pred_ctor RawVecInner_full_borrow_content_<A>(t: thread_id_t, l: *RawVecInner<A>, elemLayout: Layout, alloc_id: alloc_id_t, ptr: *u8, capacity: usize)() =
    *l |-> ?self_ &*& RawVecInner(t, self_, elemLayout, alloc_id, ptr, capacity);

pred RawVecInner_full_borrow<A>(k: lifetime_t, t: thread_id_t, l: *RawVecInner<A>, elemLayout: Layout, alloc_id: alloc_id_t, ptr: *u8, capacity: usize) =
    full_borrow(k, RawVecInner_full_borrow_content_(t, l, elemLayout, alloc_id, ptr, capacity));

lem RawVecInner_send_<A>(t1: thread_id_t)
    req type_interp::<A>() &*& is_Send(typeid(A)) == true &*& RawVecInner::<A>(?t0, ?self_, ?elemLayout, ?alloc_id, ?ptr, ?capacity);
    ens type_interp::<A>() &*& RawVecInner::<A>(t1, self_, elemLayout, alloc_id, ptr, capacity);
{
    open RawVecInner(t0, self_, elemLayout, alloc_id, ptr, capacity);
    std::alloc::Allocator_send(t1, self_.alloc);
    close RawVecInner(t1, self_, elemLayout, alloc_id, ptr, capacity);
}

pred RawVecInner0<A>(self: RawVecInner<A>, elemLayout: Layout, ptr: *u8, capacity: usize) =
    capacity == logical_capacity(self.cap, elemLayout.size()) &*&
    ptr == self.ptr.as_ptr() &*&
    ptr as usize % elemLayout.align() == 0 &*&
    pointer_within_limits(ptr) == true &*&
    elemLayout.repeat(capacity) == some(pair(?allocLayout, ?stride));

pred<A> <RawVecInner<A>>.own(t, self_) =
    <A>.own(t, self_.alloc) &*&
    RawVecInner0(self_, ?elemLayout, ?ptr, ?capacity);

lem RawVecInner_drop<A>()
    req RawVecInner_own::<A>(?_t, ?_v);
    ens std::num::niche_types::UsizeNoHighBit_own(_t, _v.cap) &*& <A>.own(_t, _v.alloc);
{
    open RawVecInner_own::<A>(_t, _v);
    open RawVecInner0(_, _, _, _);
    std::num::niche_types::close_UsizeNoHighBit_own(_t, _v.cap);
}

pred raw_geometry<A>(r: RawVecInner<A>, layout: std::alloc::Layout) =
    r.ptr.as_ptr() as usize % layout.align() == 0 &*&
    pointer_within_limits(r.ptr.as_ptr()) == true &*&
    layout.repeat(if layout.size() == 0 { usize::MAX } else { r.cap.as_inner() }) != none;
lem subtype_layout<T0, T1>()
    req is_subtype_of::<T0, T1>() == true;
    ens std::alloc::Layout::new::<T0>() == std::alloc::Layout::new::<T1>() &*&
        std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &*& std::mem::align_of::<T0>() == std::mem::align_of::<T1>();
{
    // Rust lifetime subtyping preserves the layout of a Sized element.
    assume(std::alloc::Layout::new::<T0>() == std::alloc::Layout::new::<T1>());
    std::alloc::is_valid_layout_size_of_align_of::<T0>();
    std::alloc::is_valid_layout_size_of_align_of::<T1>();
    std::alloc::Layout_size_Layout_from_size_align(std::mem::size_of::<T0>(), std::mem::align_of::<T0>());
    std::alloc::Layout_size_Layout_from_size_align(std::mem::size_of::<T1>(), std::mem::align_of::<T1>());
    std::alloc::Layout_align_Layout_from_size_align(std::mem::size_of::<T0>(), std::mem::align_of::<T0>());
    std::alloc::Layout_align_Layout_from_size_align(std::mem::size_of::<T1>(), std::mem::align_of::<T1>());
}
lem RawVecInner_own_mono<A0, A1>()
    req type_interp::<A0>() &*& type_interp::<A1>() &*& RawVecInner_own::<A0>(?t, ?v) &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<A0>() &*& type_interp::<A1>() &*& RawVecInner_own::<A1>(t, RawVecInner::<A1> { ptr: upcast(v.ptr), cap: v.cap, alloc: upcast(v.alloc) });
{
    open RawVecInner_own::<A0>(t, v);
    open RawVecInner0(v, ?layout, ?ptr, ?n);
    std::ptr::NonNull_upcast::<u8, u8>(v.ptr);
    own_mono::<A0, A1>(t, v.alloc);
    let widened = RawVecInner::<A1> { ptr: upcast(v.ptr), cap: v.cap, alloc: upcast(v.alloc) };
    close RawVecInner0(widened, layout, ptr, n);
    close RawVecInner_own::<A1>(t, widened);
}

lem RawVecInner_send<A>(t1: thread_id_t)
    req type_interp::<A>() &*& is_Send(typeid(A)) == true &*& RawVecInner_own::<A>(?t0, ?v);
    ens type_interp::<A>() &*& RawVecInner_own::<A>(t1, v);
{
    open RawVecInner_own::<A>(t0, v);
    Send::send::<A>(t0, t1, v.alloc);
    close RawVecInner_own::<A>(t1, v);
}

lem_auto RawVecInner_inv<A: ?Sized>()
    req RawVecInner::<A>(?t, ?self_, ?elemLayout, ?alloc_id, ?ptr, ?capacity);
    ens RawVecInner::<A>(t, self_, elemLayout, alloc_id, ptr, capacity) &*&
        lifetime_inclusion(lft_of_type::<A>(), alloc_id.lft) == true &*&
        ptr != 0 &*& ptr as usize % elemLayout.align() == 0 &*&
        elemLayout.repeat(capacity) != none &*&
        0 <= capacity &*& capacity <= usize::MAX;
{
    open RawVecInner(t, self_, elemLayout, alloc_id, ptr, capacity);
    std::num::niche_types::UsizeNoHighBit_inv(self_.cap);
    std::alloc::Allocator_inv();
    std::alloc::Layout_inv(elemLayout);
    close RawVecInner(t, self_, elemLayout, alloc_id, ptr, capacity);
}

lem RawVecInner_inv2<A>()
    req RawVecInner::<A>(?t, ?self_, ?elemLayout, ?alloc_id, ?ptr, ?capacity);
    ens RawVecInner::<A>(t, self_, elemLayout, alloc_id, ptr, capacity) &*&
        pointer_within_limits(ptr) == true &*& ptr as usize % elemLayout.align() == 0 &*&
        0 <= capacity &*& capacity <= usize::MAX &*&
        if elemLayout.size() == 0 { capacity == usize::MAX } else { capacity <= isize::MAX };
{
    open RawVecInner(t, self_, elemLayout, alloc_id, ptr, capacity);
    std::num::niche_types::UsizeNoHighBit_inv(self_.cap);
    close RawVecInner(t, self_, elemLayout, alloc_id, ptr, capacity);
}

pred_ctor RawVecInner_frac_borrow_content<A>(l: *RawVecInner<A>, elemLayout: Layout, ptr: *u8, capacity: usize)(;) =
    struct_RawVecInner_padding(l) &*&
    (*l).ptr |-> ?u &*&
    (*l).cap |-> ?cap &*&
    capacity == logical_capacity(cap, elemLayout.size()) &*&
    ptr == u.as_ptr() &*&
    ptr as usize % elemLayout.align() == 0 &*&
    pointer_within_limits(ptr) == true &*&
    elemLayout.repeat(capacity) == some(pair(?allocLayout, ?stride));

pred RawVecInner_share_<A>(k: lifetime_t, t: thread_id_t, l: *RawVecInner<A>, elemLayout: Layout, alloc_id: alloc_id_t, ptr: *u8, capacity: usize) =
    pointer_within_limits(&(*l).alloc) == true &*&
    [_]std::alloc::Allocator_share(k, t, &(*l).alloc, alloc_id) &*&
    elemLayout.repeat(capacity) != none &*& capacity <= usize::MAX &*&
    [_]frac_borrow(k, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)) &*& ptr != 0;

lem RawVecInner_share__inv<A>()
    req [_]RawVecInner_share_::<A>(?k, ?t, ?l, ?elemLayout, ?alloc_id, ?ptr, ?capacity);
    ens ptr != 0 &*& elemLayout.repeat(capacity) != none &*& capacity <= usize::MAX;
{
    open RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity);
}

lem RawVecInner_share__mono<A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *RawVecInner<A>)
    req type_interp::<A>() &*& lifetime_inclusion(k1, k) == true &*& [_]RawVecInner_share_::<A>(k, t, l, ?elemLayout, ?alloc_id, ?ptr, ?capacity);
    ens type_interp::<A>() &*& [_]RawVecInner_share_::<A>(k1, t, l, elemLayout, alloc_id, ptr, capacity);
{
    open [_]RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity);
    std::alloc::Allocator_share_mono::<A>(k, k1, t, &(*l).alloc);
    frac_borrow_mono(k, k1, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity));
    close RawVecInner_share_::<A>(k1, t, l, elemLayout, alloc_id, ptr, capacity);
    leak RawVecInner_share_::<A>(k1, t, l, elemLayout, alloc_id, ptr, capacity);
}

lem RawVecInner_sync_<A>(t1: thread_id_t)
    req type_interp::<A>() &*& is_Sync(typeid(A)) == true &*& [_]RawVecInner_share_::<A>(?k, ?t0, ?l, ?elemLayout, ?alloc_id, ?ptr, ?capacity);
    ens type_interp::<A>() &*& [_]RawVecInner_share_::<A>(k, t1, l, elemLayout, alloc_id, ptr, capacity);
{
    open RawVecInner_share_(k, t0, l, elemLayout, alloc_id, ptr, capacity);
    std::alloc::Allocator_sync::<A>(t1);
    close RawVecInner_share_(k, t1, l, elemLayout, alloc_id, ptr, capacity);
    leak RawVecInner_share_(k, t1, l, elemLayout, alloc_id, ptr, capacity);
}

pred RawVecInner_share_end_token<A>(k: lifetime_t, t: thread_id_t, l: *RawVecInner<A>, elemLayout: Layout, alloc_id: alloc_id_t, ptr: *u8, capacity: usize) =
    borrow_end_token(k, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id)) &*&
    borrow_end_token(k, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)) &*&
    elemLayout.repeat(capacity) == some(pair(?allocLayout, ?stride)) &*&
    if capacity * elemLayout.size() == 0 {
        true
    } else {
        alloc_block_in(alloc_id, ptr, allocLayout)
    };

pred RawVecInner_share0_end_token<A>(k: lifetime_t, t: thread_id_t, l: *RawVecInner<A>, elemLayout: Layout, alloc_id: alloc_id_t, ptr: *u8, capacity: usize) =
    borrow_end_token(k, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id)) &*&
    borrow_end_token(k, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)) &*&
    elemLayout.repeat(capacity) == some(pair(?allocLayout, ?stride));

lem RawVecInner_share_full_<A>(k: lifetime_t, l: *RawVecInner<A>)
    req type_interp::<A>() &*& atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*&
        RawVecInner_full_borrow(k, ?t, l, ?elemLayout, ?alloc_id, ?ptr, ?capacity);
    ens type_interp::<A>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*&
        [_]RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity);
{
    open RawVecInner_full_borrow(k, t, l, elemLayout, alloc_id, ptr, capacity);
    let klong = open_full_borrow_strong_m(k, RawVecInner_full_borrow_content_(t, l, elemLayout, alloc_id, ptr, capacity), q);
    open RawVecInner_full_borrow_content_::<A>(t, l, elemLayout, alloc_id, ptr, capacity)();
    assert *l |-> ?self_;
    open_points_to(l);
    points_to_limits(&(*l).alloc);
    open RawVecInner(t, self_, elemLayout, alloc_id, ptr, capacity);
    close RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity)();
    std::alloc::close_Allocator_full_borrow_content_(t, &(*l).alloc);
    close sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity))();
    {
        pred Ctx() =
            elemLayout.repeat(capacity) == some(pair(?allocLayout, ?stride)) &*&
            if capacity * elemLayout.size() == 0 {
                true
            } else {
                alloc_block_in(alloc_id, ptr, allocLayout)
            };
        close Ctx();
        produce_lem_ptr_chunk full_borrow_convert_strong(
            Ctx,
            sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity)),
            klong,
            RawVecInner_full_borrow_content_(t, l, elemLayout, alloc_id, ptr, capacity)
        )() {
            open Ctx();
            open sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity))();
            std::alloc::open_Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id);
            open RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity)();
            let self1 = *l;
            close RawVecInner(t, self1, elemLayout, alloc_id, ptr, capacity);
            close RawVecInner_full_borrow_content_::<A>(t, l, elemLayout, alloc_id, ptr, capacity)();
        } {
            close_full_borrow_strong_m(
                klong,
                RawVecInner_full_borrow_content_(t, l, elemLayout, alloc_id, ptr, capacity),
                sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity))
            );
            full_borrow_mono(klong, k, sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity)));
        }
    }
    full_borrow_split_m(k, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity));
    full_borrow_into_frac_m(k, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity));
    std::alloc::share_Allocator_full_borrow_content_m(k, t, &(*l).alloc, alloc_id);
    close RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity);
    leak RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity);
}

lem share_RawVecInner<A>(k: lifetime_t, l: *RawVecInner<A>)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*&
        *l |-> ?self_ &*&
        RawVecInner(?t, self_, ?elemLayout, ?alloc_id, ?ptr, ?capacity);
    ens [q]lifetime_token(k) &*&
        [_]RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity) &*&
        RawVecInner_share_end_token(k, t, l, elemLayout, alloc_id, ptr, capacity);
{
    open RawVecInner(t, self_, elemLayout, alloc_id, ptr, capacity);
    close RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity)();
    borrow(k, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity));
    full_borrow_into_frac(k, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity));
    points_to_limits(&(*l).alloc);
    std::alloc::close_Allocator_full_borrow_content_(t, &(*l).alloc);
    borrow(k, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id));
    std::alloc::share_Allocator_full_borrow_content_(k, t, &(*l).alloc, alloc_id);
    close RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity);
    close RawVecInner_share_end_token(k, t, l, elemLayout, alloc_id, ptr, capacity);
    leak RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity);
}

lem end_share_RawVecInner<A>(l: *RawVecInner<A>)
    nonghost_callers_only
    req RawVecInner_share_end_token(?k, ?t, l, ?elemLayout, ?alloc_id, ?ptr, ?capacity) &*& [_]lifetime_dead_token(k);
    ens *l |-> ?self_ &*& RawVecInner(t, self_, elemLayout, alloc_id, ptr, capacity);
{
    open RawVecInner_share_end_token(k, t, l, elemLayout, alloc_id, ptr, capacity);
    borrow_end(k, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id));
    std::alloc::open_Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id);
    borrow_end(k, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity));
    open RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity)();
    close RawVecInner(t, *l, elemLayout, alloc_id, ptr, capacity);
}

lem share_RawVecInner0<A>(k: lifetime_t, l: *RawVecInner<A>, elemLayout: Layout, ptr: *u8, capacity: usize)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*&
        *l |-> ?self_ &*&
        Allocator(?t, self_.alloc, ?alloc_id) &*&
        capacity == logical_capacity(self_.cap, elemLayout.size()) &*&
        ptr == self_.ptr.as_ptr() &*&
        ptr as usize % elemLayout.align() == 0 &*&
        pointer_within_limits(ptr) == true &*&
        elemLayout.repeat(capacity) == some(pair(?allocLayout, ?stride));
    ens [q]lifetime_token(k) &*&
        [_]RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity) &*&
        RawVecInner_share0_end_token(k, t, l, elemLayout, alloc_id, ptr, capacity);
{
    close RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity)();
    borrow(k, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity));
    full_borrow_into_frac(k, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity));
    points_to_limits(&(*l).alloc);
    std::alloc::close_Allocator_full_borrow_content_(t, &(*l).alloc);
    borrow(k, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id));
    std::alloc::share_Allocator_full_borrow_content_(k, t, &(*l).alloc, alloc_id);
    std::num::niche_types::UsizeNoHighBit_inv(self_.cap);
    close RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity);
    close RawVecInner_share0_end_token(k, t, l, elemLayout, alloc_id, ptr, capacity);
    leak RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity);
}

lem end_share_RawVecInner0<A>(l: *RawVecInner<A>)
    nonghost_callers_only
    req RawVecInner_share0_end_token(?k, ?t, l, ?elemLayout, ?alloc_id, ?ptr, ?capacity) &*& [_]lifetime_dead_token(k);
    ens *l |-> ?self_ &*&
        Allocator(t, self_.alloc, alloc_id) &*&
        capacity == logical_capacity(self_.cap, elemLayout.size()) &*&
        ptr == self_.ptr.as_ptr() &*&
        ptr as usize % elemLayout.align() == 0 &*&
        pointer_within_limits(ptr) == true &*&
        elemLayout.repeat(capacity) == some(pair(?allocLayout, ?stride));
{
    open RawVecInner_share0_end_token(k, t, l, elemLayout, alloc_id, ptr, capacity);
    borrow_end(k, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id));
    std::alloc::open_Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id);
    borrow_end(k, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity));
    open RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity)();
}

lem restore_grow_error<A>(l: *RawVecInner<A>)
    nonghost_callers_only
    req RawVecInner_share0_end_token(?k, ?t, l, ?elemLayout, ?id, ?ptr, ?capacity) &*&
        lifetime_token(k) &*&
        (if capacity * elemLayout.size() == 0 { true } else {
            elemLayout.repeat(capacity) == some(pair(?allocLayout, ?stride)) &*&
            std::alloc::alloc_block_in(id, ptr, allocLayout)
        }) &*& array_at_lft_(id.lft, ptr, capacity * elemLayout.size(), ?before);
    ens *l |-> ?value &*& RawVecInner(t, value, elemLayout, id, ptr, capacity) &*&
        array_at_lft_(id.lft, ptr, capacity * elemLayout.size(), before);
{
    end_lifetime(k);
    end_share_RawVecInner0(l);
    close RawVecInner(t, *l, elemLayout, id, ptr, capacity);
}

lem init_ref_RawVecInner_<A>(l: *RawVecInner<A>)
    nonghost_callers_only
    req ref_init_perm(l, ?l0) &*&
        [_]RawVecInner_share_(?k, ?t, l0, ?elemLayout, ?alloc_id, ?ptr, ?capacity) &*&
        [?q]lifetime_token(k);
    ens [q]lifetime_token(k) &*&
        [_]RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity) &*&
        [_]frac_borrow(k, ref_initialized_(l));
{
    open_ref_init_perm_RawVecInner(l);
    open RawVecInner_share_(k, t, l0, elemLayout, alloc_id, ptr, capacity);
    std::alloc::init_ref_Allocator_share(k, t, &(*l).alloc);
    frac_borrow_sep(k, RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), ref_initialized_(&(*l).alloc));
    open_frac_borrow_strong_(
        k,
        sep_(RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), ref_initialized_(&(*l).alloc)),
        q);
    open [?f]sep_(RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), ref_initialized_(&(*l).alloc))();
    open [f]RawVecInner_frac_borrow_content::<A>(l0, elemLayout, ptr, capacity)();
    open [f]ref_initialized_::<A>(&(*l).alloc)();
    let ptr_ = (*l0).ptr;
    let cap_ = (*l0).cap;
    init_ref_readonly(&(*l).ptr, 1/2);
    init_ref_readonly(&(*l).cap, 1/2);
    init_ref_padding_RawVecInner(l, 1/2);
    {
        pred P() = ref_padding_initialized(l);
        close [1 - f]P();
        close_ref_initialized_RawVecInner(l);
        open P();
    }
    close [f/2]RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity)();
    close scaledp(f/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity))();
    close [f]ref_initialized_::<RawVecInner<A>>(l)();
    close scaledp(f, ref_initialized_(l))();
    close sep_(scaledp(f/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)), scaledp(f, ref_initialized_(l)))();

    {
        pred Ctx() =
            ref_padding_end_token(l, l0, f/2) &*& [f/2]struct_RawVecInner_padding(l0) &*& [1 - f]ref_padding_initialized(l) &*&
            ref_readonly_end_token(&(*l).ptr, &(*l0).ptr, f/2) &*& [f/2](*l0).ptr |-> ptr_ &*& [1 - f]ref_initialized(&(*l).ptr) &*&
            ref_readonly_end_token(&(*l).cap, &(*l0).cap, f/2) &*& [f/2](*l0).cap |-> cap_ &*& [1 - f]ref_initialized(&(*l).cap);
        close Ctx();
        produce_lem_ptr_chunk restore_frac_borrow(
                Ctx,
                sep_(scaledp(f/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)), scaledp(f, ref_initialized_(l))),
                f,
                sep_(RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), ref_initialized_(&(*l).alloc)))() {
            open sep_(scaledp(f/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)), scaledp(f, ref_initialized_(l)))();
            open scaledp(f/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity))();
            open RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity)();
            open scaledp(f, ref_initialized_(l))();
            open ref_initialized_::<RawVecInner<A>>(l)();
            open Ctx();
            open_ref_initialized_RawVecInner(l);
            end_ref_readonly(&(*l).ptr);
            end_ref_readonly(&(*l).cap);
            end_ref_padding_RawVecInner(l);
            close [f]RawVecInner_frac_borrow_content::<A>(l0, elemLayout, ptr, capacity)();
            close [f]ref_initialized_::<A>(&(*l).alloc)();
            close [f]sep_(RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), ref_initialized_(&(*l).alloc))();
        } {
            close_frac_borrow_strong_();
        }
    }
    full_borrow_into_frac(k, sep_(scaledp(f/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)), scaledp(f, ref_initialized_(l))));
    frac_borrow_split(k, scaledp(f/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)), scaledp(f, ref_initialized_(l)));
    frac_borrow_implies_scaled(k, f/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity));
    frac_borrow_implies_scaled(k, f, ref_initialized_(l));
    assert pointer_within_limits(ref_origin(&(*l0).alloc)) == true;
    close RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity);
    leak RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity);
}

lem init_ref_RawVecInner_m<A>(l: *RawVecInner<A>)
    req type_interp::<A>() &*& atomic_mask(Nlft) &*& ref_init_perm(l, ?l0) &*& [_]RawVecInner_share_(?k, ?t, l0, ?elemLayout, ?alloc_id, ?ptr, ?capacity) &*& [?q]lifetime_token(k);
    ens type_interp::<A>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity) &*& [_]frac_borrow(k, ref_initialized_(l));
{
    open_ref_init_perm_RawVecInner(l);
    open RawVecInner_share_(k, t, l0, elemLayout, alloc_id, ptr, capacity);
    std::alloc::init_ref_Allocator_share_m(k, t, &(*l).alloc);
    frac_borrow_sep(k, RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), ref_initialized_(&(*l).alloc));
    let klong = open_frac_borrow_strong_m(k, sep_(RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), ref_initialized_(&(*l).alloc)), q);
    open [?f]sep_(RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), ref_initialized_(&(*l).alloc))();
    open [f]RawVecInner_frac_borrow_content::<A>(l0, elemLayout, ptr, capacity)();
    let ptr_ = (*l0).ptr;
    let cap_ = (*l0).cap;
    open [f]ref_initialized_::<A>(&(*l).alloc)();
    std::ptr::init_ref_NonNull(&(*l).ptr, 1/2);
    std::num::niche_types::init_ref_UsizeNoHighBit(&(*l).cap, 1/2);
    init_ref_padding_RawVecInner(l, 1/2);
    {
        pred P() = ref_padding_initialized(l);
        close [1 - f/2]P();
        close_ref_initialized_RawVecInner(l);
        open P();
    }
    {
        pred Ctx() =
            [f/2]ref_initialized(&(*l).alloc) &*&
            ref_padding_end_token(l, l0, f/2) &*& [f/2]struct_RawVecInner_padding(l0) &*& [1 - f/2]ref_padding_initialized(l) &*&
            ref_end_token(&(*l).ptr, &(*l0).ptr, f/2) &*& [f/2](*l0).ptr |-> ptr_ &*& [1 - f/2]ref_initialized(&(*l).ptr) &*&
            std::num::niche_types::end_ref_UsizeNoHighBit_token(&(*l).cap, &(*l0).cap, f/2) &*& [f/2](*l0).cap |-> cap_ &*& [1 - f/2]ref_initialized(&(*l).cap);
        produce_lem_ptr_chunk frac_borrow_convert_strong(Ctx, scaledp(f/2, sep_(ref_initialized_(l), RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity))), klong, f, sep_(RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), ref_initialized_(&(*l).alloc)))() {
            open scaledp(f/2, sep_(ref_initialized_(l), RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)))();
            open sep_(ref_initialized_(l), RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity))();
            open ref_initialized_::<RawVecInner<A>>(l)();
            open RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity)();
            open_ref_initialized_RawVecInner(l);
            open Ctx();
            std::ptr::end_ref_NonNull(&(*l).ptr);
            std::num::niche_types::end_ref_UsizeNoHighBit(&(*l).cap);
            end_ref_padding_RawVecInner(l);
            close [f]RawVecInner_frac_borrow_content::<A>(l0, elemLayout, ptr, capacity)();
            close [f]ref_initialized_::<A>(&(*l).alloc)();
            close [f]sep_(RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), ref_initialized_(&(*l).alloc))();
        } {
            close Ctx();
            close [f/2]ref_initialized_::<RawVecInner<A>>(l)();
            close [f/2]RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity)();
            close [f/2]sep_(ref_initialized_(l), RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity))();
            close scaledp(f/2, sep_(ref_initialized_(l), RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)))();
            close_frac_borrow_strong_m();
            full_borrow_mono(klong, k, scaledp(f/2, sep_(ref_initialized_(l), RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity))));
        }
    }
    full_borrow_into_frac_m(k, scaledp(f/2, sep_(ref_initialized_(l), RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity))));
    frac_borrow_implies_scaled(k, f/2, sep_(ref_initialized_(l), RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)));
    frac_borrow_split(k, ref_initialized_(l), RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity));
    assert pointer_within_limits(ref_origin(&(*l0).alloc)) == true;
    close RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity);
    leak RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity);
}

pred<A> <RawVecInner<A>>.share(k, t, l) = [_]RawVecInner_share_(k, t, l, _, _, _, _);

lem RawVecInner_share_mono<A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *RawVecInner<A>)
    req type_interp::<A>() &*& lifetime_inclusion(k1, k) == true &*& [_]RawVecInner_share::<A>(k, t, l);
    ens type_interp::<A>() &*& [_]RawVecInner_share::<A>(k1, t, l);
{
    open RawVecInner_share::<A>(k, t, l);
    RawVecInner_share__mono(k, k1, t, l);
    close RawVecInner_share::<A>(k1, t, l);
    leak RawVecInner_share::<A>(k1, t, l);
}

lem RawVecInner_share_full<A>(k: lifetime_t, t: thread_id_t, l: *RawVecInner<A>)
    req type_interp::<A>() &*& atomic_mask(MaskTop) &*& full_borrow(k, RawVecInner_full_borrow_content::<A>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<A>() &*& atomic_mask(MaskTop) &*& [_]RawVecInner_share::<A>(k, t, l) &*& [q]lifetime_token(k);
{
    let klong = open_full_borrow_strong_m(k, RawVecInner_full_borrow_content(t, l), q);
    open RawVecInner_full_borrow_content::<A>(t, l)();
    open <RawVecInner<A>>.own(t, *l);
    std::alloc::open_Allocator_own((*l).alloc);
    assert Allocator(_, _, ?alloc_id);
    open RawVecInner0(?self_, ?elemLayout, ?ptr, ?capacity);
    {
        pred Ctx() = true;
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)), klong, RawVecInner_full_borrow_content(t, l))() {
            open Ctx();
            open sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity))();
            std::alloc::open_Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id);
            open RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity)();
            std::alloc::Allocator_to_own((*l).alloc);
            close RawVecInner0(*l, elemLayout, ptr, capacity);
            close <RawVecInner<A>>.own(t, *l);
            close RawVecInner_full_borrow_content::<A>(t, l)();
        } {
            close Ctx();
            std::alloc::close_Allocator_full_borrow_content_(t, &(*l).alloc);
            close RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity)();
            close sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity))();
            close_full_borrow_strong_m(klong, RawVecInner_full_borrow_content(t, l), sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)));
            full_borrow_mono(klong, k, sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)));
            full_borrow_split_m(k, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id), RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity));
        }
    }
    std::alloc::share_Allocator_full_borrow_content_m(k, t, &(*l).alloc, alloc_id);
    full_borrow_into_frac_m(k, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity));
    std::num::niche_types::UsizeNoHighBit_inv(self_.cap);
    close RawVecInner_share_::<A>(k, t, l, elemLayout, alloc_id, ptr, capacity);
    leak RawVecInner_share_::<A>(k, t, l, elemLayout, alloc_id, ptr, capacity);
    close RawVecInner_share::<A>(k, t, l);
    leak RawVecInner_share::<A>(k, t, l);
}

lem init_ref_RawVecInner<A>(l: *RawVecInner<A>)
    req type_interp::<A>() &*& atomic_mask(Nlft) &*& ref_init_perm(l, ?l0) &*& [_]RawVecInner_share::<A>(?k, ?t, l0) &*& [?q]lifetime_token(k);
    ens type_interp::<A>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]RawVecInner_share::<A>(k, t, l) &*& [_]frac_borrow(k, ref_initialized_(l));
{
    open RawVecInner_share::<A>(k, t, l0);
    open_ref_init_perm_RawVecInner(l);
    open RawVecInner_share_(k, t, l0, ?elemLayout, ?alloc_id, ?ptr, ?capacity);
    std::alloc::init_ref_Allocator_share_m(k, t, &(*l).alloc);
    frac_borrow_sep(k, RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), ref_initialized_(&(*l).alloc));
    let klong = open_frac_borrow_strong_m(k, sep_(RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), ref_initialized_(&(*l).alloc)), q);
    open [?f]sep_(RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), ref_initialized_(&(*l).alloc))();
    open [f]RawVecInner_frac_borrow_content::<A>(l0, elemLayout, ptr, capacity)();
    let ptr_ = (*l0).ptr;
    let cap_ = (*l0).cap;
    open [f]ref_initialized_::<A>(&(*l).alloc)();
    std::ptr::init_ref_NonNull(&(*l).ptr, 1/2);
    std::num::niche_types::init_ref_UsizeNoHighBit(&(*l).cap, 1/2);
    init_ref_padding_RawVecInner(l, 1/2);
    {
        pred P() = ref_padding_initialized(l);
        close [1 - f/2]P();
        close_ref_initialized_RawVecInner(l);
        open P();
    }
    {
        pred Ctx() =
            [f/2]ref_initialized(&(*l).alloc) &*&
            ref_padding_end_token(l, l0, f/2) &*& [f/2]struct_RawVecInner_padding(l0) &*& [1 - f/2]ref_padding_initialized(l) &*&
            ref_end_token(&(*l).ptr, &(*l0).ptr, f/2) &*& [f/2](*l0).ptr |-> ptr_ &*& [1 - f/2]ref_initialized(&(*l).ptr) &*&
            std::num::niche_types::end_ref_UsizeNoHighBit_token(&(*l).cap, &(*l0).cap, f/2) &*& [f/2](*l0).cap |-> cap_ &*& [1 - f/2]ref_initialized(&(*l).cap);
        produce_lem_ptr_chunk frac_borrow_convert_strong(Ctx, scaledp(f/2, sep_(ref_initialized_(l), RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity))), klong, f, sep_(RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), ref_initialized_(&(*l).alloc)))() {
            open scaledp(f/2, sep_(ref_initialized_(l), RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)))();
            open sep_(ref_initialized_(l), RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity))();
            open ref_initialized_::<RawVecInner<A>>(l)();
            open RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity)();
            open_ref_initialized_RawVecInner(l);
            open Ctx();
            std::ptr::end_ref_NonNull(&(*l).ptr);
            std::num::niche_types::end_ref_UsizeNoHighBit(&(*l).cap);
            end_ref_padding_RawVecInner(l);
            close [f]RawVecInner_frac_borrow_content::<A>(l0, elemLayout, ptr, capacity)();
            close [f]ref_initialized_::<A>(&(*l).alloc)();
            close [f]sep_(RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), ref_initialized_(&(*l).alloc))();
        } {
            close Ctx();
            close [f/2]ref_initialized_::<RawVecInner<A>>(l)();
            close [f/2]RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity)();
            close [f/2]sep_(ref_initialized_(l), RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity))();
            close scaledp(f/2, sep_(ref_initialized_(l), RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)))();
            close_frac_borrow_strong_m();
            full_borrow_mono(klong, k, scaledp(f/2, sep_(ref_initialized_(l), RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity))));
        }
    }
    full_borrow_into_frac_m(k, scaledp(f/2, sep_(ref_initialized_(l), RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity))));
    frac_borrow_implies_scaled(k, f/2, sep_(ref_initialized_(l), RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)));
    frac_borrow_split(k, ref_initialized_(l), RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity));
    assert pointer_within_limits(ref_origin(&(*l0).alloc)) == true;
    close RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity);
    leak RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity);
    close RawVecInner_share::<A>(k, t, l);
    leak RawVecInner_share(k, t, l);
}

lem RawVecInner_sync<A>(t1: thread_id_t)
    req type_interp::<A>() &*& is_Sync(typeid(A)) == true &*& [_]RawVecInner_share::<A>(?k, ?t0, ?l);
    ens type_interp::<A>() &*& [_]RawVecInner_share::<A>(k, t1, l);
{
    open RawVecInner_share::<A>(k, t0, l);
    RawVecInner_sync_::<A>(t1);
    close RawVecInner_share::<A>(k, t1, l);
    leak RawVecInner_share(k, t1, l);
}

fix RawVecInner::alloc<A>(self_: RawVecInner<A>) -> A { self_.alloc }

lem RawVecInner_into_raw_parts<A>(self_: RawVecInner<A>)
    req RawVecInner(?t, self_, ?elemLayout, ?alloc_id, ?ptr, ?capacity);
    ens Allocator(t, self_.alloc(), alloc_id) &*&
        if capacity * elemLayout.size() == 0 {
            true
        } else {
            elemLayout.repeat(capacity) == some(pair(?allocLayout, ?stride)) &*&
            alloc_block_in(alloc_id, ptr, allocLayout)
        };
{
    open RawVecInner(t, self_, elemLayout, alloc_id, ptr, capacity);
}

@*/

/*@

pred RawVec<T, A>(t: thread_id_t, self: RawVec<T, A>, alloc_id: alloc_id_t, ptr: *T, capacity: usize) =
    RawVecInner(t, self.inner, Layout::new::<T>, alloc_id, ?ptr_, capacity) &*& ptr == ptr_ as *T;

fix RawVec_full_borrow_content_<T, A>(t: thread_id_t, l: *RawVec<T, A>, alloc_id: alloc_id_t, ptr: *T, capacity: usize) -> pred() {
    RawVecInner_full_borrow_content_(t, &(*l).inner, Layout::new::<T>(), alloc_id, ptr as *u8, capacity)
}

lem close_RawVec_full_borrow_content_<T, A>(t: thread_id_t, l: *RawVec<T, A>, alloc_id: alloc_id_t, ptr: *T, capacity: usize)
    req *l |-> ?self_ &*& RawVec(t, self_, alloc_id, ptr, capacity);
    ens RawVec_full_borrow_content_::<T, A>(t, l, alloc_id, ptr, capacity)();
{
    open RawVec(t, self_, alloc_id, ptr, capacity);
    open_points_to(l);
    close RawVecInner_full_borrow_content_::<A>(t, &(*l).inner, Layout::new::<T>(), alloc_id, ptr as *u8, capacity)();
}

lem open_RawVec_full_borrow_content_<T, A>(t: thread_id_t, l: *RawVec<T, A>, alloc_id: alloc_id_t, ptr: *T, capacity: usize)
    req RawVec_full_borrow_content_::<T, A>(t, l, alloc_id, ptr, capacity)();
    ens *l |-> ?self_ &*& RawVec(t, self_, alloc_id, ptr, capacity);
{
    open RawVecInner_full_borrow_content_::<A>(t, &(*l).inner, Layout::new::<T>(), alloc_id, ptr as *u8, capacity)();
    close RawVec(t, *l, alloc_id, ptr, capacity);
    close_points_to(l);
}

pred RawVec_full_borrow<T, A>(k: lifetime_t, t: thread_id_t, l: *RawVec<T, A>, alloc_id: alloc_id_t, ptr: *T, capacity: usize) =
    RawVecInner_full_borrow(k, t, &(*l).inner, Layout::new::<T>(), alloc_id, ptr as *u8, capacity);

lem close_RawVec_full_borrow<T, A>(k: lifetime_t, t: thread_id_t, l: *RawVec<T, A>, alloc_id: alloc_id_t, ptr: *T, capacity: usize)
    req full_borrow(k, RawVec_full_borrow_content_::<T, A>(t, l, alloc_id, ptr, capacity));
    ens RawVec_full_borrow(k, t, l, alloc_id, ptr, capacity);
{
    close RawVecInner_full_borrow(k, t, &(*l).inner, Layout::new::<T>(), alloc_id, ptr as *u8, capacity);
    close RawVec_full_borrow(k, t, l, alloc_id, ptr, capacity);
}

pred<T, A> <RawVec<T, A>>.own(t, self_) = RawVec(t, self_, ?alloc_id, ?ptr, ?capacity) &*& array_at_lft_(alloc_id.lft, ptr, capacity, _);

lem RawVec_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& RawVec_own::<T0, A0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& RawVec_own::<T1, A1>(t, RawVec::<T1, A1> { inner: upcast(v.inner) });
{
    open RawVec_own::<T0, A0>(t, v);
    open RawVec(t, v, ?id, ?p, ?n);
    open RawVecInner(t, v.inner, _, id, _, n);
    RawVecInner_upcast::<A0, A1>(v.inner);
    std::ptr::NonNull_upcast::<u8, u8>(v.inner.ptr);
    std::alloc::Allocator_upcast::<A0, A1>(v.inner.alloc);
    subtype_layout::<T0, T1>();
    array_at_lft__to_u8s_at_lft_(p, n);
    u8s_at_lft__to_array_at_lft_(p as *T1, n);
    let r = RawVec::<T1, A1> { inner: upcast(v.inner) };
    close RawVecInner(t, r.inner, Layout::new::<T1>(), id, p as *u8, n);
    close RawVec(t, r, id, p as *T1, n);
    close RawVec_own::<T1, A1>(t, r);
}

lem RawVec_send_<T, A>(t1: thread_id_t)
    req type_interp::<A>() &*& is_Send(typeid(A)) == true &*& RawVec::<T, A>(?t0, ?v, ?alloc_id, ?ptr, ?capacity);
    ens type_interp::<A>() &*& RawVec::<T, A>(t1, v, alloc_id, ptr, capacity);
{
    open RawVec(t0, v, alloc_id, ptr, capacity);
    RawVecInner_send_::<A>(t1);
    close RawVec(t1, v, alloc_id, ptr, capacity);
}

lem RawVec_send<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Send(typeid(RawVec<T, A>)) == true &*& RawVec_own::<T, A>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<A>() &*& RawVec_own::<T, A>(t1, v);
{
    open <RawVec<T, A>>.own(t0, v);
    RawVec_send_(t1);
    close <RawVec<T, A>>.own(t1, v);
}

lem RawVec_inv<T, A>()
    req RawVec::<T, A>(?t, ?self_, ?alloc_id, ?ptr, ?capacity);
    ens RawVec::<T, A>(t, self_, alloc_id, ptr, capacity) &*&
        lifetime_inclusion(lft_of_type::<A>(), alloc_id.lft) == true &*&
        ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
        0 <= capacity &*& capacity <= usize::MAX;
{
    open RawVec(t, self_, alloc_id, ptr, capacity);
    RawVecInner_inv();
    close RawVec(t, self_, alloc_id, ptr, capacity);
}

lem RawVec_inv2<T, A>()
    req RawVec::<T, A>(?t, ?self_, ?alloc_id, ?ptr, ?capacity);
    ens RawVec::<T, A>(t, self_, alloc_id, ptr, capacity) &*&
        lifetime_inclusion(lft_of_type::<A>(), alloc_id.lft) == true &*&
        ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
        0 <= capacity &*&
        Layout::new::<T>().repeat(capacity) != none &*&
        if std::mem::size_of::<T>() == 0 { capacity == usize::MAX } else { capacity <= isize::MAX };
{
    open RawVec(t, self_, alloc_id, ptr, capacity);
    RawVecInner_inv2();
    close RawVec(t, self_, alloc_id, ptr, capacity);
}

lem RawVec_to_own<T, A>(self_: RawVec<T, A>)
    req RawVec(?t, self_, ?alloc_id, ?ptr, ?capacity) &*& array_at_lft_(alloc_id.lft, ptr, capacity, _);
    ens <RawVec<T, A>>.own(t, self_);
{
    close <RawVec<T, A>>.own(t, self_);
}

lem open_RawVec_own<T, A>(self_: RawVec<T, A>)
    req <RawVec<T, A>>.own(?t, self_);
    ens RawVec(t, self_, ?alloc_id, ?ptr, ?capacity) &*& array_at_lft_(alloc_id.lft, ptr, capacity, _);
{
    open <RawVec<T, A>>.own(t, self_);
}

// The allocation and allocator can move between containers independently of
// the initialized elements. Zero-sized buffers own no allocation block.
pred backing_block<T>(id: alloc_id_t, base: *T, cap: usize;) =
    base as usize != 0 &*& pointer_within_limits(base) == true &*&
    base as usize % std::mem::align_of::<T>() == 0 &*&
    0 <= cap &*& cap <= usize::MAX &*&
    if std::mem::size_of::<T>() == 0 { true } else {
        cap * std::mem::size_of::<T>() <= isize::MAX &*&
        if cap == 0 { true } else {
            Layout::new::<T>().repeat(cap) == some(pair(?layout, std::mem::size_of::<T>())) &*&
            alloc_block_in(id, base as *u8, layout)
        }
    };

pred backing_allocation<T, A>(t: thread_id_t, alloc: A, id: alloc_id_t, base: *T, cap: usize) =
    Allocator(t, alloc, id) &*& backing_block(id, base, cap);

pred spare_ranges<T>(id: alloc_id_t, base: *T, cap: usize, front: usize, back: usize) =
    if std::mem::size_of::<T>() == 0 { true } else {
        array_at_lft_(id.lft, base, front, _) &*&
        array_at_lft_(id.lft, base + back, cap - back, _)
    };

lem raw_vec_from_backing<T, A>(v: RawVec<T, A>, cap: usize)
    req backing_allocation::<T, A>(?t, v.inner.alloc, ?id, ?base, cap) &*&
        v.inner.ptr.as_ptr() == base as *u8 &*&
        v.inner.cap.as_inner() == (if std::mem::size_of::<T>() == 0 { 0 } else { cap });
    ens RawVec(t, v, id, base, logical_capacity(v.inner.cap, std::mem::size_of::<T>()));
{
    open backing_allocation(t, v.inner.alloc, id, base, cap);
    open backing_block(id, base, cap);
    let layout = Layout::new::<T>();
    let n = logical_capacity(v.inner.cap, std::mem::size_of::<T>());
    size_align::<T>();
    std::alloc::Layout_inv(layout);
    if n > 0 && layout.size() > 0 {
        mul_mono_l(1, n, layout.size());
    }
    std::alloc::Layout_repeat_size_aligned_intro(layout, n);
    close RawVecInner(t, v.inner, layout, id, base as *u8, n);
    close RawVec(t, v, id, base, n);
}

pred RawVec_share_<T, A>(k: lifetime_t, t: thread_id_t, l: *RawVec<T, A>, alloc_id: alloc_id_t, ptr: *T, capacity: usize) =
    [_]RawVecInner_share_(k, t, &(*l).inner, Layout::new::<T>(), alloc_id, ptr as *u8, capacity);

lem RawVec_share__inv<T, A>()
    req [_]RawVec_share_::<T, A>(?k, ?t, ?l, ?alloc_id, ?ptr, ?capacity);
    ens ptr != 0 &*& Layout::new::<T>().repeat(capacity) != none &*& capacity <= usize::MAX;
{
    open RawVec_share_(k, t, l, alloc_id, ptr, capacity);
    RawVecInner_share__inv();
}

lem RawVec_share__mono<T, A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *RawVec<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& lifetime_inclusion(k1, k) == true &*& [_]RawVec_share_::<T, A>(k, t, l, ?alloc_id, ?ptr, ?capacity);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]RawVec_share_::<T, A>(k1, t, l, alloc_id, ptr, capacity);
{
    open RawVec_share_(k, t, l, alloc_id, ptr, capacity);
    RawVecInner_share__mono(k, k1, t, &(*l).inner);
    close RawVec_share_(k1, t, l, alloc_id, ptr, capacity);
    leak RawVec_share_(k1, t, l, alloc_id, ptr, capacity);
}

lem RawVec_sync_<T, A>(t1: thread_id_t)
    req type_interp::<A>() &*& [_]RawVec_share_::<T, A>(?k, ?t0, ?l, ?alloc_id, ?ptr, ?capacity) &*& is_Sync(typeid(RawVec<T, A>)) == true;
    ens type_interp::<A>() &*& [_]RawVec_share_::<T, A>(k, t1, l, alloc_id, ptr, capacity);
{
    open RawVec_share_::<T, A>(k, t0, l, alloc_id, ptr, capacity);
    RawVecInner_sync_::<A>(t1);
    close RawVec_share_::<T, A>(k, t1, l, alloc_id, ptr, capacity);
    leak RawVec_share_::<T, A>(k, t1, l, alloc_id, ptr, capacity);
}

pred RawVec_share_end_token<T, A>(k: lifetime_t, t: thread_id_t, l: *RawVec<T, A>, alloc_id: alloc_id_t, ptr: *T, capacity: usize) =
    RawVecInner_share_end_token(k, t, &(*l).inner, Layout::new::<T>(), alloc_id, ptr as *u8, capacity);

lem RawVec_share_full_<T, A>(k: lifetime_t, l: *RawVec<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*&
        RawVec_full_borrow(k, ?t, l, ?alloc_id, ?ptr, ?capacity);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*&
        [_]RawVec_share_(k, t, l, alloc_id, ptr, capacity);
{
    open RawVec_full_borrow(k, t, l, alloc_id, ptr, capacity);
    RawVecInner_share_full_(k, &(*l).inner);
    close RawVec_share_(k, t, l, alloc_id, ptr, capacity);
    leak RawVec_share_(k, t, l, alloc_id, ptr, capacity);
}

lem share_RawVec<T, A>(k: lifetime_t, l: *RawVec<T, A>)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& *l |-> ?self_ &*& RawVec(?t, self_, ?alloc_id, ?ptr, ?capacity);
    ens [q]lifetime_token(k) &*& [_]RawVec_share_(k, t, l, alloc_id, ptr, capacity) &*& RawVec_share_end_token(k, t, l, alloc_id, ptr, capacity);
{
    open RawVec(t, self_, alloc_id, ptr, capacity);
    open_points_to(l);
    share_RawVecInner(k, &(*l).inner);
    close RawVec_share_(k, t, l, alloc_id, ptr, capacity);
    leak RawVec_share_(k, t, l, alloc_id, ptr, capacity);
    close RawVec_share_end_token(k, t, l, alloc_id, ptr, capacity);
}

lem end_share_RawVec<T, A>(l: *RawVec<T, A>)
    nonghost_callers_only
    req RawVec_share_end_token(?k, ?t, l, ?alloc_id, ?ptr, ?capacity) &*& [_]lifetime_dead_token(k);
    ens *l |-> ?self_ &*& RawVec(t, self_, alloc_id, ptr, capacity);
{
    open RawVec_share_end_token(k, t, l, alloc_id, ptr, capacity);
    end_share_RawVecInner(&(*l).inner);
    close_points_to(l);
    close RawVec(t, *l, alloc_id, ptr, capacity);
}

lem init_ref_RawVec_<T, A>(l: *RawVec<T, A>)
    nonghost_callers_only
    req ref_init_perm(l, ?l0) &*& [_]RawVec_share_(?k, ?t, l0, ?alloc_id, ?ptr, ?capacity) &*& [?q]lifetime_token(k);
    ens [q]lifetime_token(k) &*& [_]RawVec_share_(k, t, l, alloc_id, ptr, capacity) &*& [_]frac_borrow(k, ref_initialized_(l));
{
    open RawVec_share_(k, t, l0, alloc_id, ptr, capacity);
    open_ref_init_perm_RawVec(l);
    init_ref_RawVecInner_(&(*l).inner);
    close RawVec_share_(k, t, l, alloc_id, ptr, capacity);
    leak RawVec_share_(k, t, l, alloc_id, ptr, capacity);

    let klong = open_frac_borrow_strong(k, ref_initialized_(&(*l).inner), q);
    open [?f]ref_initialized_::<RawVecInner<A>>(&(*l).inner)();
    close_ref_initialized_RawVec(l, f);
    close [f]ref_initialized_::<RawVec<T, A>>(l)();
    {
        pred Ctx() = true;
        produce_lem_ptr_chunk frac_borrow_convert_strong(Ctx, scaledp(f, ref_initialized_(l)), klong, f, ref_initialized_(&(*l).inner))() {
            open Ctx();
            open scaledp(f, ref_initialized_(l))();
            open ref_initialized_::<RawVec<T, A>>(l)();
            open_ref_initialized_RawVec(l);
            close [f]ref_initialized_::<RawVecInner<A>>(&(*l).inner)();
        } {
            close Ctx();
            close scaledp(f, ref_initialized_(l))();
            close_frac_borrow_strong(klong, ref_initialized_(&(*l).inner), scaledp(f, ref_initialized_(l)));
            full_borrow_mono(klong, k, scaledp(f, ref_initialized_(l)));
            full_borrow_into_frac(k, scaledp(f, ref_initialized_(l)));
            frac_borrow_implies_scaled(k, f, ref_initialized_(l));
        }
    }
}

lem init_ref_RawVec_m<T, A>(l: *RawVec<T, A>)
    req type_interp::<A>() &*& atomic_mask(Nlft) &*& ref_init_perm(l, ?l0) &*& [_]RawVec_share_(?k, ?t, l0, ?alloc_id, ?ptr, ?capacity) &*& [?q]lifetime_token(k);
    ens type_interp::<A>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]RawVec_share_(k, t, l, alloc_id, ptr, capacity) &*& [_]frac_borrow(k, ref_initialized_(l));
{
    open RawVec_share_(k, t, l0, alloc_id, ptr, capacity);
    open_ref_init_perm_RawVec(l);
    init_ref_RawVecInner_m(&(*l).inner);
    close RawVec_share_(k, t, l, alloc_id, ptr, capacity);
    leak RawVec_share_(k, t, l, alloc_id, ptr, capacity);

    let klong = open_frac_borrow_strong_m(k, ref_initialized_(&(*l).inner), q);
    open [?f]ref_initialized_::<RawVecInner<A>>(&(*l).inner)();
    close_ref_initialized_RawVec(l, f);
    close [f]ref_initialized_::<RawVec<T, A>>(l)();
    {
        pred Ctx() = true;
        produce_lem_ptr_chunk frac_borrow_convert_strong(Ctx, scaledp(f, ref_initialized_(l)), klong, f, ref_initialized_(&(*l).inner))() {
            open Ctx();
            open scaledp(f, ref_initialized_(l))();
            open ref_initialized_::<RawVec<T, A>>(l)();
            open_ref_initialized_RawVec(l);
            close [f]ref_initialized_::<RawVecInner<A>>(&(*l).inner)();
        } {
            close Ctx();
            close scaledp(f, ref_initialized_(l))();
            close_frac_borrow_strong_m();
            full_borrow_mono(klong, k, scaledp(f, ref_initialized_(l)));
            full_borrow_into_frac_m(k, scaledp(f, ref_initialized_(l)));
            frac_borrow_implies_scaled(k, f, ref_initialized_(l));
        }
    }
}

pred<T, A> <RawVec<T, A>>.share(k, t, l) = [_]RawVec_share_(k, t, l, ?alloc_id, ?ptr, ?capacity);

lem RawVec_share_mono<T, A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *RawVec<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& lifetime_inclusion(k1, k) == true &*& [_]RawVec_share::<T, A>(k, t, l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]RawVec_share::<T, A>(k1, t, l);
{
    open RawVec_share::<T, A>(k, t, l);
    RawVec_share__mono(k, k1, t, l);
    close RawVec_share::<T, A>(k1, t, l);
    leak RawVec_share::<T, A>(k1, t, l);
}

lem RawVec_share_full<T, A>(k: lifetime_t, t: thread_id_t, l: *RawVec<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*& full_borrow(k, RawVec_full_borrow_content::<T, A>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*& [_]RawVec_share::<T, A>(k, t, l) &*& [q]lifetime_token(k);
{
    let klong = open_full_borrow_strong_m(k, RawVec_full_borrow_content::<T, A>(t, l), q);
    open RawVec_full_borrow_content::<T, A>(t, l)();
    let self_ = *l;
    points_to_limits(&(*l).inner.alloc);
    open <RawVec<T, A>>.own(t, self_);
    open RawVec(t, self_, ?alloc_id, ?ptr, ?capacity);
    open RawVecInner(t, self_.inner, Layout::new::<T>(), alloc_id, ptr as *u8, capacity);
    {
        pred Ctx() =
            if capacity * std::mem::size_of::<T>() == 0 {
                true
            } else {
                Layout::new::<T>().repeat(capacity) == some(pair(?allocLayout, ?stride)) &*&
                alloc_block_in(alloc_id, ptr as *u8, allocLayout)
            } &*&
            array_at_lft_(alloc_id.lft, ptr, capacity, _);
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).inner.alloc, alloc_id), RawVecInner_frac_borrow_content(&(*l).inner, Layout::new::<T>(), ptr as *u8, capacity)), klong, RawVec_full_borrow_content(t, l))() {
            open Ctx();
            open sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).inner.alloc, alloc_id), RawVecInner_frac_borrow_content(&(*l).inner, Layout::new::<T>(), ptr as *u8, capacity))();
            std::alloc::open_Allocator_full_borrow_content_(t, &(*l).inner.alloc, alloc_id);
            open RawVecInner_frac_borrow_content::<A>(&(*l).inner, Layout::new::<T>(), ptr as *u8, capacity)();
            close RawVecInner(t, (*l).inner, Layout::new::<T>(), alloc_id, ptr as *u8, capacity);
            close RawVec(t, *l, alloc_id, ptr, capacity);
            close <RawVec<T, A>>.own(t, *l);
            close RawVec_full_borrow_content::<T, A>(t, l)();
        } {
            close Ctx();
            std::alloc::close_Allocator_full_borrow_content_(t, &(*l).inner.alloc);
            close RawVecInner_frac_borrow_content::<A>(&(*l).inner, Layout::new::<T>(), ptr as *u8, capacity)();
            close sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).inner.alloc, alloc_id), RawVecInner_frac_borrow_content(&(*l).inner, Layout::new::<T>(), ptr as *u8, capacity))();
            close_full_borrow_strong_m(klong, RawVec_full_borrow_content(t, l), sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).inner.alloc, alloc_id), RawVecInner_frac_borrow_content(&(*l).inner, Layout::new::<T>(), ptr as *u8, capacity)));
            full_borrow_mono(klong, k, sep(std::alloc::Allocator_full_borrow_content_(t, &(*l).inner.alloc, alloc_id), RawVecInner_frac_borrow_content(&(*l).inner, Layout::new::<T>(), ptr as *u8, capacity)));
            full_borrow_split_m(k, std::alloc::Allocator_full_borrow_content_(t, &(*l).inner.alloc, alloc_id), RawVecInner_frac_borrow_content(&(*l).inner, Layout::new::<T>(), ptr as *u8, capacity));
        }
    }
    std::alloc::share_Allocator_full_borrow_content_m(k, t, &(*l).inner.alloc, alloc_id);
    full_borrow_into_frac_m(k, RawVecInner_frac_borrow_content(&(*l).inner, Layout::new::<T>(), ptr as *u8, capacity));
    close RawVecInner_share_::<A>(k, t, &(*l).inner, Layout::new::<T>(), alloc_id, ptr as *u8, capacity);
    leak RawVecInner_share_::<A>(k, t, &(*l).inner, Layout::new::<T>(), alloc_id, ptr as *u8, capacity);
    close RawVec_share_::<T, A>(k, t, l, alloc_id, ptr, capacity);
    leak RawVec_share_::<T, A>(k, t, l, alloc_id, ptr, capacity);
    close RawVec_share::<T, A>(k, t, l);
    leak RawVec_share::<T, A>(k, t, l);
}

lem RawVec_sync<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Sync(typeid(RawVec<T, A>)) == true &*& [_]RawVec_share::<T, A>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]RawVec_share::<T, A>(k, t1, l);
{
    open RawVec_share::<T, A>(k, t0, l);
    RawVec_sync_::<T, A>(t1);
    close RawVec_share::<T, A>(k, t1, l);
    leak RawVec_share::<T, A>(k, t1, l);
}

lem init_ref_RawVec<T, A>(l: *RawVec<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& ref_init_perm(l, ?l0) &*& [_]RawVec_share::<T, A>(?k, ?t, l0) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]RawVec_share::<T, A>(k, t, l) &*& [_]frac_borrow(k, ref_initialized_(l));
{
    open RawVec_share::<T, A>(k, t, l0);
    open RawVec_share_(k, t, l0, ?alloc_id, ?ptr, ?capacity);
    open_ref_init_perm_RawVec(l);
    init_ref_RawVecInner_m(&(*l).inner);
    close RawVec_share_(k, t, l, alloc_id, ptr, capacity);
    leak RawVec_share_(k, t, l, alloc_id, ptr, capacity);
    close RawVec_share::<T, A>(k, t, l);
    leak RawVec_share::<T, A>(k, t, l);

    let klong = open_frac_borrow_strong_m(k, ref_initialized_(&(*l).inner), q);
    open [?f]ref_initialized_::<RawVecInner<A>>(&(*l).inner)();
    close_ref_initialized_RawVec(l, f);
    close [f]ref_initialized_::<RawVec<T, A>>(l)();
    {
        pred Ctx() = true;
        produce_lem_ptr_chunk frac_borrow_convert_strong(Ctx, scaledp(f, ref_initialized_(l)), klong, f, ref_initialized_(&(*l).inner))() {
            open Ctx();
            open scaledp(f, ref_initialized_(l))();
            open ref_initialized_::<RawVec<T, A>>(l)();
            open_ref_initialized_RawVec(l);
            close [f]ref_initialized_::<RawVecInner<A>>(&(*l).inner)();
        } {
            close Ctx();
            close scaledp(f, ref_initialized_(l))();
            close_frac_borrow_strong_m();
            full_borrow_mono(klong, k, scaledp(f, ref_initialized_(l)));
            full_borrow_into_frac_m(k, scaledp(f, ref_initialized_(l)));
            frac_borrow_implies_scaled(k, f, ref_initialized_(l));
        }
    }
}

fix RawVec::alloc<T, A>(self_: RawVec<T, A>) -> A { self_.inner.alloc() }

lem RawVec_into_raw_parts<T, A>(self_: RawVec<T, A>)
    req RawVec(?t, self_, ?alloc_id, ?ptr, ?capacity);
    ens Allocator(t, self_.alloc(), alloc_id) &*&
        if capacity * std::mem::size_of::<T>() == 0 {
            true
        } else {
            Layout::new::<T>().repeat(capacity) == some(pair(?allocLayout, ?stride)) &*&
            alloc_block_in(alloc_id, ptr as *u8, allocLayout)
        };
{
    open RawVec(t, self_, alloc_id, ptr, capacity);
    RawVecInner_into_raw_parts(self_.inner);
}

@*/

impl<T> RawVec<T, Global> {
    /// Creates the biggest possible `RawVec` (on the system heap)
    /// without allocating. If `T` has positive size, then this makes a
    /// `RawVec` with capacity `0`. If `T` is zero-sized, then it makes a
    /// `RawVec` with capacity `usize::MAX`. Useful for implementing
    /// delayed allocation.
    #[must_use]
    pub(crate) const fn new() -> Self
    //@ req true;
    /*@
    ens RawVec(currentThread, result, ?id, ?p, ?cap) &*&
        array_at_lft_(id.lft, p, cap, _) &*&
        p == std::mem::align_of::<T>() as *T &*& cap == logical_capacity(Cap::new(0), std::mem::size_of::<T>()) &*&
        result.inner.cap.as_inner() == 0;
    @*/
    //@ on_unwind_ens false;
    /*@ safety_proof { let outcome = call(); assert outcome == returning(?r); close <RawVec<T, alloc::Global>>.own(_t, r); } @*/
    {
        //@ close <alloc::Global>.own(currentThread, alloc::Global {});
        //@ std::alloc::open_Allocator_own(alloc::Global {});
        Self::new_in(Global)
    }

    /// Creates a `RawVec` (on the system heap) with exactly the
    /// capacity and alignment requirements for a `[T; capacity]`. This is
    /// equivalent to calling `RawVec::new` when `capacity` is `0` or `T` is
    /// zero-sized. Note that if `T` is zero-sized this means you will
    /// *not* get a `RawVec` with the requested capacity.
    ///
    /// Non-fallible version of `try_with_capacity`
    ///
    /// # Panics
    ///
    /// Panics if the requested capacity exceeds `isize::MAX` bytes.
    ///
    /// # Aborts
    ///
    /// Aborts on OOM.
    #[cfg(not(any(no_global_oom_handling, test)))]
    #[must_use]
    #[inline]
    pub(crate) fn with_capacity(capacity: usize) -> Self {
        Self { inner: RawVecInner::with_capacity(capacity, T::LAYOUT), _marker: PhantomData }
    }

    /// Like `with_capacity`, but guarantees the buffer is zeroed.
    #[cfg(not(any(no_global_oom_handling, test)))]
    #[must_use]
    #[inline]
    pub(crate) fn with_capacity_zeroed(capacity: usize) -> Self {
        Self {
            inner: unsafe { RawVecInner::with_capacity_zeroed_in(capacity, Global, T::LAYOUT) },
            _marker: PhantomData,
        }
    }
}

impl RawVecInner<Global> {
    #[cfg(not(any(no_global_oom_handling, test)))]
    #[must_use]
    #[inline]
    fn with_capacity(capacity: usize, elem_layout: Layout) -> Self {
        match unsafe { Self::try_allocate_in(capacity, AllocInit::Uninitialized, Global, elem_layout) } {
            Ok(res) => res,
            Err(err) => handle_error(err),
        }
    }
}

/*@
lem zeroed_bytes(bytes: list<u8>)
    req forall(bytes, (eq)(0 as u8)) == true;
    ens forall(map(some, bytes), (eq)(some(0 as u8))) == true;
{
    match bytes {
        nil => {}
        cons(byte, rest) => { zeroed_bytes(rest); }
    }
}
@*/

// Tiny Vecs are dumb. Skip to:
// - 8 if the element size is 1, because any heap allocator is likely
//   to round up a request of less than 8 bytes to at least 8 bytes.
// - 4 if elements are moderate-sized (<= 1 KiB).
// - 1 otherwise, to avoid wasting too much space for very short Vecs.
const fn min_non_zero_cap(size: usize) -> usize
//@ req true;
//@ ens result == if size == 1 { 8 } else { if size <= 1024 { 4 } else { 1 } };
//@ on_unwind_ens false;
{
    if size == 1 {
        8
    } else if size <= 1024 {
        4
    } else {
        1
    }
}

#[rustc_const_unstable(feature = "const_heap", issue = "79597")]
#[rustfmt::skip] // FIXME(fee1-dead): temporary measure before rustfmt is bumped
const impl<T, A: [const] Allocator + [const] Destruct> RawVec<T, A> {
    /// Like `with_capacity`, but parameterized over the choice of
    /// allocator for the returned `RawVec`.
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    pub(crate) fn with_capacity_in(capacity: usize, alloc: A) -> Self
    //@ req thread_token(currentThread) &*& Allocator(currentThread, alloc, ?id);
    /*@
    ens thread_token(currentThread) &*& RawVec(currentThread, result, id, ?p, ?cap) &*&
        array_at_lft_(id.lft, p, cap, _) &*&
        cap == (if std::mem::size_of::<T>() == 0 { usize::MAX } else { capacity });
    @*/
    //@ on_unwind_ens thread_token(currentThread);
    /*@
    safety_proof {
        std::alloc::open_Allocator_own(alloc);
        let outcome = call();
        match outcome {
            returning(r) => { close <RawVec<T, A>>.own(_t, r); }
            unwinding => {}
        }
    }
    @*/
    {
        //@ size_align::<T>();
        let out = Self {
            inner: unsafe { RawVecInner::with_capacity_in(capacity, alloc, T::LAYOUT) },
            _marker: PhantomData,
        };
        //@ close RawVec(currentThread, out, id, ?p, ?cap);
        //@ u8s_at_lft__to_array_at_lft_(p, cap);
        out
    }

    /// A specialized version of `self.reserve(len, 1)` which requires the
    /// caller to ensure `len == self.capacity()`.
    #[cfg(not(no_global_oom_handling))]
    #[inline(never)]
    pub(crate) fn grow_one(&mut self)
    /*@
    req thread_token(currentThread) &*& *self |-> ?v &*& RawVec(currentThread, v, ?id, ?p, ?n) &*&
        array_at_lft_(id.lft, p, n, ?values);
    @*/
    /*@
    ens thread_token(currentThread) &*& *self |-> ?w &*& RawVec(currentThread, w, id, ?q, ?cap) &*&
        n < cap &*& array_at_lft_(id.lft, q, cap, ?grown) &*& take(n, grown) == values;
    @*/
    /*@
    on_unwind_ens thread_token(currentThread) &*& *self |-> ?w &*&
        RawVec(currentThread, w, id, p, n) &*& array_at_lft_(id.lft, p, n, values);
    @*/
    /*@
    safety_proof {
        open <RawVec<T, A>>.own(_t, *self);
        call();
        close <RawVec<T, A>>.own(_t, *self);
    }
    @*/
    {
        //@ size_align::<T>();
        //@ RawVec_inv2::<T, A>();
        //@ open_points_to(self);
        //@ close_points_to(&(*self).inner);
        //@ open RawVec(currentThread, v, id, p, n);
        //@ array_at_lft__to_u8s_at_lft_(p, n);
        //@ assert array_at_lft_(id.lft, p as *u8, _, ?before);
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        unsafe { self.inner.grow_one(T::LAYOUT)/*@~unwind {
            open_points_to(&(*self).inner);
            close_points_to(self);
            u8s_at_lft__to_array_at_lft_(p, n);
            close RawVec(currentThread, *self, id, p, n);
        } @*/ }
        //@ open_points_to(&(*self).inner);
        //@ close_points_to(self);
        //@ assert *self |-> ?w;
        //@ close RawVec(currentThread, w, id, ?q, ?cap);
        //@ assert array_at_lft_(id.lft, q as *u8, _, ?after);
        //@ assert take(n * std::mem::size_of::<T>(), after) == before;
        //@ vals__of_u8s__take::<T>(n, after, cap);
        //@ u8s_at_lft__to_array_at_lft_(q, cap);
    }
}

impl<T, A: Allocator> RawVec<T, A> {
    #[cfg(not(no_global_oom_handling))]
    pub(crate) const MIN_NON_ZERO_CAP: usize = min_non_zero_cap(size_of::<T>());

    /// Like `new`, but parameterized over the choice of allocator for
    /// the returned `RawVec`.
    #[inline]
    pub(crate) const fn new_in(alloc: A) -> Self
    //@ req Allocator(currentThread, alloc, ?id);
    /*@
    ens RawVec(currentThread, result, id, ?p, ?cap) &*& array_at_lft_(id.lft, p, cap, _) &*&
        p == std::mem::align_of::<T>() as *T &*& cap == logical_capacity(Cap::new(0), std::mem::size_of::<T>()) &*&
        result.inner.cap.as_inner() == 0;
    @*/
    //@ on_unwind_ens false;
    /*@ safety_proof { std::alloc::open_Allocator_own(alloc); let outcome = call(); assert outcome == returning(?r); close <RawVec<T, A>>.own(_t, r); } @*/
    {
        // Check assumption made in `current_memory`
        //@ size_align::<T>();
        //@ std::alloc::Layout_inv(Layout::new::<T>());
        //@ std::mem::Alignment_as_nonzero_usize_new(std::mem::align_of::<T>());
        //@ div_rem_nonneg_unique(std::mem::align_of::<T>(), std::mem::align_of::<T>(), 1, 0);
        const { assert!(T::LAYOUT.size() % T::LAYOUT.align() == 0) };
        let out = Self { inner: RawVecInner::new_in(alloc, Alignment::of::<T>()), _marker: PhantomData };
        //@ let layout = Layout::new::<T>();
        //@ let cap = logical_capacity(out.inner.cap, layout.size());
        //@ let p = out.inner.ptr.as_ptr();
        //@ std::alloc::Layout_repeat_size_aligned_intro(layout, cap);
        //@ close RawVecInner(currentThread, out.inner, layout, id, p, cap);
        //@ close RawVec(currentThread, out, id, p as *T, cap);
        //@ close array_at_lft_::<u8>(id.lft, p, 0, []);
        //@ u8s_at_lft__to_array_at_lft_(p as *T, cap);
        out
    }

    /// Like `try_with_capacity`, but parameterized over the choice of
    /// allocator for the returned `RawVec`.
    #[inline]
    pub(crate) fn try_with_capacity_in(capacity: usize, alloc: A) -> Result<Self, TryReserveError> {
        match RawVecInner::try_with_capacity_in(capacity, alloc, T::LAYOUT) {
            Ok(inner) => Ok(Self { inner, _marker: PhantomData }),
            Err(e) => Err(e),
        }
    }

    /// Like `with_capacity_zeroed`, but parameterized over the choice
    /// of allocator for the returned `RawVec`.
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    pub(crate) fn with_capacity_zeroed_in(capacity: usize, alloc: A) -> Self
    //@ req thread_token(currentThread) &*& Allocator(currentThread, alloc, ?id);
    /*@
    ens thread_token(currentThread) &*& RawVec(currentThread, result, id, ?p, ?cap) &*&
        array_at_lft_(id.lft, p as *u8, cap * std::mem::size_of::<T>(), ?bytes) &*&
        forall(bytes, (eq)(some(0 as u8))) == true &*&
        cap == (if std::mem::size_of::<T>() == 0 { usize::MAX } else { capacity });
    @*/
    //@ on_unwind_ens thread_token(currentThread);
    /*@
    safety_proof {
        std::alloc::open_Allocator_own(alloc);
        let outcome = call();
        match outcome {
            returning(r) => {
                assert RawVec(_t, r, _, ?p, ?cap);
                RawVec_inv2::<T, A>();
                u8s_at_lft__to_array_at_lft_(p, cap);
                close <RawVec<T, A>>.own(_t, r);
            }
            unwinding => {}
        }
    }
    @*/
    {
        //@ size_align::<T>();
        let out = Self {
            inner: unsafe { RawVecInner::with_capacity_zeroed_in(capacity, alloc, T::LAYOUT) },
            _marker: PhantomData,
        };
        //@ close RawVec(currentThread, out, id, ?p, ?cap);
        out
    }

    /// Converts the entire buffer into `Box<[MaybeUninit<T>]>` with the specified `len`.
    ///
    /// Note that this will correctly reconstitute any `cap` changes
    /// that may have been performed. (See description of type for details.)
    ///
    /// # Safety
    ///
    /// * `len` must be greater than or equal to the most recently requested capacity, and
    /// * `len` must be less than or equal to `self.capacity()`.
    ///
    /// Note, that the requested capacity and `self.capacity()` could differ, as
    /// an allocator could overallocate and return a greater memory block than requested.
    pub(crate) unsafe fn into_box(/*@~mut@*/ self, len: usize) -> Box<[MaybeUninit<T>], A> {
        // Sanity-check one half of the safety requirement (we cannot check the other half).
        debug_assert!(
            len <= self.capacity(),
            "`len` must be smaller than or equal to `self.capacity()`"
        );

        let /*@~mut@*/ me = ManuallyDrop::new(self);
        let slice = me.ptr().cast::<MaybeUninit<T>>().cast_slice(len);
        // SAFETY: `slice` is a valid pointer for `len` `T`s, and the
        // above `ManuallyDrop` ensures that the destructor of `me` which
        // would free the allocation is never run. The caller upholds that
        // `len` meets or exceeds the last requested capacity, ensuring that
        // the layout generated when dropping the resulting `Box` fits the
        // allocation the `RawVec` created.
        //
        // Moving the allocator out of `me.inner` is also sound since it is
        // never accessed after this point.
        unsafe { Box::from_raw_in(slice, ptr::read(&me.inner.alloc)) }
    }

    /// Reconstitutes a `RawVec` from a pointer, capacity, and allocator.
    ///
    /// # Safety
    ///
    /// The `ptr` must be allocated (via the given allocator `alloc`), and with the given
    /// `capacity`.
    /// The `capacity` cannot exceed `isize::MAX` for sized types. (only a concern on 32-bit
    /// systems). For ZSTs capacity is ignored.
    /// If the `ptr` and `capacity` come from a `RawVec` created via `alloc`, then this is
    /// guaranteed.
    #[inline]
    pub(crate) const unsafe fn from_raw_parts_in(ptr: *mut T, capacity: usize, alloc: A) -> Self
    //@ req ptr as usize != 0 &*& (std::mem::size_of::<T>() == 0 || capacity <= isize::MAX);
    /*@
    ens result.inner.ptr.as_ptr() == ptr as *u8 &*& result.inner.alloc == alloc &*&
        result.inner.cap.as_inner() == if std::mem::size_of::<T>() == 0 { 0 } else { capacity };
    @*/
    //@ on_unwind_ens false;
    {
        // SAFETY: Precondition passed to the caller
        unsafe {
            //@ std::num::niche_types::UsizeNoHighBit_as_inner_new(if std::mem::size_of::<T>() == 0 { 0 } else { capacity });
            let ptr = ptr.cast();
            let capacity = new_cap::<T>(capacity);
            Self {
                inner: RawVecInner::from_raw_parts_in(ptr, capacity, alloc),
                _marker: PhantomData,
            }
        }
    }

    /// A convenience method for hoisting the non-null precondition out of [`RawVec::from_raw_parts_in`].
    ///
    /// # Safety
    ///
    /// See [`RawVec::from_raw_parts_in`].
    #[inline]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    pub(crate) const unsafe fn from_nonnull_in(ptr: NonNull<T>, capacity: usize, alloc: A) -> Self
    //@ req std::mem::size_of::<T>() == 0 || capacity <= isize::MAX;
    /*@
    ens result.inner.ptr.as_ptr() == ptr.as_ptr() as *u8 &*& result.inner.alloc == alloc &*&
        result.inner.cap.as_inner() == if std::mem::size_of::<T>() == 0 { 0 } else { capacity };
    @*/
    //@ on_unwind_ens false;
    {
        // SAFETY: Precondition passed to the caller
        unsafe {
            //@ std::ptr::NonNull_Sized_as_ptr(ptr);
            //@ std::num::niche_types::UsizeNoHighBit_as_inner_new(if std::mem::size_of::<T>() == 0 { 0 } else { capacity });
            let ptr = ptr.cast();
            let capacity = new_cap::<T>(capacity);
            Self { inner: RawVecInner::from_nonnull_in(ptr, capacity, alloc), _marker: PhantomData }
        }
    }

    /// Gets a raw pointer to the start of the allocation. Note that this is
    /// `NonNull::dangling()` if `capacity == 0` or `T` is zero-sized. In the former case, you must
    /// be careful.
    #[inline]
    pub(crate) const fn ptr(&self) -> *mut T
    /*@
    req exists::<bool>(?snapshot) &*& if snapshot {
        [?fraction](*self |-> ?r) &*& ens [fraction](*self |-> r) &*& result == r.inner.ptr.as_ptr() as *T
        on_unwind_ens false
    } else {
        [_]RawVec_share_(?k, ?t, self, ?id, ?ptr, ?cap) &*& [?q]lifetime_token(k) &*&
        ens [q]lifetime_token(k) &*& result == ptr on_unwind_ens false
    };
    @*/
    //@ ens true;
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open <RawVec<T, A>>.share(?k, _t, self);
        close exists(false);
        call();
    }
    @*/
    {
        //@ let child = precreate_ref(&(*self).inner);
        /*@
        if snapshot {
            assert [?fraction](*self |-> ?snap);
            open_points_to(self); close_points_to(&(*self).inner, fraction);
            init_ref_readonly(child, 1/2);
        } else {
            assert [_]RawVec_share_(?k, ?t, self, ?id, ?ptr, ?cap);
            assert [?q]lifetime_token(k);
            open RawVec_share_(k, t, self, id, ptr, cap);
            init_ref_RawVecInner_(child);
            open_frac_borrow(k, ref_initialized_(child), q/2);
            open [?f]ref_initialized_::<RawVecInner<A>>(child)();
        }
        @*/
        //@ close exists(snapshot);
        let value = self.inner.ptr();
        /*@
        if snapshot {
            end_ref_readonly(child);
            assert [?fraction](*self).inner |-> _;
            open_points_to(&(*self).inner); close_points_to(self, fraction);
        } else {
            assert [?f]ref_initialized(child);
            close [f]ref_initialized_::<RawVecInner<A>>(child)();
            close_frac_borrow(f, ref_initialized_(child));
        }
        @*/
        value
    }

    #[inline]
    pub(crate) const fn non_null(&self) -> NonNull<T>
    /*@
    req exists::<bool>(?snapshot) &*& if snapshot {
        [?f](*self |-> ?r) &*& ens [f](*self |-> r) &*& result.as_ptr() == r.inner.ptr.as_ptr() as *T
        on_unwind_ens false
    } else {
        [_]RawVec_share_(?k, ?t, self, ?id, ?p, ?cap) &*& [?q]lifetime_token(k) &*&
        ens [q]lifetime_token(k) &*& result.as_ptr() == p on_unwind_ens false
    };
    @*/
    //@ ens true;
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open <RawVec<T, A>>.share(?k, _t, self);
        close exists(false);
        let outcome = call();
        assert outcome == returning(?nn);
        std::ptr::close_NonNull_own::<T>(_t, nn);
    }
    @*/
    {
        //@ let child = precreate_ref(&(*self).inner);
        /*@
        if snapshot {
            assert [?f](*self |-> ?snap);
            open_points_to(self); close_points_to(&(*self).inner, f);
            init_ref_readonly(child, 1/2);
        } else {
            assert [_]RawVec_share_(?k, ?t, self, ?id, ?p, ?cap);
            assert [?q]lifetime_token(k);
            open RawVec_share_(k, t, self, id, p, cap);
            init_ref_RawVecInner_(child);
            open_frac_borrow(k, ref_initialized_(child), q/2);
            open [?f]ref_initialized_::<RawVecInner<A>>(child)();
        }
        @*/
        //@ close exists(snapshot);
        let nn = self.inner.non_null();
        /*@
        if snapshot {
            end_ref_readonly(child);
            assert [?f](*self).inner |-> _;
            open_points_to(&(*self).inner); close_points_to(self, f);
        } else {
            assert [?f]ref_initialized(child);
            close [f]ref_initialized_::<RawVecInner<A>>(child)();
            close_frac_borrow(f, ref_initialized_(child));
        }
        @*/
        nn
    }

    /// Gets the capacity of the allocation.
    ///
    /// This will always be `usize::MAX` if `T` is zero-sized.
    #[inline]
    pub(crate) const fn capacity(&self) -> usize
    /*@
    req exists::<bool>(?snapshot) &*& if snapshot {
        [?fraction](*self |-> ?r) &*& ens [fraction](*self |-> r) &*& result == logical_capacity(r.inner.cap, std::mem::size_of::<T>()) on_unwind_ens false
    } else {
        [_]RawVec_share_(?k, ?t, self, ?id, ?ptr, ?cap) &*& [?q]lifetime_token(k) &*&
        ens [q]lifetime_token(k) &*& result == cap on_unwind_ens false
    };
    @*/
    //@ ens true;
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open <RawVec<T, A>>.share(?k, _t, self);
        close exists(false);
        call();
    }
    @*/
    {
        //@ let child = precreate_ref(&(*self).inner);
        /*@
        if snapshot {
            assert [?fraction](*self |-> ?snap);
            open_points_to(self); close_points_to(&(*self).inner, fraction);
            init_ref_readonly(child, 1/2);
        } else {
            assert [_]RawVec_share_(?k, ?t, self, ?id, ?ptr, ?cap);
            assert [?q]lifetime_token(k);
            open RawVec_share_(k, t, self, id, ptr, cap);
            init_ref_RawVecInner_(child);
            open_frac_borrow(k, ref_initialized_(child), q/2);
            open [?f]ref_initialized_::<RawVecInner<A>>(child)();
        }
        @*/
        //@ close exists(snapshot);
        let value = self.inner.capacity(size_of::<T>());
        /*@
        if snapshot {
            end_ref_readonly(child);
            assert [?fraction](*self).inner |-> _;
            open_points_to(&(*self).inner); close_points_to(self, fraction);
        } else {
            assert [?f]ref_initialized(child);
            close [f]ref_initialized_::<RawVecInner<A>>(child)();
            close_frac_borrow(f, ref_initialized_(child));
        }
        @*/
        value
    }

    /// Returns a shared reference to the allocator backing this `RawVec`.
    #[inline]
    pub(crate) const fn allocator(&self) -> &A
    /*@
    req
        [?q]lifetime_token(?k) &*&
        exists(?readOnly) &*&
        if readOnly {
            [_]points_to_shared(k, self, ?self_) &*&
            ens [q]lifetime_token(k) &*&
                [_]points_to_shared(k, result, self_.alloc()) &*&
                [_]frac_borrow(k, ref_initialized_(result))
            on_unwind_ens [q]lifetime_token(k)
        } else {
            [_]RawVec_share_(k, ?t, self, ?alloc_id, ?ptr, ?capacity) &*&
            ens [q]lifetime_token(k) &*&
                [_]std::alloc::Allocator_share(k, t, result, alloc_id) &*&
                [_]frac_borrow(k, ref_initialized_(result))
            on_unwind_ens [q]lifetime_token(k)
        };
    @*/
    //@ ens true;
    //@ on_unwind_ens [q]lifetime_token(k);
    /*@
    safety_proof {
        open <RawVec<T, A>>.share(?k, _t, self);
        close exists(false);
        let outcome = call();
        match outcome {
            returning(result) => { std::alloc::close_Allocator_share(k, _t, result); }
            unwinding => {}
        }
    }
    @*/
    {
        //@ let inner_ref = precreate_ref(&(*self).inner);
        /*@
        if readOnly {
            open points_to_shared(k, self, ?self_);
            open_frac_borrow_strong_(k, mk_points_to(self, self_), q);
            open [?f]mk_points_to::<RawVec<T, A>>(self, self_)();
            open_points_to(self);
            close [f]mk_points_to::<RawVecInner<A>>(&(*self).inner, self_.inner)();
            close scaledp(f, mk_points_to(&(*self).inner, self_.inner))();
            produce_lem_ptr_chunk restore_frac_borrow(True, scaledp(f, mk_points_to(&(*self).inner, self_.inner)), f, mk_points_to(self, self_))() {
                open scaledp(f, mk_points_to(&(*self).inner, self_.inner))();
                open mk_points_to::<RawVecInner<A>>(&(*self).inner, self_.inner)();
                open_points_to(&(*self).inner);
                close_points_to(self, f);
                close [f]mk_points_to::<RawVec<T, A>>(self, self_)();
            } {
                close_frac_borrow_strong_();
            }
            full_borrow_into_frac(k, scaledp(f, mk_points_to(&(*self).inner, self_.inner)));
            frac_borrow_implies_scaled(k, f, mk_points_to(&(*self).inner, self_.inner));
            close points_to_shared(k, &(*self).inner, self_.inner);
            leak points_to_shared(k, &(*self).inner, self_.inner);
            init_ref_readonly_points_to_shared(inner_ref);
        } else {
            open RawVec_share_(k, ?t, self, ?alloc_id, ?ptr, ?capacity);
            init_ref_RawVecInner_(inner_ref);
        }
        @*/
        //@ open_frac_borrow(k, ref_initialized_(inner_ref), q/2);
        //@ open [?f]ref_initialized_::<RawVecInner<A>>(inner_ref)();
        let r = self.inner.allocator()/*@~unwind {
            close [f]ref_initialized_::<RawVecInner<A>>(inner_ref)();
            close_frac_borrow(f, ref_initialized_(inner_ref));
        } @*/;
        //@ assert [f]ref_initialized::<RawVecInner<A>>(inner_ref);
        //@ close [f]ref_initialized_::<RawVecInner<A>>(inner_ref)();
        //@ close_frac_borrow(f, ref_initialized_(inner_ref));
        r
    }

    /// Ensures that the buffer contains at least enough space to hold `len +
    /// additional` elements. If it doesn't already have enough capacity, will
    /// reallocate enough space plus comfortable slack space to get amortized
    /// *O*(1) behavior. Will limit this behavior if it would needlessly cause
    /// itself to panic.
    ///
    /// If `len` exceeds `self.capacity()`, this may fail to actually allocate
    /// the requested space. This is not really unsafe, but the unsafe
    /// code *you* write that relies on the behavior of this function may break.
    ///
    /// This is ideal for implementing a bulk-push operation like `extend`.
    ///
    /// # Panics
    ///
    /// Panics if the new capacity exceeds `isize::MAX` _bytes_.
    ///
    /// # Aborts
    ///
    /// Aborts on OOM.
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    pub(crate) fn reserve(&mut self, len: usize, additional: usize)
    /*@
    req thread_token(currentThread) &*& *self |-> ?before &*&
        RawVec(currentThread, before, ?id, ?p, ?cap) &*& array_at_lft_(id.lft, p, cap, ?slots);
    @*/
    /*@
    ens thread_token(currentThread) &*& *self |-> ?after &*&
        RawVec(currentThread, after, id, ?p1, ?cap1) &*& array_at_lft_(id.lft, p1, cap1, ?slots1) &*&
        cap <= cap1 &*& take(cap, slots1) == slots &*& (len > cap || len + additional <= cap1);
    @*/
    /*@
    on_unwind_ens thread_token(currentThread) &*& *self |-> ?after &*&
        RawVec(currentThread, after, id, p, cap) &*& array_at_lft_(id.lft, p, cap, slots);
    @*/
    /*@
    safety_proof {
        open <RawVec<T, A>>.own(_t, *self);
        let outcome = call();
        match outcome {
            returning(u) => { close <RawVec<T, A>>.own(_t, *self); }
            unwinding => { close <RawVec<T, A>>.own(_t, *self); }
        }
    }
    @*/
    {
        //@ size_align::<T>();
        //@ RawVec_inv2::<T, A>();
        //@ open_points_to(self);
        //@ close_points_to(&(*self).inner);
        //@ open RawVec(currentThread, before, id, p, cap);
        //@ array_at_lft__to_u8s_at_lft_(p, cap);
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        unsafe { self.inner.reserve(len, additional, T::LAYOUT)/*@~unwind {
            open_points_to(&(*self).inner);
            close_points_to(self);
            u8s_at_lft__to_array_at_lft_(p, cap);
            close RawVec(currentThread, *self, id, p, cap);
        } @*/ }
        //@ open_points_to(&(*self).inner);
        //@ close_points_to(self);
        //@ assert RawVecInner(currentThread, _, _, id, ?bytes, ?cap1);
        //@ assert array_at_lft_(id.lft, bytes, _, ?after_bytes);
        //@ vals__of_u8s__take::<T>(cap, after_bytes, cap1);
        //@ u8s_at_lft__to_array_at_lft_(bytes as *T, cap1);
        //@ close RawVec(currentThread, *self, id, bytes as *T, cap1);
    }

    /// The same as `reserve`, but returns on errors instead of panicking or aborting.
    pub(crate) fn try_reserve(
        &mut self,
        len: usize,
        additional: usize,
    ) -> Result<(), TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        RawVec(t, self0, ?alloc_id, ?ptr0, ?capacity0) &*& array_at_lft_(alloc_id.lft, ptr0, capacity0, ?values0);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        match result {
            Result::Ok(u) =>
                RawVec(t, self1, alloc_id, ?ptr1, ?capacity1) &*& array_at_lft_(alloc_id.lft, ptr1, capacity1, ?values1) &*&
                capacity0 <= capacity1 &*& take(capacity0, values1) == values0 &*&
                len > capacity0 || len + additional <= capacity1,
            Result::Err(e) =>
                RawVec(t, self1, alloc_id, ptr0, capacity0) &*& array_at_lft_(alloc_id.lft, ptr0, capacity0, values0) &*&
                <TryReserveError>.own(t, e)
        };
    @*/
    /*@
    on_unwind_ens thread_token(t) &*& *self |-> ?self1 &*&
        RawVec(t, self1, alloc_id, ptr0, capacity0) &*& array_at_lft_(alloc_id.lft, ptr0, capacity0, values0);
    @*/
    /*@
    safety_proof {
        open <RawVec<T, A>>.own(_t, *self);
        let outcome = call();
        match outcome {
            returning(result) => {
                close <RawVec<T, A>>.own(_t, *self);
                match result {
                    Result::Ok(u) => { tuple_0_eq(u); close_tuple_0_own(_t); }
                    Result::Err(e) => {}
                }
                close <std::result::Result<(), TryReserveError>>.own(_t, result);
            }
            unwinding => { close <RawVec<T, A>>.own(_t, *self); }
        }
    }
    @*/
    {
        //@ size_align::<T>();
        //@ RawVec_inv2::<T, A>();
        //@ open_points_to(self);
        //@ close_points_to(&(*self).inner);
        //@ open RawVec(t, self0, alloc_id, ptr0, capacity0);
        //@ array_at_lft__to_u8s_at_lft_(ptr0, capacity0);
        //@ assert array_at_lft_(alloc_id.lft, ptr0 as *u8, _, ?before);
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        let r = unsafe { self.inner.try_reserve(len, additional, T::LAYOUT)/*@~unwind {
            restore_grow_error(&(*self).inner);
            open_points_to(&(*self).inner);
            close_points_to(self);
            u8s_at_lft__to_array_at_lft_(ptr0, capacity0);
            close RawVec(t, *self, alloc_id, ptr0, capacity0);
        } @*/ };
        /*@ match r {
            Result::Ok(u) => {}
            Result::Err(e) => { restore_grow_error(&(*self).inner); }
        } @*/
        //@ open_points_to(&(*self).inner);
        //@ close_points_to(self);
        //@ assert *self |-> ?self1;
        /*@
        match r {
            Result::Ok(u) => {
                close RawVec(t, self1, alloc_id, ?ptr1, ?capacity1);
                RawVec_inv2::<T, A>();
                assert array_at_lft_(alloc_id.lft, ptr1 as *u8, _, ?after);
                assert take(capacity0 * std::mem::size_of::<T>(), after) == before;
                vals__of_u8s__take::<T>(capacity0, after, capacity1);
                u8s_at_lft__to_array_at_lft_(ptr1, capacity1);
            }
            Result::Err(e) => {
                close RawVec(t, self1, alloc_id, ptr0, capacity0);
                u8s_at_lft__to_array_at_lft_(ptr0, capacity0);
            }
        }
        @*/
        r
    }

    /// Ensures that the buffer contains at least enough space to hold `len +
    /// additional` elements. If it doesn't already, will reallocate the
    /// minimum possible amount of memory necessary. Generally this will be
    /// exactly the amount of memory necessary, but in principle the allocator
    /// is free to give back more than we asked for.
    ///
    /// If `len` exceeds `self.capacity()`, this may fail to actually allocate
    /// the requested space. This is not really unsafe, but the unsafe code
    /// *you* write that relies on the behavior of this function may break.
    ///
    /// # Panics
    ///
    /// Panics if the new capacity exceeds `isize::MAX` _bytes_.
    ///
    /// # Aborts
    ///
    /// Aborts on OOM.
    #[cfg(not(no_global_oom_handling))]
    pub(crate) fn reserve_exact(&mut self, len: usize, additional: usize) {
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        unsafe { self.inner.reserve_exact(len, additional, T::LAYOUT) }
    }

    /// The same as `reserve_exact`, but returns on errors instead of panicking or aborting.
    pub(crate) fn try_reserve_exact(
        &mut self,
        len: usize,
        additional: usize,
    ) -> Result<(), TryReserveError> {
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        unsafe { self.inner.try_reserve_exact(len, additional, T::LAYOUT) }
    }

    /// Shrinks the buffer down to the specified capacity. If the given amount
    /// is 0, actually completely deallocates.
    ///
    /// # Panics
    ///
    /// Panics if the given amount is *larger* than the current capacity.
    ///
    /// # Aborts
    ///
    /// Aborts on OOM.
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    pub(crate) fn shrink_to_fit(&mut self, cap: usize)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        RawVec(t, self0, ?alloc_id, ?ptr0, ?capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0, ?vs0);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        RawVec(t, self1, alloc_id, ?ptr1, ?capacity1) &*&
        array_at_lft_(alloc_id.lft, ptr1, capacity1, take(capacity1, vs0)) &*&
        cap <= capacity0 &*&
        cap <= capacity1 &*&
        capacity1 == if std::mem::size_of::<T>() == 0 { usize::MAX } else { cap };
    @*/
    /*@
    on_unwind_ens thread_token(t) &*& *self |-> ?self1 &*&
        RawVec(t, self1, alloc_id, ptr0, capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0, vs0);
    @*/
    /*@
    safety_proof {
        open <RawVec<T, A>>.own(_t, *self);
        let outcome = call();
        match outcome {
            returning(u) => { close <RawVec<T, A>>.own(_t, *self); }
            unwinding => { close <RawVec<T, A>>.own(_t, *self); }
        }
    }
    @*/
    {
        //@ size_align::<T>();
        //@ open_points_to(self);
        //@ close_points_to(&(*self).inner);
        //@ open RawVec(t, self0, alloc_id, ptr0, capacity0);
        //@ RawVecInner_inv2();
        //@ array_at_lft__to_u8s_at_lft_(ptr0, capacity0);
        //@ assert array_at_lft_::<u8>(_, _, _, ?bs);
        //@ array_at_lft__inv();
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        let r = unsafe { self.inner.shrink_to_fit(cap, T::LAYOUT)/*@~unwind {
            open_points_to(&(*self).inner);
            close_points_to(self);
            u8s_at_lft__to_array_at_lft_(ptr0, capacity0);
            close RawVec(t, *self, alloc_id, ptr0, capacity0);
        } @*/ };
        //@ open_points_to(&(*self).inner);
        //@ close_points_to(self);
        //@ close RawVec(t, *self, alloc_id, ?ptr1, ?capacity1);
        //@ u8s_at_lft__to_array_at_lft_(ptr1, capacity1);
        //@ vals__of_u8s__take::<T>(capacity1, bs, capacity0);
        r
    }

    /// Shrinks the buffer down to the specified capacity. If the given amount
    /// is 0, actually completely deallocates.
    ///
    /// # Errors
    ///
    /// This function returns an error if the allocator cannot shrink the allocation.
    ///
    /// # Panics
    ///
    /// Panics if the given amount is *larger* than the current capacity.
    #[inline]
    pub(crate) fn try_shrink_to_fit(&mut self, cap: usize) -> Result<(), TryReserveError> {
        // SAFETY: Layout is valid for T.
        unsafe { self.inner.try_shrink_to_fit(cap, T::LAYOUT) }
    }
}

#[rustc_const_unstable(feature = "const_heap", issue = "79597")]
const unsafe impl<#[may_dangle] T, A: [const] Allocator + [const] Destruct> Drop for RawVec<T, A> {
    /// Frees the memory owned by the `RawVec` *without* trying to drop its contents.
    fn drop(&mut self)
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?raw &*& <RawVec<T, A>>.own(t, raw);

    //@ ens thread_token(t) &*& (*self).inner |-> ?inner &*& <RawVecInner<A>>.own(t, inner) &*& struct_RawVec_padding(self);
    //@ on_unwind_ens false;
    /*@ safety_proof {
        open <RawVec<T, A>>.full_borrow_content(_t, self)();
        close_points_to(&(*self).inner);
        close_points_to(self);
        call();
    } @*/
    {
        //@ open_points_to(self);
        //@ open <RawVec<T, A>>.own(t, raw);
        //@ open RawVec(t, *self, ?alloc_id, ?ptr, ?capacity);
        //@ array_at_lft__to_u8s_at_lft_(ptr, capacity);
        //@ size_align::<T>();
        // SAFETY: We are in a Drop impl, self.inner will not be used again.
        unsafe { self.inner.deallocate(T::LAYOUT) }
    }
}

#[rustc_const_unstable(feature = "const_heap", issue = "79597")]
#[rustfmt::skip] // FIXME(fee1-dead): temporary measure before rustfmt is bumped
const impl<A: [const] Allocator + [const] Destruct> RawVecInner<A> {
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    unsafe fn with_capacity_in(capacity: usize, alloc: A, elem_layout: Layout) -> Self
    /*@
    req thread_token(currentThread) &*& Allocator(currentThread, alloc, ?id) &*&
        elem_layout.size() % elem_layout.align() == 0;
    @*/
    /*@
    ens thread_token(currentThread) &*& RawVecInner(currentThread, result, elem_layout, id, ?p, ?cap) &*&
        array_at_lft_(id.lft, p, cap * elem_layout.size(), _) &*&
        cap == (if elem_layout.size() == 0 { usize::MAX } else { capacity });
    @*/
    //@ on_unwind_ens thread_token(currentThread);
    {
        match unsafe { Self::try_allocate_in(capacity, AllocInit::Uninitialized, alloc, elem_layout) } {
            Ok(/*@~mut@*/ this) => {
                //@ let k = begin_lifetime();
                //@ share_RawVecInner(k, &this);
                //@ let receiver = precreate_ref(&this);
                //@ init_ref_RawVecInner_(receiver);
                //@ open_frac_borrow(k, ref_initialized_(receiver), 1/2);
                //@ open [?f]ref_initialized_::<RawVecInner<A>>(receiver)();
                unsafe {
                    // Make it more obvious that a subsequent Vec::reserve(capacity) will not allocate.
                    hint::assert_unchecked(!this.needs_to_grow(0, capacity, elem_layout));
                }
                //@ close [f]ref_initialized_::<RawVecInner<A>>(receiver)();
                //@ close_frac_borrow(f, ref_initialized_(receiver));
                //@ end_lifetime(k);
                //@ end_share_RawVecInner(&this);
                //@ open_points_to(&this);
                this
            }
            Err(err) => {
                //@ assert <std::result::Result<RawVecInner<A>, TryReserveError>>.own(currentThread, ?returned_result);
                //@ open <std::result::Result<RawVecInner<A>, TryReserveError>>.own(currentThread, returned_result);
                handle_error(err)
            },
        }
    }

    unsafe fn try_allocate_in(
        capacity: usize,
        init: AllocInit,
        /*@~mut@*/ alloc: A,
        elem_layout: Layout,
    ) -> Result<Self, TryReserveError>
    /*@
    req thread_token(currentThread) &*& Allocator(currentThread, alloc, ?id) &*&
        elem_layout.size() % elem_layout.align() == 0;
    @*/
    /*@
    ens thread_token(currentThread) &*& match result {
        Result::Ok(r) => RawVecInner(currentThread, r, elem_layout, id, ?p, ?cap) &*&
            array_at_lft_(id.lft, p, cap * elem_layout.size(), ?bytes) &*&
            cap == (if elem_layout.size() == 0 { usize::MAX } else { capacity }) &*&
            (init != AllocInit::Zeroed || forall(bytes, (eq)(some(0 as u8)))),
        Result::Err(e) => <std::result::Result<RawVecInner<A>, TryReserveError>>.own(currentThread, result)
    };
    @*/
    //@ on_unwind_ens thread_token(currentThread);
    {
        // We avoid `unwrap_or_else` here because it bloats the amount of
        // LLVM IR generated.
        //@ std::alloc::Layout_inv(elem_layout);
        let layout = match layout_array(capacity, elem_layout)/*@~unwind {
            std::alloc::Allocator_to_own(alloc);
        } @*/ {
            Ok(layout) => layout,
            Err(_) => {
                //@ assert <TryReserveError>.own(currentThread, ?e);
                //@ leak <TryReserveError>.own(currentThread, e);
                //@ std::alloc::Allocator_to_own(alloc);
                //@ close <collections::TryReserveErrorKind>.own(currentThread, collections::TryReserveErrorKind::CapacityOverflow);
                let returned_error = CapacityOverflow.into();
                //@ assert <TryReserveError>.own(currentThread, ?returned_error_value);
                //@ close <std::result::Result<RawVecInner<A>, TryReserveError>>.own(currentThread, std::result::Result::Err(returned_error_value));
                return Err(returned_error);
            }
        };
        //@ std::alloc::Layout_repeat_some_size_aligned(elem_layout, capacity);
        //@ std::alloc::Layout_inv(layout);

        // Don't allocate here because `Drop` will not deallocate when `capacity` is 0.
        if layout.size() == 0 {
            let empty = Self::new_in(alloc, elem_layout.alignment());
            //@ let cap = logical_capacity(empty.cap, elem_layout.size());
            //@ mul_zero(elem_layout.size(), capacity);
            //@ div_rem_nonneg_unique(elem_layout.align(), elem_layout.align(), 1, 0);
            //@ std::alloc::Layout_repeat_size_aligned_intro(elem_layout, cap);
            //@ close RawVecInner(currentThread, empty, elem_layout, id, empty.ptr.as_ptr(), cap);
            //@ close array_at_lft_::<u8>(id.lft, empty.ptr.as_ptr(), 0, []);
            return Ok(empty);
        }

        //@ let k = begin_lifetime();
        let result;
        {
            //@ let_lft 'a = k;
            result = match init {
                AllocInit::Uninitialized => {
                    //@ let receiver = precreate_ref(&alloc);
                    //@ std::alloc::init_ref_Allocator_at_lifetime::<'a, A>(receiver);
                    let uninit = alloc.allocate/*@::<A, 'a>@*/(layout);
                    //@ leak Allocator::<&'a A>(currentThread, receiver, id);
                    uninit
                }
                #[cfg(not(no_global_oom_handling))]
                AllocInit::Zeroed => {
                    //@ let receiver = precreate_ref(&alloc);
                    //@ std::alloc::init_ref_Allocator_at_lifetime::<'a, A>(receiver);
                    let zeroed = alloc.allocate_zeroed/*@::<A, 'a>@*/(layout);
                    //@ leak Allocator::<&'a A>(currentThread, receiver, id);
                    /*@
                    match zeroed {
                        Result::Ok(p) => {
                            assert array_at_lft(id.lft, p.as_ptr() as *u8, _, ?zeroes);
                            zeroed_bytes(zeroes);
                            array_at_lft_to_array_at_lft_(p.as_ptr() as *u8);
                        }
                        Result::Err(e) => {}
                    }
                    @*/
                    zeroed
                }
            };
        }
        //@ end_lifetime(k);
        //@ std::alloc::end_ref_Allocator_at_lifetime::<A>();
        let ptr = match result {
            Ok(ptr) => ptr,
            Err(_) => {
                //@ std::alloc::Allocator_to_own(alloc);
                let error = AllocError { layout, non_exhaustive: () };
                //@ std::alloc::close_Layout_own(currentThread, layout);
                //@ close_tuple_0_own(currentThread);
                //@ close <collections::TryReserveErrorKind>.own(currentThread, error);
                let returned_error = error.into();
                //@ assert <TryReserveError>.own(currentThread, ?returned_error_value);
                //@ close <std::result::Result<RawVecInner<A>, TryReserveError>>.own(currentThread, std::result::Result::Err(returned_error_value));
                return Err(returned_error);
            }
        };

        // Allocators currently return a `NonNull<[u8]>` whose length
        // matches the size requested. If that ever changes, the capacity
        // here should change to `ptr.len() / size_of::<T>()`.
        //@ mul_zero(elem_layout.size(), capacity);
        //@ mul_mono_l(1, elem_layout.size(), capacity);
        let inner = Self {
            ptr: ptr.cast(),
            // SAFETY: We return early if `T` is a ZST, and if `capacity` would
            // overflow an isize layout creation would have returned early as well.
            cap: unsafe { Cap::new_unchecked(capacity) },
            alloc,
        };
        //@ std::alloc::alloc_block_in_aligned(ptr.as_ptr() as *u8);
        //@ std::num::niche_types::UsizeNoHighBit_as_inner_new(capacity);
        //@ std::ptr::NonNull_as_ptr_new::<u8>(ptr.as_ptr() as *u8);
        //@ close RawVecInner(currentThread, inner, elem_layout, id, ptr.as_ptr() as *u8, capacity);
        Ok(inner)
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    unsafe fn grow_one(&mut self, elem_layout: Layout)
    /*@
    req thread_token(currentThread) &*& *self |-> ?v &*&
        RawVecInner(currentThread, v, elem_layout, ?id, ?p, ?n) &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        array_at_lft_(id.lft, p, n * elem_layout.size(), ?before);
    @*/
    /*@
    ens thread_token(currentThread) &*& *self |-> ?w &*&
        RawVecInner(currentThread, w, elem_layout, id, ?q, ?cap) &*&
        n < cap &*& array_at_lft_(id.lft, q, cap * elem_layout.size(), ?after) &*&
        take(length(before), after) == before;
    @*/
    /*@
    on_unwind_ens thread_token(currentThread) &*& *self |-> ?w &*&
        RawVecInner(currentThread, w, elem_layout, id, p, n) &*&
        array_at_lft_(id.lft, p, n * elem_layout.size(), before);
    @*/
    {
        // SAFETY: Precondition passed to caller
        //@ open RawVecInner(currentThread, v, elem_layout, id, p, n);
        //@ close RawVecInner(currentThread, v, elem_layout, id, p, n);
        if let Err(err) = unsafe {
            self.grow_amortized({
                //@ open_points_to(self);
                let current = self.cap.as_inner();
                //@ close_points_to(self);
                current
            }, 1, elem_layout)/*@~unwind { restore_grow_error(self); } @*/
        } {
            //@ restore_grow_error(self);
            handle_error(err);
        }
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    /// - The sum of `len` and `additional` must be greater than the current capacity
    unsafe fn grow_amortized(
        &mut self,
        len: usize,
        additional: usize,
        elem_layout: Layout,
    ) -> Result<(), TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        *self |-> ?self0 &*&
        RawVecInner(t, self0, elem_layout, ?alloc_id, ?ptr0, ?capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), ?before) &*&
        (elem_layout.size() == 0 || capacity0 < len + additional);
    @*/
    /*@
    ens thread_token(t) &*&
        match result {
            Result::Ok(u) =>
                *self |-> ?self1 &*& RawVecInner(t, self1, elem_layout, alloc_id, ?ptr1, ?capacity1) &*&
                array_at_lft_(alloc_id.lft, ptr1, capacity1 * elem_layout.size(), ?after) &*&
                take(length(before), after) == before &*&
                capacity0 < capacity1 &*& elem_layout.size() != 0 &*&
                len + additional <= capacity1,
            Result::Err(e) =>
                RawVecInner_share0_end_token(?recovery_k, t, self, elem_layout, alloc_id, ptr0, capacity0) &*&
                lifetime_token(recovery_k) &*&
                (if capacity0 * elem_layout.size() == 0 { true } else {
                    elem_layout.repeat(capacity0) == some(pair(?allocLayout, ?stride)) &*&
                    std::alloc::alloc_block_in(alloc_id, ptr0, allocLayout)
                }) &*&
                array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), before) &*&
                <TryReserveError>.own(t, e)
        };
    @*/
    /*@
    on_unwind_ens thread_token(t) &*&
        RawVecInner_share0_end_token(?recovery_k, t, self, elem_layout, alloc_id, ptr0, capacity0) &*&
        lifetime_token(recovery_k) &*&
        (if capacity0 * elem_layout.size() == 0 { true } else {
            elem_layout.repeat(capacity0) == some(pair(?allocLayout, ?stride)) &*&
            std::alloc::alloc_block_in(alloc_id, ptr0, allocLayout)
        }) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), before);
    @*/
    {
        //@ let k = begin_lifetime();
        //@ open RawVecInner(t, self0, elem_layout, alloc_id, ptr0, capacity0);
        //@ share_RawVecInner0(k, self, elem_layout, ptr0, capacity0);
        // This is ensured by the calling contexts.
        if cfg!(debug_assertions) { //~allow_dead_code // FIXME: The source location associated with a dead `else` branch is the entire `if` statement :-(
            assert!(additional > 0);
        }

        if elem_layout.size() == 0 {
            // Since we return a capacity of `usize::MAX` when `elem_size` is
            // 0, getting to here necessarily means the `RawVec` is overfull.
            //@ close <collections::TryReserveErrorKind>.own(t, TryReserveErrorKind::CapacityOverflow);
            return Err(CapacityOverflow.into());
        }

        // Nothing we can really do about these checks, sadly.
        //@ close <collections::TryReserveErrorKind>.own(t, TryReserveErrorKind::CapacityOverflow);
        let required_cap = len.checked_add(additional).ok_or(CapacityOverflow)?;
        //@ leak <collections::TryReserveErrorKind>.own(t, TryReserveErrorKind::CapacityOverflow);

        //@ open RawVecInner_share_(k, t, self, elem_layout, alloc_id, ptr0, capacity0);
        //@ open_frac_borrow(k, RawVecInner_frac_borrow_content(self, elem_layout, ptr0, capacity0), 1/2);
        //@ open [?cap_frac]RawVecInner_frac_borrow_content::<A>(self, elem_layout, ptr0, capacity0)();
        //@ std::num::niche_types::UsizeNoHighBit_inv((*self).cap);
        // This guarantees exponential growth. The doubling cannot overflow
        // because `cap <= isize::MAX` and the type of `cap` is `usize`.
        let cap0 = cmp::max(self.cap.as_inner() * 2, required_cap);
        let cap = cmp::max(min_non_zero_cap(elem_layout.size()), cap0);

        //@ close [cap_frac]RawVecInner_frac_borrow_content::<A>(self, elem_layout, ptr0, capacity0)();
        //@ close_frac_borrow(cap_frac, RawVecInner_frac_borrow_content(self, elem_layout, ptr0, capacity0));
        //@ close RawVecInner_share_(k, t, self, elem_layout, alloc_id, ptr0, capacity0);
        //@ let shared_layout = elem_layout;
        //@ leak RawVecInner_share_(k, t, self, shared_layout, alloc_id, ptr0, capacity0);
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_RawVecInner_(self_ref);
        //@ open_frac_borrow(k, ref_initialized_(self_ref), 1/2);
        //@ open [?f]ref_initialized_::<RawVecInner<A>>(self_ref)();
        let finish_grow_result;
        {
            //@ let_lft 'a = k;
            finish_grow_result = unsafe { self.finish_grow/*@::<A, 'a>@*/(cap, elem_layout)/*@~unwind {
                close [f]ref_initialized_::<RawVecInner<A>>(self_ref)();
                close_frac_borrow(f, ref_initialized_(self_ref));
            } @*/ };
        }
        //@ close [f]ref_initialized_::<RawVecInner<A>>(self_ref)();
        //@ close_frac_borrow(f, ref_initialized_(self_ref));

        //@ mul_mono_l(1, elem_layout.size(), cap);

        // SAFETY: Precondition passed to caller + `current_memory` does the right thing
        match core::ops::Try::branch(finish_grow_result) {
            core::ops::ControlFlow::Break(residual) => {
                core::ops::FromResidual::from_residual(residual)
            }
            core::ops::ControlFlow::Continue(ptr) => {
                //@ end_lifetime(k);
                //@ end_share_RawVecInner0(self);
                //@ open_points_to(self);
                unsafe {
                    // SAFETY: layout_array would have resulted in a capacity overflow if we tried to allocate more than `isize::MAX` items
                    self.set_ptr_and_cap(ptr, cap);
                    //@ let self1 = *self;
                    //@ std::alloc::alloc_block_in_aligned(ptr.as_ptr() as *u8);
                    //@ std::num::niche_types::UsizeNoHighBit_as_inner_new(cap);
                    //@ mul_zero(elem_layout.size(), cap);
                    //@ assert 0 <= self0.cap.as_inner();
                    //@ assert 0 <= logical_capacity(self0.cap, elem_layout.size());
                    //@ assert cap != 0;
                    //@ std::alloc::Layout_inv(elem_layout);
                    //@ assert 0 <= cap * elem_layout.size();
                    //@ assert cap * elem_layout.size() <= isize::MAX - isize::MAX % elem_layout.align();
                    //@ std::alloc::Layout_repeat_some_size_aligned(elem_layout, cap);
                    //@ assert ptr.as_ptr() as usize % Layout::from_size_align(cap * elem_layout.size(), elem_layout.align()).align() == 0;
                    //@ std::alloc::Layout_align_Layout_from_size_align(cap * elem_layout.size(), elem_layout.align());
                    //@ close RawVecInner::<A>(t, self1, elem_layout, alloc_id, ptr.as_ptr() as *u8, cap);
                }
                Ok(())
            }
        }
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    /// - `cap` must be greater than the current capacity
    // not marked inline(never) since we want optimizers to be able to observe the specifics of this
    // function, see tests/codegen-llvm/vec-reserve-extend.rs.
    #[cold]
    unsafe fn finish_grow<'a>(
        &'a self,
        cap: usize,
        elem_layout: Layout,
    ) -> Result<NonNull<[u8]>, TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        1 <= elem_layout.size() &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        [_]RawVecInner_share_('a, t, self, elem_layout, ?alloc_id, ?ptr0, ?capacity0) &*& [?q]lifetime_token('a) &*&
        if capacity0 * elem_layout.size() == 0 {
            true
        } else {
            elem_layout.repeat(capacity0) == some(pair(?allocLayout, ?stride)) &*&
            std::alloc::alloc_block_in(alloc_id, ptr0, allocLayout)
        } &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), ?before) &*&
        capacity0 <= cap;
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*&
        match result {
            Result::Ok(new_ptr) =>
                elem_layout.repeat(cap) == some(pair(?allocLayout, ?stride)) &*&
                alloc_block_in(alloc_id, new_ptr.as_ptr() as *u8, allocLayout) &*&
                array_at_lft_(alloc_id.lft, new_ptr.as_ptr() as *u8, cap * elem_layout.size(), ?after) &*&
                take(length(before), after) == before &*&
                cap * elem_layout.size() <= isize::MAX &*&
                std::alloc::is_valid_layout(cap * elem_layout.size(), elem_layout.align()) == true,
            Result::Err(e) =>
                if capacity0 * elem_layout.size() == 0 {
                    true
                } else {
                    elem_layout.repeat(capacity0) == some(pair(?allocLayout, ?stride)) &*&
                    std::alloc::alloc_block_in(alloc_id, ptr0, allocLayout)
                } &*&
                array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), before) &*&
                <TryReserveError>.own(currentThread, e)
        };
    @*/
    /*@
    on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*&
        (if capacity0 * elem_layout.size() == 0 {
            true
        } else {
            elem_layout.repeat(capacity0) == some(pair(?allocLayout, ?stride)) &*&
            std::alloc::alloc_block_in(alloc_id, ptr0, allocLayout)
        }) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), before);
    @*/
    {
        //@ std::alloc::Layout_inv(elem_layout);

        //@ array_at_lft__inv::<u8>();
        //@ if capacity0 * elem_layout.size() == 0 { match before { nil => {} cons(h, tail) => { length_nonnegative(tail); } } }
        let new_layout = layout_array(cap, elem_layout)?;
        //@ std::alloc::Layout_repeat_some_size_aligned(elem_layout, cap);

        //@ let self_ref = precreate_ref(self);
        //@ init_ref_RawVecInner_(self_ref);
        //@ open_frac_borrow('a, ref_initialized_(self_ref), q/2);
        //@ open [?f]ref_initialized_::<RawVecInner<A>>(self_ref)();
        // SAFETY: Precondition passed to caller
        let current_memory = unsafe { (&*(self as *const RawVecInner<A>)).current_memory(elem_layout) };
        //@ close [f]ref_initialized_::<RawVecInner<A>>(self_ref)();
        //@ close_frac_borrow(f, ref_initialized_(self_ref));

        //@ open RawVecInner_share_('a, t, self, elem_layout, alloc_id, ptr0, capacity0);
        //@ std::alloc::Layout_inv(elem_layout);
        /*@
        if capacity0 * elem_layout.size() != 0 {
            let elemLayout = elem_layout;
            assert elemLayout.repeat(capacity0) == some(pair(?allocLayout, ?stride));
            std::alloc::Layout_repeat_some_size_aligned(elemLayout, capacity0);
            std::alloc::Layout_inv(allocLayout);
        }
        @*/
        //@ std::alloc::Layout_size_Layout_from_size_align(capacity0 * elem_layout.size(), elem_layout.align());
        //@ std::alloc::Layout_align_Layout_from_size_align(capacity0 * elem_layout.size(), elem_layout.align());

        //@ open_frac_borrow('a, RawVecInner_frac_borrow_content(self, elem_layout, ptr0, capacity0), q/2);
        //@ open [?f1]RawVecInner_frac_borrow_content::<A>(self, elem_layout, ptr0, capacity0)();
        //@ let cap0 = (*self).cap;
        //@ std::num::niche_types::UsizeNoHighBit_inv(cap0);
        //@ close [f1]RawVecInner_frac_borrow_content::<A>(self, elem_layout, ptr0, capacity0)();
        //@ close_frac_borrow(f1, RawVecInner_frac_borrow_content(self, elem_layout, ptr0, capacity0));
        //@ mul_mono_l(1, elem_layout.size(), cap0.as_inner());
        //@ mul_mono_l(1, elem_layout.size(), cap);
        //@ mul_mono_l(capacity0, cap, elem_layout.size());

        let memory = if let Some((ptr, old_layout)) = current_memory {
            // FIXME(const-hack): switch to `debug_assert_eq`
            // debug_assert!(old_layout.align() == new_layout.align());
            if cfg!(debug_assertions) { //~allow_dead_code // FIXME: The source location associated
                                        //with a dead `else` branch is the entire `if` statement :-(
                if !(old_layout.align() == new_layout.align()) {
                    core::panicking::panic("assertion failed: old_layout.align() == new_layout.align()"); //~allow_dead_code
                }
            };
            unsafe {
                // The allocator checks for alignment equality
                hint::assert_unchecked(old_layout.align() == new_layout.align());
                //@ std::alloc::Layout_repeat_some_size_aligned(elem_layout, capacity0);
                //@ assert elem_layout.repeat(capacity0) == some(pair(?allocLayout, ?stride));
                //@ assert allocLayout == old_layout;
                //@ assert ptr.as_ptr() as *u8 == ptr0;
                //@ assert std::alloc::alloc_block_in(alloc_id, ptr0, allocLayout);
                //@ let alloc_ref = precreate_ref(&(*self).alloc);
                //@ std::alloc::init_ref_Allocator_share::<A>('a, t, alloc_ref);
                //@ open_frac_borrow('a, ref_initialized_::<A>(alloc_ref), q/2);
                //@ open [?f2]ref_initialized_::<A>(alloc_ref)();
                //@ std::alloc::close_Allocator_ref::<'a, A>(t, alloc_ref);
                //@ assert array_at_lft_(alloc_id.lft, ptr0, allocLayout.size(), before);
                let r = self.alloc.grow/*@::<A, 'a>@*/(ptr, old_layout, new_layout);
                /*@
                match r {
                    Result::Ok(p) => {
                        assert array_at_lft_(alloc_id.lft, p.as_ptr() as *u8, ?new_size, ?bytes);
                        assert take(allocLayout.size(), bytes) == before;
                    }
                    Result::Err(allocation_error) => {}
                }
                @*/
                //@ close [f2]ref_initialized_::<A>(alloc_ref)();
                //@ close_frac_borrow(f2, ref_initialized_::<A>(alloc_ref));
                //@ leak Allocator(_, _, _);
                r
            }
        } else {
            //@ let alloc_ref = precreate_ref(&(*self).alloc);
            //@ std::alloc::init_ref_Allocator_share::<A>('a, t, alloc_ref);
            //@ open_frac_borrow('a, ref_initialized_::<A>(alloc_ref), q/2);
            //@ open [?f2]ref_initialized_::<A>(alloc_ref)();
            //@ std::alloc::close_Allocator_ref::<'a, A>(t, alloc_ref);
            let r = self.alloc.allocate/*@::<A, 'a>@*/(new_layout);
            //@ close [f2]ref_initialized_::<A>(alloc_ref)();
            //@ close_frac_borrow(f2, ref_initialized_::<A>(alloc_ref));
            //@ leak Allocator(_, _, _);
            r
        };

        let new_layout_ref = &new_layout;
        match memory {
            Ok(ptr) => Ok(ptr),
            Err(err) => {
                let e = AllocError { layout: *new_layout_ref, non_exhaustive: () };
                //@ std::alloc::close_Layout_own(t, new_layout);
                //@ close_tuple_0_own(t);
                //@ close <collections::TryReserveErrorKind>.own(t, e);
                Err(e.into())
            }
        }
    }
}

impl<A: Allocator> RawVecInner<A> {
    #[inline]
    const fn new_in(alloc: A, align: Alignment) -> Self
    //@ req true;
    //@ ens result.alloc == alloc &*& result.cap.as_inner() == 0 &*& result.ptr.as_ptr() == align.as_nonzero_usize().get() as *u8;
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        leak <Alignment>.own(_t, align);
        let outcome = call();
        assert outcome == returning(?r);
        let n = align.as_nonzero_usize().get();
        std::mem::Alignment_is_power_of_2(align);
        is_power_of_2_pos(n);
        if n <= isize::MAX {
            div_rem_nonneg(isize::MAX, n);
        } else {
            div_rem_nonneg_unique(isize::MAX, n, 0, isize::MAX);
        }
        let layout = Layout::from_size_align(0, n);
        std::alloc::Layout_size_Layout_from_size_align(0, n);
        std::alloc::Layout_align_Layout_from_size_align(0, n);
        div_rem_nonneg_unique(0, n, 0, 0);
        div_rem_nonneg_unique(n, n, 1, 0);
        std::alloc::Layout_repeat_size_aligned_intro(layout, usize::MAX);
        close RawVecInner0(r, layout, r.ptr.as_ptr(), usize::MAX);
        close <RawVecInner<A>>.own(_t, r);
    }
    @*/
    {
        let ptr = NonNull::without_provenance(align.as_nonzero_usize());
        //@ std::num::niche_types::UsizeNoHighBit_as_inner_new(0);
        // `cap: 0` means "unallocated". zero-sized types are ignored.
        Self { ptr, cap: ZERO_CAP, alloc }
    }

    #[inline]
    fn try_with_capacity_in(
        capacity: usize,
        alloc: A,
        elem_layout: Layout,
    ) -> Result<Self, TryReserveError> {
        unsafe { Self::try_allocate_in(capacity, AllocInit::Uninitialized, alloc, elem_layout) }
    }

    #[cfg(not(no_global_oom_handling))]
    #[inline]
    unsafe fn with_capacity_zeroed_in(capacity: usize, alloc: A, elem_layout: Layout) -> Self
    /*@
    req thread_token(currentThread) &*& Allocator(currentThread, alloc, ?id) &*&
        elem_layout.size() % elem_layout.align() == 0;
    @*/
    /*@
    ens thread_token(currentThread) &*& RawVecInner(currentThread, result, elem_layout, id, ?p, ?cap) &*&
        array_at_lft_(id.lft, p, cap * elem_layout.size(), ?bytes) &*&
        forall(bytes, (eq)(some(0 as u8))) == true &*&
        cap == (if elem_layout.size() == 0 { usize::MAX } else { capacity });
    @*/
    //@ on_unwind_ens thread_token(currentThread);
    {
        match unsafe { Self::try_allocate_in(capacity, AllocInit::Zeroed, alloc, elem_layout) } {
            Ok(res) => res,
            Err(err) => {
                //@ assert <std::result::Result<RawVecInner<A>, TryReserveError>>.own(currentThread, ?returned_result);
                //@ open <std::result::Result<RawVecInner<A>, TryReserveError>>.own(currentThread, returned_result);
                handle_error(err)
            },
        }
    }

    #[inline]
    const unsafe fn from_raw_parts_in(ptr: *mut u8, cap: Cap, alloc: A) -> Self
    //@ req ptr as usize != 0;
    //@ ens result.ptr.as_ptr() == ptr &*& result.cap == cap &*& result.alloc == alloc;
    //@ on_unwind_ens false;
    {
        // SAFETY: Upheld by caller.
        Self { ptr: unsafe { NonNull::new_unchecked(ptr) }, cap, alloc }
    }

    #[inline]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    const unsafe fn from_nonnull_in(ptr: NonNull<u8>, cap: Cap, alloc: A) -> Self
    //@ req true;
    //@ ens result.ptr == ptr &*& result.cap == cap &*& result.alloc == alloc;
    //@ on_unwind_ens false;
    {
        Self { ptr, cap, alloc }
    }

    #[inline]
    const fn ptr<T>(&self) -> *mut T
    /*@
    req exists::<bool>(?snapshot) &*& if snapshot {
        [?fraction](*self |-> ?r) &*& ens [fraction](*self |-> r) &*& result == r.ptr.as_ptr() as *T
        on_unwind_ens false
    } else {
        [_]RawVecInner_share_(?k, ?t, self, ?elem_layout, ?id, ?ptr, ?cap) &*& [?q]lifetime_token(k) &*&
        ens [q]lifetime_token(k) &*& result == ptr as *T on_unwind_ens false
    };
    @*/
    //@ ens true;
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open <RawVecInner<A>>.share(?k, _t, self);
        close exists(false);
        call();
    }
    @*/
    {
        /*@
        if snapshot {
            assert [?fraction](*self |-> ?snap);
            open_points_to(self);
        } else {
            assert [_]RawVecInner_share_(?k, ?t, self, ?elem_layout, ?id, ?ptr, ?cap);
            assert [?q]lifetime_token(k);
            open RawVecInner_share_(k, t, self, elem_layout, id, ptr, cap);
            open_frac_borrow(k, RawVecInner_frac_borrow_content(self, elem_layout, ptr, cap), q);
            open [?f]RawVecInner_frac_borrow_content::<A>(self, elem_layout, ptr, cap)();
        }
        @*/
        let value = self.ptr.as_ptr() as *mut T;
        /*@
        if snapshot {
            assert [?fraction](*self).cap |-> _;
            close_points_to(self, fraction);
        } else {
            assert [_]RawVecInner_share_(?k, ?t, self, ?elem_layout, ?id, ?ptr, ?cap);
            assert [?f](*self).cap |-> _;
            close [f]RawVecInner_frac_borrow_content::<A>(self, elem_layout, ptr, cap)();
            close_frac_borrow(f, RawVecInner_frac_borrow_content(self, elem_layout, ptr, cap));
        }
        @*/
        value
    }

    #[inline]
    const fn non_null<T>(&self) -> NonNull<T>
    /*@
    req exists::<bool>(?snapshot) &*& if snapshot {
        [?fraction](*self |-> ?r) &*& ens [fraction](*self |-> r) &*& result.as_ptr() == r.ptr.as_ptr() as *T
        on_unwind_ens false
    } else {
        [_]RawVecInner_share_(?k, ?t, self, ?elem_layout, ?id, ?ptr, ?cap) &*& [?q]lifetime_token(k) &*&
        ens [q]lifetime_token(k) &*& result.as_ptr() == ptr as *T on_unwind_ens false
    };
    @*/
    //@ ens true;
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open <RawVecInner<A>>.share(?k, _t, self);
        close exists(false);
        let outcome = call();
        assert outcome == returning(?nn);
        std::ptr::close_NonNull_own::<T>(_t, nn);
    }
    @*/
    {
        /*@
        if snapshot {
            assert [?fraction](*self |-> ?snap);
            std::ptr::NonNull_Sized_as_ptr(snap.ptr);
            open_points_to(self);
        } else {
            assert [_]RawVecInner_share_(?k, ?t, self, ?elem_layout, ?id, ?ptr, ?cap);
            assert [?q]lifetime_token(k);
            open RawVecInner_share_(k, t, self, elem_layout, id, ptr, cap);
            open_frac_borrow(k, RawVecInner_frac_borrow_content(self, elem_layout, ptr, cap), q);
            open [?f]RawVecInner_frac_borrow_content::<A>(self, elem_layout, ptr, cap)();
        }
        @*/
        let value = self.ptr.cast();
        //@ std::ptr::NonNull_Sized_as_ptr(value);
        /*@
        if snapshot {
            assert [?fraction](*self).cap |-> _;
            close_points_to(self, fraction);
        } else {
            assert [_]RawVecInner_share_(?k, ?t, self, ?elem_layout, ?id, ?ptr, ?cap);
            assert [?f](*self).cap |-> _;
            close [f]RawVecInner_frac_borrow_content::<A>(self, elem_layout, ptr, cap)();
            close_frac_borrow(f, RawVecInner_frac_borrow_content(self, elem_layout, ptr, cap));
        }
        @*/
        value
    }

    #[inline]
    const fn capacity(&self, elem_size: usize) -> usize
    /*@
    req exists::<bool>(?snapshot) &*& if snapshot {
        [?fraction](*self |-> ?r) &*& ens [fraction](*self |-> r) &*& result == if elem_size == 0 { usize::MAX } else { r.cap.as_inner() } on_unwind_ens false
    } else {
        [_]RawVecInner_share_(?k, ?t, self, ?elem_layout, ?id, ?ptr, ?cap) &*& [?q]lifetime_token(k) &*&
        ens [q]lifetime_token(k) &*& elem_size != elem_layout.size() || result == cap on_unwind_ens false
    };
    @*/
    //@ ens true;
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open <RawVecInner<A>>.share(?k, _t, self);
        close exists(false);
        call();
    }
    @*/
    {
        /*@
        if snapshot {
            assert [?fraction](*self |-> ?snap);
            open_points_to(self);
        } else {
            assert [_]RawVecInner_share_(?k, ?t, self, ?elem_layout, ?id, ?ptr, ?cap);
            assert [?q]lifetime_token(k);
            open RawVecInner_share_(k, t, self, elem_layout, id, ptr, cap);
            open_frac_borrow(k, RawVecInner_frac_borrow_content(self, elem_layout, ptr, cap), q);
            open [?f]RawVecInner_frac_borrow_content::<A>(self, elem_layout, ptr, cap)();
        }
        @*/
        let value = if elem_size == 0 { usize::MAX } else { self.cap.as_inner() };
        /*@
        if snapshot {
            assert [?fraction](*self).cap |-> _;
            close_points_to(self, fraction);
        } else {
            assert [_]RawVecInner_share_(?k, ?t, self, ?elem_layout, ?id, ?ptr, ?cap);
            assert [?f](*self).cap |-> _;
            close [f]RawVecInner_frac_borrow_content::<A>(self, elem_layout, ptr, cap)();
            close_frac_borrow(f, RawVecInner_frac_borrow_content(self, elem_layout, ptr, cap));
        }
        @*/
        value
    }

    #[inline]
    const fn allocator(&self) -> &A
    /*@
    req [?q]lifetime_token(?k) &*&
        exists(?readOnly) &*&
        if readOnly {
            [_]points_to_shared(k, self, ?self_) &*&
            ens [q]lifetime_token(k) &*&
                [_]points_to_shared(k, result, self_.alloc()) &*&
                [_]frac_borrow(k, ref_initialized_(result))
            on_unwind_ens [q]lifetime_token(k)
        } else {
            [_]RawVecInner_share_(k, ?t, self, ?elem_layout, ?alloc_id, ?ptr, ?capacity) &*&
            ens [q]lifetime_token(k) &*&
                [_]std::alloc::Allocator_share(k, t, result, alloc_id) &*&
                [_]frac_borrow(k, ref_initialized_(result))
            on_unwind_ens [q]lifetime_token(k)
        };
    @*/
    //@ ens true;
    //@ on_unwind_ens [q]lifetime_token(k);
    /*@
    safety_proof {
        open <RawVecInner<A>>.share(?k, _t, self);
        close exists(false);
        let outcome = call();
        match outcome {
            returning(result) => { std::alloc::close_Allocator_share(k, _t, result); }
            unwinding => {}
        }
    }
    @*/
    {
        //@ let alloc_ref = precreate_ref(&(*self).alloc);
        /*@
        if readOnly {
            open points_to_shared(k, self, ?self_);
            open_frac_borrow_strong_(k, mk_points_to(self, self_), q);
            open [?f]mk_points_to::<RawVecInner<A>>(self, self_)();
            open_points_to(self);
            close [f]mk_points_to::<A>(&(*self).alloc, self_.alloc)();
            close scaledp(f, mk_points_to(&(*self).alloc, self_.alloc))();
            {
                pred Ctx() = [f](*self).ptr |-> self_.ptr &*& [f](*self).cap |-> self_.cap &*& [f]struct_RawVecInner_padding(self);
                close Ctx();
                produce_lem_ptr_chunk restore_frac_borrow(Ctx, scaledp(f, mk_points_to(&(*self).alloc, self_.alloc)), f, mk_points_to(self, self_))() {
                    open Ctx();
                    open scaledp(f, mk_points_to(&(*self).alloc, self_.alloc))();
                    open [f]mk_points_to::<A>(&(*self).alloc, self_.alloc)();
                    close [f]mk_points_to::<RawVecInner<A>>(self, self_)();
                } {
                    close_frac_borrow_strong_();
                    full_borrow_into_frac(k, scaledp(f, mk_points_to(&(*self).alloc, self_.alloc)));
                }
            }
            frac_borrow_implies_scaled(k, f, mk_points_to(&(*self).alloc, self_.alloc));
            close points_to_shared(k, &(*self).alloc, self_.alloc);
            leak points_to_shared(k, &(*self).alloc, self_.alloc);
            init_ref_readonly_points_to_shared(alloc_ref);
        } else {
            open RawVecInner_share_(k, ?t, self, ?elem_layout, ?alloc_id, ?ptr, ?capacity);
            std::alloc::init_ref_Allocator_share(k, t, alloc_ref);
        }
        @*/
        //@ open_frac_borrow(k, ref_initialized_::<A>(alloc_ref), q);
        //@ open [?f]ref_initialized_::<A>(alloc_ref)();
        let r = &self.alloc;
        //@ close [f]ref_initialized_::<A>(alloc_ref)();
        //@ close_frac_borrow(f, ref_initialized_::<A>(alloc_ref));
        r
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    #[inline]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    const unsafe fn current_memory(&self, elem_layout: Layout) -> Option<(NonNull<u8>, Layout)>
    /*@
    req [_]RawVecInner_share_(?k, ?t, self, elem_layout, ?alloc_id, ?ptr, ?capacity) &*&
        [?q]lifetime_token(k) &*& elem_layout.size() % elem_layout.align() == 0;
    @*/
    /*@
    ens [q]lifetime_token(k) &*&
        if capacity * elem_layout.size() == 0 {
            result == Option::None
        } else {
            result == Option::Some(?r) &*&
            r.0.as_ptr() == ptr &*&
            r.1 == Layout::from_size_align(capacity * elem_layout.size(), elem_layout.align())
        };
    @*/
    //@ on_unwind_ens false;
    {
        //@ open RawVecInner_share_(k, t, self, elem_layout, alloc_id, ptr, capacity);
        //@ open_frac_borrow(k, RawVecInner_frac_borrow_content(self, elem_layout, ptr, capacity), q);
        //@ open [?f]RawVecInner_frac_borrow_content::<A>(self, elem_layout, ptr, capacity)();
        //@ std::num::niche_types::UsizeNoHighBit_inv((*self).cap);
        //@ std::alloc::Layout_inv(elem_layout);
        //@ mul_zero(capacity, elem_layout.size());
        if elem_layout.size() == 0 || self.cap.as_inner() == 0 {
            //@ close [f]RawVecInner_frac_borrow_content::<A>(self, elem_layout, ptr, capacity)();
            //@ close_frac_borrow(f, RawVecInner_frac_borrow_content::<A>(self, elem_layout, ptr, capacity));
            None
        } else {
            // We could use Layout::array here which ensures the absence of isize and usize overflows
            // and could hypothetically handle differences between stride and size, but this memory
            // has already been allocated so we know it can't overflow and currently Rust does not
            // support such types. So we can do better by skipping some checks and avoid an unwrap.
            // SAFETY: Upheld by caller, unless the element size is 0 which is checked against.
            unsafe {
                //@ let elemLayout = elem_layout;
                //@ assert elemLayout.repeat(capacity) == some(pair(?allocLayout, ?stride));
                //@ std::alloc::Layout_repeat_some_size_aligned(elem_layout, capacity);
                //@ std::alloc::Layout_inv(allocLayout);
                //@ is_power_of_2_pos(elem_layout.align());
                //@ div_rem_nonneg(isize::MAX, elem_layout.align());
                let alloc_size = elem_layout.size().unchecked_mul(self.cap.as_inner());
                let layout = Layout::from_size_align_unchecked(alloc_size, elem_layout.align());
                let ptr_ = self.ptr;
                //@ std::ptr::NonNull_new_as_ptr((*self).ptr);
                //@ close [f]RawVecInner_frac_borrow_content::<A>(self, elem_layout, ptr, capacity)();
                //@ close_frac_borrow(f, RawVecInner_frac_borrow_content::<A>(self, elem_layout, ptr, capacity));
                Some((ptr_, layout))
            }
        }
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    unsafe fn reserve(&mut self, len: usize, additional: usize, elem_layout: Layout)
    /*@
    req thread_token(currentThread) &*& elem_layout.size() % elem_layout.align() == 0 &*&
        *self |-> ?before &*& RawVecInner(currentThread, before, elem_layout, ?id, ?p, ?cap) &*&
        array_at_lft_(id.lft, p, cap * elem_layout.size(), ?bytes);
    @*/
    /*@
    ens thread_token(currentThread) &*& *self |-> ?after &*&
        RawVecInner(currentThread, after, elem_layout, id, ?p1, ?cap1) &*&
        array_at_lft_(id.lft, p1, cap1 * elem_layout.size(), ?bytes1) &*&
        take(length(bytes), bytes1) == bytes &*& cap <= cap1 &*& (len > cap || len + additional <= cap1);
    @*/
    /*@
    on_unwind_ens thread_token(currentThread) &*& *self |-> ?after &*&
        RawVecInner(currentThread, after, elem_layout, id, p, cap) &*&
        array_at_lft_(id.lft, p, cap * elem_layout.size(), bytes);
    @*/
    {
        // Callers expect this function to be very cheap when there is already sufficient capacity.
        // Therefore, we move all the resizing and error-handling logic from grow_amortized and
        // handle_reserve behind a call, while making sure that this function is likely to be
        // inlined as just a comparison and a call if the comparison fails.
        //@ let k = begin_lifetime();
        //@ share_RawVecInner(k, self);
        //@ let receiver = precreate_ref(self);
        //@ init_ref_RawVecInner_(receiver);
        //@ open_frac_borrow(k, ref_initialized_(receiver), 1/2);
        //@ open [?f]ref_initialized_::<RawVecInner<A>>(receiver)();
        let grow = self.needs_to_grow(len, additional, elem_layout);
        //@ close [f]ref_initialized_::<RawVecInner<A>>(receiver)();
        //@ close_frac_borrow(f, ref_initialized_(receiver));
        //@ end_lifetime(k);
        //@ end_share_RawVecInner(self);
        if grow {
            // SAFETY: `needs_to_grow` ensures that `len + additional` is greater than
            // the current capacity, with the other preconditions upheld by our caller.
            include!("reserve_and_handle.rs");
        } else {
            //@ take_length(bytes);
        }
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    unsafe fn try_reserve(
        &mut self,
        len: usize,
        additional: usize,
        elem_layout: Layout,
    ) -> Result<(), TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        *self |-> ?self0 &*&
        RawVecInner(t, self0, elem_layout, ?alloc_id, ?ptr0, ?capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), ?before);
    @*/
    /*@
    ens thread_token(t) &*&
        match result {
            Result::Ok(u) =>
                *self |-> ?self1 &*& RawVecInner(t, self1, elem_layout, alloc_id, ?ptr1, ?capacity1) &*&
                array_at_lft_(alloc_id.lft, ptr1, capacity1 * elem_layout.size(), ?after) &*&
                take(length(before), after) == before &*&
                capacity0 <= capacity1 &*&
                len > capacity0 || len + additional <= capacity1,
            Result::Err(e) =>
                RawVecInner_share0_end_token(?recovery_k, t, self, elem_layout, alloc_id, ptr0, capacity0) &*&
                lifetime_token(recovery_k) &*&
                (if capacity0 * elem_layout.size() == 0 { true } else {
                    elem_layout.repeat(capacity0) == some(pair(?allocLayout, ?stride)) &*&
                    std::alloc::alloc_block_in(alloc_id, ptr0, allocLayout)
                }) &*&
                array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), before) &*&
                <TryReserveError>.own(t, e)
        };
    @*/
    /*@
    on_unwind_ens thread_token(t) &*&
        RawVecInner_share0_end_token(?recovery_k, t, self, elem_layout, alloc_id, ptr0, capacity0) &*&
                lifetime_token(recovery_k) &*&
                (if capacity0 * elem_layout.size() == 0 { true } else {
                    elem_layout.repeat(capacity0) == some(pair(?allocLayout, ?stride)) &*&
                    std::alloc::alloc_block_in(alloc_id, ptr0, allocLayout)
                }) &*&
                array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), before);
    @*/
    {
        //@ let k = begin_lifetime();
        //@ share_RawVecInner(k, self);
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_RawVecInner_(self_ref);
        //@ open_frac_borrow(k, ref_initialized_(self_ref), 1/2);
        //@ open [?f]ref_initialized_::<RawVecInner<A>>(self_ref)();
        let needs_to_grow = self.needs_to_grow(len, additional, elem_layout);
        //@ close [f]ref_initialized_::<RawVecInner<A>>(self_ref)();
        //@ close_frac_borrow(f, ref_initialized_(self_ref));
        //@ end_lifetime(k);
        //@ end_share_RawVecInner(self);

        if needs_to_grow {
            // SAFETY: Precondition passed to caller
            unsafe {
                self.grow_amortized(len, additional, elem_layout)?;
            }
        }
        // SAFETY: If we've already grown, we will not need to again immediately after.
        unsafe {
            //@ let k2 = begin_lifetime();
            //@ share_RawVecInner(k2, self);
            //@ let self_ref2 = precreate_ref(self);
            //@ init_ref_RawVecInner_(self_ref2);
            //@ open_frac_borrow(k2, ref_initialized_(self_ref2), 1/2);
            //@ open [?f2]ref_initialized_::<RawVecInner<A>>(self_ref2)();
            let needs_to_grow2 = self.needs_to_grow(len, additional, elem_layout);
            //@ close [f2]ref_initialized_::<RawVecInner<A>>(self_ref2)();
            //@ close_frac_borrow(f2, ref_initialized_(self_ref2));
            //@ end_lifetime(k2);
            //@ end_share_RawVecInner(self);

            // Inform the optimizer that the reservation has succeeded or wasn't needed
            hint::assert_unchecked(!needs_to_grow2);

        }
        Ok(())
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    #[cfg(not(no_global_oom_handling))]
    unsafe fn reserve_exact(&mut self, len: usize, additional: usize, elem_layout: Layout) {
        // SAFETY: Precondition passed to caller
        if let Err(err) = unsafe { self.try_reserve_exact(len, additional, elem_layout) } {
            handle_error(err);
        }
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    unsafe fn try_reserve_exact(
        &mut self,
        len: usize,
        additional: usize,
        elem_layout: Layout,
    ) -> Result<(), TryReserveError> {
        if self.needs_to_grow(len, additional, elem_layout) {
            // SAFETY: Precondition passed to caller
            unsafe {
                self.grow_exact(len, additional, elem_layout)?;
            }
        }
        // SAFETY: If we've already grown, we will not need to again immediately after.
        unsafe {
            // Inform the optimizer that the reservation has succeeded or wasn't needed
            hint::assert_unchecked(!self.needs_to_grow(len, additional, elem_layout));
        }
        Ok(())
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    /// - `cap` must be less than or equal to `self.capacity(elem_layout.size())`
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    unsafe fn shrink_to_fit(&mut self, cap: usize, elem_layout: Layout)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        *self |-> ?self0 &*&
        RawVecInner(t, self0, elem_layout, ?alloc_id, ?ptr0, ?capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), ?bs0);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        RawVecInner(t, self1, elem_layout, alloc_id, ?ptr1, ?capacity1) &*&
        array_at_lft_(alloc_id.lft, ptr1, capacity1 * elem_layout.size(), take(capacity1 * elem_layout.size(), bs0)) &*&
        cap <= capacity0 &*&
        cap <= capacity1 &*&
        capacity1 == if elem_layout.size() == 0 { usize::MAX } else { cap };
    @*/
    /*@
    on_unwind_ens thread_token(t) &*& *self |-> ?self1 &*&
        RawVecInner(t, self1, elem_layout, alloc_id, ptr0, capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), bs0);
    @*/
    {
        if let Err(err) = unsafe { self.shrink(cap, elem_layout) } {
            handle_error(err);
        }
    }

    /// # Safety
    ///
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    /// - `cap` must be less than or equal to `self.capacity(elem_layout.size())`
    unsafe fn try_shrink_to_fit(
        &mut self,
        cap: usize,
        elem_layout: Layout,
    ) -> Result<(), TryReserveError> {
        // SAFETY: Upheld by caller.
        unsafe { self.shrink(cap, elem_layout) }
    }

    #[inline]
    const fn needs_to_grow(&self, len: usize, additional: usize, elem_layout: Layout) -> bool
    /*@
    req [_]RawVecInner_share_(?k, ?t, self, ?elemLayout, ?alloc_id, ?ptr, ?capacity) &*&
        [?qa]lifetime_token(k);
    @*/
    //@ ens [qa]lifetime_token(k) &*& elem_layout != elemLayout || result == (additional > std::num::wrapping_sub_usize(capacity, len));
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        leak <Layout>.own(_t, elem_layout);
        open <RawVecInner<A>>.share(?k, _t, self);
        call();
    }
    @*/
    {
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_RawVecInner_(self_ref);
        //@ open_frac_borrow(k, ref_initialized_(self_ref), qa/2);
        //@ open [?f]ref_initialized_::<RawVecInner<A>>(self_ref)();
        //@ close exists(false);
        let r = additional > unsafe { &*(self as *const RawVecInner<A>) }.capacity(elem_layout.size()).wrapping_sub(len);
        //@ close [f]ref_initialized_::<RawVecInner<A>>(self_ref)();
        //@ close_frac_borrow(f, ref_initialized_(self_ref));
        r
    }

    #[inline]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    const unsafe fn set_ptr_and_cap(&mut self, ptr: NonNull<[u8]>, cap: usize)
    //@ req (*self).ptr |-> _ &*& (*self).cap |-> _ &*& cap <= isize::MAX;
    //@ ens (*self).ptr |-> ptr.as_non_null_ptr() &*& (*self).cap |-> UsizeNoHighBit::new(cap);
    //@ on_unwind_ens false;
    {
        //@ std::ptr::NonNull_new_as_ptr(ptr.as_non_null_ptr());
        // Allocators currently return a `NonNull<[u8]>` whose length matches
        // the size requested. If that ever changes, the capacity here should
        // change to `ptr.len() / size_of::<T>()`.
        self.ptr = ptr.cast();
        // SAFETY: Upheld by caller.
        self.cap = unsafe { Cap::new_unchecked(cap) };
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    /// - The sum of `len` and `additional` must be greater than the current capacity
    unsafe fn grow_exact(
        &mut self,
        len: usize,
        additional: usize,
        elem_layout: Layout,
    ) -> Result<(), TryReserveError> {
        if elem_layout.size() == 0 {
            // Since we return a capacity of `usize::MAX` when the type size is
            // 0, getting to here necessarily means the `RawVec` is overfull.
            return Err(CapacityOverflow.into());
        }

        let cap = len.checked_add(additional).ok_or(CapacityOverflow)?;

        // SAFETY: preconditions passed to caller
        let ptr = unsafe { self.finish_grow(cap, elem_layout)? };

        // SAFETY: `finish_grow` would have failed if `cap > isize::MAX`
        unsafe { self.set_ptr_and_cap(ptr, cap) };
        Ok(())
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    /// - `cap` must be less than or equal to `self.capacity(elem_layout.size())`
    #[inline]
    unsafe fn shrink(&mut self, cap: usize, elem_layout: Layout) -> Result<(), TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        *self |-> ?self0 &*&
        RawVecInner(t, self0, elem_layout, ?alloc_id, ?ptr0, ?capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), ?bs0);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        match result {
            Result::Ok(u) =>
                RawVecInner(t, self1, elem_layout, alloc_id, ?ptr1, ?capacity1) &*&
                array_at_lft_(alloc_id.lft, ptr1, capacity1 * elem_layout.size(), take(capacity1 * elem_layout.size(), bs0)) &*&
                cap <= capacity0 &*&
                cap <= capacity1 &*&
                capacity1 == if elem_layout.size() == 0 { usize::MAX } else { cap },
            Result::Err(e) =>
                RawVecInner(t, self1, elem_layout, alloc_id, ptr0, capacity0) &*&
                array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), bs0) &*&
                <TryReserveError>.own(t, e)
        };
    @*/
    /*@
    on_unwind_ens thread_token(t) &*& *self |-> ?self1 &*&
        RawVecInner(t, self1, elem_layout, alloc_id, ptr0, capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), bs0);
    @*/
    {
        //@ let k = begin_lifetime();
        //@ share_RawVecInner(k, self);
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_RawVecInner_(self_ref);
        //@ open_frac_borrow(k, ref_initialized_(self_ref), 1/2);
        //@ open [?f]ref_initialized_::<RawVecInner<A>>(self_ref)();
        //@ close exists(false);
        let capacity = self.capacity(elem_layout.size());
        //@ close [f]ref_initialized_::<RawVecInner<A>>(self_ref)();
        //@ close_frac_borrow(f, ref_initialized_(self_ref));
        //@ end_lifetime(k);
        //@ end_share_RawVecInner(self);
        assert!(cap <= capacity, "Tried to shrink to a larger capacity");
        // SAFETY: Just checked this isn't trying to grow
        unsafe { self.shrink_unchecked(cap, elem_layout) }
    }

    /// `shrink`, but without the capacity check.
    ///
    /// This is split out so that `shrink` can inline the check, since it
    /// optimizes out in things like `shrink_to_fit`, without needing to
    /// also inline all this code, as doing that ends up failing the
    /// `vec-shrink-panic` codegen test when `shrink_to_fit` ends up being too
    /// big for LLVM to be willing to inline.
    ///
    /// # Safety
    /// - `cap <= self.capacity()`
    /// - `elem_layout` must be valid for `self`.
    unsafe fn shrink_unchecked(
        &mut self,
        cap: usize,
        elem_layout: Layout,
    ) -> Result<(), TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        *self |-> ?self0 &*&
        RawVecInner(t, self0, elem_layout, ?alloc_id, ?ptr0, ?capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), ?bs0) &*&
        cap <= capacity0;
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        match result {
            Result::Ok(u) =>
                RawVecInner(t, self1, elem_layout, alloc_id, ?ptr1, ?capacity1) &*&
                array_at_lft_(alloc_id.lft, ptr1, capacity1 * elem_layout.size(), take(capacity1 * elem_layout.size(), bs0)) &*&
                cap <= capacity1 &*&
                capacity1 == if elem_layout.size() == 0 { usize::MAX } else { cap },
            Result::Err(e) =>
                RawVecInner(t, self1, elem_layout, alloc_id, ptr0, capacity0) &*&
                array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), bs0) &*&
                <TryReserveError>.own(t, e)
        };
    @*/
    /*@
    on_unwind_ens thread_token(t) &*& *self |-> ?self1 &*&
        RawVecInner(t, self1, elem_layout, alloc_id, ptr0, capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), bs0);
    @*/
    {
        //@ let k = begin_lifetime();
        //@ share_RawVecInner(k, self);
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_RawVecInner_(self_ref);
        //@ open_frac_borrow(k, ref_initialized_(self_ref), 1/2);
        //@ open [?f]ref_initialized_::<RawVecInner<A>>(self_ref)();
        // SAFETY: Precondition passed to caller
        let current_memory = unsafe { self.current_memory(elem_layout) };
        //@ close [f]ref_initialized_::<RawVecInner<A>>(self_ref)();
        //@ close_frac_borrow(f, ref_initialized_(self_ref));
        //@ end_lifetime(k);
        //@ end_share_RawVecInner(self);

        let Some((ptr, layout)) = current_memory else {
            //@ std::alloc::Layout_inv(elem_layout);
            //@ mul_zero(capacity0, elem_layout.size());
            //@ RawVecInner_inv2();
            return Ok(());
        };

        //@ open_points_to(self);

        //@ open RawVecInner(t, ?self01, elem_layout, alloc_id, ptr0, capacity0);
        //@ assert self01.ptr.as_ptr() == ptr0;
        //@ std::alloc::Layout_inv(elem_layout);
        /*@
        if capacity0 * elem_layout.size() != 0 {
            let elemLayout = elem_layout;
            assert elemLayout.repeat(capacity0) == some(pair(?allocLayout, ?stride));
            std::alloc::Layout_repeat_some_size_aligned(elemLayout, capacity0);
            std::alloc::Layout_inv(allocLayout);
        }
        @*/
        //@ std::alloc::Layout_size_Layout_from_size_align(capacity0 * elem_layout.size(), elem_layout.align());
        //@ std::alloc::Layout_align_Layout_from_size_align(capacity0 * elem_layout.size(), elem_layout.align());

        // If shrinking to 0, deallocate the buffer. We don't reach this point
        // for the T::IS_ZST case since current_memory() will have returned
        // None.
        if cap == 0 {
            //@ let alloc_ref = precreate_ref(&(*self).alloc);
            //@ let k1 = begin_lifetime();
            unsafe {
                //@ let_lft 'a = k1;
                //@ std::alloc::init_ref_Allocator_at_lifetime::<'a, A>(alloc_ref);
                self.alloc.deallocate/*@::<A, 'a>@*/(ptr, layout);
                //@ leak Allocator(_, _, _);
            };
            //@ end_lifetime(k1);
            //@ std::alloc::end_ref_Allocator_at_lifetime::<A>();
            self.ptr = NonNull::without_provenance(elem_layout.alignment().as_nonzero_usize());
            self.cap = ZERO_CAP;
            //@ let ptr1_ = (*self).ptr;
            //@ assert ptr1_.as_ptr() as usize == elem_layout.align();
            //@ div_rem_nonneg_unique(elem_layout.align(), elem_layout.align(), 1, 0);
            //@ std::alloc::Layout_repeat_0_intro(elem_layout);
            //@ close RawVecInner(t, *self, elem_layout, alloc_id, _, _);
        } else {
            // SAFETY: `cap` is less than the previous capacity, which must have fit in an
            // isize already for the non-ZST case. `shrink` is also sound to call since
            // `current_memory` ensures `ptr` and `layout` are correct for the old allocation,
            // while `new_layout` is computed with a smaller size than the old one per the
            // requirement we instate on our callers.
            let ptr = unsafe {
                // Layout cannot overflow here because it would have
                // overflowed earlier when capacity was larger.
                //@ mul_mono_l(cap, capacity0, elem_layout.size());
                let new_size = elem_layout.size().unchecked_mul(cap);
                let new_layout = Layout::from_size_align_unchecked(new_size, layout.align());
                //@ let alloc_ref = precreate_ref(&(*self).alloc);
                //@ let k1 = begin_lifetime();
                let r;
                {
                    //@ let_lft 'a = k1;
                    //@ std::alloc::init_ref_Allocator_at_lifetime::<'a, A>(alloc_ref);
                    r = self.alloc.shrink/*@::<A, 'a>@*/(ptr, layout, new_layout);
                    //@ leak Allocator(_, _, _);
                };
                //@ end_lifetime(k1);
                //@ std::alloc::end_ref_Allocator_at_lifetime::<A>();
                let new_layout_ref = &new_layout;
                match r {
                    Ok(ptr1) => Ok(ptr1),
                    Err(err) => {
                        //@ close RawVecInner(t, *self, elem_layout, alloc_id, ptr0, capacity0);
                        let e = AllocError { layout: *new_layout_ref, non_exhaustive: () };
                        //@ std::alloc::close_Layout_own(t, new_layout);
                        //@ close_tuple_0_own(t);
                        //@ close <collections::TryReserveErrorKind>.own(t, e);
                        Err(e)
                    }
                }?
            };
            // SAFETY: if the allocation is valid, then the capacity is too
            unsafe {
                //@ std::num::niche_types::UsizeNoHighBit_inv(self01.cap);
                self.set_ptr_and_cap(ptr, cap);
                //@ std::alloc::alloc_block_in_aligned(ptr_1.as_ptr() as *u8);
                //@ mul_zero(cap, elem_layout.size());
                //@ std::alloc::Layout_repeat_size_aligned_intro(elem_layout, cap);
                //@ close RawVecInner(t, *self, elem_layout, alloc_id, _, _);
            }
        }
        Ok(())
    }
}

#[rustc_const_unstable(feature = "const_heap", issue = "79597")]
const impl<A: [const] Allocator> RawVecInner<A> {
    /// # Safety
    ///
    /// This function deallocates the owned allocation, but does not update `ptr` or `cap` to
    /// prevent double-free or use-after-free. Essentially, do not do anything with the caller
    /// after this function returns.
    /// Ideally this function would take `self` by move, but it cannot because it exists to be
    /// called from a `Drop` impl.
    unsafe fn deallocate(&mut self, elem_layout: Layout)
    /*@
    req thread_token(?t) &*&
        *self |-> ?self0 &*&
        RawVecInner(t, self0, elem_layout, ?alloc_id, ?ptr_, ?capacity) &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        array_at_lft_(alloc_id.lft, ptr_, capacity * elem_layout.size(), _);
    @*/
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <RawVecInner<A>>.own(t, self1);
    //@ on_unwind_ens false;
    {
        //@ let k = begin_lifetime();
        //@ share_RawVecInner(k, self);
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_RawVecInner_(self_ref);
        //@ open_frac_borrow(k, ref_initialized_(self_ref), 1/2);
        //@ open [?f]ref_initialized_::<RawVecInner<A>>(self_ref)();
        // SAFETY: Precondition passed to caller
        let current_memory = unsafe { self.current_memory(elem_layout) };
        //@ close [f]ref_initialized_::<RawVecInner<A>>(self_ref)();
        //@ close_frac_borrow(f, ref_initialized_(self_ref));
        //@ end_lifetime(k);
        //@ end_share_RawVecInner(self);

        //@ open_points_to(self);
        //@ open RawVecInner(t, _, elem_layout, alloc_id, ptr_, capacity);
        if let Some((ptr, layout)) = current_memory {
            //@ let alloc_ref = precreate_ref(&(*self).alloc);
            //@ let k1 = begin_lifetime();
            unsafe {
                //@ let_lft 'a = k1;
                //@ std::alloc::init_ref_Allocator_at_lifetime::<'a, A>(alloc_ref);
                //@ std::alloc::Layout_repeat_some_size_aligned(elem_layout, capacity);
                //@ assert capacity * elem_layout.size() == layout.size();
                self.alloc.deallocate/*@::<A, 'a>@*/(ptr, layout);
            }
            //@ end_lifetime(k1);
            //@ std::alloc::end_ref_Allocator_at_lifetime::<A>();
        }
        //@ std::alloc::Allocator_to_own((*self).alloc);
        //@ close RawVecInner0(*self, elem_layout, ptr_, capacity);
        //@ close <RawVecInner<A>>.own(t, *self);
    }
}

// Central function for reserve error handling.
#[cfg(not(no_global_oom_handling))]
#[cold]
#[optimize(size)]
#[rustc_const_unstable(feature = "const_heap", issue = "79597")]
const fn handle_error(e: TryReserveError) -> !
//@ req thread_token(currentThread) &*& <collections::TryReserveError>.own(currentThread, e);
//@ ens false;
//@ on_unwind_ens thread_token(currentThread);
{
    //@ close exists(true);
    match e.kind() {
        CapacityOverflow => {
            //@ leak <collections::TryReserveError>.own(currentThread, _);
            //@ leak <collections::TryReserveErrorKind>.own(currentThread, _);
            capacity_overflow()
        },
        AllocError { layout, .. } => {
            //@ leak <collections::TryReserveError>.own(currentThread, _);
            //@ leak <collections::TryReserveErrorKind>.own(currentThread, _);
            //@ std::alloc::close_Layout_own(currentThread, layout);
            handle_alloc_error(layout)
        }
    }
}

#[inline]
#[rustc_const_unstable(feature = "const_heap", issue = "79597")]
const fn layout_array(cap: usize, elem_layout: Layout) -> Result<Layout, TryReserveError>
//@ req thread_token(currentThread);
/*@
ens thread_token(currentThread) &*& match result {
    Result::Ok(l) => elem_layout.repeat(cap) == some(pair(l, elem_layout.size())),
    Result::Err(e) => <collections::TryReserveError>.own(currentThread, e)
};
@*/
//@ on_unwind_ens thread_token(currentThread);
/*@
safety_proof {
    leak <std::alloc::Layout>.own(_t, elem_layout);
    let outcome = call();
    match outcome {
        returning(r) => {
            match r {
                Result::Ok(l) => { std::alloc::close_Layout_own(_t, l); }
                Result::Err(e) => {}
            }
            close <std::result::Result<std::alloc::Layout, collections::TryReserveError>>.own(_t, r);
        }
        unwinding => {}
    }
}
@*/
{
    // This is only used with `elem_layout`s which are those of real rust types,
    // which lets us use the much-simpler `repeat_packed`.
    debug_assert!(elem_layout.size() == elem_layout.pad_to_align().size());

    let result = match elem_layout.repeat_packed(cap) {
        Ok(layout) => {
            //@ std::alloc::Layout_repeat_size_aligned_intro(elem_layout, cap);
            Ok(layout)
        }
        Err(err) => {
            let e = CapacityOverflow;
            //@ close <collections::TryReserveErrorKind>.own(currentThread, collections::TryReserveErrorKind::CapacityOverflow);
            Err(e.into())
        }
    };
    result
}
