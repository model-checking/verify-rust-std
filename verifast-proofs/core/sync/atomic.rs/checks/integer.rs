// === file: integer-prepare.gh ===
/*@
pred_ctor ordinary<T>(p: *T)(;) = *p |-> ?v;

lem prepare_unsigned<T>(p: *T, k: lifetime_t)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& full_borrow(k, ordinary::<T>(p)) &*&
        p as usize % std::intrinsics::atomic_align_of::<T>() == 0;
    ens [q]lifetime_token(k) &*& [_]frac_borrow(k, sync::atomic::unsigned_content::<T>(p));
{
    let long = open_full_borrow_strong(k, ordinary::<T>(p), q);
    open ordinary::<T>(p)();
    {
        pred Pre() = *p |-> ?v;
        pred Post() = sync::atomic::unsigned_content::<T>(p)();
        close Pre();
        produce_lem_ptr_chunk atomic_block(Pre, Post)() {
            open Pre();
            std::intrinsics::close_atomic_points_to_m(p, sync::atomic::accepts_unsigned);
            close sync::atomic::unsigned_content::<T>(p)();
            close Post();
        } { perform_atomically(); }
        open Post();
    }
    {
        pred Ctx() = true;
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, sync::atomic::unsigned_content::<T>(p), long, ordinary::<T>(p))() {
            open Ctx();
            open sync::atomic::unsigned_content::<T>(p)();
            std::intrinsics::open_atomic_points_to(p);
            close ordinary::<T>(p)();
        } {
            close Ctx();
            close_full_borrow_strong(long, ordinary::<T>(p), sync::atomic::unsigned_content::<T>(p));
            full_borrow_mono(long, k, sync::atomic::unsigned_content::<T>(p));
        }
    }
    full_borrow_into_frac(k, sync::atomic::unsigned_content::<T>(p));
}
@*/
// === file: integer-storage.gh ===
/*@
lem halfword_excludes_byte(wide: *u16, index: usize)
    req *wide |-> ?v &*& 0 <= index &*& index < 2 &*& [?g]points_to_::<u8>((wide as *u8) + index, ?a) &*& 0 < g;
    ens false;
{
    to_u8s_(wide);
    let start = wide as *u8;
    array__split(start, index);
    open array_(start + index, 2 - index, _);
    merge_fractions points_to_::<u8>(start + index, _);
    points_to__limits(start + index);
}

lem opened_halfword_excludes_byte(wide: *u16, k: lifetime_t, q: real, f: real, index: usize)
    nonghost_callers_only
    req 0 < q &*& q < 1 &*& [1-q]lifetime_token(k) &*&
        [f]std::intrinsics::atomic_points_to::<u16>(wide, 1, sync::atomic::accepts_unsigned) &*&
        close_frac_borrow_token(f, sync::atomic::unsigned_content::<u16>(wide), q, k) &*&
        borrow_end_token(k, ordinary::<u16>(wide)) &*& 0 <= index &*& index < 2 &*&
        [?g]points_to_::<u8>((wide as *u8) + index, ?v) &*& 0 < g;
    ens false;
{
    close [f]sync::atomic::unsigned_content::<u16>(wide)();
    close_frac_borrow(f, sync::atomic::unsigned_content::<u16>(wide));
    end_lifetime(k);
    borrow_end(k, ordinary::<u16>(wide));
    open ordinary::<u16>(wide)();
    halfword_excludes_byte(wide, index);
}
@*/
/*@
fix scalar_layout<T>(value: T) -> bool {
    std::intrinsics::atomic_align_of::<T>() == std::mem::align_of::<T>()
}

pred open_scalar<T>(p: *T, k: lifetime_t, q: real, f: real) =
    [f]std::intrinsics::atomic_points_to::<T>(p, 1, sync::atomic::accepts_unsigned) &*&
    close_frac_borrow_token(f, sync::atomic::unsigned_content::<T>(p), q, k);

lem open_integer<T>(p: *T, k: lifetime_t, q: real)
    nonghost_callers_only
    req [q]lifetime_token(k) &*& [_]frac_borrow(k, sync::atomic::unsigned_content::<T>(p));
    ens open_scalar::<T>(p, k, q, ?f);
{
    let f = open_frac_borrow(k, sync::atomic::unsigned_content::<T>(p), q);
    open [f]sync::atomic::unsigned_content::<T>(p)();
    close open_scalar::<T>(p,k,q,f);
}

lem close_integer<T>(p: *T, k: lifetime_t, q: real)
    nonghost_callers_only
    req open_scalar::<T>(p, k, q, ?f);
    ens [q]lifetime_token(k);
{
    open open_scalar::<T>(p,k,q,f);
    close [f]sync::atomic::unsigned_content::<T>(p)();
    close_frac_borrow(f, sync::atomic::unsigned_content::<T>(p));
}

lem open_view_fraction<T>(p: *T, k: lifetime_t, t: thread_id_t, view: *sync::atomic::Atomic<T>, q: real)
    nonghost_callers_only
    req [_]sync::atomic::Atomic_share::<T>(k, t, view) &*& ref_origin(view) as pointer == p as pointer &*&
        [q]lifetime_token(k) &*& <T>.atomic_content(p) == sync::atomic::unsigned_content::<T>(p);
    ens open_scalar::<T>(p, k, q, ?f);
{
    open sync::atomic::Atomic_share::<T>(k, t, view);
    open_integer(p, k, q);
}

lem start_integer<T>(p: *T, k: lifetime_t)
    nonghost_callers_only
    req *p |-> ?value &*& [?q]lifetime_token(k) &*& p as usize % std::intrinsics::atomic_align_of::<T>() == 0;
    ens [q]lifetime_token(k) &*& [_]frac_borrow(k, sync::atomic::unsigned_content::<T>(p)) &*& borrow_end_token(k, ordinary::<T>(p));
{
    close ordinary::<T>(p)();
    borrow(k, ordinary::<T>(p));
    prepare_unsigned(p, k);
}

lem finish_integer<T>(p: *T, k: lifetime_t)
    nonghost_callers_only
    req lifetime_token(k) &*& borrow_end_token(k, ordinary::<T>(p));
    ens *p |-> ?value;
{
    end_lifetime(k);
    borrow_end(k, ordinary::<T>(p));
    open ordinary::<T>(p)();
}

lem integer_views_exclude_common_byte<T, U>(p: *T, k: lifetime_t, qa: real, qb: real, other: *U, i: usize, j: usize)
    nonghost_callers_only
    req 0 < qa &*& 0 < qb &*& qa + qb < 1 &*& [1-qa-qb]lifetime_token(k) &*&
        open_scalar::<T>(p, k, qa, ?fa) &*& open_scalar::<T>(p, k, qb, ?fb) &*&
        borrow_end_token(k, ordinary::<T>(p)) &*& [?g]points_to_(other, ?extra) &*& 0 < g &*&
        0 <= i &*& i < std::mem::size_of::<T>() &*& 0 <= j &*& j < std::mem::size_of::<U>() &*&
        (p as *u8) + i == (other as *u8) + j;
    ens false;
{
    close_integer(p, k, qa);
    close_integer(p, k, qb);
    finish_integer(p, k);
    to_u8s_(other);
    let base = other as *u8;
    array__split(base, j);
    open [g]array_(base + j, std::mem::size_of::<U>() - j, _);
    to_u8s_(p);
    let first = p as *u8;
    array__split(first, i);
    open array_(first + i, std::mem::size_of::<T>() - i, _);
    assert first + i == base + j;
    merge_fractions points_to_::<u8>(first + i, _);
    points_to__limits(first + i);
}
@*/
// === file: width.rs ===
use crate::sync::atomic::{AtomicU8, AtomicU16};


#[repr(C)]
struct Neighbors {
    wide: u16,
    next: u8,
    spare: u8,
}

const _: () = {
    assert!(crate::mem::size_of::<Neighbors>() == 4);
    assert!(crate::mem::offset_of!(Neighbors, wide) == 0);
    assert!(crate::mem::offset_of!(Neighbors, next) == 2);
};

unsafe fn disjoint_views(initial: u16, byte: u8)
//@ req std::intrinsics::atomic_align_of::<u16>() == std::mem::align_of::<u16>();
//@ ens true;
//@ on_unwind_ens false;
{
    let mut storage = Neighbors { wide: initial, next: byte, spare: 0 };
    let base = &raw mut storage;
    let wide = &raw mut storage.wide;
    let next = &raw mut storage.next;
    //@ to_u8s_(wide);
    //@ from_u8s_(wide);
    //@ points_to_limits(wide);
    //@ let interior = (wide as *u8) + 1;
    //@ assert object_pointer_within_limits(interior, 1) == true;
    //@ std::intrinsics::atomic_align_of_u8();
    //@ div_rem_nonneg(interior as usize, 1);
    //@ assert interior as usize % std::intrinsics::atomic_align_of::<u8>() == 0;
    //@ close ordinary::<u16>(wide)();
    //@ let k = begin_lifetime();
    //@ borrow(k, ordinary::<u16>(wide));
    //@ prepare_unsigned(wide, k);
    //@ points_to_limits(next);
    //@ div_rem_nonneg(next as usize, 1);
    //@ close ordinary::<u8>(next)();
    //@ borrow(k, ordinary::<u8>(next));
    //@ prepare_unsigned(next, k);
    {
        //@ let_lft 'a = k;
        let large = unsafe { AtomicU16::from_ptr/*@::<'a>@*/(wide) };
        let small = unsafe { AtomicU8::from_ptr/*@::<'a>@*/(next) };
        let first = large.as_ptr();
        let second = small.as_ptr();
        //@ assert first == wide;
        //@ assert second == next;
        //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Relaxed);
        large.store(initial, crate::sync::atomic::Ordering::Relaxed);
        //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Relaxed);
        small.store(byte, crate::sync::atomic::Ordering::Relaxed);
        //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Relaxed);
        let _ = small.load(crate::sync::atomic::Ordering::Relaxed);
        // Both views exist before either atomic permission is opened.
        //@ let f = open_frac_borrow(k, sync::atomic::unsigned_content::<u16>(wide), 1/4);
        //@ let g = open_frac_borrow(k, sync::atomic::unsigned_content::<u8>(next), 1/4);
        //@ open [f]sync::atomic::unsigned_content::<u16>(wide)();
        //@ open [g]sync::atomic::unsigned_content::<u8>(next)();
        //@ close [f]sync::atomic::unsigned_content::<u16>(wide)();
        //@ close [g]sync::atomic::unsigned_content::<u8>(next)();
        //@ close_frac_borrow(g, sync::atomic::unsigned_content::<u8>(next));
        //@ close_frac_borrow(f, sync::atomic::unsigned_content::<u16>(wide));
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, ordinary::<u16>(wide));
    //@ borrow_end(k, ordinary::<u8>(next));
    //@ open ordinary::<u16>(wide)();
    //@ open ordinary::<u8>(next)();
    let _a = unsafe { *wide };
    let _b = unsafe { *next };
    unsafe { *wide = 19; *next = 74 };
    //@ close Neighbors_wide_(base, _);
    //@ close Neighbors_next_(base, _);
}
unsafe fn borrowed_view8<'a>(ptr: *mut u8) -> &'a AtomicU8
//@ req [?q]lifetime_token('a) &*& [_]frac_borrow('a, sync::atomic::unsigned_content::<u8>(ptr)) &*& ref_origin(ptr) == ptr;
//@ ens [q]lifetime_token('a) &*& [_]frac_borrow('a, sync::atomic::unsigned_content::<u8>(ref_origin(result))) &*& [_]frac_borrow('a, ref_initialized_(result)) &*& ref_origin(result) as *u8 == ptr;
//@ on_unwind_ens false;
{
    let view = unsafe { AtomicU8::from_ptr/*@::<'a>@*/(ptr) };
    //@ open sync::atomic::Atomic_share::<u8>('a, currentThread, view);
    view
}

unsafe fn borrowed_view16<'a>(ptr: *mut u16) -> &'a AtomicU16
//@ req [?q]lifetime_token('a) &*& [_]frac_borrow('a, sync::atomic::unsigned_content::<u16>(ptr)) &*& ref_origin(ptr) == ptr;
//@ ens [q]lifetime_token('a) &*& [_]frac_borrow('a, sync::atomic::unsigned_content::<u16>(ref_origin(result))) &*& [_]frac_borrow('a, ref_initialized_(result)) &*& ref_origin(result) as *u16 == ptr;
//@ on_unwind_ens false;
{
    let view = unsafe { AtomicU16::from_ptr/*@::<'a>@*/(ptr) };
    //@ open sync::atomic::Atomic_share::<u16>('a, currentThread, view);
    view
}
unsafe fn borrowed_store8(receiver: &AtomicU8, val: u8, order: crate::sync::atomic::Ordering)
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, sync::atomic::unsigned_content::<u8>(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& order != sync::atomic::Ordering::Acquire &*& order != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<u8>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<u8>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    receiver.store(val, order)
}

unsafe fn borrowed_load8(receiver: &AtomicU8, order: crate::sync::atomic::Ordering) -> u8
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, sync::atomic::unsigned_content::<u8>(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& order != sync::atomic::Ordering::Release &*& order != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<u8>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<u8>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    receiver.load(order)
}

unsafe fn borrowed_store16(receiver: &AtomicU16, val: u16, order: crate::sync::atomic::Ordering)
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, sync::atomic::unsigned_content::<u16>(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& order != sync::atomic::Ordering::Acquire &*& order != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<u16>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<u16>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    receiver.store(val, order)
}

unsafe fn borrowed_load16(receiver: &AtomicU16, order: crate::sync::atomic::Ordering) -> u16
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, sync::atomic::unsigned_content::<u16>(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& order != sync::atomic::Ordering::Release &*& order != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<u16>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<u16>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    receiver.load(order)
}

use crate::sync::atomic::{AtomicI8, AtomicI16, AtomicI32, AtomicI64, AtomicU64};
#[cfg(target_has_atomic_load_store = "128")]
use crate::sync::atomic::{AtomicI128, AtomicU128};


macro_rules! check_integer_view {
    ($name:ident, $ty:ty, $atomic:ident) => {
        const _: () = {
            assert!(crate::mem::size_of::<$atomic>() == crate::mem::size_of::<$ty>());
            assert!(crate::mem::align_of::<$atomic>() == crate::mem::align_of::<$ty>());
        };

        unsafe fn $name(initial: $ty, replacement: $ty) -> $ty
        //@ req scalar_layout(initial) == true;
        //@ ens result == replacement;
        //@ on_unwind_ens false;
        {
            let mut storage = initial;
            let p = &raw mut storage;
            //@ to_u8s_(p);
            //@ from_u8s_(p);
            //@ let k = begin_lifetime();
            //@ start_integer(p, k);
            {
                //@ let_lft 'a = k;
                let view = unsafe { $atomic::from_ptr/*@::<'a>@*/(p) };
                let raw = view.as_ptr();
                //@ assert raw == p;
                //@ open_view_fraction(p, k, currentThread, view, 1/4);
                //@ open_view_fraction(p, k, currentThread, view, 1/8);
                //@ close_integer(p, k, 1/8);
                //@ close_integer(p, k, 1/4);
            }
            //@ finish_integer(p, k);
            let _old = unsafe { *p };
            unsafe { *p = replacement };
            unsafe { *p }
        }
    };
}

check_integer_view!(i8_view, i8, AtomicI8);
check_integer_view!(i16_view, i16, AtomicI16);
check_integer_view!(i32_view, i32, AtomicI32);
check_integer_view!(i64_view, i64, AtomicI64);
check_integer_view!(u64_view, u64, AtomicU64);
#[cfg(target_has_atomic_load_store = "128")]
check_integer_view!(i128_view, i128, AtomicI128);
#[cfg(target_has_atomic_load_store = "128")]
check_integer_view!(u128_view, u128, AtomicU128);
// === file: integer_cas_client.rs ===
use crate::sync::atomic::{self, Ordering};

// Each expansion retains the original pointer and recovers its storage after both calls.
macro_rules! compare_integer_slot {
    ($client:ident, $ty:ty, $atomic:ident) => {
        unsafe fn $client(initial: $ty, expected: $ty, next: $ty, after: $ty,
                          success: Ordering, failure: Ordering) -> (Result<$ty, $ty>, Result<$ty, $ty>, $ty)
        //@ req scalar_layout(initial) == true &*& failure != sync::atomic::Ordering::Release &*& failure != sync::atomic::Ordering::AcqRel;
        //@ ens result::Result_own(currentThread, result.0) &*& result::Result_own(currentThread, result.1) &*& result.2 == after;
        //@ on_unwind_ens false;
        {
            let mut value = initial;
            let ptr = &raw mut value;
            //@ to_u8s_(ptr);
            //@ from_u8s_(ptr);
            //@ let k = begin_lifetime();
            //@ start_integer(ptr, k);
            let strong;
            let weak;
            {
                //@ let_lft 'a = k;
                let slot = unsafe { atomic::$atomic::from_ptr/*@::<'a>@*/(ptr) };
                //@ close sync::atomic::Ordering_own(currentThread, success);
                //@ close sync::atomic::Ordering_own(currentThread, failure);
                strong = slot.compare_exchange(expected, next, success, failure);
                //@ assert match strong { Result::Ok(v) => v == expected, Result::Err(v) => v != expected };
                //@ close sync::atomic::Ordering_own(currentThread, success);
                //@ close sync::atomic::Ordering_own(currentThread, failure);
                weak = slot.compare_exchange_weak(expected, next, success, failure);
                //@ assert match weak { Result::Ok(v) => v == expected, Result::Err(v) => true };
            }
            //@ finish_integer(ptr, k);
            let _observed = unsafe { *ptr };
            unsafe { *ptr = after };
            (strong, weak, unsafe { *ptr })
        }
    };
}

compare_integer_slot!(cas_i8, i8, AtomicI8);
compare_integer_slot!(cas_u8, u8, AtomicU8);
compare_integer_slot!(cas_i16, i16, AtomicI16);
compare_integer_slot!(cas_u16, u16, AtomicU16);
compare_integer_slot!(cas_i32, i32, AtomicI32);
compare_integer_slot!(cas_u32, u32, AtomicU32);
compare_integer_slot!(cas_i64, i64, AtomicI64);
compare_integer_slot!(cas_u64, u64, AtomicU64);
compare_integer_slot!(cas_isize, isize, AtomicIsize);
compare_integer_slot!(cas_usize, usize, AtomicUsize);
#[cfg(target_has_atomic = "128")]
compare_integer_slot!(cas_i128, i128, AtomicI128);
#[cfg(target_has_atomic = "128")]
compare_integer_slot!(cas_u128, u128, AtomicU128);
// === file: integer_swap_client.rs ===
macro_rules! borrow_and_swap {
    ($name:ident, $word:ty, $atomic:ty) => {
        unsafe fn $name(initial: $word, replacement: $word, order: crate::sync::atomic::Ordering) -> $word
        //@ req scalar_layout(initial) == true;
        //@ ens result == initial;
        //@ on_unwind_ens false;
        {
            let mut value = initial;
            let p = &raw mut value;
            //@ to_u8s_(p);
            //@ from_u8s_(p);
            //@ let k = begin_lifetime();
            //@ start_integer(p, k);
            {
                //@ let_lft 'a = k;
                let view = unsafe { <$atomic>::from_ptr/*@::<'a>@*/(p) };
                //@ close sync::atomic::Ordering_own(currentThread, order);
                let _old = view.swap(replacement, order);
            }
            //@ finish_integer(p, k);
            let _observed = unsafe { *p };
            unsafe { *p = initial };
            unsafe { *p }
        }
    };
}

borrow_and_swap!(swap_i8, i8, crate::sync::atomic::AtomicI8);
borrow_and_swap!(swap_u8, u8, crate::sync::atomic::AtomicU8);
borrow_and_swap!(swap_i16, i16, crate::sync::atomic::AtomicI16);
borrow_and_swap!(swap_u16, u16, crate::sync::atomic::AtomicU16);
borrow_and_swap!(swap_i32, i32, crate::sync::atomic::AtomicI32);
borrow_and_swap!(swap_u32, u32, crate::sync::atomic::AtomicU32);
borrow_and_swap!(swap_i64, i64, crate::sync::atomic::AtomicI64);
borrow_and_swap!(swap_u64, u64, crate::sync::atomic::AtomicU64);
borrow_and_swap!(swap_isize, isize, crate::sync::atomic::AtomicIsize);
borrow_and_swap!(swap_usize, usize, crate::sync::atomic::AtomicUsize);
#[cfg(target_has_atomic = "128")]
borrow_and_swap!(swap_i128, i128, crate::sync::atomic::AtomicI128);
#[cfg(target_has_atomic = "128")]
borrow_and_swap!(swap_u128, u128, crate::sync::atomic::AtomicU128);
// === file: integer_rmw_client.rs ===
use crate::sync::atomic::{AtomicI8, AtomicI16, AtomicI32, AtomicI64, AtomicU8, AtomicU16, AtomicU64};
#[cfg(target_has_atomic = "128")]
use crate::sync::atomic::{AtomicI128, AtomicU128};

// The enclosing proof module supplies start_integer and finish_integer.
// Each expansion starts with a genuine initialized slot.
macro_rules! integer_rmw_client {
    ($client:ident, $word:ty, $atomic:ty) => {
        unsafe fn $client(initial: $word, operand: $word) -> $word
        //@ req scalar_layout(initial) == true;
        //@ ens result == operand;
        //@ on_unwind_ens false;
        {
            let mut storage = initial;
            let ptr = &raw mut storage;
            //@ to_u8s_(ptr);
            //@ from_u8s_(ptr);
            //@ let k = begin_lifetime();
            //@ start_integer(ptr, k);
            {
                //@ let_lft 'a = k;
                let slot = unsafe { <$atomic>::from_ptr/*@::<'a>@*/(ptr) };
                //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Relaxed);
                let a = slot.fetch_add(operand, crate::sync::atomic::Ordering::Relaxed);
                //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Acquire);
                let b = slot.fetch_sub(a, crate::sync::atomic::Ordering::Acquire);
                //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Release);
                let c = slot.fetch_and(b, crate::sync::atomic::Ordering::Release);
                //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::AcqRel);
                let d = slot.fetch_nand(c, crate::sync::atomic::Ordering::AcqRel);
                //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::SeqCst);
                let e = slot.fetch_or(d, crate::sync::atomic::Ordering::SeqCst);
                //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Relaxed);
                let f = slot.fetch_xor(e, crate::sync::atomic::Ordering::Relaxed);
                //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Release);
                let g = slot.fetch_max(f, crate::sync::atomic::Ordering::Release);
                //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Acquire);
                let _ = slot.fetch_min(g, crate::sync::atomic::Ordering::Acquire);
            }
            //@ finish_integer(ptr, k);
            let _previous = unsafe { *ptr };
            unsafe { *ptr = operand };
            unsafe { *ptr }
        }
    };
}

integer_rmw_client!(rmw_i8, i8, AtomicI8);
integer_rmw_client!(rmw_u8, u8, AtomicU8);
integer_rmw_client!(rmw_i16, i16, AtomicI16);
integer_rmw_client!(rmw_u16, u16, AtomicU16);
integer_rmw_client!(rmw_i32, i32, AtomicI32);
integer_rmw_client!(rmw_u32, u32, crate::sync::atomic::AtomicU32);
integer_rmw_client!(rmw_i64, i64, AtomicI64);
integer_rmw_client!(rmw_u64, u64, AtomicU64);
integer_rmw_client!(rmw_isize, isize, crate::sync::atomic::AtomicIsize);
integer_rmw_client!(rmw_usize, usize, crate::sync::atomic::AtomicUsize);
#[cfg(target_has_atomic = "128")]
integer_rmw_client!(rmw_i128, i128, AtomicI128);
#[cfg(target_has_atomic = "128")]
integer_rmw_client!(rmw_u128, u128, AtomicU128);
