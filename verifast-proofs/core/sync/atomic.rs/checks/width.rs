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
