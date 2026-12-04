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
