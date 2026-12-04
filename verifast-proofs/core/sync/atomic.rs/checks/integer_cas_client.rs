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
