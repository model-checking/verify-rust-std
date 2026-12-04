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
