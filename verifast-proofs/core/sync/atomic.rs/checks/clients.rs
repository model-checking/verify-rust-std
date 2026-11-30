// Validation caller, not part of the standard-library target.
unsafe fn boolean_borrow_client(ptr: *mut bool, value: bool)
//@ req *ptr |-> ?initial &*& ref_origin(ptr) == ptr;
//@ ens *ptr |-> ?final_value;
//@ on_unwind_ens false;
{
    //@ let t = currentThread;
    //@ let k = begin_lifetime();
    //@ close bool_full_borrow_content(t, ptr)();
    //@ borrow(k, bool_full_borrow_content(t, ptr));
    //@ prepare_boolean_view(ptr, k, t);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicBool::from_ptr/*@::<'a>@*/(ptr) };
        let second_view = unsafe { AtomicBool::from_ptr/*@::<'a>@*/(ptr) };
        //@ open Atomic_share::<bool>('a, t, view);
        //@ assert [?q]lifetime_token('a);
        //@ open_frac_borrow('a, AtomicBool_content(ptr), q);
        //@ open [?f]AtomicBool_content(ptr)();
        //@ close atomic_intrinsics::store_permission(ptr as *u8, true, f, AtomicBool_inv, none);
        //@ close atomic_intrinsics::store_access(ptr as *u8, false, true, f, AtomicBool_inv, none, atomic_intrinsics::no_io_post());
        unsafe { atomic_store::<u8, false>(ptr as *mut u8, value as u8, Ordering::Relaxed); }
        //@ open atomic_intrinsics::store_outcome(ptr as *u8, false, true, f, AtomicBool_inv, none, atomic_intrinsics::no_io_post(), value as u8);
        //@ open atomic_intrinsics::store_permission(ptr as *u8, true, f, AtomicBool_inv, none);
        //@ close atomic_intrinsics::load_access(ptr as *u8, false, f, AtomicBool_inv, atomic_intrinsics::no_io_post());
        let bool_loaded = unsafe { atomic_load::<u8, false>(ptr as *const u8, Ordering::Acquire) };
        //@ open atomic_intrinsics::load_outcome(ptr as *u8, false, f, AtomicBool_inv, atomic_intrinsics::no_io_post(), bool_loaded);
        //@ assert bool_loaded == 0 || bool_loaded == 1;
        let bool_swapped = unsafe { atomic_swap::<u8>(ptr as *mut u8, value as u8, Ordering::AcqRel) };
        //@ assert bool_swapped == 0 || bool_swapped == 1;
        // Even an out-of-invariant comparison operand is safe: only the new
        // value is written, and the returned value obeys the storage invariant.
        let bool_compared = unsafe { atomic_compare_exchange::<u8>(ptr as *mut u8, 255, value as u8, Ordering::SeqCst, Ordering::Acquire) };
        match bool_compared {
            Ok(bool_result_0) => { //@ assert bool_result_0 == 0 || bool_result_0 == 1;
            }
            Err(bool_result_1) => { //@ assert bool_result_1 == 0 || bool_result_1 == 1;
            }
        }
        let bool_weak = unsafe { atomic_compare_exchange_weak::<u8>(ptr as *mut u8, 255, value as u8, Ordering::Relaxed, Ordering::Relaxed) };
        match bool_weak {
            Ok(bool_result_2) => { //@ assert bool_result_2 == 0 || bool_result_2 == 1;
            }
            Err(bool_result_3) => { //@ assert bool_result_3 == 0 || bool_result_3 == 1;
            }
        }
        //@ close [f]AtomicBool_content(ptr)();
        //@ close_frac_borrow(f, AtomicBool_content(ptr));
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, bool_full_borrow_content(t, ptr));
    //@ open bool_full_borrow_content(t, ptr)();
}

unsafe fn i8_borrow_client(ptr: *mut i8, value: i8)
//@ req *ptr |-> ?initial &*& ref_origin(ptr) == ptr &*& ptr as usize % intrinsics::atomic_align_of::<i8>() == 0;
//@ ens *ptr |-> ?final_value;
//@ on_unwind_ens false;
{
    //@ let t = currentThread;
    //@ let k = begin_lifetime();
    //@ close Primitive_content::<i8>(ptr)();
    //@ borrow(k, Primitive_content::<i8>(ptr));
    //@ prepare_atomic_integer(ptr, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicI8::from_ptr/*@::<'a>@*/(ptr) };
        let second_view = unsafe { AtomicI8::from_ptr/*@::<'a>@*/(ptr) };
        //@ open Atomic_share::<i8>('a, t, view);
        //@ assert [?q]lifetime_token('a);
        //@ open_frac_borrow('a, AtomicInt_content::<i8>(ptr), q);
        //@ open [?f]AtomicInt_content::<i8>(ptr)();
        //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
        unsafe { crate::atomic_intrinsics::atomic_store_Relaxed__VeriFast_wrapper::<i8, false>(ptr, value); }
        //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
        //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        unsafe {
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<i8, false>(ptr, value, Ordering::Relaxed);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_0 = atomic_load::<i8, false>(ptr, Ordering::Acquire);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_0);
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<i8, true>(ptr, value, Ordering::Release);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_1 = atomic_load::<i8, true>(ptr, Ordering::SeqCst);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_1);
            let _ = atomic_swap(ptr, value, Ordering::AcqRel);
            let _ = atomic_add::<i8, i8>(ptr, value, Ordering::Relaxed);
            let _ = atomic_sub::<i8, i8>(ptr, value, Ordering::SeqCst);
            let _ = atomic_compare_exchange(ptr, value, value, Ordering::AcqRel, Ordering::Acquire);
            let _ = atomic_compare_exchange_weak(ptr, value, value, Ordering::SeqCst, Ordering::Relaxed);
            let _ = atomic_and::<i8, i8>(ptr, value, Ordering::Relaxed);
            let _ = atomic_nand::<i8, i8>(ptr, value, Ordering::AcqRel);
            let _ = atomic_or::<i8, i8>(ptr, value, Ordering::Release);
            let _ = atomic_xor::<i8, i8>(ptr, value, Ordering::Acquire);
            let _ = atomic_max(ptr, value, Ordering::SeqCst);
            let _ = atomic_min(ptr, value, Ordering::Relaxed);
        }
        //@ close [f]AtomicInt_content::<i8>(ptr)();
        //@ close_frac_borrow(f, AtomicInt_content::<i8>(ptr));
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, Primitive_content::<i8>(ptr));
    //@ open Primitive_content::<i8>(ptr)();
}

unsafe fn u8_borrow_client(ptr: *mut u8, value: u8)
//@ req *ptr |-> ?initial &*& ref_origin(ptr) == ptr &*& ptr as usize % intrinsics::atomic_align_of::<u8>() == 0;
//@ ens *ptr |-> ?final_value;
//@ on_unwind_ens false;
{
    //@ let t = currentThread;
    //@ let k = begin_lifetime();
    //@ close Primitive_content::<u8>(ptr)();
    //@ borrow(k, Primitive_content::<u8>(ptr));
    //@ prepare_atomic_integer(ptr, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicU8::from_ptr/*@::<'a>@*/(ptr) };
        let second_view = unsafe { AtomicU8::from_ptr/*@::<'a>@*/(ptr) };
        //@ open Atomic_share::<u8>('a, t, view);
        //@ assert [?q]lifetime_token('a);
        //@ open_frac_borrow('a, AtomicInt_content::<u8>(ptr), q);
        //@ open [?f]AtomicInt_content::<u8>(ptr)();
        //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
        unsafe { crate::atomic_intrinsics::atomic_store_Relaxed__VeriFast_wrapper::<u8, false>(ptr, value); }
        //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
        //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        unsafe {
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<u8, false>(ptr, value, Ordering::Relaxed);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_2 = atomic_load::<u8, false>(ptr, Ordering::Acquire);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_2);
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<u8, true>(ptr, value, Ordering::Release);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_3 = atomic_load::<u8, true>(ptr, Ordering::SeqCst);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_3);
            let _ = atomic_swap(ptr, value, Ordering::AcqRel);
            let _ = atomic_add::<u8, u8>(ptr, value, Ordering::Relaxed);
            let _ = atomic_sub::<u8, u8>(ptr, value, Ordering::SeqCst);
            let _ = atomic_compare_exchange(ptr, value, value, Ordering::AcqRel, Ordering::Acquire);
            let _ = atomic_compare_exchange_weak(ptr, value, value, Ordering::SeqCst, Ordering::Relaxed);
            let _ = atomic_and::<u8, u8>(ptr, value, Ordering::Relaxed);
            let _ = atomic_nand::<u8, u8>(ptr, value, Ordering::AcqRel);
            let _ = atomic_or::<u8, u8>(ptr, value, Ordering::Release);
            let _ = atomic_xor::<u8, u8>(ptr, value, Ordering::Acquire);
            let _ = atomic_umax(ptr, value, Ordering::SeqCst);
            let _ = atomic_umin(ptr, value, Ordering::Relaxed);
        }
        //@ close [f]AtomicInt_content::<u8>(ptr)();
        //@ close_frac_borrow(f, AtomicInt_content::<u8>(ptr));
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, Primitive_content::<u8>(ptr));
    //@ open Primitive_content::<u8>(ptr)();
}

unsafe fn i16_borrow_client(ptr: *mut i16, value: i16)
//@ req *ptr |-> ?initial &*& ref_origin(ptr) == ptr &*& ptr as usize % intrinsics::atomic_align_of::<i16>() == 0;
//@ ens *ptr |-> ?final_value;
//@ on_unwind_ens false;
{
    //@ let t = currentThread;
    //@ let k = begin_lifetime();
    //@ close Primitive_content::<i16>(ptr)();
    //@ borrow(k, Primitive_content::<i16>(ptr));
    //@ prepare_atomic_integer(ptr, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicI16::from_ptr/*@::<'a>@*/(ptr) };
        let second_view = unsafe { AtomicI16::from_ptr/*@::<'a>@*/(ptr) };
        //@ open Atomic_share::<i16>('a, t, view);
        //@ assert [?q]lifetime_token('a);
        //@ open_frac_borrow('a, AtomicInt_content::<i16>(ptr), q);
        //@ open [?f]AtomicInt_content::<i16>(ptr)();
        //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
        unsafe { crate::atomic_intrinsics::atomic_store_Relaxed__VeriFast_wrapper::<i16, false>(ptr, value); }
        //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
        //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        unsafe {
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<i16, false>(ptr, value, Ordering::Relaxed);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_4 = atomic_load::<i16, false>(ptr, Ordering::Acquire);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_4);
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<i16, true>(ptr, value, Ordering::Release);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_5 = atomic_load::<i16, true>(ptr, Ordering::SeqCst);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_5);
            let _ = atomic_swap(ptr, value, Ordering::AcqRel);
            let _ = atomic_add::<i16, i16>(ptr, value, Ordering::Relaxed);
            let _ = atomic_sub::<i16, i16>(ptr, value, Ordering::SeqCst);
            let _ = atomic_compare_exchange(ptr, value, value, Ordering::AcqRel, Ordering::Acquire);
            let _ = atomic_compare_exchange_weak(ptr, value, value, Ordering::SeqCst, Ordering::Relaxed);
            let _ = atomic_and::<i16, i16>(ptr, value, Ordering::Relaxed);
            let _ = atomic_nand::<i16, i16>(ptr, value, Ordering::AcqRel);
            let _ = atomic_or::<i16, i16>(ptr, value, Ordering::Release);
            let _ = atomic_xor::<i16, i16>(ptr, value, Ordering::Acquire);
            let _ = atomic_max(ptr, value, Ordering::SeqCst);
            let _ = atomic_min(ptr, value, Ordering::Relaxed);
        }
        //@ close [f]AtomicInt_content::<i16>(ptr)();
        //@ close_frac_borrow(f, AtomicInt_content::<i16>(ptr));
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, Primitive_content::<i16>(ptr));
    //@ open Primitive_content::<i16>(ptr)();
}

unsafe fn u16_borrow_client(ptr: *mut u16, value: u16)
//@ req *ptr |-> ?initial &*& ref_origin(ptr) == ptr &*& ptr as usize % intrinsics::atomic_align_of::<u16>() == 0;
//@ ens *ptr |-> ?final_value;
//@ on_unwind_ens false;
{
    //@ let t = currentThread;
    //@ let k = begin_lifetime();
    //@ close Primitive_content::<u16>(ptr)();
    //@ borrow(k, Primitive_content::<u16>(ptr));
    //@ prepare_atomic_integer(ptr, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicU16::from_ptr/*@::<'a>@*/(ptr) };
        let second_view = unsafe { AtomicU16::from_ptr/*@::<'a>@*/(ptr) };
        //@ open Atomic_share::<u16>('a, t, view);
        //@ assert [?q]lifetime_token('a);
        //@ open_frac_borrow('a, AtomicInt_content::<u16>(ptr), q);
        //@ open [?f]AtomicInt_content::<u16>(ptr)();
        //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
        unsafe { crate::atomic_intrinsics::atomic_store_Relaxed__VeriFast_wrapper::<u16, false>(ptr, value); }
        //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
        //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        unsafe {
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<u16, false>(ptr, value, Ordering::Relaxed);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_6 = atomic_load::<u16, false>(ptr, Ordering::Acquire);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_6);
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<u16, true>(ptr, value, Ordering::Release);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_7 = atomic_load::<u16, true>(ptr, Ordering::SeqCst);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_7);
            let _ = atomic_swap(ptr, value, Ordering::AcqRel);
            let _ = atomic_add::<u16, u16>(ptr, value, Ordering::Relaxed);
            let _ = atomic_sub::<u16, u16>(ptr, value, Ordering::SeqCst);
            let _ = atomic_compare_exchange(ptr, value, value, Ordering::AcqRel, Ordering::Acquire);
            let _ = atomic_compare_exchange_weak(ptr, value, value, Ordering::SeqCst, Ordering::Relaxed);
            let _ = atomic_and::<u16, u16>(ptr, value, Ordering::Relaxed);
            let _ = atomic_nand::<u16, u16>(ptr, value, Ordering::AcqRel);
            let _ = atomic_or::<u16, u16>(ptr, value, Ordering::Release);
            let _ = atomic_xor::<u16, u16>(ptr, value, Ordering::Acquire);
            let _ = atomic_umax(ptr, value, Ordering::SeqCst);
            let _ = atomic_umin(ptr, value, Ordering::Relaxed);
        }
        //@ close [f]AtomicInt_content::<u16>(ptr)();
        //@ close_frac_borrow(f, AtomicInt_content::<u16>(ptr));
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, Primitive_content::<u16>(ptr));
    //@ open Primitive_content::<u16>(ptr)();
}

unsafe fn i32_borrow_client(ptr: *mut i32, value: i32)
//@ req *ptr |-> ?initial &*& ref_origin(ptr) == ptr &*& ptr as usize % intrinsics::atomic_align_of::<i32>() == 0;
//@ ens *ptr |-> ?final_value;
//@ on_unwind_ens false;
{
    //@ let t = currentThread;
    //@ let k = begin_lifetime();
    //@ close Primitive_content::<i32>(ptr)();
    //@ borrow(k, Primitive_content::<i32>(ptr));
    //@ prepare_atomic_integer(ptr, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicI32::from_ptr/*@::<'a>@*/(ptr) };
        let second_view = unsafe { AtomicI32::from_ptr/*@::<'a>@*/(ptr) };
        //@ open Atomic_share::<i32>('a, t, view);
        //@ assert [?q]lifetime_token('a);
        //@ open_frac_borrow('a, AtomicInt_content::<i32>(ptr), q);
        //@ open [?f]AtomicInt_content::<i32>(ptr)();
        //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
        unsafe { crate::atomic_intrinsics::atomic_store_Relaxed__VeriFast_wrapper::<i32, false>(ptr, value); }
        //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
        //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        unsafe {
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<i32, false>(ptr, value, Ordering::Relaxed);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_8 = atomic_load::<i32, false>(ptr, Ordering::Acquire);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_8);
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<i32, true>(ptr, value, Ordering::Release);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_9 = atomic_load::<i32, true>(ptr, Ordering::SeqCst);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_9);
            let _ = atomic_swap(ptr, value, Ordering::AcqRel);
            let _ = atomic_add::<i32, i32>(ptr, value, Ordering::Relaxed);
            let _ = atomic_sub::<i32, i32>(ptr, value, Ordering::SeqCst);
            let _ = atomic_compare_exchange(ptr, value, value, Ordering::AcqRel, Ordering::Acquire);
            let _ = atomic_compare_exchange_weak(ptr, value, value, Ordering::SeqCst, Ordering::Relaxed);
            let _ = atomic_and::<i32, i32>(ptr, value, Ordering::Relaxed);
            let _ = atomic_nand::<i32, i32>(ptr, value, Ordering::AcqRel);
            let _ = atomic_or::<i32, i32>(ptr, value, Ordering::Release);
            let _ = atomic_xor::<i32, i32>(ptr, value, Ordering::Acquire);
            let _ = atomic_max(ptr, value, Ordering::SeqCst);
            let _ = atomic_min(ptr, value, Ordering::Relaxed);
        }
        //@ close [f]AtomicInt_content::<i32>(ptr)();
        //@ close_frac_borrow(f, AtomicInt_content::<i32>(ptr));
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, Primitive_content::<i32>(ptr));
    //@ open Primitive_content::<i32>(ptr)();
}

unsafe fn u32_borrow_client(ptr: *mut u32, value: u32)
//@ req *ptr |-> ?initial &*& ref_origin(ptr) == ptr &*& ptr as usize % intrinsics::atomic_align_of::<u32>() == 0;
//@ ens *ptr |-> ?final_value;
//@ on_unwind_ens false;
{
    //@ let t = currentThread;
    //@ let k = begin_lifetime();
    //@ close Primitive_content::<u32>(ptr)();
    //@ borrow(k, Primitive_content::<u32>(ptr));
    //@ prepare_atomic_integer(ptr, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicU32::from_ptr/*@::<'a>@*/(ptr) };
        let second_view = unsafe { AtomicU32::from_ptr/*@::<'a>@*/(ptr) };
        //@ open Atomic_share::<u32>('a, t, view);
        //@ assert [?q]lifetime_token('a);
        //@ open_frac_borrow('a, AtomicInt_content::<u32>(ptr), q);
        //@ open [?f]AtomicInt_content::<u32>(ptr)();
        //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
        unsafe { crate::atomic_intrinsics::atomic_store_Relaxed__VeriFast_wrapper::<u32, false>(ptr, value); }
        //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
        //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        unsafe {
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<u32, false>(ptr, value, Ordering::Relaxed);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_10 = atomic_load::<u32, false>(ptr, Ordering::Acquire);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_10);
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<u32, true>(ptr, value, Ordering::Release);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_11 = atomic_load::<u32, true>(ptr, Ordering::SeqCst);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_11);
            let _ = atomic_swap(ptr, value, Ordering::AcqRel);
            let _ = atomic_add::<u32, u32>(ptr, value, Ordering::Relaxed);
            let _ = atomic_sub::<u32, u32>(ptr, value, Ordering::SeqCst);
            let _ = atomic_compare_exchange(ptr, value, value, Ordering::AcqRel, Ordering::Acquire);
            let _ = atomic_compare_exchange_weak(ptr, value, value, Ordering::SeqCst, Ordering::Relaxed);
            let _ = atomic_and::<u32, u32>(ptr, value, Ordering::Relaxed);
            let _ = atomic_nand::<u32, u32>(ptr, value, Ordering::AcqRel);
            let _ = atomic_or::<u32, u32>(ptr, value, Ordering::Release);
            let _ = atomic_xor::<u32, u32>(ptr, value, Ordering::Acquire);
            let _ = atomic_umax(ptr, value, Ordering::SeqCst);
            let _ = atomic_umin(ptr, value, Ordering::Relaxed);
        }
        //@ close [f]AtomicInt_content::<u32>(ptr)();
        //@ close_frac_borrow(f, AtomicInt_content::<u32>(ptr));
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, Primitive_content::<u32>(ptr));
    //@ open Primitive_content::<u32>(ptr)();
}

unsafe fn i64_borrow_client(ptr: *mut i64, value: i64)
//@ req *ptr |-> ?initial &*& ref_origin(ptr) == ptr &*& ptr as usize % intrinsics::atomic_align_of::<i64>() == 0;
//@ ens *ptr |-> ?final_value;
//@ on_unwind_ens false;
{
    //@ let t = currentThread;
    //@ let k = begin_lifetime();
    //@ close Primitive_content::<i64>(ptr)();
    //@ borrow(k, Primitive_content::<i64>(ptr));
    //@ prepare_atomic_integer(ptr, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicI64::from_ptr/*@::<'a>@*/(ptr) };
        let second_view = unsafe { AtomicI64::from_ptr/*@::<'a>@*/(ptr) };
        //@ open Atomic_share::<i64>('a, t, view);
        //@ assert [?q]lifetime_token('a);
        //@ open_frac_borrow('a, AtomicInt_content::<i64>(ptr), q);
        //@ open [?f]AtomicInt_content::<i64>(ptr)();
        //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
        unsafe { crate::atomic_intrinsics::atomic_store_Relaxed__VeriFast_wrapper::<i64, false>(ptr, value); }
        //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
        //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        unsafe {
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<i64, false>(ptr, value, Ordering::Relaxed);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_12 = atomic_load::<i64, false>(ptr, Ordering::Acquire);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_12);
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<i64, true>(ptr, value, Ordering::Release);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_13 = atomic_load::<i64, true>(ptr, Ordering::SeqCst);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_13);
            let _ = atomic_swap(ptr, value, Ordering::AcqRel);
            let _ = atomic_add::<i64, i64>(ptr, value, Ordering::Relaxed);
            let _ = atomic_sub::<i64, i64>(ptr, value, Ordering::SeqCst);
            let _ = atomic_compare_exchange(ptr, value, value, Ordering::AcqRel, Ordering::Acquire);
            let _ = atomic_compare_exchange_weak(ptr, value, value, Ordering::SeqCst, Ordering::Relaxed);
            let _ = atomic_and::<i64, i64>(ptr, value, Ordering::Relaxed);
            let _ = atomic_nand::<i64, i64>(ptr, value, Ordering::AcqRel);
            let _ = atomic_or::<i64, i64>(ptr, value, Ordering::Release);
            let _ = atomic_xor::<i64, i64>(ptr, value, Ordering::Acquire);
            let _ = atomic_max(ptr, value, Ordering::SeqCst);
            let _ = atomic_min(ptr, value, Ordering::Relaxed);
        }
        //@ close [f]AtomicInt_content::<i64>(ptr)();
        //@ close_frac_borrow(f, AtomicInt_content::<i64>(ptr));
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, Primitive_content::<i64>(ptr));
    //@ open Primitive_content::<i64>(ptr)();
}

unsafe fn u64_borrow_client(ptr: *mut u64, value: u64)
//@ req *ptr |-> ?initial &*& ref_origin(ptr) == ptr &*& ptr as usize % intrinsics::atomic_align_of::<u64>() == 0;
//@ ens *ptr |-> ?final_value;
//@ on_unwind_ens false;
{
    //@ let t = currentThread;
    //@ let k = begin_lifetime();
    //@ close Primitive_content::<u64>(ptr)();
    //@ borrow(k, Primitive_content::<u64>(ptr));
    //@ prepare_atomic_integer(ptr, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicU64::from_ptr/*@::<'a>@*/(ptr) };
        let second_view = unsafe { AtomicU64::from_ptr/*@::<'a>@*/(ptr) };
        //@ open Atomic_share::<u64>('a, t, view);
        //@ assert [?q]lifetime_token('a);
        //@ open_frac_borrow('a, AtomicInt_content::<u64>(ptr), q);
        //@ open [?f]AtomicInt_content::<u64>(ptr)();
        //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
        unsafe { crate::atomic_intrinsics::atomic_store_Relaxed__VeriFast_wrapper::<u64, false>(ptr, value); }
        //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
        //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        unsafe {
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<u64, false>(ptr, value, Ordering::Relaxed);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_14 = atomic_load::<u64, false>(ptr, Ordering::Acquire);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_14);
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<u64, true>(ptr, value, Ordering::Release);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_15 = atomic_load::<u64, true>(ptr, Ordering::SeqCst);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_15);
            let _ = atomic_swap(ptr, value, Ordering::AcqRel);
            let _ = atomic_add::<u64, u64>(ptr, value, Ordering::Relaxed);
            let _ = atomic_sub::<u64, u64>(ptr, value, Ordering::SeqCst);
            let _ = atomic_compare_exchange(ptr, value, value, Ordering::AcqRel, Ordering::Acquire);
            let _ = atomic_compare_exchange_weak(ptr, value, value, Ordering::SeqCst, Ordering::Relaxed);
            let _ = atomic_and::<u64, u64>(ptr, value, Ordering::Relaxed);
            let _ = atomic_nand::<u64, u64>(ptr, value, Ordering::AcqRel);
            let _ = atomic_or::<u64, u64>(ptr, value, Ordering::Release);
            let _ = atomic_xor::<u64, u64>(ptr, value, Ordering::Acquire);
            let _ = atomic_umax(ptr, value, Ordering::SeqCst);
            let _ = atomic_umin(ptr, value, Ordering::Relaxed);
        }
        //@ close [f]AtomicInt_content::<u64>(ptr)();
        //@ close_frac_borrow(f, AtomicInt_content::<u64>(ptr));
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, Primitive_content::<u64>(ptr));
    //@ open Primitive_content::<u64>(ptr)();
}

unsafe fn i128_borrow_client(ptr: *mut i128, value: i128)
//@ req *ptr |-> ?initial &*& ref_origin(ptr) == ptr &*& ptr as usize % intrinsics::atomic_align_of::<i128>() == 0;
//@ ens *ptr |-> ?final_value;
//@ on_unwind_ens false;
{
    //@ let t = currentThread;
    //@ let k = begin_lifetime();
    //@ close Primitive_content::<i128>(ptr)();
    //@ borrow(k, Primitive_content::<i128>(ptr));
    //@ prepare_atomic_integer(ptr, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicI128::from_ptr/*@::<'a>@*/(ptr) };
        let second_view = unsafe { AtomicI128::from_ptr/*@::<'a>@*/(ptr) };
        //@ open Atomic_share::<i128>('a, t, view);
        //@ assert [?q]lifetime_token('a);
        //@ open_frac_borrow('a, AtomicInt_content::<i128>(ptr), q);
        //@ open [?f]AtomicInt_content::<i128>(ptr)();
        //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
        unsafe { crate::atomic_intrinsics::atomic_store_Relaxed__VeriFast_wrapper::<i128, false>(ptr, value); }
        //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
        //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        unsafe {
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<i128, false>(ptr, value, Ordering::Relaxed);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_16 = atomic_load::<i128, false>(ptr, Ordering::Acquire);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_16);
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<i128, true>(ptr, value, Ordering::Release);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_17 = atomic_load::<i128, true>(ptr, Ordering::SeqCst);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_17);
            let _ = atomic_swap(ptr, value, Ordering::AcqRel);
            let _ = atomic_add::<i128, i128>(ptr, value, Ordering::Relaxed);
            let _ = atomic_sub::<i128, i128>(ptr, value, Ordering::SeqCst);
            let _ = atomic_compare_exchange(ptr, value, value, Ordering::AcqRel, Ordering::Acquire);
            let _ = atomic_compare_exchange_weak(ptr, value, value, Ordering::SeqCst, Ordering::Relaxed);
            let _ = atomic_and::<i128, i128>(ptr, value, Ordering::Relaxed);
            let _ = atomic_nand::<i128, i128>(ptr, value, Ordering::AcqRel);
            let _ = atomic_or::<i128, i128>(ptr, value, Ordering::Release);
            let _ = atomic_xor::<i128, i128>(ptr, value, Ordering::Acquire);
            let _ = atomic_max(ptr, value, Ordering::SeqCst);
            let _ = atomic_min(ptr, value, Ordering::Relaxed);
        }
        //@ close [f]AtomicInt_content::<i128>(ptr)();
        //@ close_frac_borrow(f, AtomicInt_content::<i128>(ptr));
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, Primitive_content::<i128>(ptr));
    //@ open Primitive_content::<i128>(ptr)();
}

unsafe fn u128_borrow_client(ptr: *mut u128, value: u128)
//@ req *ptr |-> ?initial &*& ref_origin(ptr) == ptr &*& ptr as usize % intrinsics::atomic_align_of::<u128>() == 0;
//@ ens *ptr |-> ?final_value;
//@ on_unwind_ens false;
{
    //@ let t = currentThread;
    //@ let k = begin_lifetime();
    //@ close Primitive_content::<u128>(ptr)();
    //@ borrow(k, Primitive_content::<u128>(ptr));
    //@ prepare_atomic_integer(ptr, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicU128::from_ptr/*@::<'a>@*/(ptr) };
        let second_view = unsafe { AtomicU128::from_ptr/*@::<'a>@*/(ptr) };
        //@ open Atomic_share::<u128>('a, t, view);
        //@ assert [?q]lifetime_token('a);
        //@ open_frac_borrow('a, AtomicInt_content::<u128>(ptr), q);
        //@ open [?f]AtomicInt_content::<u128>(ptr)();
        //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
        unsafe { crate::atomic_intrinsics::atomic_store_Relaxed__VeriFast_wrapper::<u128, false>(ptr, value); }
        //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
        //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        unsafe {
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<u128, false>(ptr, value, Ordering::Relaxed);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_18 = atomic_load::<u128, false>(ptr, Ordering::Acquire);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_18);
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<u128, true>(ptr, value, Ordering::Release);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_19 = atomic_load::<u128, true>(ptr, Ordering::SeqCst);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_19);
            let _ = atomic_swap(ptr, value, Ordering::AcqRel);
            let _ = atomic_add::<u128, u128>(ptr, value, Ordering::Relaxed);
            let _ = atomic_sub::<u128, u128>(ptr, value, Ordering::SeqCst);
            let _ = atomic_compare_exchange(ptr, value, value, Ordering::AcqRel, Ordering::Acquire);
            let _ = atomic_compare_exchange_weak(ptr, value, value, Ordering::SeqCst, Ordering::Relaxed);
            let _ = atomic_and::<u128, u128>(ptr, value, Ordering::Relaxed);
            let _ = atomic_nand::<u128, u128>(ptr, value, Ordering::AcqRel);
            let _ = atomic_or::<u128, u128>(ptr, value, Ordering::Release);
            let _ = atomic_xor::<u128, u128>(ptr, value, Ordering::Acquire);
            let _ = atomic_umax(ptr, value, Ordering::SeqCst);
            let _ = atomic_umin(ptr, value, Ordering::Relaxed);
        }
        //@ close [f]AtomicInt_content::<u128>(ptr)();
        //@ close_frac_borrow(f, AtomicInt_content::<u128>(ptr));
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, Primitive_content::<u128>(ptr));
    //@ open Primitive_content::<u128>(ptr)();
}

unsafe fn isize_borrow_client(ptr: *mut isize, value: isize)
//@ req *ptr |-> ?initial &*& ref_origin(ptr) == ptr &*& ptr as usize % intrinsics::atomic_align_of::<isize>() == 0;
//@ ens *ptr |-> ?final_value;
//@ on_unwind_ens false;
{
    //@ let t = currentThread;
    //@ let k = begin_lifetime();
    //@ close Primitive_content::<isize>(ptr)();
    //@ borrow(k, Primitive_content::<isize>(ptr));
    //@ prepare_atomic_integer(ptr, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicIsize::from_ptr/*@::<'a>@*/(ptr) };
        let second_view = unsafe { AtomicIsize::from_ptr/*@::<'a>@*/(ptr) };
        //@ open Atomic_share::<isize>('a, t, view);
        //@ assert [?q]lifetime_token('a);
        //@ open_frac_borrow('a, AtomicInt_content::<isize>(ptr), q);
        //@ open [?f]AtomicInt_content::<isize>(ptr)();
        //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
        unsafe { crate::atomic_intrinsics::atomic_store_Relaxed__VeriFast_wrapper::<isize, false>(ptr, value); }
        //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
        //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        unsafe {
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<isize, false>(ptr, value, Ordering::Relaxed);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_20 = atomic_load::<isize, false>(ptr, Ordering::Acquire);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_20);
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<isize, true>(ptr, value, Ordering::Release);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_21 = atomic_load::<isize, true>(ptr, Ordering::SeqCst);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_21);
            let _ = atomic_swap(ptr, value, Ordering::AcqRel);
            let _ = atomic_add::<isize, isize>(ptr, value, Ordering::Relaxed);
            let _ = atomic_sub::<isize, isize>(ptr, value, Ordering::SeqCst);
            let _ = atomic_compare_exchange(ptr, value, value, Ordering::AcqRel, Ordering::Acquire);
            let _ = atomic_compare_exchange_weak(ptr, value, value, Ordering::SeqCst, Ordering::Relaxed);
            let _ = atomic_and::<isize, isize>(ptr, value, Ordering::Relaxed);
            let _ = atomic_nand::<isize, isize>(ptr, value, Ordering::AcqRel);
            let _ = atomic_or::<isize, isize>(ptr, value, Ordering::Release);
            let _ = atomic_xor::<isize, isize>(ptr, value, Ordering::Acquire);
            let _ = atomic_max(ptr, value, Ordering::SeqCst);
            let _ = atomic_min(ptr, value, Ordering::Relaxed);
        }
        //@ close [f]AtomicInt_content::<isize>(ptr)();
        //@ close_frac_borrow(f, AtomicInt_content::<isize>(ptr));
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, Primitive_content::<isize>(ptr));
    //@ open Primitive_content::<isize>(ptr)();
}

unsafe fn usize_borrow_client(ptr: *mut usize, value: usize)
//@ req *ptr |-> ?initial &*& ref_origin(ptr) == ptr &*& ptr as usize % intrinsics::atomic_align_of::<usize>() == 0;
//@ ens *ptr |-> ?final_value;
//@ on_unwind_ens false;
{
    //@ let t = currentThread;
    //@ let k = begin_lifetime();
    //@ close Primitive_content::<usize>(ptr)();
    //@ borrow(k, Primitive_content::<usize>(ptr));
    //@ prepare_atomic_integer(ptr, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicUsize::from_ptr/*@::<'a>@*/(ptr) };
        let second_view = unsafe { AtomicUsize::from_ptr/*@::<'a>@*/(ptr) };
        //@ open Atomic_share::<usize>('a, t, view);
        //@ assert [?q]lifetime_token('a);
        //@ open_frac_borrow('a, AtomicInt_content::<usize>(ptr), q);
        //@ open [?f]AtomicInt_content::<usize>(ptr)();
        //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
        unsafe { crate::atomic_intrinsics::atomic_store_Relaxed__VeriFast_wrapper::<usize, false>(ptr, value); }
        //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
        //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        unsafe {
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<usize, false>(ptr, value, Ordering::Relaxed);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_22 = atomic_load::<usize, false>(ptr, Ordering::Acquire);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_22);
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<usize, true>(ptr, value, Ordering::Release);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_23 = atomic_load::<usize, true>(ptr, Ordering::SeqCst);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_23);
            let _ = atomic_swap(ptr, value, Ordering::AcqRel);
            let _ = atomic_add::<usize, usize>(ptr, value, Ordering::Relaxed);
            let _ = atomic_sub::<usize, usize>(ptr, value, Ordering::SeqCst);
            let _ = atomic_compare_exchange(ptr, value, value, Ordering::AcqRel, Ordering::Acquire);
            let _ = atomic_compare_exchange_weak(ptr, value, value, Ordering::SeqCst, Ordering::Relaxed);
            let _ = atomic_and::<usize, usize>(ptr, value, Ordering::Relaxed);
            let _ = atomic_nand::<usize, usize>(ptr, value, Ordering::AcqRel);
            let _ = atomic_or::<usize, usize>(ptr, value, Ordering::Release);
            let _ = atomic_xor::<usize, usize>(ptr, value, Ordering::Acquire);
            let _ = atomic_umax(ptr, value, Ordering::SeqCst);
            let _ = atomic_umin(ptr, value, Ordering::Relaxed);
        }
        //@ close [f]AtomicInt_content::<usize>(ptr)();
        //@ close_frac_borrow(f, AtomicInt_content::<usize>(ptr));
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, Primitive_content::<usize>(ptr));
    //@ open Primitive_content::<usize>(ptr)();
}

unsafe fn pointer_borrow_client<T>(ptr: *mut *mut T, value: *mut T)
//@ req *ptr |-> ?initial &*& ref_origin(ptr) == ptr &*& ptr as usize % intrinsics::atomic_align_of::<*T>() == 0;
//@ ens *ptr |-> ?final_value;
//@ on_unwind_ens false;
{
    //@ atomic_intrinsics::atomic_thin_pointer_type_fact::<T>();
    //@ let t = currentThread;
    //@ let k = begin_lifetime();
    //@ close Primitive_content::<*T>(ptr)();
    //@ borrow(k, Primitive_content::<*T>(ptr));
    //@ prepare_atomic_integer(ptr, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicPtr::<T>::from_ptr/*@::<T, 'a>@*/(ptr) };
        let second_view = unsafe { AtomicPtr::<T>::from_ptr/*@::<T, 'a>@*/(ptr) };
        //@ open Atomic_share::<*T>('a, t, view);
        //@ assert [?q]lifetime_token('a);
        //@ open_frac_borrow('a, AtomicInt_content::<*T>(ptr), q);
        //@ open [?f]AtomicInt_content::<*T>(ptr)();
        //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
        unsafe { crate::atomic_intrinsics::atomic_store_Relaxed__VeriFast_wrapper::<*mut T, false>(ptr, value); }
        //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
        //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
        unsafe {
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<*mut T, false>(ptr, value, Ordering::Relaxed);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_24 = atomic_load::<*mut T, false>(ptr, Ordering::Acquire);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_24);
            //@ close atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::store_access(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
            atomic_store::<*mut T, true>(ptr, value, Ordering::Release);
            //@ open atomic_intrinsics::store_outcome(ptr, false, true, f, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
            //@ open atomic_intrinsics::store_permission(ptr, true, f, atomic_intrinsics::any_atomic_value, none);
            //@ close atomic_intrinsics::load_access(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
            let loaded_25 = atomic_load::<*mut T, true>(ptr, Ordering::SeqCst);
            //@ open atomic_intrinsics::load_outcome(ptr, false, f, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), loaded_25);
            let _ = atomic_swap(ptr, value, Ordering::AcqRel);
            let _ = atomic_add::<*mut T, usize>(ptr, 1usize, Ordering::Relaxed);
            let _ = atomic_sub::<*mut T, usize>(ptr, 1usize, Ordering::SeqCst);
            let _ = atomic_compare_exchange(ptr, value, value, Ordering::AcqRel, Ordering::Acquire);
            let _ = atomic_compare_exchange_weak(ptr, value, value, Ordering::SeqCst, Ordering::Relaxed);
            let _ = atomic_and::<*mut T, usize>(ptr, 1usize, Ordering::Relaxed);
            let _ = atomic_nand::<*mut T, usize>(ptr, 1usize, Ordering::AcqRel);
            let _ = atomic_or::<*mut T, usize>(ptr, 1usize, Ordering::Release);
            let _ = atomic_xor::<*mut T, usize>(ptr, 1usize, Ordering::Acquire);
        }
        //@ close [f]AtomicInt_content::<*T>(ptr)();
        //@ close_frac_borrow(f, AtomicInt_content::<*T>(ptr));
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, Primitive_content::<*T>(ptr));
    //@ open Primitive_content::<*T>(ptr)();
}


unsafe fn initialize_storage_0(ptr: *mut i8, value: i8)
//@ req points_to_(ptr, none) &*& ptr as usize % intrinsics::atomic_align_of::<i8>() == 0;
//@ ens *ptr |-> value;
//@ on_unwind_ens false;
{
    //@ close atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, none);
    //@ close atomic_intrinsics::store_access(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
    unsafe { atomic_store::<i8, true>(ptr, value, Ordering::SeqCst); }
    //@ open atomic_intrinsics::store_outcome(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
    //@ open atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, some(value));
}

unsafe fn initialize_storage_1(ptr: *mut u8, value: u8)
//@ req points_to_(ptr, none) &*& ptr as usize % intrinsics::atomic_align_of::<u8>() == 0;
//@ ens *ptr |-> value;
//@ on_unwind_ens false;
{
    //@ close atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, none);
    //@ close atomic_intrinsics::store_access(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
    unsafe { atomic_store::<u8, true>(ptr, value, Ordering::SeqCst); }
    //@ open atomic_intrinsics::store_outcome(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
    //@ open atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, some(value));
}

unsafe fn initialize_storage_2(ptr: *mut i16, value: i16)
//@ req points_to_(ptr, none) &*& ptr as usize % intrinsics::atomic_align_of::<i16>() == 0;
//@ ens *ptr |-> value;
//@ on_unwind_ens false;
{
    //@ close atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, none);
    //@ close atomic_intrinsics::store_access(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
    unsafe { atomic_store::<i16, true>(ptr, value, Ordering::SeqCst); }
    //@ open atomic_intrinsics::store_outcome(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
    //@ open atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, some(value));
}

unsafe fn initialize_storage_3(ptr: *mut u16, value: u16)
//@ req points_to_(ptr, none) &*& ptr as usize % intrinsics::atomic_align_of::<u16>() == 0;
//@ ens *ptr |-> value;
//@ on_unwind_ens false;
{
    //@ close atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, none);
    //@ close atomic_intrinsics::store_access(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
    unsafe { atomic_store::<u16, true>(ptr, value, Ordering::SeqCst); }
    //@ open atomic_intrinsics::store_outcome(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
    //@ open atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, some(value));
}

unsafe fn initialize_storage_4(ptr: *mut i32, value: i32)
//@ req points_to_(ptr, none) &*& ptr as usize % intrinsics::atomic_align_of::<i32>() == 0;
//@ ens *ptr |-> value;
//@ on_unwind_ens false;
{
    //@ close atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, none);
    //@ close atomic_intrinsics::store_access(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
    unsafe { atomic_store::<i32, true>(ptr, value, Ordering::SeqCst); }
    //@ open atomic_intrinsics::store_outcome(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
    //@ open atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, some(value));
}

unsafe fn initialize_storage_5(ptr: *mut u32, value: u32)
//@ req points_to_(ptr, none) &*& ptr as usize % intrinsics::atomic_align_of::<u32>() == 0;
//@ ens *ptr |-> value;
//@ on_unwind_ens false;
{
    //@ close atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, none);
    //@ close atomic_intrinsics::store_access(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
    unsafe { atomic_store::<u32, true>(ptr, value, Ordering::SeqCst); }
    //@ open atomic_intrinsics::store_outcome(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
    //@ open atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, some(value));
}

unsafe fn initialize_storage_6(ptr: *mut i64, value: i64)
//@ req points_to_(ptr, none) &*& ptr as usize % intrinsics::atomic_align_of::<i64>() == 0;
//@ ens *ptr |-> value;
//@ on_unwind_ens false;
{
    //@ close atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, none);
    //@ close atomic_intrinsics::store_access(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
    unsafe { atomic_store::<i64, true>(ptr, value, Ordering::SeqCst); }
    //@ open atomic_intrinsics::store_outcome(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
    //@ open atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, some(value));
}

unsafe fn initialize_storage_7(ptr: *mut u64, value: u64)
//@ req points_to_(ptr, none) &*& ptr as usize % intrinsics::atomic_align_of::<u64>() == 0;
//@ ens *ptr |-> value;
//@ on_unwind_ens false;
{
    //@ close atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, none);
    //@ close atomic_intrinsics::store_access(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
    unsafe { atomic_store::<u64, true>(ptr, value, Ordering::SeqCst); }
    //@ open atomic_intrinsics::store_outcome(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
    //@ open atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, some(value));
}

unsafe fn initialize_storage_8(ptr: *mut i128, value: i128)
//@ req points_to_(ptr, none) &*& ptr as usize % intrinsics::atomic_align_of::<i128>() == 0;
//@ ens *ptr |-> value;
//@ on_unwind_ens false;
{
    //@ close atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, none);
    //@ close atomic_intrinsics::store_access(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
    unsafe { atomic_store::<i128, true>(ptr, value, Ordering::SeqCst); }
    //@ open atomic_intrinsics::store_outcome(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
    //@ open atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, some(value));
}

unsafe fn initialize_storage_9(ptr: *mut u128, value: u128)
//@ req points_to_(ptr, none) &*& ptr as usize % intrinsics::atomic_align_of::<u128>() == 0;
//@ ens *ptr |-> value;
//@ on_unwind_ens false;
{
    //@ close atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, none);
    //@ close atomic_intrinsics::store_access(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
    unsafe { atomic_store::<u128, true>(ptr, value, Ordering::SeqCst); }
    //@ open atomic_intrinsics::store_outcome(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
    //@ open atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, some(value));
}

unsafe fn initialize_storage_10(ptr: *mut isize, value: isize)
//@ req points_to_(ptr, none) &*& ptr as usize % intrinsics::atomic_align_of::<isize>() == 0;
//@ ens *ptr |-> value;
//@ on_unwind_ens false;
{
    //@ close atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, none);
    //@ close atomic_intrinsics::store_access(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
    unsafe { atomic_store::<isize, true>(ptr, value, Ordering::SeqCst); }
    //@ open atomic_intrinsics::store_outcome(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
    //@ open atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, some(value));
}

unsafe fn initialize_storage_11(ptr: *mut usize, value: usize)
//@ req points_to_(ptr, none) &*& ptr as usize % intrinsics::atomic_align_of::<usize>() == 0;
//@ ens *ptr |-> value;
//@ on_unwind_ens false;
{
    //@ close atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, none);
    //@ close atomic_intrinsics::store_access(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
    unsafe { atomic_store::<usize, true>(ptr, value, Ordering::SeqCst); }
    //@ open atomic_intrinsics::store_outcome(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
    //@ open atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, some(value));
}

unsafe fn initialize_storage_12<T>(ptr: *mut *mut T, value: *mut T)
//@ req points_to_(ptr, none) &*& ptr as usize % intrinsics::atomic_align_of::<*T>() == 0;
//@ ens *ptr |-> value;
//@ on_unwind_ens false;
{
    //@ atomic_intrinsics::atomic_thin_pointer_type_fact::<T>();
    //@ close atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, none);
    //@ close atomic_intrinsics::store_access(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
    unsafe { atomic_store::<*mut T, true>(ptr, value, Ordering::SeqCst); }
    //@ open atomic_intrinsics::store_outcome(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
    //@ open atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, some(value));
}

// Conditional device callers. Their preconditions come from a device model,
// not from ordinary Rust storage or an unchecked assumption in these bodies.
unsafe fn mmio_read_client<T: Copy>(ptr: *const T) -> T
//@ req atomic_intrinsics::atomic_scalar_type(typeid(T)) == true &*& atomic_intrinsics::mmio_read_step::<T>(ptr as usize, ?inv_, ?after) &*& ptr as usize % intrinsics::atomic_align_of::<T>() == 0;
//@ ens inv_(result) == true &*& after(result);
//@ on_unwind_ens false;
{
    //@ close atomic_intrinsics::load_access(ptr, true, 1, inv_, after);
    let value = unsafe { atomic_load::<T, true>(ptr, Ordering::Acquire) };
    //@ open atomic_intrinsics::load_outcome(ptr, true, 1, inv_, after, value);
    value
}
unsafe fn mmio_write_client<T: Copy>(ptr: *mut T, value: T)
//@ req atomic_intrinsics::atomic_scalar_type(typeid(T)) == true &*& atomic_intrinsics::mmio_write_step::<T>(ptr as usize, ?inv_, ?after) &*& inv_(value) == true &*& ptr as usize % intrinsics::atomic_align_of::<T>() == 0;
//@ ens after(value);
//@ on_unwind_ens false;
{
    //@ close atomic_intrinsics::store_access(ptr, true, false, 1, inv_, none, after);
    unsafe { atomic_store::<T, true>(ptr, value, Ordering::Release); }
    //@ open atomic_intrinsics::store_outcome(ptr, true, false, 1, inv_, none, after, value);
}

/*@
pred_ctor after_mmio_read(address: usize)(observed: u8) =
    atomic_intrinsics::mmio_write_step::<u8>(address, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
@*/
unsafe fn mmio_protocol_client(device: *mut u8, ordinary: *mut u8)
//@ req atomic_intrinsics::mmio_read_step::<u8>(device as usize, atomic_intrinsics::any_atomic_value, after_mmio_read(device as usize)) &*& device as usize % intrinsics::atomic_align_of::<u8>() == 0 &*& *ordinary |-> ?untouched;
//@ ens *ordinary |-> untouched;
//@ on_unwind_ens false;
{
    //@ close atomic_intrinsics::load_access(device, true, 1, atomic_intrinsics::any_atomic_value, after_mmio_read(device as usize));
    let value = unsafe { atomic_load::<u8, true>(device, Ordering::Acquire) };
    //@ open atomic_intrinsics::load_outcome(device, true, 1, atomic_intrinsics::any_atomic_value, after_mmio_read(device as usize), value);
    //@ open after_mmio_read(device as usize)(value);
    //@ close atomic_intrinsics::store_access(device, true, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
    unsafe { atomic_store::<u8, true>(device, value, Ordering::Release); }
    //@ open atomic_intrinsics::store_outcome(device, true, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post(), value);
    //@ open atomic_intrinsics::no_io_post::<u8>()(value);
}
