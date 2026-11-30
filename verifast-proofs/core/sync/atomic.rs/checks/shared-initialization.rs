unsafe fn invalid_shared_initialization(ptr: *mut u8)
//@ req [1/2]points_to_(ptr, none) &*& ptr as usize % intrinsics::atomic_align_of::<u8>() == 0;
//@ ens true;
{
    //@ close atomic_intrinsics::store_permission(ptr, false, 1, atomic_intrinsics::any_atomic_value, none);
    //@ close atomic_intrinsics::store_access(ptr, false, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
    unsafe { atomic_store::<u8, true>(ptr, 0, Ordering::Relaxed); }
}
