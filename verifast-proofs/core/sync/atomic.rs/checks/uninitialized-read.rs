unsafe fn invalid_uninitialized_read(ptr: *mut u8)
//@ req points_to_(ptr, none);
//@ ens true;
{
    //@ close atomic_intrinsics::load_access(ptr, false, 1, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
    let _ = unsafe { atomic_load::<u8, false>(ptr, Ordering::Relaxed) };
}
