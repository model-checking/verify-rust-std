unsafe fn invalid_mmio_nonvolatile_write(ptr: *mut u8)
//@ req atomic_intrinsics::mmio_write_step::<u8>(ptr as usize, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post()) &*& ptr as usize % intrinsics::atomic_align_of::<u8>() == 0;
//@ ens true;
{
    //@ close atomic_intrinsics::store_access(ptr, true, false, 1, atomic_intrinsics::any_atomic_value, none, atomic_intrinsics::no_io_post());
    unsafe { atomic_store::<u8, false>(ptr, 0, Ordering::Relaxed); }
}
