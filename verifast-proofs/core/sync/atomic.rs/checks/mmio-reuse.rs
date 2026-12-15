unsafe fn invalid_mmio_reuse(ptr: *const u8)
//@ req atomic_intrinsics::mmio_read_step::<u8>(ptr as usize, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post()) &*& ptr as usize % intrinsics::atomic_align_of::<u8>() == 0;
//@ ens true;
{
    //@ close atomic_intrinsics::load_access(ptr, true, 1, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
    let value = unsafe { atomic_load::<u8, true>(ptr, Ordering::Relaxed) };
    //@ open atomic_intrinsics::load_outcome(ptr, true, 1, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post(), value);
    //@ open atomic_intrinsics::no_io_post::<u8>()(value);
    //@ close atomic_intrinsics::load_access(ptr, true, 1, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
    let _ = unsafe { atomic_load::<u8, true>(ptr, Ordering::Relaxed) };
}
