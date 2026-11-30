unsafe fn invalid_mmio_nonvolatile_read(ptr: *const u8)
//@ req atomic_intrinsics::mmio_read_step::<u8>(ptr as usize, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post()) &*& ptr as usize % intrinsics::atomic_align_of::<u8>() == 0;
//@ ens true;
{
    //@ close atomic_intrinsics::load_access(ptr, true, 1, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
    let _ = unsafe { atomic_load::<u8, false>(ptr, Ordering::Relaxed) };
}
