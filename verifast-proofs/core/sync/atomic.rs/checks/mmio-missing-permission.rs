unsafe fn invalid_mmio_permission(ptr: *mut u8)
//@ req *ptr |-> ?value &*& ptr as usize % intrinsics::atomic_align_of::<u8>() == 0;
//@ ens true;
{
    //@ close atomic_intrinsics::load_access(ptr, true, 1, atomic_intrinsics::any_atomic_value, atomic_intrinsics::no_io_post());
    let _ = unsafe { atomic_load::<u8, true>(ptr, Ordering::Relaxed) };
}
