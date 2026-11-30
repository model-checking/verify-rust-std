unsafe fn rejected_type_client(ptr: *mut u8)
//@ req intrinsics::atomic_points_to(ptr, 1, atomic_intrinsics::any_atomic_value);
//@ ens intrinsics::atomic_points_to(ptr, 1, atomic_intrinsics::any_atomic_value);
//@ on_unwind_ens intrinsics::atomic_points_to(ptr, 1, atomic_intrinsics::any_atomic_value);
{ unsafe { let _ = atomic_max::<u8>(ptr, 1u8, Ordering::Relaxed); } }
