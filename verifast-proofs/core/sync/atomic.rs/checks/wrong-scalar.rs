unsafe fn rejected_type_client(ptr: *mut bool)
//@ req intrinsics::atomic_points_to(ptr, 1, atomic_intrinsics::any_atomic_value);
//@ ens intrinsics::atomic_points_to(ptr, 1, atomic_intrinsics::any_atomic_value);
//@ on_unwind_ens intrinsics::atomic_points_to(ptr, 1, atomic_intrinsics::any_atomic_value);
{ unsafe { let _ = atomic_load::<bool, false>(ptr, Ordering::Relaxed); } }
