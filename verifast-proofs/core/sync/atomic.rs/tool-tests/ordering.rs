#![allow(dead_code, incomplete_features, internal_features)]
#![feature(adt_const_params, core_intrinsics, intrinsics, rustc_attrs)]

mod intrinsics {
    use core::intrinsics::AtomicOrdering;

    #[rustc_intrinsic]
    #[rustc_nounwind]
    pub const unsafe fn atomic_store<T: Copy, const ORD: AtomicOrdering, const VOLATILE: bool>(
        dst: *mut T,
        val: T,
    )
    //@ req typeid(T) == typeid(u32) &*& int_of_const(typeid(ORD)) == 0 &*& int_of_const(typeid(VOLATILE)) == 0 &*& [?f]std::intrinsics::atomic_points_to::<T>(dst, 1, ?inv_) &*& inv_(val) == true;
    //@ ens [f]std::intrinsics::atomic_points_to::<T>(dst, 1, inv_);
    //@ on_unwind_ens false;
    ;
}

pub unsafe fn store_relaxed(p: *mut u32, val: u32)
//@ req [?f]std::intrinsics::atomic_points_to::<u32>(p, 1, ?inv_) &*& inv_(val) == true;
//@ ens [f]std::intrinsics::atomic_points_to::<u32>(p, 1, inv_);
//@ on_unwind_ens false;
{
    unsafe { crate::intrinsics::atomic_store::<u32, { core::intrinsics::AtomicOrdering::Relaxed }, false>(p, val) }
}
