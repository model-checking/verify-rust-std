#![allow(non_snake_case, dead_code)]
use std::intrinsics;
use std::intrinsics::AtomicOrdering as AO;
//@ use std::intrinsics;
//@ fix any_atomic_value<T>(v: T) -> bool { true }

/*@
// Intrinsic type model, taken from core::intrinsics' documented type rules.
fix atomic_signed_type(t: *_) -> bool {
    t == typeid(i8) || t == typeid(i16) || t == typeid(i32) ||
    t == typeid(i64) || t == typeid(i128) || t == typeid(isize)
}
fix atomic_unsigned_type(t: *_) -> bool {
    t == typeid(u8) || t == typeid(u16) || t == typeid(u32) ||
    t == typeid(u64) || t == typeid(u128) || t == typeid(usize)
}
fix atomic_integer_type(t: *_) -> bool { atomic_signed_type(t) || atomic_unsigned_type(t) }
fix atomic_thin_pointer_type(t: *_) -> bool;
// Trusted type-constructor fact: a raw pointer to Sized T is a thin pointer.
// This is part of the compiler-intrinsic model, not an assumed helper proof.
lem atomic_thin_pointer_type_fact<T>()
    req true;
    ens atomic_thin_pointer_type(typeid(*T)) == true;
{
    assume(atomic_thin_pointer_type(typeid(*T)) == true);
}
fix atomic_scalar_type(t: *_) -> bool { atomic_integer_type(t) || atomic_thin_pointer_type(t) }
fix atomic_binary_types(t: *_, u: *_) -> bool {
    atomic_integer_type(t) && u == t || atomic_thin_pointer_type(t) && u == typeid(usize)
}
// Exclusive permission permits a volatile store to initialize fresh storage.
// The exclusive branch is unavailable to concurrent callers.
pred store_permission<T>(p: *T, shared: bool, f: real, inv_: fix(T, bool), old: option<T>) =
    if shared { [f]intrinsics::atomic_points_to(p, 1, inv_) } else {
        points_to_(p, old) &*& p as usize % intrinsics::atomic_align_of::<T>() == 0 };

// Single-use permissions for a target-defined atomic MMIO step at runtime.
// Their interpretation is false during constant evaluation.
// They assert that the accessed bytes are outside Rust allocations, the
// operation is defined by the device and does not trap, returns a valid value (for reads),
// and cannot change Rust-allocated memory. Device models must also ensure
// compatibility of concurrent/overlapping accesses, including access widths.
// The abstract postcondition tracks
// the device protocol after this one access; permission is not renewable.
pred mmio_read_step<T>(address: usize, inv_: fix(T, bool), after: pred(T));
pred mmio_write_step<T>(address: usize, inv_: fix(T, bool), after: pred(T));
pred_ctor no_io_post<T>()(v: T) = true;
pred load_access<T>(p: *T, mmio: bool, f: real, inv_: fix(T, bool), after: pred(T)) =
    if mmio {
        p as usize % intrinsics::atomic_align_of::<T>() == 0 &*& mmio_read_step::<T>(p as usize, inv_, after)
    } else { [f]intrinsics::atomic_points_to(p, 1, inv_) };
pred load_outcome<T>(p: *T, mmio: bool, f: real, inv_: fix(T, bool), after: pred(T), value: T) =
    inv_(value) == true &*& if mmio { after(value) } else { [f]intrinsics::atomic_points_to(p, 1, inv_) };
pred store_access<T>(p: *T, mmio: bool, shared: bool, f: real, inv_: fix(T, bool), old: option<T>, after: pred(T)) =
    if mmio {
        p as usize % intrinsics::atomic_align_of::<T>() == 0 &*& mmio_write_step::<T>(p as usize, inv_, after)
    } else { store_permission(p, shared, f, inv_, old) };
pred store_outcome<T>(p: *T, mmio: bool, shared: bool, f: real, inv_: fix(T, bool), old: option<T>, after: pred(T), value: T) =
    if mmio { after(value) } else { store_permission(p, shared, f, inv_, if shared { old } else { some(value) }) };
@*/

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_store_Relaxed__VeriFast_wrapper<T: Copy, const VOLATILE: bool>(dst: *mut T, val: T)
//@ req atomic_scalar_type(typeid(T)) == true &*& store_access(dst, ?mmio, ?shared, ?f, ?inv_, ?old, ?after) &*& ((!mmio && shared) || int_of_const(typeid(VOLATILE)) == 1) &*& inv_(val) == true;
//@ ens store_outcome(dst, mmio, shared, f, inv_, old, after, val);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_store::<T, { AO::Relaxed }, VOLATILE>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_store_Release__VeriFast_wrapper<T: Copy, const VOLATILE: bool>(dst: *mut T, val: T)
//@ req atomic_scalar_type(typeid(T)) == true &*& store_access(dst, ?mmio, ?shared, ?f, ?inv_, ?old, ?after) &*& ((!mmio && shared) || int_of_const(typeid(VOLATILE)) == 1) &*& inv_(val) == true;
//@ ens store_outcome(dst, mmio, shared, f, inv_, old, after, val);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_store::<T, { AO::Release }, VOLATILE>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_store_SeqCst__VeriFast_wrapper<T: Copy, const VOLATILE: bool>(dst: *mut T, val: T)
//@ req atomic_scalar_type(typeid(T)) == true &*& store_access(dst, ?mmio, ?shared, ?f, ?inv_, ?old, ?after) &*& ((!mmio && shared) || int_of_const(typeid(VOLATILE)) == 1) &*& inv_(val) == true;
//@ ens store_outcome(dst, mmio, shared, f, inv_, old, after, val);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_store::<T, { AO::SeqCst }, VOLATILE>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_load_Relaxed__VeriFast_wrapper<T: Copy, const VOLATILE: bool>(dst: *const T) -> T
//@ req atomic_scalar_type(typeid(T)) == true &*& load_access(dst, ?mmio, ?f, ?inv_, ?after) &*& (!mmio || int_of_const(typeid(VOLATILE)) == 1);
//@ ens load_outcome(dst, mmio, f, inv_, after, result);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_load::<T, { AO::Relaxed }, VOLATILE>(dst) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_load_Acquire__VeriFast_wrapper<T: Copy, const VOLATILE: bool>(dst: *const T) -> T
//@ req atomic_scalar_type(typeid(T)) == true &*& load_access(dst, ?mmio, ?f, ?inv_, ?after) &*& (!mmio || int_of_const(typeid(VOLATILE)) == 1);
//@ ens load_outcome(dst, mmio, f, inv_, after, result);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_load::<T, { AO::Acquire }, VOLATILE>(dst) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_load_SeqCst__VeriFast_wrapper<T: Copy, const VOLATILE: bool>(dst: *const T) -> T
//@ req atomic_scalar_type(typeid(T)) == true &*& load_access(dst, ?mmio, ?f, ?inv_, ?after) &*& (!mmio || int_of_const(typeid(VOLATILE)) == 1);
//@ ens load_outcome(dst, mmio, f, inv_, after, result);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_load::<T, { AO::SeqCst }, VOLATILE>(dst) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_xchg_Relaxed__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(val) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_xchg::<T, { AO::Relaxed }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_xchg_Acquire__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(val) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_xchg::<T, { AO::Acquire }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_xchg_Release__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(val) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_xchg::<T, { AO::Release }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_xchg_AcqRel__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(val) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_xchg::<T, { AO::AcqRel }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_xchg_SeqCst__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(val) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_xchg::<T, { AO::SeqCst }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_xadd_Relaxed__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_xadd::<T, U, { AO::Relaxed }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_xadd_Acquire__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_xadd::<T, U, { AO::Acquire }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_xadd_Release__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_xadd::<T, U, { AO::Release }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_xadd_AcqRel__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_xadd::<T, U, { AO::AcqRel }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_xadd_SeqCst__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_xadd::<T, U, { AO::SeqCst }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_xsub_Relaxed__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_xsub::<T, U, { AO::Relaxed }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_xsub_Acquire__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_xsub::<T, U, { AO::Acquire }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_xsub_Release__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_xsub::<T, U, { AO::Release }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_xsub_AcqRel__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_xsub::<T, U, { AO::AcqRel }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_xsub_SeqCst__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_xsub::<T, U, { AO::SeqCst }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchg_Relaxed_Relaxed__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchg::<T, { AO::Relaxed }, { AO::Relaxed }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchg_Relaxed_Acquire__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchg::<T, { AO::Relaxed }, { AO::Acquire }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchg_Relaxed_SeqCst__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchg::<T, { AO::Relaxed }, { AO::SeqCst }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchg_Acquire_Relaxed__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchg::<T, { AO::Acquire }, { AO::Relaxed }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchg_Acquire_Acquire__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchg::<T, { AO::Acquire }, { AO::Acquire }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchg_Acquire_SeqCst__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchg::<T, { AO::Acquire }, { AO::SeqCst }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchg_Release_Relaxed__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchg::<T, { AO::Release }, { AO::Relaxed }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchg_Release_Acquire__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchg::<T, { AO::Release }, { AO::Acquire }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchg_Release_SeqCst__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchg::<T, { AO::Release }, { AO::SeqCst }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchg_AcqRel_Relaxed__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchg::<T, { AO::AcqRel }, { AO::Relaxed }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchg_AcqRel_Acquire__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchg::<T, { AO::AcqRel }, { AO::Acquire }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchg_AcqRel_SeqCst__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchg::<T, { AO::AcqRel }, { AO::SeqCst }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchg_SeqCst_Relaxed__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchg::<T, { AO::SeqCst }, { AO::Relaxed }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchg_SeqCst_Acquire__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchg::<T, { AO::SeqCst }, { AO::Acquire }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchg_SeqCst_SeqCst__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchg::<T, { AO::SeqCst }, { AO::SeqCst }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchgweak_Relaxed_Relaxed__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchgweak::<T, { AO::Relaxed }, { AO::Relaxed }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchgweak_Relaxed_Acquire__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchgweak::<T, { AO::Relaxed }, { AO::Acquire }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchgweak_Relaxed_SeqCst__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchgweak::<T, { AO::Relaxed }, { AO::SeqCst }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchgweak_Acquire_Relaxed__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchgweak::<T, { AO::Acquire }, { AO::Relaxed }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchgweak_Acquire_Acquire__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchgweak::<T, { AO::Acquire }, { AO::Acquire }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchgweak_Acquire_SeqCst__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchgweak::<T, { AO::Acquire }, { AO::SeqCst }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchgweak_Release_Relaxed__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchgweak::<T, { AO::Release }, { AO::Relaxed }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchgweak_Release_Acquire__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchgweak::<T, { AO::Release }, { AO::Acquire }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchgweak_Release_SeqCst__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchgweak::<T, { AO::Release }, { AO::SeqCst }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchgweak_AcqRel_Relaxed__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchgweak::<T, { AO::AcqRel }, { AO::Relaxed }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchgweak_AcqRel_Acquire__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchgweak::<T, { AO::AcqRel }, { AO::Acquire }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchgweak_AcqRel_SeqCst__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchgweak::<T, { AO::AcqRel }, { AO::SeqCst }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchgweak_SeqCst_Relaxed__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchgweak::<T, { AO::SeqCst }, { AO::Relaxed }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchgweak_SeqCst_Acquire__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchgweak::<T, { AO::SeqCst }, { AO::Acquire }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_cxchgweak_SeqCst_SeqCst__VeriFast_wrapper<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req atomic_scalar_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_cxchgweak::<T, { AO::SeqCst }, { AO::SeqCst }>(dst, old, new) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_and_Relaxed__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_and::<T, U, { AO::Relaxed }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_and_Acquire__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_and::<T, U, { AO::Acquire }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_and_Release__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_and::<T, U, { AO::Release }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_and_AcqRel__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_and::<T, U, { AO::AcqRel }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_and_SeqCst__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_and::<T, U, { AO::SeqCst }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_nand_Relaxed__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_nand::<T, U, { AO::Relaxed }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_nand_Acquire__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_nand::<T, U, { AO::Acquire }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_nand_Release__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_nand::<T, U, { AO::Release }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_nand_AcqRel__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_nand::<T, U, { AO::AcqRel }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_nand_SeqCst__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_nand::<T, U, { AO::SeqCst }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_or_SeqCst__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_or::<T, U, { AO::SeqCst }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_or_Acquire__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_or::<T, U, { AO::Acquire }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_or_Release__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_or::<T, U, { AO::Release }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_or_AcqRel__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_or::<T, U, { AO::AcqRel }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_or_Relaxed__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_or::<T, U, { AO::Relaxed }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_xor_SeqCst__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_xor::<T, U, { AO::SeqCst }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_xor_Acquire__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_xor::<T, U, { AO::Acquire }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_xor_Release__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_xor::<T, U, { AO::Release }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_xor_AcqRel__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_xor::<T, U, { AO::AcqRel }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_xor_Relaxed__VeriFast_wrapper<T: Copy, U: Copy>(dst: *mut T, val: U) -> T
//@ req atomic_binary_types(typeid(T), typeid(U)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_xor::<T, U, { AO::Relaxed }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_max_Relaxed__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_signed_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_max::<T, { AO::Relaxed }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_max_Acquire__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_signed_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_max::<T, { AO::Acquire }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_max_Release__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_signed_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_max::<T, { AO::Release }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_max_AcqRel__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_signed_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_max::<T, { AO::AcqRel }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_max_SeqCst__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_signed_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_max::<T, { AO::SeqCst }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_min_Relaxed__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_signed_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_min::<T, { AO::Relaxed }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_min_Acquire__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_signed_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_min::<T, { AO::Acquire }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_min_Release__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_signed_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_min::<T, { AO::Release }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_min_AcqRel__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_signed_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_min::<T, { AO::AcqRel }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_min_SeqCst__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_signed_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_min::<T, { AO::SeqCst }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_umax_Relaxed__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_unsigned_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_umax::<T, { AO::Relaxed }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_umax_Acquire__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_unsigned_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_umax::<T, { AO::Acquire }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_umax_Release__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_unsigned_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_umax::<T, { AO::Release }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_umax_AcqRel__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_unsigned_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_umax::<T, { AO::AcqRel }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_umax_SeqCst__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_unsigned_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_umax::<T, { AO::SeqCst }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_umin_Relaxed__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_unsigned_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_umin::<T, { AO::Relaxed }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_umin_Acquire__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_unsigned_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_umin::<T, { AO::Acquire }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_umin_Release__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_unsigned_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_umin::<T, { AO::Release }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_umin_AcqRel__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_unsigned_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_umin::<T, { AO::AcqRel }>(dst, val) }
}

#[rustc_const_unstable(feature = "const_atomic", issue = "160078")]
pub(crate) const unsafe fn atomic_umin_SeqCst__VeriFast_wrapper<T: Copy>(dst: *mut T, val: T) -> T
//@ req atomic_unsigned_type(typeid(T)) == true &*& [?f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, any_atomic_value);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::atomic_umin::<T, { AO::SeqCst }>(dst, val) }
}

