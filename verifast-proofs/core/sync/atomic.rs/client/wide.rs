// A client, not part of the library: the wider contracts. Added to the end of a copy of verified/sync/atomic.rs.
// - from_ptr on memory that others use atomically at the same time (shared_slot), twice, with an atomic load in between;
// - from_ptr in the old form (borrowed), through atomic_from_ptr_perm_of_full_borrow;
// - atomic_load and atomic_store with VOLATILE = true on I/O memory outside every Rust allocation (io_atomic_slot).
// wide_bad.rs has the callers that must be refused.

unsafe fn wide_from_ptr_shared<'a>(p: *mut u32)
/*@
req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, Atomic_slot::<u32>(p as *Atomic<u32>)) &*& ref_origin(p) == p &*&
    is_valid_ref_address(p as *Atomic<u32>) == true &*& atomic_same_size(p) == true &*&
    object_pointer_within_limits(p as *Atomic<u32>, std::mem::size_of::<Atomic<u32> >()) == true;
@*/
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens false;
{
    //@ close atomic_from_ptr_perm::<u32>('a, currentThread, p, shared_slot);
    let a = unsafe { AtomicU32::from_ptr(p) };
    //@ let f = open_frac_borrow('a, Atomic_slot::<u32>(p as *Atomic<u32>), q);
    //@ open [f]Atomic_slot::<u32>(p as *Atomic<u32>)();
    //@ atomic_slot_ptr_of_prim::<u32>(p);
    //@ close [f]std::intrinsics::atomic_access::<u32>(p, false, std::intrinsics::atomic_inv_true);
    let _v = unsafe { atomic_load::<u32, false>(p, Ordering::Acquire) };
    //@ open [f]std::intrinsics::atomic_access::<u32>(p, false, std::intrinsics::atomic_inv_true);
    //@ close [f]Atomic_slot::<u32>(p as *Atomic<u32>)();
    //@ close_frac_borrow(f, Atomic_slot::<u32>(p as *Atomic<u32>));
    //@ close atomic_from_ptr_perm::<u32>('a, currentThread, p, shared_slot);
    let _b = unsafe { AtomicU32::from_ptr(p) };
    let _ = a;
}

unsafe fn wide_from_ptr_borrowed<'a>(p: *mut u64)
//@ req [?q]lifetime_token('a) &*& full_borrow('a, atomic_prim_fbc::<u64>(currentThread, p)) &*& atomic_aligned(p) == true;
//@ ens [q]lifetime_token('a);
//@ on_unwind_ens false;
{
    //@ atomic_from_ptr_perm_of_full_borrow::<u64>('a, currentThread, p);
    let _a = unsafe { AtomicU64::from_ptr(p) };
}

unsafe fn wide_io_register(reg: *mut u32, v: u32) -> u32
//@ req thread_token(?t) &*& [_]std::intrinsics::io_atomic_slot::<u32>(reg, std::intrinsics::atomic_inv_true) &*& reg as usize % std::intrinsics::atomic_align_of::<u32>() == 0;
//@ ens thread_token(t);
//@ on_unwind_ens false;
{
    //@ close [1/2]std::intrinsics::atomic_access::<u32>(reg, true, std::intrinsics::atomic_inv_true);
    unsafe { atomic_store::<u32, true>(reg, v, Ordering::Release) };
    let r = unsafe { atomic_load::<u32, true>(reg, Ordering::SeqCst) };
    //@ leak [1/2]std::intrinsics::atomic_access::<u32>(reg, true, _);
    r
}
