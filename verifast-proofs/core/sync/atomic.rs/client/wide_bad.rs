// A client, not part of the library: callers of the wider contracts that must be refused (each line marked //~should_fail; verify.sh
// runs it with -allow_should_fail, and VeriFast reports a marked line that does not fail).

/*@
pred_ctor wide_slot16(p: *u16)(;) = std::intrinsics::atomic_points_to::<u16>(p, 1, std::intrinsics::atomic_inv_true);
pred_ctor wide_mem(p: *u32)(;) = *p |-> ?_;
@*/

// The memory is in non-atomic use by others (a fractured borrow of the memory, not of an atomic permission).
unsafe fn wide_bad_non_atomic<'a>(p: *mut u32) -> &'a AtomicU32
/*@
req [?q]lifetime_token('a) &*& [_]frac_borrow('a, wide_mem(p)) &*& ref_origin(p) == p &*&
    is_valid_ref_address(p as *Atomic<u32>) == true &*& atomic_same_size(p) == true &*&
    object_pointer_within_limits(p as *Atomic<u32>, std::mem::size_of::<Atomic<u32> >()) == true;
@*/
//@ ens [q]lifetime_token('a) &*& [_]Atomic_share::<u32>('a, currentThread, result);
//@ on_unwind_ens false;
{
    //@ close atomic_from_ptr_perm::<u32>('a, currentThread, p, shared_slot); //~should_fail
    unsafe { AtomicU32::from_ptr(p) }
}

// The memory is in atomic use at another size.
unsafe fn wide_bad_mixed_size<'a>(p: *mut u32) -> &'a AtomicU32
/*@
req [?q]lifetime_token('a) &*& [_]frac_borrow('a, wide_slot16(p as *u16)) &*& ref_origin(p) == p &*&
    is_valid_ref_address(p as *Atomic<u32>) == true &*& atomic_same_size(p) == true &*&
    object_pointer_within_limits(p as *Atomic<u32>, std::mem::size_of::<Atomic<u32> >()) == true;
@*/
//@ ens [q]lifetime_token('a) &*& [_]Atomic_share::<u32>('a, currentThread, result);
//@ on_unwind_ens false;
{
    //@ close atomic_from_ptr_perm::<u32>('a, currentThread, p, shared_slot); //~should_fail
    unsafe { AtomicU32::from_ptr(p) }
}

// Nothing shows that the address is aligned for an AtomicU32 (and not null).
unsafe fn wide_bad_misaligned<'a>(p: *mut u32) -> &'a AtomicU32
/*@
req [?q]lifetime_token('a) &*& [_]frac_borrow('a, Atomic_slot::<u32>(p as *Atomic<u32>)) &*& ref_origin(p) == p &*&
    atomic_same_size(p) == true &*& object_pointer_within_limits(p as *Atomic<u32>, std::mem::size_of::<Atomic<u32> >()) == true;
@*/
//@ ens [q]lifetime_token('a) &*& [_]Atomic_share::<u32>('a, currentThread, result);
//@ on_unwind_ens false;
{
    //@ close atomic_from_ptr_perm::<u32>('a, currentThread, p, shared_slot); //~should_fail
    unsafe { AtomicU32::from_ptr(p) }
}

// A pointer that only has the same origin (for example one made from a `&u32`).
unsafe fn wide_bad_other_pointer<'a>(p: *mut u32) -> &'a AtomicU32
/*@
req [?q]lifetime_token('a) &*& [_]frac_borrow('a, Atomic_slot::<u32>(ref_origin(p) as *Atomic<u32>)) &*&
    is_valid_ref_address(p as *Atomic<u32>) == true &*& atomic_same_size(p) == true &*&
    object_pointer_within_limits(p as *Atomic<u32>, std::mem::size_of::<Atomic<u32> >()) == true;
@*/
//@ ens [q]lifetime_token('a) &*& [_]Atomic_share::<u32>('a, currentThread, result);
//@ on_unwind_ens false;
{
    //@ close atomic_from_ptr_perm::<u32>('a, currentThread, p, shared_slot); //~should_fail
    unsafe { AtomicU32::from_ptr(p) }
}

// A non-volatile load on I/O memory.
unsafe fn wide_bad_io_not_volatile(reg: *mut u32) -> u32
//@ req thread_token(?t) &*& [_]std::intrinsics::io_atomic_slot::<u32>(reg, std::intrinsics::atomic_inv_true) &*& reg as usize % std::intrinsics::atomic_align_of::<u32>() == 0;
//@ ens thread_token(t);
//@ on_unwind_ens false;
{
    //@ close [1/2]std::intrinsics::atomic_access::<u32>(reg, true, std::intrinsics::atomic_inv_true);
    unsafe { atomic_load::<u32, false>(reg, Ordering::SeqCst) } //~should_fail
}

// A store of a value that breaks the slot's invariant: a bool register that must stay 0 or 1.
/*@
fix wide_is_bit(v: u8) -> bool { v == 0 || v == 1 }
@*/
unsafe fn wide_bad_io_invalid(reg: *mut u8)
//@ req thread_token(?t) &*& [_]std::intrinsics::io_atomic_slot::<u8>(reg, wide_is_bit) &*& reg as usize % std::intrinsics::atomic_align_of::<u8>() == 0;
//@ ens thread_token(t);
//@ on_unwind_ens false;
{
    //@ close [1/2]std::intrinsics::atomic_access::<u8>(reg, true, wide_is_bit);
    unsafe { atomic_store::<u8, true>(reg, 2, Ordering::Relaxed) } //~should_fail
}

// The result of from_ptr on a shared slot does not give the memory: an ordinary read is refused.
unsafe fn wide_bad_read<'a>(p: *mut u32) -> u32
/*@
req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, Atomic_slot::<u32>(p as *Atomic<u32>)) &*& ref_origin(p) == p &*&
    is_valid_ref_address(p as *Atomic<u32>) == true &*& atomic_same_size(p) == true &*&
    object_pointer_within_limits(p as *Atomic<u32>, std::mem::size_of::<Atomic<u32> >()) == true;
@*/
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens false;
{
    //@ close atomic_from_ptr_perm::<u32>('a, currentThread, p, shared_slot);
    let _a = unsafe { AtomicU32::from_ptr(p) };
    unsafe { *p } //~should_fail
}
