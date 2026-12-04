use crate::sync::atomic::AtomicU32;

/*@
pred_ctor ordinary_word(p: *u32)(;) = *p |-> ?v;

lem prepare_word(p: *u32, k: lifetime_t)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& full_borrow(k, ordinary_word(p)) &*&
        p as usize % std::intrinsics::atomic_align_of::<u32>() == 0;
    ens [q]lifetime_token(k) &*& [_]frac_borrow(k, sync::atomic::U32_atomic_content(p));
{
    let long = open_full_borrow_strong(k, ordinary_word(p), q);
    open ordinary_word(p)();
    {
        pred Pre() = *p |-> ?v;
        pred Post() = sync::atomic::U32_atomic_content(p)();
        close Pre();
        produce_lem_ptr_chunk atomic_block(Pre, Post)() {
            open Pre();
            std::intrinsics::close_atomic_points_to_m(p, sync::atomic::accepts_word);
            close sync::atomic::U32_atomic_content(p)();
            close Post();
        } { perform_atomically(); }
        open Post();
    }
    {
        pred Ctx() = true;
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, sync::atomic::U32_atomic_content(p), long, ordinary_word(p))() {
            open Ctx();
            open sync::atomic::U32_atomic_content(p)();
            std::intrinsics::open_atomic_points_to(p);
            close ordinary_word(p)();
        } {
            close Ctx();
            close_full_borrow_strong(long, ordinary_word(p), sync::atomic::U32_atomic_content(p));
            full_borrow_mono(long, k, sync::atomic::U32_atomic_content(p));
        }
    }
    full_borrow_into_frac(k, sync::atomic::U32_atomic_content(p));
}
@*/

// This witness constructs the real reference and recovers the allocation.
// Atomic access to the returned raw pointer is checked separately.
unsafe fn round_trip()
//@ req std::intrinsics::atomic_align_of::<u32>() == std::mem::align_of::<u32>();
//@ ens true;
//@ on_unwind_ens false;
{
    let mut word: u32 = 0;
    let p = &raw mut word;
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ close ordinary_word(p)();
    //@ let k = begin_lifetime();
    //@ borrow(k, ordinary_word(p));
    //@ prepare_word(p, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicU32::from_ptr/*@::<'a>@*/(p) };
        let dst = view.as_ptr();
        //@ assert dst as pointer == p as pointer;
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, ordinary_word(p));
    //@ open ordinary_word(p)();
    let _old = unsafe { *p };
    unsafe { *p = 30 };
    //@ assert word == 30;
}
// Compiled in the same proof-client module as the verified prepare_word lemma.
unsafe fn public_round_trip()
//@ req std::intrinsics::atomic_align_of::<u32>() == std::mem::align_of::<u32>();
//@ ens true;
//@ on_unwind_ens false;
{
    let mut word = 0u32;
    let p = &raw mut word;
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ close ordinary_word(p)();
    //@ let k = begin_lifetime();
    //@ borrow(k, ordinary_word(p));
    //@ prepare_word(p, k);
    {
        //@ let_lft 'a = k;
        let atomic = unsafe { AtomicU32::from_ptr/*@::<'a>@*/(p) };
        //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Relaxed);
        atomic.store(10, crate::sync::atomic::Ordering::Relaxed);
        //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Relaxed);
        let _observed = atomic.load(crate::sync::atomic::Ordering::Relaxed);
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, ordinary_word(p));
    //@ open ordinary_word(p)();
    let _restored = unsafe { *p };
    unsafe { *p = 30 };
    //@ assert word == 30;
}
// These single-method witnesses check the external client's contracts against the real
// production methods. The client interface copies the clauses from this file.
unsafe fn borrowed_from_ptr<'a>(ptr: *mut u32) -> &'a AtomicU32
//@ req [?q]lifetime_token('a) &*& [_]frac_borrow('a, sync::atomic::U32_atomic_content(ptr)) &*& ref_origin(ptr) == ptr;
//@ ens [q]lifetime_token('a) &*& [_]frac_borrow('a, sync::atomic::U32_atomic_content(ref_origin(result))) &*& [_]frac_borrow('a, ref_initialized_(result)) &*& ref_origin(result) as *_ == ptr as *_;
//@ on_unwind_ens false;
{
    let view = unsafe { AtomicU32::from_ptr/*@::<'a>@*/(ptr) };
    //@ open sync::atomic::Atomic_share::<u32>('a, currentThread, view);
    view
}

unsafe fn borrowed_store(receiver: &AtomicU32, val: u32, order: crate::sync::atomic::Ordering)
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, sync::atomic::U32_atomic_content(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& order != sync::atomic::Ordering::Acquire &*& order != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<u32>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<u32>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    receiver.store(val, order);
}

unsafe fn borrowed_load(receiver: &AtomicU32, order: crate::sync::atomic::Ordering) -> u32
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, sync::atomic::U32_atomic_content(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& order != sync::atomic::Ordering::Release &*& order != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<u32>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<u32>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    receiver.load(order)
}
unsafe fn borrowed_swap(receiver: &AtomicU32, val: u32, order: crate::sync::atomic::Ordering) -> u32
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, sync::atomic::U32_atomic_content(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver));
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<u32>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<u32>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    receiver.swap(val, order)
}
unsafe fn borrowed_compare_exchange(
    receiver: &AtomicU32, current: u32, new: u32,
    success: crate::sync::atomic::Ordering, failure: crate::sync::atomic::Ordering,
) -> crate::result::Result<u32, u32>
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, sync::atomic::U32_atomic_content(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& failure != sync::atomic::Ordering::Release &*& failure != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k) &*& result::Result_own::<u32, u32>(currentThread, result) &*& match result { Result::Ok(v) => v == current, Result::Err(v) => v != current };
//@ on_unwind_ens false;
{
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<u32>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<u32>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, success);
    //@ close sync::atomic::Ordering_own(currentThread, failure);
    receiver.compare_exchange(current, new, success, failure)
}

unsafe fn borrowed_compare_exchange_weak(
    receiver: &AtomicU32, current: u32, new: u32,
    success: crate::sync::atomic::Ordering, failure: crate::sync::atomic::Ordering,
) -> crate::result::Result<u32, u32>
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, sync::atomic::U32_atomic_content(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& failure != sync::atomic::Ordering::Release &*& failure != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k) &*& result::Result_own::<u32, u32>(currentThread, result) &*& match result { Result::Ok(v) => v == current, Result::Err(v) => true };
//@ on_unwind_ens false;
{
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<u32>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<u32>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, success);
    //@ close sync::atomic::Ordering_own(currentThread, failure);
    receiver.compare_exchange_weak(current, new, success, failure)
}
unsafe fn borrowed_fetch_add(receiver: &AtomicU32, val: u32, order: crate::sync::atomic::Ordering) -> u32
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, sync::atomic::U32_atomic_content(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver));
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<u32>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<u32>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    receiver.fetch_add(val, order)
}

unsafe fn borrowed_fetch_sub(receiver: &AtomicU32, val: u32, order: crate::sync::atomic::Ordering) -> u32
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, sync::atomic::U32_atomic_content(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver));
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<u32>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<u32>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    receiver.fetch_sub(val, order)
}

