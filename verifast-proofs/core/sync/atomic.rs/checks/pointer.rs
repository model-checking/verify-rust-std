// === file: pointer-view.rs ===
use crate::sync::atomic::AtomicPtr;

/*@
pred_ctor ordinary_slot<T>(slot: **T)(;) = *slot |-> ?value;

lem prepare_slot<T: ?Sized>(slot: **T, k: lifetime_t)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& full_borrow(k, ordinary_slot::<T>(slot)) &*&
        slot as usize % std::intrinsics::atomic_align_of::<*T>() == 0 &*& sync::atomic::thin_raw_slot_type::<*T>() == true;
    ens [q]lifetime_token(k) &*& [_]frac_borrow(k, sync::atomic::pointer_slot_content::<T>(slot));
{
    let long = open_full_borrow_strong(k, ordinary_slot::<T>(slot), q);
    open ordinary_slot::<T>(slot)();
    {
        pred Pre() = *slot |-> ?value;
        pred Post() = sync::atomic::pointer_slot_content::<T>(slot)();
        close Pre();
        produce_lem_ptr_chunk atomic_block(Pre, Post)() {
            open Pre();
            std::intrinsics::close_atomic_points_to_m(slot, sync::atomic::accepts_pointer);
            close sync::atomic::pointer_slot_content::<T>(slot)();
            close Post();
        } { perform_atomically(); }
        open Post();
    }
    {
        pred Ctx() = true;
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, sync::atomic::pointer_slot_content::<T>(slot), long, ordinary_slot::<T>(slot))() {
            open Ctx();
            open sync::atomic::pointer_slot_content::<T>(slot)();
            std::intrinsics::open_atomic_points_to(slot);
            close ordinary_slot::<T>(slot)();
        } {
            close Ctx();
            close_full_borrow_strong(long, ordinary_slot::<T>(slot), sync::atomic::pointer_slot_content::<T>(slot));
            full_borrow_mono(long, k, sync::atomic::pointer_slot_content::<T>(slot));
        }
    }
    full_borrow_into_frac(k, sync::atomic::pointer_slot_content::<T>(slot));
}

fix pointer_layout<T>(payload: *T) -> bool {
    std::intrinsics::atomic_align_of::<*T>() == std::mem::align_of::<*T>()
}

@*/
// Appended to the existing ordinary pointer-slot borrow projection in the proof crate.
use crate::sync::atomic::Ordering;

unsafe fn exchange<P>(initial: *mut P, replacement: *mut P, after: *mut P, order: Ordering) -> *mut P
//@ req pointer_layout(initial) == true;
//@ ens result == after;
//@ on_unwind_ens false;
{
    let mut value = initial;
    let slot = &raw mut value;
    unsafe { crate::intrinsics::ch7_pointer_shape::<P, *mut P, ()>(slot) };
    //@ assert sync::atomic::thin_raw_slot_type::<*P>() == true;
    //@ to_u8s_(slot);
    //@ from_u8s_(slot);
    //@ close ordinary_slot::<P>(slot)();
    //@ let k = begin_lifetime();
    //@ borrow(k, ordinary_slot::<P>(slot));
    //@ prepare_slot(slot, k);
    {
        //@ let_lft 'a = k;
        let receiver = unsafe { AtomicPtr::<P>::from_ptr/*@::<_, 'a>@*/(slot) };
        //@ close sync::atomic::Ordering_own(currentThread, order);
        let _previous = receiver.swap(replacement, order);
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, ordinary_slot::<P>(slot));
    //@ open ordinary_slot::<P>(slot)();
    let _recovered = unsafe { *slot };
    unsafe { *slot = after };
    unsafe { *slot }
}

macro_rules! exchange_case {
    ($name:ident, $pointee:ty, $size:literal) => {
        const _: () = {
            assert!(crate::mem::size_of::<$pointee>() == $size);
            assert!(crate::mem::size_of::<*mut $pointee>() == crate::mem::size_of::<usize>());
        };
        unsafe fn $name(first: *mut $pointee, next: *mut $pointee, last: *mut $pointee, order: Ordering) -> *mut $pointee
        //@ req pointer_layout(first) == true;
        //@ ens result == last;
        //@ on_unwind_ens false;
        { unsafe { exchange(first, next, last, order) } }
    };
}

exchange_case!(zero, (), 0);
exchange_case!(one, u8, 1);
exchange_case!(two, u16, 2);
exchange_case!(three, [u8; 3], 3);
exchange_case!(four, u32, 4);

unsafe fn slice_metadata(slot: *mut *mut [u8])
//@ req true;
//@ ens typeid(<[u8] as ptr::metadata::Pointee>::Metadata) == typeid(usize);
//@ on_unwind_ens false;
{
    unsafe { crate::intrinsics::ch7_pointer_shape::<[u8], *mut [u8], usize>(slot) };
    unsafe { crate::intrinsics::ch7_pointer_shape::<[u8], *const [u8], usize>(slot as *mut *const [u8]) }
}

unsafe fn reference_metadata<'a>(slot: *mut &'a u8)
//@ req true;
//@ ens typeid(<u8 as ptr::metadata::Pointee>::Metadata) == typeid(());
//@ on_unwind_ens false;
{
    unsafe { crate::intrinsics::ch7_pointer_shape::<u8, &'a u8, ()>(slot) }
}
// === file: pointer-access.rs ===
// This module already imports Ordering and the checked pointer-slot model.
unsafe fn pointer_orders<P>(initial: *mut P, write: *mut P, after: *mut P, store: Ordering, load: Ordering) -> *mut P
//@ req pointer_layout(initial) == true &*& store != sync::atomic::Ordering::Acquire &*& store != sync::atomic::Ordering::AcqRel &*& load != sync::atomic::Ordering::Release &*& load != sync::atomic::Ordering::AcqRel;
//@ ens result == after;
//@ on_unwind_ens false;
{
    let mut value = initial;
    let slot = &raw mut value;
    unsafe { crate::intrinsics::ch7_pointer_shape::<P, *mut P, ()>(slot) };
    //@ to_u8s_(slot);
    //@ from_u8s_(slot);
    //@ close ordinary_slot::<P>(slot)();
    //@ let k = begin_lifetime();
    //@ borrow(k, ordinary_slot::<P>(slot));
    //@ prepare_slot(slot, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicPtr::<P>::from_ptr/*@::<_, 'a>@*/(slot) };
        //@ close sync::atomic::Ordering_own(currentThread, store);
        view.store(write, store);
        //@ close sync::atomic::Ordering_own(currentThread, load);
        let _value = view.load(load);
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, ordinary_slot::<P>(slot));
    //@ open ordinary_slot::<P>(slot)();
    let _value = unsafe { *slot };
    unsafe { *slot = after };
    unsafe { *slot }
}

unsafe fn shared_store<P>(view: &AtomicPtr<P>, val: *mut P, order: Ordering)
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::Atomic_share::<*P>(k, currentThread, view) &*& thread_token(currentThread);
//@ ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& order != sync::atomic::Ordering::Acquire &*& order != sync::atomic::Ordering::AcqRel;
//@ on_unwind_ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& (order == sync::atomic::Ordering::Acquire || order == sync::atomic::Ordering::AcqRel);
{
    //@ open sync::atomic::Atomic_share::<*P>(k, currentThread, view);
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<*P>(k, currentThread, view);
    //@ leak sync::atomic::Atomic_share::<*P>(k, currentThread, view);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    view.store(val, order)
}

unsafe fn shared_load<P>(view: &AtomicPtr<P>, order: Ordering) -> *mut P
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::Atomic_share::<*P>(k, currentThread, view) &*& thread_token(currentThread);
//@ ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& order != sync::atomic::Ordering::Release &*& order != sync::atomic::Ordering::AcqRel;
//@ on_unwind_ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& (order == sync::atomic::Ordering::Release || order == sync::atomic::Ordering::AcqRel);
{
    //@ open sync::atomic::Atomic_share::<*P>(k, currentThread, view);
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<*P>(k, currentThread, view);
    //@ leak sync::atomic::Atomic_share::<*P>(k, currentThread, view);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    view.load(order)
}
// An external caller's expectations for all Ordering inputs and both exits.
unsafe fn shared_strong<P>(view: &AtomicPtr<P>, expected: *mut P, new: *mut P, success: Ordering, failure: Ordering) -> Result<*mut P, *mut P>
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::Atomic_share::<*P>(k, currentThread, view) &*& thread_token(currentThread);
//@ ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& failure != sync::atomic::Ordering::Release &*& failure != sync::atomic::Ordering::AcqRel &*& result::Result_own::<*P, *P>(currentThread, result) &*& match result { Result::Ok(v) => v as usize == expected as usize, Result::Err(v) => v as usize != expected as usize };
//@ on_unwind_ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& (failure == sync::atomic::Ordering::Release || failure == sync::atomic::Ordering::AcqRel);
{
    //@ open sync::atomic::Atomic_share::<*P>(k, currentThread, view);
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<*P>(k, currentThread, view);
    //@ leak sync::atomic::Atomic_share::<*P>(k, currentThread, view);
    //@ close sync::atomic::Ordering_own(currentThread, success);
    //@ close sync::atomic::Ordering_own(currentThread, failure);
    view.compare_exchange(expected, new, success, failure)
}

unsafe fn shared_weak<P>(view: &AtomicPtr<P>, expected: *mut P, new: *mut P, success: Ordering, failure: Ordering) -> Result<*mut P, *mut P>
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::Atomic_share::<*P>(k, currentThread, view) &*& thread_token(currentThread);
//@ ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& failure != sync::atomic::Ordering::Release &*& failure != sync::atomic::Ordering::AcqRel &*& result::Result_own::<*P, *P>(currentThread, result) &*& match result { Result::Ok(v) => v as usize == expected as usize, Result::Err(v) => true };
//@ on_unwind_ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& (failure == sync::atomic::Ordering::Release || failure == sync::atomic::Ordering::AcqRel);
{
    //@ open sync::atomic::Atomic_share::<*P>(k, currentThread, view);
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<*P>(k, currentThread, view);
    //@ leak sync::atomic::Atomic_share::<*P>(k, currentThread, view);
    //@ close sync::atomic::Ordering_own(currentThread, success);
    //@ close sync::atomic::Ordering_own(currentThread, failure);
    view.compare_exchange_weak(expected, new, success, failure)
}

/*@
lem discard_pointer_result<P: ?Sized>(t: thread_id_t, value: result::Result<*P, *P>)
    req result::Result_own::<*P, *P>(t, value);
    ens true;
{
    open result::Result_own::<*P, *P>(t, value);
    match value {
        Result::Ok(v) => { open raw_ptr_own::<P>()(t, v); }
        Result::Err(v) => { open raw_ptr_own::<P>()(t, v); }
    }
}
@*/

unsafe fn compare_borrowed<P>(initial: *mut P, expected: *mut P, next: *mut P, after: *mut P, success: Ordering, failure: Ordering) -> *mut P
//@ req pointer_layout(initial) == true &*& failure != sync::atomic::Ordering::Release &*& failure != sync::atomic::Ordering::AcqRel;
//@ ens result as pointer == after as pointer;
//@ on_unwind_ens false;
{
    let mut value = initial;
    let slot = &raw mut value;
    unsafe { crate::intrinsics::ch7_pointer_shape::<P, *mut P, ()>(slot) };
    //@ to_u8s_(slot);
    //@ from_u8s_(slot);
    //@ close ordinary_slot::<P>(slot)();
    //@ let k = begin_lifetime();
    //@ borrow(k, ordinary_slot::<P>(slot));
    //@ prepare_slot(slot, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicPtr::<P>::from_ptr/*@::<_, 'a>@*/(slot) };
        //@ close sync::atomic::Ordering_own(currentThread, success);
        //@ close sync::atomic::Ordering_own(currentThread, failure);
        let first = view.compare_exchange(expected, next, success, failure);
        //@ discard_pointer_result(currentThread, first);
        //@ close sync::atomic::Ordering_own(currentThread, success);
        //@ close sync::atomic::Ordering_own(currentThread, failure);
        let second = view.compare_exchange_weak(expected, next, success, failure);
        //@ discard_pointer_result(currentThread, second);
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, ordinary_slot::<P>(slot));
    //@ open ordinary_slot::<P>(slot)();
    let _observed = unsafe { *slot };
    unsafe { *slot = after };
    unsafe { *slot }
}
/*@
pred_ctor thread_pointer_content<T>(slot: *_)(;) =
    std::intrinsics::atomic_points_to::<*T>(slot as **T, 1, sync::atomic::accepts_pointer);

lem certify_thread_borrow<T: ?Sized>(slot: *_, k: lifetime_t)
    nonghost_callers_only
    req [_]frac_borrow(k, thread_pointer_content::<T>(slot)) &*& sync::atomic::thin_raw_slot_type::<*T>() == true;
    ens [_]frac_borrow(k, sync::atomic::pointer_slot_content::<T>(slot));
{
    produce_lem_ptr_chunk implies_frac(thread_pointer_content::<T>(slot), sync::atomic::pointer_slot_content::<T>(slot))() {
        open [?f]thread_pointer_content::<T>(slot)();
        close [f]sync::atomic::pointer_slot_content::<T>(slot)();
    } {
        produce_lem_ptr_chunk implies_frac(sync::atomic::pointer_slot_content::<T>(slot), thread_pointer_content::<T>(slot))() {
            open [?f]sync::atomic::pointer_slot_content::<T>(slot)();
            close [f]thread_pointer_content::<T>(slot)();
        } {
            frac_borrow_implies(k, thread_pointer_content::<T>(slot), sync::atomic::pointer_slot_content::<T>(slot));
        }
    }
}
@*/

unsafe fn thread_pointer_view<'a, T>(ptr: *mut *mut T) -> &'a AtomicPtr<T>
//@ req [?q]lifetime_token('a) &*& [_]frac_borrow('a, thread_pointer_content::<T>(ptr)) &*& ref_origin(ptr) == ptr;
//@ ens [q]lifetime_token('a) &*& [_]frac_borrow('a, thread_pointer_content::<T>(ref_origin(result))) &*& [_]frac_borrow('a, ref_initialized_(result)) &*& ref_origin(result) as pointer == ptr as pointer;
//@ on_unwind_ens false;
{
    unsafe { crate::intrinsics::ch7_pointer_shape::<T, *mut T, ()>(ptr) };
    //@ certify_thread_borrow::<T>(ptr, 'a);
    let result = unsafe { AtomicPtr::<T>::from_ptr/*@::<_, 'a>@*/(ptr) };
    //@ open sync::atomic::Atomic_share::<*T>('a, currentThread, result);
    result
}

unsafe fn thread_pointer_swap<T>(receiver: &AtomicPtr<T>, val: *mut T, order: Ordering) -> *mut T
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, thread_pointer_content::<T>(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver));
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    unsafe { crate::intrinsics::ch7_pointer_shape::<T, *mut T, ()>(val as *mut *mut T) };
    //@ certify_thread_borrow::<T>(ref_origin(receiver), k);
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<*T>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<*T>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    receiver.swap(val, order)
}
unsafe fn thread_pointer_compare_exchange<T>(receiver: &AtomicPtr<T>, current: *mut T, new: *mut T, success: Ordering, failure: Ordering) -> Result<*mut T, *mut T>
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, thread_pointer_content::<T>(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& success == sync::atomic::Ordering::Relaxed &*& failure == sync::atomic::Ordering::Relaxed;
//@ ens [q]lifetime_token(k) &*& result::Result_own::<*T, *T>(currentThread, result);
//@ on_unwind_ens false;
{
    unsafe { crate::intrinsics::ch7_pointer_shape::<T, *mut T, ()>(current as *mut *mut T) };
    //@ certify_thread_borrow::<T>(ref_origin(receiver), k);
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<*T>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<*T>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, success);
    //@ close sync::atomic::Ordering_own(currentThread, failure);
    receiver.compare_exchange(current, new, success, failure)
}

unsafe fn thread_pointer_compare_exchange_weak<T>(receiver: &AtomicPtr<T>, current: *mut T, new: *mut T, success: Ordering, failure: Ordering) -> Result<*mut T, *mut T>
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, thread_pointer_content::<T>(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& success == sync::atomic::Ordering::Relaxed &*& failure == sync::atomic::Ordering::Relaxed;
//@ ens [q]lifetime_token(k) &*& result::Result_own::<*T, *T>(currentThread, result);
//@ on_unwind_ens false;
{
    unsafe { crate::intrinsics::ch7_pointer_shape::<T, *mut T, ()>(current as *mut *mut T) };
    //@ certify_thread_borrow::<T>(ref_origin(receiver), k);
    //@ close exists(false);
    //@ close sync::atomic::Atomic_share::<*T>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<*T>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, success);
    //@ close sync::atomic::Ordering_own(currentThread, failure);
    receiver.compare_exchange_weak(current, new, success, failure)
}
// === file: pointer-rmw.rs ===
// This caller is appended to the verified ordinary-slot borrow client.
//@ fix null_address_only<P>(value: *P) -> bool { value as usize == 0 }

unsafe fn admit_pointer_operand<P>(slot: *mut *mut P)
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    unsafe { crate::intrinsics::ch7_pointer_shape::<P, *mut P, ()>(slot) };
    //@ close sync::atomic::raw_rmw_pointer_invariant::<P>()(sync::atomic::accepts_pointer);
    //@ leak sync::atomic::raw_rmw_pointer_invariant::<P>()(sync::atomic::accepts_pointer);
    //@ close sync::atomic::pointer_usize_domain::<*P, usize>(sync::atomic::accepts_pointer);
    //@ open sync::atomic::pointer_usize_domain::<*P, usize>(sync::atomic::accepts_pointer);
}

unsafe fn update_address<P>(initial: *mut P, operand: usize, after: *mut P, order: Ordering) -> *mut P
//@ req pointer_layout(initial) == true;
//@ ens result == after;
//@ on_unwind_ens false;
{
    let mut value = initial;
    let slot = &raw mut value;
    unsafe { crate::intrinsics::ch7_pointer_shape::<P, *mut P, ()>(slot) };
    //@ to_u8s_(slot);
    //@ from_u8s_(slot);
    //@ close ordinary_slot::<P>(slot)();
    //@ let k = begin_lifetime();
    //@ borrow(k, ordinary_slot::<P>(slot));
    //@ prepare_slot(slot, k);
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicPtr::<P>::from_ptr/*@::<_, 'a>@*/(slot) };
        //@ close sync::atomic::Ordering_own(currentThread, order);
        let _ = view.fetch_byte_add(operand, order);
        //@ close sync::atomic::Ordering_own(currentThread, order);
        let _ = view.fetch_byte_sub(operand, order);
        //@ close sync::atomic::Ordering_own(currentThread, order);
        let _ = view.fetch_or(operand, order);
        //@ close sync::atomic::Ordering_own(currentThread, order);
        let _ = view.fetch_and(operand, order);
        //@ close sync::atomic::Ordering_own(currentThread, order);
        let _ = view.fetch_xor(operand, order);
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, ordinary_slot::<P>(slot));
    //@ open ordinary_slot::<P>(slot)();
    let _previous = unsafe { *slot };
    unsafe { *slot = after };
    unsafe { *slot }
}
// === file: pointer-shape.rs ===

// The compiler supplies both projection equalities via these actual Rust bounds.
// The witness is a client of the production module and receives no storage rights.
pub(crate) unsafe fn ch7_pointer_shape<P: ?Sized + crate::ptr::Pointee<Metadata = M>, S: bounds::BuiltinDeref<Pointee = P>, M>(_slot: *mut S)
//@ req true;
//@ ens typeid(<S as intrinsics::bounds::BuiltinDeref>::Pointee) == typeid(P) &*& typeid(<P as ptr::metadata::Pointee>::Metadata) == typeid(M);
//@ on_unwind_ens false;
{}
