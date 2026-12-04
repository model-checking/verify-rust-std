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
