use super::{AtomicPrimitive, AtomicU32, private};

// The associated type equation is supplied by rustc at the concrete call below.
unsafe fn storage_type<T: AtomicPrimitive<Storage = S>, S>()
//@ req true;
//@ ens typeid(<T as sync::atomic::AtomicPrimitive>::Storage) == typeid(S);
//@ on_unwind_ens false;
{}

/*@
fix word_layout() -> bool {
    std::intrinsics::atomic_align_of::<sync::atomic::Atomic<u32>>() == std::mem::align_of::<sync::atomic::Atomic<u32>>() &&
    typeid(<u32 as sync::atomic::AtomicPrimitive>::Storage) == typeid(sync::atomic::private::Align4<u32>)
}
@*/

unsafe fn owned_round_trip(value: AtomicU32) -> AtomicU32
//@ req std::intrinsics::atomic_align_of::<sync::atomic::Atomic<u32>>() == std::mem::align_of::<sync::atomic::Atomic<u32>>();
//@ ens sync::atomic::Atomic_own::<u32>(currentThread, result);
//@ on_unwind_ens false;
{
    unsafe { storage_type::<u32, private::Align4<u32>>() };
    let mut storage = value;
    let p = &raw mut storage;
    /*@{
    produce_lem_ptr_chunk sync::atomic::atomic_pack<u32>(sync::atomic::valid_word_value, word_layout(), true, sync::atomic::owned_word_content)(slot) {
        open points_to(slot, ?v);
        to_u8s_(slot);
        from_u8s_(slot);
        close points_to(slot, v);
        std::intrinsics::close_atomic_points_to_m(slot, sync::atomic::valid_word_value);
        close sync::atomic::owned_word_content(slot)();
    };
    produce_lem_ptr_chunk sync::atomic::atomic_unpack<u32>(sync::atomic::valid_word_value, word_layout(), true, sync::atomic::owned_word_content)(slot) {
        open sync::atomic::owned_word_content(slot)();
        std::intrinsics::open_atomic_points_to(slot);
    };
    produce_lem_ptr_chunk sync::atomic::atomic_drop_rep<u32>(sync::atomic::valid_word_value, word_layout(), <sync::atomic::Atomic<u32>>.storage_owner)(t, v) {
        let bytes = u8s__of::< <u32 as sync::atomic::AtomicPrimitive>::Storage>(v.v);
        of_u8s__u8s__of::< <u32 as sync::atomic::AtomicPrimitive>::Storage>(v.v);
        match of_u8s_::<sync::atomic::private::Align4<u32>>(bytes) {
            none => {}
            some(payload) => {
                close u32_own(t, payload.0);
                close sync::atomic::private::Align4_own::<u32>(t, payload);
                close sync::atomic::Atomic_storage_owner::<u32>(t, v);
            }
        }
    };
    let t = currentThread;
    close sync::atomic::Atomic_own::<u32>(t, *p);
    open_points_to(p);
    close sync::atomic::Atomic_full_borrow_content::<u32>(t, p)();
    let k = begin_lifetime();
    borrow(k, sync::atomic::Atomic_full_borrow_content::<u32>(t, p));
    produce_type_interp::<u32>();
    {
        pred Pre() = ref_origin(p) == p &*& type_interp::<u32>() &*& full_borrow(k, sync::atomic::Atomic_full_borrow_content::<u32>(t, p)) &*& lifetime_token(k);
        pred Post() = type_interp::<u32>() &*& [_]sync::atomic::Atomic_share::<u32>(k, t, p) &*& lifetime_token(k);
        close Pre();
        produce_lem_ptr_chunk atomic_block(Pre, Post)() {
            open Pre();
            sync::atomic::Atomic_share_full::<u32>(k, t, p);
            close Post();
        } { perform_atomically(); }
        open Post();
    }
    end_lifetime(k);
    borrow_end(k, sync::atomic::Atomic_full_borrow_content::<u32>(t, p));
    open sync::atomic::Atomic_full_borrow_content::<u32>(t, p)();
    leak type_interp::<u32>();
    close_points_to(p);
    }@*/
    storage
}
