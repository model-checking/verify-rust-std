// Two references can borrow the same counted handle.
use std::sync::{Arc, Barrier};
use std::thread;

fn main() {
    let handle = Arc::new(37usize);
    let barrier = Barrier::new(2);
    thread::scope(|scope| {
        scope.spawn(|| {
            let view: &usize = &handle;
            barrier.wait();
            barrier.wait();
            assert_eq!(*view, 37);
        });
        barrier.wait();
        let was_unique = Arc::is_unique(&handle);
        barrier.wait();
        assert!(was_unique);
    });

    let mut owner = handle;
    assert!(Arc::is_unique(&owner));
    let peer = owner.clone();
    assert!(Arc::get_mut(&mut owner).is_none());
    drop(peer);
    *Arc::get_mut(&mut owner).unwrap() = 41;
    let peer = Arc::clone(&owner);
    assert_eq!(thread::spawn(move || *peer).join().unwrap(), 41);
    assert_eq!(Arc::try_unwrap(owner), Ok(41));

    let user = Arc::<[u8]>::default();
    assert_eq!(Arc::strong_count(&user), 2);
    let weak = Arc::downgrade(&user);
    drop(user);
    let mut upgraded = thread::spawn(move || {
        let mut upgraded = weak.upgrade().unwrap();
        drop(weak);
        assert_eq!(Arc::strong_count(&upgraded), 2);
        assert!(Arc::get_mut(&mut upgraded).is_none());
        upgraded
    }).join().unwrap();
    assert!(Arc::get_mut(&mut upgraded).is_none());
}

#[cfg(check_exclusive_borrow)]
fn exclusive_while_shared(mut handle: Arc<usize>) {
    let view = &*handle;
    let _ = Arc::get_mut(&mut handle);
    std::hint::black_box(view);
}

// Heap and make_mut caller proofs
// The proof gate also checks this write against the actual Arc module's private ownership predicates.
#[cfg(arc_heap_proof)]
unsafe fn check_heap_write_and_republish(p: *mut ArcInner<u8>)
/*@ req thread_token(?t) &*& exists::<*std::sync::atomic::AtomicUsize>(?sp) &*& exists::<*std::sync::atomic::AtomicUsize>(?wp) &*&
        unpublished_payload::<u8>(t, p as pointer, sp, wp)(); @*/
/*@ ens thread_token(t) &*& strong_handle::<u8>(p as pointer, t); @*/
/*@ on_unwind_ens false; @*/
{
    /*@ let k = begin_lifetime(); @*/
    /*@ let owner = unpublished_payload::<u8>(t, p as pointer, sp, wp); @*/
    /*@ let tail = (<u8>.full_borrow_content)(t, &(*p).data); @*/
    /*@ borrow(k, owner); @*/
    /*@ let in_ = sep(full_borrow_(k, owner), lifetime_token_(1, k)); @*/
    /*@ let out = sep(full_borrow_(k, tail), lifetime_token_(1, k)); @*/
    /*@ {
        produce_lem_ptr_chunk atomic_block(in_, out)() {
            open sep(full_borrow_(k, owner), lifetime_token_(1, k))();
            open full_borrow_(k, owner)();
            open lifetime_token_(1, k)();
            lend_unpublished_payload::<u8>(k, t, p, sp, wp);
            close full_borrow_(k, tail)();
            close lifetime_token_(1, k)();
            close sep(full_borrow_(k, tail), lifetime_token_(1, k))();
        } {
            close full_borrow_(k, owner)();
            close lifetime_token_(1, k)();
            close sep(full_borrow_(k, owner), lifetime_token_(1, k))();
            perform_atomically();
        }
    } @*/
    /*@ open sep(full_borrow_(k, tail), lifetime_token_(1, k))(); @*/
    /*@ open full_borrow_(k, tail)(); @*/
    /*@ open lifetime_token_(1, k)(); @*/
    /*@ open_full_borrow(1, k, tail); @*/
    /*@ open_full_borrow_content::<u8>(t, &(*p).data); @*/
    /*@ open u8_own(t, _); @*/
    /*@ points_to_limits(&(*p).data); @*/
    let place = unsafe { &raw mut (*p).data };
    unsafe { *place = 41; }
    /*@ assert *(&(*p).data) |-> 41; @*/
    /*@ close u8_own(t, 41); @*/
    /*@ close_full_borrow_content::<u8>(t, &(*p).data); @*/
    /*@ close_full_borrow(tail); @*/
    /*@ end_lifetime(k); @*/
    /*@ leak full_borrow(k, tail); @*/
    /*@ borrow_end(k, owner); @*/
    /*@ assert unpublished_payload::<u8>(t, p as pointer, sp, wp)(); @*/
    /*@ publish_unique_heap::<u8>(t, p, sp, wp); @*/
}

// Checked in the production Arc module with the private guard and its real methods.
#[cfg(arc_heap_proof)]
unsafe fn check_guard_write<T, A: Allocator>(mut guard: UniqueArcUninit<T, A>, value: T) -> Arc<T, A>
/*@ req thread_token(?t) &*& <UniqueArcUninit<T, A>>.own(t, guard) &*& <T>.own(t, value); @*/
/*@ ens thread_token(t) &*& result.ptr.as_ptr() == guard.ptr.as_ptr() &*& <Arc<T, A>>.own(t, result) &*& <std::ptr::NonNull<ArcInner<T>>>.own(t, result.ptr); @*/
/*@ on_unwind_ens false; @*/
{
    let ptr = guard.data_ptr();
    /*@ assert <UniqueArcUninit<T, A>>.own(t, ?saved); @*/
    /*@ open_guard_for_init(t, saved); @*/
    /*@ let p = saved.ptr.as_ptr(); @*/
    /*@ let data = &(*p).data; @*/
    /*@ from_u8s_::<T>(ptr); @*/
    #[cfg(not(arc_skip_guard_write))]
    unsafe { ptr.write(value); }
    /*@ close_full_borrow_content::<T>(t, data); @*/
    /*@ close unpublished_payload::<T>(t, p as pointer, &(*p).strong, &(*p).weak)(); @*/
    /*@ close exists::<option<private_header>>(some(PrivateHeader(&(*p).strong, &(*p).weak))); @*/
    /*@ close owned_payload::<T>(t, p); @*/
    /*@ open_points_to(&guard); @*/
    let result = unsafe { guard.into_arc() };
    /*@ close UniqueArcUninit_ptr::<T, A>(&guard, saved.ptr); @*/
    /*@ close UniqueArcUninit_layout_for_value::<T, A>(&guard, saved.layout_for_value); @*/
    /*@ close UniqueArcUninit_alloc::<T, A>(&guard, saved.alloc); @*/
    result
}

// Exercise the private result contract at a real generic call site.
#[cfg(arc_heap_proof)]
unsafe fn check_cloned_arc<'a, T: ?Sized + CloneToUninit, A: Allocator>(value: &'a T, alloc: A) -> Arc<T, A>
/*@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, ref_initialized_(value)) &*& [_](<T>.share)('a, t, value) &*& <A>.own(t, alloc); @*/
/*@ ens thread_token(t) &*& [q]lifetime_token('a) &*& unpublished_arc::<T, A>(t, result) &*& exists::<bool>(false); @*/
/*@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& exists::<bool>(?early) &*& if early { no_allocation_state()() } else { true }; @*/
{
    /*@ close keep_private_header(value as pointer, true); @*/
    Arc::clone_from_ref_in/*@::<T, A, 'a>@*/(value, alloc)
}

// The caller has stored the return of clone_from_ref_in in its receiver.
#[cfg(arc_heap_proof)]
unsafe fn check_fresh_mut<'a, T: ?Sized, A: Allocator>(this: &'a mut Arc<T, A>) -> &'a mut T
/*@ req thread_token(?t) &*& close_full_borrow_token_strong_('a, Arc_full_borrow_content::<T, A>(t, this), ?q) &*&
        *this |-> ?v &*& unpublished_arc::<T, A>(t, v); @*/
/*@ ens thread_token(t) &*& [q]lifetime_token('a) &*& full_borrow('a,(<T>.full_borrow_content)(t, result)) &*&
        result == &(*v.ptr.as_ptr()).data; @*/
//@ on_unwind_ens false;
{
    /*@ open unpublished_arc::<T, A>(t, v); @*/
    /*@ open exists::<private_header>(?words); @*/
    /*@ lend_arc_payload('a, t, this, words); @*/
    /*@ close exists::<std::ptr::NonNull<ArcInner<T>>>(v.ptr); @*/
    unsafe { Arc::get_mut_unchecked(this) }
}

// Positive + negative control for `get_mut_unchecked` lifetime invariance on an exclusive Arc<&'long u32>:
// writing a &'long u32 owned at 'long passes, while attempting to restore <&'long u32>.full_borrow_content
// after narrowing ownership to 'short ('long: 'short) is rejected by VeriFast.
#[cfg(arc_heap_proof)]
unsafe fn check_get_mut_unchecked_lifetime_write<'a, 'long: 'short, 'short>(
    this: &'a mut Arc<&'long u32, Global>,
    val: &'long u32,
)
/*@ req thread_token(?t) &*& close_full_borrow_token_strong_('a, Arc_full_borrow_content::<&'long u32, std::alloc::Global>(t, this), ?q) &*&
        *this |-> ?v &*& unpublished_arc::<&'long u32, std::alloc::Global>(t, v) &*&
        is_subtype_of::<&'long u32, &'short u32>() == true &*& <&'long u32>.own(t, val); @*/
/*@ ens thread_token(t) &*& [q]lifetime_token('a); @*/
//@ on_unwind_ens false;
{
    /*@ open unpublished_arc::<&'long u32, std::alloc::Global>(t, v); @*/
    /*@ open exists::<private_header>(?words); @*/
    /*@ lend_arc_payload('a, t, this, words); @*/
    /*@ close exists::<std::ptr::NonNull<ArcInner<&'long u32>>>(v.ptr); @*/
    let r = unsafe { Arc::get_mut_unchecked(this) };
    /*@ open_full_borrow(q / 2, 'a, (<&'long u32>.full_borrow_content)(t, r)); @*/
    /*@ open_full_borrow_content::<&'long u32>(t, r); @*/
    /*@ open_points_to(r); @*/
    #[cfg(arc_shorter_lifetime_write)]
    {
        // Narrow ownership of `val` from &'long u32 to &'short u32 using 'long: 'short.
        // Restoring <&'long u32>.full_borrow_content after writing `val` must be rejected.
        /*@ produce_type_interp::<&'long u32>(); @*/
        /*@ produce_type_interp::<&'short u32>(); @*/
        /*@ own_mono::<&'long u32, &'short u32>(t, val); @*/
        /*@ leak type_interp::<&'long u32>(); @*/
        /*@ leak type_interp::<&'short u32>(); @*/
    }
    *r = val;
    /*@ close_full_borrow_content::<&'long u32>(t, r); @*/
    /*@ close_full_borrow((<&'long u32>.full_borrow_content)(t, r)); @*/
    /*@ leak full_borrow('a, (<&'long u32>.full_borrow_content)(t, r)); @*/
    /*@ leak <&'long u32>.own(t, _); @*/
}

// Negative control: sole Arc with an active Weak on the same heap allocation.
// Even when `mutable_heap_origin`'s `none` branch (`[_]header_at` + `heap_header`) is supplied,
// `get_mut_unchecked` still requires `full_borrow(k, <T>.full_borrow_content(...))` and rejects the call.
#[cfg(arc_heap_proof)]
unsafe fn check_get_mut_unchecked_active_weak<'a, T: ?Sized, A: Allocator>(
    this: &'a mut Arc<T, A>,
    _weak: Weak<T, A>,
) -> &'a mut T
/*@ req thread_token(?t) &*& close_full_borrow_token_strong_('a, Arc_full_borrow_content::<T, A>(t, this), ?q) &*&
        *this |-> ?v &*& exists::<header_ticket>(?h) &*& registered_arc_owner::<T, A>(t, v, h) &*&
        heap_header(h) == true &*& <Weak<T, A>>.own(t, _weak) &*& _weak.ptr == v.ptr; @*/
/*@ ens thread_token(t) &*& [q]lifetime_token('a) &*& full_borrow('a, (<T>.full_borrow_content)(t, result)); @*/
//@ on_unwind_ens false;
{
    /*@ open exists::<header_ticket>(h); @*/
    /*@ open registered_arc_owner::<T, A>(t, v, h); @*/
    /*@ open arc_owner_context::<T>(v.ptr, h, t)(); @*/
    /*@ open [_]header_at(v.ptr.as_ptr() as pointer, h); @*/
    /*@ open [_]heap_payload_view::<T>(t, v.ptr.as_ptr() as pointer, heap_payload_site(h)); @*/
    /*@ close arc_owner_context::<T>(v.ptr, h, t)(); @*/
    /*@ close registered_arc_owner::<T, A>(t, v, h); @*/
    /*@ into_arc_owner::<T, A>(t, v, h); @*/
    /*@ split_exclusive_arc('a, t, this); @*/
    /*@ close exists::<std::ptr::NonNull<ArcInner<T>>>(v.ptr); @*/
    /*@ close exists::<option<private_header>>(none); @*/
    /*@ close mutable_heap_origin::<T>('a, v.ptr.as_ptr()); @*/
    /*@ leak mutable_heap_origin::<T>('a, v.ptr.as_ptr()); @*/
    unsafe { Arc::get_mut_unchecked(this) }
}

// Negative control: cross-lifetime aliasing between a covariantly narrowed `Arc<&'short u32>`
// and a surviving `Weak<&'long u32>` pointing to the exact same heap allocation (`strong == 1`, `weak == 2`).
// Even with `mutable_heap_origin`'s `none` branch satisfied, `get_mut_unchecked` rejects the call
// because `full_borrow('a, <&'short u32>.full_borrow_content(...))` cannot be obtained.
#[cfg(arc_heap_proof)]
unsafe fn check_get_mut_unchecked_cross_lifetime_weak<'a, 'long: 'short, 'short>(
    this: &'a mut Arc<&'short u32, Global>,
    _weak: Weak<&'long u32, Global>,
    short_ref: &'short u32,
)
/*@ req thread_token(?t) &*& close_full_borrow_token_strong_('a, Arc_full_borrow_content::<&'short u32, std::alloc::Global>(t, this), ?q) &*&
        *this |-> ?v &*& exists::<header_ticket>(?h) &*&
        <Weak<&'long u32, std::alloc::Global>>.own(t, ?w) &*& w == _weak &*&
        registered_arc_owner::<&'long u32, std::alloc::Global>(t, Arc::<&'long u32, std::alloc::Global> { ptr: w.ptr, alloc: v.alloc }, h) &*&
        heap_header(h) == true &*& v == Arc::<&'short u32, std::alloc::Global> { ptr: upcast(w.ptr), alloc: upcast(v.alloc) } &*&
        is_subtype_of::<&'long u32, &'short u32>() == true &*& is_subtype_of::<std::alloc::Global, std::alloc::Global>() == true &*&
        <&'short u32>.own(t, short_ref); @*/
/*@ ens thread_token(t) &*& [q]lifetime_token('a); @*/
//@ on_unwind_ens false;
{
    /*@ open exists::<header_ticket>(h); @*/
    /*@ open registered_arc_owner::<&'long u32, std::alloc::Global>(t, _, h); @*/
    /*@ open arc_owner_context::<&'long u32>(w.ptr, h, t)(); @*/
    /*@ open [_]header_at(w.ptr.as_ptr() as pointer, h); @*/
    /*@ close arc_owner_context::<&'long u32>(w.ptr, h, t)(); @*/
    /*@ close registered_arc_owner::<&'long u32, std::alloc::Global>(t, Arc::<&'long u32, std::alloc::Global> { ptr: w.ptr, alloc: v.alloc }, h); @*/
    /*@ into_arc_owner::<&'long u32, std::alloc::Global>(t, Arc::<&'long u32, std::alloc::Global> { ptr: w.ptr, alloc: v.alloc }, h); @*/
    /*@ produce_type_interp::<&'long u32>(); @*/
    /*@ produce_type_interp::<&'short u32>(); @*/
    /*@ produce_type_interp::<std::alloc::Global>(); @*/
    /*@ produce_type_interp::<std::alloc::Global>(); @*/
    /*@ Arc_own_mono::<&'long u32, &'short u32, std::alloc::Global, std::alloc::Global>(); @*/
    /*@ leak type_interp::<&'long u32>(); @*/
    /*@ leak type_interp::<&'short u32>(); @*/
    /*@ leak type_interp::<std::alloc::Global>(); @*/
    /*@ leak type_interp::<std::alloc::Global>(); @*/
    /*@ open <Arc<&'short u32, std::alloc::Global>>.own(t, ?narrowed); @*/
    /*@ publish_owner::<&'short u32>(t, narrowed.ptr.as_ptr()); @*/
    /*@ open strong_handle::<&'short u32>(narrowed.ptr.as_ptr() as pointer, t); @*/
    /*@ open exists::<header_ticket>(?nh); @*/
    /*@ open [_]header_at(narrowed.ptr.as_ptr() as pointer, nh); @*/
    /*@ open [_]heap_payload_view::<&'short u32>(t, narrowed.ptr.as_ptr() as pointer, heap_payload_site(nh)); @*/
    /*@ close exists::<header_ticket>(nh); @*/
    /*@ close strong_handle::<&'short u32>(narrowed.ptr.as_ptr() as pointer, t); @*/
    /*@ published_owner::<&'short u32>(t, narrowed.ptr.as_ptr()); @*/
    /*@ close <Arc<&'short u32, std::alloc::Global>>.own(t, narrowed); @*/
    /*@ split_exclusive_arc('a, t, this); @*/
    /*@ close exists::<std::ptr::NonNull<ArcInner<&'short u32>>>(v.ptr); @*/
    /*@ close exists::<option<private_header>>(none); @*/
    /*@ close mutable_heap_origin::<&'short u32>('a, v.ptr.as_ptr()); @*/
    /*@ leak mutable_heap_origin::<&'short u32>('a, v.ptr.as_ptr()); @*/
    let r: &mut &'short u32 = unsafe { Arc::get_mut_unchecked(this) };
    *r = short_ref;
}

// Negative control: exact stdlib doc UB example #3 — `x: Arc<&'long u32>` paired with a
// covariantly narrowed clone `y: Arc<&'short u32>` on the same allocation (`strong == 2`,
// differing inner lifetimes). Even with `mutable_heap_origin`'s `none` branch supplied,
// `get_mut_unchecked` rejects the call for missing `full_borrow`.
#[cfg(arc_heap_proof)]
unsafe fn check_get_mut_unchecked_cross_lifetime_clone<'a, 'long: 'short, 'short>(
    this: &'a mut Arc<&'short u32, Global>,
    _peer: Arc<&'long u32, Global>,
    short_ref: &'short u32,
)
/*@ req thread_token(?t) &*& close_full_borrow_token_strong_('a, Arc_full_borrow_content::<&'short u32, std::alloc::Global>(t, this), ?q) &*&
        *this |-> ?v &*& exists::<header_ticket>(?h) &*&
        <Arc<&'long u32, std::alloc::Global>>.own(t, ?peer) &*& peer == _peer &*&
        registered_arc_owner::<&'long u32, std::alloc::Global>(t, Arc::<&'long u32, std::alloc::Global> { ptr: peer.ptr, alloc: v.alloc }, h) &*&
        heap_header(h) == true &*& v == Arc::<&'short u32, std::alloc::Global> { ptr: upcast(peer.ptr), alloc: upcast(v.alloc) } &*&
        is_subtype_of::<&'long u32, &'short u32>() == true &*& is_subtype_of::<std::alloc::Global, std::alloc::Global>() == true &*&
        <&'short u32>.own(t, short_ref); @*/
/*@ ens thread_token(t) &*& [q]lifetime_token('a); @*/
//@ on_unwind_ens false;
{
    /*@ open exists::<header_ticket>(h); @*/
    /*@ open registered_arc_owner::<&'long u32, std::alloc::Global>(t, _, h); @*/
    /*@ open arc_owner_context::<&'long u32>(peer.ptr, h, t)(); @*/
    /*@ open [_]header_at(peer.ptr.as_ptr() as pointer, h); @*/
    /*@ close arc_owner_context::<&'long u32>(peer.ptr, h, t)(); @*/
    /*@ close registered_arc_owner::<&'long u32, std::alloc::Global>(t, Arc::<&'long u32, std::alloc::Global> { ptr: peer.ptr, alloc: v.alloc }, h); @*/
    /*@ into_arc_owner::<&'long u32, std::alloc::Global>(t, Arc::<&'long u32, std::alloc::Global> { ptr: peer.ptr, alloc: v.alloc }, h); @*/
    /*@ produce_type_interp::<&'long u32>(); @*/
    /*@ produce_type_interp::<&'short u32>(); @*/
    /*@ produce_type_interp::<std::alloc::Global>(); @*/
    /*@ produce_type_interp::<std::alloc::Global>(); @*/
    /*@ Arc_own_mono::<&'long u32, &'short u32, std::alloc::Global, std::alloc::Global>(); @*/
    /*@ leak type_interp::<&'long u32>(); @*/
    /*@ leak type_interp::<&'short u32>(); @*/
    /*@ leak type_interp::<std::alloc::Global>(); @*/
    /*@ leak type_interp::<std::alloc::Global>(); @*/
    /*@ open <Arc<&'short u32, std::alloc::Global>>.own(t, ?narrowed); @*/
    /*@ publish_owner::<&'short u32>(t, narrowed.ptr.as_ptr()); @*/
    /*@ open strong_handle::<&'short u32>(narrowed.ptr.as_ptr() as pointer, t); @*/
    /*@ open exists::<header_ticket>(?nh); @*/
    /*@ open [_]header_at(narrowed.ptr.as_ptr() as pointer, nh); @*/
    /*@ open [_]heap_payload_view::<&'short u32>(t, narrowed.ptr.as_ptr() as pointer, heap_payload_site(nh)); @*/
    /*@ close exists::<header_ticket>(nh); @*/
    /*@ close strong_handle::<&'short u32>(narrowed.ptr.as_ptr() as pointer, t); @*/
    /*@ published_owner::<&'short u32>(t, narrowed.ptr.as_ptr()); @*/
    /*@ close <Arc<&'short u32, std::alloc::Global>>.own(t, narrowed); @*/
    /*@ split_exclusive_arc('a, t, this); @*/
    /*@ close exists::<std::ptr::NonNull<ArcInner<&'short u32>>>(v.ptr); @*/
    /*@ close exists::<option<private_header>>(none); @*/
    /*@ close mutable_heap_origin::<&'short u32>('a, v.ptr.as_ptr()); @*/
    /*@ leak mutable_heap_origin::<&'short u32>('a, v.ptr.as_ptr()); @*/
    let r: &mut &'short u32 = unsafe { Arc::get_mut_unchecked(this) };
    *r = short_ref;
}
