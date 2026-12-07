// Checked in the production Arc module with the private guard and its real methods.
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
