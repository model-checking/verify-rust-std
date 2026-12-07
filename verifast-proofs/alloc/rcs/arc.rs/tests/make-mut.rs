// Exercise the private result contract at a real generic call site.
unsafe fn check_cloned_arc<'a, T: ?Sized + CloneToUninit, A: Allocator>(value: &'a T, alloc: A) -> Arc<T, A>
/*@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, ref_initialized_(value)) &*& [_](<T>.share)('a, t, value) &*& <A>.own(t, alloc); @*/
/*@ ens thread_token(t) &*& [q]lifetime_token('a) &*& unpublished_arc::<T, A>(t, result) &*& exists::<bool>(false); @*/
/*@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& exists::<bool>(?early) &*& if early { no_allocation_state()() } else { true }; @*/
{
    /*@ close keep_private_header(value as pointer, true); @*/
    Arc::clone_from_ref_in/*@::<T, A, 'a>@*/(value, alloc)
}

// The caller has stored the return of clone_from_ref_in in its receiver.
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
