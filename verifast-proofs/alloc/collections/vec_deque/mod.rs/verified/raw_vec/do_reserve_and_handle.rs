{
    #[cold]
    unsafe fn do_reserve_and_handle<A: Allocator>(
        slf: &mut RawVecInner<A>,
        len: usize,
        additional: usize,
        elem_layout: Layout,
    )
    /*@
    req thread_token(currentThread) &*& *slf |-> ?self0 &*&
        RawVecInner(currentThread, self0, elem_layout, ?id, ?ptr0, ?cap0) &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        array_at_lft_(id.lft, ptr0, cap0 * elem_layout.size(), ?before) &*& cap0 < len + additional;
    @*/
    /*@
    ens thread_token(currentThread) &*& *slf |-> ?self1 &*&
        RawVecInner(currentThread, self1, elem_layout, id, ?ptr1, ?cap1) &*&
        array_at_lft_(id.lft, ptr1, cap1 * elem_layout.size(), ?after) &*&
        take(length(before), after) == before &*& cap0 < cap1 &*& len + additional <= cap1;
    @*/
    {
        // SAFETY: Precondition passed to caller
        if let Err(err) = unsafe { slf.grow_amortized(len, additional, elem_layout) } {
            handle_error(err);
        }
    }

    do_reserve_and_handle(self, len, additional, elem_layout);
}
