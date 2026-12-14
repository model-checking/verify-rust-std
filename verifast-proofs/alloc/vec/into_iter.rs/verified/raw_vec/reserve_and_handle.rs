{
        #[cold]
        unsafe fn do_reserve_and_handle<A: Allocator>(
            slf: &mut RawVecInner<A>,
            len: usize,
            additional: usize,
            elem_layout: Layout,
        )
        /*@
        req thread_token(currentThread) &*& elem_layout.size() % elem_layout.align() == 0 &*&
            *slf |-> ?before &*& RawVecInner(currentThread, before, elem_layout, ?id, ?p, ?cap) &*&
            array_at_lft_(id.lft, p, cap * elem_layout.size(), ?bytes) &*& cap < len + additional;
        @*/
        /*@
        ens thread_token(currentThread) &*& *slf |-> ?after &*&
            RawVecInner(currentThread, after, elem_layout, id, ?p1, ?cap1) &*&
            array_at_lft_(id.lft, p1, cap1 * elem_layout.size(), ?bytes1) &*&
            take(length(bytes), bytes1) == bytes &*& cap < cap1 &*& len + additional <= cap1;
        @*/
        /*@
        on_unwind_ens thread_token(currentThread) &*& *slf |-> ?after &*&
            RawVecInner(currentThread, after, elem_layout, id, p, cap) &*&
            array_at_lft_(id.lft, p, cap * elem_layout.size(), bytes);
        @*/
        {
            // SAFETY: Precondition passed to caller
            if let Err(err) = unsafe { slf.grow_amortized(len, additional, elem_layout)/*@~unwind { restore_grow_error(slf); } @*/ } {
                //@ restore_grow_error(slf);
                handle_error(err);
            }
        }
        unsafe { do_reserve_and_handle(self, len, additional, elem_layout); }
}
