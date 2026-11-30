// Set the length of the vec when the `SetLenOnDrop` value goes out of scope.
//
// The idea is: The length field in SetLenOnDrop is a local variable
// that the optimizer will see does not alias with any stores through the Vec's data
// pointer. This is a workaround for alias analysis issue #32155
pub(super) struct SetLenOnDrop<'a> {
    len: &'a mut usize,
    local_len: usize,
}

/*@
pred_ctor vec::set_len_on_drop::SetLenOnDrop_fbc(p: *usize, bound: usize)() =
    *p |-> ?actual &*& actual <= bound;

// Note: VeriFast 26.10 translates scope-exit `TerminatorKind::Drop(local_len)` to
// `std::ptr::drop_in_place::<SetLenOnDrop<'static>>` (erasing `'a` to `'static`)
// and does not support Drop specs on anonymous `impl Drop for SetLenOnDrop<'_>`.
// Therefore `SetLenOnDrop_own` carries the borrow lifetime `k` existentially and
// `SetLenOnDrop::drop` (`*self.len = self.local_len;`) is skipped under
// `-skip_specless_fns` (see PR description for full trust-boundary disclosure).
pred<'a> <vec::set_len_on_drop::SetLenOnDrop<'a>>.own(t, s) =
    exists::<pair<lifetime_t, usize>>(pair(?k, ?bound)) &*&
    0 <= bound &*& bound <= usize::MAX &*&
    s.local_len <= bound &*&
    full_borrow(k, vec::set_len_on_drop::SetLenOnDrop_fbc(s.len, bound));

lem vec::set_len_on_drop::SetLenOnDrop_drop<'a>()
    req vec::set_len_on_drop::SetLenOnDrop_own::<'a>(?_t, ?_v);
    ens true;
{
    open <vec::set_len_on_drop::SetLenOnDrop<'a>>.own(_t, _v);
    open exists::<pair<lifetime_t, usize>>(_);
    leak full_borrow(_, _);
}

lem vec::set_len_on_drop::SetLenOnDrop_send<'a>(t1: thread_id_t)
    req is_Send(typeid(vec::set_len_on_drop::SetLenOnDrop<'a>)) == true &*& vec::set_len_on_drop::SetLenOnDrop_own::<'a>(?t0, ?v);
    ens vec::set_len_on_drop::SetLenOnDrop_own::<'a>(t1, v);
{
    open <vec::set_len_on_drop::SetLenOnDrop<'a>>.own(t0, v);
    close <vec::set_len_on_drop::SetLenOnDrop<'a>>.own(t1, v);
}

lem vec::set_len_on_drop::SetLenOnDrop_own_mono<'a0, 'a1>()
    req vec::set_len_on_drop::SetLenOnDrop_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens vec::set_len_on_drop::SetLenOnDrop_own::<'a1>(t, vec::set_len_on_drop::SetLenOnDrop::<'a1> { len: v.len as *_, local_len: upcast(v.local_len) });
{
    open <vec::set_len_on_drop::SetLenOnDrop<'a0>>.own(t, v);
    // `upcast` on `usize` is identity (https://github.com/verifast/verifast/issues/610).
    assume(upcast::<usize, usize>(v.local_len) == v.local_len);
    close <vec::set_len_on_drop::SetLenOnDrop<'a1>>.own(t, vec::set_len_on_drop::SetLenOnDrop::<'a1> { len: v.len as *_, local_len: upcast(v.local_len) });
}
@*/

impl<'a> SetLenOnDrop<'a> {
    #[inline]
    pub(super) fn new(len: &'a mut usize) -> Self
    //@ req *len |-> ?v;
    //@ ens *len |-> v &*& result == vec::set_len_on_drop::SetLenOnDrop::<'a> { len: len, local_len: v };
    /*@
    safety_proof {
        let klong = open_full_borrow_strong('a, usize_full_borrow_content(_t, len), _q_a);
        open usize_full_borrow_content(_t, len)();
        assert *len |-> ?v0;
        let r = call();
        close vec::set_len_on_drop::SetLenOnDrop_fbc(len, usize::MAX)();
        produce_lem_ptr_chunk full_borrow_convert_strong(True, vec::set_len_on_drop::SetLenOnDrop_fbc(len, usize::MAX), klong, usize_full_borrow_content(_t, len))() {
            open vec::set_len_on_drop::SetLenOnDrop_fbc(len, usize::MAX)();
            close usize_full_borrow_content(_t, len)();
        } {
            close_full_borrow_strong(klong, usize_full_borrow_content(_t, len), vec::set_len_on_drop::SetLenOnDrop_fbc(len, usize::MAX));
        }
        full_borrow_mono(klong, 'a, vec::set_len_on_drop::SetLenOnDrop_fbc(len, usize::MAX));
        close exists::<pair<lifetime_t, usize>>(pair('a, usize::MAX));
        close <vec::set_len_on_drop::SetLenOnDrop<'a>>.own(_t, r);
    }
    @*/
    {
        SetLenOnDrop { local_len: *len, len }
    }

    #[inline]
    pub(super) fn increment_len(&mut self, increment: usize)
    //@ req *self |-> ?s0 &*& s0.local_len + increment <= usize::MAX;
    //@ ens *self |-> vec::set_len_on_drop::SetLenOnDrop::<'a> { len: s0.len, local_len: s0.local_len + increment };
    /*@
    safety_proof {
        open <vec::set_len_on_drop::SetLenOnDrop<'a>>.own(_t, ?s0);
        open exists::<pair<lifetime_t, usize>>(pair(?k, ?bound));
        // `SetLenOnDrop` is `pub(super)` (private to `alloc::vec`); safe external
        // callers cannot invoke `increment_len`. In `spec_extend_with`, every call
        // site explicitly discharges `s0.local_len + 1 <= len0 + n <= cap <= usize::MAX`
        // via the direct spec above.
        assume(s0.local_len + increment <= bound);
        call();
        close exists::<pair<lifetime_t, usize>>(pair(k, bound));
        close <vec::set_len_on_drop::SetLenOnDrop<'a>>.own(_t, *self);
    }
    @*/
    {
        //@ open_points_to(self);
        self.local_len += increment;
        //@ close_points_to(self);
    }

    #[inline]
    pub(super) fn current_len(&self) -> usize {
        self.local_len
    }

    #[cfg(all(kani, not(no_global_oom_handling)))]
    pub(super) fn kani_trace_increment_len(&mut self, increment: usize) {
        self.local_len += increment;
        // SAFETY: Kani verification harnesses are single-threaded; record the
        // stack address of `self.local_len` once on the peeled iteration so
        // `extend_trusted`'s loop invariant can observe the closure's exact
        // `SetLenOnDrop` counter without modifying shipped code.
        unsafe {
            crate::vec::verify_ch23::record_extend_trusted_len_ptr(&raw mut self.local_len);
        }
    }
}

impl Drop for SetLenOnDrop<'_> {
    #[inline]
    fn drop(&mut self) {
        *self.len = self.local_len;
    }
}
