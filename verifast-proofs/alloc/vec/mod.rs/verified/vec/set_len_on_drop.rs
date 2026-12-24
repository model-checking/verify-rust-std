// Set the length of the vec when the `SetLenOnDrop` value goes out of scope.
//
// The idea is: The length field in SetLenOnDrop is a local variable
// that the optimizer will see does not alias with any stores through the Vec's data
// pointer. This is a workaround for alias analysis issue #32155
pub(super) struct SetLenOnDrop<'a> {
    len: &'a mut usize,
    local_len: usize,
}

//@ pred<'a> <vec::set_len_on_drop::SetLenOnDrop<'a>>.own(t, g) = full_borrow('a, usize_full_borrow_content(t, g.len));

//@ use vec::set_len_on_drop::{SetLenOnDrop, SetLenOnDrop_own, SetLenOnDrop_share, SetLenOnDrop_full_borrow_content};

/*@
pred<'a> <vec::set_len_on_drop::SetLenOnDrop<'a>>.share(k, t, l) =
    [_]points_to_shared(k, l, ?g);

lem vec::set_len_on_drop::SetLenOnDrop_share_mono<'a>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *SetLenOnDrop<'a>)
    req lifetime_inclusion(k1, k) == true &*& [_]SetLenOnDrop_share::<'a>(k, t, l);
    ens [_]SetLenOnDrop_share::<'a>(k1, t, l);
{
    open SetLenOnDrop_share::<'a>(k, t, l);
    open points_to_shared(k, l, ?g);
    frac_borrow_mono(k, k1, mk_points_to(l, g));
    close points_to_shared(k1, l, g);
    leak points_to_shared(k1, l, g);
    close SetLenOnDrop_share::<'a>(k1, t, l);
    leak SetLenOnDrop_share::<'a>(k1, t, l);
}

lem vec::set_len_on_drop::SetLenOnDrop_share_full<'a>(k: lifetime_t, t: thread_id_t, l: *SetLenOnDrop<'a>)
    req atomic_mask(MaskTop) &*& full_borrow(k, SetLenOnDrop_full_borrow_content::<'a>(t, l)) &*& [?q]lifetime_token(k);
    ens atomic_mask(MaskTop) &*& [_]SetLenOnDrop_share::<'a>(k, t, l) &*& [q]lifetime_token(k);
{
    open_full_borrow_strong_m_(k, SetLenOnDrop_full_borrow_content::<'a>(t, l));
    open SetLenOnDrop_full_borrow_content::<'a>(t, l)();
    close_points_to(l);
    let g = *l;
    close mk_points_to::<SetLenOnDrop<'a>>(l, g)();
    {
        pred Restore() = SetLenOnDrop_own::<'a>(t, g);
        close Restore();
        produce_lem_ptr_chunk restore_full_borrow_(Restore, mk_points_to(l, g), SetLenOnDrop_full_borrow_content::<'a>(t, l))() {
            open Restore();
            open mk_points_to::<SetLenOnDrop<'a>>(l, g)();
            open_points_to(l);
            close SetLenOnDrop_full_borrow_content::<'a>(t, l)();
        } {
            close_full_borrow_strong_m_();
        }
    }
    full_borrow_into_frac_m(k, mk_points_to(l, g));
    close points_to_shared(k, l, g);
    leak points_to_shared(k, l, g);
    close SetLenOnDrop_share::<'a>(k, t, l);
    leak SetLenOnDrop_share::<'a>(k, t, l);
}

lem vec::set_len_on_drop::init_ref_SetLenOnDrop<'a>(l: *SetLenOnDrop<'a>)
    req atomic_mask(Nlft) &*& ref_init_perm(l, ?src) &*& [_]SetLenOnDrop_share::<'a>(?k, ?t, src) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]SetLenOnDrop_share::<'a>(k, t, l) &*& [_]frac_borrow(k, ref_initialized_(l));
{
    open SetLenOnDrop_share::<'a>(k, t, src);
    open points_to_shared(k, src, ?g);
    open_frac_borrow_for_init_ref_lemma(mk_points_to(src, g), q);
    open [?f]mk_points_to::<SetLenOnDrop<'a>>(src, g)();
    init_ref_readonly(l, 1/2);
    close [f/2]mk_points_to::<SetLenOnDrop<'a>>(l, g)();
    {
        pred Restore() = ref_readonly_end_token(l, src, f/2) &*& [f/2](*src |-> g);
        close Restore();
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<SetLenOnDrop<'a>>(Restore, f, mk_points_to(l, g), l, mk_points_to(src, g))() {
            open Restore();
            open [f/2]mk_points_to::<SetLenOnDrop<'a>>(l, g)();
            end_ref_readonly(l);
            close [f]mk_points_to::<SetLenOnDrop<'a>>(src, g)();
        } {
            close_frac_borrow_for_init_ref_lemma::<SetLenOnDrop<'a>>();
        }
    }
    close points_to_shared(k, l, g);
    leak points_to_shared(k, l, g);
    close SetLenOnDrop_share::<'a>(k, t, l);
    leak SetLenOnDrop_share::<'a>(k, t, l);
}

lem vec::set_len_on_drop::SetLenOnDrop_own_mono<'a0, 'a1>()
    req vec::set_len_on_drop::SetLenOnDrop_own::<'a0>(?t, ?g) &*& lifetime_inclusion('a1, 'a0) == true;
    ens vec::set_len_on_drop::SetLenOnDrop_own::<'a1>(t, vec::set_len_on_drop::SetLenOnDrop::<'a1> { len: g.len, local_len: upcast(g.local_len) });
{
    open vec::set_len_on_drop::SetLenOnDrop_own::<'a0>(t, g);
    full_borrow_mono('a0, 'a1, usize_full_borrow_content(t, g.len));
    close vec::set_len_on_drop::SetLenOnDrop_own::<'a1>(t, vec::set_len_on_drop::SetLenOnDrop::<'a1> { len: g.len, local_len: upcast(g.local_len) });
}

lem vec::set_len_on_drop::SetLenOnDrop_send<'a>(t1: thread_id_t)
    req vec::set_len_on_drop::SetLenOnDrop_own::<'a>(?t0, ?g);
    ens vec::set_len_on_drop::SetLenOnDrop_own::<'a>(t1, g);
{
    open vec::set_len_on_drop::SetLenOnDrop_own::<'a>(t0, g);
    produce_lem_ptr_chunk implies(usize_full_borrow_content(t0, g.len), usize_full_borrow_content(t1, g.len))() {
        open usize_full_borrow_content(t0, g.len)();
        close usize_full_borrow_content(t1, g.len)();
    } {
        produce_lem_ptr_chunk implies(usize_full_borrow_content(t1, g.len), usize_full_borrow_content(t0, g.len))() {
            open usize_full_borrow_content(t1, g.len)();
            close usize_full_borrow_content(t0, g.len)();
        } {
            full_borrow_implies('a, usize_full_borrow_content(t0, g.len), usize_full_borrow_content(t1, g.len));
        }
    }
    close vec::set_len_on_drop::SetLenOnDrop_own::<'a>(t1, g);
}
@*/

impl<'a> SetLenOnDrop<'a> {
    #[inline]
    pub(super) fn new(len: &'a mut usize) -> Self
    //@ req *len |-> ?n;
    //@ ens *len |-> n &*& result.len == len &*& result.local_len == n;
    /*@
    safety_proof {
        open_full_borrow(_q_a, 'a, usize_full_borrow_content(_t, len));
        open usize_full_borrow_content(_t, len)();
        let g = call();
        close usize_full_borrow_content(_t, len)();
        close_full_borrow(usize_full_borrow_content(_t, len));
        close SetLenOnDrop_own::<'a>(_t, g);
    }
    @*/
    {
        SetLenOnDrop { local_len: *len, len }
    }

    #[inline]
    pub(super) fn increment_len(&mut self, increment: usize) {
        // Kani-only hook to record the guard's local length slot for unbounded loop contracts.
        #[cfg(kani)]
        crate::vec::verify::observe_set_len_on_drop(&mut self.local_len);
        self.local_len += increment;
    }

    #[inline]
    pub(super) fn current_len(&self) -> usize
    //@ req [?f](*self).local_len |-> ?n;
    //@ ens [f](*self).local_len |-> n &*& result == n;
    /*@
    safety_proof {
        open [_]SetLenOnDrop_share::<'a>(?k, _t, self);
        open [_]points_to_shared(k, self, ?g);
        assert [?q]lifetime_token(k);
        open_frac_borrow(k, mk_points_to(self, g), q);
        open [?f]mk_points_to::<SetLenOnDrop<'a>>(self, g)();
        open_points_to(self);
        call();
        close_points_to(self, f);
        close [f]mk_points_to::<SetLenOnDrop<'a>>(self, g)();
        close_frac_borrow(f, mk_points_to(self, g));
    }
    @*/
    {
        self.local_len
    }
}

impl Drop for SetLenOnDrop<'_> {
    #[inline]
    fn drop(&mut self) {
        *self.len = self.local_len;
    }
}
