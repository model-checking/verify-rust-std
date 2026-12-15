/*@
lem valid_u8_suffix(p: *u8,n: usize,start: usize)
    req slice_ptr_valid::<u8>(p,n) == true &*& 0 <= n &*& 0 <= start &*& start <= n &*& pointer_within_limits(p) == true &*& pointer_within_limits(p+n) == true;
    ens slice_ptr_valid::<u8>(p+start,n-start) == true;
{
    assert std::mem::size_of::<u8>() == 1;
    assert std::mem::align_of::<u8>() == 1;
    assert 0 <= p as usize;
    assert 0 < p as usize;
    assert (p+start) as usize == p as usize+start;
    assert (p+start) as usize != 0;
    div_rem_nonneg((p+start) as usize,1);
    assert (p+start) as usize % 1 == 0;
    assert n-start <= isize::MAX;
    assert pointer_within_limits(p+start) == true;
    assert pointer_within_limits(p+start+(n-start)) == true;
}

pred_ctor exact_half_byte(p: *u8, value: u8)(;) = [1/2](*p |-> value);

pred exact_value_share(k: lifetime_t, p: *u8, n: usize, vs: list<u8>) =
    n == length(vs) &*& if n == 0 { vs == nil } else {
        vs == cons(head(vs), tail(vs)) &*&
        [_]frac_borrow(k, exact_half_byte(p, head(vs))) &*&
        [_]exact_value_share(k, p + 1, n - 1, tail(vs))
    };

pred exact_byte_recovery(k: lifetime_t, t: thread_id_t, p: *u8, n: usize, vs: list<u8>) =
    0 <= n &*& pointer_within_limits(p) == true &*& n == length(vs) &*&
    if n == 0 { vs == nil } else {
        vs == cons(head(vs), tail(vs)) &*&
        borrow_end_token(k, scaledp(1/2, u8_full_borrow_content(t, p))) &*&
        borrow_end_token(k, exact_half_byte(p, head(vs))) &*&
        exact_byte_recovery(k, t, p + 1, n - 1, tail(vs))
    };

lem borrow_exact_bytes_m(k: lifetime_t, t: thread_id_t, p: *u8, n: usize)
    req p[..n] |-> ?vs &*& atomic_mask(MaskTop);
    ens atomic_mask(MaskTop) &*& [_]array_share::<u8>(k, t, p, n) &*&
        [_]exact_value_share(k, p, n, vs) &*& exact_byte_recovery(k, t, p, n, vs);
{
    open array(p, n, vs);
    if n > 0 {
        borrow_exact_bytes_m(k, t, p + 1, n - 1);
        close [1/2]u8_full_borrow_content(t, p)();
        close scaledp(1/2, u8_full_borrow_content(t, p))();
        borrow_m(k, scaledp(1/2, u8_full_borrow_content(t, p)));
        full_borrow_into_frac_m(k, scaledp(1/2, u8_full_borrow_content(t, p)));
        frac_borrow_implies_scaled(k, 1/2, u8_full_borrow_content(t, p));
        close u8_share(k, t, p);
        leak u8_share(k, t, p);
        close exact_half_byte(p, head(vs))();
        borrow_m(k, exact_half_byte(p, head(vs)));
        full_borrow_into_frac_m(k, exact_half_byte(p, head(vs)));
    }
    close array_share::<u8>(k, t, p, n);
    leak array_share::<u8>(k, t, p, n);
    close exact_value_share(k, p, n, vs);
    leak exact_value_share(k, p, n, vs);
    close exact_byte_recovery(k, t, p, n, vs);
}

lem recover_exact_bytes_m(k: lifetime_t, t: thread_id_t, p: *u8, n: usize)
    req exact_byte_recovery(k, t, p, n, ?vs) &*& atomic_mask(MaskTop) &*& [_]lifetime_dead_token(k);
    ens atomic_mask(MaskTop) &*& p[..n] |-> vs;
{
    open exact_byte_recovery(k, t, p, n, vs);
    if n > 0 {
        borrow_end_m(k, scaledp(1/2, u8_full_borrow_content(t, p)));
        open scaledp(1/2, u8_full_borrow_content(t, p))();
        open [1/2]u8_full_borrow_content(t, p)();
        borrow_end_m(k, exact_half_byte(p, head(vs)));
        open exact_half_byte(p, head(vs))();
        merge_fractions points_to::<u8>(p, _);
        assert *p |-> head(vs);
        recover_exact_bytes_m(k, t, p + 1, n - 1);
    }
    close array(p, n, vs);
}

pred_ctor owned_bytes(p: *u8, n: usize, bytes: list<u8>)() = p[..n] |-> bytes;
pred_ctor shared_bytes(k: lifetime_t, t: thread_id_t, p: *u8, n: usize, bytes: list<u8>)() =
    [_]array_share::<u8>(k, t, p, n) &*& [_]exact_value_share(k, p, n, bytes) &*&
    exact_byte_recovery(k, t, p, n, bytes);


@*/
//@ use std::option::Option;
/*@
lem byte_owners(bytes: list<u8>, t: thread_id_t)
    req true;
    ens foreach(bytes, own::<u8>(t));
{
    match bytes {
        nil => { close foreach(nil, own::<u8>(t)); }
        cons(b, tail) => {
            byte_owners(tail, t);
            close u8_own(t, b);
            close own::<u8>(t)(b);
            close foreach(bytes, own::<u8>(t));
        }
    }
}
@*/
/*@
pred round_read_phase(active: bool) = true;
pred round_tail_phase(active: bool, start: usize) = true;
pred_ctor round_recover_input(k: lifetime_t,t: thread_id_t,p: *u8,n: usize,vs: list<u8>)() =
    exact_byte_recovery(k,t,p,n,vs) &*& [_]lifetime_dead_token(k);
lem finish_round_read(k: lifetime_t,t: thread_id_t,p: *u8,n: usize)
    nonghost_callers_only
    req lifetime_token(k) &*& exact_byte_recovery(k,t,p,n,?vs);
    ens p[..n] |-> vs;
{
    end_lifetime(k);
    close round_recover_input(k,t,p,n,vs)();
    produce_lem_ptr_chunk atomic_block(round_recover_input(k,t,p,n,vs),owned_bytes(p,n,vs))() {
        open round_recover_input(k,t,p,n,vs)();
        recover_exact_bytes_m(k,t,p,n);
        close owned_bytes(p,n,vs)();
    } { perform_atomically(); }
    open owned_bytes(p,n,vs)();
}
@*/
fn find_last__VeriFast_wrapper<'r,P>(d: &'r [u8], predicate: P) -> Option<usize>
where P: FnMut(&'r u8) -> bool + Copy,
/*@ req thread_token(?t) &*& [?q]lifetime_token('r) &*& [_]slice_share::<u8>()('r,t,d) &*& <P>.own(t,predicate); @*/
/*@ ens thread_token(t) &*& [q]lifetime_token('r) &*& <std::option::Option<usize>>.own(t,result); @*/
/*@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('r); @*/
/*@ unwind_cleanup {
    leak <std::slice::Iter<'r,u8>>.own(t,_);
} @*/
{
    let mut it = d.iter/*@::<u8,'r>@*/();
    let result = it.rposition(predicate);
    //@ leak <std::slice::Iter<'r,u8>>.own(t,_);
    result
}

unsafe fn raw_is_empty__VeriFast_wrapper<'a>(d: &'a [u8]) -> bool
/*@ req thread_token(?t) &*& slice_ptr_valid::<u8>(d as *u8,d.len()) == true &*& (d as *u8)[..d.len()] |-> ?vs; @*/
/*@ ens thread_token(t) &*& (d as *u8)[..d.len()] |-> vs &*& result == (d.len() == 0); @*/
/*@ on_unwind_ens false; @*/
{
    //@ let read_k = begin_lifetime();
    //@ close owned_bytes(d as *u8,d.len(),vs)();
    /*@
    produce_lem_ptr_chunk atomic_block(owned_bytes(d as *u8,d.len(),vs),shared_bytes(read_k,t,d as *u8,d.len(),vs))() {
        open owned_bytes(d as *u8,d.len(),vs)();
        borrow_exact_bytes_m(read_k,t,d as *u8,d.len());
        close shared_bytes(read_k,t,d as *u8,d.len(),vs)();
    } { perform_atomically(); }
    @*/
    //@ open shared_bytes(read_k,t,d as *u8,d.len(),vs)();
    //@ assert [?share_f]array_share::<u8>(read_k,t,d as *u8,d.len());
    //@ close [share_f]slice_share::<u8>()(read_k,t,d);
    let result;
    {
        //@ let_lft 'r = read_k;
        //@ close exists::<bool>(false);
        result = d.is_empty/*@::<u8,'r>@*/();
    }
    //@ merge_fractions lifetime_token(read_k);
    //@ finish_round_read(read_k,t,d as *u8,d.len());
    result
}

/*@
pred round_unwind_pending(t: thread_id_t,p: *u8,n: usize,active: bool,k: lifetime_t) =
    if active { exact_byte_recovery(k,t,p,n,?vs) } else { p[..n] |-> ?vs };
lem finish_round_unwind(t: thread_id_t,p: *u8,n: usize)
    nonghost_callers_only
    req round_unwind_pending(t,p,n,?active,?k) &*& if active { lifetime_token(k) } else { true };
    ens p[..n] |-> ?bytes;
{
    open round_unwind_pending(t,p,n,active,k);
    if active { finish_round_read(k,t,p,n); }
}
@*/

pub fn round_up<'a>(d: &'a mut [u8]) -> Option<u8>
/*@ req thread_token(?t) &*& slice_ptr_valid::<u8>(d as *u8,d.len()) == true &*& (d as *u8)[..d.len()] |-> ?vs; @*/
/*@ ens thread_token(t) &*& (d as *u8)[..d.len()] |-> ?ws; @*/
/*@ on_unwind_ens thread_token(t) &*& round_unwind_pending(t,d as *u8,d.len(),?pending_active,?pending_k) &*& if pending_active { lifetime_token(pending_k) } else { true }; @*/
/*@ unwind_cleanup {
    assert round_read_phase(?active);
    open round_read_phase(active);
    assert round_tail_phase(?tail_active,?tail_start);
    open round_tail_phase(tail_active,tail_start);
    if tail_active { array_join(d as *u8); }
    if active {
        assert exact_byte_recovery(?cleanup_read_k,t,d as *u8,d.len(),_);
        close round_unwind_pending(t,d as *u8,d.len(),true,cleanup_read_k);
    } else {
        close round_unwind_pending(t,d as *u8,d.len(),false,'static);
    }
} @*/
/*@ safety_proof {
    open_full_borrow(_q_a,'a,slice_full_borrow_content::<u8>(_t,d));
    open slice_full_borrow_content::<u8>(_t,d)();
    assert (d as *u8)[..d.len()] |-> ?initial_values;
    leak foreach(initial_values,own::<u8>(_t));
    let outcome = call();
    match outcome { returning(ignored_ret) => {} unwinding => { finish_round_unwind(_t,d as *u8,d.len()); } }
    assert (d as *u8)[..d.len()] |-> ?final_values;
    byte_owners(final_values,_t);
    close slice_full_borrow_content::<u8>(_t,d)();
    close_full_borrow(slice_full_borrow_content::<u8>(_t,d));
    leak full_borrow('a,slice_full_borrow_content::<u8>(_t,d));
    match outcome { returning(ret) => {
        match ret { Option::None => {} Option::Some(b) => { close u8_own(_t,b); } }
        close std::option::Option_own::<u8>()(_t,ret);
    } unwinding => {} }
} @*/
{
    //@ close round_read_phase(true);
    //@ close round_tail_phase(false,0);
    //@ close_closure_own::<{closure 0}>(t);
    //@ let round_read_k = begin_lifetime();
    //@ close owned_bytes(d as *u8,d.len(),vs)();
    /*@
    produce_lem_ptr_chunk atomic_block(owned_bytes(d as *u8,d.len(),vs),shared_bytes(round_read_k,t,d as *u8,d.len(),vs))() {
        open owned_bytes(d as *u8,d.len(),vs)();
        borrow_exact_bytes_m(round_read_k,t,d as *u8,d.len());
        close shared_bytes(round_read_k,t,d as *u8,d.len(),vs)();
    } { perform_atomically(); }
    @*/
    //@ open shared_bytes(round_read_k,t,d as *u8,d.len(),vs)();
    //@ assert [?share_f]array_share::<u8>(round_read_k,t,d as *u8,d.len());
    //@ close [share_f]slice_share::<u8>()(round_read_k,t,d);
    let last_non_nine;
    {
        //@ let_lft 'r = round_read_k;
        last_non_nine = find_last__VeriFast_wrapper/*@::<'r,std_closure_<{closure 0}>>@*/(d,|c| {
        //@ assert [_]frac_borrow(?read_lft,u8_full_borrow_content(_t,c));
        //@ assert [?read_q]lifetime_token(read_lft);
        //@ let share_q = open_frac_borrow(read_lft,u8_full_borrow_content(_t,c),read_q);
        //@ open [share_q]u8_full_borrow_content(_t,c)();
        let value = *c;
        //@ close [share_q]u8_full_borrow_content(_t,c)();
        //@ close_frac_borrow(share_q,u8_full_borrow_content(_t,c));
        value == b'9'
        });
    }
    //@ assert exact_byte_recovery(?read_k,t,d as *u8,d.len(),vs);
    //@ open round_read_phase(true);
    //@ finish_round_read(read_k,t,d as *u8,d.len());
    //@ close round_read_phase(false);
    //@ open std::option::Option_own::<usize>()(t,last_non_nine);
    let result = match last_non_nine {
        Some(i) => {
            //@ open usize_own(t,i);
            //@ produce_limits(i);
            /*@ if i < d.len() {
                array_split(d as *u8,i);
                open array(d as *u8+i,d.len()-i,drop(i,vs));
            } @*/
            d[i] += 1;
            //@ assert *(d as *u8+i) |-> ?written_byte;
            //@ drop_n_plus_one(i,vs);
            //@ close array(d as *u8+i,d.len()-i,cons(written_byte,drop(i+1,vs)));
            //@ array_join(d as *u8);
            let tail = &mut d[i + 1..];
            //@ array_split(d as *u8,i+1);
            //@ open round_tail_phase(false,0);
            //@ close round_tail_phase(true,i+1);
            //@ valid_u8_suffix(d as *u8,d.len(),i+1);
            tail.fill(b'0');
            //@ array_join(d as *u8);
            //@ open round_tail_phase(true,i+1);
            //@ close round_tail_phase(false,0);
            None
        }
        None if unsafe { raw_is_empty__VeriFast_wrapper(d) } => Some(b'1'),
        None => {
            /*@ if 0 < d.len() {
                open array(d as *u8,d.len(),vs);
            } @*/
            d[0] = b'1';
            //@ close array(d as *u8,d.len(),cons(49,tail(vs)));
            let tail = &mut d[1..];
            //@ array_split(d as *u8,1);
            //@ open round_tail_phase(false,0);
            //@ close round_tail_phase(true,1);
            //@ valid_u8_suffix(d as *u8,d.len(),1);
            tail.fill(b'0');
            //@ array_join(d as *u8);
            //@ open round_tail_phase(true,1);
            //@ close round_tail_phase(false,0);
            Some(b'0')
        }
    };
    //@ open round_read_phase(false);
    //@ open round_tail_phase(false,0);
    result
}


pub fn round_up_storage__VeriFast_wrapper<'a>(d: &'a mut [u8]) -> Option<u8>
/*@ req thread_token(?t) &*& slice_ptr_valid::<u8>(d as *u8,d.len()) == true &*& (d as *u8)[..d.len()] |-> ?vs; @*/
/*@ ens thread_token(t) &*& (d as *u8)[..d.len()] |-> ?ws; @*/
/*@ on_unwind_ens thread_token(t) &*& (d as *u8)[..d.len()] |-> ?unwind_bytes; @*/
/*@ unwind_cleanup { finish_round_unwind(t,d as *u8,d.len()); } @*/
/*@ safety_proof {
    open_full_borrow(_q_a,'a,slice_full_borrow_content::<u8>(_t,d));
    open slice_full_borrow_content::<u8>(_t,d)();
    assert (d as *u8)[..d.len()] |-> ?initial_values;
    leak foreach(initial_values,own::<u8>(_t));
    let outcome = call();
    assert (d as *u8)[..d.len()] |-> ?final_values;
    byte_owners(final_values,_t);
    close slice_full_borrow_content::<u8>(_t,d)();
    close_full_borrow(slice_full_borrow_content::<u8>(_t,d));
    leak full_borrow('a,slice_full_borrow_content::<u8>(_t,d));
    match outcome { returning(ret) => {
        match ret { Option::None => {} Option::Some(b) => { close u8_own(_t,b); } }
        close std::option::Option_own::<u8>()(_t,ret);
    } unwinding => {} }
} @*/
{
    round_up(d)
}
