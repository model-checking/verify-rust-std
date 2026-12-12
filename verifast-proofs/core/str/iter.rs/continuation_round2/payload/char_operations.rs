/*@
// Agreement is obtained by opening two real byte borrows during a live lifetime.
// This is not an injective haystack-token axiom.
lem Char_bytes_agree(k: lifetime_t, h: *str, hb0: list<u8>, hb1: list<u8>, q: real)
    nonghost_callers_only
    req [q]lifetime_token(k) &*& [_]str_bytes(k, h, hb0) &*& [_]str_bytes(k, h, hb1);
    ens [q]lifetime_token(k) &*& hb0 == hb1;
{
    open str_bytes(k, h, hb0);
    open str_bytes(k, h, hb1);
    let f0 = open_frac_borrow(k, mk_array(h as *u8, h.len(), hb0), q/2);
    let f1 = open_frac_borrow(k, mk_array(h as *u8, h.len(), hb1), q/2);
    open [f0]mk_array::<u8>(h as *u8, h.len(), hb0)();
    open [f1]mk_array::<u8>(h as *u8, h.len(), hb1)();
    merge_fractions array::<u8>(h as *u8, h.len(), _);
    close [f0]mk_array::<u8>(h as *u8, h.len(), hb0)();
    close [f1]mk_array::<u8>(h as *u8, h.len(), hb1)();
    close_frac_borrow(f0, mk_array(h as *u8, h.len(), hb0));
    close_frac_borrow(f1, mk_array(h as *u8, h.len(), hb1));
    merge_fractions lifetime_token(k);
}
@*/

// Concrete proof adapter for the ordinary native getter. Its permission is
// constructed by Char_refined_share/Char_refined_init_ref, including real refs.
unsafe fn char_refined_haystack<'a, 'b>(s: &'b CharSearcher<'a>) -> &'a str
/*@
req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [?qb]lifetime_token('b) &*&
    [_]frac_borrow('b, ref_initialized_(s)) &*& [_]CharSearcher_share::<'a>('b, t, s) &*&
    [_]Char_refined_view::<'a>('b, t, s, ?h, ?hb);
@*/
/*@
ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b) &*&
    [_]frac_borrow('b, ref_initialized_(s)) &*& [_]CharSearcher_share::<'a>('b, t, s) &*&
    [_]Char_refined_view::<'a>('b, t, s, h, hb) &*& result == h;
@*/
//@ on_unwind_ens false;
{
    //@ open Char_refined_view::<'a>('b, t, s, h, hb);
    //@ assert [_]exists::<CharSearcher<'a>>(?v);
    //@ let fq = open_frac_borrow('b, mk_points_to(s, v), qb/2);
    //@ open [fq]mk_points_to::<CharSearcher<'a>>(s, v)();
    let result = s.haystack();
    //@ close [fq]mk_points_to::<CharSearcher<'a>>(s, v)();
    //@ close_frac_borrow(fq, mk_points_to(s, v));
    //@ close Char_refined_view::<'a>('b, t, s, h, hb);
    //@ leak Char_refined_view::<'a>('b, t, s, h, hb);
    result
}

// No marker-trait premise is used. The native optimized matcher's proved
// common-window postcondition supplies the full interval fact for this instance.
unsafe fn char_refined_next_match<'a>(s: &mut CharSearcher<'a>) -> Option<(usize, usize)>
/*@
req thread_token(?t) &*& [?qa]lifetime_token('a) &*& *s |-> ?s0 &*&
    Char_refined_state::<'a>(t, s0, ?h, ?hb, ?front, ?back);
@*/
/*@
ens thread_token(t) &*& [qa]lifetime_token('a) &*& *s |-> ?s1 &*&
    <std::option::Option<(usize, usize)>>.own(t, result) &*&
    match result {
        Option::None => Char_refined_state::<'a>(t, s1, h, hb, front, back),
        Option::Some(r) => Char_refined_state::<'a>(t, s1, h, hb, r.1, back) &*&
            front <= r.0 &*& r.0 <= r.1 &*& r.1 <= back &*&
            is_char_boundary(hb, r.0) == true &*& is_char_boundary(hb, r.1) == true
    };
@*/
//@ on_unwind_ens false;
{
    //@ open Char_refined_state::<'a>(t, s0, h, hb, front, back);
    //@ close CharSearcher_own::<'a>(t, s0);
    let result = s.next_match();
    //@ assert *s |-> ?s1;
    //@ open CharSearcher_own::<'a>(t, s1);
    //@ assert [_]str_bytes('a, h, ?hb1);
    //@ Char_bytes_agree('a, h, hb, hb1, qa);
    //@ assert [_]Hay('a, h)(?hb2);
    //@ open Hay('a, h)(hb2);
    //@ Char_bytes_agree('a, h, hb, hb2, qa);
    match result {
        None => { //@ close Char_refined_state::<'a>(t, s1, h, hb, front, back);
        }
        Some(r) => { //@ close Char_refined_state::<'a>(t, s1, h, hb, r.1, back);
        }
    }
    result
}

unsafe fn char_refined_next_match_back<'a>(s: &mut CharSearcher<'a>) -> Option<(usize, usize)>
/*@
req thread_token(?t) &*& [?qa]lifetime_token('a) &*& *s |-> ?s0 &*&
    Char_refined_state::<'a>(t, s0, ?h, ?hb, ?front, ?back);
@*/
/*@
ens thread_token(t) &*& [qa]lifetime_token('a) &*& *s |-> ?s1 &*&
    <std::option::Option<(usize, usize)>>.own(t, result) &*&
    match result {
        Option::None => Char_refined_state::<'a>(t, s1, h, hb, front, back),
        Option::Some(r) => Char_refined_state::<'a>(t, s1, h, hb, front, r.0) &*&
            front <= r.0 &*& r.0 <= r.1 &*& r.1 <= back &*&
            is_char_boundary(hb, r.0) == true &*& is_char_boundary(hb, r.1) == true
    };
@*/
//@ on_unwind_ens false;
{
    //@ open Char_refined_state::<'a>(t, s0, h, hb, front, back);
    //@ close CharSearcher_own::<'a>(t, s0);
    let result = s.next_match_back();
    //@ assert *s |-> ?s1;
    //@ open CharSearcher_own::<'a>(t, s1);
    //@ assert [_]str_bytes('a, h, ?hb1);
    //@ Char_bytes_agree('a, h, hb, hb1, qa);
    //@ assert [_]Hay('a, h)(?hb2);
    //@ open Hay('a, h)(hb2);
    //@ Char_bytes_agree('a, h, hb, hb2, qa);
    match result {
        None => { //@ close Char_refined_state::<'a>(t, s1, h, hb, front, back);
        }
        Some(r) => { //@ close Char_refined_state::<'a>(t, s1, h, hb, front, r.0);
        }
    }
    result
}
