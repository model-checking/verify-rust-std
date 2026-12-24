#![feature(numfmt,num_internals,panic_internals,flt2dec,core_private_diy_float,core_private_bignum)]
use core::num::imp::diy_float::Fp;
use crate::dependency_helpers::{fp_mul,fp_normalize};
use crate::dependency_round_up::round_up;
use core::num::imp::flt2dec::strategy::grisu::{cached_power,max_pow10_no_more_than,ALPHA,GAMMA};
use core::num::imp::fmt::{Part,Formatted};
use core::num::imp::flt2dec::{Sign,Decoded,FullDecoded,DecodableFloat,decode,MAX_SIG_DIGITS};
use std::mem::MaybeUninit;
//@ use std::mem::MaybeUninit;
//@ use std::num::imp::fmt::{Part,Formatted};
//@ use std::num::imp::flt2dec::{Sign};
//@ use std::num::imp::flt2dec::decoder::{Decoded,FullDecoded};
/*@
lem open_tuple_3_own<T1,T2,T3>(t: thread_id_t,v: (T1,T2,T3))
    req <(T1,T2,T3)>.own(t,v);
    ens <T1>.own(t,v.0) &*& <T2>.own(t,v.1) &*& <T3>.own(t,v.2);
{
    open std_tuple_3__own::<T1,T2,T3>()(t,v);
}
lem close_tuple_3_own<T1,T2,T3>(t: thread_id_t,v: (T1,T2,T3))
    req <T1>.own(t,v.0) &*& <T2>.own(t,v.1) &*& <T3>.own(t,v.2);
    ens <(T1,T2,T3)>.own(t,v);
{
    close std_tuple_3__own::<T1,T2,T3>()(t,v);
}
@*/

/*@
lem array_share_nonnegative<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize)
    req [_]array_share::<T>(k, t, p, n);
    ens [_]array_share::<T>(k, t, p, n) &*& 0 <= n;
{
    open [_]array_share::<T>(k, t, p, n);
    if n != 0 { array_share_nonnegative::<T>(k, t, p + 1, n - 1); }
    close array_share::<T>(k, t, p, n);
    leak array_share::<T>(k, t, p, n);
}
@*/
/*@
fix initialized_part<'a>(v: MaybeUninit<Part<'a>>) -> bool { v.inner() != none }
fix option_part<'a>(v: option<Part<'a>>) -> Part<'a> {
    match v { none => Part::Zero(0), some(x) => x }
}
fix mu_part<'a>(v: MaybeUninit<Part<'a>>) -> Part<'a> { option_part(v.inner()) }

lem initialized_mu_parts_to_values<'a>(t: thread_id_t, p: *MaybeUninit<Part<'a>>, n: usize)
    req p[..n] |-> ?vs &*& forall(vs, initialized_part) == true &*&
        foreach(vs, own::<MaybeUninit<Part<'a>>>(t));
    ens (p as *Part<'a>)[..n] |-> map(mu_part, vs) &*&
        foreach(map(mu_part, vs), own::<Part<'a>>(t));
{
    open array(p, n, vs);
    open foreach(vs, own::<MaybeUninit<Part<'a>>>(t));
    if n > 0 {
        open own::<MaybeUninit<Part<'a>>>(t)(head(vs));
        open std::mem::MaybeUninit_own::<Part<'a>>()(t, head(vs));
        std::mem::open_MaybeUninit(p);
        assert head(vs).inner() == some(?v);
        close own::<Part<'a>>(t)(v);
        initialized_mu_parts_to_values::<'a>(t, p + 1, n - 1);
    }
    close array(p as *Part<'a>, n, map(mu_part, vs));
    close foreach(map(mu_part, vs), own::<Part<'a>>(t));
}

lem part_values_to_initialized_mu<'a>(t: thread_id_t, p: *Part<'a>, n: usize)
    req p[..n] |-> ?vs &*& foreach(vs, own::<Part<'a>>(t));
    ens (p as *MaybeUninit<Part<'a>>)[..n] |-> map(MaybeUninit::new, vs) &*&
        foreach(map(MaybeUninit::new, vs), own::<MaybeUninit<Part<'a>>>(t)) &*&
        forall(map(MaybeUninit::new, vs), initialized_part) == true;
{
    open array(p, n, vs);
    open foreach(vs, own::<Part<'a>>(t));
    if n > 0 {
        open own::<Part<'a>>(t)(head(vs));
        std::mem::close_MaybeUninit(p as *MaybeUninit<Part<'a>>);
        close std::mem::MaybeUninit_own::<Part<'a>>()(t, MaybeUninit::new(head(vs)));
        close own::<MaybeUninit<Part<'a>>>(t)(MaybeUninit::new(head(vs)));
        part_values_to_initialized_mu::<'a>(t, p + 1, n - 1);
    }
    close array(p as *MaybeUninit<Part<'a>>, n, map(MaybeUninit::new, vs));
    close foreach(map(MaybeUninit::new, vs), own::<MaybeUninit<Part<'a>>>(t));
}

lem canonical_part_values<'a>(vs: list<Part<'a>>)
    req true;
    ens map(mu_part, map(MaybeUninit::new, vs)) == vs;
{
    match vs {
        nil => { }
        cons(v, tail) => { canonical_part_values::<'a>(tail); }
    }
}

// Checked field-sensitive persistence lemma from the native Part handoff.
lem part_owner_persistent<'a>(t: thread_id_t, v: Part<'a>)
    req std::num::imp::fmt::Part_own::<'a>(t, v);
    ens std::num::imp::fmt::Part_own::<'a>(t, v) &*& [_]std::num::imp::fmt::Part_own::<'a>(t, v);
{
    leak std::num::imp::fmt::Part_own::<'a>(t, v);
    open [_]std::num::imp::fmt::Part_own::<'a>(t, v);
    match v {
        Part::Zero(n) => {}
        Part::Num(n) => {}
        Part::Copy(s) => {
            open [_]Shared_ref_own::<'a, [u8]>()(t, s);
            close Shared_ref_own::<'a, [u8]>()(t, s);
        }
    }
    close std::num::imp::fmt::Part_own::<'a>(t, v);
}

pred shared_part_owners<'a>(t: thread_id_t, vs: list<Part<'a>>) =
    match vs {
        nil => true,
        cons(v, tail) => [_]std::num::imp::fmt::Part_own::<'a>(t, v) &*& [_]shared_part_owners::<'a>(t, tail)
    };

lem part_owners_persistent<'a>(vs: list<Part<'a>>, t: thread_id_t)
    req foreach(vs, own::<Part<'a>>(t));
    ens foreach(vs, own::<Part<'a>>(t)) &*& [_]shared_part_owners::<'a>(t, vs);
{
    match vs {
        nil => {
            close shared_part_owners::<'a>(t, vs);
            leak shared_part_owners::<'a>(t, vs);
        }
        cons(v, tail) => {
            open foreach(vs, own::<Part<'a>>(t));
            open own::<Part<'a>>(t)(v);
            part_owner_persistent::<'a>(t, v);
            close own::<Part<'a>>(t)(v);
            part_owners_persistent::<'a>(tail, t);
            close foreach(vs, own::<Part<'a>>(t));
            close shared_part_owners::<'a>(t, vs);
            leak shared_part_owners::<'a>(t, vs);
        }
    }
}

pred_ctor fixed_parts<'a>(p: *Part<'a>, n: usize, vs: list<Part<'a>>)() = p[..n] |-> vs;
pred exact_part_values<'a>(k: lifetime_t, p: *Part<'a>, n: usize, vs: list<Part<'a>>) =
    n == length(vs) &*& if n == 0 { vs == nil } else {
        vs == cons(head(vs), tail(vs)) &*&
        [_]frac_borrow(k, std::num::imp::fmt::Part_value::<'a>(p, head(vs))) &*&
        [_]exact_part_values::<'a>(k, p + 1, n - 1, tail(vs))
    };

lem share_fixed_parts_m<'a>(vs: list<Part<'a>>, k: lifetime_t, t: thread_id_t, p: *Part<'a>, n: usize)
    req atomic_mask(MaskTop) &*& n == length(vs) &*&
        full_borrow(k, fixed_parts::<'a>(p, n, vs)) &*& [_]shared_part_owners::<'a>(t, vs);
    ens atomic_mask(MaskTop) &*& [_]array_share::<Part<'a>>(k, t, p, n) &*&
        [_]exact_part_values::<'a>(k, p, n, vs);
{
    match vs {
        nil => {
            leak full_borrow(k, fixed_parts::<'a>(p, n, vs));
            close array_share::<Part<'a>>(k, t, p, n);
            leak array_share::<Part<'a>>(k, t, p, n);
            close exact_part_values::<'a>(k, p, n, vs);
            leak exact_part_values::<'a>(k, p, n, vs);
        }
        cons(v, tail) => {
            open shared_part_owners::<'a>(t, vs);
            {
            produce_lem_ptr_chunk implies(fixed_parts::<'a>(p, n, vs),
                sep(std::num::imp::fmt::Part_value::<'a>(p, v), fixed_parts::<'a>(p + 1, n - 1, tail)))() {
                open fixed_parts::<'a>(p, n, vs)();
                open array(p, n, vs);
                close std::num::imp::fmt::Part_value::<'a>(p, v)();
                close fixed_parts::<'a>(p + 1, n - 1, tail)();
                close sep(std::num::imp::fmt::Part_value::<'a>(p, v), fixed_parts::<'a>(p + 1, n - 1, tail))();
            } {
                produce_lem_ptr_chunk implies(
                    sep(std::num::imp::fmt::Part_value::<'a>(p, v), fixed_parts::<'a>(p + 1, n - 1, tail)),
                    fixed_parts::<'a>(p, n, vs))() {
                    open sep(std::num::imp::fmt::Part_value::<'a>(p, v), fixed_parts::<'a>(p + 1, n - 1, tail))();
                    open std::num::imp::fmt::Part_value::<'a>(p, v)();
                    points_to_limits(p);
                    open fixed_parts::<'a>(p + 1, n - 1, tail)();
                    close array(p, n, vs);
                    close fixed_parts::<'a>(p, n, vs)();
                } {
                    full_borrow_implies(k, fixed_parts::<'a>(p, n, vs),
                        sep(std::num::imp::fmt::Part_value::<'a>(p, v), fixed_parts::<'a>(p + 1, n - 1, tail)));
                }
            }
            }
            full_borrow_split_m(k, std::num::imp::fmt::Part_value::<'a>(p, v), fixed_parts::<'a>(p + 1, n - 1, tail));
            full_borrow_into_frac_m(k, std::num::imp::fmt::Part_value::<'a>(p, v));
            close exists::<Part<'a>>(v);
            leak exists::<Part<'a>>(v);
            close std::num::imp::fmt::Part_share::<'a>()(k, t, p);
            leak std::num::imp::fmt::Part_share::<'a>()(k, t, p);
            share_fixed_parts_m::<'a>(tail, k, t, p + 1, n - 1);
            close array_share::<Part<'a>>(k, t, p, n);
            leak array_share::<Part<'a>>(k, t, p, n);
            close exact_part_values::<'a>(k, p, n, vs);
            leak exact_part_values::<'a>(k, p, n, vs);
        }
    }
}

lem exact_part_share_mono<'a>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, p: *Part<'a>, n: usize, vs: list<Part<'a>>)
    req [_]array_share::<Part<'a>>(k, t, p, n) &*& [_]exact_part_values::<'a>(k, p, n, vs) &*&
        lifetime_inclusion(k1, k) == true;
    ens [_]array_share::<Part<'a>>(k1, t, p, n) &*& [_]exact_part_values::<'a>(k1, p, n, vs);
{
    open array_share::<Part<'a>>(k, t, p, n);
    open exact_part_values::<'a>(k, p, n, vs);
    if n > 0 {
        open std::num::imp::fmt::Part_share::<'a>()(k, t, p);
        assert [_]exists::<Part<'a>>(?v);
        frac_borrow_mono(k, k1, std::num::imp::fmt::Part_value::<'a>(p, v));
        close std::num::imp::fmt::Part_share::<'a>()(k1, t, p);
        leak std::num::imp::fmt::Part_share::<'a>()(k1, t, p);
        frac_borrow_mono(k, k1, std::num::imp::fmt::Part_value::<'a>(p, head(vs)));
        exact_part_share_mono::<'a>(k, k1, t, p + 1, n - 1, tail(vs));
    }
    close array_share::<Part<'a>>(k1, t, p, n);
    leak array_share::<Part<'a>>(k1, t, p, n);
    close exact_part_values::<'a>(k1, p, n, vs);
    leak exact_part_values::<'a>(k1, p, n, vs);
}

pred_ctor initialized_part_parent<'a>(t: thread_id_t, s: *[MaybeUninit<Part<'a>>], n: usize,
    values: list<Part<'a>>, suffix: list<MaybeUninit<Part<'a>>>)() =
    slice_ptr_valid::<MaybeUninit<Part<'a>>>(s as *MaybeUninit<Part<'a>>, s.len()) == true &*&
    n <= s.len() &*&
    (s as *MaybeUninit<Part<'a>>)[..n] |-> ?prefix &*& forall(prefix, initialized_part) == true &*&
    map(mu_part, prefix) == values &*& foreach(prefix, own::<MaybeUninit<Part<'a>>>(t)) &*&
    (s as *MaybeUninit<Part<'a>>)[n..s.len()] |-> suffix &*& foreach(suffix, own::<MaybeUninit<Part<'a>>>(t));

pred_ctor part_restore_context<'a>(t: thread_id_t, s: *[MaybeUninit<Part<'a>>], n: usize,
    values: list<Part<'a>>, suffix: list<MaybeUninit<Part<'a>>>)() =
    slice_ptr_valid::<MaybeUninit<Part<'a>>>(s as *MaybeUninit<Part<'a>>, s.len()) == true &*&
    n <= s.len() &*& foreach(values, own::<Part<'a>>(t)) &*&
    (s as *MaybeUninit<Part<'a>>)[n..s.len()] |-> suffix &*& foreach(suffix, own::<MaybeUninit<Part<'a>>>(t));

pred_ctor part_borrowed<'a>(k: lifetime_t, t: thread_id_t, p: *Part<'a>, n: usize, values: list<Part<'a>>)() =
    full_borrow(k, fixed_parts::<'a>(p, n, values)) &*& n == length(values) &*& [_]shared_part_owners::<'a>(t, values);
pred_ctor parts_shared<'a>(k: lifetime_t, t: thread_id_t, p: *Part<'a>, n: usize, values: list<Part<'a>>)() =
    [_]array_share::<Part<'a>>(k, t, p, n) &*& [_]exact_part_values::<'a>(k, p, n, values);
@*/
/*@
pred_ctor part_finish_input<'a>(t: thread_id_t, s: *[MaybeUninit<Part<'a>>], n: usize,
    kstrong: lifetime_t, q: real, prefix: list<MaybeUninit<Part<'a>>>, suffix: list<MaybeUninit<Part<'a>>>)() =
    close_full_borrow_token_strong(kstrong, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(t, s), q, 'a) &*&
    lifetime_inclusion('a, kstrong) == true &*&
    slice_ptr_valid::<MaybeUninit<Part<'a>>>(s as *MaybeUninit<Part<'a>>, s.len()) == true &*& n <= s.len() &*&
    (s as *MaybeUninit<Part<'a>>)[..n] |-> prefix &*& forall(prefix, initialized_part) == true &*&
    foreach(prefix, own::<MaybeUninit<Part<'a>>>(t)) &*&
    (s as *MaybeUninit<Part<'a>>)[n..s.len()] |-> suffix &*& foreach(suffix, own::<MaybeUninit<Part<'a>>>(t));

pred_ctor part_finish_output<'a>(t: thread_id_t, s: *[MaybeUninit<Part<'a>>], n: usize,
    q: real, prefix: list<MaybeUninit<Part<'a>>>)() =
    [q]lifetime_token('a) &*& slice_ptr_valid::<Part<'a>>(s as *Part<'a>, n) == true &*&
    [_]array_share::<Part<'a>>('a, t, s as *Part<'a>, n) &*&
    [_]exact_part_values::<'a>('a, s as *Part<'a>, n, map(mu_part, prefix));

// Formatter interface: consumes the actual ordinary parent strong-open token and
// arbitrary initialized prefix storage/owners. No assumption that Parts are equal.
lem finish_native_part_prefix_m<'a>(t: thread_id_t, s: *[MaybeUninit<Part<'a>>], n: usize,
    kstrong: lifetime_t, q: real, prefix: list<MaybeUninit<Part<'a>>>, suffix: list<MaybeUninit<Part<'a>>>)
    req atomic_mask(MaskTop) &*& part_finish_input::<'a>(t, s, n, kstrong, q, prefix, suffix)();
    ens atomic_mask(MaskTop) &*& part_finish_output::<'a>(t, s, n, q, prefix)();
{
    open part_finish_input::<'a>(t, s, n, kstrong, q, prefix, suffix)();
    let p = s as *MaybeUninit<Part<'a>>;
    initialized_mu_parts_to_values::<'a>(t, p, n);
    let values = map(mu_part, prefix);
    part_owners_persistent::<'a>(values, t);
    let pp = p as *Part<'a>;
    assert slice_ptr_valid::<Part<'a>>(pp, n) == true;
    close fixed_parts::<'a>(pp, n, values)();
    {
    produce_lem_ptr_chunk full_borrow_convert_strong(part_restore_context::<'a>(t, s, n, values, suffix),
        fixed_parts::<'a>(pp, n, values), kstrong, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(t, s))() {
        open part_restore_context::<'a>(t, s, n, values, suffix)();
        open fixed_parts::<'a>(pp, n, values)();
        part_values_to_initialized_mu::<'a>(t, pp, n);
        let restored = map(MaybeUninit::new, values);
        if n == 0 { open [1]array(p, 0, _); }
        if n == s.len() { open [1]array(p + n, 0, _); }
        if n == 0 { open [1]foreach(restored, own::<MaybeUninit<Part<'a>>>(t)); }
        if n == s.len() { open [1]foreach(suffix, own::<MaybeUninit<Part<'a>>>(t)); }
        if n > 0 && n < s.len() {
            array_join(p);
            foreach_append(restored, suffix);
        }
        if s.len() == 0 {
            close array(p, 0, nil);
            close foreach(nil, own::<MaybeUninit<Part<'a>>>(t));
        }
        close slice_full_borrow_content::<MaybeUninit<Part<'a>>>(t, s)();
    } {
        close part_restore_context::<'a>(t, s, n, values, suffix)();
        close_full_borrow_strong_m(kstrong, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(t, s), fixed_parts::<'a>(pp, n, values));
    }
    }
    share_fixed_parts_m::<'a>(values, kstrong, t, pp, n);
    exact_part_share_mono::<'a>(kstrong, 'a, t, pp, n, values);
    close part_finish_output::<'a>(t, s, n, q, prefix)();
}
@*/
/*@
lem open_owned_array<'a, T, N>(t: thread_id_t, p: &'a [T; N])
    req Shared_ref_own::<'a, [T; N]>()(t, p);
    ens [_]array_share::<T>('a, t, p as *T, int_of_const(typeid(N)));
{
    open Shared_ref_own::<'a, [T; N]>()(t, p);
    open Array_share::<T, N>()('a, t, p);
}

lem byte_share_strip(k: lifetime_t, t: thread_id_t, p: *u8)
    req [_]u8_share(k, t, p);
    ens [_]u8_share(k, t, strip_pointer_metadata(p as pointer) as *u8);
{
    let p1 = strip_pointer_metadata(p as pointer) as *u8;
    open u8_share(k, t, p);
    produce_lem_ptr_chunk implies_frac(u8_full_borrow_content(t, p), u8_full_borrow_content(t, p1))() {
        assert [?f]u8_full_borrow_content(t, p)();
        open [f]u8_full_borrow_content(t, p)();
        close [f]u8_full_borrow_content(t, p1)();
    } {
        produce_lem_ptr_chunk implies_frac(u8_full_borrow_content(t, p1), u8_full_borrow_content(t, p))() {
            assert [?f]u8_full_borrow_content(t, p1)();
            open [f]u8_full_borrow_content(t, p1)();
            close [f]u8_full_borrow_content(t, p)();
        } {
            frac_borrow_implies(k, u8_full_borrow_content(t, p), u8_full_borrow_content(t, p1));
        }
    }
    close u8_share(k, t, p1);
    leak u8_share(k, t, p1);
}

lem byte_array_share_strip(k: lifetime_t, t: thread_id_t, p: *u8, n: usize)
    req [_]array_share::<u8>(k, t, p, n) &*& 0 <= n;
    ens [_]array_share::<u8>(k, t, strip_pointer_metadata(p as pointer) as *u8, n);
{
    open array_share::<u8>(k, t, p, n);
    if n > 0 {
        byte_share_strip(k, t, p);
        byte_array_share_strip(k, t, p + 1, n - 1);
    }
    close array_share::<u8>(k, t, strip_pointer_metadata(p as pointer) as *u8, n);
    leak array_share::<u8>(k, t, strip_pointer_metadata(p as pointer) as *u8, n);
}

lem byte_array_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, p: *u8, n: usize)
    req [_]array_share::<u8>(k, t, p, n) &*& 0 <= n &*& lifetime_inclusion(k1, k) == true;
    ens [_]array_share::<u8>(k1, t, p, n);
{
    open array_share::<u8>(k, t, p, n);
    if n > 0 {
        open u8_share(k, t, p);
        frac_borrow_mono(k, k1, u8_full_borrow_content(t, p));
        close u8_share(k1, t, p);
        leak u8_share(k1, t, p);
        byte_array_share_mono(k, k1, t, p + 1, n - 1);
    }
    close array_share::<u8>(k1, t, p, n);
    leak array_share::<u8>(k1, t, p, n);
}

lem share_static_byte_literal<'a, N>(t: thread_id_t, array: &'static [u8; N])
    nonghost_callers_only
    req Shared_ref_own::<'static, [u8; N]>()(t, array) &*&
        (int_of_const(typeid(N)) == 1 || int_of_const(typeid(N)) == 2 || int_of_const(typeid(N)) == 3);
    ens [_]slice_share::<u8>()('a, t, ptr_unsize_array::<u8>(array as pointer, int_of_const(typeid(N))));
{
    let n = int_of_const(typeid(N));
    open_owned_array::<'static, u8, N>(t, array);
    let p = array as *u8;
    open array_share::<u8>('static, t, p, n);
    open u8_share('static, t, p);
    produce_lifetime_token_static();
    assert [?q]lifetime_token('static);
    let f0 = open_frac_borrow('static, u8_full_borrow_content(t, p), q);
    open [f0]u8_full_borrow_content(t, p)();
    points_to_limits(p);
    close [f0]u8_full_borrow_content(t, p)();
    close_frac_borrow(f0, u8_full_borrow_content(t, p));
    close u8_share('static, t, p);
    leak u8_share('static, t, p);
    if n >= 2 {
        open array_share::<u8>('static, t, p + 1, n - 1);
        open u8_share('static, t, p + 1);
        let f1 = open_frac_borrow('static, u8_full_borrow_content(t, p + 1), q);
        open [f1]u8_full_borrow_content(t, p + 1)();
        points_to_limits(p + 1);
        close [f1]u8_full_borrow_content(t, p + 1)();
        close_frac_borrow(f1, u8_full_borrow_content(t, p + 1));
        close u8_share('static, t, p + 1);
        leak u8_share('static, t, p + 1);
        if n == 3 {
            open array_share::<u8>('static, t, p + 2, 1);
            open u8_share('static, t, p + 2);
            let f2 = open_frac_borrow('static, u8_full_borrow_content(t, p + 2), q);
            open [f2]u8_full_borrow_content(t, p + 2)();
            points_to_limits(p + 2);
            close [f2]u8_full_borrow_content(t, p + 2)();
            close_frac_borrow(f2, u8_full_borrow_content(t, p + 2));
            close u8_share('static, t, p + 2);
            leak u8_share('static, t, p + 2);
            close array_share::<u8>('static, t, p + 2, 1);
            leak array_share::<u8>('static, t, p + 2, 1);
        }
        close array_share::<u8>('static, t, p + 1, n - 1);
        leak array_share::<u8>('static, t, p + 1, n - 1);
    }
    close array_share::<u8>('static, t, p, n);
    leak array_share::<u8>('static, t, p, n);
    close lifetime_token_(q, 'static)();
    borrow('a, lifetime_token_(q, 'static));
    leak borrow_end_token('a, lifetime_token_(q, 'static));
    full_borrow_into_frac('a, lifetime_token_(q, 'static));
    frac_borrow_lft_incl('a, q, 'static);
    byte_array_share_mono('static, 'a, t, p, n);
    byte_array_share_strip('a, t, p, n);
    let bytes = ptr_unsize_array::<u8>(array as pointer, n);
    align_of_u8();
    div_rem_nonneg_unique(p as usize, 1, p as usize, 0);
    assert [?fa]array_share::<u8>('a, t, bytes as *u8, n);
    close [fa]slice_share::<u8>()('a, t, bytes);
    leak [fa]slice_share::<u8>()('a, t, bytes);
}
@*/
/*@
lem initialized_owner<T>(t: thread_id_t, value: T)
    req <T>.own(t, value);
    ens <MaybeUninit<T>>.own(t, MaybeUninit::new(value));
{
    close std::mem::MaybeUninit_own::<T>()(t, MaybeUninit::new(value));
}

lem replace_mu_owners<T>(values: list<MaybeUninit<T>>, t: thread_id_t, index: usize, value: MaybeUninit<T>)
    req foreach(values, own::<MaybeUninit<T>>(t)) &*& <MaybeUninit<T>>.own(t, value) &*&
        0 <= index &*& index < length(values);
    ens foreach(append(take(index, values), cons(value, drop(index + 1, values))), own::<MaybeUninit<T>>(t));
{
    foreach_split(values, own::<MaybeUninit<T>>(t), index);
    drop_n_plus_one(index, values);
    open foreach(drop(index, values), own::<MaybeUninit<T>>(t));
    leak own::<MaybeUninit<T>>(t)(nth(index, values));
    close own::<MaybeUninit<T>>(t)(value);
    close foreach(cons(value, drop(index + 1, values)), own::<MaybeUninit<T>>(t));
    foreach_append(take(index, values), cons(value, drop(index + 1, values)));
}

@*/
/*@
lem initialized_next_part<'a>(xs: list<MaybeUninit<Part<'a>>>, i: usize, v: MaybeUninit<Part<'a>>)
    req 0 <= i &*& i < length(xs) &*& forall(take(i, xs), initialized_part) == true &*& initialized_part(v) == true;
    ens forall(take(i + 1, append(take(i, xs), cons(v, drop(i + 1, xs)))), initialized_part) == true;
{
    take_append(i + 1, take(i, xs), cons(v, drop(i + 1, xs)));
    forall_append(take(i, xs), cons(v, nil), initialized_part);
}
@*/

/*@
lem array_share_take<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize, count: usize)
    req [_]array_share::<T>(k, t, p, n) &*& 0 <= count &*& count <= n;
    ens [_]array_share::<T>(k, t, p, n) &*& [_]array_share::<T>(k, t, p, count);
{
    open array_share::<T>(k, t, p, n);
    if count > 0 {
        array_share_take::<T>(k, t, p + 1, n - 1, count - 1);
    }
    close array_share::<T>(k, t, p, n);
    leak array_share::<T>(k, t, p, n);
    close array_share::<T>(k, t, p, count);
    leak array_share::<T>(k, t, p, count);
}

lem array_share_drop<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize, start: usize)
    req [_]array_share::<T>(k, t, p, n) &*& 0 <= start &*& start <= n;
    ens [_]array_share::<T>(k, t, p, n) &*& [_]array_share::<T>(k, t, p + start, n - start);
{
    if start > 0 {
        open array_share::<T>(k, t, p, n);
        array_share_drop::<T>(k, t, p + 1, n - 1, start - 1);
        close array_share::<T>(k, t, p, n);
        leak array_share::<T>(k, t, p, n);
    }
}

lem u8_slice_subrange<'a>(t: thread_id_t, buf: *[u8], start: usize, end: usize, result: *[u8])
    req [_]slice_share::<u8>()('a, t, buf) &*& 0 <= start &*& start <= end &*& end <= buf.len() &*&
        (result as *u8) == (buf as *u8) + start &*& result.len() == end - start;
    ens [_]slice_share::<u8>()('a, t, buf) &*& [_]slice_share::<u8>()('a, t, result);
{
    open [?f]slice_share::<u8>()('a, t, buf);
    let p = buf as *u8;
    array_share_drop::<u8>('a, t, p, buf.len(), start);
    array_share_take::<u8>('a, t, p + start, buf.len() - start, end - start);
    align_of_u8();
    div_rem(result as usize, 1);
    assert [?fr]array_share::<u8>('a, t, result as *u8, result.len());
    close [fr]slice_share::<u8>()('a, t, result);
    leak [fr]slice_share::<u8>()('a, t, result);
    assert [?fb]array_share::<u8>('a, t, p, buf.len());
    close [fb]slice_share::<u8>()('a, t, buf);
    leak [fb]slice_share::<u8>()('a, t, buf);
}
@*/

/*@
pred merge_decoded_value(p: *FullDecoded, v: FullDecoded;) = *p |-> v;
@*/
/*@
pred digits_first_read_pending(p: *u8, active: bool, fraction: real) = true;
@*/

fn digits_to_dec_str<'a>(
    buf: &'a [u8],
    exp: i16,
    frac_digits: usize,
    parts: &'a mut [MaybeUninit<Part<'a>>],
) -> &'a [Part<'a>]
/*@ unwind_cleanup {
    assert digits_first_read_pending(buf as *u8, ?first_read_active, ?first_read_fraction);
    open digits_first_read_pending(buf as *u8, first_read_active, first_read_fraction);
    if first_read_active {
        let first_read_p = buf as *u8;
        open [first_read_fraction]array(first_read_p, 1, _);
        open [first_read_fraction]array(first_read_p + 1, 0, _);
        close [first_read_fraction]u8_full_borrow_content(_t, first_read_p)();
        close_frac_borrow(first_read_fraction, u8_full_borrow_content(_t, first_read_p));
        close u8_share('a, _t, first_read_p);
        leak u8_share('a, _t, first_read_p);
        close array_share::<u8>('a, _t, first_read_p, buf.len());
        close slice_share::<u8>()('a, _t, buf);
        leak slice_share::<u8>()('a, _t, buf);
    }
} @*/
{
    //@ close digits_first_read_pending(buf as *u8, false, 0);
    //@ if buf.len() == 0 { leak full_borrow('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)); }
    //@ close exists::<bool>(false);
    assert!(!buf.is_empty/*@::<u8, 'a>@*/());
    //@ let input_p = buf as *u8;
    //@ open [_]slice_share::<u8>()('a, _t, buf);
    //@ array_share_nonnegative::<u8>('a, _t, input_p, buf.len());
    //@ open [_]array_share::<u8>('a, _t, input_p, buf.len());
    //@ open [_]u8_share('a, _t, input_p);
    //@ let read_fraction = open_frac_borrow('a, u8_full_borrow_content(_t, input_p), _q_a);
    //@ open [read_fraction]u8_full_borrow_content(_t, input_p)();
    //@ assert [read_fraction](*input_p |-> ?first);
    //@ points_to_limits(input_p);
    //@ close [read_fraction]array(input_p + 1, 0, nil);
    //@ close [read_fraction]array(input_p, 1, cons(first, nil));
    //@ open digits_first_read_pending(buf as *u8, false, 0);
    //@ close digits_first_read_pending(buf as *u8, true, read_fraction);
    //@ if first <= 48 { leak full_borrow('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)); }
    assert!(buf[0] > b'0');
    /*@ {
        open [read_fraction]array(input_p, 1, _);
        open [read_fraction]array(input_p + 1, 0, _);
        close [read_fraction]u8_full_borrow_content(_t, input_p)();
        close_frac_borrow(read_fraction, u8_full_borrow_content(_t, input_p));
        close u8_share('a, _t, input_p);
        leak u8_share('a, _t, input_p);
        close array_share::<u8>('a, _t, input_p, buf.len());
        close slice_share::<u8>()('a, _t, buf);
        leak slice_share::<u8>()('a, _t, buf);
        open digits_first_read_pending(buf as *u8, true, read_fraction);
        close digits_first_read_pending(buf as *u8, false, 0);
    } @*/
    //@ if parts.len() < 4 { leak full_borrow('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)); }
    assert!(parts.len() >= 4);
    //@ let kstrong = open_full_borrow_strong('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts), _q_a);
    //@ let p = parts as *MaybeUninit<Part<'a>>;
    //@ open slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)();
    //@ assert array::<MaybeUninit<Part<'a>>>(parts as *MaybeUninit<Part<'a>>, parts.len(), ?old_cells);


    // if there is the restriction on the last digit position, `buf` is assumed to be
    // left-padded with the virtual zeroes. the number of virtual zeroes, `nzeroes`,
    // equals to `max(0, exp + frac_digits - buf.len())`, so that the position of
    // the last digit `exp - buf.len() - nzeroes` is no more than `-frac_digits`:
    //
    //                       |<-virtual->|
    //       |<---- buf ---->|  zeroes   |     exp
    //    0. 1 2 3 4 5 6 7 8 9 _ _ _ _ _ _ x 10
    //    |                  |           |
    // 10^exp    10^(exp-buf.len())   10^(exp-buf.len()-nzeroes)
    //
    // `nzeroes` is individually calculated for each case in order to avoid overflow.

    if exp <= 0 {
        // the decimal point is before rendered digits: [0.][000...000][1234][____]
        let minus_exp = -(exp as i32) as usize;
        //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_write_1);
        parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"0."));
        //@ assert Shared_ref_own::<'static, [u8; 2]>()(_t, ?literal_array_1);
        //@ share_static_byte_literal::<'a, 2>(_t, literal_array_1);
        //@ let literal_bytes_1 = ptr_unsize_array::<u8>(literal_array_1 as pointer, 2);
        //@ close Shared_ref_own::<'a, [u8]>()(_t, literal_bytes_1);
        //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(literal_bytes_1));
        //@ initialized_owner::<Part<'a>>(_t, Part::Copy(literal_bytes_1));
        //@ replace_mu_owners::<Part<'a>>(before_write_1, _t, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(literal_bytes_1)));
        //@ initialized_next_part::<'a>(before_write_1, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(literal_bytes_1)));
        //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_write_2);
        parts[1] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Zero(minus_exp));
        //@ close usize_own(_t, minus_exp);
        //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Zero(minus_exp));
        //@ initialized_owner::<Part<'a>>(_t, Part::Zero(minus_exp));
        //@ replace_mu_owners::<Part<'a>>(before_write_2, _t, 1, MaybeUninit::new::<Part<'a>>(Part::Zero(minus_exp)));
        //@ initialized_next_part::<'a>(before_write_2, 1, MaybeUninit::new::<Part<'a>>(Part::Zero(minus_exp)));
        //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_write_3);
        parts[2] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(buf));
        //@ close Shared_ref_own::<'a, [u8]>()(_t, buf);
        //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(buf));
        //@ initialized_owner::<Part<'a>>(_t, Part::Copy(buf));
        //@ replace_mu_owners::<Part<'a>>(before_write_3, _t, 2, MaybeUninit::new::<Part<'a>>(Part::Copy(buf)));
        //@ initialized_next_part::<'a>(before_write_3, 2, MaybeUninit::new::<Part<'a>>(Part::Copy(buf)));
        if frac_digits > buf.len() && frac_digits - buf.len() > minus_exp {
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_write_4);
            parts[3] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Zero((frac_digits - buf.len()) - minus_exp));
            //@ close usize_own(_t, (frac_digits - buf.len()) - minus_exp);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Zero((frac_digits - buf.len()) - minus_exp));
            //@ initialized_owner::<Part<'a>>(_t, Part::Zero((frac_digits - buf.len()) - minus_exp));
            //@ replace_mu_owners::<Part<'a>>(before_write_4, _t, 3, MaybeUninit::new::<Part<'a>>(Part::Zero((frac_digits - buf.len()) - minus_exp)));
            //@ initialized_next_part::<'a>(before_write_4, 3, MaybeUninit::new::<Part<'a>>(Part::Zero((frac_digits - buf.len()) - minus_exp)));
            // SAFETY: we just initialized the elements `..4`.
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?final_values_1);
            //@ close array::<MaybeUninit<Part<'a>>>(p, parts.len(), final_values_1);
            //@ array_split::<MaybeUninit<Part<'a>>>(p, 4);
            //@ foreach_split(final_values_1, own::<MaybeUninit<Part<'a>>>(_t), 4);
            //@ let prefix_1 = take(4, final_values_1);
            //@ let suffix_1 = drop(4, final_values_1);
            //@ close part_finish_input::<'a>(_t, parts, 4, kstrong, _q_a, prefix_1, suffix_1)();
            /*@
            produce_lem_ptr_chunk atomic_block(
                part_finish_input::<'a>(_t, parts, 4, kstrong, _q_a, prefix_1, suffix_1),
                part_finish_output::<'a>(_t, parts, 4, _q_a, prefix_1))() {
                finish_native_part_prefix_m::<'a>(_t, parts, 4, kstrong, _q_a, prefix_1, suffix_1);
            } { perform_atomically(); }
            @*/
            //@ open part_finish_output::<'a>(_t, parts, 4, _q_a, prefix_1)();
            //@ open digits_first_read_pending(buf as *u8, false, 0);
            unsafe { parts[..4].assume_init_ref/*@::<Part<'a>, 'a>@*/() }
        } else {
            // SAFETY: we just initialized the elements `..3`.
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?final_values_2);
            //@ close array::<MaybeUninit<Part<'a>>>(p, parts.len(), final_values_2);
            //@ array_split::<MaybeUninit<Part<'a>>>(p, 3);
            //@ foreach_split(final_values_2, own::<MaybeUninit<Part<'a>>>(_t), 3);
            //@ let prefix_2 = take(3, final_values_2);
            //@ let suffix_2 = drop(3, final_values_2);
            //@ close part_finish_input::<'a>(_t, parts, 3, kstrong, _q_a, prefix_2, suffix_2)();
            /*@
            produce_lem_ptr_chunk atomic_block(
                part_finish_input::<'a>(_t, parts, 3, kstrong, _q_a, prefix_2, suffix_2),
                part_finish_output::<'a>(_t, parts, 3, _q_a, prefix_2))() {
                finish_native_part_prefix_m::<'a>(_t, parts, 3, kstrong, _q_a, prefix_2, suffix_2);
            } { perform_atomically(); }
            @*/
            //@ open part_finish_output::<'a>(_t, parts, 3, _q_a, prefix_2)();
            //@ open digits_first_read_pending(buf as *u8, false, 0);
            unsafe { parts[..3].assume_init_ref/*@::<Part<'a>, 'a>@*/() }
        }
    } else {
        let exp = exp as usize;
        if exp < buf.len() {
            // the decimal point is inside rendered digits: [12][.][34][____]
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_write_5);
            parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(&buf[..exp]));
    //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?after_left);
    //@ assert mu_part(nth(0, after_left)) == Part::Copy(?left);
            //@ u8_slice_subrange::<'a>(_t, buf, 0, exp, left);
            //@ close Shared_ref_own::<'a, [u8]>()(_t, left);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(left));
            //@ initialized_owner::<Part<'a>>(_t, Part::Copy(left));
            //@ replace_mu_owners::<Part<'a>>(before_write_5, _t, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(left)));
            //@ initialized_next_part::<'a>(before_write_5, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(left)));
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_write_6);
            parts[1] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"."));
            //@ assert Shared_ref_own::<'static, [u8; 1]>()(_t, ?literal_array_6);
            //@ share_static_byte_literal::<'a, 1>(_t, literal_array_6);
            //@ let literal_bytes_6 = ptr_unsize_array::<u8>(literal_array_6 as pointer, 1);
            //@ close Shared_ref_own::<'a, [u8]>()(_t, literal_bytes_6);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(literal_bytes_6));
            //@ initialized_owner::<Part<'a>>(_t, Part::Copy(literal_bytes_6));
            //@ replace_mu_owners::<Part<'a>>(before_write_6, _t, 1, MaybeUninit::new::<Part<'a>>(Part::Copy(literal_bytes_6)));
            //@ initialized_next_part::<'a>(before_write_6, 1, MaybeUninit::new::<Part<'a>>(Part::Copy(literal_bytes_6)));
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_write_7);
            parts[2] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(&buf[exp..]));
    //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?after_right);
    //@ assert mu_part(nth(2, after_right)) == Part::Copy(?right);
            //@ u8_slice_subrange::<'a>(_t, buf, exp, buf.len(), right);
            //@ close Shared_ref_own::<'a, [u8]>()(_t, right);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(right));
            //@ initialized_owner::<Part<'a>>(_t, Part::Copy(right));
            //@ replace_mu_owners::<Part<'a>>(before_write_7, _t, 2, MaybeUninit::new::<Part<'a>>(Part::Copy(right)));
            //@ initialized_next_part::<'a>(before_write_7, 2, MaybeUninit::new::<Part<'a>>(Part::Copy(right)));
            if frac_digits > buf.len() - exp {
                //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_write_8);
                parts[3] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Zero(frac_digits - (buf.len() - exp)));
                //@ close usize_own(_t, frac_digits - (buf.len() - exp));
                //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Zero(frac_digits - (buf.len() - exp)));
                //@ initialized_owner::<Part<'a>>(_t, Part::Zero(frac_digits - (buf.len() - exp)));
                //@ replace_mu_owners::<Part<'a>>(before_write_8, _t, 3, MaybeUninit::new::<Part<'a>>(Part::Zero(frac_digits - (buf.len() - exp))));
                //@ initialized_next_part::<'a>(before_write_8, 3, MaybeUninit::new::<Part<'a>>(Part::Zero(frac_digits - (buf.len() - exp))));
                // SAFETY: we just initialized the elements `..4`.
                //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?final_values_3);
            //@ close array::<MaybeUninit<Part<'a>>>(p, parts.len(), final_values_3);
                //@ array_split::<MaybeUninit<Part<'a>>>(p, 4);
                //@ foreach_split(final_values_3, own::<MaybeUninit<Part<'a>>>(_t), 4);
                //@ let prefix_3 = take(4, final_values_3);
                //@ let suffix_3 = drop(4, final_values_3);
                //@ close part_finish_input::<'a>(_t, parts, 4, kstrong, _q_a, prefix_3, suffix_3)();
                /*@
                produce_lem_ptr_chunk atomic_block(
                    part_finish_input::<'a>(_t, parts, 4, kstrong, _q_a, prefix_3, suffix_3),
                    part_finish_output::<'a>(_t, parts, 4, _q_a, prefix_3))() {
                    finish_native_part_prefix_m::<'a>(_t, parts, 4, kstrong, _q_a, prefix_3, suffix_3);
                } { perform_atomically(); }
                @*/
                //@ open part_finish_output::<'a>(_t, parts, 4, _q_a, prefix_3)();
                //@ open digits_first_read_pending(buf as *u8, false, 0);
                unsafe { parts[..4].assume_init_ref/*@::<Part<'a>, 'a>@*/() }
            } else {
                // SAFETY: we just initialized the elements `..3`.
                //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?final_values_4);
            //@ close array::<MaybeUninit<Part<'a>>>(p, parts.len(), final_values_4);
                //@ array_split::<MaybeUninit<Part<'a>>>(p, 3);
                //@ foreach_split(final_values_4, own::<MaybeUninit<Part<'a>>>(_t), 3);
                //@ let prefix_4 = take(3, final_values_4);
                //@ let suffix_4 = drop(3, final_values_4);
                //@ close part_finish_input::<'a>(_t, parts, 3, kstrong, _q_a, prefix_4, suffix_4)();
                /*@
                produce_lem_ptr_chunk atomic_block(
                    part_finish_input::<'a>(_t, parts, 3, kstrong, _q_a, prefix_4, suffix_4),
                    part_finish_output::<'a>(_t, parts, 3, _q_a, prefix_4))() {
                    finish_native_part_prefix_m::<'a>(_t, parts, 3, kstrong, _q_a, prefix_4, suffix_4);
                } { perform_atomically(); }
                @*/
                //@ open part_finish_output::<'a>(_t, parts, 3, _q_a, prefix_4)();
                //@ open digits_first_read_pending(buf as *u8, false, 0);
                unsafe { parts[..3].assume_init_ref/*@::<Part<'a>, 'a>@*/() }
            }
        } else {
            // the decimal point is after rendered digits: [1234][____0000] or [1234][__][.][__].
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_write_9);
            parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(buf));
            //@ close Shared_ref_own::<'a, [u8]>()(_t, buf);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(buf));
            //@ initialized_owner::<Part<'a>>(_t, Part::Copy(buf));
            //@ replace_mu_owners::<Part<'a>>(before_write_9, _t, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(buf)));
            //@ initialized_next_part::<'a>(before_write_9, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(buf)));
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_write_10);
            parts[1] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Zero(exp - buf.len()));
            //@ close usize_own(_t, exp - buf.len());
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Zero(exp - buf.len()));
            //@ initialized_owner::<Part<'a>>(_t, Part::Zero(exp - buf.len()));
            //@ replace_mu_owners::<Part<'a>>(before_write_10, _t, 1, MaybeUninit::new::<Part<'a>>(Part::Zero(exp - buf.len())));
            //@ initialized_next_part::<'a>(before_write_10, 1, MaybeUninit::new::<Part<'a>>(Part::Zero(exp - buf.len())));
            if frac_digits > 0 {
                //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_write_11);
                parts[2] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"."));
                //@ assert Shared_ref_own::<'static, [u8; 1]>()(_t, ?literal_array_11);
                //@ share_static_byte_literal::<'a, 1>(_t, literal_array_11);
                //@ let literal_bytes_11 = ptr_unsize_array::<u8>(literal_array_11 as pointer, 1);
                //@ close Shared_ref_own::<'a, [u8]>()(_t, literal_bytes_11);
                //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(literal_bytes_11));
                //@ initialized_owner::<Part<'a>>(_t, Part::Copy(literal_bytes_11));
                //@ replace_mu_owners::<Part<'a>>(before_write_11, _t, 2, MaybeUninit::new::<Part<'a>>(Part::Copy(literal_bytes_11)));
                //@ initialized_next_part::<'a>(before_write_11, 2, MaybeUninit::new::<Part<'a>>(Part::Copy(literal_bytes_11)));
                //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_write_12);
                parts[3] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Zero(frac_digits));
                //@ close usize_own(_t, frac_digits);
                //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Zero(frac_digits));
                //@ initialized_owner::<Part<'a>>(_t, Part::Zero(frac_digits));
                //@ replace_mu_owners::<Part<'a>>(before_write_12, _t, 3, MaybeUninit::new::<Part<'a>>(Part::Zero(frac_digits)));
                //@ initialized_next_part::<'a>(before_write_12, 3, MaybeUninit::new::<Part<'a>>(Part::Zero(frac_digits)));
                // SAFETY: we just initialized the elements `..4`.
                //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?final_values_5);
            //@ close array::<MaybeUninit<Part<'a>>>(p, parts.len(), final_values_5);
                //@ array_split::<MaybeUninit<Part<'a>>>(p, 4);
                //@ foreach_split(final_values_5, own::<MaybeUninit<Part<'a>>>(_t), 4);
                //@ let prefix_5 = take(4, final_values_5);
                //@ let suffix_5 = drop(4, final_values_5);
                //@ close part_finish_input::<'a>(_t, parts, 4, kstrong, _q_a, prefix_5, suffix_5)();
                /*@
                produce_lem_ptr_chunk atomic_block(
                    part_finish_input::<'a>(_t, parts, 4, kstrong, _q_a, prefix_5, suffix_5),
                    part_finish_output::<'a>(_t, parts, 4, _q_a, prefix_5))() {
                    finish_native_part_prefix_m::<'a>(_t, parts, 4, kstrong, _q_a, prefix_5, suffix_5);
                } { perform_atomically(); }
                @*/
                //@ open part_finish_output::<'a>(_t, parts, 4, _q_a, prefix_5)();
                //@ open digits_first_read_pending(buf as *u8, false, 0);
                unsafe { parts[..4].assume_init_ref/*@::<Part<'a>, 'a>@*/() }
            } else {
                // SAFETY: we just initialized the elements `..2`.
                //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?final_values_6);
            //@ close array::<MaybeUninit<Part<'a>>>(p, parts.len(), final_values_6);
                //@ array_split::<MaybeUninit<Part<'a>>>(p, 2);
                //@ foreach_split(final_values_6, own::<MaybeUninit<Part<'a>>>(_t), 2);
                //@ let prefix_6 = take(2, final_values_6);
                //@ let suffix_6 = drop(2, final_values_6);
                //@ close part_finish_input::<'a>(_t, parts, 2, kstrong, _q_a, prefix_6, suffix_6)();
                /*@
                produce_lem_ptr_chunk atomic_block(
                    part_finish_input::<'a>(_t, parts, 2, kstrong, _q_a, prefix_6, suffix_6),
                    part_finish_output::<'a>(_t, parts, 2, _q_a, prefix_6))() {
                    finish_native_part_prefix_m::<'a>(_t, parts, 2, kstrong, _q_a, prefix_6, suffix_6);
                } { perform_atomically(); }
                @*/
                //@ open part_finish_output::<'a>(_t, parts, 2, _q_a, prefix_6)();
                //@ open digits_first_read_pending(buf as *u8, false, 0);
                unsafe { parts[..2].assume_init_ref/*@::<Part<'a>, 'a>@*/() }
            }
        }
    }
}

fn determine_sign<'b>(sign: Sign, decoded: &'b FullDecoded, negative: bool) -> &'static str 
/*@
req thread_token(?_t) &*& [? _q_b]lifetime_token('b) &*&
    std::num::imp::flt2dec::Sign_own(_t, sign) &*&
    [_]std::num::imp::flt2dec::decoder::FullDecoded_share('b, _t, decoded); @*/
/*@ ens thread_token(_t) &*& [_q_b]lifetime_token('b) &*& [_]str_share('static, _t, result); @*/
/*@ on_unwind_ens false;
@*/
{
    //@ open std::num::imp::flt2dec::Sign_own(_t, sign);
    //@ open [_]std::num::imp::flt2dec::decoder::FullDecoded_share('b, _t, decoded);
    //@ assert [_]exists::<FullDecoded>(?v);
    //@ let frac = open_frac_borrow('b, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded, v), _q_b);
    //@ open [frac]std::num::imp::flt2dec::decoder::FullDecoded_value(decoded, v)();
    match (*decoded, sign) {
        (FullDecoded::Nan, _) => "",
        (_, Sign::Minus) => {
            if negative {
                "-"
            } else {
                ""
            }
        }
        (_, Sign::MinusPlus) => {
            if negative {
                "-"
            } else {
                "+"
            }
        }
        }
    /*@ {
    let result = `$_9`;
    close [frac]std::num::imp::flt2dec::decoder::FullDecoded_value(decoded, v)();
    close_frac_borrow(frac, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded, v));
    assert [?fs](result as *u8)[..result.len()] |-> ?bs;
    close [fs]mk_array::<u8>(result as *u8, result.len(), bs)();
    close scaledp(fs, mk_array::<u8>(result as *u8, result.len(), bs))();
    borrow('static, scaledp(fs, mk_array::<u8>(result as *u8, result.len(), bs)));
    leak borrow_end_token('static, scaledp(fs, mk_array::<u8>(result as *u8, result.len(), bs)));
    full_borrow_into_frac('static, scaledp(fs, mk_array::<u8>(result as *u8, result.len(), bs)));
    frac_borrow_implies_scaled('static, fs, mk_array::<u8>(result as *u8, result.len(), bs));
    close exists(bs);
    close str_share('static, _t, result);
    leak str_share('static, _t, result);
    } @*/
}


/*@
pred payload_value(p: *Decoded, v: Decoded;) = *p |-> v;
pred decoded_scope(p: *FullDecoded, child: *Decoded, v: Decoded, k: lifetime_t) =
    borrow_end_token(k, scaledp(1/8, std::num::imp::flt2dec::decoder::Decoded_value(child, v))) &*&
    borrow_end_token(k, scaledp(1/2, ref_initialized_(child))) &*&
    ref_readonly_end_token(child, p as *Decoded, 1/8) &*&
    [1/8](*(p as *Decoded) |-> v) &*&
    [1/4]niche_payload_read_ticket::<FullDecoded,Decoded>(p, p as *Decoded, v);
pred decoded_scope_live(p: *FullDecoded, child: *Decoded, v: Decoded, k: lifetime_t) =
    decoded_scope(p, child, v, k) &*& [1/2]ref_initialized(child);
lem finish_decoded_scope(p: *FullDecoded)
    nonghost_callers_only
    req decoded_scope_live(p, ?child, ?v, ?k) &*& lifetime_token(k);
    ens [1/4](*p |-> FullDecoded::Finite(v));
{
    open decoded_scope_live(p, child, v, k);
    open decoded_scope(p, child, v, k);
    end_lifetime(k);
    borrow_end(k, scaledp(1/8, std::num::imp::flt2dec::decoder::Decoded_value(child, v)));
    open scaledp(1/8, std::num::imp::flt2dec::decoder::Decoded_value(child, v))();
    open [1/8]std::num::imp::flt2dec::decoder::Decoded_value(child, v)();
    borrow_end(k, scaledp(1/2, ref_initialized_(child)));
    open scaledp(1/2, ref_initialized_(child))();
    open [1/2]ref_initialized_::<Decoded>(child)();
    merge_fractions ref_initialized::<Decoded>(child);
    end_ref_readonly::<Decoded>(child);
    close [1/8]payload_value(p as *Decoded,v);
    close [1/8]payload_value(p as *Decoded,v);
    merge_fractions payload_value(p as *Decoded,v);
    open [1/4]payload_value(p as *Decoded,v);
    close_niche_payload_read(p,v);
}
pred decoded_scope_pending(k: lifetime_t, p: *FullDecoded) =
    decoded_scope_live(p, ?child, ?v, k) &*& [1/4](*p |-> FullDecoded::Finite(v));
lem finish_pending_scope(k: lifetime_t, p: *FullDecoded)
    nonghost_callers_only
    req decoded_scope_pending(k,p) &*& lifetime_token(k);
    ens [1/2](*p |-> ?v);
{
    open decoded_scope_pending(k,p);
    assert decoded_scope_live(p, ?child, ?v, k);
    finish_decoded_scope(p);
    let fd = FullDecoded::Finite(v);
    close [1/4]merge_decoded_value(p,fd);
    close [1/4]merge_decoded_value(p,fd);
    merge_fractions merge_decoded_value(p,fd);
    open [1/2]merge_decoded_value(p,fd);
}
lem dispose_decoded_scope(k: lifetime_t,p: *FullDecoded)
    nonghost_callers_only
    req decoded_scope_pending(k,p) &*& lifetime_token(k);
    ens true;
{
    finish_pending_scope(k,p);
    assert [1/2](*p |-> ?fd);
    close [1/2]merge_decoded_value(p,fd);
    leak [1/2]merge_decoded_value(p,fd);
}
@*/
/*@
pred caller_pending<'a>(t: thread_id_t, buf: *[MaybeUninit<u8>], parts: *[MaybeUninit<Part<'a>>], stage: i32, k: lifetime_t, p: *FullDecoded) =
    if stage == 0 {
        full_borrow('a, slice_full_borrow_content::<MaybeUninit<u8>>(t, buf)) &*&
        full_borrow('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(t, parts))
    } else {
        if stage == 1 { full_borrow('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(t, parts)) }
        else { if stage == 3 { full_borrow('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(t, parts)) &*& decoded_scope_pending(k,p) } else { true } }
    };
lem discard_caller_pending<'a>(t: thread_id_t, buf: *[MaybeUninit<u8>], parts: *[MaybeUninit<Part<'a>>], k: lifetime_t, p: *FullDecoded)
    nonghost_callers_only
    req caller_pending::<'a>(t, buf, parts, ?stage, k, p) &*& lifetime_token(k);
    ens true;
{
    open caller_pending::<'a>(t, buf, parts, stage, k, p);
    if stage == 0 {
        leak full_borrow('a, slice_full_borrow_content::<MaybeUninit<u8>>(t, buf));
        leak full_borrow('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(t, parts));
        end_lifetime(k);
    } else {
        if stage == 1 {
            leak full_borrow('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(t, parts));
            end_lifetime(k);
        } else {
            if stage == 3 {
                leak full_borrow('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(t, parts));
                dispose_decoded_scope(k,p);
            } else { end_lifetime(k); }
        }
    }
}
@*/
fn digits_to_exp_str<'a>(
    buf: &'a [u8],
    exp: i16,
    frac_digits: usize,
    upper: bool,
    parts: &'a mut [MaybeUninit<Part<'a>>],
) -> &'a [Part<'a>]
/*@ unwind_cleanup {
    assert digits_first_read_pending(buf as *u8, ?first_read_active, ?first_read_fraction);
    open digits_first_read_pending(buf as *u8, first_read_active, first_read_fraction);
    if first_read_active {
        let first_read_p = buf as *u8;
        open [first_read_fraction]array(first_read_p, 1, _);
        open [first_read_fraction]array(first_read_p + 1, 0, _);
        close [first_read_fraction]u8_full_borrow_content(_t, first_read_p)();
        close_frac_borrow(first_read_fraction, u8_full_borrow_content(_t, first_read_p));
        close u8_share('a, _t, first_read_p);
        leak u8_share('a, _t, first_read_p);
        close array_share::<u8>('a, _t, first_read_p, buf.len());
        close slice_share::<u8>()('a, _t, buf);
        leak slice_share::<u8>()('a, _t, buf);
    }
} @*/
{
    //@ close digits_first_read_pending(buf as *u8, false, 0);
    //@ if buf.len() == 0 { leak full_borrow('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)); }
    //@ close exists::<bool>(false);
    assert!(!buf.is_empty/*@::<u8, 'a>@*/());
    //@ let input_p = buf as *u8;
    //@ open [_]slice_share::<u8>()('a, _t, buf);
    //@ array_share_nonnegative::<u8>('a, _t, input_p, buf.len());
    //@ open [_]array_share::<u8>('a, _t, input_p, buf.len());
    //@ open [_]u8_share('a, _t, input_p);
    //@ let read_fraction = open_frac_borrow('a, u8_full_borrow_content(_t, input_p), _q_a);
    //@ open [read_fraction]u8_full_borrow_content(_t, input_p)();
    //@ assert [read_fraction](*input_p |-> ?first);
    //@ points_to_limits(input_p);
    //@ close [read_fraction]array(input_p + 1, 0, nil);
    //@ close [read_fraction]array(input_p, 1, cons(first, nil));
    //@ open digits_first_read_pending(buf as *u8, false, 0);
    //@ close digits_first_read_pending(buf as *u8, true, read_fraction);
    //@ if first <= 48 { leak full_borrow('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)); }
    assert!(buf[0] > b'0');
    /*@ {
        open [read_fraction]array(input_p, 1, _);
        open [read_fraction]array(input_p + 1, 0, _);
        close [read_fraction]u8_full_borrow_content(_t, input_p)();
        close_frac_borrow(read_fraction, u8_full_borrow_content(_t, input_p));
        close u8_share('a, _t, input_p);
        leak u8_share('a, _t, input_p);
        close array_share::<u8>('a, _t, input_p, buf.len());
        close slice_share::<u8>()('a, _t, buf);
        leak slice_share::<u8>()('a, _t, buf);
        open digits_first_read_pending(buf as *u8, true, read_fraction);
        close digits_first_read_pending(buf as *u8, false, 0);
    } @*/
    //@ if parts.len() < 6 { leak full_borrow('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)); }
    assert!(parts.len() >= 6);
    //@ let kstrong = open_full_borrow_strong('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts), _q_a);
    //@ let p = parts as *MaybeUninit<Part<'a>>;
    //@ open slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)();
    //@ assert array::<MaybeUninit<Part<'a>>>(parts as *MaybeUninit<Part<'a>>, parts.len(), ?old_cells);

    let mut n = 0;

    //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?exp_before_1);
    parts[n] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(&buf[..1]));
    //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?after_first_slice);
    //@ assert mu_part(nth(n, after_first_slice)) == Part::Copy(?first_slice);
    //@ u8_slice_subrange::<'a>(_t, buf, 0, 1, first_slice);
    //@ close Shared_ref_own::<'a, [u8]>()(_t, first_slice);
    //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(first_slice));
    //@ initialized_owner::<Part<'a>>(_t, Part::Copy(first_slice));
    //@ replace_mu_owners::<Part<'a>>(exp_before_1, _t, n, MaybeUninit::new::<Part<'a>>(Part::Copy(first_slice)));
    //@ initialized_next_part::<'a>(exp_before_1, n, MaybeUninit::new::<Part<'a>>(Part::Copy(first_slice)));
    n += 1;

    // The first generated digit becomes the integral digit, anything after that is already part of
    // the fractional portion we can emit verbatim.
    let actual_frac_digits = buf.len() - 1;
    if actual_frac_digits > 0 || frac_digits > 0 {
        // Emit a decimal point either when we already have fractional digits or when the requested
        // precision needs trailing zeroes after the radix point.
        //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?exp_before_2);
        parts[n] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"."));
        //@ assert Shared_ref_own::<'static, [u8; 1]>()(_t, ?exp_literal_array_2);
        //@ share_static_byte_literal::<'a, 1>(_t, exp_literal_array_2);
        //@ let exp_literal_bytes_2 = ptr_unsize_array::<u8>(exp_literal_array_2 as pointer, 1);
        //@ close Shared_ref_own::<'a, [u8]>()(_t, exp_literal_bytes_2);
        //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(exp_literal_bytes_2));
        //@ initialized_owner::<Part<'a>>(_t, Part::Copy(exp_literal_bytes_2));
        //@ replace_mu_owners::<Part<'a>>(exp_before_2, _t, n, MaybeUninit::new::<Part<'a>>(Part::Copy(exp_literal_bytes_2)));
        //@ initialized_next_part::<'a>(exp_before_2, n, MaybeUninit::new::<Part<'a>>(Part::Copy(exp_literal_bytes_2)));
        n += 1;
        if actual_frac_digits > 0 {
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?exp_before_3);
            parts[n] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(&buf[1..]));
    //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?after_rest_slice);
    //@ assert mu_part(nth(n, after_rest_slice)) == Part::Copy(?rest_slice);
            //@ u8_slice_subrange::<'a>(_t, buf, 1, buf.len(), rest_slice);
            //@ close Shared_ref_own::<'a, [u8]>()(_t, rest_slice);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(rest_slice));
            //@ initialized_owner::<Part<'a>>(_t, Part::Copy(rest_slice));
            //@ replace_mu_owners::<Part<'a>>(exp_before_3, _t, n, MaybeUninit::new::<Part<'a>>(Part::Copy(rest_slice)));
            //@ initialized_next_part::<'a>(exp_before_3, n, MaybeUninit::new::<Part<'a>>(Part::Copy(rest_slice)));
            n += 1;
        }
        if frac_digits > actual_frac_digits {
            // format_exact exhausted the meaningful digits, so extend the fractional part with
            // zeroes up to the requested precision.
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?exp_before_4);
            parts[n] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Zero(frac_digits - actual_frac_digits));
            //@ close usize_own(_t, frac_digits - actual_frac_digits);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Zero(frac_digits - actual_frac_digits));
            //@ initialized_owner::<Part<'a>>(_t, Part::Zero(frac_digits - actual_frac_digits));
            //@ replace_mu_owners::<Part<'a>>(exp_before_4, _t, n, MaybeUninit::new::<Part<'a>>(Part::Zero(frac_digits - actual_frac_digits)));
            //@ initialized_next_part::<'a>(exp_before_4, n, MaybeUninit::new::<Part<'a>>(Part::Zero(frac_digits - actual_frac_digits)));
            n += 1;
        }
    }

    // 0.1234 x 10^exp = 1.234 x 10^(exp-1)
    let exp = exp as i32 - 1; // avoid underflow when exp is i16::MIN
    if exp < 0 {
        //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?exp_before_5);
        parts[n] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(if upper { b"E-" } else { b"e-" }));
        //@ assert Shared_ref_own::<'static, [u8; 2]>()(_t, ?exp_literal_array_5);
        //@ share_static_byte_literal::<'a, 2>(_t, exp_literal_array_5);
        //@ let exp_literal_bytes_5 = ptr_unsize_array::<u8>(exp_literal_array_5 as pointer, 2);
        //@ close Shared_ref_own::<'a, [u8]>()(_t, exp_literal_bytes_5);
        //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(exp_literal_bytes_5));
        //@ initialized_owner::<Part<'a>>(_t, Part::Copy(exp_literal_bytes_5));
        //@ replace_mu_owners::<Part<'a>>(exp_before_5, _t, n, MaybeUninit::new::<Part<'a>>(Part::Copy(exp_literal_bytes_5)));
        //@ initialized_next_part::<'a>(exp_before_5, n, MaybeUninit::new::<Part<'a>>(Part::Copy(exp_literal_bytes_5)));
        //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?exp_before_6);
        parts[n + 1] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Num(-exp as u16));
    //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?after_negative_exponent_number);
    //@ assert mu_part(nth(n + 1, after_negative_exponent_number)) == Part::Num(?negative_exponent_number);
        //@ close u16_own(_t, negative_exponent_number);
        //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Num(negative_exponent_number));
        //@ initialized_owner::<Part<'a>>(_t, Part::Num(negative_exponent_number));
        //@ replace_mu_owners::<Part<'a>>(exp_before_6, _t, n + 1, MaybeUninit::new::<Part<'a>>(Part::Num(negative_exponent_number)));
        //@ initialized_next_part::<'a>(exp_before_6, n + 1, MaybeUninit::new::<Part<'a>>(Part::Num(negative_exponent_number)));
    } else {
        //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?exp_before_7);
        parts[n] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(if upper { b"E" } else { b"e" }));
        //@ assert Shared_ref_own::<'static, [u8; 1]>()(_t, ?exp_literal_array_7);
        //@ share_static_byte_literal::<'a, 1>(_t, exp_literal_array_7);
        //@ let exp_literal_bytes_7 = ptr_unsize_array::<u8>(exp_literal_array_7 as pointer, 1);
        //@ close Shared_ref_own::<'a, [u8]>()(_t, exp_literal_bytes_7);
        //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(exp_literal_bytes_7));
        //@ initialized_owner::<Part<'a>>(_t, Part::Copy(exp_literal_bytes_7));
        //@ replace_mu_owners::<Part<'a>>(exp_before_7, _t, n, MaybeUninit::new::<Part<'a>>(Part::Copy(exp_literal_bytes_7)));
        //@ initialized_next_part::<'a>(exp_before_7, n, MaybeUninit::new::<Part<'a>>(Part::Copy(exp_literal_bytes_7)));
        //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?exp_before_8);
        parts[n + 1] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Num(exp as u16));
    //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?after_positive_exponent_number);
    //@ assert mu_part(nth(n + 1, after_positive_exponent_number)) == Part::Num(?positive_exponent_number);
        //@ close u16_own(_t, positive_exponent_number);
        //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Num(positive_exponent_number));
        //@ initialized_owner::<Part<'a>>(_t, Part::Num(positive_exponent_number));
        //@ replace_mu_owners::<Part<'a>>(exp_before_8, _t, n + 1, MaybeUninit::new::<Part<'a>>(Part::Num(positive_exponent_number)));
        //@ initialized_next_part::<'a>(exp_before_8, n + 1, MaybeUninit::new::<Part<'a>>(Part::Num(positive_exponent_number)));
    }
    // SAFETY: we just initialized the elements `..n + 2`.
    //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?final_values);
    //@ close array::<MaybeUninit<Part<'a>>>(p, parts.len(), final_values);
    //@ array_split::<MaybeUninit<Part<'a>>>(p, n + 2);
    //@ foreach_split(final_values, own::<MaybeUninit<Part<'a>>>(_t), n + 2);
    //@ let prefix = take(n + 2, final_values);
    //@ let suffix = drop(n + 2, final_values);
    //@ close part_finish_input::<'a>(_t, parts, n + 2, kstrong, _q_a, prefix, suffix)();
    /*@
    produce_lem_ptr_chunk atomic_block(
        part_finish_input::<'a>(_t, parts, n + 2, kstrong, _q_a, prefix, suffix),
        part_finish_output::<'a>(_t, parts, n + 2, _q_a, prefix))() {
        finish_native_part_prefix_m::<'a>(_t, parts, n + 2, kstrong, _q_a, prefix, suffix);
    } { perform_atomically(); }
    @*/
    //@ open part_finish_output::<'a>(_t, parts, n + 2, _q_a, prefix)();
    //@ open digits_first_read_pending(buf as *u8, false, 0);
    unsafe { parts[..n + 2].assume_init_ref/*@::<Part<'a>, 'a>@*/() }
}

fn estimate_max_buf_len(exp: i16) -> usize
/*@ req true; @*/
/*@ ens 21 <= result &*& result <= 24597; @*/
/*@ on_unwind_ens false; @*/
{
    21 + ((if exp < 0 { -12 } else { 5 } * exp as i32) as usize >> 4)
}

/*@
pred_ctor mutable_prefix_context<T>(t: thread_id_t, parent: *[T], prefix: *[T], suffix: list<T>)() =
    prefix as *T == parent as *T &*& 0 <= prefix.len() &*& prefix.len() <= parent.len() &*&
    slice_ptr_valid::<T>(parent as *T,parent.len()) == true &*&
    (parent as *T)[prefix.len()..parent.len()] |-> suffix &*& foreach(suffix,own::<T>(t));

pred_ctor mutable_prefix_finish_input<T,'a>(t: thread_id_t,parent: *[T],prefix: *[T],kstrong: lifetime_t,q: real)() =
    close_full_borrow_token_strong(kstrong,slice_full_borrow_content::<T>(t,parent),q,'a) &*&
    lifetime_inclusion('a,kstrong) == true &*& prefix as *T == parent as *T &*& 0 <= prefix.len() &*& prefix.len() <= parent.len() &*&
    slice_ptr_valid::<T>(parent as *T,parent.len()) == true &*&
    (parent as *T)[..parent.len()] |-> ?values &*& foreach(values,own::<T>(t));
pred_ctor mutable_prefix_finish_output<T,'a>(t: thread_id_t,prefix: *[T],q: real)() =
    [q]lifetime_token('a) &*& full_borrow('a,slice_full_borrow_content::<T>(t,prefix));

lem finish_mutable_prefix_m<T,'a>(t: thread_id_t,parent: *[T],prefix: *[T],kstrong: lifetime_t,q: real)
    req atomic_mask(MaskTop) &*& mutable_prefix_finish_input::<T,'a>(t,parent,prefix,kstrong,q)();
    ens atomic_mask(MaskTop) &*& mutable_prefix_finish_output::<T,'a>(t,prefix,q)();
{
    open mutable_prefix_finish_input::<T,'a>(t,parent,prefix,kstrong,q)();
    let p = parent as *T;
    let n = prefix.len();
    assert p[..parent.len()] |-> ?values;
    array_split(p,n);
    foreach_split(values,own::<T>(t),n);
    assert slice_ptr_valid::<T>(prefix as *T,n) == true;
    close slice_full_borrow_content::<T>(t,prefix)();
    {
    produce_lem_ptr_chunk full_borrow_convert_strong(mutable_prefix_context::<T>(t,parent,prefix,drop(n,values)),
        slice_full_borrow_content::<T>(t,prefix),kstrong,slice_full_borrow_content::<T>(t,parent))() {
        open mutable_prefix_context::<T>(t,parent,prefix,drop(n,values))();
        open slice_full_borrow_content::<T>(t,prefix)();
        assert (prefix as *T)[..n] |-> ?new_prefix;
        array_join(p);
        foreach_append(new_prefix,drop(n,values));
        close slice_full_borrow_content::<T>(t,parent)();
    } {
        close mutable_prefix_context::<T>(t,parent,prefix,drop(n,values))();
        close_full_borrow_strong_m(kstrong,slice_full_borrow_content::<T>(t,parent),slice_full_borrow_content::<T>(t,prefix));
    }
    }
    full_borrow_mono(kstrong,'a,slice_full_borrow_content::<T>(t,prefix));
    close mutable_prefix_finish_output::<T,'a>(t,prefix,q)();
}
@*/


pub fn to_shortest_str<'a, T, F>(
    mut format_shortest: F,
    v: T,
    sign: Sign,
    frac_digits: usize,
    buf: &'a mut [MaybeUninit<u8>],
    parts: &'a mut [MaybeUninit<Part<'a>>],
) -> Formatted<'a>
where
    T: DecodableFloat,
    F: FnMut(&Decoded, &'a mut [MaybeUninit<u8>]) -> (&'a [u8], i16),
/*@
req thread_token(?_t) &*& _t == currentThread &*& [? _q_a]lifetime_token('a) &*& <F>.own(_t, format_shortest) &*& <T>.own(_t, v) &*&
    std::num::imp::flt2dec::Sign_own(_t, sign) &*&
    full_borrow('a, slice_full_borrow_content::<MaybeUninit<u8>>(_t, buf)) &*&
    full_borrow('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)); @*/
/*@ ens thread_token(_t) &*& [_q_a]lifetime_token('a) &*& std::num::imp::fmt::Formatted_own::<'a>()(_t, result) &*&
    lifetime_token(?caller_k) &*& caller_pending::<'a>(_t, buf, parts, ?stage, caller_k, ?caller_p); @*/
/*@ on_unwind_ens thread_token(_t) &*& [_q_a]lifetime_token('a) &*& lifetime_token(?caller_k) &*& caller_pending::<'a>(_t, buf, parts, ?stage, caller_k, ?caller_p); @*/
/*@ unwind_cleanup {
    assert caller_pending::<'a>(_t, buf, parts, ?cleanup_stage, ?cleanup_k, ?cleanup_p);
    if cleanup_stage == 3 {
        open caller_pending::<'a>(_t, buf, parts, cleanup_stage, cleanup_k, cleanup_p);
        finish_pending_scope(cleanup_k,cleanup_p);
        let cleanup_post = begin_lifetime();
        close caller_pending::<'a>(_t, buf, parts, 1, cleanup_post, 0 as *FullDecoded);
    }
} @*/
/*@ safety_proof {
    let outcome = call();
    match outcome {
        returning(ret) => { assert caller_pending::<'a>(_t, buf, parts, ?stage, ?k, ?p); discard_caller_pending::<'a>(_t, buf, parts, k, p); }
        unwinding => { assert caller_pending::<'a>(_t, buf, parts, ?stage, ?k, ?p); discard_caller_pending::<'a>(_t, buf, parts, k, p); }
    }
}
@*/

{
    //@ let k_scope = begin_lifetime();
    //@ let input_buf = buf;
    //@ open std::num::imp::flt2dec::Sign_own(_t, sign);
    //@ if parts.len() < 4 { close caller_pending::<'a>(_t, buf, parts, 0, k_scope, 0 as *FullDecoded); leak <T>.own(_t, v); }
    assert!(parts.len() >= 4);
    //@ if buf.len() < 17 { close caller_pending::<'a>(_t, buf, parts, 0, k_scope, 0 as *FullDecoded); leak <T>.own(_t, v); }
    assert!(buf.len() >= MAX_SIG_DIGITS);

    //@ close caller_pending::<'a>(_t, buf, parts, 0, k_scope, 0 as *FullDecoded);
    let (negative, full_decoded) = decode/*@::<T>@*/(v);
    //@ open caller_pending::<'a>(_t, buf, parts, 0, k_scope, 0 as *FullDecoded);
    //@ assert <(bool, FullDecoded)>.own(_t, ?decoded_pair);
    //@ open_tuple_2_own::<bool, FullDecoded>(_t, decoded_pair);
    //@ assert [1/2](*(&full_decoded) |-> ?fd);
    //@ leak std::num::imp::flt2dec::decoder::FullDecoded_own(_t, fd);
    //@ let kd = begin_lifetime();
    //@ let decoded_ref = precreate_ref::<FullDecoded>(&full_decoded);
    //@ init_ref_readonly::<FullDecoded>(decoded_ref, 1/2);
    //@ close [1/4]std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd)();
    //@ close scaledp(1/4, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd))();
    //@ borrow(kd, scaledp(1/4, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd)));
    //@ full_borrow_into_frac(kd, scaledp(1/4, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd)));
    //@ frac_borrow_implies_scaled(kd, 1/4, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd));
    //@ close exists::<FullDecoded>(fd);
    //@ leak exists::<FullDecoded>(fd);
    //@ close std::num::imp::flt2dec::decoder::FullDecoded_share(kd, _t, decoded_ref);
    //@ leak std::num::imp::flt2dec::decoder::FullDecoded_share(kd, _t, decoded_ref);
    //@ close std::num::imp::flt2dec::Sign_own(_t, sign);
    let next_sign;
    {
        //@ let_lft 'd = kd;
        next_sign = determine_sign/*@::<'d>@*/(sign, &full_decoded, negative);
    }
    let sign = next_sign;
    //@ end_lifetime(kd);
    //@ borrow_end(kd, scaledp(1/4, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd)));
    //@ open scaledp(1/4, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd))();
    //@ open [1/4]std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd)();
    //@ end_ref_readonly::<FullDecoded>(decoded_ref);
    //@ close [1/4]merge_decoded_value(&full_decoded, fd);
    //@ close [1/4]merge_decoded_value(&full_decoded, fd);
    //@ merge_fractions merge_decoded_value(&full_decoded, fd);
    //@ open [1/2]merge_decoded_value(&full_decoded, fd);
    /*@
    match fd {
        FullDecoded::Finite(dv) => {
            open [_]std::num::imp::flt2dec::decoder::FullDecoded_own(_t, fd);
            close [1/4]merge_decoded_value(&full_decoded, fd);
            open_niche_payload_read(&full_decoded, dv);
            let payload_ref = precreate_ref::<Decoded>(&full_decoded as *Decoded);
            init_ref_readonly::<Decoded>(payload_ref, 1/2);
            let kf = k_scope;
            close [1/8]std::num::imp::flt2dec::decoder::Decoded_value(payload_ref, dv)();
            close scaledp(1/8, std::num::imp::flt2dec::decoder::Decoded_value(payload_ref, dv))();
            borrow(kf, scaledp(1/8, std::num::imp::flt2dec::decoder::Decoded_value(payload_ref, dv)));
            full_borrow_into_frac(kf, scaledp(1/8, std::num::imp::flt2dec::decoder::Decoded_value(payload_ref, dv)));
            frac_borrow_implies_scaled(kf, 1/8, std::num::imp::flt2dec::decoder::Decoded_value(payload_ref, dv));
            close [1/2]ref_initialized_::<Decoded>(payload_ref)();
            close scaledp(1/2, ref_initialized_(payload_ref))();
            borrow(kf, scaledp(1/2, ref_initialized_(payload_ref)));
            full_borrow_into_frac(kf, scaledp(1/2, ref_initialized_(payload_ref)));
            frac_borrow_implies_scaled(kf, 1/2, ref_initialized_(payload_ref));
            close exists::<Decoded>(dv);
            leak exists::<Decoded>(dv);
            close std::num::imp::flt2dec::decoder::Decoded_share(kf, _t, payload_ref);
            leak std::num::imp::flt2dec::decoder::Decoded_share(kf, _t, payload_ref);
            close decoded_scope(&full_decoded, payload_ref, dv, kf);
            open [1/4]merge_decoded_value(&full_decoded, fd);
        }
        FullDecoded::Nan => {}
        FullDecoded::Infinite => {}
        FullDecoded::Zero => {}
    }
    @*/
    match full_decoded {
        FullDecoded::Nan => {
            //@ leak full_borrow('a, slice_full_borrow_content::<MaybeUninit<u8>>(_t, buf));
            //@ let kstrong = open_full_borrow_strong('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts), _q_a);
            //@ let p = parts as *MaybeUninit<Part<'a>>;
            //@ open slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)();

            
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_1);
parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"NaN"));
            //@ assert Shared_ref_own::<'static, [u8; 3]>()(_t, ?lit_1);
            //@ share_static_byte_literal::<'a, 3>(_t, lit_1);
            //@ let bytes_1 = ptr_unsize_array::<u8>(lit_1 as pointer, 3);
            //@ close Shared_ref_own::<'a, [u8]>()(_t, bytes_1);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(bytes_1));
            //@ initialized_owner::<Part<'a>>(_t, Part::Copy(bytes_1));
            //@ replace_mu_owners::<Part<'a>>(before_1, _t, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_1)));
            //@ initialized_next_part::<'a>(before_1, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_1)));

            // SAFETY: we just initialized the elements `..1`.
            
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?final_0);
            //@ close array::<MaybeUninit<Part<'a>>>(p, parts.len(), final_0);
            //@ array_split::<MaybeUninit<Part<'a>>>(p, 1);
            //@ foreach_split(final_0, own::<MaybeUninit<Part<'a>>>(_t), 1);
            //@ let prefix_0 = take(1, final_0);
            //@ let suffix_0 = drop(1, final_0);
            //@ close part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_0, suffix_0)();
            /*@
            produce_lem_ptr_chunk atomic_block(
                part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_0, suffix_0),
                part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_0))() {
                finish_native_part_prefix_m::<'a>(_t, parts, 1, kstrong, _q_a, prefix_0, suffix_0);
            } { perform_atomically(); }
            @*/
            //@ open part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_0)();
//@ close caller_pending::<'a>(_t, input_buf, parts, 2, k_scope, 0 as *FullDecoded);
            Formatted { sign, parts: unsafe { parts[..1].assume_init_ref/*@::<Part<'a>, 'a>@*/() } }
            /*@ {
            let formatted_tail = `$_0`;
            close Shared_ref_own::<'static, str>()(_t, formatted_tail.sign);
            close Shared_ref_own::<'a, [Part<'a>]>()(_t, formatted_tail.parts);
            close std::num::imp::fmt::Formatted_own::<'a>()(_t, formatted_tail);
            } @*/
        }
        FullDecoded::Infinite => {
            //@ leak full_borrow('a, slice_full_borrow_content::<MaybeUninit<u8>>(_t, buf));
            //@ let kstrong = open_full_borrow_strong('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts), _q_a);
            //@ let p = parts as *MaybeUninit<Part<'a>>;
            //@ open slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)();

            
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_2);
parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"inf"));
            //@ assert Shared_ref_own::<'static, [u8; 3]>()(_t, ?lit_2);
            //@ share_static_byte_literal::<'a, 3>(_t, lit_2);
            //@ let bytes_2 = ptr_unsize_array::<u8>(lit_2 as pointer, 3);
            //@ close Shared_ref_own::<'a, [u8]>()(_t, bytes_2);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(bytes_2));
            //@ initialized_owner::<Part<'a>>(_t, Part::Copy(bytes_2));
            //@ replace_mu_owners::<Part<'a>>(before_2, _t, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_2)));
            //@ initialized_next_part::<'a>(before_2, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_2)));

            // SAFETY: we just initialized the elements `..1`.
            
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?final_1);
            //@ close array::<MaybeUninit<Part<'a>>>(p, parts.len(), final_1);
            //@ array_split::<MaybeUninit<Part<'a>>>(p, 1);
            //@ foreach_split(final_1, own::<MaybeUninit<Part<'a>>>(_t), 1);
            //@ let prefix_1 = take(1, final_1);
            //@ let suffix_1 = drop(1, final_1);
            //@ close part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_1, suffix_1)();
            /*@
            produce_lem_ptr_chunk atomic_block(
                part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_1, suffix_1),
                part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_1))() {
                finish_native_part_prefix_m::<'a>(_t, parts, 1, kstrong, _q_a, prefix_1, suffix_1);
            } { perform_atomically(); }
            @*/
            //@ open part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_1)();
//@ close caller_pending::<'a>(_t, input_buf, parts, 2, k_scope, 0 as *FullDecoded);
            Formatted { sign, parts: unsafe { parts[..1].assume_init_ref/*@::<Part<'a>, 'a>@*/() } }
            /*@ {
            let formatted_tail = `$_0`;
            close Shared_ref_own::<'static, str>()(_t, formatted_tail.sign);
            close Shared_ref_own::<'a, [Part<'a>]>()(_t, formatted_tail.parts);
            close std::num::imp::fmt::Formatted_own::<'a>()(_t, formatted_tail);
            } @*/
        }
        FullDecoded::Zero => {
            //@ leak full_borrow('a, slice_full_borrow_content::<MaybeUninit<u8>>(_t, buf));
            //@ let kstrong = open_full_borrow_strong('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts), _q_a);
            //@ let p = parts as *MaybeUninit<Part<'a>>;
            //@ open slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)();

            if frac_digits > 0 {
                // [0.][0000]
                
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_3);
parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"0."));
            //@ assert Shared_ref_own::<'static, [u8; 2]>()(_t, ?lit_3);
            //@ share_static_byte_literal::<'a, 2>(_t, lit_3);
            //@ let bytes_3 = ptr_unsize_array::<u8>(lit_3 as pointer, 2);
            //@ close Shared_ref_own::<'a, [u8]>()(_t, bytes_3);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(bytes_3));
            //@ initialized_owner::<Part<'a>>(_t, Part::Copy(bytes_3));
            //@ replace_mu_owners::<Part<'a>>(before_3, _t, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_3)));
            //@ initialized_next_part::<'a>(before_3, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_3)));

                
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_4);
parts[1] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Zero(frac_digits));
            //@ close usize_own(_t, frac_digits);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Zero(frac_digits));
            //@ initialized_owner::<Part<'a>>(_t, Part::Zero(frac_digits));
            //@ replace_mu_owners::<Part<'a>>(before_4, _t, 1, MaybeUninit::new::<Part<'a>>(Part::Zero(frac_digits)));
            //@ initialized_next_part::<'a>(before_4, 1, MaybeUninit::new::<Part<'a>>(Part::Zero(frac_digits)));

                
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?final_2);
            //@ close array::<MaybeUninit<Part<'a>>>(p, parts.len(), final_2);
            //@ array_split::<MaybeUninit<Part<'a>>>(p, 2);
            //@ foreach_split(final_2, own::<MaybeUninit<Part<'a>>>(_t), 2);
            //@ let prefix_2 = take(2, final_2);
            //@ let suffix_2 = drop(2, final_2);
            //@ close part_finish_input::<'a>(_t, parts, 2, kstrong, _q_a, prefix_2, suffix_2)();
            /*@
            produce_lem_ptr_chunk atomic_block(
                part_finish_input::<'a>(_t, parts, 2, kstrong, _q_a, prefix_2, suffix_2),
                part_finish_output::<'a>(_t, parts, 2, _q_a, prefix_2))() {
                finish_native_part_prefix_m::<'a>(_t, parts, 2, kstrong, _q_a, prefix_2, suffix_2);
            } { perform_atomically(); }
            @*/
            //@ open part_finish_output::<'a>(_t, parts, 2, _q_a, prefix_2)();
//@ close caller_pending::<'a>(_t, input_buf, parts, 2, k_scope, 0 as *FullDecoded);
            Formatted {
                    sign,
                    // SAFETY: we just initialized the elements `..2`.
                    parts: unsafe { parts[..2].assume_init_ref/*@::<Part<'a>, 'a>@*/() },
                }
            /*@ {
            let formatted_tail = `$_0`;
            close Shared_ref_own::<'static, str>()(_t, formatted_tail.sign);
            close Shared_ref_own::<'a, [Part<'a>]>()(_t, formatted_tail.parts);
            close std::num::imp::fmt::Formatted_own::<'a>()(_t, formatted_tail);
            } @*/
            } else {
                
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_5);
parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"0"));
            //@ assert Shared_ref_own::<'static, [u8; 1]>()(_t, ?lit_5);
            //@ share_static_byte_literal::<'a, 1>(_t, lit_5);
            //@ let bytes_5 = ptr_unsize_array::<u8>(lit_5 as pointer, 1);
            //@ close Shared_ref_own::<'a, [u8]>()(_t, bytes_5);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(bytes_5));
            //@ initialized_owner::<Part<'a>>(_t, Part::Copy(bytes_5));
            //@ replace_mu_owners::<Part<'a>>(before_5, _t, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_5)));
            //@ initialized_next_part::<'a>(before_5, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_5)));

                
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?final_3);
            //@ close array::<MaybeUninit<Part<'a>>>(p, parts.len(), final_3);
            //@ array_split::<MaybeUninit<Part<'a>>>(p, 1);
            //@ foreach_split(final_3, own::<MaybeUninit<Part<'a>>>(_t), 1);
            //@ let prefix_3 = take(1, final_3);
            //@ let suffix_3 = drop(1, final_3);
            //@ close part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_3, suffix_3)();
            /*@
            produce_lem_ptr_chunk atomic_block(
                part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_3, suffix_3),
                part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_3))() {
                finish_native_part_prefix_m::<'a>(_t, parts, 1, kstrong, _q_a, prefix_3, suffix_3);
            } { perform_atomically(); }
            @*/
            //@ open part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_3)();
//@ close caller_pending::<'a>(_t, input_buf, parts, 2, k_scope, 0 as *FullDecoded);
            Formatted {
                    sign,
                    // SAFETY: we just initialized the elements `..1`.
                    parts: unsafe { parts[..1].assume_init_ref/*@::<Part<'a>, 'a>@*/() },
                }
            /*@ {
            let formatted_tail = `$_0`;
            close Shared_ref_own::<'static, str>()(_t, formatted_tail.sign);
            close Shared_ref_own::<'a, [Part<'a>]>()(_t, formatted_tail.parts);
            close std::num::imp::fmt::Formatted_own::<'a>()(_t, formatted_tail);
            } @*/
            }
        }
        FullDecoded::Finite(ref decoded) => {
            //@ open decoded_scope(&full_decoded, ?child, ?dv, ?kf);
            //@ assert decoded == child;
            //@ close decoded_scope(&full_decoded, child, dv, kf);
            //@ close decoded_scope_live(&full_decoded, child, dv, kf);
            let callback_result;
            {
                //@ let_lft 'd = kf;
                //@ open [_]std::num::imp::flt2dec::decoder::Decoded_share('d, _t, decoded);
                //@ close Shared_ref_own::<'d, Decoded>()(_t, decoded);
                //@ close Mut_ref_own::<'a, [MaybeUninit<u8>]>()(_t, buf);
                //@ close_tuple_2_own::<&'d Decoded, &'a mut [MaybeUninit<u8>]>(_t, std_tuple_2_::<&'d Decoded, &'a mut [MaybeUninit<u8>]> { 0: decoded, 1: buf });
                //@ close decoded_scope_pending(k_scope,&full_decoded);
                //@ close caller_pending::<'a>(_t, buf, parts, 3, k_scope, &full_decoded);
                callback_result = format_shortest/*@::<F, (&'d Decoded, &'a mut [MaybeUninit<u8>]), 'a>@*/(decoded, buf);
            }
            let (buf, exp) = callback_result;
                //@ open caller_pending::<'a>(_t, input_buf, parts, 3, k_scope, &full_decoded);
                //@ finish_pending_scope(k_scope,&full_decoded);
                //@ let k_post = begin_lifetime();
                //@ assert <(&'a [u8], i16)>.own(_t, ?pair);
                //@ open_tuple_2_own::<&'a [u8], i16>(_t, pair);
                //@ open Shared_ref_own::<'a, [u8]>()(_t, pair.0);
                //@ close caller_pending::<'a>(_t, input_buf, parts, 2, k_post, 0 as *FullDecoded);
                Formatted { sign, parts: digits_to_dec_str/*@::<'a>@*/(buf, exp, frac_digits, parts) }
            /*@ {
            let formatted_tail = `$_0`;
            close Shared_ref_own::<'static, str>()(_t, formatted_tail.sign);
            close Shared_ref_own::<'a, [Part<'a>]>()(_t, formatted_tail.parts);
            close std::num::imp::fmt::Formatted_own::<'a>()(_t, formatted_tail);
            } @*/
        }
    }
}

pub fn to_shortest_exp_str<'a, T, F>(
    mut format_shortest: F,
    v: T,
    sign: Sign,
    dec_bounds: (i16,i16),
    upper: bool,
    buf: &'a mut [MaybeUninit<u8>],
    parts: &'a mut [MaybeUninit<Part<'a>>],
) -> Formatted<'a>
where
    T: DecodableFloat,
    F: FnMut(&Decoded, &'a mut [MaybeUninit<u8>]) -> (&'a [u8], i16),
/*@
req thread_token(?_t) &*& _t == currentThread &*& [? _q_a]lifetime_token('a) &*& <F>.own(_t, format_shortest) &*& <T>.own(_t, v) &*& <(i16,i16)>.own(_t, dec_bounds) &*&
    std::num::imp::flt2dec::Sign_own(_t, sign) &*&
    full_borrow('a, slice_full_borrow_content::<MaybeUninit<u8>>(_t, buf)) &*&
    full_borrow('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)); @*/
/*@ ens thread_token(_t) &*& [_q_a]lifetime_token('a) &*& std::num::imp::fmt::Formatted_own::<'a>()(_t, result) &*&
    lifetime_token(?caller_k) &*& caller_pending::<'a>(_t, buf, parts, ?stage, caller_k, ?caller_p); @*/
/*@ on_unwind_ens thread_token(_t) &*& [_q_a]lifetime_token('a) &*& lifetime_token(?caller_k) &*& caller_pending::<'a>(_t, buf, parts, ?stage, caller_k, ?caller_p); @*/
/*@ unwind_cleanup {
    assert caller_pending::<'a>(_t, buf, parts, ?cleanup_stage, ?cleanup_k, ?cleanup_p);
    if cleanup_stage == 3 {
        open caller_pending::<'a>(_t, buf, parts, cleanup_stage, cleanup_k, cleanup_p);
        finish_pending_scope(cleanup_k,cleanup_p);
        let cleanup_post = begin_lifetime();
        close caller_pending::<'a>(_t, buf, parts, 1, cleanup_post, 0 as *FullDecoded);
    }
} @*/
/*@ safety_proof {
    let outcome = call();
    match outcome {
        returning(ret) => { assert caller_pending::<'a>(_t, buf, parts, ?stage, ?k, ?p); discard_caller_pending::<'a>(_t, buf, parts, k, p); }
        unwinding => { assert caller_pending::<'a>(_t, buf, parts, ?stage, ?k, ?p); discard_caller_pending::<'a>(_t, buf, parts, k, p); }
    }
}
@*/

{
    //@ let k_scope = begin_lifetime();
    //@ let input_buf = buf;
    //@ open_tuple_2_own::<i16,i16>(_t, dec_bounds);
    //@ open std::num::imp::flt2dec::Sign_own(_t, sign);
    //@ if parts.len() < 6 { close caller_pending::<'a>(_t, buf, parts, 0, k_scope, 0 as *FullDecoded); leak <T>.own(_t, v); }
    assert!(parts.len() >= 6);
    //@ if buf.len() < 17 { close caller_pending::<'a>(_t, buf, parts, 0, k_scope, 0 as *FullDecoded); leak <T>.own(_t, v); }
    assert!(buf.len() >= MAX_SIG_DIGITS);

    //@ if dec_bounds.0 > dec_bounds.1 { close caller_pending::<'a>(_t, buf, parts, 0, k_scope, 0 as *FullDecoded); leak <T>.own(_t, v); }
    assert!(dec_bounds.0 <= dec_bounds.1);
    //@ close caller_pending::<'a>(_t, buf, parts, 0, k_scope, 0 as *FullDecoded);
    let (negative, full_decoded) = decode/*@::<T>@*/(v);
    //@ open caller_pending::<'a>(_t, buf, parts, 0, k_scope, 0 as *FullDecoded);
    //@ assert <(bool, FullDecoded)>.own(_t, ?decoded_pair);
    //@ open_tuple_2_own::<bool, FullDecoded>(_t, decoded_pair);
    //@ assert [1/2](*(&full_decoded) |-> ?fd);
    //@ leak std::num::imp::flt2dec::decoder::FullDecoded_own(_t, fd);
    //@ let kd = begin_lifetime();
    //@ let decoded_ref = precreate_ref::<FullDecoded>(&full_decoded);
    //@ init_ref_readonly::<FullDecoded>(decoded_ref, 1/2);
    //@ close [1/4]std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd)();
    //@ close scaledp(1/4, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd))();
    //@ borrow(kd, scaledp(1/4, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd)));
    //@ full_borrow_into_frac(kd, scaledp(1/4, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd)));
    //@ frac_borrow_implies_scaled(kd, 1/4, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd));
    //@ close exists::<FullDecoded>(fd);
    //@ leak exists::<FullDecoded>(fd);
    //@ close std::num::imp::flt2dec::decoder::FullDecoded_share(kd, _t, decoded_ref);
    //@ leak std::num::imp::flt2dec::decoder::FullDecoded_share(kd, _t, decoded_ref);
    //@ close std::num::imp::flt2dec::Sign_own(_t, sign);
    let next_sign;
    {
        //@ let_lft 'd = kd;
        next_sign = determine_sign/*@::<'d>@*/(sign, &full_decoded, negative);
    }
    let sign = next_sign;
    //@ end_lifetime(kd);
    //@ borrow_end(kd, scaledp(1/4, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd)));
    //@ open scaledp(1/4, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd))();
    //@ open [1/4]std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd)();
    //@ end_ref_readonly::<FullDecoded>(decoded_ref);
    //@ close [1/4]merge_decoded_value(&full_decoded, fd);
    //@ close [1/4]merge_decoded_value(&full_decoded, fd);
    //@ merge_fractions merge_decoded_value(&full_decoded, fd);
    //@ open [1/2]merge_decoded_value(&full_decoded, fd);
    /*@
    match fd {
        FullDecoded::Finite(dv) => {
            open [_]std::num::imp::flt2dec::decoder::FullDecoded_own(_t, fd);
            close [1/4]merge_decoded_value(&full_decoded, fd);
            open_niche_payload_read(&full_decoded, dv);
            let payload_ref = precreate_ref::<Decoded>(&full_decoded as *Decoded);
            init_ref_readonly::<Decoded>(payload_ref, 1/2);
            let kf = k_scope;
            close [1/8]std::num::imp::flt2dec::decoder::Decoded_value(payload_ref, dv)();
            close scaledp(1/8, std::num::imp::flt2dec::decoder::Decoded_value(payload_ref, dv))();
            borrow(kf, scaledp(1/8, std::num::imp::flt2dec::decoder::Decoded_value(payload_ref, dv)));
            full_borrow_into_frac(kf, scaledp(1/8, std::num::imp::flt2dec::decoder::Decoded_value(payload_ref, dv)));
            frac_borrow_implies_scaled(kf, 1/8, std::num::imp::flt2dec::decoder::Decoded_value(payload_ref, dv));
            close [1/2]ref_initialized_::<Decoded>(payload_ref)();
            close scaledp(1/2, ref_initialized_(payload_ref))();
            borrow(kf, scaledp(1/2, ref_initialized_(payload_ref)));
            full_borrow_into_frac(kf, scaledp(1/2, ref_initialized_(payload_ref)));
            frac_borrow_implies_scaled(kf, 1/2, ref_initialized_(payload_ref));
            close exists::<Decoded>(dv);
            leak exists::<Decoded>(dv);
            close std::num::imp::flt2dec::decoder::Decoded_share(kf, _t, payload_ref);
            leak std::num::imp::flt2dec::decoder::Decoded_share(kf, _t, payload_ref);
            close decoded_scope(&full_decoded, payload_ref, dv, kf);
            open [1/4]merge_decoded_value(&full_decoded, fd);
        }
        FullDecoded::Nan => {}
        FullDecoded::Infinite => {}
        FullDecoded::Zero => {}
    }
    @*/
    match full_decoded {
        FullDecoded::Nan => {
            //@ leak full_borrow('a, slice_full_borrow_content::<MaybeUninit<u8>>(_t, buf));
            //@ let kstrong = open_full_borrow_strong('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts), _q_a);
            //@ let p = parts as *MaybeUninit<Part<'a>>;
            //@ open slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)();

            
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_1);
parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"NaN"));
            //@ assert Shared_ref_own::<'static, [u8; 3]>()(_t, ?lit_1);
            //@ share_static_byte_literal::<'a, 3>(_t, lit_1);
            //@ let bytes_1 = ptr_unsize_array::<u8>(lit_1 as pointer, 3);
            //@ close Shared_ref_own::<'a, [u8]>()(_t, bytes_1);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(bytes_1));
            //@ initialized_owner::<Part<'a>>(_t, Part::Copy(bytes_1));
            //@ replace_mu_owners::<Part<'a>>(before_1, _t, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_1)));
            //@ initialized_next_part::<'a>(before_1, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_1)));

            // SAFETY: we just initialized the elements `..1`.
            
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?final_0);
            //@ close array::<MaybeUninit<Part<'a>>>(p, parts.len(), final_0);
            //@ array_split::<MaybeUninit<Part<'a>>>(p, 1);
            //@ foreach_split(final_0, own::<MaybeUninit<Part<'a>>>(_t), 1);
            //@ let prefix_0 = take(1, final_0);
            //@ let suffix_0 = drop(1, final_0);
            //@ close part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_0, suffix_0)();
            /*@
            produce_lem_ptr_chunk atomic_block(
                part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_0, suffix_0),
                part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_0))() {
                finish_native_part_prefix_m::<'a>(_t, parts, 1, kstrong, _q_a, prefix_0, suffix_0);
            } { perform_atomically(); }
            @*/
            //@ open part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_0)();
//@ close caller_pending::<'a>(_t, input_buf, parts, 2, k_scope, 0 as *FullDecoded);
            Formatted { sign, parts: unsafe { parts[..1].assume_init_ref/*@::<Part<'a>, 'a>@*/() } }
            /*@ {
            let formatted_tail = `$_0`;
            close Shared_ref_own::<'static, str>()(_t, formatted_tail.sign);
            close Shared_ref_own::<'a, [Part<'a>]>()(_t, formatted_tail.parts);
            close std::num::imp::fmt::Formatted_own::<'a>()(_t, formatted_tail);
            } @*/
        }
        FullDecoded::Infinite => {
            //@ leak full_borrow('a, slice_full_borrow_content::<MaybeUninit<u8>>(_t, buf));
            //@ let kstrong = open_full_borrow_strong('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts), _q_a);
            //@ let p = parts as *MaybeUninit<Part<'a>>;
            //@ open slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)();

            
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_2);
parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"inf"));
            //@ assert Shared_ref_own::<'static, [u8; 3]>()(_t, ?lit_2);
            //@ share_static_byte_literal::<'a, 3>(_t, lit_2);
            //@ let bytes_2 = ptr_unsize_array::<u8>(lit_2 as pointer, 3);
            //@ close Shared_ref_own::<'a, [u8]>()(_t, bytes_2);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(bytes_2));
            //@ initialized_owner::<Part<'a>>(_t, Part::Copy(bytes_2));
            //@ replace_mu_owners::<Part<'a>>(before_2, _t, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_2)));
            //@ initialized_next_part::<'a>(before_2, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_2)));

            // SAFETY: we just initialized the elements `..1`.
            
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?final_1);
            //@ close array::<MaybeUninit<Part<'a>>>(p, parts.len(), final_1);
            //@ array_split::<MaybeUninit<Part<'a>>>(p, 1);
            //@ foreach_split(final_1, own::<MaybeUninit<Part<'a>>>(_t), 1);
            //@ let prefix_1 = take(1, final_1);
            //@ let suffix_1 = drop(1, final_1);
            //@ close part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_1, suffix_1)();
            /*@
            produce_lem_ptr_chunk atomic_block(
                part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_1, suffix_1),
                part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_1))() {
                finish_native_part_prefix_m::<'a>(_t, parts, 1, kstrong, _q_a, prefix_1, suffix_1);
            } { perform_atomically(); }
            @*/
            //@ open part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_1)();
//@ close caller_pending::<'a>(_t, input_buf, parts, 2, k_scope, 0 as *FullDecoded);
            Formatted { sign, parts: unsafe { parts[..1].assume_init_ref/*@::<Part<'a>, 'a>@*/() } }
            /*@ {
            let formatted_tail = `$_0`;
            close Shared_ref_own::<'static, str>()(_t, formatted_tail.sign);
            close Shared_ref_own::<'a, [Part<'a>]>()(_t, formatted_tail.parts);
            close std::num::imp::fmt::Formatted_own::<'a>()(_t, formatted_tail);
            } @*/
        }
        FullDecoded::Zero => {
            //@ leak full_borrow('a, slice_full_borrow_content::<MaybeUninit<u8>>(_t, buf));
            //@ let kstrong = open_full_borrow_strong('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts), _q_a);
            //@ let p = parts as *MaybeUninit<Part<'a>>;
            //@ open slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)();
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_zero);
            parts[0] = if dec_bounds.0 <= 0 && 0 < dec_bounds.1 {
                MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"0"))
            } else {
                MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(if upper { b"0E0" } else { b"0e0" }))
            };
            /*@
            if dec_bounds.0 <= 0 && 0 < dec_bounds.1 {
                assert Shared_ref_own::<'static, [u8; 1]>()(_t, ?lit_zero);
                share_static_byte_literal::<'a, 1>(_t, lit_zero);
                let bytes_zero = ptr_unsize_array::<u8>(lit_zero as pointer, 1);
                close Shared_ref_own::<'a, [u8]>()(_t, bytes_zero);
                close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(bytes_zero));
                initialized_owner::<Part<'a>>(_t, Part::Copy(bytes_zero));
                replace_mu_owners::<Part<'a>>(before_zero, _t, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_zero)));
                initialized_next_part::<'a>(before_zero, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_zero)));
            } else {
                assert Shared_ref_own::<'static, [u8; 3]>()(_t, ?lit_zero);
                share_static_byte_literal::<'a, 3>(_t, lit_zero);
                let bytes_zero = ptr_unsize_array::<u8>(lit_zero as pointer, 3);
                close Shared_ref_own::<'a, [u8]>()(_t, bytes_zero);
                close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(bytes_zero));
                initialized_owner::<Part<'a>>(_t, Part::Copy(bytes_zero));
                replace_mu_owners::<Part<'a>>(before_zero, _t, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_zero)));
                initialized_next_part::<'a>(before_zero, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_zero)));
            }
            @*/
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?final_zero);
            //@ close array::<MaybeUninit<Part<'a>>>(p, parts.len(), final_zero);
            //@ array_split::<MaybeUninit<Part<'a>>>(p, 1);
            //@ foreach_split(final_zero, own::<MaybeUninit<Part<'a>>>(_t), 1);
            //@ let prefix_zero = take(1, final_zero);
            //@ let suffix_zero = drop(1, final_zero);
            //@ close part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_zero, suffix_zero)();
            /*@
            produce_lem_ptr_chunk atomic_block(
                part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_zero, suffix_zero),
                part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_zero))() {
                finish_native_part_prefix_m::<'a>(_t, parts, 1, kstrong, _q_a, prefix_zero, suffix_zero);
            } { perform_atomically(); }
            @*/
            //@ open part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_zero)();
            //@ close caller_pending::<'a>(_t, input_buf, parts, 2, k_scope, 0 as *FullDecoded);
            Formatted { sign, parts: unsafe { parts[..1].assume_init_ref/*@::<Part<'a>, 'a>@*/() } }
            /*@ {
            let formatted_tail = `$_0`;
            close Shared_ref_own::<'static, str>()(_t, formatted_tail.sign);
            close Shared_ref_own::<'a, [Part<'a>]>()(_t, formatted_tail.parts);
            close std::num::imp::fmt::Formatted_own::<'a>()(_t, formatted_tail);
            } @*/
        }
        FullDecoded::Finite(ref decoded) => {
            //@ open decoded_scope(&full_decoded, ?child, ?dv, ?kf);
            //@ assert decoded == child;
            //@ close decoded_scope(&full_decoded, child, dv, kf);
            //@ close decoded_scope_live(&full_decoded, child, dv, kf);
            let callback_result;
            {
                //@ let_lft 'd = kf;
                //@ open [_]std::num::imp::flt2dec::decoder::Decoded_share('d, _t, decoded);
                //@ close Shared_ref_own::<'d, Decoded>()(_t, decoded);
                //@ close Mut_ref_own::<'a, [MaybeUninit<u8>]>()(_t, buf);
                //@ close_tuple_2_own::<&'d Decoded, &'a mut [MaybeUninit<u8>]>(_t, std_tuple_2_::<&'d Decoded, &'a mut [MaybeUninit<u8>]> { 0: decoded, 1: buf });
                //@ close decoded_scope_pending(k_scope,&full_decoded);
                //@ close caller_pending::<'a>(_t, buf, parts, 3, k_scope, &full_decoded);
                callback_result = format_shortest/*@::<F, (&'d Decoded, &'a mut [MaybeUninit<u8>]), 'a>@*/(decoded, buf);
            }
            let (buf, exp) = callback_result;
                //@ open caller_pending::<'a>(_t, input_buf, parts, 3, k_scope, &full_decoded);
                //@ finish_pending_scope(k_scope,&full_decoded);
                //@ let k_post = begin_lifetime();
                //@ assert <(&'a [u8], i16)>.own(_t, ?pair);
                //@ open_tuple_2_own::<&'a [u8], i16>(_t, pair);
                //@ open Shared_ref_own::<'a, [u8]>()(_t, pair.0);
                //@ close caller_pending::<'a>(_t, input_buf, parts, 2, k_post, 0 as *FullDecoded);
                let vis_exp = exp as i32 - 1;
                let parts = if dec_bounds.0 as i32 <= vis_exp && vis_exp < dec_bounds.1 as i32 {
                    digits_to_dec_str/*@::<'a>@*/(buf, exp, 0, parts)
                } else {
                    digits_to_exp_str/*@::<'a>@*/(buf, exp, 0, upper, parts)
                };
                Formatted { sign, parts }
            /*@ {
            let formatted_tail = `$_0`;
            close Shared_ref_own::<'static, str>()(_t, formatted_tail.sign);
            close Shared_ref_own::<'a, [Part<'a>]>()(_t, formatted_tail.parts);
            close std::num::imp::fmt::Formatted_own::<'a>()(_t, formatted_tail);
            } @*/
        }
    }
}

pub fn to_exact_exp_str<'a, T, F>(
    mut format_exact: F,
    v: T,
    sign: Sign,
    frac_digits: usize,
    upper: bool,
    buf: &'a mut [MaybeUninit<u8>],
    parts: &'a mut [MaybeUninit<Part<'a>>],
) -> Formatted<'a>
where
    T: DecodableFloat,
    F: FnMut(&Decoded, &'a mut [MaybeUninit<u8>], i16) -> (&'a [u8], i16),
/*@
req thread_token(?_t) &*& _t == currentThread &*& [? _q_a]lifetime_token('a) &*& <F>.own(_t, format_exact) &*& <T>.own(_t, v) &*&
    std::num::imp::flt2dec::Sign_own(_t, sign) &*&
    full_borrow('a, slice_full_borrow_content::<MaybeUninit<u8>>(_t, buf)) &*&
    full_borrow('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)); @*/
/*@ ens thread_token(_t) &*& [_q_a]lifetime_token('a) &*& std::num::imp::fmt::Formatted_own::<'a>()(_t, result) &*&
    lifetime_token(?caller_k) &*& caller_pending::<'a>(_t, buf, parts, ?stage, caller_k, ?caller_p); @*/
/*@ on_unwind_ens thread_token(_t) &*& [_q_a]lifetime_token('a) &*& lifetime_token(?caller_k) &*& caller_pending::<'a>(_t, buf, parts, ?stage, caller_k, ?caller_p); @*/
/*@ unwind_cleanup {
    assert caller_pending::<'a>(_t, buf, parts, ?cleanup_stage, ?cleanup_k, ?cleanup_p);
    if cleanup_stage == 3 {
        open caller_pending::<'a>(_t, buf, parts, cleanup_stage, cleanup_k, cleanup_p);
        finish_pending_scope(cleanup_k,cleanup_p);
        let cleanup_post = begin_lifetime();
        close caller_pending::<'a>(_t, buf, parts, 1, cleanup_post, 0 as *FullDecoded);
    }
} @*/
/*@ safety_proof {
    let outcome = call();
    match outcome {
        returning(ret) => { assert caller_pending::<'a>(_t, buf, parts, ?stage, ?k, ?p); discard_caller_pending::<'a>(_t, buf, parts, k, p); }
        unwinding => { assert caller_pending::<'a>(_t, buf, parts, ?stage, ?k, ?p); discard_caller_pending::<'a>(_t, buf, parts, k, p); }
    }
}
@*/

{
    //@ let k_scope = begin_lifetime();
    //@ let input_buf = buf;
    //@ open std::num::imp::flt2dec::Sign_own(_t, sign);
    //@ if parts.len() < 6 { close caller_pending::<'a>(_t, buf, parts, 0, k_scope, 0 as *FullDecoded); leak <T>.own(_t, v); }
    assert!(parts.len() >= 6);


    //@ close caller_pending::<'a>(_t, buf, parts, 0, k_scope, 0 as *FullDecoded);
    let (negative, full_decoded) = decode/*@::<T>@*/(v);
    //@ open caller_pending::<'a>(_t, buf, parts, 0, k_scope, 0 as *FullDecoded);
    //@ assert <(bool, FullDecoded)>.own(_t, ?decoded_pair);
    //@ open_tuple_2_own::<bool, FullDecoded>(_t, decoded_pair);
    //@ assert [1/2](*(&full_decoded) |-> ?fd);
    //@ leak std::num::imp::flt2dec::decoder::FullDecoded_own(_t, fd);
    //@ let kd = begin_lifetime();
    //@ let decoded_ref = precreate_ref::<FullDecoded>(&full_decoded);
    //@ init_ref_readonly::<FullDecoded>(decoded_ref, 1/2);
    //@ close [1/4]std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd)();
    //@ close scaledp(1/4, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd))();
    //@ borrow(kd, scaledp(1/4, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd)));
    //@ full_borrow_into_frac(kd, scaledp(1/4, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd)));
    //@ frac_borrow_implies_scaled(kd, 1/4, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd));
    //@ close exists::<FullDecoded>(fd);
    //@ leak exists::<FullDecoded>(fd);
    //@ close std::num::imp::flt2dec::decoder::FullDecoded_share(kd, _t, decoded_ref);
    //@ leak std::num::imp::flt2dec::decoder::FullDecoded_share(kd, _t, decoded_ref);
    //@ close std::num::imp::flt2dec::Sign_own(_t, sign);
    let next_sign;
    {
        //@ let_lft 'd = kd;
        next_sign = determine_sign/*@::<'d>@*/(sign, &full_decoded, negative);
    }
    let sign = next_sign;
    //@ end_lifetime(kd);
    //@ borrow_end(kd, scaledp(1/4, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd)));
    //@ open scaledp(1/4, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd))();
    //@ open [1/4]std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd)();
    //@ end_ref_readonly::<FullDecoded>(decoded_ref);
    //@ close [1/4]merge_decoded_value(&full_decoded, fd);
    //@ close [1/4]merge_decoded_value(&full_decoded, fd);
    //@ merge_fractions merge_decoded_value(&full_decoded, fd);
    //@ open [1/2]merge_decoded_value(&full_decoded, fd);
    /*@
    match fd {
        FullDecoded::Finite(dv) => {
            open [_]std::num::imp::flt2dec::decoder::FullDecoded_own(_t, fd);
            close [1/4]merge_decoded_value(&full_decoded, fd);
            open_niche_payload_read(&full_decoded, dv);
            let payload_ref = precreate_ref::<Decoded>(&full_decoded as *Decoded);
            init_ref_readonly::<Decoded>(payload_ref, 1/2);
            let kf = k_scope;
            close [1/8]std::num::imp::flt2dec::decoder::Decoded_value(payload_ref, dv)();
            close scaledp(1/8, std::num::imp::flt2dec::decoder::Decoded_value(payload_ref, dv))();
            borrow(kf, scaledp(1/8, std::num::imp::flt2dec::decoder::Decoded_value(payload_ref, dv)));
            full_borrow_into_frac(kf, scaledp(1/8, std::num::imp::flt2dec::decoder::Decoded_value(payload_ref, dv)));
            frac_borrow_implies_scaled(kf, 1/8, std::num::imp::flt2dec::decoder::Decoded_value(payload_ref, dv));
            close [1/2]ref_initialized_::<Decoded>(payload_ref)();
            close scaledp(1/2, ref_initialized_(payload_ref))();
            borrow(kf, scaledp(1/2, ref_initialized_(payload_ref)));
            full_borrow_into_frac(kf, scaledp(1/2, ref_initialized_(payload_ref)));
            frac_borrow_implies_scaled(kf, 1/2, ref_initialized_(payload_ref));
            close exists::<Decoded>(dv);
            leak exists::<Decoded>(dv);
            close std::num::imp::flt2dec::decoder::Decoded_share(kf, _t, payload_ref);
            leak std::num::imp::flt2dec::decoder::Decoded_share(kf, _t, payload_ref);
            close decoded_scope(&full_decoded, payload_ref, dv, kf);
            open [1/4]merge_decoded_value(&full_decoded, fd);
        }
        FullDecoded::Nan => {}
        FullDecoded::Infinite => {}
        FullDecoded::Zero => {}
    }
    @*/
    match full_decoded {
        FullDecoded::Nan => {
            //@ leak full_borrow('a, slice_full_borrow_content::<MaybeUninit<u8>>(_t, buf));
            //@ let kstrong = open_full_borrow_strong('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts), _q_a);
            //@ let p = parts as *MaybeUninit<Part<'a>>;
            //@ open slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)();

            
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_1);
parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"NaN"));
            //@ assert Shared_ref_own::<'static, [u8; 3]>()(_t, ?lit_1);
            //@ share_static_byte_literal::<'a, 3>(_t, lit_1);
            //@ let bytes_1 = ptr_unsize_array::<u8>(lit_1 as pointer, 3);
            //@ close Shared_ref_own::<'a, [u8]>()(_t, bytes_1);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(bytes_1));
            //@ initialized_owner::<Part<'a>>(_t, Part::Copy(bytes_1));
            //@ replace_mu_owners::<Part<'a>>(before_1, _t, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_1)));
            //@ initialized_next_part::<'a>(before_1, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_1)));

            // SAFETY: we just initialized the elements `..1`.
            
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?final_0);
            //@ close array::<MaybeUninit<Part<'a>>>(p, parts.len(), final_0);
            //@ array_split::<MaybeUninit<Part<'a>>>(p, 1);
            //@ foreach_split(final_0, own::<MaybeUninit<Part<'a>>>(_t), 1);
            //@ let prefix_0 = take(1, final_0);
            //@ let suffix_0 = drop(1, final_0);
            //@ close part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_0, suffix_0)();
            /*@
            produce_lem_ptr_chunk atomic_block(
                part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_0, suffix_0),
                part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_0))() {
                finish_native_part_prefix_m::<'a>(_t, parts, 1, kstrong, _q_a, prefix_0, suffix_0);
            } { perform_atomically(); }
            @*/
            //@ open part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_0)();
//@ close caller_pending::<'a>(_t, input_buf, parts, 2, k_scope, 0 as *FullDecoded);
            Formatted { sign, parts: unsafe { parts[..1].assume_init_ref/*@::<Part<'a>, 'a>@*/() } }
            /*@ {
            let formatted_tail = `$_0`;
            close Shared_ref_own::<'static, str>()(_t, formatted_tail.sign);
            close Shared_ref_own::<'a, [Part<'a>]>()(_t, formatted_tail.parts);
            close std::num::imp::fmt::Formatted_own::<'a>()(_t, formatted_tail);
            } @*/
        }
        FullDecoded::Infinite => {
            //@ leak full_borrow('a, slice_full_borrow_content::<MaybeUninit<u8>>(_t, buf));
            //@ let kstrong = open_full_borrow_strong('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts), _q_a);
            //@ let p = parts as *MaybeUninit<Part<'a>>;
            //@ open slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)();

            
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_2);
parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"inf"));
            //@ assert Shared_ref_own::<'static, [u8; 3]>()(_t, ?lit_2);
            //@ share_static_byte_literal::<'a, 3>(_t, lit_2);
            //@ let bytes_2 = ptr_unsize_array::<u8>(lit_2 as pointer, 3);
            //@ close Shared_ref_own::<'a, [u8]>()(_t, bytes_2);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(bytes_2));
            //@ initialized_owner::<Part<'a>>(_t, Part::Copy(bytes_2));
            //@ replace_mu_owners::<Part<'a>>(before_2, _t, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_2)));
            //@ initialized_next_part::<'a>(before_2, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_2)));

            // SAFETY: we just initialized the elements `..1`.
            
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?final_1);
            //@ close array::<MaybeUninit<Part<'a>>>(p, parts.len(), final_1);
            //@ array_split::<MaybeUninit<Part<'a>>>(p, 1);
            //@ foreach_split(final_1, own::<MaybeUninit<Part<'a>>>(_t), 1);
            //@ let prefix_1 = take(1, final_1);
            //@ let suffix_1 = drop(1, final_1);
            //@ close part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_1, suffix_1)();
            /*@
            produce_lem_ptr_chunk atomic_block(
                part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_1, suffix_1),
                part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_1))() {
                finish_native_part_prefix_m::<'a>(_t, parts, 1, kstrong, _q_a, prefix_1, suffix_1);
            } { perform_atomically(); }
            @*/
            //@ open part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_1)();
//@ close caller_pending::<'a>(_t, input_buf, parts, 2, k_scope, 0 as *FullDecoded);
            Formatted { sign, parts: unsafe { parts[..1].assume_init_ref/*@::<Part<'a>, 'a>@*/() } }
            /*@ {
            let formatted_tail = `$_0`;
            close Shared_ref_own::<'static, str>()(_t, formatted_tail.sign);
            close Shared_ref_own::<'a, [Part<'a>]>()(_t, formatted_tail.parts);
            close std::num::imp::fmt::Formatted_own::<'a>()(_t, formatted_tail);
            } @*/
        }
        FullDecoded::Zero => {
            //@ leak full_borrow('a, slice_full_borrow_content::<MaybeUninit<u8>>(_t, buf));
            //@ let kstrong = open_full_borrow_strong('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts), _q_a);
            //@ let p = parts as *MaybeUninit<Part<'a>>;
            //@ open slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)();

            if frac_digits > 0 {
                // [0.][0000]
                
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_3);
parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"0."));
            //@ assert Shared_ref_own::<'static, [u8; 2]>()(_t, ?lit_3);
            //@ share_static_byte_literal::<'a, 2>(_t, lit_3);
            //@ let bytes_3 = ptr_unsize_array::<u8>(lit_3 as pointer, 2);
            //@ close Shared_ref_own::<'a, [u8]>()(_t, bytes_3);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(bytes_3));
            //@ initialized_owner::<Part<'a>>(_t, Part::Copy(bytes_3));
            //@ replace_mu_owners::<Part<'a>>(before_3, _t, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_3)));
            //@ initialized_next_part::<'a>(before_3, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_3)));

                
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_4);
parts[1] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Zero(frac_digits));
            //@ close usize_own(_t, frac_digits);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Zero(frac_digits));
            //@ initialized_owner::<Part<'a>>(_t, Part::Zero(frac_digits));
            //@ replace_mu_owners::<Part<'a>>(before_4, _t, 1, MaybeUninit::new::<Part<'a>>(Part::Zero(frac_digits)));
            //@ initialized_next_part::<'a>(before_4, 1, MaybeUninit::new::<Part<'a>>(Part::Zero(frac_digits)));

                
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_z2);
parts[2] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(if upper { b"E0" } else { b"e0" }));
            //@ assert Shared_ref_own::<'static, [u8; 2]>()(_t, ?lit_z2);
            //@ share_static_byte_literal::<'a, 2>(_t, lit_z2);
            //@ let bytes_z2 = ptr_unsize_array::<u8>(lit_z2 as pointer, 2);
            //@ close Shared_ref_own::<'a, [u8]>()(_t, bytes_z2);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(bytes_z2));
            //@ initialized_owner::<Part<'a>>(_t, Part::Copy(bytes_z2));
            //@ replace_mu_owners::<Part<'a>>(before_z2, _t, 2, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_z2)));
            //@ initialized_next_part::<'a>(before_z2, 2, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_z2)));

            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?final_2);
            //@ close array::<MaybeUninit<Part<'a>>>(p, parts.len(), final_2);
            //@ array_split::<MaybeUninit<Part<'a>>>(p, 3);
            //@ foreach_split(final_2, own::<MaybeUninit<Part<'a>>>(_t), 3);
            //@ let prefix_2 = take(3, final_2);
            //@ let suffix_2 = drop(3, final_2);
            //@ close part_finish_input::<'a>(_t, parts, 3, kstrong, _q_a, prefix_2, suffix_2)();
            /*@
            produce_lem_ptr_chunk atomic_block(
                part_finish_input::<'a>(_t, parts, 3, kstrong, _q_a, prefix_2, suffix_2),
                part_finish_output::<'a>(_t, parts, 3, _q_a, prefix_2))() {
                finish_native_part_prefix_m::<'a>(_t, parts, 3, kstrong, _q_a, prefix_2, suffix_2);
            } { perform_atomically(); }
            @*/
            //@ open part_finish_output::<'a>(_t, parts, 3, _q_a, prefix_2)();
//@ close caller_pending::<'a>(_t, input_buf, parts, 2, k_scope, 0 as *FullDecoded);
            Formatted {
                    sign,
                    // SAFETY: we just initialized the elements `..2`.
                    parts: unsafe { parts[..3].assume_init_ref/*@::<Part<'a>, 'a>@*/() },
                }
            /*@ {
            let formatted_tail = `$_0`;
            close Shared_ref_own::<'static, str>()(_t, formatted_tail.sign);
            close Shared_ref_own::<'a, [Part<'a>]>()(_t, formatted_tail.parts);
            close std::num::imp::fmt::Formatted_own::<'a>()(_t, formatted_tail);
            } @*/
            } else {
                
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_5);
parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(if upper { b"0E0" } else { b"0e0" }));
            //@ assert Shared_ref_own::<'static, [u8; 3]>()(_t, ?lit_5);
            //@ share_static_byte_literal::<'a, 3>(_t, lit_5);
            //@ let bytes_5 = ptr_unsize_array::<u8>(lit_5 as pointer, 3);
            //@ close Shared_ref_own::<'a, [u8]>()(_t, bytes_5);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(bytes_5));
            //@ initialized_owner::<Part<'a>>(_t, Part::Copy(bytes_5));
            //@ replace_mu_owners::<Part<'a>>(before_5, _t, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_5)));
            //@ initialized_next_part::<'a>(before_5, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_5)));

                
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?final_3);
            //@ close array::<MaybeUninit<Part<'a>>>(p, parts.len(), final_3);
            //@ array_split::<MaybeUninit<Part<'a>>>(p, 1);
            //@ foreach_split(final_3, own::<MaybeUninit<Part<'a>>>(_t), 1);
            //@ let prefix_3 = take(1, final_3);
            //@ let suffix_3 = drop(1, final_3);
            //@ close part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_3, suffix_3)();
            /*@
            produce_lem_ptr_chunk atomic_block(
                part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_3, suffix_3),
                part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_3))() {
                finish_native_part_prefix_m::<'a>(_t, parts, 1, kstrong, _q_a, prefix_3, suffix_3);
            } { perform_atomically(); }
            @*/
            //@ open part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_3)();
//@ close caller_pending::<'a>(_t, input_buf, parts, 2, k_scope, 0 as *FullDecoded);
            Formatted {
                    sign,
                    // SAFETY: we just initialized the elements `..1`.
                    parts: unsafe { parts[..1].assume_init_ref/*@::<Part<'a>, 'a>@*/() },
                }
            /*@ {
            let formatted_tail = `$_0`;
            close Shared_ref_own::<'static, str>()(_t, formatted_tail.sign);
            close Shared_ref_own::<'a, [Part<'a>]>()(_t, formatted_tail.parts);
            close std::num::imp::fmt::Formatted_own::<'a>()(_t, formatted_tail);
            } @*/
            }
        }
        FullDecoded::Finite(ref decoded) => {
            //@ open decoded_scope(&full_decoded, ?child, ?dv, ?kf);
            //@ assert decoded == child;
            //@ close decoded_scope(&full_decoded, child, dv, kf);
            //@ close decoded_scope_live(&full_decoded, child, dv, kf);
            //@ open [_]std::num::imp::flt2dec::decoder::Decoded_share(k_scope, _t, decoded);
            //@ let exp_frac = open_frac_borrow(k_scope, std::num::imp::flt2dec::decoder::Decoded_value(decoded,dv), 1);
            //@ open [exp_frac]std::num::imp::flt2dec::decoder::Decoded_value(decoded,dv)();
            let maxlen = estimate_max_buf_len(decoded.exp);
            //@ close [exp_frac]std::num::imp::flt2dec::decoder::Decoded_value(decoded,dv)();
            //@ close_frac_borrow(exp_frac, std::num::imp::flt2dec::decoder::Decoded_value(decoded,dv));
            let sig_digits = if frac_digits < maxlen { frac_digits + 1 } else { maxlen };
            /*@
            if buf.len() < sig_digits {
                finish_decoded_scope(&full_decoded);
                close [1/4]merge_decoded_value(&full_decoded, fd);
                close [1/4]merge_decoded_value(&full_decoded, fd);
                merge_fractions merge_decoded_value(&full_decoded, fd);
                open [1/2]merge_decoded_value(&full_decoded, fd);
                let k_panic = begin_lifetime();
                close caller_pending::<'a>(_t, buf, parts, 0, k_panic, 0 as *FullDecoded);
            }
            @*/
            assert!(buf.len() >= sig_digits);
            let callback_result;
            {
                //@ let_lft 'd = kf;
                //@ open [_]std::num::imp::flt2dec::decoder::Decoded_share('d, _t, decoded);
                //@ close Shared_ref_own::<'d, Decoded>()(_t, decoded);
                                    //@ let prefix_parent = buf;
                    //@ let prefix_strong = open_full_borrow_strong('a,slice_full_borrow_content::<MaybeUninit<u8>>(_t,buf),_q_a);
                    //@ open slice_full_borrow_content::<MaybeUninit<u8>>(_t,buf)();
                callback_result = format_exact/*@::<F, (&'d Decoded, &'a mut [MaybeUninit<u8>], i16), 'a>@*/(decoded, (&mut buf[..sig_digits])
                /*@ {
                let scratch = `$_293`;
                     close mutable_prefix_finish_input::<MaybeUninit<u8>,'a>(_t,prefix_parent,scratch,prefix_strong,_q_a)();
                    
                    produce_lem_ptr_chunk atomic_block(
                        mutable_prefix_finish_input::<MaybeUninit<u8>,'a>(_t,prefix_parent,scratch,prefix_strong,_q_a),
                        mutable_prefix_finish_output::<MaybeUninit<u8>,'a>(_t,scratch,_q_a))() {
                        finish_mutable_prefix_m::<MaybeUninit<u8>,'a>(_t,prefix_parent,scratch,prefix_strong,_q_a);
                    } { perform_atomically(); }
                    
                     open mutable_prefix_finish_output::<MaybeUninit<u8>,'a>(_t,scratch,_q_a)();
                 close Mut_ref_own::<'a, [MaybeUninit<u8>]>()(_t, scratch);
                 close i16_own(_t, i16::MIN);
                 close_tuple_3_own::<&'d Decoded, &'a mut [MaybeUninit<u8>], i16>(_t, std_tuple_3_::<&'d Decoded, &'a mut [MaybeUninit<u8>], i16> { 0: decoded, 1: scratch, 2: i16::MIN });
                 close decoded_scope_pending(k_scope,&full_decoded);
                 close caller_pending::<'a>(_t, buf, parts, 3, k_scope, &full_decoded);
                } @*/, i16::MIN);
            }
            let (buf, exp) = callback_result;
                //@ open caller_pending::<'a>(_t, input_buf, parts, 3, k_scope, &full_decoded);
                //@ finish_pending_scope(k_scope,&full_decoded);
                //@ let k_post = begin_lifetime();
                //@ assert <(&'a [u8], i16)>.own(_t, ?pair);
                //@ open_tuple_2_own::<&'a [u8], i16>(_t, pair);
                //@ open Shared_ref_own::<'a, [u8]>()(_t, pair.0);
                //@ close caller_pending::<'a>(_t, input_buf, parts, 2, k_post, 0 as *FullDecoded);
                Formatted { sign, parts: digits_to_exp_str/*@::<'a>@*/(buf, exp, frac_digits, upper, parts) }
            /*@ {
            let formatted_tail = `$_0`;
            close Shared_ref_own::<'static, str>()(_t, formatted_tail.sign);
            close Shared_ref_own::<'a, [Part<'a>]>()(_t, formatted_tail.parts);
            close std::num::imp::fmt::Formatted_own::<'a>()(_t, formatted_tail);
            } @*/
        }
    }
}

pub fn to_exact_fixed_str<'a, T, F>(
    mut format_exact: F,
    v: T,
    sign: Sign,
    frac_digits: usize,
    buf: &'a mut [MaybeUninit<u8>],
    parts: &'a mut [MaybeUninit<Part<'a>>],
) -> Formatted<'a>
where
    T: DecodableFloat,
    F: FnMut(&Decoded, &'a mut [MaybeUninit<u8>], i16) -> (&'a [u8], i16),
/*@
req thread_token(?_t) &*& _t == currentThread &*& [? _q_a]lifetime_token('a) &*& <F>.own(_t, format_exact) &*& <T>.own(_t, v) &*&
    std::num::imp::flt2dec::Sign_own(_t, sign) &*&
    full_borrow('a, slice_full_borrow_content::<MaybeUninit<u8>>(_t, buf)) &*&
    full_borrow('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)); @*/
/*@ ens thread_token(_t) &*& [_q_a]lifetime_token('a) &*& std::num::imp::fmt::Formatted_own::<'a>()(_t, result) &*&
    lifetime_token(?caller_k) &*& caller_pending::<'a>(_t, buf, parts, ?stage, caller_k, ?caller_p); @*/
/*@ on_unwind_ens thread_token(_t) &*& [_q_a]lifetime_token('a) &*& lifetime_token(?caller_k) &*& caller_pending::<'a>(_t, buf, parts, ?stage, caller_k, ?caller_p); @*/
/*@ unwind_cleanup {
    assert caller_pending::<'a>(_t, buf, parts, ?cleanup_stage, ?cleanup_k, ?cleanup_p);
    if cleanup_stage == 3 {
        open caller_pending::<'a>(_t, buf, parts, cleanup_stage, cleanup_k, cleanup_p);
        finish_pending_scope(cleanup_k,cleanup_p);
        let cleanup_post = begin_lifetime();
        close caller_pending::<'a>(_t, buf, parts, 1, cleanup_post, 0 as *FullDecoded);
    }
} @*/
/*@ safety_proof {
    let outcome = call();
    match outcome {
        returning(ret) => { assert caller_pending::<'a>(_t, buf, parts, ?stage, ?k, ?p); discard_caller_pending::<'a>(_t, buf, parts, k, p); }
        unwinding => { assert caller_pending::<'a>(_t, buf, parts, ?stage, ?k, ?p); discard_caller_pending::<'a>(_t, buf, parts, k, p); }
    }
}
@*/

{
    //@ let k_scope = begin_lifetime();
    //@ let input_buf = buf;
    //@ open std::num::imp::flt2dec::Sign_own(_t, sign);
    //@ if parts.len() < 4 { close caller_pending::<'a>(_t, buf, parts, 0, k_scope, 0 as *FullDecoded); leak <T>.own(_t, v); }
    assert!(parts.len() >= 4);


    //@ close caller_pending::<'a>(_t, buf, parts, 0, k_scope, 0 as *FullDecoded);
    let (negative, full_decoded) = decode/*@::<T>@*/(v);
    //@ open caller_pending::<'a>(_t, buf, parts, 0, k_scope, 0 as *FullDecoded);
    //@ assert <(bool, FullDecoded)>.own(_t, ?decoded_pair);
    //@ open_tuple_2_own::<bool, FullDecoded>(_t, decoded_pair);
    //@ assert [1/2](*(&full_decoded) |-> ?fd);
    //@ leak std::num::imp::flt2dec::decoder::FullDecoded_own(_t, fd);
    //@ let kd = begin_lifetime();
    //@ let decoded_ref = precreate_ref::<FullDecoded>(&full_decoded);
    //@ init_ref_readonly::<FullDecoded>(decoded_ref, 1/2);
    //@ close [1/4]std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd)();
    //@ close scaledp(1/4, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd))();
    //@ borrow(kd, scaledp(1/4, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd)));
    //@ full_borrow_into_frac(kd, scaledp(1/4, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd)));
    //@ frac_borrow_implies_scaled(kd, 1/4, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd));
    //@ close exists::<FullDecoded>(fd);
    //@ leak exists::<FullDecoded>(fd);
    //@ close std::num::imp::flt2dec::decoder::FullDecoded_share(kd, _t, decoded_ref);
    //@ leak std::num::imp::flt2dec::decoder::FullDecoded_share(kd, _t, decoded_ref);
    //@ close std::num::imp::flt2dec::Sign_own(_t, sign);
    let next_sign;
    {
        //@ let_lft 'd = kd;
        next_sign = determine_sign/*@::<'d>@*/(sign, &full_decoded, negative);
    }
    let sign = next_sign;
    //@ end_lifetime(kd);
    //@ borrow_end(kd, scaledp(1/4, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd)));
    //@ open scaledp(1/4, std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd))();
    //@ open [1/4]std::num::imp::flt2dec::decoder::FullDecoded_value(decoded_ref, fd)();
    //@ end_ref_readonly::<FullDecoded>(decoded_ref);
    //@ close [1/4]merge_decoded_value(&full_decoded, fd);
    //@ close [1/4]merge_decoded_value(&full_decoded, fd);
    //@ merge_fractions merge_decoded_value(&full_decoded, fd);
    //@ open [1/2]merge_decoded_value(&full_decoded, fd);
    /*@
    match fd {
        FullDecoded::Finite(dv) => {
            open [_]std::num::imp::flt2dec::decoder::FullDecoded_own(_t, fd);
            close [1/4]merge_decoded_value(&full_decoded, fd);
            open_niche_payload_read(&full_decoded, dv);
            let payload_ref = precreate_ref::<Decoded>(&full_decoded as *Decoded);
            init_ref_readonly::<Decoded>(payload_ref, 1/2);
            let kf = k_scope;
            close [1/8]std::num::imp::flt2dec::decoder::Decoded_value(payload_ref, dv)();
            close scaledp(1/8, std::num::imp::flt2dec::decoder::Decoded_value(payload_ref, dv))();
            borrow(kf, scaledp(1/8, std::num::imp::flt2dec::decoder::Decoded_value(payload_ref, dv)));
            full_borrow_into_frac(kf, scaledp(1/8, std::num::imp::flt2dec::decoder::Decoded_value(payload_ref, dv)));
            frac_borrow_implies_scaled(kf, 1/8, std::num::imp::flt2dec::decoder::Decoded_value(payload_ref, dv));
            close [1/2]ref_initialized_::<Decoded>(payload_ref)();
            close scaledp(1/2, ref_initialized_(payload_ref))();
            borrow(kf, scaledp(1/2, ref_initialized_(payload_ref)));
            full_borrow_into_frac(kf, scaledp(1/2, ref_initialized_(payload_ref)));
            frac_borrow_implies_scaled(kf, 1/2, ref_initialized_(payload_ref));
            close exists::<Decoded>(dv);
            leak exists::<Decoded>(dv);
            close std::num::imp::flt2dec::decoder::Decoded_share(kf, _t, payload_ref);
            leak std::num::imp::flt2dec::decoder::Decoded_share(kf, _t, payload_ref);
            close decoded_scope(&full_decoded, payload_ref, dv, kf);
            open [1/4]merge_decoded_value(&full_decoded, fd);
        }
        FullDecoded::Nan => {}
        FullDecoded::Infinite => {}
        FullDecoded::Zero => {}
    }
    @*/
    match full_decoded {
        FullDecoded::Nan => {
            //@ leak full_borrow('a, slice_full_borrow_content::<MaybeUninit<u8>>(_t, buf));
            //@ let kstrong = open_full_borrow_strong('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts), _q_a);
            //@ let p = parts as *MaybeUninit<Part<'a>>;
            //@ open slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)();

            
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_1);
parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"NaN"));
            //@ assert Shared_ref_own::<'static, [u8; 3]>()(_t, ?lit_1);
            //@ share_static_byte_literal::<'a, 3>(_t, lit_1);
            //@ let bytes_1 = ptr_unsize_array::<u8>(lit_1 as pointer, 3);
            //@ close Shared_ref_own::<'a, [u8]>()(_t, bytes_1);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(bytes_1));
            //@ initialized_owner::<Part<'a>>(_t, Part::Copy(bytes_1));
            //@ replace_mu_owners::<Part<'a>>(before_1, _t, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_1)));
            //@ initialized_next_part::<'a>(before_1, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_1)));

            // SAFETY: we just initialized the elements `..1`.
            
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?final_0);
            //@ close array::<MaybeUninit<Part<'a>>>(p, parts.len(), final_0);
            //@ array_split::<MaybeUninit<Part<'a>>>(p, 1);
            //@ foreach_split(final_0, own::<MaybeUninit<Part<'a>>>(_t), 1);
            //@ let prefix_0 = take(1, final_0);
            //@ let suffix_0 = drop(1, final_0);
            //@ close part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_0, suffix_0)();
            /*@
            produce_lem_ptr_chunk atomic_block(
                part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_0, suffix_0),
                part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_0))() {
                finish_native_part_prefix_m::<'a>(_t, parts, 1, kstrong, _q_a, prefix_0, suffix_0);
            } { perform_atomically(); }
            @*/
            //@ open part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_0)();
//@ close caller_pending::<'a>(_t, input_buf, parts, 2, k_scope, 0 as *FullDecoded);
            Formatted { sign, parts: unsafe { parts[..1].assume_init_ref/*@::<Part<'a>, 'a>@*/() } }
            /*@ {
            let formatted_tail = `$_0`;
            close Shared_ref_own::<'static, str>()(_t, formatted_tail.sign);
            close Shared_ref_own::<'a, [Part<'a>]>()(_t, formatted_tail.parts);
            close std::num::imp::fmt::Formatted_own::<'a>()(_t, formatted_tail);
            } @*/
        }
        FullDecoded::Infinite => {
            //@ leak full_borrow('a, slice_full_borrow_content::<MaybeUninit<u8>>(_t, buf));
            //@ let kstrong = open_full_borrow_strong('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts), _q_a);
            //@ let p = parts as *MaybeUninit<Part<'a>>;
            //@ open slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)();

            
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_2);
parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"inf"));
            //@ assert Shared_ref_own::<'static, [u8; 3]>()(_t, ?lit_2);
            //@ share_static_byte_literal::<'a, 3>(_t, lit_2);
            //@ let bytes_2 = ptr_unsize_array::<u8>(lit_2 as pointer, 3);
            //@ close Shared_ref_own::<'a, [u8]>()(_t, bytes_2);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(bytes_2));
            //@ initialized_owner::<Part<'a>>(_t, Part::Copy(bytes_2));
            //@ replace_mu_owners::<Part<'a>>(before_2, _t, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_2)));
            //@ initialized_next_part::<'a>(before_2, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_2)));

            // SAFETY: we just initialized the elements `..1`.
            
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?final_1);
            //@ close array::<MaybeUninit<Part<'a>>>(p, parts.len(), final_1);
            //@ array_split::<MaybeUninit<Part<'a>>>(p, 1);
            //@ foreach_split(final_1, own::<MaybeUninit<Part<'a>>>(_t), 1);
            //@ let prefix_1 = take(1, final_1);
            //@ let suffix_1 = drop(1, final_1);
            //@ close part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_1, suffix_1)();
            /*@
            produce_lem_ptr_chunk atomic_block(
                part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_1, suffix_1),
                part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_1))() {
                finish_native_part_prefix_m::<'a>(_t, parts, 1, kstrong, _q_a, prefix_1, suffix_1);
            } { perform_atomically(); }
            @*/
            //@ open part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_1)();
//@ close caller_pending::<'a>(_t, input_buf, parts, 2, k_scope, 0 as *FullDecoded);
            Formatted { sign, parts: unsafe { parts[..1].assume_init_ref/*@::<Part<'a>, 'a>@*/() } }
            /*@ {
            let formatted_tail = `$_0`;
            close Shared_ref_own::<'static, str>()(_t, formatted_tail.sign);
            close Shared_ref_own::<'a, [Part<'a>]>()(_t, formatted_tail.parts);
            close std::num::imp::fmt::Formatted_own::<'a>()(_t, formatted_tail);
            } @*/
        }
        FullDecoded::Zero => {
            //@ leak full_borrow('a, slice_full_borrow_content::<MaybeUninit<u8>>(_t, buf));
            //@ let kstrong = open_full_borrow_strong('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts), _q_a);
            //@ let p = parts as *MaybeUninit<Part<'a>>;
            //@ open slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)();

            if frac_digits > 0 {
                // [0.][0000]
                
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_3);
parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"0."));
            //@ assert Shared_ref_own::<'static, [u8; 2]>()(_t, ?lit_3);
            //@ share_static_byte_literal::<'a, 2>(_t, lit_3);
            //@ let bytes_3 = ptr_unsize_array::<u8>(lit_3 as pointer, 2);
            //@ close Shared_ref_own::<'a, [u8]>()(_t, bytes_3);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(bytes_3));
            //@ initialized_owner::<Part<'a>>(_t, Part::Copy(bytes_3));
            //@ replace_mu_owners::<Part<'a>>(before_3, _t, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_3)));
            //@ initialized_next_part::<'a>(before_3, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_3)));

                
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_4);
parts[1] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Zero(frac_digits));
            //@ close usize_own(_t, frac_digits);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Zero(frac_digits));
            //@ initialized_owner::<Part<'a>>(_t, Part::Zero(frac_digits));
            //@ replace_mu_owners::<Part<'a>>(before_4, _t, 1, MaybeUninit::new::<Part<'a>>(Part::Zero(frac_digits)));
            //@ initialized_next_part::<'a>(before_4, 1, MaybeUninit::new::<Part<'a>>(Part::Zero(frac_digits)));

                
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?final_2);
            //@ close array::<MaybeUninit<Part<'a>>>(p, parts.len(), final_2);
            //@ array_split::<MaybeUninit<Part<'a>>>(p, 2);
            //@ foreach_split(final_2, own::<MaybeUninit<Part<'a>>>(_t), 2);
            //@ let prefix_2 = take(2, final_2);
            //@ let suffix_2 = drop(2, final_2);
            //@ close part_finish_input::<'a>(_t, parts, 2, kstrong, _q_a, prefix_2, suffix_2)();
            /*@
            produce_lem_ptr_chunk atomic_block(
                part_finish_input::<'a>(_t, parts, 2, kstrong, _q_a, prefix_2, suffix_2),
                part_finish_output::<'a>(_t, parts, 2, _q_a, prefix_2))() {
                finish_native_part_prefix_m::<'a>(_t, parts, 2, kstrong, _q_a, prefix_2, suffix_2);
            } { perform_atomically(); }
            @*/
            //@ open part_finish_output::<'a>(_t, parts, 2, _q_a, prefix_2)();
//@ close caller_pending::<'a>(_t, input_buf, parts, 2, k_scope, 0 as *FullDecoded);
            Formatted {
                    sign,
                    // SAFETY: we just initialized the elements `..2`.
                    parts: unsafe { parts[..2].assume_init_ref/*@::<Part<'a>, 'a>@*/() },
                }
            /*@ {
            let formatted_tail = `$_0`;
            close Shared_ref_own::<'static, str>()(_t, formatted_tail.sign);
            close Shared_ref_own::<'a, [Part<'a>]>()(_t, formatted_tail.parts);
            close std::num::imp::fmt::Formatted_own::<'a>()(_t, formatted_tail);
            } @*/
            } else {
                
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_5);
parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"0"));
            //@ assert Shared_ref_own::<'static, [u8; 1]>()(_t, ?lit_5);
            //@ share_static_byte_literal::<'a, 1>(_t, lit_5);
            //@ let bytes_5 = ptr_unsize_array::<u8>(lit_5 as pointer, 1);
            //@ close Shared_ref_own::<'a, [u8]>()(_t, bytes_5);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(bytes_5));
            //@ initialized_owner::<Part<'a>>(_t, Part::Copy(bytes_5));
            //@ replace_mu_owners::<Part<'a>>(before_5, _t, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_5)));
            //@ initialized_next_part::<'a>(before_5, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_5)));

                
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?final_3);
            //@ close array::<MaybeUninit<Part<'a>>>(p, parts.len(), final_3);
            //@ array_split::<MaybeUninit<Part<'a>>>(p, 1);
            //@ foreach_split(final_3, own::<MaybeUninit<Part<'a>>>(_t), 1);
            //@ let prefix_3 = take(1, final_3);
            //@ let suffix_3 = drop(1, final_3);
            //@ close part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_3, suffix_3)();
            /*@
            produce_lem_ptr_chunk atomic_block(
                part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_3, suffix_3),
                part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_3))() {
                finish_native_part_prefix_m::<'a>(_t, parts, 1, kstrong, _q_a, prefix_3, suffix_3);
            } { perform_atomically(); }
            @*/
            //@ open part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_3)();
//@ close caller_pending::<'a>(_t, input_buf, parts, 2, k_scope, 0 as *FullDecoded);
            Formatted {
                    sign,
                    // SAFETY: we just initialized the elements `..1`.
                    parts: unsafe { parts[..1].assume_init_ref/*@::<Part<'a>, 'a>@*/() },
                }
            /*@ {
            let formatted_tail = `$_0`;
            close Shared_ref_own::<'static, str>()(_t, formatted_tail.sign);
            close Shared_ref_own::<'a, [Part<'a>]>()(_t, formatted_tail.parts);
            close std::num::imp::fmt::Formatted_own::<'a>()(_t, formatted_tail);
            } @*/
            }
        }
        FullDecoded::Finite(ref decoded) => {
            //@ open decoded_scope(&full_decoded, ?child, ?dv, ?kf);
            //@ assert decoded == child;
            //@ close decoded_scope(&full_decoded, child, dv, kf);
            //@ close decoded_scope_live(&full_decoded, child, dv, kf);
            //@ open [_]std::num::imp::flt2dec::decoder::Decoded_share(k_scope, _t, decoded);
            //@ let exp_frac = open_frac_borrow(k_scope, std::num::imp::flt2dec::decoder::Decoded_value(decoded,dv), 1);
            //@ open [exp_frac]std::num::imp::flt2dec::decoder::Decoded_value(decoded,dv)();
            let maxlen = estimate_max_buf_len(decoded.exp);
            //@ close [exp_frac]std::num::imp::flt2dec::decoder::Decoded_value(decoded,dv)();
            //@ close_frac_borrow(exp_frac, std::num::imp::flt2dec::decoder::Decoded_value(decoded,dv));
            /*@
            if buf.len() < maxlen {
                finish_decoded_scope(&full_decoded);
                close [1/4]merge_decoded_value(&full_decoded, fd);
                close [1/4]merge_decoded_value(&full_decoded, fd);
                merge_fractions merge_decoded_value(&full_decoded, fd);
                open [1/2]merge_decoded_value(&full_decoded, fd);
                let k_panic = begin_lifetime();
                close caller_pending::<'a>(_t, buf, parts, 0, k_panic, 0 as *FullDecoded);
            }
            @*/
            assert!(buf.len() >= maxlen);
            let limit = if frac_digits < 0x8000 { -(frac_digits as i16) } else { i16::MIN };
            let callback_result;
            {
                //@ let_lft 'd = kf;
                //@ open [_]std::num::imp::flt2dec::decoder::Decoded_share('d, _t, decoded);
                //@ close Shared_ref_own::<'d, Decoded>()(_t, decoded);
                                    //@ let prefix_parent = buf;
                    //@ let prefix_strong = open_full_borrow_strong('a,slice_full_borrow_content::<MaybeUninit<u8>>(_t,buf),_q_a);
                    //@ open slice_full_borrow_content::<MaybeUninit<u8>>(_t,buf)();
                callback_result = format_exact/*@::<F, (&'d Decoded, &'a mut [MaybeUninit<u8>], i16), 'a>@*/(decoded, (&mut buf[..maxlen])
                /*@ {
                let scratch = `$_268`;
                     close mutable_prefix_finish_input::<MaybeUninit<u8>,'a>(_t,prefix_parent,scratch,prefix_strong,_q_a)();
                    
                    produce_lem_ptr_chunk atomic_block(
                        mutable_prefix_finish_input::<MaybeUninit<u8>,'a>(_t,prefix_parent,scratch,prefix_strong,_q_a),
                        mutable_prefix_finish_output::<MaybeUninit<u8>,'a>(_t,scratch,_q_a))() {
                        finish_mutable_prefix_m::<MaybeUninit<u8>,'a>(_t,prefix_parent,scratch,prefix_strong,_q_a);
                    } { perform_atomically(); }
                    
                     open mutable_prefix_finish_output::<MaybeUninit<u8>,'a>(_t,scratch,_q_a)();
                 close Mut_ref_own::<'a, [MaybeUninit<u8>]>()(_t, scratch);
                 close i16_own(_t, limit);
                 close_tuple_3_own::<&'d Decoded, &'a mut [MaybeUninit<u8>], i16>(_t, std_tuple_3_::<&'d Decoded, &'a mut [MaybeUninit<u8>], i16> { 0: decoded, 1: scratch, 2: limit });
                 close decoded_scope_pending(k_scope,&full_decoded);
                 close caller_pending::<'a>(_t, buf, parts, 3, k_scope, &full_decoded);
                } @*/, limit);
            }
            let (buf, exp) = callback_result;
                //@ open caller_pending::<'a>(_t, input_buf, parts, 3, k_scope, &full_decoded);
                //@ finish_pending_scope(k_scope,&full_decoded);
                //@ let k_post = begin_lifetime();
                //@ assert <(&'a [u8], i16)>.own(_t, ?pair);
                //@ open_tuple_2_own::<&'a [u8], i16>(_t, pair);
                //@ open Shared_ref_own::<'a, [u8]>()(_t, pair.0);
                if exp <= limit {
                    debug_assert_eq!(buf.len(), 0);
            //@ let kstrong = open_full_borrow_strong('a, slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts), _q_a);
            //@ let p = parts as *MaybeUninit<Part<'a>>;
            //@ open slice_full_borrow_content::<MaybeUninit<Part<'a>>>(_t, parts)();

            if frac_digits > 0 {
                // [0.][0000]
                
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_3);
parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"0."));
            //@ assert Shared_ref_own::<'static, [u8; 2]>()(_t, ?lit_3);
            //@ share_static_byte_literal::<'a, 2>(_t, lit_3);
            //@ let bytes_3 = ptr_unsize_array::<u8>(lit_3 as pointer, 2);
            //@ close Shared_ref_own::<'a, [u8]>()(_t, bytes_3);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(bytes_3));
            //@ initialized_owner::<Part<'a>>(_t, Part::Copy(bytes_3));
            //@ replace_mu_owners::<Part<'a>>(before_3, _t, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_3)));
            //@ initialized_next_part::<'a>(before_3, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_3)));

                
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_4);
parts[1] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Zero(frac_digits));
            //@ close usize_own(_t, frac_digits);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Zero(frac_digits));
            //@ initialized_owner::<Part<'a>>(_t, Part::Zero(frac_digits));
            //@ replace_mu_owners::<Part<'a>>(before_4, _t, 1, MaybeUninit::new::<Part<'a>>(Part::Zero(frac_digits)));
            //@ initialized_next_part::<'a>(before_4, 1, MaybeUninit::new::<Part<'a>>(Part::Zero(frac_digits)));

                
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?final_2);
            //@ close array::<MaybeUninit<Part<'a>>>(p, parts.len(), final_2);
            //@ array_split::<MaybeUninit<Part<'a>>>(p, 2);
            //@ foreach_split(final_2, own::<MaybeUninit<Part<'a>>>(_t), 2);
            //@ let prefix_2 = take(2, final_2);
            //@ let suffix_2 = drop(2, final_2);
            //@ close part_finish_input::<'a>(_t, parts, 2, kstrong, _q_a, prefix_2, suffix_2)();
            /*@
            produce_lem_ptr_chunk atomic_block(
                part_finish_input::<'a>(_t, parts, 2, kstrong, _q_a, prefix_2, suffix_2),
                part_finish_output::<'a>(_t, parts, 2, _q_a, prefix_2))() {
                finish_native_part_prefix_m::<'a>(_t, parts, 2, kstrong, _q_a, prefix_2, suffix_2);
            } { perform_atomically(); }
            @*/
            //@ open part_finish_output::<'a>(_t, parts, 2, _q_a, prefix_2)();
//@ close caller_pending::<'a>(_t, input_buf, parts, 2, k_post, 0 as *FullDecoded);
            Formatted {
                    sign,
                    // SAFETY: we just initialized the elements `..2`.
                    parts: unsafe { parts[..2].assume_init_ref/*@::<Part<'a>, 'a>@*/() },
                }
            /*@ {
            let formatted_tail = `$_0`;
            close Shared_ref_own::<'static, str>()(_t, formatted_tail.sign);
            close Shared_ref_own::<'a, [Part<'a>]>()(_t, formatted_tail.parts);
            close std::num::imp::fmt::Formatted_own::<'a>()(_t, formatted_tail);
            } @*/
            } else {
                
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?before_5);
parts[0] = MaybeUninit::new/*@::<Part<'a>>@*/(Part::Copy(b"0"));
            //@ assert Shared_ref_own::<'static, [u8; 1]>()(_t, ?lit_5);
            //@ share_static_byte_literal::<'a, 1>(_t, lit_5);
            //@ let bytes_5 = ptr_unsize_array::<u8>(lit_5 as pointer, 1);
            //@ close Shared_ref_own::<'a, [u8]>()(_t, bytes_5);
            //@ close std::num::imp::fmt::Part_own::<'a>()(_t, Part::Copy(bytes_5));
            //@ initialized_owner::<Part<'a>>(_t, Part::Copy(bytes_5));
            //@ replace_mu_owners::<Part<'a>>(before_5, _t, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_5)));
            //@ initialized_next_part::<'a>(before_5, 0, MaybeUninit::new::<Part<'a>>(Part::Copy(bytes_5)));

                
            //@ assert array::<MaybeUninit<Part<'a>>>(p, parts.len(), ?final_3);
            //@ close array::<MaybeUninit<Part<'a>>>(p, parts.len(), final_3);
            //@ array_split::<MaybeUninit<Part<'a>>>(p, 1);
            //@ foreach_split(final_3, own::<MaybeUninit<Part<'a>>>(_t), 1);
            //@ let prefix_3 = take(1, final_3);
            //@ let suffix_3 = drop(1, final_3);
            //@ close part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_3, suffix_3)();
            /*@
            produce_lem_ptr_chunk atomic_block(
                part_finish_input::<'a>(_t, parts, 1, kstrong, _q_a, prefix_3, suffix_3),
                part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_3))() {
                finish_native_part_prefix_m::<'a>(_t, parts, 1, kstrong, _q_a, prefix_3, suffix_3);
            } { perform_atomically(); }
            @*/
            //@ open part_finish_output::<'a>(_t, parts, 1, _q_a, prefix_3)();
//@ close caller_pending::<'a>(_t, input_buf, parts, 2, k_post, 0 as *FullDecoded);
            Formatted {
                    sign,
                    // SAFETY: we just initialized the elements `..1`.
                    parts: unsafe { parts[..1].assume_init_ref/*@::<Part<'a>, 'a>@*/() },
                }
            /*@ {
            let formatted_tail = `$_0`;
            close Shared_ref_own::<'static, str>()(_t, formatted_tail.sign);
            close Shared_ref_own::<'a, [Part<'a>]>()(_t, formatted_tail.parts);
            close std::num::imp::fmt::Formatted_own::<'a>()(_t, formatted_tail);
            } @*/
            }
                } else {
                    //@ close caller_pending::<'a>(_t, input_buf, parts, 2, k_post, 0 as *FullDecoded);
                    Formatted { sign, parts: digits_to_dec_str/*@::<'a>@*/(buf, exp, frac_digits, parts) }
            /*@ {
            let formatted_tail = `$_0`;
            close Shared_ref_own::<'static, str>()(_t, formatted_tail.sign);
            close Shared_ref_own::<'a, [Part<'a>]>()(_t, formatted_tail.parts);
            close std::num::imp::fmt::Formatted_own::<'a>()(_t, formatted_tail);
            } @*/
                }
        }
    }
}


//@ use std::option::Option;

/*@
fix initialized(v: MaybeUninit<u8>) -> bool { v.inner() != none }
fix option_byte(v: option<u8>) -> u8 {
    match v { none => 0, some(b) => b }
}
fix mu_byte(v: MaybeUninit<u8>) -> u8 { option_byte(v.inner()) }

lem initialized_to_bytes(p: *MaybeUninit<u8>, n: usize)
    req p[..n] |-> ?vs &*& forall(vs, initialized) == true;
    ens (p as *u8)[..n] |-> map(mu_byte, vs);
{
    open array(p, n, vs);
    if n > 0 {
        std::mem::open_MaybeUninit(p);
        assert head(vs).inner() == some(?v);
        initialized_to_bytes(p + 1, n - 1);
    }
    close array(p as *u8, n, map(mu_byte, vs));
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

lem bytes_to_initialized(p: *u8, n: usize)
    req p[..n] |-> ?bytes;
    ens (p as *MaybeUninit<u8>)[..n] |-> map(MaybeUninit::new, bytes) &*&
        forall(map(MaybeUninit::new, bytes), initialized) == true;
{
    open array(p, n, bytes);
    if n > 0 {
        std::mem::close_MaybeUninit(p as *MaybeUninit<u8>);
        bytes_to_initialized(p + 1, n - 1);
    }
    close array(p as *MaybeUninit<u8>, n, map(MaybeUninit::new, bytes));
}

lem recover_exact_initialized_m(k: lifetime_t, t: thread_id_t, p: *u8, n: usize)
    req exact_byte_recovery(k, t, p, n, ?bytes) &*& atomic_mask(MaskTop) &*& [_]lifetime_dead_token(k);
    ens atomic_mask(MaskTop) &*& (p as *MaybeUninit<u8>)[..n] |-> map(MaybeUninit::new, bytes) &*&
        forall(map(MaybeUninit::new, bytes), initialized) == true;
{
    recover_exact_bytes_m(k, t, p, n);
    bytes_to_initialized(p, n);
}

pred_ctor owned_bytes(p: *u8, n: usize, bytes: list<u8>)() = p[..n] |-> bytes;
pred_ctor shared_bytes(k: lifetime_t, t: thread_id_t, p: *u8, n: usize, bytes: list<u8>)() =
    [_]array_share::<u8>(k, t, p, n) &*& [_]exact_value_share(k, p, n, bytes) &*&
    exact_byte_recovery(k, t, p, n, bytes);

fix maybe_digit(v: option<u8>) -> bool { match v { none => false, some(b) => std::num::imp::flt2dec::ascii_digit(b) } }
fix mu_digit(v: MaybeUninit<u8>) -> bool { maybe_digit(v.inner()) }
lem mu_digits_to_bytes(vs: list<MaybeUninit<u8>>)
 req forall(vs,mu_digit) == true;
 ens forall(vs,initialized) == true &*& forall(map(mu_byte,vs),std::num::imp::flt2dec::ascii_digit) == true;
{
 match vs { nil => {} cons(v,tail) => { match v.inner() { none => {} some(b) => {} } mu_digits_to_bytes(tail); } }
}
lem canonical_mu_owners(bytes: list<u8>, t: thread_id_t)
 req true;
 ens foreach(map(MaybeUninit::new,bytes),own::<MaybeUninit<u8>>(t));
{
 match bytes {
  nil => { close foreach(nil,own::<MaybeUninit<u8>>(t)); }
  cons(b,tail) => {
   canonical_mu_owners(tail,t);
   close u8_own(t,b);
   close std::mem::MaybeUninit_own::<u8>()(t,MaybeUninit::new(b));
   close own::<MaybeUninit<u8>>(t)(MaybeUninit::new(b));
   close foreach(map(MaybeUninit::new,bytes),own::<MaybeUninit<u8>>(t));
  }
 }
}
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
lem initialized_next(xs: list<MaybeUninit<u8>>, i: usize, v: MaybeUninit<u8>)
 req 0 <= i &*& i < length(xs) &*& forall(take(i,xs),initialized) == true &*& initialized(v) == true;
 ens forall(take(i+1,append(take(i,xs),cons(v,drop(i+1,xs)))),initialized) == true;
{
 take_append(i+1,take(i,xs),cons(v,drop(i+1,xs)));
 forall_append(take(i,xs),cons(v,nil),initialized);
}
lem replace_mu_byte_owners(values: list<MaybeUninit<u8>>,t: thread_id_t,index: usize,value: MaybeUninit<u8>)
 req foreach(values,own::<MaybeUninit<u8>>(t)) &*& own::<MaybeUninit<u8>>(t)(value) &*& 0 <= index &*& index < length(values);
 ens foreach(append(take(index,values),cons(value,drop(index+1,values))),own::<MaybeUninit<u8>>(t));
{
 foreach_split(values,own::<MaybeUninit<u8>>(t),index);
 drop_n_plus_one(index,values);
 open foreach(drop(index,values),own::<MaybeUninit<u8>>(t));
 leak own::<MaybeUninit<u8>>(t)(head(drop(index,values)));
 close foreach(cons(value,drop(index+1,values)),own::<MaybeUninit<u8>>(t));
 foreach_append(take(index,values),cons(value,drop(index+1,values)));
}

pred_ctor fixed_byte_array(p: *u8, n: usize, bytes: list<u8>)() = p[..n] |-> bytes;

lem share_fixed_array_m(bytes: list<u8>, k: lifetime_t, t: thread_id_t, p: *u8, n: usize)
    req atomic_mask(MaskTop) &*& n == length(bytes) &*&
        full_borrow(k, fixed_byte_array(p, n, bytes));
    ens atomic_mask(MaskTop) &*& [_]array_share::<u8>(k, t, p, n) &*&
        [_]exact_value_share(k, p, n, bytes);
{
    match bytes {
        nil => { leak full_borrow(k, fixed_byte_array(p, n, bytes));
    close array_share::<u8>(k, t, p, n);
    leak array_share::<u8>(k, t, p, n);
    close exact_value_share(k, p, n, bytes);
    leak exact_value_share(k, p, n, bytes);
        }
        cons(b, tail) => {
            {
            produce_lem_ptr_chunk implies(fixed_byte_array(p, n, bytes),
                sep(exact_half_byte(p, b), sep(scaledp(1/2, u8_full_borrow_content(t, p)), fixed_byte_array(p + 1, n - 1, tail))))() {
                open fixed_byte_array(p, n, bytes)();
                open array(p, n, bytes);
                close exact_half_byte(p, b)();
                close [1/2]u8_full_borrow_content(t, p)();
                close scaledp(1/2, u8_full_borrow_content(t, p))();
                close fixed_byte_array(p + 1, n - 1, tail)();
                close sep(scaledp(1/2, u8_full_borrow_content(t, p)), fixed_byte_array(p + 1, n - 1, tail))();
                close sep(exact_half_byte(p, b), sep(scaledp(1/2, u8_full_borrow_content(t, p)), fixed_byte_array(p + 1, n - 1, tail)))();
            } {
                produce_lem_ptr_chunk implies(
                    sep(exact_half_byte(p, b), sep(scaledp(1/2, u8_full_borrow_content(t, p)), fixed_byte_array(p + 1, n - 1, tail))),
                    fixed_byte_array(p, n, bytes))() {
                    open sep(exact_half_byte(p, b), sep(scaledp(1/2, u8_full_borrow_content(t, p)), fixed_byte_array(p + 1, n - 1, tail)))();
                    open sep(scaledp(1/2, u8_full_borrow_content(t, p)), fixed_byte_array(p + 1, n - 1, tail))();
                    open exact_half_byte(p, b)();
                    open scaledp(1/2, u8_full_borrow_content(t, p))();
                    open [1/2]u8_full_borrow_content(t, p)();
                    merge_fractions points_to::<u8>(p, _);
                    points_to_limits(p);
                    open fixed_byte_array(p + 1, n - 1, tail)();
                    close array(p, n, bytes);
                    close fixed_byte_array(p, n, bytes)();
                } {
                    full_borrow_implies(k, fixed_byte_array(p, n, bytes),
                        sep(exact_half_byte(p, b), sep(scaledp(1/2, u8_full_borrow_content(t, p)), fixed_byte_array(p + 1, n - 1, tail))));
                }
            }
            }
            full_borrow_split_m(k, exact_half_byte(p, b), sep(scaledp(1/2, u8_full_borrow_content(t, p)), fixed_byte_array(p + 1, n - 1, tail)));
            full_borrow_split_m(k, scaledp(1/2, u8_full_borrow_content(t, p)), fixed_byte_array(p + 1, n - 1, tail));
            full_borrow_into_frac_m(k, exact_half_byte(p, b));
            full_borrow_into_frac_m(k, scaledp(1/2, u8_full_borrow_content(t, p)));
            frac_borrow_implies_scaled(k, 1/2, u8_full_borrow_content(t, p));
            close u8_share(k, t, p);
            leak u8_share(k, t, p);
            share_fixed_array_m(tail, k, t, p + 1, n - 1);
    close array_share::<u8>(k, t, p, n);
    leak array_share::<u8>(k, t, p, n);
    close exact_value_share(k, p, n, bytes);
    leak exact_value_share(k, p, n, bytes);
        }
    }
}

lem exact_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, p: *u8, n: usize, bytes: list<u8>)
    req [_]array_share::<u8>(k, t, p, n) &*& [_]exact_value_share(k, p, n, bytes) &*&
        lifetime_inclusion(k1, k) == true;
    ens [_]array_share::<u8>(k1, t, p, n) &*& [_]exact_value_share(k1, p, n, bytes);
{
    open array_share::<u8>(k, t, p, n);
    open exact_value_share(k, p, n, bytes);
    if n > 0 {
        open u8_share(k, t, p);
        frac_borrow_mono(k, k1, u8_full_borrow_content(t, p));
        close u8_share(k1, t, p);
        leak u8_share(k1, t, p);
        frac_borrow_mono(k, k1, exact_half_byte(p, head(bytes)));
        exact_share_mono(k, k1, t, p + 1, n - 1, tail(bytes));
    }
    close array_share::<u8>(k1, t, p, n);
    leak array_share::<u8>(k1, t, p, n);
    close exact_value_share(k1, p, n, bytes);
    leak exact_value_share(k1, p, n, bytes);
}

pred round_empty() = true;
pred_ctor round_restore_context(t: thread_id_t, s: *[MaybeUninit<u8>], n: usize, suffix: list<MaybeUninit<u8>>)() =
    slice_ptr_valid::<MaybeUninit<u8>>(s as *MaybeUninit<u8>,s.len()) == true &*& n <= s.len() &*&
    (s as *MaybeUninit<u8>)[n..s.len()] |-> suffix &*& foreach(suffix,own::<MaybeUninit<u8>>(t));
pred_ctor round_finish_input<'a>(t: thread_id_t, s: *[MaybeUninit<u8>], n: usize, kstrong: lifetime_t, q: real,
    prefix: list<MaybeUninit<u8>>, suffix: list<MaybeUninit<u8>>)() =
    close_full_borrow_token_strong(kstrong,slice_full_borrow_content::<MaybeUninit<u8>>(t,s),q,'a) &*& lifetime_inclusion('a,kstrong) == true &*&
    0 < s.len() &*& n <= s.len() &*& slice_ptr_valid::<MaybeUninit<u8>>(s as *MaybeUninit<u8>,s.len()) == true &*&
    (s as *MaybeUninit<u8>)[..n] |-> prefix &*& foreach(prefix,own::<MaybeUninit<u8>>(t)) &*& forall(prefix,initialized) == true &*&
    (s as *MaybeUninit<u8>)[n..s.len()] |-> suffix &*& foreach(suffix,own::<MaybeUninit<u8>>(t));
pred_ctor round_finish_output<'a>(t: thread_id_t, s: *[MaybeUninit<u8>], n: usize, q: real)() =
    [q]lifetime_token('a) &*& slice_ptr_valid::<u8>(s as *u8,n) == true &*& [_]array_share::<u8>('a,t,s as *u8,n);
lem finish_round_prefix_m<'a>(t: thread_id_t, s: *[MaybeUninit<u8>], n: usize,
    kstrong: lifetime_t, q: real, prefix: list<MaybeUninit<u8>>, suffix: list<MaybeUninit<u8>>)
    req atomic_mask(MaskTop) &*& round_finish_input::<'a>(t,s,n,kstrong,q,prefix,suffix)();
    ens atomic_mask(MaskTop) &*& round_finish_output::<'a>(t,s,n,q)();
{
    open round_finish_input::<'a>(t,s,n,kstrong,q,prefix,suffix)();
    let p = s as *MaybeUninit<u8>;
    leak foreach(prefix,own::<MaybeUninit<u8>>(t));
    initialized_to_bytes(p,n);
    let bytes = map(mu_byte,prefix);
    let bp = p as *u8;
    std::mem::size_of_MaybeUninit::<u8>();
    align_of_u8();
    div_rem_nonneg_unique(bp as usize,1,bp as usize,0);
    assert slice_ptr_valid::<u8>(bp,n) == true;
    close fixed_byte_array(bp,n,bytes)();
    {
    produce_lem_ptr_chunk full_borrow_convert_strong(round_restore_context(t,s,n,suffix),
        fixed_byte_array(bp,n,bytes),kstrong,slice_full_borrow_content::<MaybeUninit<u8>>(t,s))() {
        open round_restore_context(t,s,n,suffix)();
        open fixed_byte_array(bp,n,bytes)();
        bytes_to_initialized(bp,n);
        canonical_mu_owners(bytes,t);
        if n == 0 { open array(p,0,_); open foreach(map(MaybeUninit::new,bytes),own::<MaybeUninit<u8>>(t)); }
        if n == s.len() { open array(p+n,0,_); open foreach(suffix,own::<MaybeUninit<u8>>(t)); }
        if 0 < n && n < s.len() { array_join(p); foreach_append(map(MaybeUninit::new,bytes),suffix); }
        close slice_full_borrow_content::<MaybeUninit<u8>>(t,s)();
    } {
        close round_restore_context(t,s,n,suffix)();
        close_full_borrow_strong_m(kstrong,slice_full_borrow_content::<MaybeUninit<u8>>(t,s),fixed_byte_array(bp,n,bytes));
    }
    }
    share_fixed_array_m(bytes,kstrong,t,bp,n);
    exact_share_mono(kstrong,'a,t,bp,n,bytes);
    close round_finish_output::<'a>(t,s,n,q)();
}
pred_ctor round_close_input<'a>(t: thread_id_t,s: *[MaybeUninit<u8>],kstrong: lifetime_t,q: real)() =
    close_full_borrow_token_strong(kstrong,slice_full_borrow_content::<MaybeUninit<u8>>(t,s),q,'a) &*&
    lifetime_inclusion('a,kstrong) == true &*& slice_ptr_valid::<MaybeUninit<u8>>(s as *MaybeUninit<u8>,s.len()) == true &*&
    (s as *MaybeUninit<u8>)[..s.len()] |-> ?vs &*& foreach(vs,own::<MaybeUninit<u8>>(t));
pred_ctor round_close_output<'a>(t: thread_id_t,s: *[MaybeUninit<u8>],q: real)() =
    [q]lifetime_token('a) &*& full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(t,s));
lem close_round_parent_m<'a>(t: thread_id_t,s: *[MaybeUninit<u8>],kstrong: lifetime_t,q: real)
    req atomic_mask(MaskTop) &*& round_close_input::<'a>(t,s,kstrong,q)();
    ens atomic_mask(MaskTop) &*& round_close_output::<'a>(t,s,q)();
{
    open round_close_input::<'a>(t,s,kstrong,q)();
    close slice_full_borrow_content::<MaybeUninit<u8>>(t,s)();
    {
    produce_lem_ptr_chunk full_borrow_convert_strong(round_empty,slice_full_borrow_content::<MaybeUninit<u8>>(t,s),kstrong,
        slice_full_borrow_content::<MaybeUninit<u8>>(t,s))() {
        open round_empty();
    } {
        close round_empty();
        close_full_borrow_strong_m(kstrong,slice_full_borrow_content::<MaybeUninit<u8>>(t,s),slice_full_borrow_content::<MaybeUninit<u8>>(t,s));
    }
    }
    full_borrow_mono(kstrong,'a,slice_full_borrow_content::<MaybeUninit<u8>>(t,s));
    close round_close_output::<'a>(t,s,q)();
}
@*/
/*@
pred round_up_unwind_context(t: thread_id_t,s: *[MaybeUninit<u8>],n: usize,
    prefix: list<MaybeUninit<u8>>,suffix: list<MaybeUninit<u8>>) =
    n == length(prefix) &*& 0 <= n &*& n <= s.len() &*&
    (s as *MaybeUninit<u8>)[n..s.len()] |-> suffix &*& foreach(suffix,own::<MaybeUninit<u8>>(t));
@*/
/*@
pred digit_storage_phase(raw: bool) = true;
lem initialized_mu_byte_owner(v: MaybeUninit<u8>,t: thread_id_t)
    req initialized(v) == true;
    ens own::<MaybeUninit<u8>>(t)(v);
{
    match v.inner() { none => {} some(b) => { close u8_own(t,b); } }
    close std::mem::MaybeUninit_own::<u8>()(t,v);
    close own::<MaybeUninit<u8>>(t)(v);
}
@*/
/*@
pred decoded_read_pending(k: lifetime_t,d: *std::num::imp::flt2dec::decoder::Decoded,q: real,
    active: bool,v: std::num::imp::flt2dec::decoder::Decoded,f: real) =
    if active { close_frac_borrow_token(f,std::num::imp::flt2dec::decoder::Decoded_value(d,v),q,k) } else { true };
@*/
/*@
pred_ctor fp_setup_cell(p: *std::num::imp::diy_float::Fp)() =
    std::num::imp::diy_float::Fp_f(p,?f) &*& std::num::imp::diy_float::Fp_e(p,?e) &*& std::num::imp::diy_float::struct_Fp_padding(p);
@*/
pub fn format_exact_opt<'a,'d>(
    d: &'d Decoded,
    buf: &'a mut [MaybeUninit<u8>],
    limit: i16,
) -> Option<(/*digits*/ &'a [u8], /*exp*/ i16)>
/*@ req thread_token(?t) &*& [?loan_frac]lifetime_token('a) &*& [?dloan_frac]lifetime_token('d) &*&
    [_]std::num::imp::flt2dec::decoder::Decoded_share('d,t,d) &*&
    full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(t,buf)); @*/
/*@ ens thread_token(t) &*& [loan_frac]lifetime_token('a) &*& [dloan_frac]lifetime_token('d) &*& match result {
    Option::None => full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(t,buf)),
    Option::Some(ret) => [_]slice_share::<u8>()('a,t,ret.0) &*& ret.0 as *u8 == buf as *u8 &*& ret.0.len() <= buf.len()
}; @*/
/*@ on_unwind_ens thread_token(t) &*& [loan_frac]lifetime_token('a) &*& [dloan_frac]lifetime_token('d) &*& full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(t,buf)); @*/
/*@ unwind_cleanup {
    assert [?dfraction] decoded_read_pending('d,d,dloan_frac,?active,?dv,?df);
    open [dfraction] decoded_read_pending('d,d,dloan_frac,active,dv,df);
    if active {
        close [df]std::num::imp::flt2dec::decoder::Decoded_value(d,dv)();
        close_frac_borrow(df,std::num::imp::flt2dec::decoder::Decoded_value(d,dv));
    }
    assert [?phase_fraction] digit_storage_phase(?raw);
    open [phase_fraction] digit_storage_phase(raw);
    if raw {
        assert close_full_borrow_token_strong(?parent_k,slice_full_borrow_content::<MaybeUninit<u8>>(t,buf),loan_frac,'a);
        close round_close_input::<'a>(t,buf,parent_k,loan_frac)();
        produce_lem_ptr_chunk atomic_block(round_close_input::<'a>(t,buf,parent_k,loan_frac),round_close_output::<'a>(t,buf,loan_frac))() {
            close_round_parent_m::<'a>(t,buf,parent_k,loan_frac);
        } { perform_atomically(); }
        open round_close_output::<'a>(t,buf,loan_frac)();
    }
} @*/
/*@ safety_proof {
    let outcome = call();
    match outcome {
        returning(ret) => {
            match ret {
                Option::None => { leak full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(_t,buf)); }
                Option::Some(pair) => {
                    close Shared_ref_own::<'a,[u8]>()(_t,pair.0);
                    close i16_own(_t,pair.1);
                    close_tuple_2_own::<&'a [u8],i16>(_t,pair);
                }
            }
            close std::option::Option_own::<(&'a [u8],i16)>()(_t,ret);
        }
        unwinding => { leak full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(_t,buf)); }
    }
} @*/

{
    //@ close digit_storage_phase(false);
    //@ open [_]std::num::imp::flt2dec::decoder::Decoded_share('d,t,d);
    //@ assert [_]exists::<std::num::imp::flt2dec::decoder::Decoded>(?decoded_value);
    //@ let decoded_fraction = open_frac_borrow('d,std::num::imp::flt2dec::decoder::Decoded_value(d,decoded_value),dloan_frac);
    //@ open [decoded_fraction]std::num::imp::flt2dec::decoder::Decoded_value(d,decoded_value)();
    //@ close decoded_read_pending('d,d,dloan_frac,true,decoded_value,decoded_fraction);

    assert!(d.mant > 0);
    assert!(d.mant < (1 << 61)); // we need at least three bits of additional precision
    //@ close exists::<bool>(true);
    assert!(!buf.is_empty/*@::<MaybeUninit<u8>,'a>@*/());

    // normalize and scale `v`.
    //@ close u64_own(t,decoded_value.mant);
    //@ close i16_own(t,decoded_value.exp);
    //@ close std::num::imp::diy_float::Fp_own(t,std::num::imp::diy_float::Fp { f: decoded_value.mant, e: decoded_value.exp });
    let v = fp_normalize(Fp { f: d.mant, e: d.exp });
    //@ open decoded_read_pending('d,d,dloan_frac,true,decoded_value,decoded_fraction);
    //@ close [decoded_fraction]std::num::imp::flt2dec::decoder::Decoded_value(d,decoded_value)();
    //@ close_frac_borrow(decoded_fraction,std::num::imp::flt2dec::decoder::Decoded_value(d,decoded_value));
    //@ close decoded_read_pending('d,d,dloan_frac,false,decoded_value,decoded_fraction);
    //@ leak decoded_read_pending('d,d,dloan_frac,false,decoded_value,decoded_fraction);
    //@ assert std::num::imp::diy_float::Fp_own(t,?normalized);
    //@ open std::num::imp::diy_float::Fp_own(t,normalized);
    //@ open u64_own(t,normalized.f);
    //@ open i16_own(t,normalized.e);

    let (minusk, cached) = cached_power(ALPHA - v.e - 64, GAMMA - v.e - 64);
    //@ assert <(i16,std::num::imp::diy_float::Fp)>.own(t,?cached_result);
    //@ open_tuple_2_own::<i16,std::num::imp::diy_float::Fp>(t,cached_result);
    //@ open i16_own(t,cached_result.0);
    //@ close u64_own(t,normalized.f);
    //@ close i16_own(t,normalized.e);
    //@ close std::num::imp::diy_float::Fp_own(t,normalized);
    let v = fp_mul(v,cached);
    //@ assert std::num::imp::diy_float::Fp_own(t,?scaled);
    //@ open std::num::imp::diy_float::Fp_own(t,scaled);
    //@ open u64_own(t,scaled.f);
    //@ open i16_own(t,scaled.e);


    // divide `v` into integral and fractional parts.
    let e = -v.e as usize;
    let vint = (v.f >> e) as u32;
    let vfrac = v.f & ((1 << e) - 1);

    let requested_digits = buf.len();

    const POW10_UP_TO_9: [u32; 10] =
        [1, 10, 100, 1000, 10_000, 100_000, 1_000_000, 10_000_000, 100_000_000, 1_000_000_000];

    // We deviate from the original algorithm here and do some early checks to determine if we can satisfy requested_digits.
    // If we determine that we can't, we exit early and avoid most of the heavy lifting that the algorithm otherwise does.
    //
    // When vfrac is zero, we can easily determine if vint can satisfy requested digits:
    //      If requested_digits >= 11, vint is not able to exhaust the count by itself since 10^(11 -1) > u32 max value >= vint.
    //      If vint < 10^(requested_digits - 1), vint cannot exhaust the count.
    //      Otherwise, vint might be able to exhaust the count and we need to execute the rest of the code.
    if (vfrac == 0) && ((requested_digits >= 11) || (vint < POW10_UP_TO_9[requested_digits - 1])) {
        //@ open digit_storage_phase(false);
        return None;
    }

    // both old `v` and new `v` (scaled by `10^-k`) has an error of < 1 ulp (Theorem 5.1).
    // as we don't know the error is positive or negative, we use two approximations
    // spaced equally and have the maximal error of 2 ulps (same to the shortest case).
    //
    // the goal is to find the exactly rounded series of digits that are common to
    // both `v - 1 ulp` and `v + 1 ulp`, so that we are maximally confident.
    // if this is not possible, we don't know which one is the correct output for `v`,
    // so we give up and fall back.
    //
    // `err` is defined as `1 ulp * 2^e` here (same to the ulp in `vfrac`),
    // and we will scale it whenever `v` gets scaled.
    let mut err = 1;

    // calculate the largest `10^max_kappa` no more than `v` (thus `v < 10^(max_kappa+1)`).
    // this is an upper bound of `kappa` below.
    let (max_kappa, max_ten_kappa) = max_pow10_no_more_than(vint);
    //@ assert <(u8,u32)>.own(t,?maxpow_result);
    //@ open_tuple_2_own::<u8,u32>(t,maxpow_result);
    //@ open u8_own(t,maxpow_result.0);
    //@ open u32_own(t,maxpow_result.1);


    let mut i = 0;
    let exp = max_kappa as i16 - minusk + 1;
    //@ open digit_storage_phase(false);
    //@ let kstrong = open_full_borrow_strong('a,slice_full_borrow_content::<MaybeUninit<u8>>(t,buf),loan_frac);
    //@ open slice_full_borrow_content::<MaybeUninit<u8>>(t,buf)();
    //@ let p = buf as *MaybeUninit<u8>;
    //@ close digit_storage_phase(true);


    // if we are working with the last-digit limitation, we need to shorten the buffer
    // before the actual rendering in order to avoid double rounding.
    // note that we have to enlarge the buffer again when rounding up happens!
    let len = if exp <= limit {
        // oops, we cannot even produce *one* digit.
        // this is possible when, say, we've got something like 9.5 and it's being rounded to 10.
        //
        // in principle we can immediately call `possibly_round` with an empty buffer,
        // but scaling `max_ten_kappa << e` by 10 can result in overflow.
        // thus we are being sloppy here and widen the error range by a factor of 10.
        // this will increase the false negative rate, but only very, *very* slightly;
        // it can only matter noticeably when the mantissa is bigger than 60 bits.
        //
        // SAFETY: `len=0`, so the obligation of having initialized this memory is trivial.
        //@ open digit_storage_phase(true);
        //@ close digit_storage_phase(false);
        //@ leak digit_storage_phase(false);
        return unsafe {
            possibly_round/*@::<'a>@*/(buf, 0, exp, limit, v.f / 10, (max_ten_kappa as u64) << e, err << e)
        };
    } else if ((exp as i32 - limit as i32) as usize) < buf.len() {
        (exp - limit) as usize
    } else {
        buf.len()
    };
    debug_assert!(len > 0);

    // render integral parts.
    // the error is entirely fractional, so we don't need to check it in this part.
    let mut kappa = max_kappa as i16;
    let mut ten_kappa = max_ten_kappa; // 10^kappa
    let mut remainder = vint; // digits yet to be rendered
    loop {
        /*@ inv kappa |-> ?kappa_value &*& ten_kappa |-> ?ten_value &*& thread_token(t) &*& [dloan_frac]lifetime_token('d) &*& [_]decoded_read_pending('d,d,dloan_frac,false,decoded_value,decoded_fraction) &*& lifetime_token(func_lft) &*& digit_storage_phase(true) &*&
            close_full_borrow_token_strong(kstrong,slice_full_borrow_content::<MaybeUninit<u8>>(t,buf),loan_frac,'a) &*&
            lifetime_inclusion('a,kstrong) == true &*&
            slice_ptr_valid::<MaybeUninit<u8>>(p,buf.len()) == true &*& 0 < buf.len() &*&
            p[..buf.len()] |-> ?values &*& foreach(values,own::<MaybeUninit<u8>>(t)) &*&
            forall(take(i,values),initialized) == true &*& 0 <= i &*& i <= buf.len(); @*/

        // we always have at least one digit to render
        // invariants:
        // - `remainder < 10^(kappa+1)`
        // - `vint = d[0..n-1] * 10^(kappa+1) + remainder`
        //   (it follows that `remainder = vint % 10^(kappa+1)`)

        // divide `remainder` by `10^kappa`. both are scaled by `2^-e`.
        let q = remainder / ten_kappa;
        let r = remainder % ten_kappa;
        debug_assert!(q < 10);
        //@ assert p[..buf.len()] |-> ?before_write;
        /*@ if i < buf.len() {
            array_split(p,i);
            open array(p+i,buf.len()-i,drop(i,before_write));
        } @*/
        buf[i] = MaybeUninit::new/*@::<u8>@*/(b'0' + q as u8);
        //@ assert *(p+i) |-> ?written_digit;
        //@ assert initialized(written_digit) == true;
        //@ drop_n_plus_one(i,before_write);
        //@ close array(p+i,buf.len()-i,cons(written_digit,drop(i+1,before_write)));
        //@ array_join(p);
        //@ initialized_mu_byte_owner(written_digit,t);
        //@ replace_mu_byte_owners(before_write,t,i,written_digit);
        //@ initialized_next(before_write,i,written_digit);

        i += 1;

        // is the buffer full? run the rounding pass with the remainder.
        if i == len {
            //@ open digit_storage_phase(true);
            //@ close digit_storage_phase(false);
            //@ leak digit_storage_phase(false);

            let vrem = ((r as u64) << e) + vfrac; // == (v % 10^kappa) * 2^e
            // SAFETY: we have initialized `len` many bytes.
            return unsafe {
                possibly_round/*@::<'a>@*/(buf, len, exp, limit, vrem, (ten_kappa as u64) << e, err << e)
            };
        }

        // break the loop when we have rendered all integral digits.
        // the exact number of digits is `max_kappa + 1` as `plus1 < 10^(max_kappa+1)`.
        if i > max_kappa as usize {
            debug_assert_eq!(ten_kappa, 1);
            debug_assert_eq!(kappa, 0);
            break;
        }

        // restore invariants
        kappa -= 1;
        ten_kappa /= 10;
        remainder = r;
    }

    // render fractional parts.
    //
    // in principle we can continue to the last available digit and check for the accuracy.
    // unfortunately we are working with the finite-sized integers, so we need some criterion
    // to detect the overflow. V8 uses `remainder > err`, which becomes false when
    // the first `i` significant digits of `v - 1 ulp` and `v` differ. however this rejects
    // too many otherwise valid input.
    //
    // since the later phase has a correct overflow detection, we instead use tighter criterion:
    // we continue til `err` exceeds `10^kappa / 2`, so that the range between `v - 1 ulp` and
    // `v + 1 ulp` definitely contains two or more rounded representations. this is same to
    // the first two comparisons from `possibly_round`, for the reference.
    let mut remainder = vfrac;
    let maxerr = 1 << (e - 1);
    //@ assert std_tuple_2__0_::<&'a u32,&'a u32>(?debug_ten_ptr,?debug_ten_left);
    //@ assert std_tuple_2__0_::<&'a i16,&'a i16>(?debug_kappa_ptr,?debug_kappa_left);
    //@ assert [?setup_frac0]std::num::imp::diy_float::Fp_f(?setup_fp0,?setup_f0);
    //@ close [setup_frac0]fp_setup_cell(setup_fp0)();
    //@ assert [?setup_frac1]std::num::imp::diy_float::Fp_f(?setup_fp1,?setup_f1);
    //@ close [setup_frac1]fp_setup_cell(setup_fp1)();
    //@ assert [?setup_frac2]std::num::imp::diy_float::Fp_f(?setup_fp2,?setup_f2);
    //@ close [setup_frac2]fp_setup_cell(setup_fp2)();
    //@ assert [?setup_frac3]std::num::imp::diy_float::Fp_f(?setup_fp3,?setup_f3);
    //@ close [setup_frac3]fp_setup_cell(setup_fp3)();
    //@ assert [?setup_frac4]std::num::imp::diy_float::Fp_f(?setup_fp4,?setup_f4);
    //@ close [setup_frac4]fp_setup_cell(setup_fp4)();
    //@ assert [?setup_frac5]std::num::imp::diy_float::Fp_f(?setup_fp5,?setup_f5);
    //@ close [setup_frac5]fp_setup_cell(setup_fp5)();
    //@ assert [?setup_frac6]std::num::imp::diy_float::Fp_f(?setup_fp6,?setup_f6);
    //@ close [setup_frac6]fp_setup_cell(setup_fp6)();
    //@ open [setup_frac0]fp_setup_cell(setup_fp0)();
    //@ open [setup_frac1]fp_setup_cell(setup_fp1)();
    //@ open [setup_frac2]fp_setup_cell(setup_fp2)();
    //@ open [setup_frac3]fp_setup_cell(setup_fp3)();
    //@ open [setup_frac4]fp_setup_cell(setup_fp4)();
    //@ open [setup_frac5]fp_setup_cell(setup_fp5)();
    //@ open [setup_frac6]fp_setup_cell(setup_fp6)();
    //@ assert std_tuple_2__0::<i16,std::num::imp::diy_float::Fp>(?setup_cache,?setup_cache_k);
    //@ assert std_tuple_2__0::<u8,u32>(?setup_maxpow,?setup_maxpow_k);
    /*@ if vfrac == 0 {
        assert array::<u32>(?initialized_table,10,?initialized_powers);
        array_to_array_(initialized_table);
    } @*/
    //@ assert array_::<u32>(?setup_table,10,?setup_powers);
    while err < maxerr {
        /*@ inv [setup_frac0]std::num::imp::diy_float::Fp_f(setup_fp0,?frame_f0) &*&
            [setup_frac0]std::num::imp::diy_float::Fp_e(setup_fp0,?frame_e0) &*&
            [setup_frac0]std::num::imp::diy_float::struct_Fp_padding(setup_fp0) &*&
            [setup_frac1]std::num::imp::diy_float::Fp_f(setup_fp1,?frame_f1) &*&
            [setup_frac1]std::num::imp::diy_float::Fp_e(setup_fp1,?frame_e1) &*&
            [setup_frac1]std::num::imp::diy_float::struct_Fp_padding(setup_fp1) &*&
            [setup_frac2]std::num::imp::diy_float::Fp_f(setup_fp2,?frame_f2) &*&
            [setup_frac2]std::num::imp::diy_float::Fp_e(setup_fp2,?frame_e2) &*&
            [setup_frac2]std::num::imp::diy_float::struct_Fp_padding(setup_fp2) &*&
            [setup_frac3]std::num::imp::diy_float::Fp_f(setup_fp3,?frame_f3) &*&
            [setup_frac3]std::num::imp::diy_float::Fp_e(setup_fp3,?frame_e3) &*&
            [setup_frac3]std::num::imp::diy_float::struct_Fp_padding(setup_fp3) &*&
            [setup_frac4]std::num::imp::diy_float::Fp_f(setup_fp4,?frame_f4) &*&
            [setup_frac4]std::num::imp::diy_float::Fp_e(setup_fp4,?frame_e4) &*&
            [setup_frac4]std::num::imp::diy_float::struct_Fp_padding(setup_fp4) &*&
            [setup_frac5]std::num::imp::diy_float::Fp_f(setup_fp5,?frame_f5) &*&
            [setup_frac5]std::num::imp::diy_float::Fp_e(setup_fp5,?frame_e5) &*&
            [setup_frac5]std::num::imp::diy_float::struct_Fp_padding(setup_fp5) &*&
            [setup_frac6]std::num::imp::diy_float::Fp_f(setup_fp6,?frame_f6) &*&
            [setup_frac6]std::num::imp::diy_float::Fp_e(setup_fp6,?frame_e6) &*&
            [setup_frac6]std::num::imp::diy_float::struct_Fp_padding(setup_fp6) &*&
            std_tuple_2__0::<i16,std::num::imp::diy_float::Fp>(setup_cache,?frame_cache_k) &*&
            struct_std_tuple_2__padding::<i16,std::num::imp::diy_float::Fp>(setup_cache) &*&
            std_tuple_2__0::<u8,u32>(setup_maxpow,?frame_maxpow_k) &*&
            std_tuple_2__1::<u8,u32>(setup_maxpow,?frame_maxpow_ten) &*&
            struct_std_tuple_2__padding::<u8,u32>(setup_maxpow) &*&
            array_::<u32>(setup_table,10,?frame_powers) &*&
            std_tuple_2__0_::<&'a u32,&'a u32>(debug_ten_ptr,debug_ten_left) &*&
            std_tuple_2__1_::<&'a u32,&'a u32>(debug_ten_ptr,?debug_ten_right) &*&
            struct_std_tuple_2__padding::<&'a u32,&'a u32>(debug_ten_ptr) &*&
            std_tuple_2__0_::<&'a i16,&'a i16>(debug_kappa_ptr,debug_kappa_left) &*&
            std_tuple_2__1_::<&'a i16,&'a i16>(debug_kappa_ptr,?debug_kappa_right) &*&
            struct_std_tuple_2__padding::<&'a i16,&'a i16>(debug_kappa_ptr) &*&
            kappa |-> ?kappa_fraction &*& ten_kappa |-> ?ten_fraction &*& thread_token(t) &*& [dloan_frac]lifetime_token('d) &*& [_]decoded_read_pending('d,d,dloan_frac,false,decoded_value,decoded_fraction) &*& lifetime_token(func_lft) &*& digit_storage_phase(true) &*&
            close_full_borrow_token_strong(kstrong,slice_full_borrow_content::<MaybeUninit<u8>>(t,buf),loan_frac,'a) &*&
            lifetime_inclusion('a,kstrong) == true &*&
            slice_ptr_valid::<MaybeUninit<u8>>(p,buf.len()) == true &*& 0 < buf.len() &*&
            p[..buf.len()] |-> ?fraction_values &*& foreach(fraction_values,own::<MaybeUninit<u8>>(t)) &*&
            forall(take(i,fraction_values),initialized) == true &*& 0 <= i &*& i <= buf.len(); @*/

        // invariants, where `m = max_kappa + 1` (# of digits in the integral part):
        // - `remainder < 2^e`
        // - `vfrac * 10^(n-m) = d[m..n-1] * 2^e + remainder`
        // - `err = 10^(n-m)`

        remainder *= 10; // won't overflow, `2^e * 10 < 2^64`
        err *= 10; // won't overflow, `err * 10 < 2^e * 5 < 2^64`

        // divide `remainder` by `10^kappa`.
        // both are scaled by `2^e / 10^kappa`, so the latter is implicit here.
        let q = remainder >> e;
        let r = remainder & ((1 << e) - 1);
        debug_assert!(q < 10);
        //@ assert p[..buf.len()] |-> ?fraction_before_write;
        /*@ if i < buf.len() {
            array_split(p,i);
            open array(p+i,buf.len()-i,drop(i,fraction_before_write));
        } @*/
        buf[i] = MaybeUninit::new/*@::<u8>@*/(b'0' + q as u8);
        //@ assert *(p+i) |-> ?fraction_written_digit;
        //@ assert initialized(fraction_written_digit) == true;
        //@ drop_n_plus_one(i,fraction_before_write);
        //@ close array(p+i,buf.len()-i,cons(fraction_written_digit,drop(i+1,fraction_before_write)));
        //@ array_join(p);
        //@ initialized_mu_byte_owner(fraction_written_digit,t);
        //@ replace_mu_byte_owners(fraction_before_write,t,i,fraction_written_digit);
        //@ initialized_next(fraction_before_write,i,fraction_written_digit);

        i += 1;

        // is the buffer full? run the rounding pass with the remainder.
        if i == len {
            //@ open digit_storage_phase(true);
            //@ close digit_storage_phase(false);
            //@ leak digit_storage_phase(false);

            // SAFETY: we have initialized `len` many bytes.
            return unsafe { possibly_round/*@::<'a>@*/(buf, len, exp, limit, r, 1 << e, err) };
        }

        // restore invariants
        remainder = r;
    }

    // further calculation is useless (`possibly_round` definitely fails), so we give up.
    //@ open digit_storage_phase(true);
    //@ close round_close_input::<'a>(t,buf,kstrong,loan_frac)();
    /*@
    produce_lem_ptr_chunk atomic_block(round_close_input::<'a>(t,buf,kstrong,loan_frac),round_close_output::<'a>(t,buf,loan_frac))() {
        close_round_parent_m::<'a>(t,buf,kstrong,loan_frac);
    } { perform_atomically(); }
    @*/
    //@ open round_close_output::<'a>(t,buf,loan_frac)();
    return None;

    unsafe fn possibly_round<'a>(
        buf: &'a mut [MaybeUninit<u8>],
        mut len: usize,
        mut exp: i16,
        limit: i16,
        remainder: u64,
        ten_kappa: u64,
        ulp: u64,
    ) -> Option<(&'a [u8], i16)> 
    /*@ req thread_token(?t) &*&
     close_full_borrow_token_strong(?kstrong,slice_full_borrow_content::<MaybeUninit<u8>>(t,buf),?q,'a) &*&
     lifetime_inclusion('a,kstrong) == true &*& 0 < buf.len() &*& len <= buf.len() &*&
     slice_ptr_valid::<MaybeUninit<u8>>(buf as *MaybeUninit<u8>,buf.len()) == true &*&
     (buf as *MaybeUninit<u8>)[..buf.len()] |-> ?initial &*& foreach(initial,own::<MaybeUninit<u8>>(t)) &*&
     forall(take(len,initial),initialized) == true; @*/
    /*@ ens thread_token(t) &*& [q]lifetime_token('a) &*& match result {
     Option::None => full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(t,buf)),
     Option::Some(ret) => [_]slice_share::<u8>()('a,t,ret.0) &*& ret.0 as *u8 == buf as *u8 &*& ret.0.len() <= buf.len()
     }; @*/
    /*@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(t,buf)); @*/
    /*@ unwind_cleanup {
        assert round_up_unwind_context(t,buf,?unwind_n,?unwind_prefix,?unwind_suffix);
        finish_round_unwind(t,buf as *u8,unwind_n);
        open round_up_unwind_context(t,buf,unwind_n,unwind_prefix,unwind_suffix);
        assert (buf as *u8)[..unwind_n] |-> ?unwind_bytes;
        leak foreach(map(mu_byte,unwind_prefix),own::<u8>(t));
        bytes_to_initialized(buf as *u8,unwind_n);
        canonical_mu_owners(unwind_bytes,t);
        array_join(buf as *MaybeUninit<u8>);
        foreach_append(map(MaybeUninit::new,unwind_bytes),unwind_suffix);
        close round_close_input::<'a>(t,buf,kstrong,q)();
        produce_lem_ptr_chunk atomic_block(round_close_input::<'a>(t,buf,kstrong,q),round_close_output::<'a>(t,buf,q))() {
            close_round_parent_m::<'a>(t,buf,kstrong,q);
        } { perform_atomically(); }
        open round_close_output::<'a>(t,buf,q)();
    } @*/
    {
        use core::ops::IndexMut;
        //@ let p = buf as *MaybeUninit<u8>;
        debug_assert!(remainder < ten_kappa);

        //           10^kappa
        //    :   :   :<->:   :
        //    :   :   :   :   :
        //    :|1 ulp|1 ulp|  :
        //    :|<--->|<--->|  :
        // ----|-----|-----|----
        //     |     v     |
        // v - 1 ulp   v + 1 ulp
        //
        // (for the reference, the dotted line indicates the exact value for
        // possible representations in given number of digits.)
        //
        // error is too large that there are at least three possible representations
        // between `v - 1 ulp` and `v + 1 ulp`. we cannot determine which one is correct.
        if ulp >= ten_kappa {
        //@ close round_close_input::<'a>(t,buf,kstrong,q)();
        /*@
        produce_lem_ptr_chunk atomic_block(round_close_input::<'a>(t,buf,kstrong,q),round_close_output::<'a>(t,buf,q))() {
          close_round_parent_m::<'a>(t,buf,kstrong,q);
        } { perform_atomically(); }
        @*/
        //@ open round_close_output::<'a>(t,buf,q)();
            return None;
        }

        //    10^kappa
        //   :<------->:
        //   :         :
        //   : |1 ulp|1 ulp|
        //   : |<--->|<--->|
        // ----|-----|-----|----
        //     |     v     |
        // v - 1 ulp   v + 1 ulp
        //
        // in fact, 1/2 ulp is enough to introduce two possible representations.
        // (remember that we need a unique representation for both `v - 1 ulp` and `v + 1 ulp`.)
        // this won't overflow, as `ulp < ten_kappa` from the first check.
        if ten_kappa - ulp <= ulp {
        //@ close round_close_input::<'a>(t,buf,kstrong,q)();
        /*@
        produce_lem_ptr_chunk atomic_block(round_close_input::<'a>(t,buf,kstrong,q),round_close_output::<'a>(t,buf,q))() {
          close_round_parent_m::<'a>(t,buf,kstrong,q);
        } { perform_atomically(); }
        @*/
        //@ open round_close_output::<'a>(t,buf,q)();
            return None;
        }

        //     remainder
        //       :<->|                           :
        //       :   |                           :
        //       :<--------- 10^kappa ---------->:
        //     | :   |                           :
        //     |1 ulp|1 ulp|                     :
        //     |<--->|<--->|                     :
        // ----|-----|-----|------------------------
        //     |     v     |
        // v - 1 ulp   v + 1 ulp
        //
        // if `v + 1 ulp` is closer to the rounded-down representation (which is already in `buf`),
        // then we can safely return. note that `v - 1 ulp` *can* be less than the current
        // representation, but as `1 ulp < 10^kappa / 2`, this condition is enough:
        // the distance between `v - 1 ulp` and the current representation
        // cannot exceed `10^kappa / 2`.
        //
        // the condition equals to `remainder + ulp < 10^kappa / 2`.
        // since this can easily overflow, first check if `remainder < 10^kappa / 2`.
        // we've already verified that `ulp < 10^kappa / 2`, so as long as
        // `10^kappa` did not overflow after all, the second check is fine.
        if ten_kappa - remainder > remainder && ten_kappa - 2 * remainder >= 2 * ulp {
            // SAFETY: our caller initialized that memory.
        //@ assert array::<MaybeUninit<u8>>(p,buf.len(),?full_values);
        //@ array_split(p,len);
        //@ foreach_split(full_values,own::<MaybeUninit<u8>>(t),len);
        //@ close round_finish_input::<'a>(t,buf,len,kstrong,q,take(len,full_values),drop(len,full_values))();
        /*@
        produce_lem_ptr_chunk atomic_block(
          round_finish_input::<'a>(t,buf,len,kstrong,q,take(len,full_values),drop(len,full_values)),
          round_finish_output::<'a>(t,buf,len,q))() {
          finish_round_prefix_m::<'a>(t,buf,len,kstrong,q,take(len,full_values),drop(len,full_values));
        } { perform_atomically(); }
        @*/
        //@ open round_finish_output::<'a>(t,buf,len,q)();
            return Some((unsafe { buf[..len].assume_init_ref/*@::<u8,'a>@*/() }, exp));
        }

        //   :<------- remainder ------>|   :
        //   :                          |   :
        //   :<--------- 10^kappa --------->:
        //   :                    |     |   : |
        //   :                    |1 ulp|1 ulp|
        //   :                    |<--->|<--->|
        // -----------------------|-----|-----|-----
        //                        |     v     |
        //                    v - 1 ulp   v + 1 ulp
        //
        // on the other hands, if `v - 1 ulp` is closer to the rounded-up representation,
        // we should round up and return. for the same reason we don't need to check `v + 1 ulp`.
        //
        // the condition equals to `remainder - ulp >= 10^kappa / 2`.
        // again we first check if `remainder > ulp` (note that this is not `remainder >= ulp`,
        // as `10^kappa` is never zero). also note that `remainder - ulp <= 10^kappa`,
        // so the second check does not overflow.
        if remainder > ulp && ten_kappa - (remainder - ulp) <= remainder - ulp {
            if let Some(c) =
                // SAFETY: our caller must have initialized that memory.
                round_up(unsafe {
                    <[MaybeUninit<u8>]>::assume_init_mut/*@::<u8,'a>@*/(
                        buf.index_mut(..len)
                        /*@ {
                            array_split(p,len);
                            foreach_split(initial,own::<MaybeUninit<u8>>(t),len);
                            leak foreach(take(len,initial),own::<MaybeUninit<u8>>(t));
                            initialized_to_bytes(p,len);
                            byte_owners(map(mu_byte,take(len,initial)),t);
                            std::mem::size_of_MaybeUninit::<u8>();
                            align_of_u8();
                            div_rem_nonneg_unique((p as *u8) as usize,1,(p as *u8) as usize,0);
                            close round_up_unwind_context(t,buf,len,take(len,initial),drop(len,initial));
                        } @*/,
                    )
                })
            {
                //@ open round_up_unwind_context(t,buf,len,take(len,initial),drop(len,initial));
                //@ assert (p as *u8)[..len] |-> ?rounded_bytes;
                //@ leak foreach(map(mu_byte,take(len,initial)),own::<u8>(t));
                //@ bytes_to_initialized(p as *u8,len);
                //@ canonical_mu_owners(rounded_bytes,t);
                //@ array_join(p);
                //@ foreach_append(map(MaybeUninit::new,rounded_bytes),drop(len,initial));
                //@ take_append(len,map(MaybeUninit::new,rounded_bytes),drop(len,initial));
                // only add an additional digit when we've been requested the fixed precision.
                // we also need to check that, if the original buffer was empty,
                // the additional digit can only be added when `exp == limit` (edge case).
                exp += 1;
                if exp > limit && len < buf.len() {
                    //@ assert p[..buf.len()] |-> ?before_write;
                    //@ array_split(p,len);
                    //@ open array(p + len,buf.len()-len,drop(len,before_write));
                    buf[len] = MaybeUninit::new/*@::<u8>@*/(c);
                    //@ drop_n_plus_one(len,before_write);
                    //@ close array(p+len,buf.len()-len,cons(MaybeUninit::new(c),drop(len+1,before_write)));
                    //@ array_join(p);
                    //@ close u8_own(t,c);
                    //@ close std::mem::MaybeUninit_own::<u8>()(t,MaybeUninit::new(c));
                    //@ close own::<MaybeUninit<u8>>(t)(MaybeUninit::new(c));
                    //@ replace_mu_byte_owners(before_write,t,len,MaybeUninit::new(c));
                    //@ initialized_next(before_write,len,MaybeUninit::new(c));
                    len += 1;
                }
            } else {
                //@ open round_up_unwind_context(t,buf,len,take(len,initial),drop(len,initial));
                //@ assert (p as *u8)[..len] |-> ?rounded_bytes;
                //@ leak foreach(map(mu_byte,take(len,initial)),own::<u8>(t));
                //@ bytes_to_initialized(p as *u8,len);
                //@ canonical_mu_owners(rounded_bytes,t);
                //@ array_join(p);
                //@ foreach_append(map(MaybeUninit::new,rounded_bytes),drop(len,initial));
                //@ take_append(len,map(MaybeUninit::new,rounded_bytes),drop(len,initial));
            }
            // SAFETY: we and our caller initialized that memory.
        //@ assert array::<MaybeUninit<u8>>(p,buf.len(),?full_values);
        //@ array_split(p,len);
        //@ foreach_split(full_values,own::<MaybeUninit<u8>>(t),len);
        //@ close round_finish_input::<'a>(t,buf,len,kstrong,q,take(len,full_values),drop(len,full_values))();
        /*@
        produce_lem_ptr_chunk atomic_block(
          round_finish_input::<'a>(t,buf,len,kstrong,q,take(len,full_values),drop(len,full_values)),
          round_finish_output::<'a>(t,buf,len,q))() {
          finish_round_prefix_m::<'a>(t,buf,len,kstrong,q,take(len,full_values),drop(len,full_values));
        } { perform_atomically(); }
        @*/
        //@ open round_finish_output::<'a>(t,buf,len,q)();
            return Some((unsafe { buf[..len].assume_init_ref/*@::<u8,'a>@*/() }, exp));
        }

        // otherwise we are doomed (i.e., some values between `v - 1 ulp` and `v + 1 ulp` are
        // rounding down and others are rounding up) and give up.
        //@ close round_close_input::<'a>(t,buf,kstrong,q)();
        /*@
        produce_lem_ptr_chunk atomic_block(round_close_input::<'a>(t,buf,kstrong,q),round_close_output::<'a>(t,buf,q))() {
          close_round_parent_m::<'a>(t,buf,kstrong,q);
        } { perform_atomically(); }
        @*/
        //@ open round_close_output::<'a>(t,buf,q)();
        None
    }
}

mod flt2dec {
    pub mod strategy {
        pub mod dragon {
            pub use crate::dragon_exact_body::format_exact;
            pub use crate::dragon_shortest_body::format_shortest;
        }
    }
}

pub fn format_exact<'a,'d>(
    d: &'d Decoded,
    buf: &'a mut [MaybeUninit<u8>],
    limit: i16,
 ) -> (/*digits*/ &'a [u8], /*exp*/ i16)
/*@ unwind_cleanup {
    assert [?pending_fraction]decoded_read_pending('d,d,(_q_d/2),?active,?decoded_value,?decoded_fraction);
    open [pending_fraction]decoded_read_pending('d,d,(_q_d/2),active,decoded_value,decoded_fraction);
    if active {
        close [decoded_fraction]std::num::imp::flt2dec::decoder::Decoded_value(d,decoded_value)();
        close_frac_borrow(decoded_fraction,std::num::imp::flt2dec::decoder::Decoded_value(d,decoded_value));
        merge_fractions lifetime_token('d);
    }
    leak full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(_t,buf));
} @*/
{
    use flt2dec::strategy::dragon::format_exact as fallback;
    // SAFETY: The borrow checker is not smart enough to let us use `buf`
    // in the second branch, so we launder the lifetime here. But we only re-use
    // `buf` if `format_exact_opt` returned `None` so this is okay.
    //@ open [_]std::num::imp::flt2dec::decoder::Decoded_share('d,_t,d);
    //@ assert [_]exists::<Decoded>(?wrapper_decoded_value);
    //@ close decoded_read_pending('d,d,(_q_d/2),false,wrapper_decoded_value,0);
    match format_exact_opt/*@::<'a,'d>@*/(d, unsafe { &mut *(buf as *mut _) }, limit) {
        Some(ret) => {
            //@ open decoded_read_pending('d,d,(_q_d/2),false,wrapper_decoded_value,0);
            //@ close Shared_ref_own::<'a,[u8]>()(_t,ret.0);
            //@ close i16_own(_t,ret.1);
            //@ close_tuple_2_own::<&'a [u8],i16>(_t,ret);
            ret
        },
        None => {
            //@ open decoded_read_pending('d,d,(_q_d/2),false,wrapper_decoded_value,0);
            //@ let wrapper_decoded_fraction = open_frac_borrow('d,std::num::imp::flt2dec::decoder::Decoded_value(d,wrapper_decoded_value),(_q_d/2));
            //@ open [wrapper_decoded_fraction]std::num::imp::flt2dec::decoder::Decoded_value(d,wrapper_decoded_value)();
            //@ close decoded_read_pending('d,d,(_q_d/2),true,wrapper_decoded_value,wrapper_decoded_fraction);
            fallback/*@::<'a,'d>@*/(d, buf, limit)
            /*@ {
            open decoded_read_pending('d,d,(_q_d/2),true,wrapper_decoded_value,wrapper_decoded_fraction);
            close [wrapper_decoded_fraction]std::num::imp::flt2dec::decoder::Decoded_value(d,wrapper_decoded_value)();
            close_frac_borrow(wrapper_decoded_fraction,std::num::imp::flt2dec::decoder::Decoded_value(d,wrapper_decoded_value));
            merge_fractions lifetime_token('d);
            } @*/
        },
    }
}

/*@
pred shortest_rounding_phase(t: thread_id_t,buf: *[MaybeUninit<u8>],active: bool,n: usize,prefix: list<MaybeUninit<u8>>,suffix: list<MaybeUninit<u8>>) =
    if active { round_up_unwind_context(t,buf,n,prefix,suffix) } else { true };
@*/
/*@
pred_ctor byte_parent_close_input<'a>(t: thread_id_t,s: *[u8],kstrong: lifetime_t,q: real)() =
    close_full_borrow_token_strong(kstrong,slice_full_borrow_content::<u8>(t,s),q,'a) &*&
    lifetime_inclusion('a,kstrong) == true &*& slice_ptr_valid::<u8>(s as *u8,s.len()) == true &*&
    (s as *u8)[..s.len()] |-> ?vs &*& foreach(vs,own::<u8>(t));
pred_ctor byte_parent_close_output<'a>(t: thread_id_t,s: *[u8],q: real)() =
    [q]lifetime_token('a) &*& full_borrow('a,slice_full_borrow_content::<u8>(t,s));
lem close_byte_parent_m<'a>(t: thread_id_t,s: *[u8],kstrong: lifetime_t,q: real)
    req atomic_mask(MaskTop) &*& byte_parent_close_input::<'a>(t,s,kstrong,q)();
    ens atomic_mask(MaskTop) &*& byte_parent_close_output::<'a>(t,s,q)();
{
    open byte_parent_close_input::<'a>(t,s,kstrong,q)();
    close slice_full_borrow_content::<u8>(t,s)();
    {
    produce_lem_ptr_chunk full_borrow_convert_strong(round_empty,slice_full_borrow_content::<u8>(t,s),kstrong,
        slice_full_borrow_content::<u8>(t,s))() {
        open round_empty();
    } {
        close round_empty();
        close_full_borrow_strong_m(kstrong,slice_full_borrow_content::<u8>(t,s),slice_full_borrow_content::<u8>(t,s));
    }
    }
    full_borrow_mono(kstrong,'a,slice_full_borrow_content::<u8>(t,s));
    close byte_parent_close_output::<'a>(t,s,q)();
}
@*/
/*@
pred_ctor byte_parent_share_output<'r>(t: thread_id_t,buf: *[u8],q: real)() =
    [q]lifetime_token('r) &*& slice_ptr_valid::<u8>(buf as *u8,buf.len()) == true &*& [_]array_share::<u8>('r,t,buf as *u8,buf.len());
lem share_byte_parent_m<'r>(t: thread_id_t,buf: *[u8],kstrong: lifetime_t,q: real)
    req atomic_mask(MaskTop) &*& byte_parent_close_input::<'r>(t,buf,kstrong,q)();
    ens atomic_mask(MaskTop) &*& byte_parent_share_output::<'r>(t,buf,q)();
{
    open byte_parent_close_input::<'r>(t,buf,kstrong,q)();
    assert (buf as *u8)[..buf.len()] |-> ?bytes;
    leak foreach(bytes,own::<u8>(t));
    close fixed_byte_array(buf as *u8,buf.len(),bytes)();
    {
    produce_lem_ptr_chunk full_borrow_convert_strong(round_empty,
        fixed_byte_array(buf as *u8,buf.len(),bytes),kstrong,slice_full_borrow_content::<u8>(t,buf))() {
        open round_empty();
        open fixed_byte_array(buf as *u8,buf.len(),bytes)();
        byte_owners(bytes,t);
        close slice_full_borrow_content::<u8>(t,buf)();
    } {
        close round_empty();
        close_full_borrow_strong_m(kstrong,slice_full_borrow_content::<u8>(t,buf),fixed_byte_array(buf as *u8,buf.len(),bytes));
    }
    }
    share_fixed_array_m(bytes,kstrong,t,buf as *u8,buf.len());
    exact_share_mono(kstrong,'r,t,buf as *u8,buf.len(),bytes);
    close byte_parent_share_output::<'r>(t,buf,q)();
}
@*/
/*@ pred weed_empty_phase(k: lifetime_t,active: bool) = true; @*/

pub fn format_shortest_opt<'a,'d>(
    d: &'d Decoded,
    buf: &'a mut [MaybeUninit<u8>],
) -> Option<(/*digits*/ &'a [u8], /*exp*/ i16)> 
/*@ req thread_token(?t) &*& [?loan_frac]lifetime_token('a) &*& [?dloan_frac]lifetime_token('d) &*&
    [_]std::num::imp::flt2dec::decoder::Decoded_share('d,t,d) &*&
    full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(t,buf)); @*/
/*@ ens thread_token(t) &*& [loan_frac]lifetime_token('a) &*& [dloan_frac]lifetime_token('d) &*& match result {
    Option::None => full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(t,buf)),
    Option::Some(ret) => [_]slice_share::<u8>()('a,t,ret.0) &*& ret.0 as *u8 == buf as *u8 &*& ret.0.len() <= buf.len()
}; @*/
/*@ on_unwind_ens thread_token(t) &*& [loan_frac]lifetime_token('a) &*& [dloan_frac]lifetime_token('d) &*& full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(t,buf)); @*/
/*@ unwind_cleanup {
    assert [?dfraction] decoded_read_pending('d,d,dloan_frac,?active,?dv,?df);
    open [dfraction] decoded_read_pending('d,d,dloan_frac,active,dv,df);
    if active {
        close [df]std::num::imp::flt2dec::decoder::Decoded_value(d,dv)();
        close_frac_borrow(df,std::num::imp::flt2dec::decoder::Decoded_value(d,dv));
    }
    assert shortest_rounding_phase(t,buf,?rounding,?cleanup_n,?cleanup_prefix,?cleanup_suffix);
    open shortest_rounding_phase(t,buf,rounding,cleanup_n,cleanup_prefix,cleanup_suffix);
    if rounding {
        open round_up_unwind_context(t,buf,cleanup_n,cleanup_prefix,cleanup_suffix);
        assert (buf as *u8)[..cleanup_n] |-> ?cleanup_bytes;
        leak foreach(map(mu_byte,cleanup_prefix),own::<u8>(t));
        bytes_to_initialized(buf as *u8,cleanup_n);
        canonical_mu_owners(cleanup_bytes,t);
        array_join(buf as *MaybeUninit<u8>);
        foreach_append(map(MaybeUninit::new,cleanup_bytes),cleanup_suffix);
    }
    assert [?phase_fraction] digit_storage_phase(?raw);
    open [phase_fraction] digit_storage_phase(raw);
    if raw {
        assert close_full_borrow_token_strong(?parent_k,slice_full_borrow_content::<MaybeUninit<u8>>(t,buf),loan_frac,'a);
        close round_close_input::<'a>(t,buf,parent_k,loan_frac)();
        produce_lem_ptr_chunk atomic_block(round_close_input::<'a>(t,buf,parent_k,loan_frac),round_close_output::<'a>(t,buf,loan_frac))() {
            close_round_parent_m::<'a>(t,buf,parent_k,loan_frac);
        } { perform_atomically(); }
        open round_close_output::<'a>(t,buf,loan_frac)();
    }
} @*/
/*@ safety_proof {
    let outcome = call();
    match outcome {
        returning(ret) => {
            match ret {
                Option::None => { leak full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(_t,buf)); }
                Option::Some(pair) => {
                    close Shared_ref_own::<'a,[u8]>()(_t,pair.0);
                    close i16_own(_t,pair.1);
                    close_tuple_2_own::<&'a [u8],i16>(_t,pair);
                }
            }
            close std::option::Option_own::<(&'a [u8],i16)>()(_t,ret);
        }
        unwinding => { leak full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(_t,buf)); }
    }
} @*/

{
    use core::ops::IndexMut;
    //@ close digit_storage_phase(false);
    //@ close shortest_rounding_phase(t,buf,false,0,nil,nil);
    //@ open [_]std::num::imp::flt2dec::decoder::Decoded_share('d,t,d);
    //@ assert [_]exists::<std::num::imp::flt2dec::decoder::Decoded>(?decoded_value);
    //@ let decoded_fraction = open_frac_borrow('d,std::num::imp::flt2dec::decoder::Decoded_value(d,decoded_value),dloan_frac);
    //@ open [decoded_fraction]std::num::imp::flt2dec::decoder::Decoded_value(d,decoded_value)();
    //@ close decoded_read_pending('d,d,dloan_frac,true,decoded_value,decoded_fraction);

    assert!(d.mant > 0);
    assert!(d.minus > 0);
    assert!(d.plus > 0);
    assert!(d.mant.checked_add(d.plus).is_some());
    assert!(d.mant.checked_sub(d.minus).is_some());
    assert!(buf.len() >= MAX_SIG_DIGITS);
    assert!(d.mant + d.plus < (1 << 61)); // we need at least three bits of additional precision

    // start with the normalized values with the shared exponent
    let plus = fp_normalize(Fp { f: d.mant + d.plus, e: d.exp }
    /*@ {
    let plus_input = `$_50`;
    close u64_own(t,plus_input.f);
    close i16_own(t,plus_input.e);
    close std::num::imp::diy_float::Fp_own(t,plus_input);
    } @*/,);
    //@ assert std::num::imp::diy_float::Fp_own(t,?normalized_plus);
    //@ open std::num::imp::diy_float::Fp_own(t,normalized_plus);
    //@ open u64_own(t,normalized_plus.f);
    //@ open i16_own(t,normalized_plus.e);
    let minus = crate::dependency_helpers::fp_normalize_to(Fp { f: d.mant - d.minus, e: d.exp }
    /*@ {
    let minus_input = `$_61`;
    close u64_own(t,minus_input.f);
    close i16_own(t,minus_input.e);
    close std::num::imp::diy_float::Fp_own(t,minus_input);
    } @*/, plus.e);
    //@ assert std::num::imp::diy_float::Fp_own(t,?normalized_minus);
    //@ open std::num::imp::diy_float::Fp_own(t,normalized_minus);
    //@ open u64_own(t,normalized_minus.f);
    //@ open i16_own(t,normalized_minus.e);
    let v = crate::dependency_helpers::fp_normalize_to(Fp { f: d.mant, e: d.exp }
    /*@ {
    let v_input = `$_73`;
    close u64_own(t,v_input.f);
    close i16_own(t,v_input.e);
    close std::num::imp::diy_float::Fp_own(t,v_input);
    } @*/, plus.e);
    //@ assert std::num::imp::diy_float::Fp_own(t,?normalized_v);
    //@ open std::num::imp::diy_float::Fp_own(t,normalized_v);
    //@ open u64_own(t,normalized_v.f);
    //@ open i16_own(t,normalized_v.e);
    //@ open decoded_read_pending('d,d,dloan_frac,true,decoded_value,decoded_fraction);
    //@ close [decoded_fraction]std::num::imp::flt2dec::decoder::Decoded_value(d,decoded_value)();
    //@ close_frac_borrow(decoded_fraction,std::num::imp::flt2dec::decoder::Decoded_value(d,decoded_value));
    //@ close decoded_read_pending('d,d,dloan_frac,false,decoded_value,decoded_fraction);
    //@ leak decoded_read_pending('d,d,dloan_frac,false,decoded_value,decoded_fraction);

    // find any `cached = 10^minusk` such that `ALPHA <= minusk + plus.e + 64 <= GAMMA`.
    // since `plus` is normalized, this means `2^(62 + ALPHA) <= plus * cached < 2^(64 + GAMMA)`;
    // given our choices of `ALPHA` and `GAMMA`, this puts `plus * cached` into `[4, 2^32)`.
    //
    // it is obviously desirable to maximize `GAMMA - ALPHA`,
    // so that we don't need many cached powers of 10, but there are some considerations:
    //
    // 1. we want to keep `floor(plus * cached)` within `u32` since it needs a costly division.
    //    (this is not really avoidable, remainder is required for accuracy estimation.)
    // 2. the remainder of `floor(plus * cached)` repeatedly gets multiplied by 10,
    //    and it should not overflow.
    //
    // the first gives `64 + GAMMA <= 32`, while the second gives `10 * 2^-ALPHA <= 2^64`;
    // -60 and -32 is the maximal range with this constraint, and V8 also uses them.
    let (minusk, cached) = cached_power(ALPHA - plus.e - 64, GAMMA - plus.e - 64);
    //@ assert <(i16,std::num::imp::diy_float::Fp)>.own(t,?cached_result);
    //@ open_tuple_2_own::<i16,std::num::imp::diy_float::Fp>(t,cached_result);
    //@ open i16_own(t,cached_result.0);
    //@ open std::num::imp::diy_float::Fp_own(t,cached_result.1);
    //@ open u64_own(t,cached_result.1.f);
    //@ open i16_own(t,cached_result.1.e);

    // scale fps. this gives the maximal error of 1 ulp (proved from Theorem 5.1).
    //@ close u64_own(t,normalized_plus.f);
    //@ close i16_own(t,normalized_plus.e);
    //@ close std::num::imp::diy_float::Fp_own(t,normalized_plus);
    //@ close u64_own(t,cached_result.1.f);
    //@ close i16_own(t,cached_result.1.e);
    //@ close std::num::imp::diy_float::Fp_own(t,cached_result.1);
    let plus = fp_mul(plus,cached);
    //@ assert std::num::imp::diy_float::Fp_own(t,?scaled_plus);
    //@ open std::num::imp::diy_float::Fp_own(t,scaled_plus);
    //@ open u64_own(t,scaled_plus.f);
    //@ open i16_own(t,scaled_plus.e);
    //@ close u64_own(t,normalized_minus.f);
    //@ close i16_own(t,normalized_minus.e);
    //@ close std::num::imp::diy_float::Fp_own(t,normalized_minus);
    //@ close u64_own(t,cached_result.1.f);
    //@ close i16_own(t,cached_result.1.e);
    //@ close std::num::imp::diy_float::Fp_own(t,cached_result.1);
    let minus = fp_mul(minus,cached);
    //@ assert std::num::imp::diy_float::Fp_own(t,?scaled_minus);
    //@ open std::num::imp::diy_float::Fp_own(t,scaled_minus);
    //@ open u64_own(t,scaled_minus.f);
    //@ open i16_own(t,scaled_minus.e);
    //@ close u64_own(t,normalized_v.f);
    //@ close i16_own(t,normalized_v.e);
    //@ close std::num::imp::diy_float::Fp_own(t,normalized_v);
    //@ close u64_own(t,cached_result.1.f);
    //@ close i16_own(t,cached_result.1.e);
    //@ close std::num::imp::diy_float::Fp_own(t,cached_result.1);
    let v = fp_mul(v,cached);
    //@ assert std::num::imp::diy_float::Fp_own(t,?scaled_v);
    //@ open std::num::imp::diy_float::Fp_own(t,scaled_v);
    //@ open u64_own(t,scaled_v.f);
    //@ open i16_own(t,scaled_v.e);
    debug_assert_eq!(plus.e, minus.e);
    debug_assert_eq!(plus.e, v.e);

    //         +- actual range of minus
    //   | <---|---------------------- unsafe region --------------------------> |
    //   |     |                                                                 |
    //   |  |<--->|  | <--------------- safe region ---------------> |           |
    //   |  |     |  |                                               |           |
    //   |1 ulp|1 ulp|                 |1 ulp|1 ulp|                 |1 ulp|1 ulp|
    //   |<--->|<--->|                 |<--->|<--->|                 |<--->|<--->|
    //   |-----|-----|-------...-------|-----|-----|-------...-------|-----|-----|
    //   |   minus   |                 |     v     |                 |   plus    |
    // minus1     minus0           v - 1 ulp   v + 1 ulp           plus0       plus1
    //
    // above `minus`, `v` and `plus` are *quantized* approximations (error < 1 ulp).
    // as we don't know the error is positive or negative, we use two approximations spaced equally
    // and have the maximal error of 2 ulps.
    //
    // the "unsafe region" is a liberal interval which we initially generate.
    // the "safe region" is a conservative interval which we only accept.
    // we start with the correct repr within the unsafe region, and try to find the closest repr
    // to `v` which is also within the safe region. if we can't, we give up.
    let plus1 = plus.f + 1;
    //  let plus0 = plus.f - 1; // only for explanation
    //  let minus0 = minus.f + 1; // only for explanation
    let minus1 = minus.f - 1;
    let e = -plus.e as usize; // shared exponent

    // divide `plus1` into integral and fractional parts.
    // integral parts are guaranteed to fit in u32, since cached power guarantees `plus < 2^32`
    // and normalized `plus.f` is always less than `2^64 - 2^4` due to the precision requirement.
    let plus1int = (plus1 >> e) as u32;
    let plus1frac = plus1 & ((1 << e) - 1);

    // calculate the largest `10^max_kappa` no more than `plus1` (thus `plus1 < 10^(max_kappa+1)`).
    // this is an upper bound of `kappa` below.
    let (max_kappa, max_ten_kappa) = max_pow10_no_more_than(plus1int);
    //@ assert <(u8,u32)>.own(t,?maxpow_result);
    //@ open_tuple_2_own::<u8,u32>(t,maxpow_result);
    //@ open u8_own(t,maxpow_result.0);
    //@ open u32_own(t,maxpow_result.1);

    //@ open digit_storage_phase(false);
    //@ let kstrong = open_full_borrow_strong('a,slice_full_borrow_content::<MaybeUninit<u8>>(t,buf),loan_frac);
    //@ open slice_full_borrow_content::<MaybeUninit<u8>>(t,buf)();
    //@ let p = buf as *MaybeUninit<u8>;
    //@ close digit_storage_phase(true);
    let mut i = 0;
    let exp = max_kappa as i16 - minusk + 1;

    // Theorem 6.2: if `k` is the greatest integer s.t. `0 <= y mod 10^k <= y - x`,
    //              then `V = floor(y / 10^k) * 10^k` is in `[x, y]` and one of the shortest
    //              representations (with the minimal number of significant digits) in that range.
    //
    // find the digit length `kappa` between `(minus1, plus1)` as per Theorem 6.2.
    // Theorem 6.2 can be adopted to exclude `x` by requiring `y mod 10^k < y - x` instead.
    // (e.g., `x` = 32000, `y` = 32777; `kappa` = 2 since `y mod 10^3 = 777 < y - x = 777`.)
    // the algorithm relies on the later verification phase to exclude `y`.
    let delta1 = plus1 - minus1;
    //  let delta1int = (delta1 >> e) as usize; // only for explanation
    let delta1frac = delta1 & ((1 << e) - 1);

    // render integral parts, while checking for the accuracy at each step.
    let mut ten_kappa = max_ten_kappa; // 10^kappa
    let mut remainder = plus1int; // digits yet to be rendered
    loop {
        /*@ inv thread_token(t) &*& [dloan_frac]lifetime_token('d) &*& [_]decoded_read_pending('d,d,dloan_frac,false,decoded_value,decoded_fraction) &*&
            lifetime_token(func_lft) &*& digit_storage_phase(true) &*& shortest_rounding_phase(t,buf,false,0,nil,nil) &*&
            close_full_borrow_token_strong(kstrong,slice_full_borrow_content::<MaybeUninit<u8>>(t,buf),loan_frac,'a) &*&
            lifetime_inclusion('a,kstrong) == true &*& slice_ptr_valid::<MaybeUninit<u8>>(p,buf.len()) == true &*& 0 < buf.len() &*&
            p[..buf.len()] |-> ?values &*& foreach(values,own::<MaybeUninit<u8>>(t)) &*&
            forall(take(i,values),initialized) == true &*& 0 <= i &*& i <= buf.len() &*& ten_kappa |-> ?ten_value; @*/
        // we always have at least one digit to render, as `plus1 >= 10^kappa`
        // invariants:
        // - `delta1int <= remainder < 10^(kappa+1)`
        // - `plus1int = d[0..n-1] * 10^(kappa+1) + remainder`
        //   (it follows that `remainder = plus1int % 10^(kappa+1)`)

        // divide `remainder` by `10^kappa`. both are scaled by `2^-e`.
        let q = remainder / ten_kappa;
        let r = remainder % ten_kappa;
        debug_assert!(q < 10);
        //@ assert p[..buf.len()] |-> ?before_write0;
        /*@ if i < buf.len() {
            array_split(p,i);
            open array(p+i,buf.len()-i,drop(i,before_write0));
        } @*/
        buf[i] = MaybeUninit::new/*@::<u8>@*/(b'0' + q as u8);
        //@ assert *(p+i) |-> ?written_digit0;
        //@ assert initialized(written_digit0) == true;
        //@ drop_n_plus_one(i,before_write0);
        //@ close array(p+i,buf.len()-i,cons(written_digit0,drop(i+1,before_write0)));
        //@ array_join(p);
        //@ initialized_mu_byte_owner(written_digit0,t);
        //@ replace_mu_byte_owners(before_write0,t,i,written_digit0);
        //@ initialized_next(before_write0,i,written_digit0);
        i += 1;

        let plus1rem = ((r as u64) << e) + plus1frac; // == (plus1 % 10^kappa) * 2^e
        if plus1rem < delta1 {
            // `plus1 % 10^kappa < delta1 = plus1 - minus1`; we've found the correct `kappa`.
            let ten_kappa = (ten_kappa as u64) << e; // scale 10^kappa back to the shared exponent
            //@ assert p[..buf.len()] |-> ?round_initial;
            return round_and_weed/*@::<'a>@*/(
                // SAFETY: we initialized that memory above.
                unsafe { <[MaybeUninit<u8>]>::assume_init_mut/*@::<u8,'a>@*/(buf.index_mut(..i)
            /*@ {
             array_split(p,i);
             foreach_split(round_initial,own::<MaybeUninit<u8>>(t),i);
             leak foreach(take(i,round_initial),own::<MaybeUninit<u8>>(t));
             initialized_to_bytes(p,i);
             byte_owners(map(mu_byte,take(i,round_initial)),t);
             std::mem::size_of_MaybeUninit::<u8>();
             align_of_u8();
             div_rem_nonneg_unique((p as *u8) as usize,1,(p as *u8) as usize,0);
             open shortest_rounding_phase(t,buf,false,0,nil,nil);
             close round_up_unwind_context(t,buf,i,take(i,round_initial),drop(i,round_initial));
             close shortest_rounding_phase(t,buf,true,i,take(i,round_initial),drop(i,round_initial));
            } @*/,) },
                exp,
                plus1rem,
                delta1,
                plus1 - v.f,
                ten_kappa,
                1,
            )
            /*@ {
            let rounded = `$_0`;
            open shortest_rounding_phase(t,buf,true,i,take(i,round_initial),drop(i,round_initial));
            open round_up_unwind_context(t,buf,i,take(i,round_initial),drop(i,round_initial));
            assert (p as *u8)[..i] |-> ?rounded_bytes;
            leak foreach(map(mu_byte,take(i,round_initial)),own::<u8>(t));
            bytes_to_initialized(p as *u8,i);
            canonical_mu_owners(rounded_bytes,t);
            array_join(p);
            foreach_append(map(MaybeUninit::new,rounded_bytes),drop(i,round_initial));
            take_append(i,map(MaybeUninit::new,rounded_bytes),drop(i,round_initial));
            open digit_storage_phase(true);
            match rounded {
                Option::None => {
                    close round_close_input::<'a>(t,buf,kstrong,loan_frac)();
                    produce_lem_ptr_chunk atomic_block(round_close_input::<'a>(t,buf,kstrong,loan_frac),round_close_output::<'a>(t,buf,loan_frac))() {
                        close_round_parent_m::<'a>(t,buf,kstrong,loan_frac);
                    } { perform_atomically(); }
                    open round_close_output::<'a>(t,buf,loan_frac)();
                }
                Option::Some(ret) => {
                    assert p[..buf.len()] |-> ?final_values;
                    array_split(p,i);
                    foreach_split(final_values,own::<MaybeUninit<u8>>(t),i);
                    close round_finish_input::<'a>(t,buf,i,kstrong,loan_frac,take(i,final_values),drop(i,final_values))();
                    produce_lem_ptr_chunk atomic_block(round_finish_input::<'a>(t,buf,i,kstrong,loan_frac,take(i,final_values),drop(i,final_values)),round_finish_output::<'a>(t,buf,i,loan_frac))() {
                        finish_round_prefix_m::<'a>(t,buf,i,kstrong,loan_frac,take(i,final_values),drop(i,final_values));
                    } { perform_atomically(); }
                    open round_finish_output::<'a>(t,buf,i,loan_frac)();
                    assert [?output_share_fraction]array_share::<u8>('a,t,p as *u8,i);
                    close [output_share_fraction]slice_share::<u8>()('a,t,ret.0);
                }
            }
            } @*/;
        }

        // break the loop when we have rendered all integral digits.
        // the exact number of digits is `max_kappa + 1` as `plus1 < 10^(max_kappa+1)`.
        if i > max_kappa as usize {
            debug_assert_eq!(ten_kappa, 1);
            break;
        }

        // restore invariants
        ten_kappa /= 10;
        remainder = r;
    }

    // render fractional parts, while checking for the accuracy at each step.
    // this time we rely on repeated multiplications, as division will lose the precision.
    let mut remainder = plus1frac;
    let mut threshold = delta1frac;
    let mut ulp = 1;
    loop {
        /*@ inv thread_token(t) &*& [dloan_frac]lifetime_token('d) &*& [_]decoded_read_pending('d,d,dloan_frac,false,decoded_value,decoded_fraction) &*&
            lifetime_token(func_lft) &*& digit_storage_phase(true) &*& shortest_rounding_phase(t,buf,false,0,nil,nil) &*&
            close_full_borrow_token_strong(kstrong,slice_full_borrow_content::<MaybeUninit<u8>>(t,buf),loan_frac,'a) &*&
            lifetime_inclusion('a,kstrong) == true &*& slice_ptr_valid::<MaybeUninit<u8>>(p,buf.len()) == true &*& 0 < buf.len() &*&
            p[..buf.len()] |-> ?fraction_values &*& foreach(fraction_values,own::<MaybeUninit<u8>>(t)) &*&
            forall(take(i,fraction_values),initialized) == true &*& 0 <= i &*& i <= buf.len(); @*/
        // the next digit should be significant as we've tested that before breaking out
        // invariants, where `m = max_kappa + 1` (# of digits in the integral part):
        // - `remainder < 2^e`
        // - `plus1frac * 10^(n-m) = d[m..n-1] * 2^e + remainder`

        remainder *= 10; // won't overflow, `2^e * 10 < 2^64`
        threshold *= 10;
        ulp *= 10;

        // divide `remainder` by `10^kappa`.
        // both are scaled by `2^e / 10^kappa`, so the latter is implicit here.
        let q = remainder >> e;
        let r = remainder & ((1 << e) - 1);
        debug_assert!(q < 10);
        //@ assert p[..buf.len()] |-> ?before_write1;
        /*@ if i < buf.len() {
            array_split(p,i);
            open array(p+i,buf.len()-i,drop(i,before_write1));
        } @*/
        buf[i] = MaybeUninit::new/*@::<u8>@*/(b'0' + q as u8);
        //@ assert *(p+i) |-> ?written_digit1;
        //@ assert initialized(written_digit1) == true;
        //@ drop_n_plus_one(i,before_write1);
        //@ close array(p+i,buf.len()-i,cons(written_digit1,drop(i+1,before_write1)));
        //@ array_join(p);
        //@ initialized_mu_byte_owner(written_digit1,t);
        //@ replace_mu_byte_owners(before_write1,t,i,written_digit1);
        //@ initialized_next(before_write1,i,written_digit1);
        i += 1;

        if r < threshold {
            let ten_kappa = 1 << e; // implicit divisor
            //@ assert p[..buf.len()] |-> ?round_initial;
            return round_and_weed/*@::<'a>@*/(
                // SAFETY: we initialized that memory above.
                unsafe { <[MaybeUninit<u8>]>::assume_init_mut/*@::<u8,'a>@*/(buf.index_mut(..i)
            /*@ {
             array_split(p,i);
             foreach_split(round_initial,own::<MaybeUninit<u8>>(t),i);
             leak foreach(take(i,round_initial),own::<MaybeUninit<u8>>(t));
             initialized_to_bytes(p,i);
             byte_owners(map(mu_byte,take(i,round_initial)),t);
             std::mem::size_of_MaybeUninit::<u8>();
             align_of_u8();
             div_rem_nonneg_unique((p as *u8) as usize,1,(p as *u8) as usize,0);
             open shortest_rounding_phase(t,buf,false,0,nil,nil);
             close round_up_unwind_context(t,buf,i,take(i,round_initial),drop(i,round_initial));
             close shortest_rounding_phase(t,buf,true,i,take(i,round_initial),drop(i,round_initial));
            } @*/,) },
                exp,
                r,
                threshold,
                (plus1 - v.f) * ulp,
                ten_kappa,
                ulp,
            )
            /*@ {
            let fraction_rounded = `$_0`;
            open shortest_rounding_phase(t,buf,true,i,take(i,round_initial),drop(i,round_initial));
            open round_up_unwind_context(t,buf,i,take(i,round_initial),drop(i,round_initial));
            assert (p as *u8)[..i] |-> ?rounded_bytes;
            leak foreach(map(mu_byte,take(i,round_initial)),own::<u8>(t));
            bytes_to_initialized(p as *u8,i);
            canonical_mu_owners(rounded_bytes,t);
            array_join(p);
            foreach_append(map(MaybeUninit::new,rounded_bytes),drop(i,round_initial));
            take_append(i,map(MaybeUninit::new,rounded_bytes),drop(i,round_initial));
            open digit_storage_phase(true);
            match fraction_rounded {
                Option::None => {
                    close round_close_input::<'a>(t,buf,kstrong,loan_frac)();
                    produce_lem_ptr_chunk atomic_block(round_close_input::<'a>(t,buf,kstrong,loan_frac),round_close_output::<'a>(t,buf,loan_frac))() {
                        close_round_parent_m::<'a>(t,buf,kstrong,loan_frac);
                    } { perform_atomically(); }
                    open round_close_output::<'a>(t,buf,loan_frac)();
                }
                Option::Some(ret) => {
                    assert p[..buf.len()] |-> ?final_values;
                    array_split(p,i);
                    foreach_split(final_values,own::<MaybeUninit<u8>>(t),i);
                    close round_finish_input::<'a>(t,buf,i,kstrong,loan_frac,take(i,final_values),drop(i,final_values))();
                    produce_lem_ptr_chunk atomic_block(round_finish_input::<'a>(t,buf,i,kstrong,loan_frac,take(i,final_values),drop(i,final_values)),round_finish_output::<'a>(t,buf,i,loan_frac))() {
                        finish_round_prefix_m::<'a>(t,buf,i,kstrong,loan_frac,take(i,final_values),drop(i,final_values));
                    } { perform_atomically(); }
                    open round_finish_output::<'a>(t,buf,i,loan_frac)();
                    assert [?output_share_fraction]array_share::<u8>('a,t,p as *u8,i);
                    close [output_share_fraction]slice_share::<u8>()('a,t,ret.0);
                }
            }
            } @*/;
        }

        // restore invariants
        remainder = r;
    }

    // we've generated all significant digits of `plus1`, but not sure if it's the optimal one.
    // for example, if `minus1` is 3.14153... and `plus1` is 3.14158..., there are 5 different
    // shortest representation from 3.14154 to 3.14158 but we only have the greatest one.
    // we have to successively decrease the last digit and check if this is the optimal repr.
    // there are at most 9 candidates (..1 to ..9), so this is fairly quick. ("rounding" phase)
    //
    // the function checks if this "optimal" repr is actually within the ulp ranges,
    // and also, it is possible that the "second-to-optimal" repr can actually be optimal
    // due to the rounding error. in either cases this returns `None`. ("weeding" phase)
    //
    // all arguments here are scaled by the common (but implicit) value `k`, so that:
    // - `remainder = (plus1 % 10^kappa) * k`
    // - `threshold = (plus1 - minus1) * k` (and also, `remainder < threshold`)
    // - `plus1v = (plus1 - v) * k` (and also, `threshold > plus1v` from prior invariants)
    // - `ten_kappa = 10^kappa * k`
    // - `ulp = 2^-e * k`
    // Native safe helper: body and ordinary safe-prototype adapter checked below.
    fn round_and_weed<'r>(
        buf: &'r mut [u8],
        exp: i16,
        remainder: u64,
        threshold: u64,
        plus1v: u64,
        ten_kappa: u64,
        ulp: u64,
    ) -> Option<(&'r [u8], i16)>
    /*@ req thread_token(?t) &*& slice_ptr_valid::<u8>(buf as *u8,buf.len()) == true &*& (buf as *u8)[..buf.len()] |-> ?before; @*/
    /*@ ens thread_token(t) &*& (buf as *u8)[..buf.len()] |-> ?after &*& match result {
        Option::None => true,
        Option::Some(ret) => ret.0 as *u8 == buf as *u8 &*& ret.0.len() == buf.len() &*& ret.1 == exp
    }; @*/
    /*@ on_unwind_ens thread_token(t) &*& (buf as *u8)[..buf.len()] |-> ?after; @*/
    /*@ unwind_cleanup {
        assert weed_empty_phase(?cleanup_empty_lft,?empty_active);
        open weed_empty_phase(cleanup_empty_lft,empty_active);
        if empty_active {
            end_lifetime(cleanup_empty_lft);
            borrow_end(cleanup_empty_lft,slice_full_borrow_content::<u8>(t,buf));
            leak full_borrow(cleanup_empty_lft,slice_full_borrow_content::<u8>(t,buf));
            open slice_full_borrow_content::<u8>(t,buf)();
            assert (buf as *u8)[..buf.len()] |-> ?cleanup_empty_bytes;
            leak foreach(cleanup_empty_bytes,own::<u8>(t));
        }
    } @*/
    /*@ safety_proof {
        assert [?input_fraction]lifetime_token('r);
        let parent_lft = open_full_borrow_strong('r,slice_full_borrow_content::<u8>(_t,buf),input_fraction);
        open slice_full_borrow_content::<u8>(_t,buf)();
        assert (buf as *u8)[..buf.len()] |-> ?old_bytes;
        leak foreach(old_bytes,own::<u8>(_t));
        let outcome = call();
        assert (buf as *u8)[..buf.len()] |-> ?new_bytes;
        byte_owners(new_bytes,_t);
        match outcome {
            returning(ret) => {
                match ret {
                    Option::None => {
                    close byte_parent_close_input::<'r>(_t,buf,parent_lft,input_fraction)();
                    produce_lem_ptr_chunk atomic_block(byte_parent_close_input::<'r>(_t,buf,parent_lft,input_fraction),byte_parent_close_output::<'r>(_t,buf,input_fraction))() {
                        close_byte_parent_m::<'r>(_t,buf,parent_lft,input_fraction);
                    } { perform_atomically(); }
                    open byte_parent_close_output::<'r>(_t,buf,input_fraction)();
                    leak full_borrow('r,slice_full_borrow_content::<u8>(_t,buf));
                    }
                    Option::Some(pair) => {
                        close byte_parent_close_input::<'r>(_t,buf,parent_lft,input_fraction)();
                        produce_lem_ptr_chunk atomic_block(byte_parent_close_input::<'r>(_t,buf,parent_lft,input_fraction),byte_parent_share_output::<'r>(_t,buf,input_fraction))() {
                            share_byte_parent_m::<'r>(_t,buf,parent_lft,input_fraction);
                        } { perform_atomically(); }
                        open byte_parent_share_output::<'r>(_t,buf,input_fraction)();
                        assert [?share_fraction]array_share::<u8>('r,_t,buf as *u8,buf.len());
                        close [share_fraction]slice_share::<u8>()('r,_t,pair.0);
                        close Shared_ref_own::<'r,[u8]>()(_t,pair.0);
                        close i16_own(_t,pair.1);
                        close_tuple_2_own::<&'r [u8],i16>(_t,pair);
                    }
                }
                close std::option::Option_own::<(&'r [u8],i16)>()(_t,ret);
            }
            unwinding => {
                    close byte_parent_close_input::<'r>(_t,buf,parent_lft,input_fraction)();
                    produce_lem_ptr_chunk atomic_block(byte_parent_close_input::<'r>(_t,buf,parent_lft,input_fraction),byte_parent_close_output::<'r>(_t,buf,input_fraction))() {
                        close_byte_parent_m::<'r>(_t,buf,parent_lft,input_fraction);
                    } { perform_atomically(); }
                    open byte_parent_close_output::<'r>(_t,buf,input_fraction)();
                    leak full_borrow('r,slice_full_borrow_content::<u8>(_t,buf));
            }
        }
    } @*/
    {
        //@ byte_owners(before,t);
        //@ close slice_full_borrow_content::<u8>(t,buf)();
        //@ let empty_lft = begin_lifetime();
        //@ borrow(empty_lft,slice_full_borrow_content::<u8>(t,buf));
        //@ close weed_empty_phase(empty_lft,true);
        {
            //@ let_lft 'empty = empty_lft;
            //@ close exists::<bool>(true);
            assert! { !buf.is_empty/*@::<u8,'empty>@*/() }
        }
        //@ open weed_empty_phase(empty_lft,true);
        //@ end_lifetime(empty_lft);
        //@ borrow_end(empty_lft,slice_full_borrow_content::<u8>(t,buf));
        //@ leak full_borrow(empty_lft,slice_full_borrow_content::<u8>(t,buf));
        //@ open slice_full_borrow_content::<u8>(t,buf)();
        //@ assert (buf as *u8)[..buf.len()] |-> ?after_empty;
        //@ close weed_empty_phase(empty_lft,false);

        // produce two approximations to `v` (actually `plus1 - v`) within 1.5 ulps.
        // the resulting representation should be the closest representation to both.
        //
        // here `plus1 - v` is used since calculations are done with respect to `plus1`
        // in order to avoid overflow/underflow (hence the seemingly swapped names).
        let plus1v_down = plus1v + ulp; // plus1 - (v - 1 ulp)
        let plus1v_up = plus1v - ulp; // plus1 - (v + 1 ulp)

        // decrease the last digit and stop at the closest representation to `v + 1 ulp`.
        let mut plus1w = remainder; // plus1w(n) = plus1 - w(n)
        {
            let last = buf.last_mut/*@::<u8,'r>@*/().unwrap/*@::<&'r mut u8>@*/();
            //@ leak foreach(after_empty,own::<u8>(t));
            //@ let bp = buf as *u8;
            //@ assert bp[..buf.len()] |-> ?initial_bytes;
            //@ array_split(bp,buf.len()-1);
            //@ open array(last,1,drop(buf.len()-1,initial_bytes));

            // we work with the approximated digits `w(n)`, which is initially equal to `plus1 -
            // plus1 % 10^kappa`. after running the loop body `n` times, `w(n) = plus1 -
            // plus1 % 10^kappa - n * 10^kappa`. we set `plus1w(n) = plus1 - w(n) =
            // plus1 % 10^kappa + n * 10^kappa` (thus `remainder = plus1w(0)`) to simplify checks.
            // note that `plus1w(n)` is always increasing.
            //
            // we have three conditions to terminate. any of them will make the loop unable to
            // proceed, but we then have at least one valid representation known to be closest to
            // `v + 1 ulp` anyway. we will denote them as TC1 through TC3 for brevity.
            //
            // TC1: `w(n) <= v + 1 ulp`, i.e., this is the last repr that can be the closest one.
            // this is equivalent to `plus1 - w(n) = plus1w(n) >= plus1 - (v + 1 ulp) = plus1v_up`.
            // combined with TC2 (which checks if `w(n+1)` is valid), this prevents the possible
            // overflow on the calculation of `plus1w(n)`.
            //
            // TC2: `w(n+1) < minus1`, i.e., the next repr definitely does not round to `v`.
            // this is equivalent to `plus1 - w(n) + 10^kappa = plus1w(n) + 10^kappa >
            // plus1 - minus1 = threshold`. the left hand side can overflow, but we know
            // `threshold > plus1v`, so if TC1 is false, `threshold - plus1w(n) >
            // threshold - (plus1v - 1 ulp) > 1 ulp` and we can safely test if
            // `threshold - plus1w(n) < 10^kappa` instead.
            //
            // TC3: `abs(w(n) - (v + 1 ulp)) <= abs(w(n+1) - (v + 1 ulp))`, i.e., the next repr is
            // no closer to `v + 1 ulp` than the current repr. given `z(n) = plus1v_up - plus1w(n)`,
            // this becomes `abs(z(n)) <= abs(z(n+1))`. again assuming that TC1 is false, we have
            // `z(n) > 0`. we have two cases to consider:
            //
            // - when `z(n+1) >= 0`: TC3 becomes `z(n) <= z(n+1)`. as `plus1w(n)` is increasing,
            //   `z(n)` should be decreasing and this is clearly false.
            // - when `z(n+1) < 0`:
            //   - TC3a: the precondition is `plus1v_up < plus1w(n) + 10^kappa`. assuming TC2 is
            //     false, `threshold >= plus1w(n) + 10^kappa` so it cannot overflow.
            //   - TC3b: TC3 becomes `z(n) <= -z(n+1)`, i.e., `plus1v_up - plus1w(n) >=
            //     plus1w(n+1) - plus1v_up = plus1w(n) + 10^kappa - plus1v_up`. the negated TC1
            //     gives `plus1v_up > plus1w(n)`, so it cannot overflow or underflow when
            //     combined with TC3a.
            //
            // consequently, we should stop when `TC1 || TC2 || (TC3a && TC3b)`. the following is
            // equal to its inverse, `!TC1 && !TC2 && (!TC3a || !TC3b)`.
            //@ assert [?return_fraction]std_tuple_2__0_::<&'r [u8],i16>(?return_slot,_);
            while plus1w < plus1v_up
                && threshold - plus1w >= ten_kappa
                && (plus1w + ten_kappa < plus1v_up
                    || plus1v_up - plus1w >= plus1w + ten_kappa - plus1v_up)
            {
            /*@ inv thread_token(t) &*& lifetime_token(func_lft) &*& *last |-> ?last_byte &*& weed_empty_phase(empty_lft,false) &*&
                bp[..buf.len()-1] |-> take(buf.len()-1,initial_bytes) &*&
                last == bp + (buf.len()-1) &*& 0 < buf.len() &*&
                [return_fraction]struct_std_tuple_2__padding::<&'r [u8],i16>(return_slot) &*&
                [return_fraction]std_tuple_2__0_::<&'r [u8],i16>(return_slot,_) &*&
                [return_fraction]std_tuple_2__1_::<&'r [u8],i16>(return_slot,_); @*/
                *last -= 1;
                debug_assert!(*last > b'0'); // the shortest repr cannot end with `0`
                plus1w += ten_kappa;
            }
            //@ assert *last |-> ?final_byte;
            //@ open array((last as *u8)+1,0,_);
            //@ close array((last as *u8)+1,0,nil);
            //@ close array(last,1,cons(final_byte,nil));
            //@ array_join(bp);
        }

        //@ open weed_empty_phase(empty_lft,false);
        // check if this representation is also the closest representation to `v - 1 ulp`.
        //
        // this is simply same to the terminating conditions for `v + 1 ulp`, with all `plus1v_up`
        // replaced by `plus1v_down` instead. overflow analysis equally holds.
        if plus1w < plus1v_down
            && threshold - plus1w >= ten_kappa
            && (plus1w + ten_kappa < plus1v_down
                || plus1v_down - plus1w >= plus1w + ten_kappa - plus1v_down)
        {
            return None;
        }

        // now we have the closest representation to `v` between `plus1` and `minus1`.
        // this is too liberal, though, so we reject any `w(n)` not between `plus0` and `minus0`,
        // i.e., `plus1 - plus1w(n) <= minus0` or `plus1 - plus1w(n) >= plus0`. we utilize the facts
        // that `threshold = plus1 - minus1` and `plus1 - plus0 = minus0 - minus1 = 2 ulp`.
        if 2 * ulp <= plus1w && plus1w <= threshold - 4 * ulp { Some((buf, exp)) } else { None }
    }

}


pub fn format_shortest<'a,'d>(
    d: &'d Decoded,
    buf: &'a mut [MaybeUninit<u8>],
 ) -> (/*digits*/ &'a [u8], /*exp*/ i16)
/*@ unwind_cleanup {
    assert [?pending_fraction]decoded_read_pending('d,d,(_q_d/2),?active,?decoded_value,?decoded_fraction);
    open [pending_fraction]decoded_read_pending('d,d,(_q_d/2),active,decoded_value,decoded_fraction);
    if active {
        close [decoded_fraction]std::num::imp::flt2dec::decoder::Decoded_value(d,decoded_value)();
        close_frac_borrow(decoded_fraction,std::num::imp::flt2dec::decoder::Decoded_value(d,decoded_value));
        merge_fractions lifetime_token('d);
    }
    leak full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(_t,buf));
} @*/
{
    use flt2dec::strategy::dragon::format_shortest as fallback;
    // SAFETY: The borrow checker is not smart enough to let us use `buf`
    // in the second branch, so we launder the lifetime here. But we only re-use
    // `buf` if `format_shortest_opt` returned `None` so this is okay.
    //@ open [_]std::num::imp::flt2dec::decoder::Decoded_share('d,_t,d);
    //@ assert [_]exists::<Decoded>(?wrapper_decoded_value);
    //@ close decoded_read_pending('d,d,(_q_d/2),false,wrapper_decoded_value,0);
    match format_shortest_opt/*@::<'a,'d>@*/(d, unsafe { &mut *(buf as *mut _) }) {
        Some(ret) => {
            //@ open decoded_read_pending('d,d,(_q_d/2),false,wrapper_decoded_value,0);
            //@ close Shared_ref_own::<'a,[u8]>()(_t,ret.0);
            //@ close i16_own(_t,ret.1);
            //@ close_tuple_2_own::<&'a [u8],i16>(_t,ret);
            ret
        },
        None => {
            //@ open decoded_read_pending('d,d,(_q_d/2),false,wrapper_decoded_value,0);
            //@ let wrapper_decoded_fraction = open_frac_borrow('d,std::num::imp::flt2dec::decoder::Decoded_value(d,wrapper_decoded_value),(_q_d/2));
            //@ open [wrapper_decoded_fraction]std::num::imp::flt2dec::decoder::Decoded_value(d,wrapper_decoded_value)();
            //@ close decoded_read_pending('d,d,(_q_d/2),true,wrapper_decoded_value,wrapper_decoded_fraction);
            fallback/*@::<'a,'d>@*/(d, buf)
            /*@ {
            open decoded_read_pending('d,d,(_q_d/2),true,wrapper_decoded_value,wrapper_decoded_fraction);
            close [wrapper_decoded_fraction]std::num::imp::flt2dec::decoder::Decoded_value(d,wrapper_decoded_value)();
            close_frac_borrow(wrapper_decoded_fraction,std::num::imp::flt2dec::decoder::Decoded_value(d,wrapper_decoded_value));
            merge_fractions lifetime_token('d);
            } @*/
        },
    }
}

mod dragon_exact_body {
use core::cmp::Ordering;
use core::mem::MaybeUninit;
use core::num::imp::bignum::{Big,Digit};
use core::num::imp::flt2dec::Decoded;
use crate::dependency_round_up::round_up;
use crate::dependency_helpers::estimate_scaling_factor;
use crate::dependency_mul_pow10::mul_pow10;
//@ use std::mem::MaybeUninit;
//@ use std::num::imp::flt2dec::decoder::Decoded;
/*@
pred_ctor de_static_init_input<T>(p: *T)() = [_]ref_initialized(p);
pred_ctor de_static_init_output<T>(p: *T)() =
    [_]ref_initialized(p) &*& [_]frac_borrow('static,ref_initialized_(p)) &*& [_]lifetime_token('static);

lem de_static_init_loan_m<T>(p: *T)
    req atomic_mask(MaskTop) &*& de_static_init_input::<T>(p)();
    ens atomic_mask(MaskTop) &*& de_static_init_output::<T>(p)();
{
    open de_static_init_input::<T>(p)();
    assert [?f]ref_initialized(p);
    close [f/2]ref_initialized_::<T>(p)();
    close scaledp(f/2,ref_initialized_(p))();
    borrow_m('static,scaledp(f/2,ref_initialized_(p)));
    full_borrow_into_frac_m('static,scaledp(f/2,ref_initialized_(p)));
    frac_borrow_implies_scaled('static,f/2,ref_initialized_(p));
    leak borrow_end_token('static,scaledp(f/2,ref_initialized_(p)));
    leak [f/2]ref_initialized(p);
    produce_lifetime_token_static();
    close de_static_init_output::<T>(p)();
}
@*/


/*@
lem de_u64_array_owners(xs: list<u64>, t: thread_id_t)
 req true;
 ens foreach(xs,own::<u64>(t));
{
 match xs { nil => { close foreach(xs,own::<u64>(t)); } cons(h,tail) => { de_u64_array_owners(tail,t); close u64_own(t,h); close own::<u64>(t)(h); close foreach(xs,own::<u64>(t)); } }
}
lem de_big_plain_owner(t: thread_id_t,v: std::num::imp::bignum::Big64x20)
 req true;
 ens std::num::imp::bignum::Big64x20_own(t,v);
{
 de_u64_array_owners(Array_elems(v.base),t);
 close Array_own::<u64,20>()(t,v.base);
 close usize_own(t,v.size); close std::num::imp::bignum::Big64x20_own(t,v);
}
@*/

/*@
pred de_static_u64_cell(p: *u64,v: u64;) = *p |-> v;
lem de_static_u64_array_fraction(t: thread_id_t,p: *u64,n: usize) -> real
 nonghost_callers_only
 req [_]array_share::<u64>('static,t,p,n) &*& 1 <= n &*& n <= 16;
 ens [result]p[..n] |-> ?values &*& 0 < result;
{
 open [_]array_share::<u64>('static,t,p,n);
 open [_]u64_share('static,t,p);
 produce_lifetime_token_static();
 assert [?q]lifetime_token('static);
 let f=open_frac_borrow('static,u64_full_borrow_content(t,p),q);
 open [f]u64_full_borrow_content(t,p)();
 assert [f](*p |-> ?v);
 points_to_limits::<u64>(p);
 leak close_frac_borrow_token(f,u64_full_borrow_content(t,p),q,'static);
 if n == 1 {
  close [f]array::<u64>(p+1,0,nil);
  close [f]array::<u64>(p,n,cons(v,nil));
  return f;
 } else {
  let ft=de_static_u64_array_fraction(t,p+1,n-1);
  assert [ft](p+1)[..n-1] |-> ?tail;
  if f < ft {
   close [f]array::<u64>(p,n,cons(v,tail));
   leak [ft-f]array::<u64>(p+1,n-1,tail);
   return f;
  } else {
   if ft < f {
    close [ft]array::<u64>(p,n,cons(v,tail));
    leak [f-ft](*p |-> v);
   } else {
    assert f == ft;
    close [ft]array::<u64>(p,n,cons(v,tail));
   }
   return ft;
  }
 }
}
@*/

/*@
pred de_div_tuple_frame<'b>(f: real,p: *(&'b mut std::num::imp::bignum::Big64x20,u64)) =
 [f]struct_std_tuple_2__padding::<&'b mut std::num::imp::bignum::Big64x20,u64>(p) &*&
 [f]std_tuple_2__0_::<&'b mut std::num::imp::bignum::Big64x20,u64>(p,_) &*&
 [f]std_tuple_2__1_::<&'b mut std::num::imp::bignum::Big64x20,u64>(p,_);
@*/

static POW10: [Digit; 10] =
    [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000];

fn div_2pow10<'a>(x: &'a mut Big, mut n: usize) -> &'a mut Big
/*@ req thread_token(?_t) &*& (*x).size |-> ?size &*& (&(*x).base as *u64)[..20] |-> ?digits &*& std::num::imp::bignum::struct_Big64x20_padding(x); @*/
/*@ ens thread_token(_t) &*& (*x).size |-> ?size2 &*& (&(*x).base as *u64)[..20] |-> ?digits2 &*& std::num::imp::bignum::struct_Big64x20_padding(x) &*& result == x; @*/
/*@ on_unwind_ens thread_token(_t) &*& (*x).size |-> ?size2 &*& (&(*x).base as *u64)[..20] |-> ?digits2 &*& std::num::imp::bignum::struct_Big64x20_padding(x); @*/
/*@ safety_proof {
 open_full_borrow(_q_a,'a,std::num::imp::bignum::Big64x20_full_borrow_content(_t,x));
 open_full_borrow_content::<std::num::imp::bignum::Big64x20>(_t,x);
 leak std::num::imp::bignum::Big64x20_own(_t,?v);
 open_points_to(x);
 let outcome=call();
 close_points_to(x);
 assert *x |-> ?v2;
 de_big_plain_owner(_t,v2);
 close_full_borrow_content::<std::num::imp::bignum::Big64x20>(_t,x);
 close_full_borrow(std::num::imp::bignum::Big64x20_full_borrow_content(_t,x));
 match outcome { returning(ret) => { } unwinding => { leak full_borrow('a,std::num::imp::bignum::Big64x20_full_borrow_content(_t,x)); } }
} @*/

{
    use crate::*;
    let largest = ({ let table_0 = &POW10;
        //@ close de_static_init_input::<[u64;10]>(table_0)();
        /*@
        produce_lem_ptr_chunk atomic_block(de_static_init_input::<[u64;10]>(table_0),de_static_init_output::<[u64;10]>(table_0))() {
            de_static_init_loan_m::<[u64;10]>(table_0);
        } { perform_atomically(); }
        @*/
        //@ open de_static_init_output::<[u64;10]>(table_0)();
        table_0 }).len() - 1;
    //@ leak Shared_ref_own::<'static,[u64;10]>()(_t,?leftover_table);
    //@ assert lifetime_token(?func_k);
    //@ assert [?tuple_f1]std_tuple_2__0_::<&'a mut std::num::imp::bignum::Big64x20,u64>(?tuple_slot1,_);
    //@ close de_div_tuple_frame::<'a>(tuple_f1,tuple_slot1);
    //@ assert [?tuple_f2]std_tuple_2__0_::<&'a mut std::num::imp::bignum::Big64x20,u64>(?tuple_slot2,_);
    //@ close de_div_tuple_frame::<'a>(tuple_f2,tuple_slot2);
    //@ open de_div_tuple_frame::<'a>(tuple_f1,tuple_slot1);
    //@ open de_div_tuple_frame::<'a>(tuple_f2,tuple_slot2);
    while n > largest {
    /*@ inv thread_token(_t) &*& (*x).size |-> ?loop_size &*& (&(*x).base as *u64)[..20] |-> ?loop_digits &*& std::num::imp::bignum::struct_Big64x20_padding(x) &*& largest == 9 &*& tuple_slot1 == &`$_28` &*& tuple_slot2 == &`$_39` &*& lifetime_token(func_k) &*& [tuple_f1]struct_std_tuple_2__padding::<&'a mut std::num::imp::bignum::Big64x20,u64>(tuple_slot1) &*& [tuple_f1]std_tuple_2__0_::<&'a mut std::num::imp::bignum::Big64x20,u64>(tuple_slot1,_) &*& [tuple_f1]std_tuple_2__1_::<&'a mut std::num::imp::bignum::Big64x20,u64>(tuple_slot1,_) &*& [tuple_f2]struct_std_tuple_2__padding::<&'a mut std::num::imp::bignum::Big64x20,u64>(tuple_slot2) &*& [tuple_f2]std_tuple_2__0_::<&'a mut std::num::imp::bignum::Big64x20,u64>(tuple_slot2,_) &*& [tuple_f2]std_tuple_2__1_::<&'a mut std::num::imp::bignum::Big64x20,u64>(tuple_slot2,_); @*/
        x.div_rem_small(POW10[{largest /*@ {
let table_1 = `$_31`;
close de_static_init_input::<[u64;10]>(table_1)();
        
        produce_lem_ptr_chunk atomic_block(de_static_init_input::<[u64;10]>(table_1),de_static_init_output::<[u64;10]>(table_1))() {
            de_static_init_loan_m::<[u64;10]>(table_1);
        } { perform_atomically(); }
        
open de_static_init_output::<[u64;10]>(table_1)();
open Shared_ref_own::<'static,[u64;10]>()(_t,table_1);
open [_]static_u64_array10_share('static,_t,table_1);
let static_fraction_1=de_static_u64_array_fraction(_t,table_1 as *u64,10);
leak [static_fraction_1](table_1 as *u64)[..10] |-> ?static_values_1;
        } @*/ }]);
        n -= largest;
    }
    x.div_rem_small(POW10[{n /*@ {
let table_2 = `$_43`;
close de_static_init_input::<[u64;10]>(table_2)();
        
        produce_lem_ptr_chunk atomic_block(de_static_init_input::<[u64;10]>(table_2),de_static_init_output::<[u64;10]>(table_2))() {
            de_static_init_loan_m::<[u64;10]>(table_2);
        } { perform_atomically(); }
        
open de_static_init_output::<[u64;10]>(table_2)();
open Shared_ref_own::<'static,[u64;10]>()(_t,table_2);
open [_]static_u64_array10_share('static,_t,table_2);
let static_fraction_2=de_static_u64_array_fraction(_t,table_2 as *u64,10);
leak [static_fraction_2](table_2 as *u64)[..10] |-> ?static_values_2;
        } @*/ }] << 1);
    x
}

/*@
pred de_dragon_big_pending(slot: usize,p: *std::num::imp::bignum::Big64x20,q: *std::num::imp::bignum::Big64x20) =
 if p == 0 { true } else { [1/2](*p |-> ?v) &*& ref_readonly_end_token(q,p,1/2) &*& [1/2]std::num::imp::bignum::struct_Big64x20_padding(q) };

lem de_dragon_begin_big_read(slot:usize,p: *std::num::imp::bignum::Big64x20) -> *std::num::imp::bignum::Big64x20
 req de_dragon_big_pending(slot,0,0) &*& (*p).size |-> ?size &*& (&(*p).base as *u64)[..20] |-> ?digits &*& std::num::imp::bignum::struct_Big64x20_padding(p);
 ens p != 0 &*& de_dragon_big_pending(slot,p,result) &*& ref_precreated_token(p,result) &*& ref_initialized(result) &*& [1/2]((*result).size |-> size) &*& [1/2](&(*result).base as *u64)[..20] |-> digits;
{
 open de_dragon_big_pending(slot,0,0);
 close_points_to(p);
 points_to_limits::<std::num::imp::bignum::Big64x20>(p);
 let q=precreate_ref::<std::num::imp::bignum::Big64x20>(p);
 init_ref_readonly::<std::num::imp::bignum::Big64x20>(q,1/2);
 open_points_to(q);
 close de_dragon_big_pending(slot,p,q);
 return q;
}
lem de_dragon_end_big_read(slot:usize,p: *std::num::imp::bignum::Big64x20,q: *std::num::imp::bignum::Big64x20)
 req de_dragon_big_pending(slot,p,q) &*& p != 0 &*& ref_initialized(q) &*& [1/2]((*q).size |-> ?size) &*& [1/2](&(*q).base as *u64)[..20] |-> ?digits;
 ens de_dragon_big_pending(slot,0,0) &*& (*p).size |-> size &*& (&(*p).base as *u64)[..20] |-> digits &*& std::num::imp::bignum::struct_Big64x20_padding(p);
{
 open de_dragon_big_pending(slot,p,q);
 close_points_to(q,1/2);
 end_ref_readonly::<std::num::imp::bignum::Big64x20>(q);
 merge_fractions points_to::<std::num::imp::bignum::Big64x20>(p,_);
 open_points_to(p);
 close de_dragon_big_pending(slot,0,0);
}
@*/

/*@
fix de_initialized(v: MaybeUninit<u8>) -> bool { v.inner() != none }
fix de_option_byte(v: option<u8>) -> u8 {
    match v { none => 0, some(b) => b }
}
fix de_mu_byte(v: MaybeUninit<u8>) -> u8 { de_option_byte(v.inner()) }

lem de_initialized_to_bytes(p: *MaybeUninit<u8>, n: usize)
    req p[..n] |-> ?vs &*& forall(vs, de_initialized) == true;
    ens (p as *u8)[..n] |-> map(de_mu_byte, vs);
{
    open array(p, n, vs);
    if n > 0 {
        std::mem::open_MaybeUninit(p);
        assert head(vs).inner() == some(?v);
        de_initialized_to_bytes(p + 1, n - 1);
    }
    close array(p as *u8, n, map(de_mu_byte, vs));
}

pred_ctor de_exact_half_byte(p: *u8, value: u8)(;) = [1/2](*p |-> value);

pred de_exact_value_share(k: lifetime_t, p: *u8, n: usize, vs: list<u8>) =
    n == length(vs) &*& if n == 0 { vs == nil } else {
        vs == cons(head(vs), tail(vs)) &*&
        [_]frac_borrow(k, de_exact_half_byte(p, head(vs))) &*&
        [_]de_exact_value_share(k, p + 1, n - 1, tail(vs))
    };

pred de_exact_byte_recovery(k: lifetime_t, t: thread_id_t, p: *u8, n: usize, vs: list<u8>) =
    0 <= n &*& pointer_within_limits(p) == true &*& n == length(vs) &*&
    if n == 0 { vs == nil } else {
        vs == cons(head(vs), tail(vs)) &*&
        borrow_end_token(k, scaledp(1/2, u8_full_borrow_content(t, p))) &*&
        borrow_end_token(k, de_exact_half_byte(p, head(vs))) &*&
        de_exact_byte_recovery(k, t, p + 1, n - 1, tail(vs))
    };

lem de_borrow_exact_bytes_m(k: lifetime_t, t: thread_id_t, p: *u8, n: usize)
    req p[..n] |-> ?vs &*& atomic_mask(MaskTop);
    ens atomic_mask(MaskTop) &*& [_]array_share::<u8>(k, t, p, n) &*&
        [_]de_exact_value_share(k, p, n, vs) &*& de_exact_byte_recovery(k, t, p, n, vs);
{
    open array(p, n, vs);
    if n > 0 {
        de_borrow_exact_bytes_m(k, t, p + 1, n - 1);
        close [1/2]u8_full_borrow_content(t, p)();
        close scaledp(1/2, u8_full_borrow_content(t, p))();
        borrow_m(k, scaledp(1/2, u8_full_borrow_content(t, p)));
        full_borrow_into_frac_m(k, scaledp(1/2, u8_full_borrow_content(t, p)));
        frac_borrow_implies_scaled(k, 1/2, u8_full_borrow_content(t, p));
        close u8_share(k, t, p);
        leak u8_share(k, t, p);
        close de_exact_half_byte(p, head(vs))();
        borrow_m(k, de_exact_half_byte(p, head(vs)));
        full_borrow_into_frac_m(k, de_exact_half_byte(p, head(vs)));
    }
    close array_share::<u8>(k, t, p, n);
    leak array_share::<u8>(k, t, p, n);
    close de_exact_value_share(k, p, n, vs);
    leak de_exact_value_share(k, p, n, vs);
    close de_exact_byte_recovery(k, t, p, n, vs);
}

lem de_recover_exact_bytes_m(k: lifetime_t, t: thread_id_t, p: *u8, n: usize)
    req de_exact_byte_recovery(k, t, p, n, ?vs) &*& atomic_mask(MaskTop) &*& [_]lifetime_dead_token(k);
    ens atomic_mask(MaskTop) &*& p[..n] |-> vs;
{
    open de_exact_byte_recovery(k, t, p, n, vs);
    if n > 0 {
        borrow_end_m(k, scaledp(1/2, u8_full_borrow_content(t, p)));
        open scaledp(1/2, u8_full_borrow_content(t, p))();
        open [1/2]u8_full_borrow_content(t, p)();
        borrow_end_m(k, de_exact_half_byte(p, head(vs)));
        open de_exact_half_byte(p, head(vs))();
        merge_fractions points_to::<u8>(p, _);
        assert *p |-> head(vs);
        de_recover_exact_bytes_m(k, t, p + 1, n - 1);
    }
    close array(p, n, vs);
}

lem de_bytes_to_initialized(p: *u8, n: usize)
    req p[..n] |-> ?bytes;
    ens (p as *MaybeUninit<u8>)[..n] |-> map(MaybeUninit::new, bytes) &*&
        forall(map(MaybeUninit::new, bytes), de_initialized) == true;
{
    open array(p, n, bytes);
    if n > 0 {
        std::mem::close_MaybeUninit(p as *MaybeUninit<u8>);
        de_bytes_to_initialized(p + 1, n - 1);
    }
    close array(p as *MaybeUninit<u8>, n, map(MaybeUninit::new, bytes));
}

lem de_recover_exact_initialized_m(k: lifetime_t, t: thread_id_t, p: *u8, n: usize)
    req de_exact_byte_recovery(k, t, p, n, ?bytes) &*& atomic_mask(MaskTop) &*& [_]lifetime_dead_token(k);
    ens atomic_mask(MaskTop) &*& (p as *MaybeUninit<u8>)[..n] |-> map(MaybeUninit::new, bytes) &*&
        forall(map(MaybeUninit::new, bytes), de_initialized) == true;
{
    de_recover_exact_bytes_m(k, t, p, n);
    de_bytes_to_initialized(p, n);
}

pred_ctor de_owned_bytes(p: *u8, n: usize, bytes: list<u8>)() = p[..n] |-> bytes;
pred_ctor de_shared_bytes(k: lifetime_t, t: thread_id_t, p: *u8, n: usize, bytes: list<u8>)() =
    [_]array_share::<u8>(k, t, p, n) &*& [_]de_exact_value_share(k, p, n, bytes) &*&
    de_exact_byte_recovery(k, t, p, n, bytes);

lem de_canonical_mu_owners(bytes: list<u8>, t: thread_id_t)
 req true;
 ens foreach(map(MaybeUninit::new,bytes),own::<MaybeUninit<u8>>(t));
{
 match bytes {
  nil => { close foreach(nil,own::<MaybeUninit<u8>>(t)); }
  cons(b,tail) => {
   de_canonical_mu_owners(tail,t);
   close u8_own(t,b);
   close std::mem::MaybeUninit_own::<u8>()(t,MaybeUninit::new(b));
   close own::<MaybeUninit<u8>>(t)(MaybeUninit::new(b));
   close foreach(map(MaybeUninit::new,bytes),own::<MaybeUninit<u8>>(t));
  }
 }
}
lem de_byte_owners(bytes: list<u8>, t: thread_id_t)
    req true;
    ens foreach(bytes, own::<u8>(t));
{
    match bytes {
        nil => { close foreach(nil, own::<u8>(t)); }
        cons(b, tail) => {
            de_byte_owners(tail, t);
            close u8_own(t, b);
            close own::<u8>(t)(b);
            close foreach(bytes, own::<u8>(t));
        }
    }
}
lem de_initialized_next(xs: list<MaybeUninit<u8>>, i: usize, v: MaybeUninit<u8>)
 req 0 <= i &*& i < length(xs) &*& forall(take(i,xs),de_initialized) == true &*& de_initialized(v) == true;
 ens forall(take(i+1,append(take(i,xs),cons(v,drop(i+1,xs)))),de_initialized) == true;
{
 take_append(i+1,take(i,xs),cons(v,drop(i+1,xs)));
 forall_append(take(i,xs),cons(v,nil),de_initialized);
}
lem de_replace_mu_owners(values: list<MaybeUninit<u8>>,t: thread_id_t,index: usize,value: MaybeUninit<u8>)
 req foreach(values,own::<MaybeUninit<u8>>(t)) &*& own::<MaybeUninit<u8>>(t)(value) &*& 0 <= index &*& index < length(values);
 ens foreach(append(take(index,values),cons(value,drop(index+1,values))),own::<MaybeUninit<u8>>(t));
{
 foreach_split(values,own::<MaybeUninit<u8>>(t),index);
 drop_n_plus_one(index,values);
 open foreach(drop(index,values),own::<MaybeUninit<u8>>(t));
 leak own::<MaybeUninit<u8>>(t)(head(drop(index,values)));
 close foreach(cons(value,drop(index+1,values)),own::<MaybeUninit<u8>>(t));
 foreach_append(take(index,values),cons(value,drop(index+1,values)));
}

pred_ctor de_fixed_byte_array(p: *u8, n: usize, bytes: list<u8>)() = p[..n] |-> bytes;

lem de_share_fixed_array_m(bytes: list<u8>, k: lifetime_t, t: thread_id_t, p: *u8, n: usize)
    req atomic_mask(MaskTop) &*& n == length(bytes) &*&
        full_borrow(k, de_fixed_byte_array(p, n, bytes));
    ens atomic_mask(MaskTop) &*& [_]array_share::<u8>(k, t, p, n) &*&
        [_]de_exact_value_share(k, p, n, bytes);
{
    match bytes {
        nil => { leak full_borrow(k, de_fixed_byte_array(p, n, bytes));
    close array_share::<u8>(k, t, p, n);
    leak array_share::<u8>(k, t, p, n);
    close de_exact_value_share(k, p, n, bytes);
    leak de_exact_value_share(k, p, n, bytes);
        }
        cons(b, tail) => {
            {
            produce_lem_ptr_chunk implies(de_fixed_byte_array(p, n, bytes),
                sep(de_exact_half_byte(p, b), sep(scaledp(1/2, u8_full_borrow_content(t, p)), de_fixed_byte_array(p + 1, n - 1, tail))))() {
                open de_fixed_byte_array(p, n, bytes)();
                open array(p, n, bytes);
                close de_exact_half_byte(p, b)();
                close [1/2]u8_full_borrow_content(t, p)();
                close scaledp(1/2, u8_full_borrow_content(t, p))();
                close de_fixed_byte_array(p + 1, n - 1, tail)();
                close sep(scaledp(1/2, u8_full_borrow_content(t, p)), de_fixed_byte_array(p + 1, n - 1, tail))();
                close sep(de_exact_half_byte(p, b), sep(scaledp(1/2, u8_full_borrow_content(t, p)), de_fixed_byte_array(p + 1, n - 1, tail)))();
            } {
                produce_lem_ptr_chunk implies(
                    sep(de_exact_half_byte(p, b), sep(scaledp(1/2, u8_full_borrow_content(t, p)), de_fixed_byte_array(p + 1, n - 1, tail))),
                    de_fixed_byte_array(p, n, bytes))() {
                    open sep(de_exact_half_byte(p, b), sep(scaledp(1/2, u8_full_borrow_content(t, p)), de_fixed_byte_array(p + 1, n - 1, tail)))();
                    open sep(scaledp(1/2, u8_full_borrow_content(t, p)), de_fixed_byte_array(p + 1, n - 1, tail))();
                    open de_exact_half_byte(p, b)();
                    open scaledp(1/2, u8_full_borrow_content(t, p))();
                    open [1/2]u8_full_borrow_content(t, p)();
                    merge_fractions points_to::<u8>(p, _);
                    points_to_limits(p);
                    open de_fixed_byte_array(p + 1, n - 1, tail)();
                    close array(p, n, bytes);
                    close de_fixed_byte_array(p, n, bytes)();
                } {
                    full_borrow_implies(k, de_fixed_byte_array(p, n, bytes),
                        sep(de_exact_half_byte(p, b), sep(scaledp(1/2, u8_full_borrow_content(t, p)), de_fixed_byte_array(p + 1, n - 1, tail))));
                }
            }
            }
            full_borrow_split_m(k, de_exact_half_byte(p, b), sep(scaledp(1/2, u8_full_borrow_content(t, p)), de_fixed_byte_array(p + 1, n - 1, tail)));
            full_borrow_split_m(k, scaledp(1/2, u8_full_borrow_content(t, p)), de_fixed_byte_array(p + 1, n - 1, tail));
            full_borrow_into_frac_m(k, de_exact_half_byte(p, b));
            full_borrow_into_frac_m(k, scaledp(1/2, u8_full_borrow_content(t, p)));
            frac_borrow_implies_scaled(k, 1/2, u8_full_borrow_content(t, p));
            close u8_share(k, t, p);
            leak u8_share(k, t, p);
            de_share_fixed_array_m(tail, k, t, p + 1, n - 1);
    close array_share::<u8>(k, t, p, n);
    leak array_share::<u8>(k, t, p, n);
    close de_exact_value_share(k, p, n, bytes);
    leak de_exact_value_share(k, p, n, bytes);
        }
    }
}

lem de_exact_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, p: *u8, n: usize, bytes: list<u8>)
    req [_]array_share::<u8>(k, t, p, n) &*& [_]de_exact_value_share(k, p, n, bytes) &*&
        lifetime_inclusion(k1, k) == true;
    ens [_]array_share::<u8>(k1, t, p, n) &*& [_]de_exact_value_share(k1, p, n, bytes);
{
    open array_share::<u8>(k, t, p, n);
    open de_exact_value_share(k, p, n, bytes);
    if n > 0 {
        open u8_share(k, t, p);
        frac_borrow_mono(k, k1, u8_full_borrow_content(t, p));
        close u8_share(k1, t, p);
        leak u8_share(k1, t, p);
        frac_borrow_mono(k, k1, de_exact_half_byte(p, head(bytes)));
        de_exact_share_mono(k, k1, t, p + 1, n - 1, tail(bytes));
    }
    close array_share::<u8>(k1, t, p, n);
    leak array_share::<u8>(k1, t, p, n);
    close de_exact_value_share(k1, p, n, bytes);
    leak de_exact_value_share(k1, p, n, bytes);
}

pred de_round_empty() = true;
pred_ctor de_round_restore_context(t: thread_id_t, s: *[MaybeUninit<u8>], n: usize, suffix: list<MaybeUninit<u8>>)() =
    slice_ptr_valid::<MaybeUninit<u8>>(s as *MaybeUninit<u8>,s.len()) == true &*& n <= s.len() &*&
    (s as *MaybeUninit<u8>)[n..s.len()] |-> suffix &*& foreach(suffix,own::<MaybeUninit<u8>>(t));
pred_ctor de_round_finish_input<'a>(t: thread_id_t, s: *[MaybeUninit<u8>], n: usize, kstrong: lifetime_t, q: real,
    prefix: list<MaybeUninit<u8>>, suffix: list<MaybeUninit<u8>>)() =
    close_full_borrow_token_strong(kstrong,slice_full_borrow_content::<MaybeUninit<u8>>(t,s),q,'a) &*& lifetime_inclusion('a,kstrong) == true &*&
    n <= s.len() &*& slice_ptr_valid::<MaybeUninit<u8>>(s as *MaybeUninit<u8>,s.len()) == true &*&
    (s as *MaybeUninit<u8>)[..n] |-> prefix &*& foreach(prefix,own::<MaybeUninit<u8>>(t)) &*& forall(prefix,de_initialized) == true &*&
    (s as *MaybeUninit<u8>)[n..s.len()] |-> suffix &*& foreach(suffix,own::<MaybeUninit<u8>>(t));
pred_ctor de_round_finish_output<'a>(t: thread_id_t, s: *[MaybeUninit<u8>], n: usize, q: real)() =
    [q]lifetime_token('a) &*& slice_ptr_valid::<u8>(s as *u8,n) == true &*& [_]array_share::<u8>('a,t,s as *u8,n);
lem de_finish_round_prefix_m<'a>(t: thread_id_t, s: *[MaybeUninit<u8>], n: usize,
    kstrong: lifetime_t, q: real, prefix: list<MaybeUninit<u8>>, suffix: list<MaybeUninit<u8>>)
    req atomic_mask(MaskTop) &*& de_round_finish_input::<'a>(t,s,n,kstrong,q,prefix,suffix)();
    ens atomic_mask(MaskTop) &*& de_round_finish_output::<'a>(t,s,n,q)();
{
    open de_round_finish_input::<'a>(t,s,n,kstrong,q,prefix,suffix)();
    let p = s as *MaybeUninit<u8>;
    leak foreach(prefix,own::<MaybeUninit<u8>>(t));
    de_initialized_to_bytes(p,n);
    let bytes = map(de_mu_byte,prefix);
    let bp = p as *u8;
    std::mem::size_of_MaybeUninit::<u8>();
    align_of_u8();
    div_rem_nonneg_unique(bp as usize,1,bp as usize,0);
    assert slice_ptr_valid::<u8>(bp,n) == true;
    close de_fixed_byte_array(bp,n,bytes)();
    {
    produce_lem_ptr_chunk full_borrow_convert_strong(de_round_restore_context(t,s,n,suffix),
        de_fixed_byte_array(bp,n,bytes),kstrong,slice_full_borrow_content::<MaybeUninit<u8>>(t,s))() {
        open de_round_restore_context(t,s,n,suffix)();
        open de_fixed_byte_array(bp,n,bytes)();
        de_bytes_to_initialized(bp,n);
        de_canonical_mu_owners(bytes,t);
        if n == 0 { open array(p,0,_); open foreach(map(MaybeUninit::new,bytes),own::<MaybeUninit<u8>>(t)); }
        if n == s.len() { open array(p+n,0,_); open foreach(suffix,own::<MaybeUninit<u8>>(t)); }
        if 0 < n && n < s.len() { array_join(p); foreach_append(map(MaybeUninit::new,bytes),suffix); }
        if s.len() == 0 { close array::<MaybeUninit<u8>>(p,0,nil); close foreach(nil,own::<MaybeUninit<u8>>(t)); }
        close slice_full_borrow_content::<MaybeUninit<u8>>(t,s)();
    } {
        close de_round_restore_context(t,s,n,suffix)();
        close_full_borrow_strong_m(kstrong,slice_full_borrow_content::<MaybeUninit<u8>>(t,s),de_fixed_byte_array(bp,n,bytes));
    }
    }
    de_share_fixed_array_m(bytes,kstrong,t,bp,n);
    de_exact_share_mono(kstrong,'a,t,bp,n,bytes);
    close de_round_finish_output::<'a>(t,s,n,q)();
}
pred_ctor de_round_close_input<'a>(t: thread_id_t,s: *[MaybeUninit<u8>],kstrong: lifetime_t,q: real)() =
    close_full_borrow_token_strong(kstrong,slice_full_borrow_content::<MaybeUninit<u8>>(t,s),q,'a) &*&
    lifetime_inclusion('a,kstrong) == true &*& slice_ptr_valid::<MaybeUninit<u8>>(s as *MaybeUninit<u8>,s.len()) == true &*&
    (s as *MaybeUninit<u8>)[..s.len()] |-> ?vs &*& foreach(vs,own::<MaybeUninit<u8>>(t));
pred_ctor de_round_close_output<'a>(t: thread_id_t,s: *[MaybeUninit<u8>],q: real)() =
    [q]lifetime_token('a) &*& full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(t,s));
lem de_close_round_parent_m<'a>(t: thread_id_t,s: *[MaybeUninit<u8>],kstrong: lifetime_t,q: real)
    req atomic_mask(MaskTop) &*& de_round_close_input::<'a>(t,s,kstrong,q)();
    ens atomic_mask(MaskTop) &*& de_round_close_output::<'a>(t,s,q)();
{
    open de_round_close_input::<'a>(t,s,kstrong,q)();
    close slice_full_borrow_content::<MaybeUninit<u8>>(t,s)();
    {
    produce_lem_ptr_chunk full_borrow_convert_strong(de_round_empty,slice_full_borrow_content::<MaybeUninit<u8>>(t,s),kstrong,
        slice_full_borrow_content::<MaybeUninit<u8>>(t,s))() {
        open de_round_empty();
    } {
        close de_round_empty();
        close_full_borrow_strong_m(kstrong,slice_full_borrow_content::<MaybeUninit<u8>>(t,s),slice_full_borrow_content::<MaybeUninit<u8>>(t,s));
    }
    }
    full_borrow_mono(kstrong,'a,slice_full_borrow_content::<MaybeUninit<u8>>(t,s));
    close de_round_close_output::<'a>(t,s,q)();
}
@*/
/*@
pred de_dragon_buffer_pending<'a>(t:thread_id_t,s:*[MaybeUninit<u8>],q:real,stage:usize,k:lifetime_t,n:usize) =
 if stage == 0 { full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(t,s)) }
 else { close_full_borrow_token_strong(k,slice_full_borrow_content::<MaybeUninit<u8>>(t,s),q,'a) &*& lifetime_inclusion('a,k) == true &*& slice_ptr_valid::<MaybeUninit<u8>>(s as *MaybeUninit<u8>,s.len()) == true &*&
 if stage == 1 { true } else { stage == 2 &*& n <= s.len() &*& (s as *MaybeUninit<u8>)[n..s.len()] |-> ?suffix &*& foreach(suffix,own::<MaybeUninit<u8>>(t)) } };
lem de_dragon_recover_round<'a>(t:thread_id_t,s:*[MaybeUninit<u8>],q:real,k:lifetime_t,n:usize)
 req de_dragon_buffer_pending::<'a>(t,s,q,2,k,n) &*& (s as *u8)[..n] |-> ?bytes;
 ens de_dragon_buffer_pending::<'a>(t,s,q,1,k,0) &*& (s as *MaybeUninit<u8>)[..s.len()] |-> ?vs &*& foreach(vs,own::<MaybeUninit<u8>>(t)) &*& forall(take(n,vs),de_initialized) == true;
{
 open de_dragon_buffer_pending::<'a>(t,s,q,2,k,n);
 let p=s as *MaybeUninit<u8>;
 assert p[n..s.len()] |-> ?suffix;
 de_bytes_to_initialized(s as *u8,n);
 de_canonical_mu_owners(bytes,t);
 if n == 0 { open array(p,0,_); open foreach(map(MaybeUninit::new,bytes),own::<MaybeUninit<u8>>(t)); }
 if n == s.len() { open array(p+n,0,_); open foreach(suffix,own::<MaybeUninit<u8>>(t)); }
 if 0 < n && n < s.len() { array_join(p); foreach_append(map(MaybeUninit::new,bytes),suffix); take_append(n,map(MaybeUninit::new,bytes),suffix); }
 if s.len() == 0 { close array::<MaybeUninit<u8>>(p,0,nil); close foreach(nil,own::<MaybeUninit<u8>>(t)); }
 close de_dragon_buffer_pending::<'a>(t,s,q,1,k,0);
}
@*/
/*@
lem de_initialized_at(xs:list<MaybeUninit<u8>>,index:usize)
 req 0 <= index &*& index < length(xs) &*& forall(xs,de_initialized) == true;
 ens de_initialized(nth(index,xs)) == true;
{
 match xs { nil => {} cons(head,tail) => { if index != 0 { de_initialized_at(tail,index-1); } } }
}
@*/
/*@
lem de_dragon_join_zero_regions(t:thread_id_t,p:*MaybeUninit<u8>,total:usize,index:usize,n:usize)
 req 0 <= index &*& index < n &*& n <= total &*&
     p[..index] |-> ?prefix &*& foreach(prefix,own::<MaybeUninit<u8>>(t)) &*& forall(prefix,de_initialized) == true &*&
     (p+index)[..n-index] |-> ?middle &*& foreach(middle,own::<MaybeUninit<u8>>(t)) &*& forall(middle,de_initialized) == true &*&
     (p+n)[..total-n] |-> ?suffix &*& foreach(suffix,own::<MaybeUninit<u8>>(t));
 ens p[..total] |-> append(prefix,append(middle,suffix)) &*& foreach(append(prefix,append(middle,suffix)),own::<MaybeUninit<u8>>(t)) &*&
     forall(take(n,append(prefix,append(middle,suffix))),de_initialized) == true;
{
 forall_append(prefix,middle,de_initialized);
 if n == total { open array(p+n,0,_); open foreach(suffix,own::<MaybeUninit<u8>>(t)); }
 else { array_join(p+index); foreach_append(middle,suffix); }
 if index == 0 { open array(p,0,_); open foreach(prefix,own::<MaybeUninit<u8>>(t)); }
 else { array_join(p); foreach_append(prefix,append(middle,suffix)); }
 take_append(n,prefix,append(middle,suffix));
 take_append(n-index,middle,suffix);
}
@*/

/*@
lem de_dragon_finish_byte_write(t:thread_id_t,p:*MaybeUninit<u8>,n:usize,index:usize,old:list<MaybeUninit<u8>>,value:u8)
 req 0 <= index &*& index < n &*& n == length(old) &*&
     p[..index] |-> take(index,old) &*& *(p+index) |-> MaybeUninit::new(value) &*&
     (p+index+1)[..n-index-1] |-> drop(index+1,old) &*& foreach(old,own::<MaybeUninit<u8>>(t)) &*&
     forall(take(index,old),de_initialized) == true;
 ens p[..n] |-> append(take(index,old),cons(MaybeUninit::new(value),drop(index+1,old))) &*&
     foreach(append(take(index,old),cons(MaybeUninit::new(value),drop(index+1,old))),own::<MaybeUninit<u8>>(t)) &*&
     forall(take(index+1,append(take(index,old),cons(MaybeUninit::new(value),drop(index+1,old)))),de_initialized) == true;
{
 close array(p+index,n-index,cons(MaybeUninit::new(value),drop(index+1,old)));
 if index == 0 { open array(p,0,_); } else { array_join(p); }
 close u8_own(t,value);
 close std::mem::MaybeUninit_own::<u8>()(t,MaybeUninit::new(value));
 close own::<MaybeUninit<u8>>(t)(MaybeUninit::new(value));
 de_replace_mu_owners(old,t,index,MaybeUninit::new(value));
 de_initialized_next(old,index,MaybeUninit::new(value));
}
@*/

/*@
pred de_exact_ret_slot<'a>(p: *(&'a [u8],i16)) =
 struct_std_tuple_2__padding::<&'a [u8],i16>(p) &*&
 std_tuple_2__0_::<&'a [u8],i16>(p,_) &*&
 std_tuple_2__1_::<&'a [u8],i16>(p,_);
pred de_exact_option_slot(p: *std::option::Option<u64>) = [1/2](*p |-> ?value);
pred de_exact_range_to_slot(p: *std::ops::RangeTo<usize>) = std::ops::RangeTo_end_::<usize>(p,_);
pred de_exact_range_slot(p: *std::ops::Range<usize>) =
 std::ops::Range_start_::<usize>(p,_) &*& std::ops::Range_end_::<usize>(p,_) &*& std::ops::struct_Range_padding::<usize>(p);
@*/

pub fn format_exact<'a,'d>(
    d: &'d Decoded,
    buf: &'a mut [MaybeUninit<u8>],
    limit: i16,
 ) -> (/*digits*/ &'a [u8], /*exp*/ i16)
/*@
req thread_token(?_t) &*& _t == currentThread &*& [?q_a]lifetime_token('a) &*&
    [?f_d](*d |-> ?dv) &*& full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(_t,buf)); @*/
/*@ ens thread_token(_t) &*& [q_a]lifetime_token('a) &*& [f_d](*d |-> dv) &*& <(&'a [u8],i16)>.own(_t,result); @*/
/*@ on_unwind_ens thread_token(_t) &*& [q_a]lifetime_token('a) &*& [f_d](*d |-> dv) &*& full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(_t,buf)); @*/
/*@ unwind_cleanup {
 assert de_dragon_big_pending(0,?read_p0,?read_q0);
 if read_p0 != 0 { de_dragon_end_big_read(0,read_p0,read_q0); }
 open de_dragon_big_pending(0,0,0);
 assert de_dragon_big_pending(1,?read_p1,?read_q1);
 if read_p1 != 0 { de_dragon_end_big_read(1,read_p1,read_q1); }
 open de_dragon_big_pending(1,0,0);
 assert de_dragon_buffer_pending::<'a>(_t,buf,q_a,?cleanup_stage,?cleanup_k,?cleanup_n);
 if cleanup_stage == 2 { de_dragon_recover_round::<'a>(_t,buf,q_a,cleanup_k,cleanup_n); }
 if cleanup_stage == 0 { open de_dragon_buffer_pending::<'a>(_t,buf,q_a,0,cleanup_k,cleanup_n); } else {
  open de_dragon_buffer_pending::<'a>(_t,buf,q_a,1,cleanup_k,0);
  close de_round_close_input::<'a>(_t,buf,cleanup_k,q_a)();
  produce_lem_ptr_chunk atomic_block(de_round_close_input::<'a>(_t,buf,cleanup_k,q_a),de_round_close_output::<'a>(_t,buf,q_a))() {
   de_close_round_parent_m::<'a>(_t,buf,cleanup_k,q_a);
  } { perform_atomically(); }
  open de_round_close_output::<'a>(_t,buf,q_a)();
 }
} @*/
/*@ safety_proof {
 open [_]std::num::imp::flt2dec::decoder::Decoded_share('d,_t,d);
 assert [_]exists::<Decoded>(?decoded_value);
 let decoded_fraction=open_frac_borrow('d,std::num::imp::flt2dec::decoder::Decoded_value(d,decoded_value),_q_d);
 open [decoded_fraction]std::num::imp::flt2dec::decoder::Decoded_value(d,decoded_value)();
 let outcome=call();
 close [decoded_fraction]std::num::imp::flt2dec::decoder::Decoded_value(d,decoded_value)();
 close_frac_borrow(decoded_fraction,std::num::imp::flt2dec::decoder::Decoded_value(d,decoded_value));
 match outcome { returning(ret) => {} unwinding => { leak full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(_t,buf)); } }
}
@*/
{
    //@ close de_dragon_buffer_pending::<'a>(_t,buf,q_a,0,'a,0);
    //@ close de_dragon_big_pending(0,0,0);
    //@ close de_dragon_big_pending(1,0,0);
    assert!(d.mant > 0);
    assert!(d.minus > 0);
    assert!(d.plus > 0);
    assert!(d.mant.checked_add(d.plus).is_some());
    assert!(d.mant.checked_sub(d.minus).is_some());

    // estimate `k_0` from original inputs satisfying `10^(k_0-1) < v <= 10^(k_0+1)`.
    let mut k = estimate_scaling_factor(d.mant, d.exp);

    // `v = mant / scale`.
    let mut mant = Big::from_u64(d.mant);
    let mut scale = Big::from_small(1);
    if d.exp < 0 {
        scale.mul_pow2(-d.exp as usize);
    } else {
        mant.mul_pow2(d.exp as usize);
    }

    // divide `mant` by `10^k`. now `scale / 10 < mant <= scale * 10`.
    if k >= 0 {
        mul_pow10(&mut scale, k as usize);
    } else {
        mul_pow10(&mut mant, -k as usize);
    }

    // fixup when `mant + plus >= scale`, where `plus / scale = 10^-buf.len() / 2`.
    // in order to keep the fixed-size bignum, we actually use `mant + floor(plus) >= scale`.
    // we are not actually modifying `scale`, since we can skip the initial multiplication instead.
    // again with the shortest algorithm, `d[0]` can be zero but will be eventually rounded up.
    if {
        let mut working = {
            //@ let read_scale=de_dragon_begin_big_read(0,&scale);
            let cloned=scale.clone();
            //@ de_dragon_end_big_read(0,&scale,read_scale);
            cloned
        };
        let computed = div_2pow10(&mut working, buf.len()).add({
            //@ let read_mant=de_dragon_begin_big_read(0,&mant);
            &mant
        });
        //@ assert de_dragon_big_pending(0,?read_mant_p,?read_mant_q);
        //@ de_dragon_end_big_read(0,read_mant_p,read_mant_q);
        //@ let read_computed=de_dragon_begin_big_read(0,computed);
        //@ let read_scale_cmp=de_dragon_begin_big_read(1,&scale);
        let comparison = *computed >= scale;
        //@ de_dragon_end_big_read(0,computed,read_computed);
        //@ de_dragon_end_big_read(1,&scale,read_scale_cmp);
        comparison
    } {
        // equivalent to scaling `scale` by 10
        k += 1;
    } else {
        mant.mul_small(10);
    }

    // if we are working with the last-digit limitation, we need to shorten the buffer
    // before the actual rendering in order to avoid double rounding.
    // note that we have to enlarge the buffer again when rounding up happens!
    let mut len = if k < limit {
        // oops, we cannot even produce *one* digit.
        // this is possible when, say, we've got something like 9.5 and it's being rounded to 10.
        // we return an empty buffer, with an exception of the later rounding-up case
        // which occurs when `k == limit` and has to produce exactly one digit.
        0
    } else if ((k as i32 - limit as i32) as usize) < buf.len() {
        (k - limit) as usize
    } else {
        buf.len()
    };

    //@ open de_dragon_buffer_pending::<'a>(_t,buf,q_a,0,'a,0);
    //@ let kstrong=open_full_borrow_strong('a,slice_full_borrow_content::<MaybeUninit<u8>>(_t,buf),q_a);
    //@ open slice_full_borrow_content::<MaybeUninit<u8>>(_t,buf)();
    //@ let p=buf as *MaybeUninit<u8>;
    //@ close de_dragon_buffer_pending::<'a>(_t,buf,q_a,1,kstrong,0);
    //@ close_points_to(d,f_d);
    //@ assert std_tuple_2__0_::<&'a [u8],i16>(?entry_ret_ptr,_);
    //@ close de_exact_ret_slot::<'a>(entry_ret_ptr);
    //@ assert [1/2]points_to::<std::option::Option<u64>>(?entry_opt0_ptr,?entry_opt0_value);
    //@ close de_exact_option_slot(entry_opt0_ptr);
    //@ assert [1/2]points_to::<std::option::Option<u64>>(?entry_opt1_ptr,?entry_opt1_value);
    //@ close de_exact_option_slot(entry_opt1_ptr);
    //@ assert std::ops::RangeTo_end_::<usize>(?entry_prefix0_ptr,_);
    //@ close de_exact_range_to_slot(entry_prefix0_ptr);
    //@ assert std::ops::RangeTo_end_::<usize>(?entry_prefix1_ptr,_);
    //@ close de_exact_range_to_slot(entry_prefix1_ptr);
    //@ assert std::ops::RangeTo_end_::<usize>(?entry_prefix2_ptr,_);
    //@ close de_exact_range_to_slot(entry_prefix2_ptr);
    //@ close de_exact_range_slot(&index_iter);
    //@ assert std::ops::Range_start_::<usize>(?entry_range0_ptr,_);
    //@ close de_exact_range_slot(entry_range0_ptr);
    //@ assert std::ops::Range_start_::<usize>(?entry_range1_ptr,_);
    //@ close de_exact_range_slot(entry_range1_ptr);
    {
    /*@ inv thread_token(_t) &*& lifetime_token(func_lft) &*& [f_d](*d |-> dv) &*&
        de_dragon_big_pending(0,0,0) &*& de_dragon_big_pending(1,0,0) &*&
        de_dragon_buffer_pending::<'a>(_t,buf,q_a,1,?join_kstrong,0) &*& slice_ptr_valid::<MaybeUninit<u8>>(buf as *MaybeUninit<u8>,buf.len()) == true &*&
        0 <= len &*& len <= usize::MAX &*& i16::MIN <= k &*& k <= i16::MAX &*&
        (buf as *MaybeUninit<u8>)[..buf.len()] |-> ?entry_values &*& foreach(entry_values,own::<MaybeUninit<u8>>(_t)) &*&
        de_exact_ret_slot::<'a>(&`$_0`) &*& de_exact_option_slot(&`$_22`) &*& de_exact_option_slot(&`$_29`) &*&
        de_exact_range_to_slot(&`$_440`) &*& de_exact_range_to_slot(&`$_387`) &*& de_exact_range_to_slot(&`$_235`) &*&
        de_exact_range_slot(&index_iter) &*& de_exact_range_slot(&`$_189`) &*& de_exact_range_slot(&`$_166`) &*&
        points_to_::<std::slice::IterMut<'a,MaybeUninit<u8>>>(&zero_iter,_) &*& [1/2]points_to_::<std::cmp::Ordering>(&order,_) &*&
        mant.size |-> ?entry_mant_size &*& (&mant.base as *u64)[..20] |-> ?entry_mant_digits &*& std::num::imp::bignum::struct_Big64x20_padding(&mant) &*&
        scale.size |-> ?entry_scale_size &*& (&scale.base as *u64)[..20] |-> ?entry_scale_digits &*& std::num::imp::bignum::struct_Big64x20_padding(&scale) &*&
        std::num::imp::bignum::Big64x20_size_(&scale2,_) &*& array_::<u64>(&scale2.base as *u64,20,_) &*& std::num::imp::bignum::struct_Big64x20_padding(&scale2) &*&
        std::num::imp::bignum::Big64x20_size_(&scale4,_) &*& array_::<u64>(&scale4.base as *u64,20,_) &*& std::num::imp::bignum::struct_Big64x20_padding(&scale4) &*&
        std::num::imp::bignum::Big64x20_size_(&scale8,_) &*& array_::<u64>(&scale8.base as *u64,20,_) &*& std::num::imp::bignum::struct_Big64x20_padding(&scale8) &*&
        [1/2]cloned.size |-> ?entry_cloned_size &*& [1/2](&cloned.base as *u64)[..20] |-> ?entry_cloned_digits &*& [1/2]std::num::imp::bignum::struct_Big64x20_padding(&cloned) &*&
        working.size |-> ?entry_working_size &*& (&working.base as *u64)[..20] |-> ?entry_working_digits &*& std::num::imp::bignum::struct_Big64x20_padding(&working); @*/
    //@ let join_p=buf as *MaybeUninit<u8>;
    //@ open de_exact_ret_slot::<'a>(&`$_0`);
    //@ open de_exact_option_slot(&`$_22`);
    //@ open de_exact_option_slot(&`$_29`);
    //@ open de_exact_range_to_slot(&`$_440`);
    //@ open de_exact_range_to_slot(&`$_387`);
    //@ open de_exact_range_to_slot(&`$_235`);
    //@ open de_exact_range_slot(&index_iter);
    //@ open de_exact_range_slot(&`$_189`);
    //@ open de_exact_range_slot(&`$_166`);
    if len > 0 {
        // cache `(2, 4, 8) * scale` for digit generation.
        // (this can be expensive, so do not calculate them when the buffer is empty.)
        //@ let read_scale_cache2=de_dragon_begin_big_read(0,&scale);
        let mut scale2 = scale.clone();
        //@ de_dragon_end_big_read(0,&scale,read_scale_cache2);
        scale2.mul_pow2(1);
        //@ let read_scale_cache4=de_dragon_begin_big_read(0,&scale);
        let mut scale4 = scale.clone();
        //@ de_dragon_end_big_read(0,&scale,read_scale_cache4);
        scale4.mul_pow2(2);
        //@ let read_scale_cache8=de_dragon_begin_big_read(0,&scale);
        let mut scale8 = scale.clone();
        //@ de_dragon_end_big_read(0,&scale,read_scale_cache8);
        scale8.mul_pow2(3);

        let mut index_iter=(0..len).into_iter();
        loop {
        /*@ inv thread_token(_t) &*& lifetime_token(func_lft) &*&
            de_dragon_big_pending(0,0,0) &*& de_dragon_big_pending(1,0,0) &*&
            de_dragon_buffer_pending::<'a>(_t,buf,q_a,1,join_kstrong,0) &*& slice_ptr_valid::<MaybeUninit<u8>>(buf as *MaybeUninit<u8>,buf.len()) == true &*&
            index_iter.start |-> ?loop_index &*& index_iter.end |-> len &*& std::ops::struct_Range_padding::<usize>(&index_iter) &*&
            i16::MIN <= k &*& k <= i16::MAX &*& 0 <= len &*& len <= usize::MAX &*& 0 <= loop_index &*& loop_index <= len &*& loop_index <= buf.len() &*&
            join_p[..buf.len()] |-> ?loop_values &*& foreach(loop_values,own::<MaybeUninit<u8>>(_t)) &*&
            forall(take(loop_index,loop_values),de_initialized) == true &*&
            mant.size |-> ?mant_size &*& (&mant.base as *u64)[..20] |-> ?mant_digits &*& std::num::imp::bignum::struct_Big64x20_padding(&mant) &*&
            scale.size |-> ?scale_size &*& (&scale.base as *u64)[..20] |-> ?scale_digits &*& std::num::imp::bignum::struct_Big64x20_padding(&scale) &*&
            scale2.size |-> ?scale2_size &*& (&scale2.base as *u64)[..20] |-> ?scale2_digits &*& std::num::imp::bignum::struct_Big64x20_padding(&scale2) &*&
            scale4.size |-> ?scale4_size &*& (&scale4.base as *u64)[..20] |-> ?scale4_digits &*& std::num::imp::bignum::struct_Big64x20_padding(&scale4) &*&
            scale8.size |-> ?scale8_size &*& (&scale8.base as *u64)[..20] |-> ?scale8_digits &*& std::num::imp::bignum::struct_Big64x20_padding(&scale8); @*/
            len = len;
            k = k;
            let i=match { let index_ref=&mut index_iter; core::iter::Iterator::next(&mut *index_ref) } { Some(value)=>value, None=>break };

            if {
                //@ let read_mant_zero=de_dragon_begin_big_read(0,&mant);
                let zero=mant.is_zero();
                /*@ { de_dragon_end_big_read(0,&mant,read_mant_zero); assert mant.size |-> ?checked_zero_size; assert (&mant.base as *u64)[..20] |-> ?checked_zero_digits; assert checked_zero_size <= 20; assert zero == forall(take(checked_zero_size,checked_zero_digits), (eq)(0)); } @*/
                zero
            } {
                // following digits are all zeroes, we stop here
                // do *not* try to perform rounding! rather, fill remaining digits.
                let zeros=&mut buf[i..len];
                //@ assert join_p[..buf.len()] |-> ?zeros_before;
                //@ array_split(join_p,i);
                //@ array_split(join_p+i,len-i);
                //@ foreach_split(zeros_before,own::<MaybeUninit<u8>>(_t),i);
                //@ foreach_split(drop(i,zeros_before),own::<MaybeUninit<u8>>(_t),len-i);
                //@ std::mem::size_of_MaybeUninit::<u8>();
                //@ std::mem::align_of_MaybeUninit::<u8>();
                //@ align_of_u8();
                //@ div_rem_nonneg_unique((join_p+i) as usize,1,(join_p+i) as usize,0);
                //@ assert slice_ptr_valid::<MaybeUninit<u8>>(zeros as *MaybeUninit<u8>,zeros.len()) == true;
                {
                let mut zero_iter=core::iter::IntoIterator::into_iter/*@::<'a>@*/(zeros);
                loop {
                    /*@ inv thread_token(_t) &*& lifetime_token(func_lft) &*& zero_iter |-> ?zero_state &*&
                        std::slice::dragon_iter_cursor::<'a>(zero_state,join_p+i,len-i,?filled) &*&
                        0 <= filled &*& filled <= len-i &*&
                        (join_p+i)[..len-i] |-> ?zero_values &*& foreach(zero_values,own::<MaybeUninit<u8>>(_t)) &*&
                        forall(take(filled,zero_values),de_initialized) == true; @*/
                    let zero_cell=match { let zero_ref=&mut zero_iter; core::iter::Iterator::next/*@::<'a,'a>@*/(&mut *zero_ref) } { Some(value)=>value, None=>break };
                    //@ array_split(join_p+i,filled);
                    //@ open array(join_p+i+filled,len-i-filled,drop(filled,zero_values));
                    *zero_cell = MaybeUninit::new/*@::<u8>@*/(b'0');
                    //@ drop_n_plus_one(filled,zero_values);
                    //@ de_dragon_finish_byte_write(_t,join_p+i,len-i,filled,zero_values,48);
                }
                //@ leak std::slice::dragon_iter_cursor::<'a>(_,_,_,_);
                //@ de_dragon_join_zero_regions(_t,join_p,buf.len(),i,len);
                // SAFETY: we initialized that memory above.
                //@ open de_dragon_buffer_pending::<'a>(_t,buf,q_a,1,join_kstrong,0);
                //@ assert join_p[..buf.len()] |-> ?early_values;
                //@ array_split(join_p,len);
                //@ foreach_split(early_values,own::<MaybeUninit<u8>>(_t),len);
                //@ close de_round_finish_input::<'a>(_t,buf,len,join_kstrong,q_a,take(len,early_values),drop(len,early_values))();
                /*@
                produce_lem_ptr_chunk atomic_block(de_round_finish_input::<'a>(_t,buf,len,join_kstrong,q_a,take(len,early_values),drop(len,early_values)),de_round_finish_output::<'a>(_t,buf,len,q_a))() {
                 de_finish_round_prefix_m::<'a>(_t,buf,len,join_kstrong,q_a,take(len,early_values),drop(len,early_values));
                } { perform_atomically(); }
                @*/
                //@ open de_round_finish_output::<'a>(_t,buf,len,q_a)();
                //@ open de_dragon_big_pending(0,0,0);
                //@ open de_dragon_big_pending(1,0,0);
                let early_digits=unsafe { buf[..len].assume_init_ref/*@::<u8,'a>@*/() };
                //@ close Shared_ref_own::<'a,[u8]>()(_t,early_digits);
                //@ close i16_own(_t,k);
                //@ close_tuple_2_own::<&'a [u8],i16>(_t,std_tuple_2_::<&'a [u8],i16>{0:early_digits,1:k});
                return (early_digits,k);
                }
            }

            let mut digit_value = 0;
            if {
                //@ let read_mant_scale8=de_dragon_begin_big_read(0,&mant);
                //@ let read_digit_scale8=de_dragon_begin_big_read(1,&scale8);
                let selected=mant >= scale8;
                //@ de_dragon_end_big_read(0,&mant,read_mant_scale8);
                //@ de_dragon_end_big_read(1,&scale8,read_digit_scale8);
                selected
            } {
                //@ let read_sub_scale8=de_dragon_begin_big_read(1,&scale8);
                mant.sub(&scale8);
                //@ de_dragon_end_big_read(1,&scale8,read_sub_scale8);
                digit_value += 8;
            }
            /*@ inv thread_token(_t) &*& lifetime_token(func_lft) &*&
                de_dragon_big_pending(0,0,0) &*& de_dragon_big_pending(1,0,0) &*&
                de_dragon_buffer_pending::<'a>(_t,buf,q_a,1,join_kstrong,0) &*& slice_ptr_valid::<MaybeUninit<u8>>(buf as *MaybeUninit<u8>,buf.len()) == true &*&
                index_iter.start |-> i+1 &*& index_iter.end |-> len &*& std::ops::struct_Range_padding::<usize>(&index_iter) &*&
                i16::MIN <= k &*& k <= i16::MAX &*& 0 <= len &*& len <= usize::MAX &*&
                0 <= i &*& i < len &*& i <= buf.len() &*& 0 <= digit_value &*& digit_value <= 255 &*&
                join_p[..buf.len()] |-> ?cut8_values &*& foreach(cut8_values,own::<MaybeUninit<u8>>(_t)) &*&
                forall(take(i,cut8_values),de_initialized) == true &*&
                mant.size |-> ?cut8_mant_size &*& (&mant.base as *u64)[..20] |-> ?cut8_mant_values &*& std::num::imp::bignum::struct_Big64x20_padding(&mant) &*&
                scale.size |-> ?cut8_scale_size &*& (&scale.base as *u64)[..20] |-> ?cut8_scale_values &*& std::num::imp::bignum::struct_Big64x20_padding(&scale) &*&
                scale2.size |-> ?cut8_scale2_size &*& (&scale2.base as *u64)[..20] |-> ?cut8_scale2_values &*& std::num::imp::bignum::struct_Big64x20_padding(&scale2) &*&
                scale4.size |-> ?cut8_scale4_size &*& (&scale4.base as *u64)[..20] |-> ?cut8_scale4_values &*& std::num::imp::bignum::struct_Big64x20_padding(&scale4) &*&
                scale8.size |-> ?cut8_scale8_size &*& (&scale8.base as *u64)[..20] |-> ?cut8_scale8_values &*& std::num::imp::bignum::struct_Big64x20_padding(&scale8); @*/
            if {
                //@ let read_mant_scale4=de_dragon_begin_big_read(0,&mant);
                //@ let read_digit_scale4=de_dragon_begin_big_read(1,&scale4);
                let selected=mant >= scale4;
                //@ de_dragon_end_big_read(0,&mant,read_mant_scale4);
                //@ de_dragon_end_big_read(1,&scale4,read_digit_scale4);
                selected
            } {
                //@ let read_sub_scale4=de_dragon_begin_big_read(1,&scale4);
                mant.sub(&scale4);
                //@ de_dragon_end_big_read(1,&scale4,read_sub_scale4);
                digit_value += 4;
            }
            /*@ inv thread_token(_t) &*& lifetime_token(func_lft) &*&
                de_dragon_big_pending(0,0,0) &*& de_dragon_big_pending(1,0,0) &*&
                de_dragon_buffer_pending::<'a>(_t,buf,q_a,1,join_kstrong,0) &*& slice_ptr_valid::<MaybeUninit<u8>>(buf as *MaybeUninit<u8>,buf.len()) == true &*&
                index_iter.start |-> i+1 &*& index_iter.end |-> len &*& std::ops::struct_Range_padding::<usize>(&index_iter) &*&
                i16::MIN <= k &*& k <= i16::MAX &*& 0 <= len &*& len <= usize::MAX &*&
                0 <= i &*& i < len &*& i <= buf.len() &*& 0 <= digit_value &*& digit_value <= 255 &*&
                join_p[..buf.len()] |-> ?cut4_values &*& foreach(cut4_values,own::<MaybeUninit<u8>>(_t)) &*&
                forall(take(i,cut4_values),de_initialized) == true &*&
                mant.size |-> ?cut4_mant_size &*& (&mant.base as *u64)[..20] |-> ?cut4_mant_values &*& std::num::imp::bignum::struct_Big64x20_padding(&mant) &*&
                scale.size |-> ?cut4_scale_size &*& (&scale.base as *u64)[..20] |-> ?cut4_scale_values &*& std::num::imp::bignum::struct_Big64x20_padding(&scale) &*&
                scale2.size |-> ?cut4_scale2_size &*& (&scale2.base as *u64)[..20] |-> ?cut4_scale2_values &*& std::num::imp::bignum::struct_Big64x20_padding(&scale2) &*&
                scale4.size |-> ?cut4_scale4_size &*& (&scale4.base as *u64)[..20] |-> ?cut4_scale4_values &*& std::num::imp::bignum::struct_Big64x20_padding(&scale4) &*&
                scale8.size |-> ?cut4_scale8_size &*& (&scale8.base as *u64)[..20] |-> ?cut4_scale8_values &*& std::num::imp::bignum::struct_Big64x20_padding(&scale8); @*/
            if {
                //@ let read_mant_scale2=de_dragon_begin_big_read(0,&mant);
                //@ let read_digit_scale2=de_dragon_begin_big_read(1,&scale2);
                let selected=mant >= scale2;
                //@ de_dragon_end_big_read(0,&mant,read_mant_scale2);
                //@ de_dragon_end_big_read(1,&scale2,read_digit_scale2);
                selected
            } {
                //@ let read_sub_scale2=de_dragon_begin_big_read(1,&scale2);
                mant.sub(&scale2);
                //@ de_dragon_end_big_read(1,&scale2,read_sub_scale2);
                digit_value += 2;
            }
            /*@ inv thread_token(_t) &*& lifetime_token(func_lft) &*&
                de_dragon_big_pending(0,0,0) &*& de_dragon_big_pending(1,0,0) &*&
                de_dragon_buffer_pending::<'a>(_t,buf,q_a,1,join_kstrong,0) &*& slice_ptr_valid::<MaybeUninit<u8>>(buf as *MaybeUninit<u8>,buf.len()) == true &*&
                index_iter.start |-> i+1 &*& index_iter.end |-> len &*& std::ops::struct_Range_padding::<usize>(&index_iter) &*&
                i16::MIN <= k &*& k <= i16::MAX &*& 0 <= len &*& len <= usize::MAX &*&
                0 <= i &*& i < len &*& i <= buf.len() &*& 0 <= digit_value &*& digit_value <= 255 &*&
                join_p[..buf.len()] |-> ?cut2_values &*& foreach(cut2_values,own::<MaybeUninit<u8>>(_t)) &*&
                forall(take(i,cut2_values),de_initialized) == true &*&
                mant.size |-> ?cut2_mant_size &*& (&mant.base as *u64)[..20] |-> ?cut2_mant_values &*& std::num::imp::bignum::struct_Big64x20_padding(&mant) &*&
                scale.size |-> ?cut2_scale_size &*& (&scale.base as *u64)[..20] |-> ?cut2_scale_values &*& std::num::imp::bignum::struct_Big64x20_padding(&scale) &*&
                scale2.size |-> ?cut2_scale2_size &*& (&scale2.base as *u64)[..20] |-> ?cut2_scale2_values &*& std::num::imp::bignum::struct_Big64x20_padding(&scale2) &*&
                scale4.size |-> ?cut2_scale4_size &*& (&scale4.base as *u64)[..20] |-> ?cut2_scale4_values &*& std::num::imp::bignum::struct_Big64x20_padding(&scale4) &*&
                scale8.size |-> ?cut2_scale8_size &*& (&scale8.base as *u64)[..20] |-> ?cut2_scale8_values &*& std::num::imp::bignum::struct_Big64x20_padding(&scale8); @*/
            if {
                //@ let read_mant_scale=de_dragon_begin_big_read(0,&mant);
                //@ let read_digit_scale=de_dragon_begin_big_read(1,&scale);
                let selected=mant >= scale;
                //@ de_dragon_end_big_read(0,&mant,read_mant_scale);
                //@ de_dragon_end_big_read(1,&scale,read_digit_scale);
                selected
            } {
                //@ let read_sub_scale=de_dragon_begin_big_read(1,&scale);
                mant.sub(&scale);
                //@ de_dragon_end_big_read(1,&scale,read_sub_scale);
                digit_value += 1;
            }
            /*@ inv thread_token(_t) &*& lifetime_token(func_lft) &*&
                de_dragon_big_pending(0,0,0) &*& de_dragon_big_pending(1,0,0) &*&
                de_dragon_buffer_pending::<'a>(_t,buf,q_a,1,join_kstrong,0) &*& slice_ptr_valid::<MaybeUninit<u8>>(buf as *MaybeUninit<u8>,buf.len()) == true &*&
                index_iter.start |-> i+1 &*& index_iter.end |-> len &*& std::ops::struct_Range_padding::<usize>(&index_iter) &*&
                i16::MIN <= k &*& k <= i16::MAX &*& 0 <= len &*& len <= usize::MAX &*&
                0 <= i &*& i < len &*& i <= buf.len() &*& 0 <= digit_value &*& digit_value <= 255 &*&
                join_p[..buf.len()] |-> ?cut1_values &*& foreach(cut1_values,own::<MaybeUninit<u8>>(_t)) &*&
                forall(take(i,cut1_values),de_initialized) == true &*&
                mant.size |-> ?cut1_mant_size &*& (&mant.base as *u64)[..20] |-> ?cut1_mant_values &*& std::num::imp::bignum::struct_Big64x20_padding(&mant) &*&
                scale.size |-> ?cut1_scale_size &*& (&scale.base as *u64)[..20] |-> ?cut1_scale_values &*& std::num::imp::bignum::struct_Big64x20_padding(&scale) &*&
                scale2.size |-> ?cut1_scale2_size &*& (&scale2.base as *u64)[..20] |-> ?cut1_scale2_values &*& std::num::imp::bignum::struct_Big64x20_padding(&scale2) &*&
                scale4.size |-> ?cut1_scale4_size &*& (&scale4.base as *u64)[..20] |-> ?cut1_scale4_values &*& std::num::imp::bignum::struct_Big64x20_padding(&scale4) &*&
                scale8.size |-> ?cut1_scale8_size &*& (&scale8.base as *u64)[..20] |-> ?cut1_scale8_values &*& std::num::imp::bignum::struct_Big64x20_padding(&scale8); @*/
            debug_assert!(mant < scale);
            { let d = digit_value; debug_assert!(d < 10); }
            let written_digit=b'0'+digit_value;
            //@ assert join_p[..buf.len()] |-> ?digit_before;
            //@ if i < buf.len() { array_split(join_p,i); open array(join_p+i,buf.len()-i,drop(i,digit_before)); }
            buf[i] = MaybeUninit::new/*@::<u8>@*/(written_digit);
            //@ drop_n_plus_one(i,digit_before);
            //@ de_dragon_finish_byte_write(_t,join_p,buf.len(),i,digit_before,written_digit);
            mant.mul_small(10);
        }
    }

    // rounding up if we stop in the middle of digits
    // if the following digits are exactly 5000..., check the prior digit and try to
    // round to even (i.e., avoid rounding up when the prior digit is even).
    let order = {
        //@ let read_mant_order=de_dragon_begin_big_read(0,&mant);
        let comparison = mant.cmp({
            let scaled=scale.mul_small(5);
            //@ let read_scale_order=de_dragon_begin_big_read(1,scaled);
            scaled
        });
        //@ de_dragon_end_big_read(0,&mant,read_mant_order);
        //@ assert de_dragon_big_pending(1,?read_scale_order_p,?read_scale_order_q);
        //@ de_dragon_end_big_read(1,read_scale_order_p,read_scale_order_q);
        comparison
    };
    if order == Ordering::Greater
        || (order == Ordering::Equal
            // SAFETY: `buf[len-1]` is initialized.
            && len > 0 && unsafe {
                //@ assert join_p[..buf.len()] |-> ?last_before;
                //@ de_initialized_at(take(len,last_before),len-1);
                //@ nth_take(len-1,len,last_before);
                //@ nth_drop(0,len-1,last_before);
                //@ array_split(join_p,len-1);
                //@ open array(join_p+len-1,buf.len()-len+1,drop(len-1,last_before));
                //@ assert *(join_p+len-1) |-> ?last_cell_value;
                //@ assert de_initialized(last_cell_value) == true;
                let last_mu=buf[len-1];
                //@ assert last_mu == last_cell_value;
                //@ close array(join_p+len-1,buf.len()-len+1,drop(len-1,last_before));
                //@ array_join(join_p);
                //@ assert last_mu.inner() == some(?stored_byte);
                //@ close u8_own(_t,stored_byte);
                let last_byte=last_mu.assume_init/*@::<u8>@*/();
                //@ leak u8_own(_t,last_byte);
                last_byte
            } & 1 == 1)
    {
        // if rounding up changes the length, the exponent should also change.
        // but we've been requested a fixed number of digits, so do not alter the buffer...
        // SAFETY: we initialized that memory above.
        if let Some(c) = {
            let round_prefix=&mut buf[..len];
            //@ open de_dragon_buffer_pending::<'a>(_t,buf,q_a,1,join_kstrong,0);
            //@ assert join_p[..buf.len()] |-> ?round_before;
            //@ array_split(join_p,len);
            //@ foreach_split(round_before,own::<MaybeUninit<u8>>(_t),len);
            //@ leak foreach(take(len,round_before),own::<MaybeUninit<u8>>(_t));
            //@ de_initialized_to_bytes(join_p,len);
            //@ de_byte_owners(map(de_mu_byte,take(len,round_before)),_t);
            //@ std::mem::size_of_MaybeUninit::<u8>();
            //@ align_of_u8();
            //@ div_rem_nonneg_unique((join_p as *u8) as usize,1,(join_p as *u8) as usize,0);
            let initialized_prefix=unsafe { round_prefix.assume_init_mut/*@::<u8,'a>@*/() };
            //@ leak foreach(map(de_mu_byte,take(len,round_before)),own::<u8>(_t));
            //@ close de_dragon_buffer_pending::<'a>(_t,buf,q_a,2,join_kstrong,len);
            let rounded=crate::dependency_round_up::round_up_storage__VeriFast_wrapper(initialized_prefix);
            //@ de_dragon_recover_round::<'a>(_t,buf,q_a,join_kstrong,len);
            rounded
        } {
            // ...unless we've been requested the fixed precision instead.
            // we also need to check that, if the original buffer was empty,
            // the additional digit can only be added when `k == limit` (edge case).
            k += 1;
            if k > limit && len < buf.len() {
                //@ assert join_p[..buf.len()] |-> ?append_before;
                //@ array_split(join_p,len);
                //@ open array(join_p+len,buf.len()-len,drop(len,append_before));
                buf[len] = MaybeUninit::new/*@::<u8>@*/(c);
                //@ drop_n_plus_one(len,append_before);
                //@ de_dragon_finish_byte_write(_t,join_p,buf.len(),len,append_before,c);
                len += 1;
            }
        }
    }

    // SAFETY: we initialized that memory above.
    //@ open de_dragon_buffer_pending::<'a>(_t,buf,q_a,1,join_kstrong,0);
    //@ assert join_p[..buf.len()] |-> ?final_values;
    //@ array_split(join_p,len);
    //@ foreach_split(final_values,own::<MaybeUninit<u8>>(_t),len);
    //@ close de_round_finish_input::<'a>(_t,buf,len,join_kstrong,q_a,take(len,final_values),drop(len,final_values))();
    /*@
    produce_lem_ptr_chunk atomic_block(de_round_finish_input::<'a>(_t,buf,len,join_kstrong,q_a,take(len,final_values),drop(len,final_values)),de_round_finish_output::<'a>(_t,buf,len,q_a))() {
      de_finish_round_prefix_m::<'a>(_t,buf,len,join_kstrong,q_a,take(len,final_values),drop(len,final_values));
    } { perform_atomically(); }
    @*/
    //@ open de_round_finish_output::<'a>(_t,buf,len,q_a)();
    //@ open de_dragon_big_pending(0,0,0);
    //@ open de_dragon_big_pending(1,0,0);
    let final_digits=unsafe { buf[..len].assume_init_ref/*@::<u8,'a>@*/() };
    //@ close Shared_ref_own::<'a,[u8]>()(_t,final_digits);
    //@ close i16_own(_t,k);
    //@ close_tuple_2_own::<&'a [u8],i16>(_t,std_tuple_2_::<&'a [u8],i16>{0:final_digits,1:k});
    (final_digits,k)
    }
}

}
mod dragon_shortest_body {
use core::cmp::Ordering;
use core::mem::MaybeUninit;
use core::num::imp::bignum::Big;
use core::num::imp::flt2dec::{Decoded,MAX_SIG_DIGITS};
use crate::dependency_round_up::round_up;
use crate::dependency_helpers::estimate_scaling_factor;
use crate::dependency_mul_pow10::mul_pow10;
//@ use std::mem::MaybeUninit;
//@ use std::num::imp::flt2dec::decoder::Decoded;
/*@
lem ds_u64_array_owners(xs: list<u64>, t: thread_id_t)
 req true;
 ens foreach(xs,own::<u64>(t));
{
 match xs { nil => { close foreach(xs,own::<u64>(t)); } cons(h,tail) => { ds_u64_array_owners(tail,t); close u64_own(t,h); close own::<u64>(t)(h); close foreach(xs,own::<u64>(t)); } }
}
lem ds_big_plain_owner(t: thread_id_t,v: std::num::imp::bignum::Big64x20)
 req true;
 ens std::num::imp::bignum::Big64x20_own(t,v);
{
 ds_u64_array_owners(Array_elems(v.base),t);
 close Array_own::<u64,20>()(t,v.base);
 close usize_own(t,v.size); close std::num::imp::bignum::Big64x20_own(t,v);
}
@*/

/*@
pred ds_dragon_big_pending(slot: usize,p: *std::num::imp::bignum::Big64x20,q: *std::num::imp::bignum::Big64x20) =
 if p == 0 { true } else { [1/2](*p |-> ?v) &*& ref_readonly_end_token(q,p,1/2) &*& [1/2]std::num::imp::bignum::struct_Big64x20_padding(q) };

lem ds_dragon_begin_big_read(slot:usize,p: *std::num::imp::bignum::Big64x20) -> *std::num::imp::bignum::Big64x20
 req ds_dragon_big_pending(slot,0,0) &*& (*p).size |-> ?size &*& (&(*p).base as *u64)[..20] |-> ?digits &*& std::num::imp::bignum::struct_Big64x20_padding(p);
 ens p != 0 &*& result != 0 &*& ds_dragon_big_pending(slot,p,result) &*& ref_precreated_token(p,result) &*& ref_initialized(result) &*& [1/2]((*result).size |-> size) &*& [1/2](&(*result).base as *u64)[..20] |-> digits;
{
 open ds_dragon_big_pending(slot,0,0);
 close_points_to(p);
 points_to_limits::<std::num::imp::bignum::Big64x20>(p);
 let q=precreate_ref::<std::num::imp::bignum::Big64x20>(p);
 init_ref_readonly::<std::num::imp::bignum::Big64x20>(q,1/2);
 points_to_limits(q);
 open_points_to(q);
 close ds_dragon_big_pending(slot,p,q);
 return q;
}
lem ds_dragon_end_big_read(slot:usize,p: *std::num::imp::bignum::Big64x20,q: *std::num::imp::bignum::Big64x20)
 req ds_dragon_big_pending(slot,p,q) &*& p != 0 &*& ref_initialized(q) &*& [1/2]((*q).size |-> ?size) &*& [1/2](&(*q).base as *u64)[..20] |-> ?digits;
 ens ds_dragon_big_pending(slot,0,0) &*& (*p).size |-> size &*& (&(*p).base as *u64)[..20] |-> digits &*& std::num::imp::bignum::struct_Big64x20_padding(p);
{
 open ds_dragon_big_pending(slot,p,q);
 close_points_to(q,1/2);
 end_ref_readonly::<std::num::imp::bignum::Big64x20>(q);
 merge_fractions points_to::<std::num::imp::bignum::Big64x20>(p,_);
 open_points_to(p);
 close ds_dragon_big_pending(slot,0,0);
}
@*/
fn div_rem_upto_16<'a,'s,'s2,'s4,'s8>(
    x: &'a mut Big,
    scale: &'s Big,
    scale2: &'s2 Big,
    scale4: &'s4 Big,
    scale8: &'s8 Big,
) -> (u8, &'a mut Big)
/*@ req thread_token(?_t) &*& (*x).size |-> ?xsize &*& (&(*x).base as *u64)[..20] |-> ?xdigits &*& std::num::imp::bignum::struct_Big64x20_padding(x) &*& [?f_s]((*scale).size |-> ?size_s) &*& [f_s](&(*scale).base as *u64)[..20] |-> ?digits_s &*& [?g_s]ref_initialized(scale) &*& [_]frac_borrow(?init_k_s,ref_initialized_::<std::num::imp::bignum::Big64x20>(scale)) &*& [?q_s]lifetime_token(init_k_s) &*& [?f_s2]((*scale2).size |-> ?size_s2) &*& [f_s2](&(*scale2).base as *u64)[..20] |-> ?digits_s2 &*& [?g_s2]ref_initialized(scale2) &*& [_]frac_borrow(?init_k_s2,ref_initialized_::<std::num::imp::bignum::Big64x20>(scale2)) &*& [?q_s2]lifetime_token(init_k_s2) &*& [?f_s4]((*scale4).size |-> ?size_s4) &*& [f_s4](&(*scale4).base as *u64)[..20] |-> ?digits_s4 &*& [?g_s4]ref_initialized(scale4) &*& [_]frac_borrow(?init_k_s4,ref_initialized_::<std::num::imp::bignum::Big64x20>(scale4)) &*& [?q_s4]lifetime_token(init_k_s4) &*& [?f_s8]((*scale8).size |-> ?size_s8) &*& [f_s8](&(*scale8).base as *u64)[..20] |-> ?digits_s8 &*& [?g_s8]ref_initialized(scale8) &*& [_]frac_borrow(?init_k_s8,ref_initialized_::<std::num::imp::bignum::Big64x20>(scale8)) &*& [?q_s8]lifetime_token(init_k_s8); @*/
/*@ ens thread_token(_t) &*& (*x).size |-> ?new_xsize &*& (&(*x).base as *u64)[..20] |-> ?new_xdigits &*& std::num::imp::bignum::struct_Big64x20_padding(x) &*& [f_s]((*scale).size |-> size_s) &*& [f_s](&(*scale).base as *u64)[..20] |-> digits_s &*& [g_s]ref_initialized(scale) &*& [q_s]lifetime_token(init_k_s) &*& [f_s2]((*scale2).size |-> size_s2) &*& [f_s2](&(*scale2).base as *u64)[..20] |-> digits_s2 &*& [g_s2]ref_initialized(scale2) &*& [q_s2]lifetime_token(init_k_s2) &*& [f_s4]((*scale4).size |-> size_s4) &*& [f_s4](&(*scale4).base as *u64)[..20] |-> digits_s4 &*& [g_s4]ref_initialized(scale4) &*& [q_s4]lifetime_token(init_k_s4) &*& [f_s8]((*scale8).size |-> size_s8) &*& [f_s8](&(*scale8).base as *u64)[..20] |-> digits_s8 &*& [g_s8]ref_initialized(scale8) &*& [q_s8]lifetime_token(init_k_s8) &*& result.1 == x; @*/
/*@ on_unwind_ens thread_token(_t) &*& (*x).size |-> ?new_xsize &*& (&(*x).base as *u64)[..20] |-> ?new_xdigits &*& std::num::imp::bignum::struct_Big64x20_padding(x) &*& [f_s]((*scale).size |-> size_s) &*& [f_s](&(*scale).base as *u64)[..20] |-> digits_s &*& [g_s]ref_initialized(scale) &*& [q_s]lifetime_token(init_k_s) &*& [f_s2]((*scale2).size |-> size_s2) &*& [f_s2](&(*scale2).base as *u64)[..20] |-> digits_s2 &*& [g_s2]ref_initialized(scale2) &*& [q_s2]lifetime_token(init_k_s2) &*& [f_s4]((*scale4).size |-> size_s4) &*& [f_s4](&(*scale4).base as *u64)[..20] |-> digits_s4 &*& [g_s4]ref_initialized(scale4) &*& [q_s4]lifetime_token(init_k_s4) &*& [f_s8]((*scale8).size |-> size_s8) &*& [f_s8](&(*scale8).base as *u64)[..20] |-> digits_s8 &*& [g_s8]ref_initialized(scale8) &*& [q_s8]lifetime_token(init_k_s8); @*/
/*@ unwind_cleanup { assert ds_dragon_big_pending(0,?pp,?qq); if pp != 0 { ds_dragon_end_big_read(0,pp,qq); } open ds_dragon_big_pending(0,0,0); } @*/
/*@ safety_proof {
 open_full_borrow(_q_a,'a,std::num::imp::bignum::Big64x20_full_borrow_content(_t,x));
 open_full_borrow_content::<std::num::imp::bignum::Big64x20>(_t,x);
 leak std::num::imp::bignum::Big64x20_own(_t,?xv);
 open_points_to(x);
 open [_]std::num::imp::bignum::Big64x20_share('s,_t,scale);
 assert [_]exists::<std::num::imp::bignum::Big64x20>(?value_s);
 let init_s=open_frac_borrow('s,ref_initialized_::<std::num::imp::bignum::Big64x20>(scale),_q_s/3);
 open [init_s]ref_initialized_::<std::num::imp::bignum::Big64x20>(scale)();
 let value_frac_s=open_frac_borrow('s,std::num::imp::bignum::Big64x20_value(scale,value_s),_q_s/3);
 open [value_frac_s]std::num::imp::bignum::Big64x20_value(scale,value_s)();
 open_points_to(scale);
 open [_]std::num::imp::bignum::Big64x20_share('s2,_t,scale2);
 assert [_]exists::<std::num::imp::bignum::Big64x20>(?value_s2);
 let init_s2=open_frac_borrow('s2,ref_initialized_::<std::num::imp::bignum::Big64x20>(scale2),_q_s2/3);
 open [init_s2]ref_initialized_::<std::num::imp::bignum::Big64x20>(scale2)();
 let value_frac_s2=open_frac_borrow('s2,std::num::imp::bignum::Big64x20_value(scale2,value_s2),_q_s2/3);
 open [value_frac_s2]std::num::imp::bignum::Big64x20_value(scale2,value_s2)();
 open_points_to(scale2);
 open [_]std::num::imp::bignum::Big64x20_share('s4,_t,scale4);
 assert [_]exists::<std::num::imp::bignum::Big64x20>(?value_s4);
 let init_s4=open_frac_borrow('s4,ref_initialized_::<std::num::imp::bignum::Big64x20>(scale4),_q_s4/3);
 open [init_s4]ref_initialized_::<std::num::imp::bignum::Big64x20>(scale4)();
 let value_frac_s4=open_frac_borrow('s4,std::num::imp::bignum::Big64x20_value(scale4,value_s4),_q_s4/3);
 open [value_frac_s4]std::num::imp::bignum::Big64x20_value(scale4,value_s4)();
 open_points_to(scale4);
 open [_]std::num::imp::bignum::Big64x20_share('s8,_t,scale8);
 assert [_]exists::<std::num::imp::bignum::Big64x20>(?value_s8);
 let init_s8=open_frac_borrow('s8,ref_initialized_::<std::num::imp::bignum::Big64x20>(scale8),_q_s8/3);
 open [init_s8]ref_initialized_::<std::num::imp::bignum::Big64x20>(scale8)();
 let value_frac_s8=open_frac_borrow('s8,std::num::imp::bignum::Big64x20_value(scale8,value_s8),_q_s8/3);
 open [value_frac_s8]std::num::imp::bignum::Big64x20_value(scale8,value_s8)();
 open_points_to(scale8);
 let outcome=call();
 close_points_to(x);
 assert *x |-> ?x_after;
 ds_big_plain_owner(_t,x_after);
 close_full_borrow_content::<std::num::imp::bignum::Big64x20>(_t,x);
 close_full_borrow(std::num::imp::bignum::Big64x20_full_borrow_content(_t,x));
 close_points_to(scale,value_frac_s);
 close [value_frac_s]std::num::imp::bignum::Big64x20_value(scale,value_s)();
 close_frac_borrow(value_frac_s,std::num::imp::bignum::Big64x20_value(scale,value_s));
 close [init_s]ref_initialized_::<std::num::imp::bignum::Big64x20>(scale)();
 close_frac_borrow(init_s,ref_initialized_::<std::num::imp::bignum::Big64x20>(scale));
 merge_fractions lifetime_token('s);
 close_points_to(scale2,value_frac_s2);
 close [value_frac_s2]std::num::imp::bignum::Big64x20_value(scale2,value_s2)();
 close_frac_borrow(value_frac_s2,std::num::imp::bignum::Big64x20_value(scale2,value_s2));
 close [init_s2]ref_initialized_::<std::num::imp::bignum::Big64x20>(scale2)();
 close_frac_borrow(init_s2,ref_initialized_::<std::num::imp::bignum::Big64x20>(scale2));
 merge_fractions lifetime_token('s2);
 close_points_to(scale4,value_frac_s4);
 close [value_frac_s4]std::num::imp::bignum::Big64x20_value(scale4,value_s4)();
 close_frac_borrow(value_frac_s4,std::num::imp::bignum::Big64x20_value(scale4,value_s4));
 close [init_s4]ref_initialized_::<std::num::imp::bignum::Big64x20>(scale4)();
 close_frac_borrow(init_s4,ref_initialized_::<std::num::imp::bignum::Big64x20>(scale4));
 merge_fractions lifetime_token('s4);
 close_points_to(scale8,value_frac_s8);
 close [value_frac_s8]std::num::imp::bignum::Big64x20_value(scale8,value_s8)();
 close_frac_borrow(value_frac_s8,std::num::imp::bignum::Big64x20_value(scale8,value_s8));
 close [init_s8]ref_initialized_::<std::num::imp::bignum::Big64x20>(scale8)();
 close_frac_borrow(init_s8,ref_initialized_::<std::num::imp::bignum::Big64x20>(scale8));
 merge_fractions lifetime_token('s8);
 match outcome { returning(ret) => { close Mut_ref_own::<'a,std::num::imp::bignum::Big64x20>()(_t,ret.1); close u8_own(_t,ret.0); close_tuple_2_own::<u8,&'a mut std::num::imp::bignum::Big64x20>(_t,ret); } unwinding => { leak full_borrow('a,std::num::imp::bignum::Big64x20_full_borrow_content(_t,x)); } }
} @*/
{
    //@ close ds_dragon_big_pending(0,0,0);
    let mut d = 0;
    //@ let read_x_scale8=ds_dragon_begin_big_read(0,x);
    if *x >= *scale8 {
        //@ ds_dragon_end_big_read(0,x,read_x_scale8);
        x.sub(scale8);
        d += 8;
    }
    //@ assert ds_dragon_big_pending(0,?after_scale8_p,?after_scale8_q);
    //@ if after_scale8_p != 0 { ds_dragon_end_big_read(0,after_scale8_p,after_scale8_q); }
    //@ let read_x_scale4=ds_dragon_begin_big_read(0,x);
    if *x >= *scale4 {
        //@ ds_dragon_end_big_read(0,x,read_x_scale4);
        x.sub(scale4);
        d += 4;
    }
    //@ assert ds_dragon_big_pending(0,?after_scale4_p,?after_scale4_q);
    //@ if after_scale4_p != 0 { ds_dragon_end_big_read(0,after_scale4_p,after_scale4_q); }
    //@ let read_x_scale2=ds_dragon_begin_big_read(0,x);
    if *x >= *scale2 {
        //@ ds_dragon_end_big_read(0,x,read_x_scale2);
        x.sub(scale2);
        d += 2;
    }
    //@ assert ds_dragon_big_pending(0,?after_scale2_p,?after_scale2_q);
    //@ if after_scale2_p != 0 { ds_dragon_end_big_read(0,after_scale2_p,after_scale2_q); }
    //@ let read_x_scale=ds_dragon_begin_big_read(0,x);
    if *x >= *scale {
        //@ ds_dragon_end_big_read(0,x,read_x_scale);
        x.sub(scale);
        d += 1;
    }
    //@ assert ds_dragon_big_pending(0,?after_scale_p,?after_scale_q);
    //@ if after_scale_p != 0 { ds_dragon_end_big_read(0,after_scale_p,after_scale_q); }
    debug_assert!(*x < *scale);
    //@ open ds_dragon_big_pending(0,0,0);
    (d, x)
}

/*@
fix ds_initialized(v: MaybeUninit<u8>) -> bool { v.inner() != none }
fix ds_option_byte(v: option<u8>) -> u8 {
    match v { none => 0, some(b) => b }
}
fix ds_mu_byte(v: MaybeUninit<u8>) -> u8 { ds_option_byte(v.inner()) }

lem ds_initialized_to_bytes(p: *MaybeUninit<u8>, n: usize)
    req p[..n] |-> ?vs &*& forall(vs, ds_initialized) == true;
    ens (p as *u8)[..n] |-> map(ds_mu_byte, vs);
{
    open array(p, n, vs);
    if n > 0 {
        std::mem::open_MaybeUninit(p);
        assert head(vs).inner() == some(?v);
        ds_initialized_to_bytes(p + 1, n - 1);
    }
    close array(p as *u8, n, map(ds_mu_byte, vs));
}

pred_ctor ds_exact_half_byte(p: *u8, value: u8)(;) = [1/2](*p |-> value);

pred ds_exact_value_share(k: lifetime_t, p: *u8, n: usize, vs: list<u8>) =
    n == length(vs) &*& if n == 0 { vs == nil } else {
        vs == cons(head(vs), tail(vs)) &*&
        [_]frac_borrow(k, ds_exact_half_byte(p, head(vs))) &*&
        [_]ds_exact_value_share(k, p + 1, n - 1, tail(vs))
    };

pred ds_exact_byte_recovery(k: lifetime_t, t: thread_id_t, p: *u8, n: usize, vs: list<u8>) =
    0 <= n &*& pointer_within_limits(p) == true &*& n == length(vs) &*&
    if n == 0 { vs == nil } else {
        vs == cons(head(vs), tail(vs)) &*&
        borrow_end_token(k, scaledp(1/2, u8_full_borrow_content(t, p))) &*&
        borrow_end_token(k, ds_exact_half_byte(p, head(vs))) &*&
        ds_exact_byte_recovery(k, t, p + 1, n - 1, tail(vs))
    };

lem ds_borrow_exact_bytes_m(k: lifetime_t, t: thread_id_t, p: *u8, n: usize)
    req p[..n] |-> ?vs &*& atomic_mask(MaskTop);
    ens atomic_mask(MaskTop) &*& [_]array_share::<u8>(k, t, p, n) &*&
        [_]ds_exact_value_share(k, p, n, vs) &*& ds_exact_byte_recovery(k, t, p, n, vs);
{
    open array(p, n, vs);
    if n > 0 {
        ds_borrow_exact_bytes_m(k, t, p + 1, n - 1);
        close [1/2]u8_full_borrow_content(t, p)();
        close scaledp(1/2, u8_full_borrow_content(t, p))();
        borrow_m(k, scaledp(1/2, u8_full_borrow_content(t, p)));
        full_borrow_into_frac_m(k, scaledp(1/2, u8_full_borrow_content(t, p)));
        frac_borrow_implies_scaled(k, 1/2, u8_full_borrow_content(t, p));
        close u8_share(k, t, p);
        leak u8_share(k, t, p);
        close ds_exact_half_byte(p, head(vs))();
        borrow_m(k, ds_exact_half_byte(p, head(vs)));
        full_borrow_into_frac_m(k, ds_exact_half_byte(p, head(vs)));
    }
    close array_share::<u8>(k, t, p, n);
    leak array_share::<u8>(k, t, p, n);
    close ds_exact_value_share(k, p, n, vs);
    leak ds_exact_value_share(k, p, n, vs);
    close ds_exact_byte_recovery(k, t, p, n, vs);
}

lem ds_recover_exact_bytes_m(k: lifetime_t, t: thread_id_t, p: *u8, n: usize)
    req ds_exact_byte_recovery(k, t, p, n, ?vs) &*& atomic_mask(MaskTop) &*& [_]lifetime_dead_token(k);
    ens atomic_mask(MaskTop) &*& p[..n] |-> vs;
{
    open ds_exact_byte_recovery(k, t, p, n, vs);
    if n > 0 {
        borrow_end_m(k, scaledp(1/2, u8_full_borrow_content(t, p)));
        open scaledp(1/2, u8_full_borrow_content(t, p))();
        open [1/2]u8_full_borrow_content(t, p)();
        borrow_end_m(k, ds_exact_half_byte(p, head(vs)));
        open ds_exact_half_byte(p, head(vs))();
        merge_fractions points_to::<u8>(p, _);
        assert *p |-> head(vs);
        ds_recover_exact_bytes_m(k, t, p + 1, n - 1);
    }
    close array(p, n, vs);
}

lem ds_bytes_to_initialized(p: *u8, n: usize)
    req p[..n] |-> ?bytes;
    ens (p as *MaybeUninit<u8>)[..n] |-> map(MaybeUninit::new, bytes) &*&
        forall(map(MaybeUninit::new, bytes), ds_initialized) == true;
{
    open array(p, n, bytes);
    if n > 0 {
        std::mem::close_MaybeUninit(p as *MaybeUninit<u8>);
        ds_bytes_to_initialized(p + 1, n - 1);
    }
    close array(p as *MaybeUninit<u8>, n, map(MaybeUninit::new, bytes));
}

lem ds_recover_exact_initialized_m(k: lifetime_t, t: thread_id_t, p: *u8, n: usize)
    req ds_exact_byte_recovery(k, t, p, n, ?bytes) &*& atomic_mask(MaskTop) &*& [_]lifetime_dead_token(k);
    ens atomic_mask(MaskTop) &*& (p as *MaybeUninit<u8>)[..n] |-> map(MaybeUninit::new, bytes) &*&
        forall(map(MaybeUninit::new, bytes), ds_initialized) == true;
{
    ds_recover_exact_bytes_m(k, t, p, n);
    ds_bytes_to_initialized(p, n);
}

pred_ctor ds_owned_bytes(p: *u8, n: usize, bytes: list<u8>)() = p[..n] |-> bytes;
pred_ctor ds_shared_bytes(k: lifetime_t, t: thread_id_t, p: *u8, n: usize, bytes: list<u8>)() =
    [_]array_share::<u8>(k, t, p, n) &*& [_]ds_exact_value_share(k, p, n, bytes) &*&
    ds_exact_byte_recovery(k, t, p, n, bytes);

lem ds_canonical_mu_owners(bytes: list<u8>, t: thread_id_t)
 req true;
 ens foreach(map(MaybeUninit::new,bytes),own::<MaybeUninit<u8>>(t));
{
 match bytes {
  nil => { close foreach(nil,own::<MaybeUninit<u8>>(t)); }
  cons(b,tail) => {
   ds_canonical_mu_owners(tail,t);
   close u8_own(t,b);
   close std::mem::MaybeUninit_own::<u8>()(t,MaybeUninit::new(b));
   close own::<MaybeUninit<u8>>(t)(MaybeUninit::new(b));
   close foreach(map(MaybeUninit::new,bytes),own::<MaybeUninit<u8>>(t));
  }
 }
}
lem ds_byte_owners(bytes: list<u8>, t: thread_id_t)
    req true;
    ens foreach(bytes, own::<u8>(t));
{
    match bytes {
        nil => { close foreach(nil, own::<u8>(t)); }
        cons(b, tail) => {
            ds_byte_owners(tail, t);
            close u8_own(t, b);
            close own::<u8>(t)(b);
            close foreach(bytes, own::<u8>(t));
        }
    }
}
lem ds_initialized_next(xs: list<MaybeUninit<u8>>, i: usize, v: MaybeUninit<u8>)
 req 0 <= i &*& i < length(xs) &*& forall(take(i,xs),ds_initialized) == true &*& ds_initialized(v) == true;
 ens forall(take(i+1,append(take(i,xs),cons(v,drop(i+1,xs)))),ds_initialized) == true;
{
 take_append(i+1,take(i,xs),cons(v,drop(i+1,xs)));
 forall_append(take(i,xs),cons(v,nil),ds_initialized);
}
lem ds_replace_mu_owners(values: list<MaybeUninit<u8>>,t: thread_id_t,index: usize,value: MaybeUninit<u8>)
 req foreach(values,own::<MaybeUninit<u8>>(t)) &*& own::<MaybeUninit<u8>>(t)(value) &*& 0 <= index &*& index < length(values);
 ens foreach(append(take(index,values),cons(value,drop(index+1,values))),own::<MaybeUninit<u8>>(t));
{
 foreach_split(values,own::<MaybeUninit<u8>>(t),index);
 drop_n_plus_one(index,values);
 open foreach(drop(index,values),own::<MaybeUninit<u8>>(t));
 leak own::<MaybeUninit<u8>>(t)(head(drop(index,values)));
 close foreach(cons(value,drop(index+1,values)),own::<MaybeUninit<u8>>(t));
 foreach_append(take(index,values),cons(value,drop(index+1,values)));
}

pred_ctor ds_fixed_byte_array(p: *u8, n: usize, bytes: list<u8>)() = p[..n] |-> bytes;

lem ds_share_fixed_array_m(bytes: list<u8>, k: lifetime_t, t: thread_id_t, p: *u8, n: usize)
    req atomic_mask(MaskTop) &*& n == length(bytes) &*&
        full_borrow(k, ds_fixed_byte_array(p, n, bytes));
    ens atomic_mask(MaskTop) &*& [_]array_share::<u8>(k, t, p, n) &*&
        [_]ds_exact_value_share(k, p, n, bytes);
{
    match bytes {
        nil => { leak full_borrow(k, ds_fixed_byte_array(p, n, bytes));
    close array_share::<u8>(k, t, p, n);
    leak array_share::<u8>(k, t, p, n);
    close ds_exact_value_share(k, p, n, bytes);
    leak ds_exact_value_share(k, p, n, bytes);
        }
        cons(b, tail) => {
            {
            produce_lem_ptr_chunk implies(ds_fixed_byte_array(p, n, bytes),
                sep(ds_exact_half_byte(p, b), sep(scaledp(1/2, u8_full_borrow_content(t, p)), ds_fixed_byte_array(p + 1, n - 1, tail))))() {
                open ds_fixed_byte_array(p, n, bytes)();
                open array(p, n, bytes);
                close ds_exact_half_byte(p, b)();
                close [1/2]u8_full_borrow_content(t, p)();
                close scaledp(1/2, u8_full_borrow_content(t, p))();
                close ds_fixed_byte_array(p + 1, n - 1, tail)();
                close sep(scaledp(1/2, u8_full_borrow_content(t, p)), ds_fixed_byte_array(p + 1, n - 1, tail))();
                close sep(ds_exact_half_byte(p, b), sep(scaledp(1/2, u8_full_borrow_content(t, p)), ds_fixed_byte_array(p + 1, n - 1, tail)))();
            } {
                produce_lem_ptr_chunk implies(
                    sep(ds_exact_half_byte(p, b), sep(scaledp(1/2, u8_full_borrow_content(t, p)), ds_fixed_byte_array(p + 1, n - 1, tail))),
                    ds_fixed_byte_array(p, n, bytes))() {
                    open sep(ds_exact_half_byte(p, b), sep(scaledp(1/2, u8_full_borrow_content(t, p)), ds_fixed_byte_array(p + 1, n - 1, tail)))();
                    open sep(scaledp(1/2, u8_full_borrow_content(t, p)), ds_fixed_byte_array(p + 1, n - 1, tail))();
                    open ds_exact_half_byte(p, b)();
                    open scaledp(1/2, u8_full_borrow_content(t, p))();
                    open [1/2]u8_full_borrow_content(t, p)();
                    merge_fractions points_to::<u8>(p, _);
                    points_to_limits(p);
                    open ds_fixed_byte_array(p + 1, n - 1, tail)();
                    close array(p, n, bytes);
                    close ds_fixed_byte_array(p, n, bytes)();
                } {
                    full_borrow_implies(k, ds_fixed_byte_array(p, n, bytes),
                        sep(ds_exact_half_byte(p, b), sep(scaledp(1/2, u8_full_borrow_content(t, p)), ds_fixed_byte_array(p + 1, n - 1, tail))));
                }
            }
            }
            full_borrow_split_m(k, ds_exact_half_byte(p, b), sep(scaledp(1/2, u8_full_borrow_content(t, p)), ds_fixed_byte_array(p + 1, n - 1, tail)));
            full_borrow_split_m(k, scaledp(1/2, u8_full_borrow_content(t, p)), ds_fixed_byte_array(p + 1, n - 1, tail));
            full_borrow_into_frac_m(k, ds_exact_half_byte(p, b));
            full_borrow_into_frac_m(k, scaledp(1/2, u8_full_borrow_content(t, p)));
            frac_borrow_implies_scaled(k, 1/2, u8_full_borrow_content(t, p));
            close u8_share(k, t, p);
            leak u8_share(k, t, p);
            ds_share_fixed_array_m(tail, k, t, p + 1, n - 1);
    close array_share::<u8>(k, t, p, n);
    leak array_share::<u8>(k, t, p, n);
    close ds_exact_value_share(k, p, n, bytes);
    leak ds_exact_value_share(k, p, n, bytes);
        }
    }
}

lem ds_exact_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, p: *u8, n: usize, bytes: list<u8>)
    req [_]array_share::<u8>(k, t, p, n) &*& [_]ds_exact_value_share(k, p, n, bytes) &*&
        lifetime_inclusion(k1, k) == true;
    ens [_]array_share::<u8>(k1, t, p, n) &*& [_]ds_exact_value_share(k1, p, n, bytes);
{
    open array_share::<u8>(k, t, p, n);
    open ds_exact_value_share(k, p, n, bytes);
    if n > 0 {
        open u8_share(k, t, p);
        frac_borrow_mono(k, k1, u8_full_borrow_content(t, p));
        close u8_share(k1, t, p);
        leak u8_share(k1, t, p);
        frac_borrow_mono(k, k1, ds_exact_half_byte(p, head(bytes)));
        ds_exact_share_mono(k, k1, t, p + 1, n - 1, tail(bytes));
    }
    close array_share::<u8>(k1, t, p, n);
    leak array_share::<u8>(k1, t, p, n);
    close ds_exact_value_share(k1, p, n, bytes);
    leak ds_exact_value_share(k1, p, n, bytes);
}

pred ds_round_empty() = true;
pred_ctor ds_round_restore_context(t: thread_id_t, s: *[MaybeUninit<u8>], n: usize, suffix: list<MaybeUninit<u8>>)() =
    slice_ptr_valid::<MaybeUninit<u8>>(s as *MaybeUninit<u8>,s.len()) == true &*& n <= s.len() &*&
    (s as *MaybeUninit<u8>)[n..s.len()] |-> suffix &*& foreach(suffix,own::<MaybeUninit<u8>>(t));
pred_ctor ds_round_finish_input<'a>(t: thread_id_t, s: *[MaybeUninit<u8>], n: usize, kstrong: lifetime_t, q: real,
    prefix: list<MaybeUninit<u8>>, suffix: list<MaybeUninit<u8>>)() =
    close_full_borrow_token_strong(kstrong,slice_full_borrow_content::<MaybeUninit<u8>>(t,s),q,'a) &*& lifetime_inclusion('a,kstrong) == true &*&
    n <= s.len() &*& slice_ptr_valid::<MaybeUninit<u8>>(s as *MaybeUninit<u8>,s.len()) == true &*&
    (s as *MaybeUninit<u8>)[..n] |-> prefix &*& foreach(prefix,own::<MaybeUninit<u8>>(t)) &*& forall(prefix,ds_initialized) == true &*&
    (s as *MaybeUninit<u8>)[n..s.len()] |-> suffix &*& foreach(suffix,own::<MaybeUninit<u8>>(t));
pred_ctor ds_round_finish_output<'a>(t: thread_id_t, s: *[MaybeUninit<u8>], n: usize, q: real)() =
    [q]lifetime_token('a) &*& slice_ptr_valid::<u8>(s as *u8,n) == true &*& [_]array_share::<u8>('a,t,s as *u8,n);
lem ds_finish_round_prefix_m<'a>(t: thread_id_t, s: *[MaybeUninit<u8>], n: usize,
    kstrong: lifetime_t, q: real, prefix: list<MaybeUninit<u8>>, suffix: list<MaybeUninit<u8>>)
    req atomic_mask(MaskTop) &*& ds_round_finish_input::<'a>(t,s,n,kstrong,q,prefix,suffix)();
    ens atomic_mask(MaskTop) &*& ds_round_finish_output::<'a>(t,s,n,q)();
{
    open ds_round_finish_input::<'a>(t,s,n,kstrong,q,prefix,suffix)();
    let p = s as *MaybeUninit<u8>;
    leak foreach(prefix,own::<MaybeUninit<u8>>(t));
    ds_initialized_to_bytes(p,n);
    let bytes = map(ds_mu_byte,prefix);
    let bp = p as *u8;
    std::mem::size_of_MaybeUninit::<u8>();
    align_of_u8();
    div_rem_nonneg_unique(bp as usize,1,bp as usize,0);
    assert slice_ptr_valid::<u8>(bp,n) == true;
    close ds_fixed_byte_array(bp,n,bytes)();
    {
    produce_lem_ptr_chunk full_borrow_convert_strong(ds_round_restore_context(t,s,n,suffix),
        ds_fixed_byte_array(bp,n,bytes),kstrong,slice_full_borrow_content::<MaybeUninit<u8>>(t,s))() {
        open ds_round_restore_context(t,s,n,suffix)();
        open ds_fixed_byte_array(bp,n,bytes)();
        ds_bytes_to_initialized(bp,n);
        ds_canonical_mu_owners(bytes,t);
        if n == 0 { open array(p,0,_); open foreach(map(MaybeUninit::new,bytes),own::<MaybeUninit<u8>>(t)); }
        if n == s.len() { open array(p+n,0,_); open foreach(suffix,own::<MaybeUninit<u8>>(t)); }
        if 0 < n && n < s.len() { array_join(p); foreach_append(map(MaybeUninit::new,bytes),suffix); }
        if s.len() == 0 { close array::<MaybeUninit<u8>>(p,0,nil); close foreach(nil,own::<MaybeUninit<u8>>(t)); }
        close slice_full_borrow_content::<MaybeUninit<u8>>(t,s)();
    } {
        close ds_round_restore_context(t,s,n,suffix)();
        close_full_borrow_strong_m(kstrong,slice_full_borrow_content::<MaybeUninit<u8>>(t,s),ds_fixed_byte_array(bp,n,bytes));
    }
    }
    ds_share_fixed_array_m(bytes,kstrong,t,bp,n);
    ds_exact_share_mono(kstrong,'a,t,bp,n,bytes);
    close ds_round_finish_output::<'a>(t,s,n,q)();
}
pred_ctor ds_round_close_input<'a>(t: thread_id_t,s: *[MaybeUninit<u8>],kstrong: lifetime_t,q: real)() =
    close_full_borrow_token_strong(kstrong,slice_full_borrow_content::<MaybeUninit<u8>>(t,s),q,'a) &*&
    lifetime_inclusion('a,kstrong) == true &*& slice_ptr_valid::<MaybeUninit<u8>>(s as *MaybeUninit<u8>,s.len()) == true &*&
    (s as *MaybeUninit<u8>)[..s.len()] |-> ?vs &*& foreach(vs,own::<MaybeUninit<u8>>(t));
pred_ctor ds_round_close_output<'a>(t: thread_id_t,s: *[MaybeUninit<u8>],q: real)() =
    [q]lifetime_token('a) &*& full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(t,s));
lem ds_close_round_parent_m<'a>(t: thread_id_t,s: *[MaybeUninit<u8>],kstrong: lifetime_t,q: real)
    req atomic_mask(MaskTop) &*& ds_round_close_input::<'a>(t,s,kstrong,q)();
    ens atomic_mask(MaskTop) &*& ds_round_close_output::<'a>(t,s,q)();
{
    open ds_round_close_input::<'a>(t,s,kstrong,q)();
    close slice_full_borrow_content::<MaybeUninit<u8>>(t,s)();
    {
    produce_lem_ptr_chunk full_borrow_convert_strong(ds_round_empty,slice_full_borrow_content::<MaybeUninit<u8>>(t,s),kstrong,
        slice_full_borrow_content::<MaybeUninit<u8>>(t,s))() {
        open ds_round_empty();
    } {
        close ds_round_empty();
        close_full_borrow_strong_m(kstrong,slice_full_borrow_content::<MaybeUninit<u8>>(t,s),slice_full_borrow_content::<MaybeUninit<u8>>(t,s));
    }
    }
    full_borrow_mono(kstrong,'a,slice_full_borrow_content::<MaybeUninit<u8>>(t,s));
    close ds_round_close_output::<'a>(t,s,q)();
}
@*/
/*@
pred ds_dragon_buffer_pending<'a>(t:thread_id_t,s:*[MaybeUninit<u8>],q:real,stage:usize,k:lifetime_t,n:usize) =
 if stage == 0 { full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(t,s)) }
 else { close_full_borrow_token_strong(k,slice_full_borrow_content::<MaybeUninit<u8>>(t,s),q,'a) &*& lifetime_inclusion('a,k) == true &*& slice_ptr_valid::<MaybeUninit<u8>>(s as *MaybeUninit<u8>,s.len()) == true &*&
 if stage == 1 { true } else { stage == 2 &*& n <= s.len() &*& (s as *MaybeUninit<u8>)[n..s.len()] |-> ?suffix &*& foreach(suffix,own::<MaybeUninit<u8>>(t)) } };
lem ds_dragon_recover_round<'a>(t:thread_id_t,s:*[MaybeUninit<u8>],q:real,k:lifetime_t,n:usize)
 req ds_dragon_buffer_pending::<'a>(t,s,q,2,k,n) &*& (s as *u8)[..n] |-> ?bytes;
 ens ds_dragon_buffer_pending::<'a>(t,s,q,1,k,0) &*& (s as *MaybeUninit<u8>)[..s.len()] |-> ?vs &*& foreach(vs,own::<MaybeUninit<u8>>(t)) &*& forall(take(n,vs),ds_initialized) == true;
{
 open ds_dragon_buffer_pending::<'a>(t,s,q,2,k,n);
 let p=s as *MaybeUninit<u8>;
 assert p[n..s.len()] |-> ?suffix;
 ds_bytes_to_initialized(s as *u8,n);
 ds_canonical_mu_owners(bytes,t);
 if n == 0 { open array(p,0,_); open foreach(map(MaybeUninit::new,bytes),own::<MaybeUninit<u8>>(t)); }
 if n == s.len() { open array(p+n,0,_); open foreach(suffix,own::<MaybeUninit<u8>>(t)); }
 if 0 < n && n < s.len() { array_join(p); foreach_append(map(MaybeUninit::new,bytes),suffix); take_append(n,map(MaybeUninit::new,bytes),suffix); }
 if s.len() == 0 { close array::<MaybeUninit<u8>>(p,0,nil); close foreach(nil,own::<MaybeUninit<u8>>(t)); }
 close ds_dragon_buffer_pending::<'a>(t,s,q,1,k,0);
}
@*/
/*@
lem ds_initialized_at(xs:list<MaybeUninit<u8>>,index:usize)
 req 0 <= index &*& index < length(xs) &*& forall(xs,ds_initialized) == true;
 ens ds_initialized(nth(index,xs)) == true;
{
 match xs { nil => {} cons(head,tail) => { if index != 0 { ds_initialized_at(tail,index-1); } } }
}
@*/
/*@
pred ds_dragon_init_loan_pending(slot:usize,p:*std::num::imp::bignum::Big64x20,k:lifetime_t) =
 if p == 0 { true } else { borrow_end_token(k,scaledp(1/2,ref_initialized_(p))) };
lem ds_dragon_begin_init_loan(slot:usize,p:*std::num::imp::bignum::Big64x20) -> lifetime_t
 nonghost_callers_only
 req ds_dragon_init_loan_pending(slot,0,'static) &*& p != 0 &*& ref_initialized(p);
 ens ds_dragon_init_loan_pending(slot,p,result) &*& [1/2]ref_initialized(p) &*& lifetime_token(result) &*& [_]frac_borrow(result,ref_initialized_(p));
{
 open ds_dragon_init_loan_pending(slot,0,'static);
 let k=begin_lifetime();
 close [1/2]ref_initialized_::<std::num::imp::bignum::Big64x20>(p)();
 close scaledp(1/2,ref_initialized_(p))();
 borrow(k,scaledp(1/2,ref_initialized_(p)));
 full_borrow_into_frac(k,scaledp(1/2,ref_initialized_(p)));
 frac_borrow_implies_scaled(k,1/2,ref_initialized_(p));
 close ds_dragon_init_loan_pending(slot,p,k);
 return k;
}
lem ds_dragon_end_init_loan(slot:usize,p:*std::num::imp::bignum::Big64x20,k:lifetime_t)
 nonghost_callers_only
 req ds_dragon_init_loan_pending(slot,p,k) &*& p != 0 &*& [1/2]ref_initialized(p) &*& lifetime_token(k);
 ens ds_dragon_init_loan_pending(slot,0,'static) &*& ref_initialized(p);
{
 open ds_dragon_init_loan_pending(slot,p,k);
 end_lifetime(k);
 borrow_end(k,scaledp(1/2,ref_initialized_(p)));
 open scaledp(1/2,ref_initialized_(p))();
 open [1/2]ref_initialized_::<std::num::imp::bignum::Big64x20>(p)();
 merge_fractions ref_initialized::<std::num::imp::bignum::Big64x20>(p);
 close ds_dragon_init_loan_pending(slot,0,'static);
}
@*/

/*@
lem ds_dragon_finish_byte_write(t:thread_id_t,p:*MaybeUninit<u8>,n:usize,index:usize,old:list<MaybeUninit<u8>>,value:u8)
 req 0 <= index &*& index < n &*& n == length(old) &*&
     p[..index] |-> take(index,old) &*& *(p+index) |-> MaybeUninit::new(value) &*&
     (p+index+1)[..n-index-1] |-> drop(index+1,old) &*& foreach(old,own::<MaybeUninit<u8>>(t)) &*&
     forall(take(index,old),ds_initialized) == true;
 ens p[..n] |-> append(take(index,old),cons(MaybeUninit::new(value),drop(index+1,old))) &*&
     foreach(append(take(index,old),cons(MaybeUninit::new(value),drop(index+1,old))),own::<MaybeUninit<u8>>(t)) &*&
     forall(take(index+1,append(take(index,old),cons(MaybeUninit::new(value),drop(index+1,old)))),ds_initialized) == true;
{
 close array(p+index,n-index,cons(MaybeUninit::new(value),drop(index+1,old)));
 if index == 0 { open array(p,0,_); } else { array_join(p); }
 close u8_own(t,value);
 close std::mem::MaybeUninit_own::<u8>()(t,MaybeUninit::new(value));
 close own::<MaybeUninit<u8>>(t)(MaybeUninit::new(value));
 ds_replace_mu_owners(old,t,index,MaybeUninit::new(value));
 ds_initialized_next(old,index,MaybeUninit::new(value));
}
@*/

/*@
pred_ctor ds_shortest_option_frame(p:*std::option::Option<u64>)() = *p |-> ?v;
pred_ctor ds_shortest_ordering_frame(p:*std::cmp::Ordering)() = *p |-> ?v;
pred_ctor ds_shortest_range_frame(p:*std::ops::RangeTo<usize>)() = std::ops::RangeTo_end_::<usize>(p,?v);
@*/
pub fn format_shortest<'a,'d>(
    d: &'d Decoded,
    buf: &'a mut [MaybeUninit<u8>],
) -> (/*digits*/ &'a [u8], /*exp*/ i16)
/*@
req thread_token(?_t) &*& _t == currentThread &*& [?q_a]lifetime_token('a) &*&
    [?f_d](*d |-> ?dv) &*& full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(_t,buf)); @*/
/*@ ens thread_token(_t) &*& [q_a]lifetime_token('a) &*& [f_d](*d |-> dv) &*& <(&'a [u8],i16)>.own(_t,result); @*/
/*@ on_unwind_ens thread_token(_t) &*& [q_a]lifetime_token('a) &*& [f_d](*d |-> dv) &*& full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(_t,buf)); @*/
/*@ unwind_cleanup {
 assert ds_dragon_init_loan_pending(0,?init_p0,?init_k0);
 if init_p0 != 0 { ds_dragon_end_init_loan(0,init_p0,init_k0); }
 open ds_dragon_init_loan_pending(0,0,'static);
 assert ds_dragon_init_loan_pending(1,?init_p1,?init_k1);
 if init_p1 != 0 { ds_dragon_end_init_loan(1,init_p1,init_k1); }
 open ds_dragon_init_loan_pending(1,0,'static);
 assert ds_dragon_init_loan_pending(2,?init_p2,?init_k2);
 if init_p2 != 0 { ds_dragon_end_init_loan(2,init_p2,init_k2); }
 open ds_dragon_init_loan_pending(2,0,'static);
 assert ds_dragon_init_loan_pending(3,?init_p3,?init_k3);
 if init_p3 != 0 { ds_dragon_end_init_loan(3,init_p3,init_k3); }
 open ds_dragon_init_loan_pending(3,0,'static);
 assert ds_dragon_big_pending(0,?read_p0,?read_q0);
 if read_p0 != 0 { ds_dragon_end_big_read(0,read_p0,read_q0); }
 open ds_dragon_big_pending(0,0,0);
 assert ds_dragon_big_pending(1,?read_p1,?read_q1);
 if read_p1 != 0 { ds_dragon_end_big_read(1,read_p1,read_q1); }
 open ds_dragon_big_pending(1,0,0);
 assert ds_dragon_big_pending(2,?read_p2,?read_q2);
 if read_p2 != 0 { ds_dragon_end_big_read(2,read_p2,read_q2); }
 open ds_dragon_big_pending(2,0,0);
 assert ds_dragon_big_pending(3,?read_p3,?read_q3);
 if read_p3 != 0 { ds_dragon_end_big_read(3,read_p3,read_q3); }
 open ds_dragon_big_pending(3,0,0);
 assert ds_dragon_buffer_pending::<'a>(_t,buf,q_a,?cleanup_stage,?cleanup_k,?cleanup_n);
 if cleanup_stage == 2 { ds_dragon_recover_round::<'a>(_t,buf,q_a,cleanup_k,cleanup_n); }
 if cleanup_stage == 0 { open ds_dragon_buffer_pending::<'a>(_t,buf,q_a,0,cleanup_k,cleanup_n); } else {
  open ds_dragon_buffer_pending::<'a>(_t,buf,q_a,1,cleanup_k,0);
  close ds_round_close_input::<'a>(_t,buf,cleanup_k,q_a)();
  produce_lem_ptr_chunk atomic_block(ds_round_close_input::<'a>(_t,buf,cleanup_k,q_a),ds_round_close_output::<'a>(_t,buf,q_a))() {
   ds_close_round_parent_m::<'a>(_t,buf,cleanup_k,q_a);
  } { perform_atomically(); }
  open ds_round_close_output::<'a>(_t,buf,q_a)();
 }
} @*/
/*@ safety_proof {
 open [_]std::num::imp::flt2dec::decoder::Decoded_share('d,_t,d);
 assert [_]exists::<Decoded>(?decoded_value);
 let decoded_fraction=open_frac_borrow('d,std::num::imp::flt2dec::decoder::Decoded_value(d,decoded_value),_q_d);
 open [decoded_fraction]std::num::imp::flt2dec::decoder::Decoded_value(d,decoded_value)();
 let outcome=call();
 close [decoded_fraction]std::num::imp::flt2dec::decoder::Decoded_value(d,decoded_value)();
 close_frac_borrow(decoded_fraction,std::num::imp::flt2dec::decoder::Decoded_value(d,decoded_value));
 match outcome { returning(ret) => {} unwinding => { leak full_borrow('a,slice_full_borrow_content::<MaybeUninit<u8>>(_t,buf)); } }
}
@*/
{
    //@ close ds_dragon_buffer_pending::<'a>(_t,buf,q_a,0,'a,0);
    //@ close ds_dragon_big_pending(0,0,0);
    //@ close ds_dragon_big_pending(1,0,0);
    //@ close ds_dragon_big_pending(2,0,0);
    //@ close ds_dragon_big_pending(3,0,0);
    //@ close ds_dragon_init_loan_pending(0,0,'static);
    //@ close ds_dragon_init_loan_pending(1,0,'static);
    //@ close ds_dragon_init_loan_pending(2,0,'static);
    //@ close ds_dragon_init_loan_pending(3,0,'static);

    // the number `v` to format is known to be:
    // - equal to `mant * 2^exp`;
    // - preceded by `(mant - 2 * minus) * 2^exp` in the original type; and
    // - followed by `(mant + 2 * plus) * 2^exp` in the original type.
    //
    // obviously, `minus` and `plus` cannot be zero. (for infinities, we use out-of-range values.)
    // also we assume that at least one digit is generated, i.e., `mant` cannot be zero too.
    //
    // this also means that any number between `low = (mant - minus) * 2^exp` and
    // `high = (mant + plus) * 2^exp` will map to this exact floating point number,
    // with bounds included when the original mantissa was even (i.e., `!mant_was_odd`).

    assert!(d.mant > 0);
    assert!(d.minus > 0);
    assert!(d.plus > 0);
    assert!(d.mant.checked_add(d.plus).is_some());
    assert!(d.mant.checked_sub(d.minus).is_some());
    assert!(buf.len() >= MAX_SIG_DIGITS);

    // `a.cmp(&b) < rounding` is `if d.inclusive {a <= b} else {a < b}`
    let rounding = if d.inclusive { Ordering::Greater } else { Ordering::Equal };

    // estimate `k_0` from original inputs satisfying `10^(k_0-1) < high <= 10^(k_0+1)`.
    // the tight bound `k` satisfying `10^(k-1) < high <= 10^k` is calculated later.
    let mut k = estimate_scaling_factor(d.mant + d.plus, d.exp);

    // convert `{mant, plus, minus} * 2^exp` into the fractional form so that:
    // - `v = mant / scale`
    // - `low = (mant - minus) / scale`
    // - `high = (mant + plus) / scale`
    let mut mant = Big::from_u64(d.mant);
    let mut minus = Big::from_u64(d.minus);
    let mut plus = Big::from_u64(d.plus);
    let mut scale = Big::from_small(1);
    if d.exp < 0 {
        scale.mul_pow2(-d.exp as usize);
    } else {
        mant.mul_pow2(d.exp as usize);
        minus.mul_pow2(d.exp as usize);
        plus.mul_pow2(d.exp as usize);
    }

    // divide `mant` by `10^k`. now `scale / 10 < mant + plus <= scale * 10`.
    if k >= 0 {
        mul_pow10(&mut scale, k as usize);
    } else {
        mul_pow10(&mut mant, -k as usize);
        mul_pow10(&mut minus, -k as usize);
        mul_pow10(&mut plus, -k as usize);
    }

    // fixup when `mant + plus > scale` (or `>=`).
    // we are not actually modifying `scale`, since we can skip the initial multiplication instead.
    // now `scale < mant + plus <= scale * 10` and we are ready to generate digits.
    //
    // note that `d[0]` *can* be zero, when `scale - plus < mant < scale`.
    // in this case rounding-up condition (`up` below) will be triggered immediately.
    if {
    //@ let read_scale=ds_dragon_begin_big_read(0,&scale);
    let scale_receiver=&scale;
    //@ let scale_receiver_k=ds_dragon_begin_init_loan(0,read_scale);
    //@ let read_mant=ds_dragon_begin_big_read(1,&mant);
    let mut computed=mant.clone();
    //@ ds_dragon_end_big_read(1,&mant,read_mant);
    //@ let read_plus=ds_dragon_begin_big_read(1,&plus);
    let selected=scale_receiver.cmp({
        let added=computed.add(&plus);
        //@ ds_dragon_end_big_read(1,&plus,read_plus);
        //@ let read_added=ds_dragon_begin_big_read(1,added);
        &*added
    }) < rounding;
    //@ ds_dragon_end_init_loan(0,read_scale,scale_receiver_k);
    //@ ds_dragon_end_big_read(0,&scale,read_scale);
    //@ assert ds_dragon_big_pending(1,?added_parent,?added_child);
    //@ ds_dragon_end_big_read(1,added_parent,added_child);
    selected
} {
        // equivalent to scaling `scale` by 10
        k += 1;
    } else {
        mant.mul_small(10);
        minus.mul_small(10);
        plus.mul_small(10);
    }

    // cache `(2, 4, 8) * scale` for digit generation.
    //@ let read_scale_cache2=ds_dragon_begin_big_read(0,&scale);
    let mut scale2 = scale.clone();
    //@ ds_dragon_end_big_read(0,&scale,read_scale_cache2);
    scale2.mul_pow2(1);
    //@ let read_scale_cache4=ds_dragon_begin_big_read(0,&scale);
    let mut scale4 = scale.clone();
    //@ ds_dragon_end_big_read(0,&scale,read_scale_cache4);
    scale4.mul_pow2(2);
    //@ let read_scale_cache8=ds_dragon_begin_big_read(0,&scale);
    let mut scale8 = scale.clone();
    //@ ds_dragon_end_big_read(0,&scale,read_scale_cache8);
    scale8.mul_pow2(3);

    //@ open ds_dragon_buffer_pending::<'a>(_t,buf,q_a,0,'a,0);
    //@ let kstrong=open_full_borrow_strong('a,slice_full_borrow_content::<MaybeUninit<u8>>(_t,buf),q_a);
    //@ open slice_full_borrow_content::<MaybeUninit<u8>>(_t,buf)();
    //@ let p=buf as *MaybeUninit<u8>;
    //@ close ds_dragon_buffer_pending::<'a>(_t,buf,q_a,1,kstrong,0);
    let mut down;
    let mut up;
    let mut i = 0;
    //@ assert std_tuple_2__0_::<&'a [u8],i16>(?return_slot,?return_slot_value);
    //@ assert [1/2]points_to::<std::option::Option<u64>>(?setup_option0,?setup_option_value0);
    //@ close [1/2]ds_shortest_option_frame(setup_option0)();
    //@ assert [1/2]points_to::<std::option::Option<u64>>(?setup_option1,?setup_option_value1);
    //@ open [1/2]ds_shortest_option_frame(setup_option0)();
    //@ close [1/2]ds_shortest_ordering_frame(&rounding)();
    //@ assert [1/2]points_to::<std::cmp::Ordering>(?setup_ordering,?setup_ordering_value);
    //@ open [1/2]ds_shortest_ordering_frame(&rounding)();
    //@ assert std::ops::RangeTo_end_::<usize>(?range_slot0,?range_value0);
    //@ close ds_shortest_range_frame(range_slot0)();
    //@ assert std::ops::RangeTo_end_::<usize>(?range_slot1,?range_value1);
    //@ open ds_shortest_range_frame(range_slot0)();

    //@ assert true;
    /*@ inv array::<MaybeUninit<u8>>(?p,buf.len(),?entry_loop_values) &*& foreach(entry_loop_values,own::<MaybeUninit<u8>>(_t)) &*& i == 0 &*& p == buf as *MaybeUninit<u8> &*& i16::MIN <= k &*& k <= i16::MAX &*& thread_token(_t) &*& lifetime_token(func_lft) &*& [f_d](*d |-> dv) &*&
            [1/2](rounding |-> ?entry_rounding_value) &*&
            [1/2]points_to::<std::option::Option<u64>>(&`$_27`,?entry_setup_option_value0_loop) &*&
            [1/2]points_to::<std::option::Option<u64>>(&`$_34`,?entry_setup_option_value1_loop) &*&
            [1/2]points_to::<std::cmp::Ordering>(&`$_115`,?entry_setup_ordering_value_loop) &*&
            [1/2]points_to_::<std::cmp::Ordering>(&`$_248`,?entry_loop_ordering0_value) &*&
            [1/2]points_to_::<std::cmp::Ordering>(&`$_230`,?entry_loop_ordering1_value) &*&
            std_tuple_2__0_::<u8,&'a mut std::num::imp::bignum::Big64x20>(&`$_188`,?entry_div_slot0) &*&
            std_tuple_2__1_::<u8,&'a mut std::num::imp::bignum::Big64x20>(&`$_188`,?entry_div_slot1) &*&
            struct_std_tuple_2__padding::<u8,&'a mut std::num::imp::bignum::Big64x20>(&`$_188`) &*&
            std::ops::RangeTo_end_::<usize>(&`$_344`,?entry_range_value0_loop) &*&
            std::ops::RangeTo_end_::<usize>(&`$_291`,?entry_range_value1_loop) &*&
            std_tuple_2__0_::<&'a [u8],i16>(&`$_0`,?entry_return_slot0_loop) &*&
            std_tuple_2__1_::<&'a [u8],i16>(&`$_0`,?entry_return_slot1_loop) &*&
            struct_std_tuple_2__padding::<&'a [u8],i16>(&`$_0`) &*&
            std::num::imp::bignum::Big64x20_size(&computed,?entry_setup_computed_size_loop) &*&
            (&(*(&computed)).base as *u64)[..20] |-> ?entry_setup_computed_digits_loop &*&
            std::num::imp::bignum::struct_Big64x20_padding((&computed)) &*&
            std::num::imp::bignum::Big64x20_size_(&computed_up,?entry_loop_computed_size2) &*&
            array_::<u64>(&(*(&computed_up)).base as *u64,20,?entry_loop_computed_digits) &*&
            std::num::imp::bignum::struct_Big64x20_padding((&computed_up)) &*&
            ds_dragon_buffer_pending::<'a>(_t,buf,q_a,1,?kstrong,0) &*&
            slice_ptr_valid::<MaybeUninit<u8>>(p,buf.len()) == true &*&
            0 <= i &*& i <= buf.len() &*& forall(take(i,entry_loop_values),ds_initialized) == true &*&
            ds_dragon_big_pending(0,0,0) &*& ds_dragon_init_loan_pending(0,0,'static) &*& ds_dragon_big_pending(1,0,0) &*& ds_dragon_init_loan_pending(1,0,'static) &*& ds_dragon_big_pending(2,0,0) &*& ds_dragon_init_loan_pending(2,0,'static) &*& ds_dragon_big_pending(3,0,0) &*& ds_dragon_init_loan_pending(3,0,'static) &*&
            mant.size |-> ?entry_mant_size &*& (&mant.base as *u64)[..20] |-> ?entry_mant_digits &*& std::num::imp::bignum::struct_Big64x20_padding(&mant) &*&
            minus.size |-> ?entry_minus_size &*& (&minus.base as *u64)[..20] |-> ?entry_minus_digits &*& std::num::imp::bignum::struct_Big64x20_padding(&minus) &*&
            plus.size |-> ?entry_plus_size &*& (&plus.base as *u64)[..20] |-> ?entry_plus_digits &*& std::num::imp::bignum::struct_Big64x20_padding(&plus) &*&
            scale.size |-> ?entry_scale_size &*& (&scale.base as *u64)[..20] |-> ?entry_scale_digits &*& std::num::imp::bignum::struct_Big64x20_padding(&scale) &*&
            scale2.size |-> ?entry_scale2_size &*& (&scale2.base as *u64)[..20] |-> ?entry_scale2_digits &*& std::num::imp::bignum::struct_Big64x20_padding(&scale2) &*&
            scale4.size |-> ?entry_scale4_size &*& (&scale4.base as *u64)[..20] |-> ?entry_scale4_digits &*& std::num::imp::bignum::struct_Big64x20_padding(&scale4) &*&
            scale8.size |-> ?entry_scale8_size &*& (&scale8.base as *u64)[..20] |-> ?entry_scale8_digits &*& std::num::imp::bignum::struct_Big64x20_padding(&scale8); @*/
    loop {
        /*@ inv thread_token(_t) &*& lifetime_token(func_lft) &*& [f_d](*d |-> dv) &*&
            [1/2](rounding |-> ?rounding_value) &*&
            [1/2]points_to::<std::option::Option<u64>>(&`$_27`,?setup_option_value0_loop) &*&
            [1/2]points_to::<std::option::Option<u64>>(&`$_34`,?setup_option_value1_loop) &*&
            [1/2]points_to::<std::cmp::Ordering>(&`$_115`,?setup_ordering_value_loop) &*&
            std::ops::RangeTo_end_::<usize>(&`$_344`,?range_value0_loop) &*&
            std::ops::RangeTo_end_::<usize>(&`$_291`,?range_value1_loop) &*&
            std_tuple_2__0_::<&'a [u8],i16>(&`$_0`,?return_slot0_loop) &*&
            std_tuple_2__1_::<&'a [u8],i16>(&`$_0`,?return_slot1_loop) &*&
            struct_std_tuple_2__padding::<&'a [u8],i16>(&`$_0`) &*&
            (*(&computed)).size |-> ?setup_computed_size_loop &*&
            (&(*(&computed)).base as *u64)[..20] |-> ?setup_computed_digits_loop &*&
            std::num::imp::bignum::struct_Big64x20_padding((&computed)) &*&
            std::num::imp::bignum::Big64x20_size_((&computed_up),?loop_computed_size2) &*&
            array_::<u64>(&(*(&computed_up)).base as *u64,20,?loop_computed_digits) &*&
            std::num::imp::bignum::struct_Big64x20_padding((&computed_up)) &*&
            ds_dragon_buffer_pending::<'a>(_t,buf,q_a,1,kstrong,0) &*&
            slice_ptr_valid::<MaybeUninit<u8>>(p,buf.len()) == true &*&
            p[..buf.len()] |-> ?loop_values &*& foreach(loop_values,own::<MaybeUninit<u8>>(_t)) &*&
            0 <= i &*& i <= buf.len() &*& forall(take(i,loop_values),ds_initialized) == true &*&
            ds_dragon_big_pending(0,0,0) &*& ds_dragon_init_loan_pending(0,0,'static) &*& ds_dragon_big_pending(1,0,0) &*& ds_dragon_init_loan_pending(1,0,'static) &*& ds_dragon_big_pending(2,0,0) &*& ds_dragon_init_loan_pending(2,0,'static) &*& ds_dragon_big_pending(3,0,0) &*& ds_dragon_init_loan_pending(3,0,'static) &*&
            mant.size |-> ?mant_size &*& (&mant.base as *u64)[..20] |-> ?mant_digits &*& std::num::imp::bignum::struct_Big64x20_padding(&mant) &*&
            minus.size |-> ?minus_size &*& (&minus.base as *u64)[..20] |-> ?minus_digits &*& std::num::imp::bignum::struct_Big64x20_padding(&minus) &*&
            plus.size |-> ?plus_size &*& (&plus.base as *u64)[..20] |-> ?plus_digits &*& std::num::imp::bignum::struct_Big64x20_padding(&plus) &*&
            scale.size |-> ?scale_size &*& (&scale.base as *u64)[..20] |-> ?scale_digits &*& std::num::imp::bignum::struct_Big64x20_padding(&scale) &*&
            scale2.size |-> ?scale2_size &*& (&scale2.base as *u64)[..20] |-> ?scale2_digits &*& std::num::imp::bignum::struct_Big64x20_padding(&scale2) &*&
            scale4.size |-> ?scale4_size &*& (&scale4.base as *u64)[..20] |-> ?scale4_digits &*& std::num::imp::bignum::struct_Big64x20_padding(&scale4) &*&
            scale8.size |-> ?scale8_size &*& (&scale8.base as *u64)[..20] |-> ?scale8_digits &*& std::num::imp::bignum::struct_Big64x20_padding(&scale8); @*/
        // invariants, where `d[0..n-1]` are digits generated so far:
        // - `v = mant / scale * 10^(k-n-1) + d[0..n-1] * 10^(k-n)`
        // - `v - low = minus / scale * 10^(k-n-1)`
        // - `high - v = plus / scale * 10^(k-n-1)`
        // - `(mant + plus) / scale <= 10` (thus `mant / scale < 10`)
        // where `d[i..j]` is a shorthand for `d[i] * 10^(j-i) + ... + d[j-1] * 10 + d[j]`.

        // generate one digit: `d[n] = floor(mant / scale) < 10`.
        //@ let read_scale_digit=ds_dragon_begin_big_read(0,&scale);
        //@ let init_scale_digit=ds_dragon_begin_init_loan(0,read_scale_digit);
        //@ let read_scale2_digit=ds_dragon_begin_big_read(1,&scale2);
        //@ let init_scale2_digit=ds_dragon_begin_init_loan(1,read_scale2_digit);
        //@ let read_scale4_digit=ds_dragon_begin_big_read(2,&scale4);
        //@ let init_scale4_digit=ds_dragon_begin_init_loan(2,read_scale4_digit);
        //@ let read_scale8_digit=ds_dragon_begin_big_read(3,&scale8);
        //@ let init_scale8_digit=ds_dragon_begin_init_loan(3,read_scale8_digit);
        let (d, _) = div_rem_upto_16(&mut mant, &scale, &scale2, &scale4, &scale8);
        //@ ds_dragon_end_init_loan(0,read_scale_digit,init_scale_digit);
        //@ ds_dragon_end_big_read(0,&scale,read_scale_digit);
        //@ ds_dragon_end_init_loan(1,read_scale2_digit,init_scale2_digit);
        //@ ds_dragon_end_big_read(1,&scale2,read_scale2_digit);
        //@ ds_dragon_end_init_loan(2,read_scale4_digit,init_scale4_digit);
        //@ ds_dragon_end_big_read(2,&scale4,read_scale4_digit);
        //@ ds_dragon_end_init_loan(3,read_scale8_digit,init_scale8_digit);
        //@ ds_dragon_end_big_read(3,&scale8,read_scale8_digit);
        debug_assert!(d < 10);
        //@ assert p[..buf.len()] |-> ?digit_before;
        //@ if i < buf.len() { array_split(p,i); open array(p+i,buf.len()-i,drop(i,digit_before)); }
        buf[i] = MaybeUninit::new/*@::<u8>@*/(b'0' + d);
        //@ assert *(p+i) |-> ?written_digit_before;
        //@ assert ds_initialized(written_digit_before) == true;
        //@ drop_n_plus_one(i,digit_before);
        //@ match written_digit_before.inner() { none => {} some(written_byte) => { ds_dragon_finish_byte_write(_t,p,buf.len(),i,digit_before,written_byte); } }
        i += 1;

        // this is a simplified description of the modified Dragon algorithm.
        // many intermediate derivations and completeness arguments are omitted for convenience.
        //
        // start with modified invariants, as we've updated `n`:
        // - `v = mant / scale * 10^(k-n) + d[0..n-1] * 10^(k-n)`
        // - `v - low = minus / scale * 10^(k-n)`
        // - `high - v = plus / scale * 10^(k-n)`
        //
        // assume that `d[0..n-1]` is the shortest representation between `low` and `high`,
        // i.e., `d[0..n-1]` satisfies both of the following but `d[0..n-2]` doesn't:
        // - `low < d[0..n-1] * 10^(k-n) < high` (bijectivity: digits round to `v`); and
        // - `abs(v / 10^(k-n) - d[0..n-1]) <= 1/2` (the last digit is correct).
        //
        // the second condition simplifies to `2 * mant <= scale`.
        // solving invariants in terms of `mant`, `low` and `high` yields
        // a simpler version of the first condition: `-plus < mant < minus`.
        // since `-plus < 0 <= mant`, we have the correct shortest representation
        // when `mant < minus` and `2 * mant <= scale`.
        // (the former becomes `mant <= minus` when the original mantissa is even.)
        //
        // when the second doesn't hold (`2 * mant > scale`), we need to increase the last digit.
        // this is enough for restoring that condition: we already know that
        // the digit generation guarantees `0 <= v / 10^(k-n) - d[0..n-1] < 1`.
        // in this case, the first condition becomes `-plus < mant - scale < minus`.
        // since `mant < scale` after the generation, we have `scale < mant + plus`.
        // (again, this becomes `scale <= mant + plus` when the original mantissa is even.)
        //
        // in short:
        // - stop and round `down` (keep digits as is) when `mant < minus` (or `<=`).
        // - stop and round `up` (increase the last digit) when `scale < mant + plus` (or `<=`).
        // - keep generating otherwise.
        //@ let read_mant_down=ds_dragon_begin_big_read(0,&mant);
        //@ let read_minus_down=ds_dragon_begin_big_read(1,&minus);
        down = mant.cmp(&minus) < rounding;
        //@ ds_dragon_end_big_read(0,&mant,read_mant_down);
        //@ ds_dragon_end_big_read(1,&minus,read_minus_down);
        up = {
    //@ let read_scale_up=ds_dragon_begin_big_read(0,&scale);
    let scale_receiver_up=&scale;
    //@ let scale_receiver_k_up=ds_dragon_begin_init_loan(0,read_scale_up);
    //@ let read_mant_up=ds_dragon_begin_big_read(1,&mant);
    let mut computed_up=mant.clone();
    //@ ds_dragon_end_big_read(1,&mant,read_mant_up);
    //@ let read_plus_up=ds_dragon_begin_big_read(1,&plus);
    let selected_up=scale_receiver_up.cmp({
        let added_up=computed_up.add(&plus);
        //@ ds_dragon_end_big_read(1,&plus,read_plus_up);
        //@ let read_added_up=ds_dragon_begin_big_read(1,added_up);
        &*added_up
    }) < rounding;
    //@ ds_dragon_end_init_loan(0,read_scale_up,scale_receiver_k_up);
    //@ ds_dragon_end_big_read(0,&scale,read_scale_up);
    //@ assert ds_dragon_big_pending(1,?added_parent_up,?added_child_up);
    //@ ds_dragon_end_big_read(1,added_parent_up,added_child_up);
    //@ array_to_array_(&(*added_parent_up).base as *u64);
    selected_up
};
        if down || up {
            break;
        } // we have the shortest representation, proceed to the rounding

        // restore the invariants.
        // this makes the algorithm always terminating: `minus` and `plus` always increases,
        // but `mant` is clipped modulo `scale` and `scale` is fixed.
        mant.mul_small(10);
        minus.mul_small(10);
        plus.mul_small(10);
    }

    // rounding up happens when
    // i) only the rounding-up condition was triggered, or
    // ii) both conditions were triggered and tie breaking prefers rounding up.
    if up && (!down || {
        let scaled=mant.mul_pow2(1);
        //@ let read_mant_round=ds_dragon_begin_big_read(0,scaled);
        //@ let read_scale_round=ds_dragon_begin_big_read(1,&scale);
        let comparison=*scaled >= scale;
        //@ ds_dragon_end_big_read(0,scaled,read_mant_round);
        //@ ds_dragon_end_big_read(1,&scale,read_scale_round);
        comparison
    }) {
        // if rounding up changes the length, the exponent should also change.
        // it seems that this condition is very hard to satisfy (possibly impossible),
        // but we are just being safe and consistent here.
        // SAFETY: we initialized that memory above.
        if let Some(c) = {
            let round_prefix=&mut buf[..i];
            //@ open ds_dragon_buffer_pending::<'a>(_t,buf,q_a,1,kstrong,0);
            //@ assert p[..buf.len()] |-> ?round_before;
            //@ array_split(p,i);
            //@ foreach_split(round_before,own::<MaybeUninit<u8>>(_t),i);
            //@ leak foreach(take(i,round_before),own::<MaybeUninit<u8>>(_t));
            //@ ds_initialized_to_bytes(p,i);
            //@ ds_byte_owners(map(ds_mu_byte,take(i,round_before)),_t);
            //@ std::mem::size_of_MaybeUninit::<u8>();
            //@ align_of_u8();
            //@ div_rem_nonneg_unique((p as *u8) as usize,1,(p as *u8) as usize,0);
            let initialized_prefix=unsafe { round_prefix.assume_init_mut/*@::<u8,'a>@*/() };
            //@ leak foreach(map(ds_mu_byte,take(i,round_before)),own::<u8>(_t));
            //@ close ds_dragon_buffer_pending::<'a>(_t,buf,q_a,2,kstrong,i);
            let rounded=crate::dependency_round_up::round_up_storage__VeriFast_wrapper(initialized_prefix);
            //@ ds_dragon_recover_round::<'a>(_t,buf,q_a,kstrong,i);
            rounded
        } {
            //@ assert p[..buf.len()] |-> ?append_before;
        //@ if i < buf.len() { array_split(p,i); open array(p+i,buf.len()-i,drop(i,append_before)); }
        buf[i] = MaybeUninit::new/*@::<u8>@*/(c);
        //@ assert *(p+i) |-> ?written_append_before;
        //@ assert ds_initialized(written_append_before) == true;
        //@ drop_n_plus_one(i,append_before);
        //@ match written_append_before.inner() { none => {} some(written_byte) => { ds_dragon_finish_byte_write(_t,p,buf.len(),i,append_before,written_byte); } }
            i += 1;
            k += 1;
        }
    }

    // SAFETY: we initialized that memory above.
    //@ open ds_dragon_buffer_pending::<'a>(_t,buf,q_a,1,kstrong,0);
    //@ assert p[..buf.len()] |-> ?final_values;
    //@ array_split(p,i);
    //@ foreach_split(final_values,own::<MaybeUninit<u8>>(_t),i);
    //@ close ds_round_finish_input::<'a>(_t,buf,i,kstrong,q_a,take(i,final_values),drop(i,final_values))();
    /*@
    produce_lem_ptr_chunk atomic_block(ds_round_finish_input::<'a>(_t,buf,i,kstrong,q_a,take(i,final_values),drop(i,final_values)),ds_round_finish_output::<'a>(_t,buf,i,q_a))() {
      ds_finish_round_prefix_m::<'a>(_t,buf,i,kstrong,q_a,take(i,final_values),drop(i,final_values));
    } { perform_atomically(); }
    @*/
    //@ open ds_round_finish_output::<'a>(_t,buf,i,q_a)();
    //@ open ds_dragon_big_pending(0,0,0);
    //@ open ds_dragon_big_pending(1,0,0);
    //@ open ds_dragon_init_loan_pending(0,0,'static);
    //@ open ds_dragon_init_loan_pending(1,0,'static);
    //@ open ds_dragon_init_loan_pending(2,0,'static);
    //@ open ds_dragon_init_loan_pending(3,0,'static);
    //@ open ds_dragon_big_pending(2,0,0);
    //@ open ds_dragon_big_pending(3,0,0);

    let final_digits=unsafe { buf[..i].assume_init_ref/*@::<u8,'a>@*/() };
    //@ close Shared_ref_own::<'a,[u8]>()(_t,final_digits);
    //@ close i16_own(_t,k);
    //@ close_tuple_2_own::<&'a [u8],i16>(_t,std_tuple_2_::<&'a [u8],i16>{0:final_digits,1:k});
    (final_digits,k)
}

}

mod dependency_helpers {
use core::num::imp::diy_float::Fp;

pub fn fp_mul(input: Fp, other: Fp) -> Fp
/*@ req thread_token(?_t) &*& std::num::imp::diy_float::Fp_own(_t,input) &*& std::num::imp::diy_float::Fp_own(_t,other); @*/
/*@ ens thread_token(_t) &*& std::num::imp::diy_float::Fp_own(_t,result); @*/
/*@ on_unwind_ens thread_token(_t); @*/
{
    //@ open std::num::imp::diy_float::Fp_own(_t,input);
    //@ open std::num::imp::diy_float::Fp_own(_t,other);
    let (lo, hi) = input.f.carrying_mul(other.f, 0);
    //@ assert <(u64,u64)>.own(_t,?wide_product);
    //@ open_tuple_2_own::<u64,u64>(_t,wide_product);
    let f = hi + (lo >> 63) /* round */;
    let e = input.e + other.e + 64;
    //@ close std::num::imp::diy_float::Fp_own(_t,std::num::imp::diy_float::Fp { f, e });
    Fp { f, e }
}

pub fn fp_normalize(input: Fp) -> Fp
/*@ req thread_token(?_t) &*& std::num::imp::diy_float::Fp_own(_t,input); @*/
/*@ ens thread_token(_t) &*& std::num::imp::diy_float::Fp_own(_t,result); @*/
/*@ on_unwind_ens thread_token(_t); @*/
{
    //@ open std::num::imp::diy_float::Fp_own(_t,input);
    let lz = input.f.leading_zeros();
    let f = input.f << lz;
    let e = input.e - lz as i16;
    debug_assert!(f >= (1 << 63));
    //@ close std::num::imp::diy_float::Fp_own(_t,std::num::imp::diy_float::Fp { f, e });
    Fp { f, e }
}

/*@
pred normalize_refs_pending(active: bool, lhs: *u64, rhs: *u64, left: *u64, right: *u64) =
    if active { ref_readonly_end_token(lhs, left, 1/2) &*& ref_readonly_end_token(rhs, right, 1/2) } else { true };
@*/

pub fn fp_normalize_to(/*@~mut@*/ input: Fp, e: i16) -> Fp
/*@ req thread_token(?_t) &*& std::num::imp::diy_float::Fp_own(_t,input); @*/
/*@ ens thread_token(_t) &*& std::num::imp::diy_float::Fp_own(_t,result); @*/
/*@ on_unwind_ens thread_token(_t); @*/
/*@ unwind_cleanup {
    assert normalize_refs_pending(?active, ?lhs, ?rhs, ?left_origin, ?right_origin);
    open normalize_refs_pending(active, lhs, rhs, left_origin, right_origin);
    if active { end_ref_readonly(lhs); end_ref_readonly(rhs); close_points_to(&input); }
} @*/
{
    use crate::*;
    //@ close normalize_refs_pending(false, 0 as *u64, 0 as *u64, 0 as *u64, 0 as *u64);
    //@ open std::num::imp::diy_float::Fp_own(_t,input);
    let edelta = input.e - e;
    assert!(edelta >= 0);
    let edelta = edelta as usize;
    //@ open_points_to(&input);
    //@ open normalize_refs_pending(false, 0 as *u64, 0 as *u64, 0 as *u64, 0 as *u64);
    match (&/*@~mut@*/ {
        (input.f << edelta >> edelta)
        /*@ {
            let lhs_ref = precreate_ref::<u64>(&`$_19`);
            init_ref_readonly(lhs_ref, 1/2);
            let rhs_ref = precreate_ref::<u64>(&input.f);
            init_ref_readonly(rhs_ref, 1/2);
            close normalize_refs_pending(true, lhs_ref, rhs_ref, &`$_19`, &input.f);
        } @*/
    }, &input.f) {
        (left_val, right_val) => {
            if !(*left_val == *right_val) {
                let kind = ::core::panicking::AssertKind::Eq;
                ::core::panicking::assert_failed(kind, &*left_val,
                    &*right_val, ::core::option::Option::None);
            }
        }
    }
    //@ assert normalize_refs_pending(true, ?lhs_ref, ?rhs_ref, ?left_origin, ?right_origin);
    //@ open normalize_refs_pending(true, lhs_ref, rhs_ref, left_origin, right_origin);
    //@ end_ref_readonly(lhs_ref);
    //@ end_ref_readonly(rhs_ref);
    //@ close_points_to(&input);
    Fp { f: input.f << edelta, e }
    /*@ { close std::num::imp::diy_float::Fp_own(_t, `$_0`); } @*/
}

pub fn estimate_scaling_factor(mant: u64, exp: i16) -> i16
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
    // 2^(nbits-1) < mant <= 2^nbits if mant > 0
    let nbits = 64 - (mant - 1).leading_zeros() as i64;
    // 1292913986 = floor(2^32 * log_10 2)
    // therefore this always underestimates (or is exact), but not much.
    (((nbits + exp as i64) * 1292913986) >> 32) as i16
}

}

mod dependency_mul_pow10 {
use core::num::imp::bignum::{Big,Digit};
/*@
lem thin_u64_pointer_metadata(p: *u64)
 req true;
 ens strip_pointer_metadata(p as pointer) == p as pointer;
{}
@*/
/*@
pred_ctor de_static_init_input<T>(p: *T)() = [_]ref_initialized(p);
pred_ctor de_static_init_output<T>(p: *T)() =
    [_]ref_initialized(p) &*& [_]frac_borrow('static,ref_initialized_(p)) &*& [_]lifetime_token('static);

lem de_static_init_loan_m<T>(p: *T)
    req atomic_mask(MaskTop) &*& de_static_init_input::<T>(p)();
    ens atomic_mask(MaskTop) &*& de_static_init_output::<T>(p)();
{
    open de_static_init_input::<T>(p)();
    assert [?f]ref_initialized(p);
    close [f/2]ref_initialized_::<T>(p)();
    close scaledp(f/2,ref_initialized_(p))();
    borrow_m('static,scaledp(f/2,ref_initialized_(p)));
    full_borrow_into_frac_m('static,scaledp(f/2,ref_initialized_(p)));
    frac_borrow_implies_scaled('static,f/2,ref_initialized_(p));
    leak borrow_end_token('static,scaledp(f/2,ref_initialized_(p)));
    leak [f/2]ref_initialized(p);
    produce_lifetime_token_static();
    close de_static_init_output::<T>(p)();
}
@*/


/*@
lem de_u64_array_owners(xs: list<u64>, t: thread_id_t)
 req true;
 ens foreach(xs,own::<u64>(t));
{
 match xs { nil => { close foreach(xs,own::<u64>(t)); } cons(h,tail) => { de_u64_array_owners(tail,t); close u64_own(t,h); close own::<u64>(t)(h); close foreach(xs,own::<u64>(t)); } }
}
lem de_big_plain_owner(t: thread_id_t,v: std::num::imp::bignum::Big64x20)
 req true;
 ens std::num::imp::bignum::Big64x20_own(t,v);
{
 de_u64_array_owners(Array_elems(v.base),t);
 close Array_own::<u64,20>()(t,v.base);
 close usize_own(t,v.size); close std::num::imp::bignum::Big64x20_own(t,v);
}
@*/

/*@
pred de_static_u64_cell(p: *u64,v: u64;) = *p |-> v;
lem de_static_u64_array_fraction(t: thread_id_t,p: *u64,n: usize) -> real
 nonghost_callers_only
 req [_]array_share::<u64>('static,t,p,n) &*& 1 <= n &*& n <= 16;
 ens [result]p[..n] |-> ?values &*& 0 < result;
{
 open [_]array_share::<u64>('static,t,p,n);
 open [_]u64_share('static,t,p);
 produce_lifetime_token_static();
 assert [?q]lifetime_token('static);
 let f=open_frac_borrow('static,u64_full_borrow_content(t,p),q);
 open [f]u64_full_borrow_content(t,p)();
 assert [f](*p |-> ?v);
 points_to_limits::<u64>(p);
 leak close_frac_borrow_token(f,u64_full_borrow_content(t,p),q,'static);
 if n == 1 {
  close [f]array::<u64>(p+1,0,nil);
  close [f]array::<u64>(p,n,cons(v,nil));
  return f;
 } else {
  let ft=de_static_u64_array_fraction(t,p+1,n-1);
  assert [ft](p+1)[..n-1] |-> ?tail;
  if f < ft {
   close [f]array::<u64>(p,n,cons(v,tail));
   leak [ft-f]array::<u64>(p+1,n-1,tail);
   return f;
  } else {
   if ft < f {
    close [ft]array::<u64>(p,n,cons(v,tail));
    leak [f-ft](*p |-> v);
   } else {
    assert f == ft;
    close [ft]array::<u64>(p,n,cons(v,tail));
   }
   return ft;
  }
 }
}
@*/


static POW10: [Digit; 10] =
    [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000];
// precalculated arrays of `Digit`s for 5^(2^n).
// FIXME(#162879): these tables have u64 and u32 versions, future versions may be generated by macro.
#[cfg(any(target_pointer_width = "16", target_pointer_width = "32"))]
static POW5TO16: [Digit; 2] = [0x86f26fc1, 0x23];
#[cfg(target_pointer_width = "64")]
static POW5TO16: [Digit; 1] = [0x2386f26fc1];

#[cfg(any(target_pointer_width = "16", target_pointer_width = "32"))]
static POW5TO32: [Digit; 3] = [0x85acef81, 0x2d6d415b, 0x4ee];
#[cfg(target_pointer_width = "64")]
static POW5TO32: [Digit; 2] = [0x2d6d415b85acef81, 0x4ee];

#[cfg(any(target_pointer_width = "16", target_pointer_width = "32"))]
static POW5TO64: [Digit; 5] = [0xbf6a1f01, 0x6e38ed64, 0xdaa797ed, 0xe93ff9f4, 0x184f03];
#[cfg(target_pointer_width = "64")]
static POW5TO64: [Digit; 3] = [0x6e38ed64bf6a1f01, 0xe93ff9f4daa797ed, 0x184f03];

#[cfg(any(target_pointer_width = "16", target_pointer_width = "32"))]
static POW5TO128: [Digit; 10] = [
    0x2e953e01, 0x3df9909, 0xf1538fd, 0x2374e42f, 0xd3cff5ec, 0xc404dc08, 0xbccdb0da, 0xa6337f19,
    0xe91f2603, 0x24e,
];
#[cfg(target_pointer_width = "64")]
static POW5TO128: [Digit; 5] =
    [0x3df99092e953e01, 0x2374e42f0f1538fd, 0xc404dc08d3cff5ec, 0xa6337f19bccdb0da, 0x24ee91f2603];

#[cfg(any(target_pointer_width = "16", target_pointer_width = "32"))]
static POW5TO256: [Digit; 19] = [
    0x982e7c01, 0xbed3875b, 0xd8d99f72, 0x12152f87, 0x6bde50c6, 0xcf4a6e70, 0xd595d80f, 0x26b2716e,
    0xadc666b0, 0x1d153624, 0x3c42d35a, 0x63ff540e, 0xcc5573c0, 0x65f9ef17, 0x55bc28f2, 0x80dcc7f7,
    0xf46eeddc, 0x5fdcefce, 0x553f7,
];
#[cfg(target_pointer_width = "64")]
static POW5TO256: [Digit; 10] = [
    0xbed3875b982e7c01,
    0x12152f87d8d99f72,
    0xcf4a6e706bde50c6,
    0x26b2716ed595d80f,
    0x1d153624adc666b0,
    0x63ff540e3c42d35a,
    0x65f9ef17cc5573c0,
    0x80dcc7f755bc28f2,
    0x5fdcefcef46eeddc,
    0x553f7,
];

#[doc(hidden)]
pub fn mul_pow10<'a>(x: &'a mut Big, n: usize) -> &'a mut Big
/*@ req thread_token(?_t) &*& (*x).size |-> ?size &*& (&(*x).base as *u64)[..20] |-> ?digits &*& std::num::imp::bignum::struct_Big64x20_padding(x); @*/
/*@ ens thread_token(_t) &*& (*x).size |-> ?size2 &*& (&(*x).base as *u64)[..20] |-> ?digits2 &*& std::num::imp::bignum::struct_Big64x20_padding(x) &*& result == x; @*/
/*@ on_unwind_ens thread_token(_t) &*& (*x).size |-> ?size2 &*& (&(*x).base as *u64)[..20] |-> ?digits2 &*& std::num::imp::bignum::struct_Big64x20_padding(x); @*/
/*@ safety_proof {
 open_full_borrow(_q_a,'a,std::num::imp::bignum::Big64x20_full_borrow_content(_t,x));
 open_full_borrow_content::<std::num::imp::bignum::Big64x20>(_t,x);
 leak std::num::imp::bignum::Big64x20_own(_t,?v);
 open_points_to(x);
 let outcome=call();
 close_points_to(x);
 assert *x |-> ?v2;
 de_big_plain_owner(_t,v2);
 close_full_borrow_content::<std::num::imp::bignum::Big64x20>(_t,x);
 close_full_borrow(std::num::imp::bignum::Big64x20_full_borrow_content(_t,x));
 match outcome { returning(ret) => { } unwinding => { leak full_borrow('a,std::num::imp::bignum::Big64x20_full_borrow_content(_t,x)); } }
} @*/

{
    use crate::*;
    debug_assert!(n < 512);
    // Save ourself the left shift for the smallest cases.
    if n < 8 {
        return x.mul_small(POW10[{ (n & 7)
        /*@ {
            let table_1 = `$_16`;
            close de_static_init_input::<[u64;10]>(table_1)();
            produce_lem_ptr_chunk atomic_block(de_static_init_input::<[u64;10]>(table_1),de_static_init_output::<[u64;10]>(table_1))() {
            de_static_init_loan_m::<[u64;10]>(table_1);
            } { perform_atomically(); }
            open de_static_init_output::<[u64;10]>(table_1)();
            open Shared_ref_own::<'static,[u64;10]>()(_t,table_1);
            open [_]static_u64_array10_share('static,_t,table_1);
            let static_fraction_1=de_static_u64_array_fraction(_t,table_1 as *u64,10);
            leak [static_fraction_1](table_1 as *u64)[..10] |-> ?static_values_1;
        } @*/
        }]);
    }
    // Multiply by the powers of 5 and shift the 2s in at the end.
    // This keeps the intermediate products smaller and faster.
    if n & 7 != 0 {
        x.mul_small(POW10[{ (n & 7)
        /*@ {
            let table_2 = `$_29`;
            close de_static_init_input::<[u64;10]>(table_2)();
            produce_lem_ptr_chunk atomic_block(de_static_init_input::<[u64;10]>(table_2),de_static_init_output::<[u64;10]>(table_2))() {
            de_static_init_loan_m::<[u64;10]>(table_2);
            } { perform_atomically(); }
            open de_static_init_output::<[u64;10]>(table_2)();
            open Shared_ref_own::<'static,[u64;10]>()(_t,table_2);
            open [_]static_u64_array10_share('static,_t,table_2);
            let static_fraction_2=de_static_u64_array_fraction(_t,table_2 as *u64,10);
            leak [static_fraction_2](table_2 as *u64)[..10] |-> ?static_values_2;
        } @*/
        }] >> (n & 7));
    }
    if n & 8 != 0 {
        x.mul_small(POW10[{ (8)
        /*@ {
            let table_3 = `$_44`;
            close de_static_init_input::<[u64;10]>(table_3)();
            produce_lem_ptr_chunk atomic_block(de_static_init_input::<[u64;10]>(table_3),de_static_init_output::<[u64;10]>(table_3))() {
            de_static_init_loan_m::<[u64;10]>(table_3);
            } { perform_atomically(); }
            open de_static_init_output::<[u64;10]>(table_3)();
            open Shared_ref_own::<'static,[u64;10]>()(_t,table_3);
            open [_]static_u64_array10_share('static,_t,table_3);
            let static_fraction_3=de_static_u64_array_fraction(_t,table_3 as *u64,10);
            leak [static_fraction_3](table_3 as *u64)[..10] |-> ?static_values_3;
        } @*/
        }] >> 8);
    }
    if n & 16 != 0 {
        x.mul_digits((&POW5TO16)
        /*@ {
            let table_4 = `$_55`;
            close de_static_init_input::<[u64;1]>(table_4)();
            produce_lem_ptr_chunk atomic_block(de_static_init_input::<[u64;1]>(table_4),de_static_init_output::<[u64;1]>(table_4))() {
            de_static_init_loan_m::<[u64;1]>(table_4);
            } { perform_atomically(); }
            open de_static_init_output::<[u64;1]>(table_4)();
            open Shared_ref_own::<'static,[u64;1]>()(_t,table_4);
            open [_]static_u64_array1_share('static,_t,table_4);
            let static_fraction_4=de_static_u64_array_fraction(_t,table_4 as *u64,1);
            thin_u64_pointer_metadata(table_4 as *u64);
            leak [static_fraction_4](table_4 as *u64)[..1] |-> ?static_values_4;
        } @*/,
        );
    }
    if n & 32 != 0 {
        x.mul_digits((&POW5TO32)
        /*@ {
            let table_5 = `$_67`;
            close de_static_init_input::<[u64;2]>(table_5)();
            produce_lem_ptr_chunk atomic_block(de_static_init_input::<[u64;2]>(table_5),de_static_init_output::<[u64;2]>(table_5))() {
            de_static_init_loan_m::<[u64;2]>(table_5);
            } { perform_atomically(); }
            open de_static_init_output::<[u64;2]>(table_5)();
            open Shared_ref_own::<'static,[u64;2]>()(_t,table_5);
            open [_]static_u64_array2_share('static,_t,table_5);
            let static_fraction_5=de_static_u64_array_fraction(_t,table_5 as *u64,2);
            thin_u64_pointer_metadata(table_5 as *u64);
            leak [static_fraction_5](table_5 as *u64)[..2] |-> ?static_values_5;
        } @*/,
        );
    }
    if n & 64 != 0 {
        x.mul_digits((&POW5TO64)
        /*@ {
            let table_6 = `$_79`;
            close de_static_init_input::<[u64;3]>(table_6)();
            produce_lem_ptr_chunk atomic_block(de_static_init_input::<[u64;3]>(table_6),de_static_init_output::<[u64;3]>(table_6))() {
            de_static_init_loan_m::<[u64;3]>(table_6);
            } { perform_atomically(); }
            open de_static_init_output::<[u64;3]>(table_6)();
            open Shared_ref_own::<'static,[u64;3]>()(_t,table_6);
            open [_]static_u64_array3_share('static,_t,table_6);
            let static_fraction_6=de_static_u64_array_fraction(_t,table_6 as *u64,3);
            thin_u64_pointer_metadata(table_6 as *u64);
            leak [static_fraction_6](table_6 as *u64)[..3] |-> ?static_values_6;
        } @*/,
        );
    }
    if n & 128 != 0 {
        x.mul_digits((&POW5TO128)
        /*@ {
            let table_7 = `$_91`;
            close de_static_init_input::<[u64;5]>(table_7)();
            produce_lem_ptr_chunk atomic_block(de_static_init_input::<[u64;5]>(table_7),de_static_init_output::<[u64;5]>(table_7))() {
            de_static_init_loan_m::<[u64;5]>(table_7);
            } { perform_atomically(); }
            open de_static_init_output::<[u64;5]>(table_7)();
            open Shared_ref_own::<'static,[u64;5]>()(_t,table_7);
            open [_]static_u64_array5_share('static,_t,table_7);
            let static_fraction_7=de_static_u64_array_fraction(_t,table_7 as *u64,5);
            thin_u64_pointer_metadata(table_7 as *u64);
            leak [static_fraction_7](table_7 as *u64)[..5] |-> ?static_values_7;
        } @*/,
        );
    }
    if n & 256 != 0 {
        x.mul_digits((&POW5TO256)
        /*@ {
            let table_8 = `$_103`;
            close de_static_init_input::<[u64;10]>(table_8)();
            produce_lem_ptr_chunk atomic_block(de_static_init_input::<[u64;10]>(table_8),de_static_init_output::<[u64;10]>(table_8))() {
            de_static_init_loan_m::<[u64;10]>(table_8);
            } { perform_atomically(); }
            open de_static_init_output::<[u64;10]>(table_8)();
            open Shared_ref_own::<'static,[u64;10]>()(_t,table_8);
            open [_]static_u64_array10_share('static,_t,table_8);
            let static_fraction_8=de_static_u64_array_fraction(_t,table_8 as *u64,10);
            thin_u64_pointer_metadata(table_8 as *u64);
            leak [static_fraction_8](table_8 as *u64)[..10] |-> ?static_values_8;
        } @*/,
        );
    }
    x.mul_pow2(n)
}


}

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
mod dependency_round_up {

//@ use std::option::Option;

fn find_last__VeriFast_wrapper<'r,P>(d: &'r [u8], predicate: P) -> Option<usize>
where P: FnMut(&'r u8) -> bool + Copy,
/*@ req thread_token(?t) &*& [?q]lifetime_token('r) &*& [_]slice_share::<u8>()('r,t,d) &*& <P>.own(t,predicate); @*/
/*@ ens thread_token(t) &*& [q]lifetime_token('r) &*& <std::option::Option<usize>>.own(t,result) &*& match result { Option::None => true, Option::Some(i) => i < d.len() }; @*/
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
        value != b'9'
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
            //@ assert i < d.len();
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


}
