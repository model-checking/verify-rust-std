use core::ptr;

use super::{IsZero, Vec};
use crate::alloc::Allocator;
use crate::raw_vec::RawVec;

/*@
fix present_bytes(bytes: list<option<u8>>) -> list<u8> {
    match bytes {
        nil => nil,
        cons(b, rest) => cons(match b { none => 0, some(value) => value }, present_bytes(rest))
    }
}

lem filled_bytes(bytes: list<option<u8>>, value: u8)
    req forall(bytes, (eq)(some(value))) == true;
    ens bytes == map(some, present_bytes(bytes)) &*& length(present_bytes(bytes)) == length(bytes) &*&
        forall(present_bytes(bytes), (eq)(value)) == true;
{
    match bytes {
        nil => {}
        cons(b, rest) => { filled_bytes(rest, value); }
    }
}

lem zeroed_prefix(bytes: list<option<u8>>, count: usize)
    req 0 <= count &*& count <= length(bytes) &*& forall(bytes, (eq)(some(0 as u8))) == true;
    ens forall(take(count, bytes), (eq)(some(0 as u8))) == true;
{
    match bytes {
        nil => {}
        cons(b, rest) => {
            if count > 0 { zeroed_prefix(rest, count - 1); } else { take_0(bytes); }
        }
    }
}

lem repeated_value(count: nat, value: u8)
    req true;
    ens forall(repeat(count, value), (eq)(value)) == true;
{
    match count {
        zero => {}
        succ(rest) => { repeated_value(rest, value); }
    }
}

lem filled_u8_own(t: thread_id_t, values: list<u8>)
    req true;
    ens foreach(values, own::<u8>(t));
{
    match values {
        nil => { close foreach::<u8>([], own(t)); }
        cons(value, rest) => {
            filled_u8_own(t, rest);
            close u8_own(t, value);
            close own::<u8>(t)(value);
            close foreach(values, own(t));
        }
    }
}

pred filled_u8_vec<A>(t: thread_id_t, v: vec::Vec<u8, A>, count: usize, value: u8) =
    v.len == count &*& raw_vec::RawVec(t, v.buf, ?id, ?p, ?cap) &*&
    count <= cap &*& array_at_lft(id.lft, p, count, ?values) &*&
    forall(values, (eq)(value)) == true &*& array_at_lft_(id.lft, p + count, cap - count, _);

lem filled_u8_vec_to_own<A>(t: thread_id_t, v: vec::Vec<u8, A>)
    req filled_u8_vec(t, v, ?count, ?value);
    ens vec::Vec_own::<u8, A>(t, v) &*& v.len == count;
{
    open filled_u8_vec(t, v, count, value);
    assert raw_vec::RawVec(t, v.buf, ?id, ?p, ?cap);
    assert array_at_lft(id.lft, p, count, ?values);
    assert array_at_lft_(id.lft, p + count, cap - count, ?spare);
    filled_u8_own(t, values);
    array_at_lft_to_array_at_lft_(p);
    vec::join_spare_segments(id.lft, p, count, cap - count, map(some, values), spare);
    take_append_l(count, map(some, values), spare);
    vec::from_raw_buffer(t, v, id, p, cap, values);
}

lem decode_filled_i8(bytes: list<u8>, byte: u8)
    req forall(bytes, (eq)(byte)) == true;
    ens forall(map(std::ch24_decode_i8, bytes), (eq)(std::ch24_decode_i8(byte))) == true;
{
    match bytes {
        nil => {}
        cons(b, rest) => { decode_filled_i8(rest, byte); }
    }
}

lem encode_filled_bytes(bytes: list<u8>, byte: u8)
    req forall(bytes, (eq)(byte)) == true;
    ens forall(map(some, bytes), (eq)(some(byte))) == true;
{
    match bytes {
        nil => {}
        cons(b, rest) => { encode_filled_bytes(rest, byte); }
    }
}

lem decoded_i8_own(t: thread_id_t, values: list<i8>)
    req true;
    ens foreach(values, own::<i8>(t));
{
    match values {
        nil => { close foreach::<i8>([], own(t)); }
        cons(value, rest) => {
            decoded_i8_own(t, rest);
            close i8_own(t, value);
            close own::<i8>(t)(value);
            close foreach(values, own(t));
        }
    }
}

lem decode_i8_storage(k: lifetime_t, t: thread_id_t, p: *i8, n: usize, byte: u8)
    req array_at_lft_(k, p as *u8, n, ?bytes) &*& forall(bytes, (eq)(some(byte))) == true;
    ens array_at_lft(k, p, n, ?values) &*& foreach(values, own(t)) &*&
        forall(values, (eq)(std::ch24_decode_i8(byte))) == true;
{
    std::alloc::Layout_inv(std::alloc::Layout::new::<i8>());
    div_rem_nonneg(p as usize, 1);
    filled_bytes(bytes, byte);
    let values = map(std::ch24_decode_i8, present_bytes(bytes));
    std::ch24_initialized_i8_bytes(present_bytes(bytes));
    u8s_at_lft__to_array_at_lft_(p, n);
    vec::read_initialized_prefix(k, p, n, values);
    decode_filled_i8(present_bytes(bytes), byte);
    decoded_i8_own(t, values);
}

pred filled_i8_vec<A>(t: thread_id_t, v: vec::Vec<i8, A>, count: usize, value: i8) =
    v.len == count &*& raw_vec::RawVec(t, v.buf, ?id, ?p, ?cap) &*& count <= cap &*&
    array_at_lft(id.lft, p, count, ?values) &*& forall(values, (eq)(value)) == true &*&
    foreach(values, own(t)) &*& array_at_lft_(id.lft, p + count, cap - count, _);

lem filled_i8_vec_to_own<A>(t: thread_id_t, v: vec::Vec<i8, A>)
    req filled_i8_vec(t, v, ?count, ?value);
    ens vec::Vec_own::<i8, A>(t, v);
{
    open filled_i8_vec(t, v, count, value);
    assert raw_vec::RawVec(t, v.buf, ?id, ?p, ?cap);
    assert array_at_lft(id.lft, p, count, ?values);
    assert array_at_lft_(id.lft, p + count, cap - count, ?spare);
    array_at_lft_to_array_at_lft_(p);
    vec::join_spare_segments(id.lft, p, count, cap - count, map(some, values), spare);
    take_append_l(count, map(some, values), spare);
    vec::from_raw_buffer(t, v, id, p, cap, values);
}

lem unit_values_own(t: thread_id_t, count: nat)
    req true;
    ens foreach(repeat(count, std_tuple_0_ {}), own::<()>(t));
{
    match count {
        zero => { close foreach::<()>([], own(t)); }
        succ(rest) => {
            unit_values_own(t, rest);
            close_tuple_0_own(t);
            close own::<()>(t)(std_tuple_0_ {});
            close foreach(repeat(count, std_tuple_0_ {}), own(t));
        }
    }
}
@*/

// Specialization trait used for Vec::from_elem
pub(super) trait SpecFromElem: Sized {
    fn from_elem<A: Allocator>(elem: Self, n: usize, alloc: A) -> Vec<Self, A>;
}

impl<T: Clone> SpecFromElem for T {
    default fn from_elem<A: Allocator>(elem: Self, n: usize, alloc: A) -> Vec<Self, A> {
        let mut v = Vec::with_capacity_in(n, alloc);
        v.extend_with(n, elem);
        v
    }
}

impl<T: Clone + IsZero> SpecFromElem for T {
    #[inline]
    default fn from_elem<A: Allocator>(elem: T, n: usize, alloc: A) -> Vec<T, A> {
        if elem.is_zero() {
            return Vec { buf: RawVec::with_capacity_zeroed_in(n, alloc), len: n };
        }
        let mut v = Vec::with_capacity_in(n, alloc);
        v.extend_with(n, elem);
        v
    }
}

impl SpecFromElem for i8 {
    #[inline]
    fn from_elem<A: Allocator>(elem: i8, n: usize, alloc: A) -> Vec<i8, A>
    //@ req thread_token(currentThread) &*& std::alloc::Allocator(currentThread, alloc, _);
    //@ ens thread_token(currentThread) &*& filled_i8_vec(currentThread, result, n, elem);
    //@ on_unwind_ens thread_token(currentThread);
    /*@
    safety_proof {
        std::alloc::open_Allocator_own(alloc);
        leak i8_own(_t, elem);
        leak usize_own(_t, n);
        let outcome = call();
        match outcome {
            returning(r) => { filled_i8_vec_to_own(_t, r); }
            unwinding => {}
        }
    }
    @*/
    {
        unsafe { repeated_i8__VeriFast_wrapper(elem, n, alloc) }
    }
}

fn i8_byte__VeriFast_wrapper(elem: i8) -> u8
//@ req true;
//@ ens result == (if elem < 0 { elem + 256 } else { elem }) &*& std::ch24_decode_i8(result) == elem;
//@ on_unwind_ens false;
//@ assume_correct
{
    elem as u8
}

pub(super) unsafe fn repeated_i8__VeriFast_wrapper<A: Allocator>(elem: i8, n: usize, alloc: A) -> Vec<i8, A>
//@ req thread_token(currentThread) &*& std::alloc::Allocator(currentThread, alloc, _);
//@ ens thread_token(currentThread) &*& filled_i8_vec(currentThread, result, n, elem);
//@ on_unwind_ens thread_token(currentThread);
{
    //@ std::ch24_initialized_i8_bytes([]);
    if elem == 0 {
        let out = Vec { buf: RawVec::with_capacity_zeroed_in(n, alloc), len: n };
        //@ close_points_to(&out, 1/2);
        //@ assert [1/2](*(&out) |-> ?built);
        //@ assert raw_vec::RawVec(currentThread, built.buf, ?id, ?p, ?cap);
        //@ assert array_at_lft_(id.lft, p as *u8, cap, ?bytes);
        //@ array_at_lft__split(p as *u8, n);
        //@ zeroed_prefix(bytes, n);
        //@ decode_i8_storage(id.lft, currentThread, p, n, 0);
        //@ std::alloc::Layout_inv(std::alloc::Layout::new::<i8>());
        //@ div_rem_nonneg((p + n) as usize, 1);
        //@ u8s_at_lft__to_array_at_lft_(p + n, cap - n);
        //@ close filled_i8_vec(currentThread, built, n, elem);
        //@ open_points_to(&out);
        return out;
    }
    let mut v = Vec::with_capacity_in(n, alloc);
    //@ let addr = &v;
    //@ close_points_to(addr);
    //@ assert *addr |-> ?before;
    //@ vec::into_raw_buffer(currentThread, before);
    //@ assert raw_vec::RawVec(currentThread, before.buf, ?id, ?p, ?cap);
    //@ assert foreach(?old_values, own::<i8>(currentThread));
    /*@ match old_values { nil => {} cons(x, xs) => {} } @*/
    //@ open foreach::<i8>([], own(currentThread));
    //@ raw_vec::RawVec_inv2::<i8, A>();
    //@ array_at_lft__split(p, n);
    //@ array_at_lft__to_u8s_at_lft_(p, n);
    //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
    //@ let loan = lifetime_token_trade(func_lft, 1/2, id.lft);
    //@ open_array_at_lft_(p as *u8, loan);
    //@ u8s__to_array_(p, n);
    // The byte fill precedes the length update.
    unsafe {
        ptr::write_bytes(v.as_mut_ptr(), i8_byte__VeriFast_wrapper(elem), n);
        //@ let byte = (if elem < 0 { elem + 256 } else { elem }) as u8;
        //@ close_array_at_lft(p as *u8);
        //@ lifetime_token_trade_back(loan, id.lft);
        //@ repeated_value(nat_of_int(n), byte);
        //@ encode_filled_bytes(repeat(nat_of_int(n), byte), byte);
        //@ array_at_lft_to_array_at_lft_(p as *u8);
        //@ assert array_at_lft_(id.lft, p as *u8, n, ?encoded);
        //@ decode_i8_storage(id.lft, currentThread, p, n, byte);
        //@ assert array_at_lft(id.lft, p, n, ?values);
        /*@ if n == 0 {
            open array_at_lft(id.lft, p, 0, values);
            close array_at_lft::<i8>(id.lft, p, 0, []);
        }
        @*/
        //@ open raw_vec::RawVec(currentThread, before.buf, id, p, cap);
        //@ open raw_vec::RawVecInner(currentThread, before.buf.inner, _, id, _, cap);
        //@ close raw_vec::raw_geometry(before.buf.inner, std::alloc::Layout::new::<i8>());
        //@ close vec::initialized_growth(id.lft, currentThread, p, 0, n, values);
        v.set_len(n);
    }
    //@ assert *addr |-> ?after;
    //@ assert vec::initialized_growth(id.lft, currentThread, p, 0, n, ?values_after);
    //@ open vec::initialized_growth(id.lft, currentThread, p, 0, n, values_after);
    //@ close raw_vec::RawVecInner(currentThread, after.buf.inner, std::alloc::Layout::new::<i8>(), id, p as *u8, cap);
    //@ open raw_vec::raw_geometry(after.buf.inner, std::alloc::Layout::new::<i8>());
    //@ close raw_vec::RawVec(currentThread, after.buf, id, p, cap);
    //@ close filled_i8_vec(currentThread, after, n, elem);
    //@ open_points_to(addr);
    v
}

impl SpecFromElem for u8 {
    #[inline]
    fn from_elem<A: Allocator>(elem: u8, n: usize, alloc: A) -> Vec<u8, A>
    //@ req thread_token(currentThread) &*& std::alloc::Allocator(currentThread, alloc, _);
    //@ ens thread_token(currentThread) &*& filled_u8_vec(currentThread, result, n, elem);
    //@ on_unwind_ens thread_token(currentThread);
    /*@
    safety_proof {
        std::alloc::open_Allocator_own(alloc);
        leak u8_own(_t, elem);
        leak usize_own(_t, n);
        let outcome = call();
        match outcome {
            returning(r) => { filled_u8_vec_to_own(_t, r); }
            unwinding => {}
        }
    }
    @*/
    {
        unsafe { repeated_byte__VeriFast_wrapper(elem, n, alloc) }
    }
}

pub(super) unsafe fn repeated_byte__VeriFast_wrapper<A: Allocator>(elem: u8, n: usize, alloc: A) -> Vec<u8, A>
//@ req thread_token(currentThread) &*& std::alloc::Allocator(currentThread, alloc, _);
//@ ens thread_token(currentThread) &*& filled_u8_vec(currentThread, result, n, elem) &*& vec::logical_cap(result) == n;
//@ on_unwind_ens thread_token(currentThread);
{
    if elem == 0 {
        let out = Vec { buf: RawVec::with_capacity_zeroed_in(n, alloc), len: n };
        //@ close_points_to(&out, 1/2);
        //@ assert [1/2](*(&out) |-> ?built);
        //@ assert raw_vec::RawVec(currentThread, built.buf, ?id, ?p, ?cap);
        //@ open raw_vec::RawVec(currentThread, built.buf, id, p, cap);
        //@ open raw_vec::RawVecInner(currentThread, built.buf.inner, _, id, p, cap);
        //@ assert vec::logical_cap(built) == cap;
        //@ close raw_vec::RawVecInner(currentThread, built.buf.inner, std::alloc::Layout::new::<u8>(), id, p, cap);
        //@ close raw_vec::RawVec(currentThread, built.buf, id, p, cap);
        //@ assert array_at_lft_(id.lft, p, cap, ?bytes);
        //@ array_at_lft__split(p, n);
        //@ assert array_at_lft_(id.lft, p, n, ?first);
        //@ zeroed_prefix(bytes, n);
        //@ filled_bytes(first, 0);
        //@ vec::read_initialized_prefix(id.lft, p, n, present_bytes(first));
        //@ close filled_u8_vec(currentThread, built, n, 0);
        //@ open_points_to(&out);
        return out;
    }
    let mut v = Vec::with_capacity_in(n, alloc);
    //@ let addr = &v;
    //@ close_points_to(addr);
    //@ assert *addr |-> ?before;
    //@ vec::into_raw_buffer(currentThread, before);
    //@ assert raw_vec::RawVec(currentThread, before.buf, ?id, ?p, ?cap);
    //@ assert foreach(?old_values, own::<u8>(currentThread));
    /*@ match old_values { nil => {} cons(x, xs) => {} } @*/
    //@ open foreach::<u8>([], own(currentThread));
    //@ raw_vec::RawVec_inv2::<u8, A>();
    //@ array_at_lft__split(p, n);
    //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
    //@ let loan = lifetime_token_trade(func_lft, 1/2, id.lft);
    //@ open_array_at_lft_(p, loan);
    // ignore-tidy-undocumented-unsafe
    unsafe {
        ptr::write_bytes(v.as_mut_ptr(), elem, n);
        //@ close_array_at_lft(p);
        //@ lifetime_token_trade_back(loan, id.lft);
        /*@ if n > 0 { filled_u8_own(currentThread, repeat(nat_of_int(n), elem)); } @*/
        //@ open raw_vec::RawVec(currentThread, before.buf, id, p, cap);
        //@ open raw_vec::RawVecInner(currentThread, before.buf.inner, _, id, _, cap);
        //@ close raw_vec::raw_geometry(before.buf.inner, std::alloc::Layout::new::<u8>());
        //@ close vec::initialized_growth::<u8>(id.lft, currentThread, p, 0, n, repeat(nat_of_int(n), elem));
        v.set_len(n);
    }
    //@ assert *addr |-> ?after;
    //@ open vec::initialized_growth::<u8>(id.lft, currentThread, p, 0, n, repeat(nat_of_int(n), elem));
    //@ close raw_vec::RawVecInner(currentThread, after.buf.inner, std::alloc::Layout::new::<u8>(), id, p, cap);
    //@ open raw_vec::raw_geometry(after.buf.inner, std::alloc::Layout::new::<u8>());
    //@ close raw_vec::RawVec(currentThread, after.buf, id, p, cap);
    //@ assert array_at_lft(id.lft, p, n, ?values);
    /*@ if n == 0 { open array_at_lft(id.lft, p, 0, values); close array_at_lft(id.lft, p, 0, []); } @*/
    //@ repeated_value(nat_of_int(n), elem);
    /*@ if n > 0 { leak foreach(values, own::<u8>(currentThread)); } @*/
    //@ close filled_u8_vec(currentThread, after, n, elem);
    //@ open_points_to(addr);
    v
}

// A better way would be to implement this for all ZSTs which are `Copy` and have trivial `Clone`
// but the latter cannot be detected currently
impl SpecFromElem for () {
    #[inline]
    fn from_elem<A: Allocator>(_elem: (), n: usize, alloc: A) -> Vec<(), A>
    //@ req thread_token(currentThread) &*& std::alloc::Allocator(currentThread, alloc, _);
    //@ ens thread_token(currentThread) &*& vec::Vec_own::<(), A>(currentThread, result) &*& result.len == n;
    //@ on_unwind_ens thread_token(currentThread);
    /*@
    safety_proof {
        leak usize_own(_t, n);
        std::alloc::open_Allocator_own(alloc);
        call();
    }
    @*/
    {
        unsafe { repeated_unit__VeriFast_wrapper(n, alloc) }
    }
}

pub(super) unsafe fn repeated_unit__VeriFast_wrapper<A: Allocator>(n: usize, alloc: A) -> Vec<(), A>
//@ req thread_token(currentThread) &*& std::alloc::Allocator(currentThread, alloc, _);
//@ ens thread_token(currentThread) &*& vec::Vec_own::<(), A>(currentThread, result) &*& result.len == n;
//@ on_unwind_ens thread_token(currentThread);
{
    //@ std::ch24_initialized_unit_bytes(n);
    let mut v = Vec::with_capacity_in(n, alloc);
    //@ let addr = &v;
    //@ close_points_to(addr);
    //@ assert *addr |-> ?before;
    //@ vec::into_raw_buffer(currentThread, before);
    //@ assert raw_vec::RawVec(currentThread, before.buf, ?id, ?p, ?cap);
    //@ assert foreach(?old_values, own::<()>(currentThread));
    /*@ match old_values { nil => {} cons(x, xs) => {} } @*/
    //@ open foreach::<()>([], own(currentThread));
    //@ raw_vec::RawVec_inv2::<(), A>();
    //@ array_at_lft__split(p, n);
    //@ array_at_lft__to_u8s_at_lft_(p, n);
    //@ assert array_at_lft_(id.lft, p as *u8, 0, ?bytes);
    //@ open array_at_lft_(id.lft, p as *u8, 0, bytes);
    //@ assert bytes == [];
    //@ close array_at_lft_::<u8>(id.lft, p as *u8, 0, []);
    //@ let items = repeat(nat_of_int(n), std_tuple_0_ {});
    //@ u8s_at_lft__to_array_at_lft_::<()>(p, n);
    //@ assert array_at_lft_::<()>(id.lft, p, n, map(some, items));
    //@ vec::read_initialized_prefix(id.lft, p, n, items);
    //@ unit_values_own(currentThread, nat_of_int(n));
    //@ open raw_vec::RawVec(currentThread, before.buf, id, p, cap);
    //@ open raw_vec::RawVecInner(currentThread, before.buf.inner, _, id, _, cap);
    //@ close raw_vec::raw_geometry(before.buf.inner, std::alloc::Layout::new::<()>());
    //@ close vec::initialized_growth(id.lft, currentThread, p, 0, n, items);
    // SAFETY: the unit values require no storage bytes.
    unsafe {
        v.set_len(n);
    }
    //@ assert *addr |-> ?after;
    //@ open vec::initialized_growth(id.lft, currentThread, p, 0, n, items);
    //@ close raw_vec::RawVecInner(currentThread, after.buf.inner, std::alloc::Layout::new::<()>(), id, p as *u8, cap);
    //@ open raw_vec::raw_geometry(after.buf.inner, std::alloc::Layout::new::<()>());
    //@ close raw_vec::RawVec(currentThread, after.buf, id, p, cap);
    //@ array_at_lft_to_array_at_lft_(p);
    //@ assert array_at_lft_(id.lft, p + n, cap - n, ?spare);
    //@ vec::join_spare_segments(id.lft, p, n, cap - n, map(some, items), spare);
    //@ take_append_l(n, map(some, items), spare);
    //@ vec::from_raw_buffer(currentThread, after, id, p, cap, items);
    //@ open_points_to(addr);
    v
}

#[cfg(kani)]
mod verify {
    use core::kani;

    use super::*;
    use crate::alloc::Global;
    use crate::vec::into_iter::verify::{AllocState, MODEL_BYTES, OverAlloc};

    macro_rules! byte_repeat {
        ($check:ident, $ty:ty $(, $negative:expr)?) => {
            fn $check<A: Allocator>(alloc: A) -> bool {
                let elem: $ty = kani::any();
                let n: usize = kani::any();
                kani::assume(n < MODEL_BYTES);
                // Witnesses describe the inputs to the specialization before
                // it creates the symbolic heap object.
                if n <= 16 {
                    kani::cover(n != 0 && elem == 0, "zeroed allocator path");
                    kani::cover(n != 0 && elem != 0, "nonzero byte fill");
                    kani::cover(n == 0, "empty vector needs no allocation");
                    $(kani::cover(n != 0 && elem == $negative, "negative byte fill");)?
                }

                let vec = <$ty as SpecFromElem>::from_elem(elem, n, alloc);
                assert!(vec.len() == n && vec.capacity() == n);
                if n != 0 {
                    let i = kani::any_where(|i: &usize| *i < n);
                    assert!(vec[i] == elem);
                }
                drop(vec);
                n != 0
            }
        };
    }

    byte_repeat!(signed, i8, i8::MIN);
    byte_repeat!(unsigned, u8);

    fn unit<A: Allocator>(alloc: A) {
        let n: usize = kani::any();
        let vec = <() as SpecFromElem>::from_elem((), n, alloc);
        assert!(vec.len() == n && vec.capacity() == usize::MAX);
        kani::cover(n == usize::MAX, "ZST uses the full usize range");
        kani::cover(n == 0, "empty ZST vector");
        drop(vec);
    }

    macro_rules! repeat {
        ($check:ident; $global:ident, $overalloc:ident, $tracked:ident) => {
            #[kani::proof]
            fn $global() {
                $check(Global);
            }

            #[kani::proof]
            fn $overalloc() {
                $check(OverAlloc);
            }

            #[kani::proof]
            fn $tracked() {
                let state = AllocState::default();
                let allocated = $check(state.allocator());
                state.check(allocated);
            }
        };
    }

    repeat!(signed; check_from_elem_i8, check_from_elem_i8_overalloc, check_from_elem_i8_drop_alloc);
    repeat!(unsigned; check_from_elem_u8, check_from_elem_u8_overalloc, check_from_elem_u8_drop_alloc);

    #[kani::proof]
    fn check_from_elem_unit() {
        unit(Global);
    }

    #[kani::proof]
    fn check_from_elem_unit_overalloc() {
        unit(OverAlloc);
    }

    #[kani::proof]
    fn check_from_elem_unit_drop_alloc() {
        let state = AllocState::default();
        unit(state.allocator());
        state.check(false);
    }
}
