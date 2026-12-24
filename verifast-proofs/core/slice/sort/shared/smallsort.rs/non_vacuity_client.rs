//! Client contract checks exercising Challenge 8 verification contracts with zero `assume`.
//!
//! 1. Constructs and closes `StrictWeakOrder::<i32>(i32_lt)` from scratch inside every
//!    ordering-dependent `i32` client function (`client_prove_i32_lt_is_strict_weak_order`,
//!    `client_insertion_sort_shift_left_i32`, `client_sort4_stable_i32`, and
//!    `client_trait_preconditions_non_vacuous`), proving irreflexivity, transitivity, and
//!    negative transitivity with zero axioms and zero `StrictWeakOrder` preconditions in any
//!    client (`client_has_efficient_in_place_swap` tests the size heuristic and uses no ordering).
//! 2. Calls the directly callable public / pub(crate) targets (`has_efficient_in_place_swap`,
//!    `insertion_sort_shift_left`, `sort4_stable`) under `lt_opt = none` (non-unwinding
//!    UB-freedom for arbitrary safe `FnMut`) and under `lt_opt = some(i32_lt)` parameterized
//!    only by the abstract `IsPureComparator` hypothesis (deriving concrete `<=` and `is_perm`).
//! 3. Verifies the concrete `i32` arithmetic bounds used by the trait-method preconditions
//!    (`size_of::<i32>() == 4 <= usize::MAX / 48`, `v.len() <= usize::MAX - 16`) with zero
//!    `assume` statements (note: the three trait `small_sort` methods themselves are not
//!    invoked directly here; their contracts are checked in `verified/` and `verified_default/`).

use crate::mem::MaybeUninit;
use crate::slice::sort::shared::smallsort::{
    has_efficient_in_place_swap, insertion_sort_shift_left, sort4_stable,
};

/*@
fix i32_lt(a: i32, b: i32) -> bool { a < b }

lem i32_lt_irrefl(x: i32)
    req true;
    ens i32_lt(x, x) == false;
{
    assert i32_lt(x, x) == false;
}

lem i32_lt_trans(x: i32, y: i32, z: i32)
    req i32_lt(x, y) == true &*& i32_lt(y, z) == true;
    ens i32_lt(x, z) == true;
{
    assert i32_lt(x, z) == true;
}

lem i32_lt_neg_trans(x: i32, y: i32, z: i32)
    req i32_lt(x, y) == false &*& i32_lt(y, z) == false;
    ens i32_lt(x, z) == false;
{
    assert i32_lt(x, z) == false;
}

@*/

pub fn client_prove_i32_lt_is_strict_weak_order(a: i32, b: i32, c: i32) -> bool
//@ req true;
//@ ens result == (!(a < b && b < c) || (a < c && !(c < a)));
{
    if a < b && b < c {
        /*@ produce_lem_ptr_chunk swo_irrefl_lem<i32>(i32_lt)(x) { i32_lt_irrefl(x); }; @*/
        /*@ produce_lem_ptr_chunk swo_trans_lem<i32>(i32_lt)(x, y, z) { i32_lt_trans(x, y, z); }; @*/
        /*@ produce_lem_ptr_chunk swo_neg_trans_lem<i32>(i32_lt)(x, y, z) { i32_lt_neg_trans(x, y, z); }; @*/
        /*@ {
            close StrictWeakOrder::<i32>(i32_lt);
            swo_trans::<i32>(i32_lt, a, b, c);
            swo_asym::<i32>(i32_lt, a, c);
            leak StrictWeakOrder::<i32>(i32_lt);
        } @*/
        a < c && !(c < a)
    } else {
        true
    }
}

pub fn client_has_efficient_in_place_swap() -> bool
//@ req true;
//@ ens result == true;
{
    let small = has_efficient_in_place_swap::<i32>();
    let large = has_efficient_in_place_swap::<u128>();
    small && !large
}

pub unsafe fn client_insertion_sort_shift_left_i32<F: FnMut(&i32, &i32) -> bool>(
    v: &mut [i32],
    is_less: &mut F,
)
/*@
req thread_token(?t) &*& t == currentThread &*&
    v.len() >= 2 &*&
    (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> ?vs0 &*&
    foreach(vs0, own::<i32>(t)) &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0) &*&
    IsPureComparator::<i32, F>(f0, i32_lt);
@*/
/*@
ens thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<i32>(t)) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    IsPureComparator::<i32, F>(f1, i32_lt) &*&
    sorted_by(i32_lt, vs1) == true &*& is_perm(vs1, vs0) == true &*&
    nth(0, vs1) <= nth(1, vs1);
@*/
{
    /*@ produce_lem_ptr_chunk swo_irrefl_lem<i32>(i32_lt)(x) { i32_lt_irrefl(x); }; @*/
    /*@ produce_lem_ptr_chunk swo_trans_lem<i32>(i32_lt)(x, y, z) { i32_lt_trans(x, y, z); }; @*/
    /*@ produce_lem_ptr_chunk swo_neg_trans_lem<i32>(i32_lt)(x, y, z) { i32_lt_neg_trans(x, y, z); }; @*/
    /*@ {
        close StrictWeakOrder::<i32>(i32_lt);
        close IsLess::<i32, F>(t, f0, some(i32_lt));
        length_take(1, vs0);
        sorted_by_len_le_1(i32_lt, take(1, vs0));
    } @*/
    insertion_sort_shift_left(v, 1, is_less);
    /*@ {
        assert (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> ?vs1;
        open IsLess::<i32, F>(t, _, some(i32_lt));
        sorted_by_nth(i32_lt, vs1, 0, 1);
        leak StrictWeakOrder::<i32>(i32_lt);
    } @*/
}

pub fn client_insertion_sort_shift_left_generic<T, F: FnMut(&T, &T) -> bool>(
    v: &mut [T],
    is_less: &mut F,
)
/*@
req thread_token(?t) &*& t == currentThread &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs0 &*&
    foreach(vs0, own::<T>(t)) &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0);
@*/
/*@
ens thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<T>(t)) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1);
@*/
/*@
safety_proof {
    call();
}
@*/
{
    if v.len() >= 1 {
        //@ close IsLess::<T, F>(t, f0, none);
        insertion_sort_shift_left(v, 1, is_less);
        //@ open IsLess::<T, F>(t, _, none);
    }
}

pub unsafe fn client_sort4_stable_i32<F: FnMut(&i32, &i32) -> bool>(
    src: *const i32,
    dst: *mut i32,
    is_less: &mut F,
)
/*@
req thread_token(?t) &*& t == currentThread &*&
    src[..4] |-> ?vs0 &*& foreach(vs0, own::<i32>(t)) &*&
    dst[..4] |-?-> _ &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0) &*&
    IsPureComparator::<i32, F>(f0, i32_lt);
@*/
/*@
ens thread_token(t) &*&
    src[..4] |-> vs0 &*&
    dst[..4] |-> ?out &*& foreach(out, own::<i32>(t)) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    IsPureComparator::<i32, F>(f1, i32_lt) &*&
    is_perm(out, vs0) == true &*& sorted_by(i32_lt, out) == true &*&
    nth(0, out) <= nth(1, out) &*& nth(1, out) <= nth(2, out) &*& nth(2, out) <= nth(3, out);
@*/
{
    /*@ produce_lem_ptr_chunk swo_irrefl_lem<i32>(i32_lt)(x) { i32_lt_irrefl(x); }; @*/
    /*@ produce_lem_ptr_chunk swo_trans_lem<i32>(i32_lt)(x, y, z) { i32_lt_trans(x, y, z); }; @*/
    /*@ produce_lem_ptr_chunk swo_neg_trans_lem<i32>(i32_lt)(x, y, z) { i32_lt_neg_trans(x, y, z); }; @*/
    /*@ {
        close StrictWeakOrder::<i32>(i32_lt);
        close IsLess::<i32, F>(t, f0, some(i32_lt));
    } @*/
    unsafe {
        sort4_stable(src, dst, is_less);
    }
    /*@ {
        assert dst[..4] |-> ?out;
        open IsLess::<i32, F>(t, _, some(i32_lt));
        sorted_by_nth(i32_lt, out, 0, 1);
        sorted_by_nth(i32_lt, out, 1, 2);
        sorted_by_nth(i32_lt, out, 2, 3);
        leak StrictWeakOrder::<i32>(i32_lt);
    } @*/
}

pub unsafe fn client_sort4_stable_generic<T, F: FnMut(&T, &T) -> bool>(
    src: *const T,
    dst: *mut T,
    is_less: &mut F,
)
/*@
req thread_token(?t) &*&
    src[..4] |-> ?vs0 &*& foreach(vs0, own::<T>(t)) &*&
    dst[..4] |-?-> _ &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0);
@*/
/*@
ens thread_token(t) &*&
    src[..4] |-> ?vs1 &*&
    dst[..4] |-> ?out &*& foreach(out, own::<T>(t)) &*&
    is_perm(out, vs1) == true &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1);
@*/
{
    //@ close IsLess::<T, F>(t, f0, none);
    unsafe {
        sort4_stable(src, dst, is_less);
    }
    //@ open IsLess::<T, F>(t, _, none);
}

pub unsafe fn client_trait_preconditions_non_vacuous<F: FnMut(&i32, &i32) -> bool>(
    v: &mut [i32],
    scratch: &mut [MaybeUninit<i32>],
    is_less: &mut F,
)
/*@
req thread_token(?t) &*& t == currentThread &*&
    (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> ?vs0 &*&
    foreach(vs0, own::<i32>(t)) &*&
    (strip_pointer_metadata(scratch as pointer) as *std::mem::MaybeUninit<i32>)[..scratch.len()] |-> ?ms0 &*&
    foreach(ms0, own::<std::mem::MaybeUninit<i32>>(t)) &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0) &*&
    IsPureComparator::<i32, F>(f0, i32_lt);
@*/
/*@
ens thread_token(t) &*&
    std::mem::size_of::<i32>() <= usize::MAX / 48 &*&
    v.len() <= usize::MAX - 16 &*&
    (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> vs0 &*&
    foreach(vs0, own::<i32>(t)) &*&
    MuScratch::<i32>(t, strip_pointer_metadata(scratch as pointer) as *i32, scratch.len()) &*&
    *is_less |-> f0 &*& IsLess::<i32, F>(t, f0, some(i32_lt));
@*/
{
    /*@ produce_lem_ptr_chunk swo_irrefl_lem<i32>(i32_lt)(x) { i32_lt_irrefl(x); }; @*/
    /*@ produce_lem_ptr_chunk swo_trans_lem<i32>(i32_lt)(x, y, z) { i32_lt_trans(x, y, z); }; @*/
    /*@ produce_lem_ptr_chunk swo_neg_trans_lem<i32>(i32_lt)(x, y, z) { i32_lt_neg_trans(x, y, z); }; @*/
    /*@ {
        // For any non-ZST type such as `i32` (`size_of::<i32>() == 4`), `array_inv`
        // implies `v.len() * 4 <= isize::MAX`, so `v.len() <= usize::MAX - 16` and
        // `size_of::<i32>() <= usize::MAX / 48` hold unconditionally with zero `assume`.
        assert v.len() * std::mem::size_of::<i32>() <= isize::MAX;
        assert std::mem::size_of::<i32>() == 4;
        assert v.len() <= usize::MAX - 16;
        close MuScratch::<i32>(t, strip_pointer_metadata(scratch as pointer) as *i32, scratch.len());
        close StrictWeakOrder::<i32>(i32_lt);
        close IsLess::<i32, F>(t, f0, some(i32_lt));
    } @*/
}
