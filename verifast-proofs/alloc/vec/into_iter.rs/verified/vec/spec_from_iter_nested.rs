use core::iter::TrustedLen;
use core::{cmp, ptr};

use super::{SpecExtend, Vec};
use crate::raw_vec::RawVec;

/// Another specialization trait for Vec::from_iter
/// necessary to manually prioritize overlapping specializations
/// see [`SpecFromIter`](super::SpecFromIter) for details.
pub(super) trait SpecFromIterNested<T, I> {
    fn from_iter(iter: I) -> Self;
}

// This helper keeps A generic so VeriFast can derive the buffer's live
// allocation token from the allocator's implicit type lifetime.
unsafe fn initialize_first__VeriFast_wrapper<T, A: crate::alloc::Allocator>(
    vector: Vec<T, A>,
    element: T,
) -> Vec<T, A>
/*@
req thread_token(currentThread) &*& <T>.own(currentThread, element) &*&
    vec::Vec_own::<T, A>(currentThread, vector) &*& vector.len == 0 &*& 0 < vec::logical_cap(vector);
@*/
/*@
ens thread_token(currentThread) &*& vec::Vec_own::<T, A>(currentThread, result) &*&
    result.len == 1 &*& result.buf == vector.buf;
@*/
//@ on_unwind_ens false;
{
    let mut seed = vector;
    //@ let addr = &seed;
    //@ close_points_to(addr);
    //@ assert *addr |-> ?empty;
    //@ vec::into_raw_buffer(currentThread, empty);
    //@ assert raw_vec::RawVec(currentThread, empty.buf, ?id, ?p, ?cap);
    //@ raw_vec::RawVec_inv2::<T, A>();
    //@ assert foreach(?values, own::<T>(currentThread));
    /*@ match values { nil => {} cons(x, xs) => {} } @*/
    //@ open foreach::<T>([], own(currentThread));
    //@ array_at_lft__split(p, 1);
    //@ open array_at_lft_(id.lft, p, 1, _);
    //@ open array_at_lft_(id.lft, p + 1, 0, _);
    //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
    //@ let loan = lifetime_token_trade(func_lft, 1/2, id.lft);
    //@ open_points_to_at_lft_(p, loan);
    // SAFETY: The capacity is at least one and the element is initialized first.
    unsafe {
        ptr::write(seed.as_mut_ptr(), element);
        //@ close_points_to_at_lft(p);
        //@ lifetime_token_trade_back(loan, id.lft);
        //@ close array_at_lft::<T>(id.lft, p + 1, 0, []);
        //@ close array_at_lft(id.lft, p, 1, [element]);
        //@ close own::<T>(currentThread)(element);
        //@ close foreach::<T>([], own(currentThread));
        //@ close foreach([element], own(currentThread));
        //@ open raw_vec::RawVec(currentThread, empty.buf, id, p, cap);
        //@ open raw_vec::RawVecInner(currentThread, empty.buf.inner, _, id, _, cap);
        //@ close raw_vec::raw_geometry(empty.buf.inner, std::alloc::Layout::new::<T>());
        //@ close vec::initialized_growth::<T>(id.lft, currentThread, p, 0, 1, [element]);
        seed.set_len(1);
    }
    //@ assert *addr |-> ?filled;
    //@ open vec::initialized_growth::<T>(id.lft, currentThread, p, 0, 1, [element]);
    //@ close raw_vec::RawVecInner(currentThread, filled.buf.inner, std::alloc::Layout::new::<T>(), id, p as *u8, cap);
    //@ open raw_vec::raw_geometry(filled.buf.inner, std::alloc::Layout::new::<T>());
    //@ close raw_vec::RawVec(currentThread, filled.buf, id, p, cap);
    //@ array_at_lft_to_array_at_lft_(p);
    //@ assert array_at_lft_(id.lft, p + 1, cap - 1, ?spare);
    //@ vec::join_spare_segments(id.lft, p, 1, cap - 1, [some(element)], spare);
    //@ take_append_l(1, [some(element)], spare);
    //@ vec::from_raw_buffer(currentThread, filled, id, p, cap, [element]);
    //@ open_points_to(addr);
    seed
}

// Moving the owned vector into this forwarding wrapper keeps its whole local
// slot available to compiler cleanup on both outcomes of generic extension.
fn finish_from_iter__VeriFast_wrapper<T, I>(mut vector: Vec<T>, iterator: I) -> Vec<T>
where
    I: Iterator<Item = T>,
//@ req thread_token(currentThread) &*& vec::Vec_own::<T, alloc::Global>(currentThread, vector) &*& <I>.own(currentThread, iterator);
//@ ens thread_token(currentThread) &*& vec::Vec_own::<T, alloc::Global>(currentThread, result);
//@ on_unwind_ens thread_token(currentThread);
/*@ safety_proof { call(); } @*/
{
    super::spec_extend::extend_default__VeriFast_wrapper(&mut vector, iterator);
    //@ open_points_to(&vector);
    let result = vector;
    //@ close_points_to(&vector);
    result
}

impl<T, I> SpecFromIterNested<T, I> for Vec<T>
where
    I: Iterator<Item = T>,
{
    default fn from_iter(mut iterator: I) -> Self
    //@ req thread_token(currentThread) &*& <I>.own(currentThread, iterator);
    //@ ens thread_token(currentThread) &*& vec::Vec_own::<T, alloc::Global>(currentThread, result);
    //@ on_unwind_ens thread_token(currentThread);
    /*@ safety_proof { call(); } @*/
    {
        // Unroll the first iteration, as the vector is going to be
        // expanded on this iteration in every case when the iterable is not
        // empty, but the loop in extend_desugared() is not going to see the
        // vector being full in the few subsequent loop iterations.
        // So we get better branch prediction.
        let first = iterator.next();
        //@ open <std::option::Option<T>>.own(currentThread, first);
        let mut vector = match first {
            None => return Vec::new(),
            Some(element) => {
                //@ let k = begin_lifetime();
                //@ produce_type_interp::<I>();
                //@ close_full_borrow_content::<I>(currentThread, &iterator);
                //@ borrow(k, (<I>.full_borrow_content)(currentThread, &iterator));
                //@ share_full_borrow::<I>(k, currentThread, &iterator);
                //@ let it_ref = precreate_ref(&iterator);
                //@ init_ref_share::<I>(k, currentThread, it_ref);
                //@ open_frac_borrow(k, ref_initialized_(it_ref), 1/2);
                //@ open [?ref_frac]ref_initialized_::<I>(it_ref)();
                let lower = unsafe { super::size_hint_lower__VeriFast_wrapper(&iterator)/*@~unwind {
                    close [ref_frac]ref_initialized_::<I>(it_ref)();
                    close_frac_borrow(ref_frac, ref_initialized_(it_ref));
                    end_lifetime(k);
                    borrow_end(k, (<I>.full_borrow_content)(currentThread, &iterator));
                    open_full_borrow_content::<I>(currentThread, &iterator);
                    leak type_interp::<I>();
                } @*/ };
                //@ close [ref_frac]ref_initialized_::<I>(it_ref)();
                //@ close_frac_borrow(ref_frac, ref_initialized_(it_ref));
                //@ end_lifetime(k);
                //@ borrow_end(k, (<I>.full_borrow_content)(currentThread, &iterator));
                //@ open_full_borrow_content::<I>(currentThread, &iterator);
                //@ leak type_interp::<I>();
                let initial_capacity = cmp::max(
                    RawVec::<T>::MIN_NON_ZERO_CAP,
                    super::saturating_add_one__VeriFast_wrapper(lower),
                );
                unsafe { initialize_first__VeriFast_wrapper(Vec::with_capacity(initial_capacity), element) }
            }
        };
        // must delegate to spec_extend() since extend() itself delegates
        // to spec_from for empty Vecs
        finish_from_iter__VeriFast_wrapper(vector, iterator)
    }
}

impl<T, I> SpecFromIterNested<T, I> for Vec<T>
where
    I: TrustedLen<Item = T>,
{
    fn from_iter(iterator: I) -> Self {
        let mut vector = match iterator.size_hint() {
            (_, Some(upper)) => Vec::with_capacity(upper),
            // TrustedLen contract guarantees that `size_hint() == (_, None)` means that there
            // are more than `usize::MAX` elements.
            // Since the previous branch would eagerly panic if the capacity is too large
            // (via `with_capacity`) we do the same here.
            _ => panic!("capacity overflow"),
        };
        // reuse extend specialization for TrustedLen
        vector.spec_extend(iterator);
        vector
    }
}
