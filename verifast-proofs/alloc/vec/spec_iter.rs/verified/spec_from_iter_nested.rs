use core::iter::TrustedLen;
use core::{cmp, ptr};

use super::{SpecExtend, Vec};
use crate::raw_vec::RawVec;

//@ use alloc::Global;
//@ use raw_vec::RawVec_inv;

/// Another specialization trait for Vec::from_iter
/// necessary to manually prioritize overlapping specializations
/// see [`SpecFromIter`](super::SpecFromIter) for details.
pub(super) trait SpecFromIterNested<T, I> {
    fn from_iter(iter: I) -> Self;
}

impl<T, I> SpecFromIterNested<T, I> for Vec<T>
where
    I: Iterator<Item = T>,
{
    default fn from_iter(mut iterator: I) -> Self
    //@ req thread_token(?t) &*& t == currentThread &*& <I>.own(t, iterator);
    //@ ens thread_token(t) &*& <Vec<T, Global>>.own(t, result);
    {
        spec_from_iter_nested_default_body__VeriFast_wrapper(iterator)
    }
}

pub(super) fn spec_from_iter_nested_default_body__VeriFast_wrapper<T, I: Iterator<Item = T>>(
    mut iterator: I,
) -> Vec<T>
//@ req thread_token(?t) &*& t == currentThread &*& <I>.own(t, iterator);
//@ ens thread_token(t) &*& <Vec<T, Global>>.own(t, result);
{
        // Unroll the first iteration, as the vector is going to be
        // expanded on this iteration in every case when the iterable is not
        // empty, but the loop in extend_desugared() is not going to see the
        // vector being full in the few subsequent loop iterations.
        // So we get better branch prediction.
        let mut vector = match crate::iter_next__VeriFast_wrapper(&mut iterator) {
            None => {
                //@ open <std::option::Option<T>>.own(t, _);
                return Vec::new();
            }
            Some(element) => {
                //@ open <std::option::Option<T>>.own(t, _);
                //@ let el = element;
                let lower: usize;
                {
                    //@ let k_sh = begin_lifetime();
                    //@ close_full_borrow_content::<I>(t, &iterator);
                    //@ borrow(k_sh, <I>.full_borrow_content(t, &iterator));
                    //@ produce_type_interp::<I>();
                    //@ share_full_borrow::<I>(k_sh, t, &iterator);
                    //@ let it_ref = precreate_ref(&iterator);
                    //@ init_ref_share::<I>(k_sh, t, it_ref);
                    //@ leak type_interp::<I>();
                    //@ open_frac_borrow(k_sh, ref_initialized_(it_ref), 1/2);
                    //@ open [?f_it]ref_initialized_::<I>(it_ref)();
                    {
                        //@ let_lft 'sh = k_sh;
                        lower = crate::iter_size_hint_lower__VeriFast_wrapper/*@::<T, I, 'sh>@*/(&iterator);
                    }
                    //@ close [f_it]ref_initialized_::<I>(it_ref)();
                    //@ close_frac_borrow(f_it, ref_initialized_(it_ref));
                    //@ end_lifetime(k_sh);
                    //@ borrow_end(k_sh, <I>.full_borrow_content(t, &iterator));
                    //@ open_full_borrow_content::<I>(t, &iterator);
                }
                let initial_capacity =
                    cmp::max(RawVec::<T>::MIN_NON_ZERO_CAP, lower.saturating_add(1));
                let mut vec = Vec::with_capacity(initial_capacity);
                //@ close_points_to(&vec.buf.inner.alloc);
                //@ close_points_to(&vec.buf.inner);
                //@ close_points_to(&vec.buf);
                //@ assert vec.buf |-> ?buf0 &*& vec.len |-> ?len0;
                //@ assert Vec_parts::<T, Global>(t, ?v0, ?alloc_id, ?ptr0, ?cap0, nil);
                //@ open Vec_parts::<T, Global>(t, v0, alloc_id, ptr0, cap0, nil);
                //@ open array_at_lft::<T>(alloc_id.lft, ptr0, 0, nil);
                //@ open foreach(nil, own::<T>(t));
                //@ RawVec_inv::<T, Global>();
                //@ produce_lifetime_token_static();
                //@ assert [?qs]lifetime_token('static);
                //@ assume(lft_of_type::<Global>() == 'static);
                //@ let qa = lifetime_token_trade('static, qs, alloc_id.lft);
                //@ open array_at_lft_(alloc_id.lft, ptr0, cap0, _);
                //@ open_points_to_at_lft_(ptr0, qa);
                // SAFETY: We requested capacity at least 1
                unsafe {
                    ptr::write(vec.as_mut_ptr(), element);
                    //@ close_points_to_at_lft(ptr0);
                    //@ close array_at_lft::<T>(alloc_id.lft, ptr0 + 1, 0, nil);
                    //@ close array_at_lft::<T>(alloc_id.lft, ptr0, 1, [el]);
                    //@ close foreach(nil, own::<T>(t));
                    //@ close own::<T>(t)(el);
                    //@ close foreach([el], own::<T>(t));
                    //@ lifetime_token_trade_back(qa, alloc_id.lft);
                    vec.set_len(1);
                }
                //@ assert vec.buf |-> ?buf1;
                //@ let v1 = Vec::<T, Global> { buf: buf1, len: 1 };
                //@ close Vec_parts::<T, Global>(t, v1, alloc_id, ptr0, cap0, [el]);
                //@ close <Vec<T, Global>>.own(t, v1);
                //@ open_points_to(&vec.buf);
                //@ leak raw_vec::RawVecInner_alloc::<Global>(&vec.buf.inner, _);
                //@ open_points_to(&vec.buf.inner.alloc);
                vec
            }
        };
        // must delegate to spec_extend() since extend() itself delegates
        // to spec_from for empty Vecs
        //@ close_points_to(&vector.buf.inner.alloc);
        //@ close_points_to(&vector.buf.inner);
        //@ close_points_to(&vector.buf);
        crate::spec_extend_call__VeriFast_wrapper(&mut vector, iterator);
        //@ open_points_to(&vector);
        //@ leak raw_vec::RawVecInner_alloc::<Global>(&vector.buf.inner, _);
        //@ open_points_to(&vector.buf.inner.alloc);
        vector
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
