use core::clone::TrivialClone;
use core::iter::TrustedLen;
use core::slice;

use super::{IntoIter, Vec};
use crate::alloc::Allocator;

//@ use alloc::Global;
//@ use into_iter::{IntoIter, IntoIter_non_zst_buf, IntoIter_raw_buf, IntoIter_share_, IntoIter_share_full};
//@ use trivial_clone_ext::is_TrivialClone;

// Specialization trait used for Vec::extend
pub(super) trait SpecExtend<T, I> {
    fn spec_extend(&mut self, iter: I);
}

impl<T, I, A: Allocator> SpecExtend<T, I> for Vec<T, A>
where
    I: Iterator<Item = T>,
{
    default fn spec_extend(&mut self, iter: I)
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?v0 &*& <Vec<T, A>>.own(t, v0) &*& <I>.own(t, iter);
    //@ ens thread_token(t) &*& *self |-> ?v1 &*& <Vec<T, A>>.own(t, v1);
    {
        spec_extend_default_body__VeriFast_wrapper(self, iter)
    }
}

pub(super) fn spec_extend_default_body__VeriFast_wrapper<T, I: Iterator<Item = T>, A: Allocator>(
    this: &mut Vec<T, A>,
    iter: I,
)
//@ req thread_token(?t) &*& t == currentThread &*& *this |-> ?v0 &*& <Vec<T, A>>.own(t, v0) &*& <I>.own(t, iter);
//@ ens thread_token(t) &*& *this |-> ?v1 &*& <Vec<T, A>>.own(t, v1);
{
    let r = this.extend_desugared(iter);
    r
}

impl<T, I, A: Allocator> SpecExtend<T, I> for Vec<T, A>
where
    I: TrustedLen<Item = T>,
{
    default fn spec_extend(&mut self, iterator: I) {
        self.extend_trusted(iterator)
    }
}

impl<T, A1: Allocator, A2: Allocator> SpecExtend<T, IntoIter<T, A2>> for Vec<T, A1> {
    fn spec_extend(&mut self, mut iterator: IntoIter<T, A2>)
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?v0 &*& <Vec<T, A1>>.own(t, v0) &*& <IntoIter<T, A2>>.own(t, iterator);
    //@ ens thread_token(t) &*& *self |-> ?v1 &*& <Vec<T, A1>>.own(t, v1);
    {
        spec_extend_into_iter_body__VeriFast_wrapper(self, iterator)
    }
}

pub(super) fn spec_extend_into_iter_body__VeriFast_wrapper<T, A1: Allocator, A2: Allocator>(
    this: &mut Vec<T, A1>,
    mut iterator: IntoIter<T, A2>,
)
//@ req thread_token(?t) &*& t == currentThread &*& *this |-> ?v0 &*& <Vec<T, A1>>.own(t, v0) &*& <IntoIter<T, A2>>.own(t, iterator);
//@ ens thread_token(t) &*& *this |-> ?v1 &*& <Vec<T, A1>>.own(t, v1);
{
    //@ assert lifetime_token(?flft);
    //@ open <Vec<T, A1>>.own(t, v0);
    //@ let it_ref = precreate_ref(&iterator);
    //@ init_ref_readonly(it_ref, 1/2);
    // ignore-tidy-undocumented-unsafe
    //@ close exists::<lifetime_t>(flft);
    //@ close exists::<bool>(false);
    unsafe {
        this.append_elements(into_iter_as_slice_raw__VeriFast_wrapper(&iterator));
    }
    //@ end_ref_readonly(it_ref);
    //@ merge_fractions points_to(&iterator, _);
    //@ close <Vec<T, A1>>.own(t, *this);
    //@ assert iterator |-> ?it_val;
    //@ open IntoIter_opened_rest::<T, A2>(t, it_val, flft, 1/2, ?s_ptr, ?s_len, ?it_alloc_id, ?q2_out);
    //@ array_to_array_(s_ptr);
    //@ close_array_at_lft_(s_ptr);
    //@ lifetime_token_trade_back(q2_out, it_alloc_id.lft);
    /*@ {
    if std::mem::size_of::<T>() != 0 {
        array_at_lft__join(it_val.buf.as_ptr());
        array_at_lft__join(it_val.buf.as_ptr());
    } else {
        leak array_at_lft_(it_alloc_id.lft, s_ptr, s_len, _);
    }
    close IntoIter_raw_buf::<T, A2>(t, it_val);
    } @*/
    //@ open_points_to(&iterator);
    iterator.forget_remaining_elements_and_dealloc();
    //@ close_points_to(&iterator);
}

impl<'a, T: 'a, I, A: Allocator> SpecExtend<&'a T, I> for Vec<T, A>
where
    I: Iterator<Item = &'a T>,
    T: Clone,
{
    default fn spec_extend(&mut self, iterator: I) {
        self.spec_extend(iterator.cloned())
    }
}

impl<'a, T: 'a, A: Allocator> SpecExtend<&'a T, slice::Iter<'a, T>> for Vec<T, A>
where
    T: TrivialClone,
{
    fn spec_extend(&mut self, mut iterator: slice::Iter<'a, T>)
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?v0 &*& <Vec<T, A>>.own(t, v0) &*& <std::slice::Iter<'a, T>>.own(t, iterator) &*& [?qa]lifetime_token('a);
    //@ ens thread_token(t) &*& *self |-> ?v1 &*& <Vec<T, A>>.own(t, v1) &*& [qa]lifetime_token('a);
    {
        // Rust's `where T: TrivialClone` bound guarantees `T` implements `unsafe trait TrivialClone`
        // (VeriFast 26.10 does not expose non-`Send`/`Sync` trait bounds in ghost logic).
        //@ assume(is_TrivialClone(typeid(T)) == true);
        unsafe { spec_extend_slice_body__VeriFast_wrapper/*@::<'a, T, A, 'a>@*/(self, iterator) }
    }
}

pub(super) unsafe fn spec_extend_slice_body__VeriFast_wrapper<'a, T: 'a + TrivialClone, A: Allocator>(
    this: &mut Vec<T, A>,
    mut iterator: slice::Iter<'a, T>,
)
//@ req thread_token(?t) &*& t == currentThread &*& is_TrivialClone(typeid(T)) == true &*& *this |-> ?v0 &*& <Vec<T, A>>.own(t, v0) &*& <std::slice::Iter<'a, T>>.own(t, iterator) &*& [?qa]lifetime_token('a);
//@ ens thread_token(t) &*& *this |-> ?v1 &*& <Vec<T, A>>.own(t, v1) &*& [qa]lifetime_token('a);
{
    //@ assert lifetime_token(?flft);
    //@ let it_ref = precreate_ref(&iterator);
    //@ init_ref_readonly(it_ref, 1/2);
    let slice = unsafe { slice_iter_as_slice__VeriFast_wrapper/*@::<T, 'a, 'a>@*/(&iterator) };
    //@ end_ref_readonly(it_ref);
    //@ merge_fractions points_to(&iterator, _);
    /*@ {
    leak <std::slice::Iter<'a, T>>.own(t, _);
    open <Vec<T, A>>.own(t, v0);
    close exists::<lifetime_t>(flft);
    close exists::<bool>(true);
    } @*/
    // ignore-tidy-undocumented-unsafe
    unsafe { this.append_elements(slice) };
    //@ close <Vec<T, A>>.own(t, *this);
}

unsafe fn slice_iter_as_slice__VeriFast_wrapper<'a, 'b, T>(it: &'b slice::Iter<'a, T>) -> *const [T]
//@ req thread_token(?t) &*& [?f](*it |-> ?it0) &*& <std::slice::Iter<'a, T>>.own(t, it0);
//@ ens thread_token(t) &*& [f](*it |-> it0) &*& <std::slice::Iter<'a, T>>.own(t, it0) &*& [_](<[T]>.share('a, t, result));
//@ assume_correct
{
    it.as_slice()
}

/*@
pred IntoIter_opened_rest<T, A2>(
    t: thread_id_t,
    it_val: IntoIter<T, A2>,
    flft: lifetime_t,
    q_fn: real,
    s_ptr: *T,
    s_len: usize,
    it_alloc_id: std::alloc::alloc_id_t,
    q2: real
) =
    std::alloc::Allocator(t, it_val.alloc, it_alloc_id) &*&
    it_val.buf.as_ptr() as usize % std::mem::align_of::<T>() == 0 &*&
    pointer_within_limits(it_val.buf.as_ptr()) == true &*&
    0 <= (it_val.end as usize) &*& (it_val.end as usize) <= usize::MAX &*&
    (it_val.end as pointer) == pointer_ctor((it_val.ptr.as_ptr() as pointer).provenance, it_val.end as usize, pointer_metadata_none) &*&
    s_ptr == it_val.ptr.as_ptr() &*&
    (if std::mem::size_of::<T>() == 0 {
        it_val.ptr == it_val.buf &*&
        s_len == std::num::wrapping_sub_usize(it_val.end as usize, it_val.ptr.as_ptr() as usize) &*&
        s_len <= it_val.cap &*&
        (it_val.cap == 0 || it_val.cap == usize::MAX)
    } else {
        it_val.cap * std::mem::size_of::<T>() <= isize::MAX &*&
        array_at_lft_(it_alloc_id.lft, it_val.buf.as_ptr(), ?adv, _) &*&
        array_at_lft_(it_alloc_id.lft, it_val.buf.as_ptr() + adv + s_len, it_val.cap - adv - s_len, _) &*&
        0 <= adv &*& adv + s_len <= it_val.cap &*&
        it_val.ptr.as_ptr() == it_val.buf.as_ptr() + adv &*&
        it_val.end == it_val.buf.as_ptr() + adv + s_len &*&
        (if it_val.cap == 0 {
            true
        } else {
            std::alloc::Layout::new::<T>().repeat(it_val.cap) == some(pair(?allocLayout, ?stride)) &*&
            std::alloc::alloc_block_in(it_alloc_id, it_val.buf.as_ptr() as *u8, allocLayout)
        })
    }) &*&
    close_lifetime_trade_token(q2, it_alloc_id.lft, q_fn, flft) &*&
    close_array_at_lft_token(1, it_alloc_id.lft, s_ptr, s_len, q2);
@*/

unsafe fn into_iter_as_slice_raw__VeriFast_wrapper<T, A2: Allocator>(it: &IntoIter<T, A2>) -> *const [T]
/*@
req thread_token(?t) &*& [?f](*it |-> ?it_val) &*& <IntoIter<T, A2>>.own(t, it_val) &*&
    [?q_fn]lifetime_token(?flft) &*& lifetime_inclusion(flft, lft_of_type::<A2>()) == true;
@*/
/*@
ens thread_token(t) &*& [f](*it |-> it_val) &*&
    [q_fn/2]lifetime_token(flft) &*&
    IntoIter_opened_rest::<T, A2>(t, it_val, flft, q_fn/2, result as *T, result.len(), ?it_alloc_id, ?q2) &*&
    (result as *T)[..result.len()] |-> ?it_elems &*&
    foreach(it_elems, own::<T>(t));
@*/
//@ assume_correct
{
    it.as_slice() as _
}
