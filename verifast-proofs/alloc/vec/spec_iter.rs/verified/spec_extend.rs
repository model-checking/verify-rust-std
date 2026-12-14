use core::clone::TrivialClone;
use core::iter::TrustedLen;
use core::slice;

use super::{IntoIter, Vec};
use crate::alloc::Allocator;

//@ use alloc::Global;
//@ use into_iter::{IntoIter, IntoIter_non_zst_buf, IntoIter_own_len, IntoIter_own_to_len, IntoIter_raw_buf, IntoIter_share_, IntoIter_share_full};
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
    //@ assert iterator |-> ?it_val;
    /*@ {
    let s_len = IntoIter_own_to_len::<T, A2>(t, it_val);
    open IntoIter_own_len::<T, A2>(t, it_val, s_len);
    assert std::alloc::Allocator(t, it_val.alloc, ?it_alloc_id);
    std::alloc::Allocator_inv::<A2>();
    lifetime_inclusion_trans(flft, lft_of_type::<A2>(), it_alloc_id.lft);
    lifetime_token_trade(flft, 1/2, it_alloc_id.lft);
    assert [?q2]lifetime_token(it_alloc_id.lft);
    if std::mem::size_of::<T>() == 0 {
        open_array_at_lft(it_val.ptr.as_ptr(), q2);
        close exists::<usize>(s_len);
    } else {
        open IntoIter_non_zst_buf::<T, A2>(t, it_val.buf, it_val.cap, it_alloc_id, it_val.ptr, it_val.end, ?adv, ?end_idx, ?it_elems);
        open_array_at_lft(it_val.ptr.as_ptr(), q2);
        close exists::<usize>(s_len);
    }
    } @*/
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
    /*@ {
    assert close_array_at_lft_token(1, ?it_lft, ?s_ptr, ?s_len, ?q2_out);
    array_to_array_(s_ptr);
    close_array_at_lft_(s_ptr);
    lifetime_token_trade_back(q2_out, it_lft);
    if std::mem::size_of::<T>() != 0 {
        array_at_lft__join(it_val.buf.as_ptr());
        array_at_lft__join(it_val.buf.as_ptr());
    } else {
        leak array_at_lft_(it_lft, s_ptr, s_len, _);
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
    close TrivialClone_slice_pre::<T>('a, t, slice);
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

unsafe fn into_iter_as_slice_raw__VeriFast_wrapper<T, A2: Allocator>(it: &IntoIter<T, A2>) -> *const [T]
/*@
req [?f](*it |-> ?it_val) &*& exists::<usize>(?len) &*&
    (if std::mem::size_of::<T>() == 0 {
        it_val.ptr == it_val.buf &*&
        len == std::num::wrapping_sub_usize(it_val.end as usize, it_val.ptr.as_ptr() as usize)
    } else {
        it_val.end == it_val.ptr.as_ptr() + len &*&
        len * std::mem::size_of::<T>() <= isize::MAX
    });
@*/
//@ ens [f](*it |-> it_val) &*& result as *T == it_val.ptr.as_ptr() &*& result.len() == len;
//@ assume_correct
{
    it.as_slice() as _
}
