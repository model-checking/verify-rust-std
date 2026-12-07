use core::mem::ManuallyDrop;
use core::ptr;

use super::{IntoIter, SpecExtend, SpecFromIterNested, Vec};

//@ use alloc::Global;
//@ use std::alloc::{Allocator, Layout, alloc_block_in};
//@ use into_iter::{IntoIter, IntoIter_non_zst_buf, IntoIter_own_len, IntoIter_own_to_len};

/// Specialization trait used for Vec::from_iter
///
/// ## The delegation graph:
///
/// ```text
/// +-------------+
/// |FromIterator |
/// +-+-----------+
///   |
///   v
/// +-+---------------------------------+  +---------------------+
/// |SpecFromIter                    +---->+SpecFromIterNested   |
/// |where I:                        |  |  |where I:             |
/// |  Iterator (default)------------+  |  |  Iterator (default) |
/// |  vec::IntoIter                 |  |  |  TrustedLen         |
/// |  InPlaceCollect--(fallback to)-+  |  +---------------------+
/// +-----------------------------------+
/// ```
pub(super) trait SpecFromIter<T, I> {
    fn from_iter(iter: I) -> Self;
}

impl<T, I> SpecFromIter<T, I> for Vec<T>
where
    I: Iterator<Item = T>,
{
    default fn from_iter(iterator: I) -> Self
    //@ req thread_token(?t) &*& t == currentThread &*& <I>.own(t, iterator);
    //@ ens thread_token(t) &*& <Vec<T, Global>>.own(t, result);
    {
        spec_from_iter_default_body__VeriFast_wrapper(iterator)
    }
}

pub(super) fn spec_from_iter_default_body__VeriFast_wrapper<T, I: Iterator<Item = T>>(
    iterator: I,
) -> Vec<T>
//@ req thread_token(?t) &*& t == currentThread &*& <I>.own(t, iterator);
//@ ens thread_token(t) &*& <Vec<T, Global>>.own(t, result);
{
    crate::spec_from_iter_nested_call__VeriFast_wrapper(iterator)
}

impl<T> SpecFromIter<T, IntoIter<T>> for Vec<T> {
    fn from_iter(mut iterator: IntoIter<T>) -> Self
    //@ req thread_token(?t) &*& t == currentThread &*& <IntoIter<T, Global>>.own(t, iterator);
    //@ ens thread_token(t) &*& <Vec<T, Global>>.own(t, result);
    {
        spec_from_iter_into_iter_body__VeriFast_wrapper(iterator)
    }
}

pub(super) fn spec_from_iter_into_iter_body__VeriFast_wrapper<T>(
    mut iterator: IntoIter<T>,
) -> Vec<T>
//@ req thread_token(?t) &*& t == currentThread &*& <IntoIter<T, Global>>.own(t, iterator);
//@ ens thread_token(t) &*& <Vec<T, Global>>.own(t, result);
{
        // A common case is passing a vector into a function which immediately
        // re-collects into a vector. We can short circuit this if the IntoIter
        // has not been advanced at all.
        // When it has been advanced We can also reuse the memory and move the data to the front.
        // But we only do so when the resulting Vec wouldn't have more unused capacity
        // than creating it through the generic FromIterator implementation would. That limitation
        // is not strictly necessary as Vec's allocation behavior is intentionally unspecified.
        // But it is a conservative choice.
        //@ assert iterator |-> ?it_init;
        //@ open_points_to(&iterator);
        //@ let buf_ref = precreate_ref(&iterator.buf);
        //@ init_ref_readonly(buf_ref, 1/2);
        //@ let ptr_ref = precreate_ref(&iterator.ptr);
        //@ init_ref_readonly(ptr_ref, 1/2);
        let has_advanced = unsafe { nonnull_ne__VeriFast_wrapper(&iterator.buf, &iterator.ptr) };
        //@ end_ref_readonly(buf_ref);
        //@ end_ref_readonly(ptr_ref);
        //@ close_points_to(&iterator);
        if !has_advanced || {
            //@ let it_ref = precreate_ref(&iterator);
            //@ init_ref_readonly(it_ref, 1/2);
            let l = unsafe { into_iter_len__VeriFast_wrapper(&iterator) };
            //@ end_ref_readonly(it_ref);
            //@ open_points_to(&iterator);
            let r = l >= iterator.cap / 2;
            //@ close_points_to(&iterator);
            r
        } {
            //@ open_points_to(&iterator);
            let mut it = ManuallyDrop::new(iterator);
            //@ close_points_to(&iterator);
            //@ let it_p = &it as *IntoIter<T, Global>;
            //@ close_points_to(&(*it_p).alloc);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                //@ let len0 = IntoIter_own_to_len::<T, Global>(t, it_init);
                //@ open IntoIter_own_len::<T, Global>(t, it_init, len0);
                //@ assert Allocator(t, it_init.alloc, ?alloc_id);
                //@ std::alloc::Layout_inv(Layout::new::<T>());
                //@ let adv0 = 0;
                //@ let end_idx0 = 0;
                /*@
                if std::mem::size_of::<T>() != 0 {
                    open IntoIter_non_zst_buf::<T, Global>(t, it_init.buf, it_init.cap, alloc_id, it_init.ptr, it_init.end, ?adv_v, ?end_idx_v, ?elems_v);
                    adv0 = adv_v;
                    end_idx0 = end_idx_v;
                }
                @*/
                if has_advanced {
                    //@ assert adv0 > 0;
                    //@ let adv = adv0;
                    //@ let end_idx = end_idx0;
                    //@ assert array_at_lft(alloc_id.lft, it_init.ptr.as_ptr(), end_idx - adv, ?elems);
                    //@ let sz = std::mem::size_of::<T>();
                    //@ let buf_p = it_init.buf.as_ptr();
                    //@ let ptr_p = it_init.ptr.as_ptr();
                    //@ produce_lifetime_token_static();
                    //@ assert [?qs]lifetime_token('static);
                    //@ std::alloc::Allocator_inv();
                    //@ assume(lft_of_type::<Global>() == 'static);
                    //@ let qa = lifetime_token_trade('static, qs, alloc_id.lft);
                    //@ array_at_lft__to_u8s_at_lft_(buf_p, adv);
                    //@ assert array_at_lft_::<u8>(alloc_id.lft, buf_p as *u8, adv * sz, ?front_bs);
                    //@ array_at_lft_to_array_at_lft_(ptr_p);
                    //@ array_at_lft__to_u8s_at_lft_(ptr_p, len0);
                    //@ assert array_at_lft_::<u8>(alloc_id.lft, ptr_p as *u8, len0 * sz, ?src_bs);
                    //@ array_at_lft__join(buf_p as *u8);
                    //@ open_array_at_lft_::<u8>(buf_p as *u8, qa);
                    //@ array__split(buf_p as *u8, adv * sz);
                    //@ take_append_exact(front_bs, src_bs);
                    //@ drop_append_exact(front_bs, src_bs);
                    //@ mul_mono_l(0, len0, sz);
                    //@ mul_mono_l(len0, end_idx, sz);
                    /*@
                    if adv >= len0 {
                        mul_mono_l(len0, adv, sz);
                        array__split(buf_p as *u8, len0 * sz);
                        close exists::<option<isize>>(none);
                    } else {
                        close exists::<option<isize>>(some(-adv));
                    }
                    @*/
                    //@ let r_ptr = precreate_ref(&it);
                    //@ init_ref_readonly(r_ptr, 1/2);
                    let src_p: *const T = into_iter_md_ptr__VeriFast_wrapper(&it).as_ptr();
                    //@ end_ref_readonly(r_ptr);
                    //@ let r_buf = precreate_ref(&it);
                    //@ init_ref_readonly(r_buf, 1/2);
                    let dst_p = into_iter_md_buf__VeriFast_wrapper(&it).as_ptr();
                    //@ end_ref_readonly(r_buf);
                    //@ let md_ref1 = precreate_ref(&it);
                    //@ init_ref_readonly(md_ref1, 1/2);
                    //@ close exists::<usize>(len0);
                    //@ close exists::<pair<usize, usize>>(pair(adv0, end_idx0));
                    let copy_len = into_iter_len_md__VeriFast_wrapper(&it);
                    //@ end_ref_readonly(md_ref1);
                    ptr::copy(src_p, dst_p, copy_len);
                    /*@
                    if adv >= len0 {
                        array__join((buf_p as *u8) + len0 * sz);
                    }
                    @*/
                    //@ assert (buf_p as *u8)[..len0 * sz] |-?-> ?copied_bs;
                    //@ assert ((buf_p as *u8) + len0 * sz)[..adv * sz] |-?-> ?tail_bs;
                    //@ array__join(buf_p as *u8);
                    //@ close_array_at_lft_::<u8>(buf_p as *u8);
                    //@ u8s_at_lft__to_array_at_lft_::<T>(buf_p, end_idx);
                    //@ array_at_lft__split::<T>(buf_p, len0);
                    //@ vals__of_u8s__take::<T>(len0, append(copied_bs, tail_bs), end_idx);
                    //@ take_append_exact(copied_bs, tail_bs);
                    //@ array_at_lft__to_array_at_lft::<T>(buf_p, elems);
                    //@ array_at_lft__join(buf_p + len0);
                    //@ lifetime_token_trade_back(qa, alloc_id.lft);
                } else {
                    /*@
                    if std::mem::size_of::<T>() != 0 {
                        if adv0 > 0 {
                            mul_mono_l(1, adv0, std::mem::size_of::<T>());
                        }
                        assert adv0 == 0;
                        match it_init.buf.as_ptr() as pointer { pointer_ctor(prov, addr, meta) => {} }
                        open array_at_lft_::<T>(alloc_id.lft, it_init.buf.as_ptr(), 0, _);
                    }
                    @*/
                }
                //@ let r_buf2 = precreate_ref(&it);
                //@ init_ref_readonly(r_buf2, 1/2);
                let final_buf = into_iter_md_buf__VeriFast_wrapper(&it);
                //@ end_ref_readonly(r_buf2);
                //@ let md_ref2 = precreate_ref(&it);
                //@ init_ref_readonly(md_ref2, 1/2);
                //@ close exists::<usize>(len0);
                //@ if std::mem::size_of::<T>() != 0 { close exists::<pair<usize, usize>>(pair(adv0, end_idx0)); }
                let final_len = into_iter_len_md__VeriFast_wrapper(&it);
                //@ end_ref_readonly(md_ref2);
                //@ let r_cap2 = precreate_ref(&it);
                //@ init_ref_readonly(r_cap2, 1/2);
                let final_cap = into_iter_md_cap__VeriFast_wrapper(&it);
                //@ end_ref_readonly(r_cap2);
                //@ if it_init.cap > 0 && std::mem::size_of::<T>() > 0 { mul_mono_l(1, it_init.cap, std::mem::size_of::<T>()); }
                //@ leak into_iter::IntoIter_alloc::<T, Global>(it_p, _);
                return Vec::from_parts(final_buf, final_len, final_cap);
            }
        }

        let mut vec = Vec::new();
        //@ close_points_to(&vec.buf.inner.alloc);
        //@ close_points_to(&vec.buf.inner);
        //@ close_points_to(&vec.buf);
        // must delegate to spec_extend() since extend() itself delegates
        // to spec_from for empty Vecs
        //@ open_points_to(&iterator);
        vec_spec_extend_into_iter__VeriFast_wrapper(&mut vec, iterator);
        //@ close_points_to(&iterator);
        //@ open_points_to(&vec);
        //@ leak raw_vec::RawVecInner_alloc::<Global>(&vec.buf.inner, _);
        //@ open_points_to(&vec.buf.inner.alloc);
        vec
}

unsafe fn into_iter_md_ptr__VeriFast_wrapper<T>(it: &ManuallyDrop<IntoIter<T>>) -> core::ptr::NonNull<T>
//@ req [?f](*it |-> ?v) &*& ref_initialized(it as *IntoIter<T, Global>);
//@ ens [f](*it |-> v) &*& ref_initialized(it as *IntoIter<T, Global>) &*& result == v.ptr;
{
    //@ let k = begin_lifetime();
    //@ close ref_initialized_::<IntoIter<T, Global>>(it as *IntoIter<T, Global>)();
    //@ borrow(k, ref_initialized_::<IntoIter<T, Global>>(it as *IntoIter<T, Global>));
    //@ full_borrow_into_frac(k, ref_initialized_::<IntoIter<T, Global>>(it as *IntoIter<T, Global>));
    //@ open_points_to(it);
    let r = it.ptr;
    //@ close_points_to(it, f);
    //@ end_lifetime(k);
    //@ borrow_end(k, ref_initialized_::<IntoIter<T, Global>>(it as *IntoIter<T, Global>));
    //@ open ref_initialized_::<IntoIter<T, Global>>(it as *IntoIter<T, Global>)();
    r
}

unsafe fn into_iter_md_buf__VeriFast_wrapper<T>(it: &ManuallyDrop<IntoIter<T>>) -> core::ptr::NonNull<T>
//@ req [?f](*it |-> ?v) &*& ref_initialized(it as *IntoIter<T, Global>);
//@ ens [f](*it |-> v) &*& ref_initialized(it as *IntoIter<T, Global>) &*& result == v.buf;
{
    //@ let k = begin_lifetime();
    //@ close ref_initialized_::<IntoIter<T, Global>>(it as *IntoIter<T, Global>)();
    //@ borrow(k, ref_initialized_::<IntoIter<T, Global>>(it as *IntoIter<T, Global>));
    //@ full_borrow_into_frac(k, ref_initialized_::<IntoIter<T, Global>>(it as *IntoIter<T, Global>));
    //@ open_points_to(it);
    let r = it.buf;
    //@ close_points_to(it, f);
    //@ end_lifetime(k);
    //@ borrow_end(k, ref_initialized_::<IntoIter<T, Global>>(it as *IntoIter<T, Global>));
    //@ open ref_initialized_::<IntoIter<T, Global>>(it as *IntoIter<T, Global>)();
    r
}

unsafe fn into_iter_md_cap__VeriFast_wrapper<T>(it: &ManuallyDrop<IntoIter<T>>) -> usize
//@ req [?f](*it |-> ?v) &*& ref_initialized(it as *IntoIter<T, Global>);
//@ ens [f](*it |-> v) &*& ref_initialized(it as *IntoIter<T, Global>) &*& result == v.cap;
{
    //@ let k = begin_lifetime();
    //@ close ref_initialized_::<IntoIter<T, Global>>(it as *IntoIter<T, Global>)();
    //@ borrow(k, ref_initialized_::<IntoIter<T, Global>>(it as *IntoIter<T, Global>));
    //@ full_borrow_into_frac(k, ref_initialized_::<IntoIter<T, Global>>(it as *IntoIter<T, Global>));
    //@ open_points_to(it);
    let r = it.cap;
    //@ close_points_to(it, f);
    //@ end_lifetime(k);
    //@ borrow_end(k, ref_initialized_::<IntoIter<T, Global>>(it as *IntoIter<T, Global>));
    //@ open ref_initialized_::<IntoIter<T, Global>>(it as *IntoIter<T, Global>)();
    r
}

unsafe fn nonnull_ne__VeriFast_wrapper<T>(a: &core::ptr::NonNull<T>, b: &core::ptr::NonNull<T>) -> bool
//@ req [?fa](*a |-> ?va) &*& [?fb](*b |-> ?vb);
//@ ens [fa](*a |-> va) &*& [fb](*b |-> vb) &*& result == (va.as_ptr() as usize != vb.as_ptr() as usize);
//@ assume_correct
{
    *a != *b
}

unsafe fn into_iter_len__VeriFast_wrapper<T>(it: &IntoIter<T>) -> usize
//@ req [?f](*it |-> ?v) &*& <IntoIter<T, Global>>.own(?t, v);
//@ ens [f](*it |-> v) &*& <IntoIter<T, Global>>.own(t, v);
//@ assume_correct
{
    it.len()
}

unsafe fn into_iter_len_md__VeriFast_wrapper<T>(it: &ManuallyDrop<IntoIter<T>>) -> usize
/*@
req [?f](*it |-> ?md) &*& exists::<usize>(?len) &*&
    if std::mem::size_of::<T>() == 0 {
        len == std::num::wrapping_sub_usize(md.end as usize, md.ptr.as_ptr() as usize) &*&
        ens [f](*it |-> md) &*& result == len
    } else {
        exists::<pair<usize, usize>>(pair(?adv, ?end_idx)) &*&
        0 <= adv &*& adv <= end_idx &*& end_idx <= md.cap &*&
        len == end_idx - adv &*&
        md.ptr.as_ptr() == md.buf.as_ptr() + adv &*&
        md.end == md.buf.as_ptr() + end_idx &*&
        pointer_within_limits(md.end) == true &*&
        md.cap * std::mem::size_of::<T>() <= isize::MAX &*&
        if md.cap == 0 {
            ens [f](*it |-> md) &*& result == len
        } else {
            Layout::new::<T>().repeat(md.cap) == some(pair(?allocLayout, ?stride)) &*&
            [?f_ab]alloc_block_in(?alloc_id, md.buf.as_ptr() as *u8, allocLayout) &*&
            ens [f](*it |-> md) &*& result == len &*&
                [f_ab]alloc_block_in(alloc_id, md.buf.as_ptr() as *u8, allocLayout)
        }
    };
@*/
//@ ens true;
//@ assume_correct
{
    it.len()
}

fn vec_spec_extend_into_iter__VeriFast_wrapper<T>(vec: &mut Vec<T>, iter: IntoIter<T>)
//@ req thread_token(?t) &*& t == currentThread &*& *vec |-> ?v0 &*& <Vec<T, Global>>.own(t, v0) &*& <IntoIter<T, Global>>.own(t, iter);
//@ ens thread_token(t) &*& *vec |-> ?v1 &*& <Vec<T, Global>>.own(t, v1);
//@ assume_correct
{
    vec.spec_extend(iter)
}
