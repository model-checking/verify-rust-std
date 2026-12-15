use core::mem::ManuallyDrop;
use core::ptr;

use super::{IntoIter, SpecExtend, SpecFromIterNested, Vec};

/*@
lem reuse_collect_storage<T>(t: thread_id_t, id: alloc_id_t, p: *T, n: usize, cap: usize)
    req raw_vec::backing_allocation::<T, alloc::Global>(t, alloc::Global {}, id, p, cap) &*&
        0 <= n &*& n <= cap &*& array_at_lft(id.lft, p, n, ?values) &*& foreach(values, own(t)) &*&
        if std::mem::size_of::<T>() == 0 { true } else { array_at_lft_(id.lft, p + n, cap - n, _) };
    ens vec::fitting_parts_storage(t, alloc::Global {}, p, n, cap,
            cap * std::mem::size_of::<T>(), cap * std::mem::size_of::<T>(), id) &*&
        vec::logical_block(id, p, cap);
{
    open raw_vec::backing_allocation(t, alloc::Global {}, id, p, cap);
    open raw_vec::backing_block(id, p, cap);
    let size = std::mem::size_of::<T>();
    iter_element_layout::<T>();
    mul_mono_l(0, cap, size);
    if size != 0 {
        if cap == 0 {
            open array_at_lft_::<T>(id.lft, p, 0, _);
        } else {
            let element = std::alloc::Layout::new::<T>();
            size_align::<T>();
            assert element.repeat(cap) == some(pair(?layout, size));
            std::alloc::Layout_repeat_some_size_aligned(element, cap);
            std::alloc::Layout_from_size_align_Layout_size_Layout_align(layout);
            array_at_lft__to_u8s_at_lft_(p + n, cap - n);
            close array_at_lft_::<u8>(id.lft, (p + cap) as *u8, 0, []);
        }
    }
    close vec::fitting_parts_storage(t, alloc::Global {}, p, n, cap, cap * size, cap * size, id);
    close vec::logical_block(id, p, cap);
}
@*/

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
    default fn from_iter(iterator: I) -> Self {
        SpecFromIterNested::from_iter(iterator)
    }
}

impl<T> SpecFromIter<T, IntoIter<T>> for Vec<T> {
    fn from_iter(iterator: IntoIter<T>) -> Self
    //@ req thread_token(currentThread) &*& vec::into_iter::iter_contents(currentThread, iterator, ?id, ?front, ?values);
    /*@
    ens thread_token(currentThread) &*& vec::Vec_own::<T, alloc::Global>(currentThread, result) &*&
        result.len == length(values) &*&
        if front == 0 || length(values) >= iterator.cap / 2 {
            result.buf.inner.ptr.as_ptr() as *T == base_ptr(iterator) &*&
                vec::logical_cap(result) == (if std::mem::size_of::<T>() == 0 { usize::MAX } else { iterator.cap })
        } else { true };
    @*/
    /*@
    safety_proof {
        open vec::into_iter::IntoIter_own::<T, alloc::Global>(_t, iterator);
        call();
    }
    @*/
    {
        unsafe { collect_into_vec__VeriFast_wrapper(iterator) }
    }
}

pub(super) unsafe fn collect_into_vec__VeriFast_wrapper<T>(iterator: IntoIter<T>) -> Vec<T>
//@ req thread_token(currentThread) &*& vec::into_iter::iter_contents(currentThread, iterator, ?id, ?front, ?values);
/*@
ens thread_token(currentThread) &*& vec::Vec_own::<T, alloc::Global>(currentThread, result) &*&
    result.len == length(values) &*&
    if front == 0 || length(values) >= iterator.cap / 2 {
        result.buf.inner.ptr.as_ptr() as *T == base_ptr(iterator) &*&
            vec::logical_cap(result) == (if std::mem::size_of::<T>() == 0 { usize::MAX } else { iterator.cap })
    } else { true };
@*/
{
    let mut input = iterator;
    //@ let source_addr = &input;
    //@ close_points_to(source_addr);
    //@ assert *source_addr |-> ?source;
    //@ open vec::into_iter::iter_contents(currentThread, source, id, front, values);
    //@ let count = length(values);
    //@ let base = base_ptr(source);
    //@ let p = front_ptr(source);
    //@ let size = std::mem::size_of::<T>();
    //@ let cap = source.cap;
    //@ iter_lifetime(currentThread, source.alloc, id, base, cap);
    //@ open vec::into_iter::iter_range(source, front, count);
    //@ std::ptr::NonNull_Sized_as_ptr(source.buf);
    //@ std::ptr::NonNull_Sized_as_ptr(source.ptr);
    //@ iter_element_layout::<T>();
    /*@ if size != 0 && front != 0 {
            mul_mono_l(1, front, size);
            assert p as usize == base as usize + front * size;
    } @*/
    // A common case is passing a vector into a function which immediately
    // re-collects into a vector. We can short circuit this if the IntoIter
    // has not been advanced at all.
    // When it has been advanced We can also reuse the memory and move the data to the front.
    // But we only do so when the resulting Vec wouldn't have more unused capacity
    // than creating it through the generic FromIterator implementation would. That limitation
    // is not strictly necessary as Vec's allocation behavior is intentionally unspecified.
    // But it is a conservative choice.
    //@ open_points_to(source_addr);
    let has_advanced = super::into_iter::pointer_ne__VeriFast_wrapper(input.buf.as_ptr(), input.ptr.as_ptr());
    //@ close_points_to(source_addr);
    //@ assert has_advanced == (front != 0);
    //@ close vec::into_iter::iter_range(source, front, count);
    if !has_advanced || {
        //@ open raw_vec::backing_allocation(currentThread, source.alloc, id, base, cap);
        //@ close live_alloc::<alloc::Global>(owned_alloc(currentThread, source.alloc), id);
        //@ let receiver = precreate_ref(source_addr);
        //@ init_ref_readonly(receiver, 1/2);
        //@ split_iter_header(receiver);
        let remaining = unsafe { super::into_iter::iter_len__VeriFast_wrapper(&input) };
        //@ join_iter_header(receiver, 1/2);
        //@ end_ref_readonly(receiver);
        //@ open live_alloc::<alloc::Global>(owned_alloc(currentThread, source.alloc), id);
        //@ close raw_vec::backing_allocation(currentThread, source.alloc, id, base, cap);
        //@ open_points_to(source_addr);
        let allocated = input.cap;
        //@ close_points_to(source_addr);
        remaining >= allocated / 2
    } {
        //@ open_points_to(source_addr);
        let mut it = ManuallyDrop::new(input);
        //@ let addr = &it;
        //@ close_points_to(addr);
        //@ open raw_vec::spare_ranges(id, base, cap, front, front + count);
        //@ open_points_to(addr);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            if has_advanced {
                //@ let src_ref = precreate_ref(addr);
                //@ close_points_to(addr);
                //@ init_ref_readonly(src_ref, 1/2);
                //@ open_points_to(src_ref);
                let src = it.ptr.as_ptr();
                //@ close_points_to(src_ref, 1/2);
                //@ end_ref_readonly(src_ref);
                //@ let dst_ref = precreate_ref(addr);
                //@ init_ref_readonly(dst_ref, 1/2);
                //@ open_points_to(dst_ref);
                let dst = it.buf.as_ptr();
                //@ close_points_to(dst_ref, 1/2);
                //@ end_ref_readonly(dst_ref);
                //@ open raw_vec::backing_allocation(currentThread, source.alloc, id, base, cap);
                //@ close live_alloc::<alloc::Global>(owned_alloc(currentThread, source.alloc), id);
                //@ let size_ref = precreate_ref(addr);
                //@ init_ref_readonly(size_ref, 1/2);
                //@ split_iter_header(size_ref);
                let n = super::into_iter::iter_len__VeriFast_wrapper(&*it);
                //@ join_iter_header(size_ref, 1/2);
                //@ end_ref_readonly(size_ref);
                //@ open live_alloc::<alloc::Global>(owned_alloc(currentThread, source.alloc), id);
                //@ close raw_vec::backing_allocation(currentThread, source.alloc, id, base, cap);
                //@ close exists(id);
                //@ close exists(front);
                super::shift_left__VeriFast_wrapper::<T, crate::alloc::Global>(src, dst, n);
                //@ assert array_at_lft_(id.lft, base + count, front, ?moved);
                //@ assert array_at_lft_(id.lft, p + count, cap - front - count, ?end_spare);
                //@ vec::join_spare_segments(id.lft, base + count, front, cap - front - count, moved, end_spare);
                //@ open_points_to(addr);
            } else {
                /*@ if size != 0 {
                    assert front == 0;
                    open array_at_lft_::<T>(id.lft, base, 0, _);
                } @*/
            }
            //@ close_points_to(addr);
            //@ let buf_ref = precreate_ref(addr);
            //@ init_ref_readonly(buf_ref, 1/2);
            //@ open_points_to(buf_ref);
            let buf = it.buf;
            //@ close_points_to(buf_ref, 1/2);
            //@ end_ref_readonly(buf_ref);
            //@ open raw_vec::backing_allocation(currentThread, source.alloc, id, base, cap);
            //@ close live_alloc::<alloc::Global>(owned_alloc(currentThread, source.alloc), id);
            //@ let len_ref = precreate_ref(addr);
            //@ init_ref_readonly(len_ref, 1/2);
            //@ split_iter_header(len_ref);
            let len = super::into_iter::iter_len__VeriFast_wrapper(&*it);
            //@ join_iter_header(len_ref, 1/2);
            //@ end_ref_readonly(len_ref);
            //@ open live_alloc::<alloc::Global>(owned_alloc(currentThread, source.alloc), id);
            //@ close raw_vec::backing_allocation(currentThread, source.alloc, id, base, cap);
            //@ let cap_ref = precreate_ref(addr);
            //@ init_ref_readonly(cap_ref, 1/2);
            //@ open_points_to(cap_ref);
            let capacity = it.cap;
            //@ close_points_to(cap_ref, 1/2);
            //@ end_ref_readonly(cap_ref);
            //@ open_points_to(addr);
            //@ reuse_collect_storage(currentThread, id, base, count, cap);
            //@ open vec::into_iter::iter_range(source, front, count);
            //@ assert buf == source.buf &*& len == count &*& capacity == cap;
            //@ assert buf.as_ptr() == base;
            return Vec::from_parts(buf, len, capacity);
        }
    }

    let mut vec = Vec::new();
    // must delegate to spec_extend() since extend() itself delegates
    // to spec_from for empty Vecs
    //@ close vec::into_iter::iter_contents(currentThread, source, id, front, values);
    //@ let addr = &vec;
    //@ close_points_to(addr);
    //@ open_points_to(source_addr);
    unsafe { super::spec_extend::append_into_iter__VeriFast_wrapper(&mut vec, input) };
    //@ open_points_to(addr);
    vec
}

#[cfg(kani)]
mod verify {
    use core::kani;
    use core::mem::SizedTypeProperties;
    use core::num::NonZero;

    use super::*;
    use crate::alloc::Global;
    use crate::vec::into_iter::verify::{
        AlignedZst, Elem, LargeElem, Marker, NonPow2, PaddedNiche, Window, marked,
    };

    // Verifies the direct-reuse (`!has_advanced`) path of `SpecFromIter<T, IntoIter<T>>`.
    // The `has_advanced` `ptr::copy` (`memmove`) and `spec_extend` fallback paths are
    // verified polymorphically and unboundedly in `verifast-proofs/alloc/vec/into_iter.rs/`.
    fn collect_unadvanced<T: Elem>() {
        let mut window = Window::arbitrary::<T>();
        if !T::IS_ZST {
            window.front = 0;
        }
        let len = window.len();
        if window.small_witness::<T>() {
            kani::cover(len != 0, "collects a nonempty unadvanced iterator");
            kani::cover(len == 0, "collects an empty unadvanced iterator");
        }
        let marker = Marker::arbitrary::<T>(len);
        let input = marked::<T, _>(window, marker, Global);
        assert!(input.buf == input.ptr);
        let base = input.buf;
        let vec: Vec<T> = input.collect();
        assert!(vec.len() == len && vec.capacity() == window.cap);
        assert!(vec.as_ptr() == base.as_ptr());

        if len != 0 {
            // SAFETY: The checked output length includes the initialized marker slot.
            let element = unsafe { &*vec.as_ptr().add(marker.index) };
            assert!(element.marker() == marker.value);
        }
        drop(vec);
    }

    macro_rules! cases {
        ($($name:ident: $ty:ty),+ $(,)?) => {$(
            #[kani::proof]
            fn $name() {
                collect_unadvanced::<$ty>();
            }
        )+};
    }

    cases! {
        check_from_iter_u8: u8,
        check_from_iter_nonpow2: NonPow2,
        check_from_iter_nonzero: NonZero<u8>,
        check_from_iter_padded: PaddedNiche,
        check_from_iter_large: LargeElem,
        check_from_iter_unit: (),
        check_from_iter_aligned_zst: AlignedZst,
    }
}
