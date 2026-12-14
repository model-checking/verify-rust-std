use core::clone::TrivialClone;
use core::iter::TrustedLen;
use core::slice;

use super::{IntoIter, Vec};
use crate::alloc::Allocator;

// Specialization trait used for Vec::extend
pub(super) trait SpecExtend<T, I> {
    fn spec_extend(&mut self, iter: I);
}

impl<T, I, A: Allocator> SpecExtend<T, I> for Vec<T, A>
where
    I: Iterator<Item = T>,
{
    default fn spec_extend(&mut self, iter: I)
    /*@
    req thread_token(currentThread) &*& *self |-> ?initial &*&
        vec::Vec_own::<T, A>(currentThread, initial) &*& <I>.own(currentThread, iter);
    @*/
    /*@
    ens thread_token(currentThread) &*& *self |-> ?out &*&
        vec::Vec_own::<T, A>(currentThread, out) &*& initial.len <= out.len;
    @*/
    /*@
    on_unwind_ens thread_token(currentThread) &*& *self |-> ?unwound &*&
        vec::Vec_own::<T, A>(currentThread, unwound) &*& initial.len <= unwound.len;
    @*/
    /*@ safety_proof { call(); } @*/
    {
        self.extend_desugared(iter)
    }
}

// VeriFast resolves the default specialization in its defining module.
// Native refinement inlines this function at the original call site.
pub(super) fn extend_default__VeriFast_wrapper<Element, Input, DestA>(
    vector: &mut Vec<Element, DestA>,
    iterator: Input,
) where
    Input: Iterator<Item = Element>,
    DestA: Allocator,
/*@
req thread_token(currentThread) &*& *vector |-> ?initial &*&
    vec::Vec_own::<Element, DestA>(currentThread, initial) &*& <Input>.own(currentThread, iterator);
@*/
/*@
ens thread_token(currentThread) &*& *vector |-> ?out &*&
    vec::Vec_own::<Element, DestA>(currentThread, out) &*& initial.len <= out.len;
@*/
/*@
on_unwind_ens thread_token(currentThread) &*& *vector |-> ?unwound &*&
    vec::Vec_own::<Element, DestA>(currentThread, unwound) &*& initial.len <= unwound.len;
@*/
/*@ safety_proof { call(); } @*/
{
    <Vec<Element, DestA> as SpecExtend<Element, Input>>::spec_extend(vector, iterator);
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
    fn spec_extend(&mut self, iterator: IntoIter<T, A2>)
    /*@
    req thread_token(currentThread) &*& *self |-> ?initial &*& vec::Vec_own::<T, A1>(currentThread, initial) &*&
        vec::into_iter::iter_contents(currentThread, iterator, ?id, ?front, ?values);
    @*/
    /*@
    ens thread_token(currentThread) &*& *self |-> ?out &*& vec::Vec_own::<T, A1>(currentThread, out) &*&
        out.len == initial.len + length(values);
    @*/
    /*@
    on_unwind_ens thread_token(currentThread) &*& *self |-> ?unwound &*&
        vec::Vec_own::<T, A1>(currentThread, unwound);
    @*/
    /*@
    safety_proof {
        open vec::into_iter::IntoIter_own::<T, A2>(_t, iterator);
        call();
    }
    @*/
    {
        unsafe { append_into_iter__VeriFast_wrapper(self, iterator) }
    }
}

pub(super) unsafe fn append_into_iter__VeriFast_wrapper<T, A1: Allocator, A2: Allocator>(
    target: &mut Vec<T, A1>,
    iterator: IntoIter<T, A2>,
)
/*@
req thread_token(currentThread) &*& *target |-> ?initial &*& vec::Vec_own::<T, A1>(currentThread, initial) &*&
    vec::into_iter::iter_contents(currentThread, iterator, ?id, ?front, ?values);
@*/
/*@
ens thread_token(currentThread) &*& *target |-> ?out &*& vec::Vec_own::<T, A1>(currentThread, out) &*&
    out.len == initial.len + length(values);
@*/
/*@
on_unwind_ens thread_token(currentThread) &*& *target |-> ?unwound &*&
    vec::Vec_own::<T, A1>(currentThread, unwound);
@*/
{
    let mut input = iterator;
    //@ let src_addr = &input;
    //@ close_points_to(src_addr);
    //@ assert *src_addr |-> ?source;
    //@ iter_contents_aligned(currentThread, source, id, front, values);
    //@ open vec::into_iter::iter_contents(currentThread, source, id, front, values);
    //@ let p = front_ptr(source);
    //@ let count = length(values);
    //@ let tid = currentThread;
    //@ vec::initialized_segment_aligned(id.lft, p, values);
    //@ iter_lifetime(currentThread, source.alloc, id, base_ptr(source), source.cap);
    //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A2>(), id.lft);
    //@ let time = begin_lifetime();
    //@ let loan = lifetime_token_trade(func_lft, 1/2, id.lft);
    //@ lifetime_token_inv(id.lft);
    //@ let k = lifetime_intersection(time, id.lft);
    //@ lifetime_intersection_symm(time, id.lft);
    //@ lifetime_inclusion_intersection(id.lft, time);
    /*@
    if loan == 1 {
        close_lifetime_intersection_token(1, time, id.lft);
    } else {
        close_lifetime_intersection_token(loan, time, id.lft);
    }
    @*/
    //@ let elems = iter_elements_at_lft::<T>(id.lft, tid, p, count);
    //@ close iter_elements_at_lft::<T>(id.lft, tid, p, count)();
    //@ borrow(k, elems);
    /*@ {
        pred Prepared() =
            [loan]lifetime_token(k) &*& type_interp::<T>() &*& full_borrow(k, elems) &*&
            lifetime_inclusion(k, id.lft) == true;
        pred Shared() =
            [loan]lifetime_token(k) &*& type_interp::<T>() &*& [_]array_share(k, tid, p, count);
        produce_type_interp::<T>();
        produce_lem_ptr_chunk atomic_block(Prepared, Shared)() {
            open Prepared();
            share_iter_elements(k, id.lft, tid, p, count);
            close Shared();
        } {
            close Prepared();
            perform_atomically();
            open Shared();
        }
        leak type_interp::<T>();
    } @*/
    // ignore-tidy-undocumented-unsafe
    unsafe {
        target.append_elements({
            let slice;
            {
                //@ let_lft 's = k;
                //@ let receiver = precreate_ref(src_addr);
                //@ init_ref_readonly(receiver, 1/2);
                //@ open raw_vec::backing_allocation(tid, source.alloc, id, base_ptr(source), source.cap);
                slice = input.as_slice/*@::<T, A2, 's>@*/() as *const [T];
                //@ close raw_vec::backing_allocation(tid, source.alloc, id, base_ptr(source), source.cap);
                //@ end_ref_readonly(receiver);
            }
            //@ open_lifetime_intersection_token(loan, time, id.lft);
            //@ merge_fractions lifetime_token(time);
            //@ end_lifetime(time);
            //@ close_lifetime_intersection_dead_token(time, id.lft);
            //@ borrow_end(k, elems);
            //@ open iter_elements_at_lft::<T>(id.lft, currentThread, p, count)();
            //@ assert array_at_lft(id.lft, p, count, ?copied);
            /*@
            if count == 0 {
                open array_at_lft(id.lft, p, 0, copied);
                close array_at_lft::<T>(id.lft, p, 0, []);
                open foreach::<T>([], own(currentThread));
            } else {
                open_array_at_lft(p, loan);
            }
            @*/
            //@ close vec::append_source(tid, p, count, vec::append_move(copied, 1), true);
            //@ close exists(vec::append_move(copied, 1));
            slice
        })/*@~unwind {
            assert vec::append_source(tid, p, count, ?recovery_mode, true);
            open vec::append_source(tid, p, count, recovery_mode, true);
            if count != 0 { close_array_at_lft(p); }
            else { close foreach::<T>([], own(tid)); }
            lifetime_token_trade_back(loan, id.lft);
            assert array_at_lft(id.lft, p, count, ?restored);
            close vec::into_iter::iter_contents(tid, source, id, front, restored);
            close vec::into_iter::IntoIter_own::<T, A2>(tid, source);
            open_points_to(src_addr);
        } @*/;
    }
    //@ assert vec::append_source(tid, p, count, ?mode, false);
    //@ open vec::append_source(tid, p, count, mode, false);
    /*@ if count != 0 { close_array_at_lft(p); } @*/
    //@ lifetime_token_trade_back(loan, id.lft);
    //@ assert array_at_lft(id.lft, p, count, ?after_copy);
    //@ array_at_lft_to_array_at_lft_(p);
    //@ close iter_to_deallocate(currentThread, source, id, front, count);
    //@ open_points_to(src_addr);
    input.forget_remaining_elements_and_dealloc();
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
    fn spec_extend(&mut self, iterator: slice::Iter<'a, T>)
    /*@
    req thread_token(currentThread) &*& [?q]lifetime_token('a) &*& *self |-> ?v &*&
        vec::Vec_own::<T, A>(currentThread, v) &*& <std::slice::Iter<'a, T>>.own(currentThread, iterator);
    @*/
    /*@
    ens thread_token(currentThread) &*& [q]lifetime_token('a) &*& *self |-> ?w &*&
        vec::Vec_own::<T, A>(currentThread, w) &*&
        [_]array_share::<T>('a, currentThread, ?source, ?count) &*& w.len == v.len + count;
    @*/
    /*@
    on_unwind_ens thread_token(currentThread) &*& [q]lifetime_token('a) &*&
        *self |-> ?unwound &*& vec::Vec_own::<T, A>(currentThread, unwound);
    @*/
    /*@ safety_proof { call(); } @*/
    {
        let slice = trivial_clone_source__VeriFast_wrapper/*@::<T, 'a>@*/(iterator);
        unsafe { append_shared_slice__VeriFast_wrapper/*@::<T, A, 'a, 'a>@*/(self, slice) }
    }
}

pub(super) unsafe fn append_shared_slice__VeriFast_wrapper<'a, T, A: Allocator>(
    target: &mut Vec<T, A>,
    slice: &'a [T],
)
/*@
req thread_token(currentThread) &*& [?q]lifetime_token('a) &*& *target |-> ?v &*&
    vec::Vec_own::<T, A>(currentThread, v) &*& 0 <= slice.len() &*& [_]array_share('a, currentThread, slice as *T, slice.len()) &*&
    [_]std::ch24_trivial_clone_slice('a, currentThread, slice as *T, slice.len());
@*/
/*@
ens thread_token(currentThread) &*& [q]lifetime_token('a) &*& *target |-> ?w &*& vec::Vec_own::<T, A>(currentThread, w) &*&
    [_]array_share('a, currentThread, slice as *T, slice.len()) &*& w.len == v.len + slice.len();
@*/
/*@
on_unwind_ens thread_token(currentThread) &*& [q]lifetime_token('a) &*&
    *target |-> ?unwound &*& vec::Vec_own::<T, A>(currentThread, unwound);
@*/
{
    //@ close vec::append_source(currentThread, slice as *T, slice.len(), vec::append_clone('a, q), true);
    //@ close exists::<vec::append_mode<T>>(vec::append_clone('a, q));
    // ignore-tidy-undocumented-unsafe
    unsafe { target.append_elements(slice)/*@~unwind {
        open vec::append_source(currentThread, slice as *T, slice.len(), vec::append_clone('a, q), true);
    } @*/ };
    //@ open vec::append_source(currentThread, slice as *T, slice.len(), vec::append_clone('a, q), false);
}

pub(super) fn trivial_clone_source__VeriFast_wrapper<'a, T: TrivialClone>(iterator: slice::Iter<'a, T>) -> &'a [T]
//@ req <std::slice::Iter<'a, T>>.own(currentThread, iterator);
/*@
ens 0 <= result.len() &*& [_](<[T]>.share)('a, currentThread, result) &*&
    [_]array_share('a, currentThread, result as *T, result.len()) &*&
    [_]std::ch24_trivial_clone_slice('a, currentThread, result as *T, result.len());
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    iterator.as_slice()
}

#[cfg(kani)]
mod verify {
    use core::kani;
    use core::mem::SizedTypeProperties;
    use core::num::NonZero;

    use super::*;
    use crate::alloc::Global;
    use crate::vec::into_iter::verify::{
        AlignedZst, AllocState, Elem, LargeElem, Marker, OverAlloc, PaddedNiche, TrivialCloneElem,
        Window, marked, marked_vec,
    };

    fn destination<T: Elem>(src: Window, marker: Marker) -> (Window, Marker) {
        let dst = Window::arbitrary::<T>();
        // Normal-return path: combined length fits in `usize`. The complementary
        // ZST overflow branch (`src.len() > usize::MAX - dst.old_len`) is verified
        // separately by `check_spec_extend_{into_iter,slice}_zst_overflow` (`should_panic`).
        kani::assume(src.len() <= usize::MAX.wrapping_sub(dst.old_len));
        let other = Marker::arbitrary::<T>(dst.old_len);
        if !T::IS_ZST && src.len() != 0 && dst.old_len != 0 {
            kani::assume(marker.value != other.value);
        }
        (dst, other)
    }

    fn check_append<T: Elem, A: Allocator>(
        dst: &Vec<T, A>,
        base: *const T,
        dest: Window,
        dest_mark: Marker,
        source: Window,
        source_mark: Marker,
    ) {
        let total = dest.old_len.wrapping_add(source.len());
        assert!(dst.len() == total && dst.capacity() >= total);
        let grows = total > dest.cap;
        if !grows {
            assert!(dst.as_ptr() == base && dst.capacity() == dest.cap);
        }
        let data = dst.as_ptr();
        if dest.old_len != 0 {
            // SAFETY: The destination marker is inside the checked initialized prefix.
            let element = unsafe { &*data.add(dest_mark.index) };
            assert!(element.marker() == dest_mark.value);
        }
        if source.len() != 0 {
            let index = dest.old_len.wrapping_add(source_mark.index);
            // SAFETY: The length check includes the entire appended range.
            let element = unsafe { &*data.add(index) };
            assert!(element.marker() == source_mark.value);
        }
    }

    fn cover_append<T: Elem>(dest: Window, source: Window) {
        let total = dest.old_len.wrapping_add(source.len());
        let grows = total > dest.cap;
        // Restrict the call sites too, since Kani also checks their reachability.
        let small = dest.small_witness::<T>()
            && source.small_witness::<T>()
            // The grown capacity is max(total, 2 * cap, minimum capacity).
            && (!grows || (dest.cap <= 8 && total <= 16));
        if small {
            kani::cover(
                !grows && source.len() != 0 && dest.old_len != 0,
                "appends to a nonempty vector without reservation",
            );
            kani::cover(
                if T::IS_ZST { total == usize::MAX } else { grows && dest.old_len != 0 },
                "grows the existing allocation or fills ZST length space",
            );
        }
    }

    fn cover_move<T: Elem>(dest: Window, source: Window) {
        let total = dest.old_len.wrapping_add(source.len());
        let grows = total > dest.cap;
        let small = source.small_witness::<T>()
            && dest.small_witness::<T>()
            && (!grows || (dest.cap <= 8 && total <= 16));
        if small {
            kani::cover(
                !grows && source.len() != 0 && dest.old_len != 0,
                "moves into a nonempty destination without growing",
            );
            kani::cover(
                if T::IS_ZST {
                    total == usize::MAX
                } else {
                    grows && dest.old_len != 0 && source.len() != 0
                },
                "grows the destination or fills ZST length space",
            );
            kani::cover(
                source.front > 0 && source.back() < source.old_len && source.len() != 0,
                "moves the source after both ends advance",
            );
        }
    }

    fn move_elements<T: Elem, A1: Allocator, A2: Allocator>(
        dst_alloc: A1,
        src_alloc: A2,
    ) -> (bool, bool) {
        let source = Window::arbitrary::<T>();
        let source_mark = Marker::arbitrary::<T>(source.len());
        let (dest, dest_mark) = destination::<T>(source, source_mark);
        cover_move::<T>(dest, source);
        let input = marked::<T, _>(source, source_mark, src_alloc);
        let mut dst = marked_vec::<T, _>(dest.cap, dest.old_len, dest_mark, dst_alloc);
        let base = dst.as_ptr();
        dst.spec_extend(input);

        check_append(&dst, base, dest, dest_mark, source, source_mark);
        let dest_allocated = !T::IS_ZST && dst.capacity() != 0;
        drop(dst);
        (dest_allocated, !T::IS_ZST && source.cap != 0)
    }

    #[kani::proof]
    fn check_spec_extend_into_iter_dst_alloc() {
        let state = AllocState::default();
        let (allocated, _) = move_elements::<NonZero<u8>, _, _>(state.allocator(), OverAlloc);
        state.check(allocated);
    }

    #[kani::proof]
    fn check_spec_extend_into_iter_src_alloc() {
        let state = AllocState::default();
        let (_, allocated) = move_elements::<NonZero<u8>, _, _>(OverAlloc, state.allocator());
        state.check(allocated);
    }

    #[kani::proof]
    fn check_spec_extend_into_iter_aligned_zst() {
        move_elements::<AlignedZst, _, _>(Global, Global);
    }

    #[kani::proof]
    #[kani::should_panic]
    fn check_spec_extend_into_iter_zst_overflow() {
        let source = Window::arbitrary::<AlignedZst>();
        let dest = Window::arbitrary::<AlignedZst>();
        kani::assume(source.len() > usize::MAX.wrapping_sub(dest.old_len));
        let source_mark = Marker::arbitrary::<AlignedZst>(source.len());
        let dest_mark = Marker::arbitrary::<AlignedZst>(dest.old_len);
        let input = marked::<AlignedZst, _>(source, source_mark, Global);
        let mut dst = marked_vec::<AlignedZst, _>(dest.cap, dest.old_len, dest_mark, Global);
        dst.spec_extend(input);
    }

    fn clone_slice<T: Elem + TrivialClone>() {
        let source = Window::arbitrary::<T>();
        let source_mark = Marker::arbitrary::<T>(source.len());
        let (dest, dest_mark) = destination::<T>(source, source_mark);
        cover_append::<T>(dest, source);
        let input = marked::<T, _>(source, source_mark, Global);
        let mut dst = marked_vec::<T, _>(dest.cap, dest.old_len, dest_mark, Global);
        let base = dst.as_ptr();

        dst.extend_from_slice(input.as_slice());

        check_append(&dst, base, dest, dest_mark, source, source_mark);
        if source.len() != 0 {
            // SAFETY: The borrowed source still owns the initialized marker slot.
            let element = unsafe { &*input.ptr.as_ptr().add(source_mark.index) };
            assert!(element.marker() == source_mark.value);
        }
        drop(dst);
        drop(input);
    }

    macro_rules! slices {
        ($($name:ident: $ty:ty),+ $(,)?) => {$(
            #[kani::proof]
            fn $name() {
                clone_slice::<$ty>();
            }
        )+};
    }

    slices! {
        check_spec_extend_slice_trivial_clone: TrivialCloneElem,
        check_spec_extend_slice_nonzero: NonZero<u8>,
        check_spec_extend_slice_padded: PaddedNiche,
        check_spec_extend_slice_large: LargeElem,
        check_spec_extend_slice_unit: (),
        check_spec_extend_slice_aligned_zst: AlignedZst,
    }

    #[kani::proof]
    #[kani::should_panic]
    fn check_spec_extend_slice_zst_overflow() {
        let source = Window::arbitrary::<AlignedZst>();
        let dest = Window::arbitrary::<AlignedZst>();
        kani::assume(source.len() > usize::MAX.wrapping_sub(dest.old_len));
        let source_mark = Marker::arbitrary::<AlignedZst>(source.len());
        let dest_mark = Marker::arbitrary::<AlignedZst>(dest.old_len);
        let input = marked::<AlignedZst, _>(source, source_mark, Global);
        let mut dst = marked_vec::<AlignedZst, _>(dest.cap, dest.old_len, dest_mark, Global);
        dst.extend_from_slice(input.as_slice());
    }
}
