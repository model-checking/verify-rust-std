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
        });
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
    unsafe { target.append_elements(slice) };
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
