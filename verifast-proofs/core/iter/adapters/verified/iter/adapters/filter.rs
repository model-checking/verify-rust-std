use core::array;
use core::mem::MaybeUninit;
use core::ops::ControlFlow;

use crate::fmt;
use crate::iter::adapters::SourceIter;
use crate::iter::{FusedIterator, InPlaceIterable, TrustedFused, TrustedLen};
use crate::num::NonZero;
use crate::ops::Try;

/// An iterator that filters the elements of `iter` with `predicate`.
///
/// This `struct` is created by the [`filter`] method on [`Iterator`]. See its
/// documentation for more.
///
/// [`filter`]: Iterator::filter
/// [`Iterator`]: trait.Iterator.html
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[stable(feature = "rust1", since = "1.0.0")]
#[derive(Clone)]
pub struct Filter<I, P> {
    // Used for `SplitWhitespace` and `SplitAsciiWhitespace` `as_str` methods
    pub(crate) iter: I,
    predicate: P,
}
impl<I, P> Filter<I, P> {
    pub(in crate::iter) const fn new(iter: I, predicate: P) -> Filter<I, P> {
        Filter { iter, predicate }
    }
}

/*@
pred<I, P> <iter::adapters::filter::Filter<I, P>>.own(t, f) = <I>.own(t, f.iter) &*& <P>.own(t, f.predicate);

lem iter::adapters::filter::Filter_drop<I, P>()
    req iter::adapters::filter::Filter_own::<I, P>(?t, ?s);
    ens <I>.own(t, s.iter) &*& <P>.own(t, s.predicate);
{
    open iter::adapters::filter::Filter_own::<I, P>(t, s);
}

lem iter::adapters::filter::Filter_own_mono<I0, P0, I1, P1>()
    req type_interp::<I0>() &*& type_interp::<P0>() &*& type_interp::<I1>() &*& type_interp::<P1>()
        &*& iter::adapters::filter::Filter_own::<I0, P0>(?t, ?v)
        &*& is_subtype_of::<I0, I1>() == true &*& is_subtype_of::<P0, P1>() == true;
    ens type_interp::<I0>() &*& type_interp::<P0>() &*& type_interp::<I1>() &*& type_interp::<P1>()
        &*& iter::adapters::filter::Filter_own::<I1, P1>(t, iter::adapters::filter::Filter::<I1, P1> { iter: upcast(v.iter), predicate: upcast(v.predicate) });
{
    open iter::adapters::filter::Filter_own::<I0, P0>(t, v);
    own_mono::<I0, I1>(t, v.iter);
    own_mono::<P0, P1>(t, v.predicate);
    close iter::adapters::filter::Filter_own::<I1, P1>(t, iter::adapters::filter::Filter::<I1, P1> { iter: upcast(v.iter), predicate: upcast(v.predicate) });
}

lem iter::adapters::filter::Filter_send<I, P>(t1: thread_id_t)
    req type_interp::<I>() &*& type_interp::<P>() &*& is_Send(typeid(iter::adapters::filter::Filter<I, P>)) == true &*& iter::adapters::filter::Filter_own::<I, P>(?t0, ?v);
    ens type_interp::<I>() &*& type_interp::<P>() &*& iter::adapters::filter::Filter_own::<I, P>(t1, v);
{
    open iter::adapters::filter::Filter_own::<I, P>(t0, v);
    Send::send::<I>(t0, t1, v.iter);
    Send::send::<P>(t0, t1, v.predicate);
    close iter::adapters::filter::Filter_own::<I, P>(t1, v);
}

lem take_update_at<T>(xs: list<T>, idx: i32, v: T)
    req 0 <= idx &*& idx < length(xs);
    ens take(idx, append(take(idx, xs), cons(v, drop(idx + 1, xs)))) == take(idx, xs)
        &*& take(idx + 1, append(take(idx, xs), cons(v, drop(idx + 1, xs)))) == append(take(idx, xs), cons(v, nil))
        &*& length(append(take(idx, xs), cons(v, drop(idx + 1, xs)))) == length(xs);
{
    match xs {
        nil => {}
        cons(h, t) => {
            if idx > 0 {
                take_update_at::<T>(t, idx - 1, v);
            }
        }
    }
}

lem take_all_eq<T>(xs: list<T>, n: i32)
    req length(xs) == n;
    ens take(n, xs) == xs;
{
    match xs {
        nil => {}
        cons(h, t) => {
            take_all_eq::<T>(t, n - 1);
        }
    }
}

pred_ctor filter_chunk_inv<I, P, N>(
    p_init: *usize,
    p_pred: *P,
    p_arr: *[std::mem::MaybeUninit< <I as iter::Iterator>::Item>; N]
)(
    t: thread_id_t,
    f: std_tuple_3_<&'static mut usize, &'static mut P, &'static mut [std::mem::MaybeUninit< <I as iter::Iterator>::Item>; N]>
) =
    f.0 == p_init &*& f.1 == p_pred &*& f.2 == p_arr
    &*& *p_init |-> ?k &*& 0 <= k &*& k < int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= usize::MAX
    &*& *p_pred |-> ?pred_v &*& <P>.own(t, pred_v)
    &*& (p_arr as *std::mem::MaybeUninit< <I as iter::Iterator>::Item>)[..int_of_const(typeid(N))] |-> ?elems
    &*& foreach(take(k, elems), std::mem::maybe_uninit_init_own::< <I as iter::Iterator>::Item>(t));

pred_ctor filter_chunk_done<I, P, N>(
    p_init: *usize,
    p_pred: *P,
    p_arr: *[std::mem::MaybeUninit< <I as iter::Iterator>::Item>; N]
)(
    t: thread_id_t,
    f: std_tuple_3_<&'static mut usize, &'static mut P, &'static mut [std::mem::MaybeUninit< <I as iter::Iterator>::Item>; N]>,
    r: ops::ControlFlow<(), ()>
) =
    f.0 == p_init &*& f.1 == p_pred &*& f.2 == p_arr
    &*& *p_init |-> int_of_const(typeid(N)) &*& 0 < int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= usize::MAX
    &*& *p_pred |-> ?pred_v &*& <P>.own(t, pred_v)
    &*& (p_arr as *std::mem::MaybeUninit< <I as iter::Iterator>::Item>)[..int_of_const(typeid(N))] |-> ?elems
    &*& foreach(elems, std::mem::maybe_uninit_init_own::< <I as iter::Iterator>::Item>(t));
@*/

impl<I, P> Filter<I, P>
where
    I: Iterator,
    P: FnMut(&I::Item) -> bool,
{
    #[inline]
    fn next_chunk_dropless<const N: usize>(
        &mut self,
    ) -> Result<[I::Item; N], array::IntoIter<I::Item, N>>
    //@ req thread_token(?t) &*& 0 < int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= usize::MAX &*& *self |-> ?s0 &*& <Filter<I, P>>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& <Filter<I, P>>.own(t, s1) &*& <std::result::Result<[<I as iter::Iterator>::Item; N], array::IntoIter< <I as iter::Iterator>::Item, N>>>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?s1 &*& <Filter<I, P>>.own(t, s1);
    {
        //@ open <Filter<I, P>>.own(t, s0);
        //@ open_points_to(self);
        let mut array: [MaybeUninit<I::Item>; N] = [const { MaybeUninit::uninit() }; N];
        //@ Array_to_array::<std::mem::MaybeUninit< <I as iter::Iterator>::Item>, N>(&array);
        let mut initialized = 0;

        //@ let p_init = &initialized;
        //@ let p_pred = &(*self).predicate;
        //@ let p_arr = &array;
        //@ close foreach(nil, std::mem::maybe_uninit_init_own::< <I as iter::Iterator>::Item>(t));
        /*@ {
        close filter_chunk_inv::<I, P, N>(p_init, p_pred, p_arr)(
            t,
            std_tuple_3_::<&'static mut usize, &'static mut P, &'static mut [std::mem::MaybeUninit< <I as iter::Iterator>::Item>; N]> {
                0: p_init,
                1: p_pred,
                2: p_arr,
            }
        );
        produce_fn_ptr_chunk std::iter::TryForEachFn<
            'static,
            std_tuple_3_<&'static mut usize, &'static mut P, &'static mut [std::mem::MaybeUninit< <I as iter::Iterator>::Item>; N]>,
            <I as iter::Iterator>::Item,
            ops::ControlFlow<(), ()>
        >(next_chunk_dropless__closure_0::<I, P, N, 'static>)(
            ops::cf_is_continue,
            filter_chunk_inv::<I, P, N>(p_init, p_pred, p_arr),
            filter_chunk_done::<I, P, N>(p_init, p_pred, p_arr)
        )(closure_env, element) {
            open filter_chunk_inv::<I, P, N>(p_init, p_pred, p_arr)(?t_c, ?f0_c);
            let res_c = call();
            match res_c {
                ControlFlow::Continue(u_c) => {
                    close filter_chunk_inv::<I, P, N>(p_init, p_pred, p_arr)(t_c, f0_c);
                }
                ControlFlow::Break(u_c) => {
                    close filter_chunk_done::<I, P, N>(p_init, p_pred, p_arr)(t_c, f0_c, res_c);
                }
            }
        }
        } @*/
        let result = self.iter.try_for_each(|element| /*@
            req thread_token(?t_cl)
                &*& *closure_env |-> ?f0
                &*& *f0.0 |-> ?k0 &*& 0 <= k0 &*& k0 < int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= usize::MAX
                &*& *f0.1 |-> ?pred0 &*& <P>.own(t_cl, pred0)
                &*& (f0.2 as *std::mem::MaybeUninit< <I as iter::Iterator>::Item>)[..int_of_const(typeid(N))] |-> ?elems0
                &*& foreach(take(k0, elems0), std::mem::maybe_uninit_init_own::< <I as iter::Iterator>::Item>(t_cl))
                &*& < <I as iter::Iterator>::Item>.own(t_cl, element);
            ens thread_token(t_cl)
                &*& *closure_env |-> f0
                &*& *f0.1 |-> ?pred1 &*& <P>.own(t_cl, pred1)
                &*& (f0.2 as *std::mem::MaybeUninit< <I as iter::Iterator>::Item>)[..int_of_const(typeid(N))] |-> ?elems1
                &*& match result {
                    ControlFlow::Continue(u_c) =>
                        *f0.0 |-> ?k1 &*& 0 <= k1 &*& k1 < int_of_const(typeid(N))
                        &*& foreach(take(k1, elems1), std::mem::maybe_uninit_init_own::< <I as iter::Iterator>::Item>(t_cl)),
                    ControlFlow::Break(u_b) =>
                        *f0.0 |-> int_of_const(typeid(N))
                        &*& foreach(elems1, std::mem::maybe_uninit_init_own::< <I as iter::Iterator>::Item>(t_cl)),
                };
            on_unwind_ens thread_token(t_cl);
        @*/ {
            let idx = initialized;
            // branchless index update combined with unconditionally copying the value even when
            // it is filtered reduces branching and dependencies in the loop.
            //@ let k_el = begin_lifetime();
            //@ let el_ref = precreate_ref(&element);
            //@ std::iter::immut_local_own::< <I as iter::Iterator>::Item>(&element);
            //@ close_full_borrow_content::< <I as iter::Iterator>::Item>(t_cl, &element);
            //@ borrow(k_el, < <I as iter::Iterator>::Item>.full_borrow_content(t_cl, &element));
            //@ produce_type_interp::< <I as iter::Iterator>::Item>();
            //@ share_full_borrow::< <I as iter::Iterator>::Item>(k_el, t_cl, &element);
            //@ init_ref_share::< <I as iter::Iterator>::Item>(k_el, t_cl, el_ref);
            //@ leak type_interp::< <I as iter::Iterator>::Item>();
            //@ open_frac_borrow(k_el, ref_initialized_(el_ref), 1/2);
            //@ open [?f_el]ref_initialized_::< <I as iter::Iterator>::Item>(el_ref)();
            {
                //@ let_lft 'el = k_el;
                //@ close_ref_own::<'el, <I as iter::Iterator>::Item>(el_ref);
                //@ std::marker::close_tuple_1_own::<&'el <I as iter::Iterator>::Item>(t_cl, std_tuple_1_::<&'el <I as iter::Iterator>::Item> { 0: el_ref });
                initialized = idx + (self.predicate)/*@::<P, std_tuple_1_<&'el <I as iter::Iterator>::Item>, 'cl_lft>@*/(&element) as usize;
                //@ leak < <P as std::ops::FnOnce<std_tuple_1_<&'el <I as iter::Iterator>::Item>>>::Output>.own(t_cl, _);
            }
            //@ close [f_el]ref_initialized_::< <I as iter::Iterator>::Item>(el_ref)();
            //@ close_frac_borrow(f_el, ref_initialized_(el_ref));
            //@ end_lifetime(k_el);
            //@ borrow_end(k_el, < <I as iter::Iterator>::Item>.full_borrow_content(t_cl, &element));
            //@ open_full_borrow_content::< <I as iter::Iterator>::Item>(t_cl, &element);
            //@ std::iter::immut_local_unown::< <I as iter::Iterator>::Item>(&element);
            //@ assert [?f_ev](*(&element) |-> ?elem_v);
            //@ assert *f0.0 |-> ?k_after;
            // SAFETY: Loop conditions ensure the index is in bounds.
            unsafe { array.get_unchecked_mut(idx) }.write(element);
            /*@ {
            close array((f0.2 as *std::mem::MaybeUninit< <I as iter::Iterator>::Item>) + idx, int_of_const(typeid(N)) - idx, cons(std::mem::MaybeUninit::new(elem_v), drop(idx + 1, elems0)));
            array_join((f0.2 as *std::mem::MaybeUninit< <I as iter::Iterator>::Item>));
            take_update_at::<std::mem::MaybeUninit< <I as iter::Iterator>::Item>>(elems0, idx, std::mem::MaybeUninit::new(elem_v));
            let elems_after = append(take(idx, elems0), cons(std::mem::MaybeUninit::new(elem_v), drop(idx + 1, elems0)));
            if k_after == idx + 1 {
                close std::mem::maybe_uninit_init_own::< <I as iter::Iterator>::Item>(t_cl)(std::mem::MaybeUninit::new(elem_v));
                close foreach(nil, std::mem::maybe_uninit_init_own::< <I as iter::Iterator>::Item>(t_cl));
                close foreach(cons(std::mem::MaybeUninit::new(elem_v), nil), std::mem::maybe_uninit_init_own::< <I as iter::Iterator>::Item>(t_cl));
                foreach_append(take(idx, elems0), cons(std::mem::MaybeUninit::new(elem_v), nil));
                if k_after == int_of_const(typeid(N)) {
                    take_all_eq::<std::mem::MaybeUninit< <I as iter::Iterator>::Item>>(elems_after, int_of_const(typeid(N)));
                }
            } else {
                leak < <I as iter::Iterator>::Item>.own(t_cl, elem_v);
            }
            } @*/

            if initialized < N { ControlFlow::Continue(()) } else { ControlFlow::Break(()) }
        });

        match result {
            ControlFlow::Break(()) => {
                /*@ {
                open exists::<std_tuple_3_<&'static mut usize, &'static mut P, &'static mut [std::mem::MaybeUninit< <I as iter::Iterator>::Item>; N]>>(?f_end);
                open filter_chunk_done::<I, P, N>(p_init, p_pred, p_arr)(t, f_end, result);
                assert (p_arr as *std::mem::MaybeUninit< <I as iter::Iterator>::Item>)[..int_of_const(typeid(N))] |-> ?elems_end;
                array_to_Array::<std::mem::MaybeUninit< <I as iter::Iterator>::Item>, N>(&array);
                std::mem::Array_elems_Array_of_elems::<std::mem::MaybeUninit< <I as iter::Iterator>::Item>, N>(elems_end);
                close_points_to(self);
                close <Filter<I, P>>.own(t, *self);
                } @*/
                // SAFETY: The loop above is only explicitly broken when the array has been fully initialized
                let res_arr = unsafe { MaybeUninit::array_assume_init(array) };
                //@ close Array_own::< <I as iter::Iterator>::Item, N>()(t, res_arr);
                //@ close <std::result::Result<[<I as iter::Iterator>::Item; N], array::IntoIter< <I as iter::Iterator>::Item, N>>>.own(t, std::result::Result::Ok(res_arr));
                Ok(res_arr)
            }
            ControlFlow::Continue(()) => {
                /*@ {
                open exists::<std_tuple_3_<&'static mut usize, &'static mut P, &'static mut [std::mem::MaybeUninit< <I as iter::Iterator>::Item>; N]>>(?f_end);
                open filter_chunk_inv::<I, P, N>(p_init, p_pred, p_arr)(t, f_end);
                assert (p_arr as *std::mem::MaybeUninit< <I as iter::Iterator>::Item>)[..int_of_const(typeid(N))] |-> ?elems_end;
                array_to_Array::<std::mem::MaybeUninit< <I as iter::Iterator>::Item>, N>(&array);
                std::mem::Array_elems_Array_of_elems::<std::mem::MaybeUninit< <I as iter::Iterator>::Item>, N>(elems_end);
                close_points_to(self);
                close <Filter<I, P>>.own(t, *self);
                } @*/
                // SAFETY: The range is in bounds since the loop breaks when reaching N elements.
                let it = unsafe { array::IntoIter::new_unchecked(array, 0..initialized) };
                //@ close <std::result::Result<[<I as iter::Iterator>::Item; N], array::IntoIter< <I as iter::Iterator>::Item, N>>>.own(t, std::result::Result::Err(it));
                Err(it)
            }
        }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<I: fmt::Debug, P> fmt::Debug for Filter<I, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Filter").field("iter", &self.iter).finish()
    }
}

fn filter_fold<T, Acc>(
    mut predicate: impl FnMut(&T) -> bool,
    mut fold: impl FnMut(Acc, T) -> Acc,
) -> impl FnMut(Acc, T) -> Acc {
    move |acc, item| if predicate(&item) { fold(acc, item) } else { acc }
}

fn filter_try_fold<'a, T, Acc, R: Try<Output = Acc>>(
    predicate: &'a mut impl FnMut(&T) -> bool,
    mut fold: impl FnMut(Acc, T) -> R + 'a,
) -> impl FnMut(Acc, T) -> R + 'a {
    move |acc, item| if predicate(&item) { fold(acc, item) } else { try { acc } }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<I: Iterator, P> Iterator for Filter<I, P>
where
    P: FnMut(&I::Item) -> bool,
{
    type Item = I::Item;

    #[inline]
    fn next(&mut self) -> Option<I::Item> {
        self.iter.find(&mut self.predicate)
    }

    #[inline]
    fn next_chunk<const N: usize>(
        &mut self,
    ) -> Result<[Self::Item; N], array::IntoIter<Self::Item, N>> {
        // avoid codegen for the dead branch
        let fun = const {
            if crate::mem::needs_drop::<I::Item>() {
                array::iter_next_chunk::<I::Item, N>
            } else {
                Self::next_chunk_dropless::<N>
            }
        };

        fun(self)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let (_, upper) = self.iter.size_hint();
        (0, upper) // can't know a lower bound, due to the predicate
    }

    // this special case allows the compiler to make `.filter(_).count()`
    // branchless. Barring perfect branch prediction (which is unattainable in
    // the general case), this will be much faster in >90% of cases (containing
    // virtually all real workloads) and only a tiny bit slower in the rest.
    //
    // Having this specialization thus allows us to write `.filter(p).count()`
    // where we would otherwise write `.map(|x| p(x) as usize).sum()`, which is
    // less readable and also less backwards-compatible to Rust before 1.10.
    //
    // Using the branchless version will also simplify the LLVM byte code, thus
    // leaving more budget for LLVM optimizations.
    #[inline]
    fn count(self) -> usize {
        #[inline]
        fn to_usize<T>(mut predicate: impl FnMut(&T) -> bool) -> impl FnMut(T) -> usize {
            move |x| predicate(&x) as usize
        }

        let before = self.iter.size_hint().1.unwrap_or(usize::MAX);
        let total = self.iter.map(to_usize(self.predicate)).sum();
        // SAFETY: `total` and `before` came from the same iterator of type `I`
        unsafe {
            <I as SpecAssumeCount>::assume_count_le_upper_bound(total, before);
        }
        total
    }

    #[inline]
    fn try_fold<Acc, Fold, R>(&mut self, init: Acc, fold: Fold) -> R
    where
        Self: Sized,
        Fold: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        self.iter.try_fold(init, filter_try_fold(&mut self.predicate, fold))
    }

    #[inline]
    fn fold<Acc, Fold>(self, init: Acc, fold: Fold) -> Acc
    where
        Fold: FnMut(Acc, Self::Item) -> Acc,
    {
        self.iter.fold(init, filter_fold(self.predicate, fold))
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<I: DoubleEndedIterator, P> DoubleEndedIterator for Filter<I, P>
where
    P: FnMut(&I::Item) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<I::Item> {
        self.iter.rfind(&mut self.predicate)
    }

    #[inline]
    fn try_rfold<Acc, Fold, R>(&mut self, init: Acc, fold: Fold) -> R
    where
        Self: Sized,
        Fold: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        self.iter.try_rfold(init, filter_try_fold(&mut self.predicate, fold))
    }

    #[inline]
    fn rfold<Acc, Fold>(self, init: Acc, fold: Fold) -> Acc
    where
        Fold: FnMut(Acc, Self::Item) -> Acc,
    {
        self.iter.rfold(init, filter_fold(self.predicate, fold))
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl<I: FusedIterator, P> FusedIterator for Filter<I, P> where P: FnMut(&I::Item) -> bool {}

#[unstable(issue = "none", feature = "trusted_fused")]
unsafe impl<I: TrustedFused, F> TrustedFused for Filter<I, F> {}

#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<P, I> SourceIter for Filter<I, P>
where
    I: SourceIter,
{
    type Source = I::Source;

    #[inline]
    unsafe fn as_inner(&mut self) -> &mut I::Source {
        // SAFETY: unsafe function forwarding to unsafe function with the same requirements
        unsafe { SourceIter::as_inner(&mut self.iter) }
    }
}

#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<I: InPlaceIterable, P> InPlaceIterable for Filter<I, P> {
    const EXPAND_BY: Option<NonZero<usize>> = I::EXPAND_BY;
    const MERGE_BY: Option<NonZero<usize>> = I::MERGE_BY;
}

trait SpecAssumeCount {
    /// # Safety
    ///
    /// `count` must be an number of items actually read from the iterator.
    ///
    /// `upper` must either:
    /// - have come from `size_hint().1` on the iterator, or
    /// - be `usize::MAX` which will vacuously do nothing.
    unsafe fn assume_count_le_upper_bound(count: usize, upper: usize);
}

impl<I: Iterator> SpecAssumeCount for I {
    #[inline]
    #[rustc_inherit_overflow_checks]
    default unsafe fn assume_count_le_upper_bound(count: usize, upper: usize) {
        // In the default we can't trust the `upper` for soundness
        // because it came from an untrusted `size_hint`.

        // In debug mode we might as well check that the size_hint wasn't too small
        let _ = upper - count;
    }
}

impl<I: TrustedLen> SpecAssumeCount for I {
    #[inline]
    unsafe fn assume_count_le_upper_bound(count: usize, upper: usize) {
        // SAFETY: The `upper` is trusted because it came from a `TrustedLen` iterator.
        unsafe { crate::hint::assert_unchecked(count <= upper) }
    }
}
