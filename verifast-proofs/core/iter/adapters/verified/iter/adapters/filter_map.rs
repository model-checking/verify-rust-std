use crate::iter::adapters::SourceIter;
use crate::iter::{FusedIterator, InPlaceIterable, TrustedFused};
use crate::mem::{ManuallyDrop, MaybeUninit};
use crate::num::NonZero;
use crate::ops::{ControlFlow, Try};
use crate::{array, fmt};

/// An iterator that uses `f` to both filter and map elements from `iter`.
///
/// This `struct` is created by the [`filter_map`] method on [`Iterator`]. See its
/// documentation for more.
///
/// [`filter_map`]: Iterator::filter_map
/// [`Iterator`]: trait.Iterator.html
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[stable(feature = "rust1", since = "1.0.0")]
#[derive(Clone)]
pub struct FilterMap<I, F> {
    iter: I,
    f: F,
}

/*@
fix filter_map_upper_bound<I, F>(s: iter::adapters::filter_map::FilterMap<I, F>) -> option<i32> {
    none
}
type_pred_def for<I, F> <iter::adapters::filter_map::FilterMap<I, F>>.iter_upper_bound = filter_map_upper_bound::<I, F>;

pred<I, F> <iter::adapters::filter_map::FilterMap<I, F>>.own(t, s) =
    <I>.own(t, s.iter) &*& <F>.own(t, s.f);

lem iter::adapters::filter_map::FilterMap_drop<I, F>()
    req iter::adapters::filter_map::FilterMap_own::<I, F>(?t, ?s);
    ens <I>.own(t, s.iter) &*& <F>.own(t, s.f);
{
    open iter::adapters::filter_map::FilterMap_own::<I, F>(t, s);
}

lem iter::adapters::filter_map::FilterMap_own_mono<I0, F0, I1, F1>()
    req type_interp::<I0>() &*& type_interp::<F0>() &*& type_interp::<I1>() &*& type_interp::<F1>()
        &*& iter::adapters::filter_map::FilterMap_own::<I0, F0>(?t, ?v)
        &*& is_subtype_of::<I0, I1>() == true &*& is_subtype_of::<F0, F1>() == true;
    ens type_interp::<I0>() &*& type_interp::<F0>() &*& type_interp::<I1>() &*& type_interp::<F1>()
        &*& iter::adapters::filter_map::FilterMap_own::<I1, F1>(t, iter::adapters::filter_map::FilterMap::<I1, F1> { iter: upcast(v.iter), f: upcast(v.f) });
{
    open iter::adapters::filter_map::FilterMap_own::<I0, F0>(t, v);
    own_mono::<I0, I1>(t, v.iter);
    own_mono::<F0, F1>(t, v.f);
    close iter::adapters::filter_map::FilterMap_own::<I1, F1>(t, iter::adapters::filter_map::FilterMap::<I1, F1> { iter: upcast(v.iter), f: upcast(v.f) });
}

lem iter::adapters::filter_map::FilterMap_send<I, F>(t1: thread_id_t)
    req type_interp::<I>() &*& type_interp::<F>()
        &*& is_Send(typeid(iter::adapters::filter_map::FilterMap<I, F>)) == true
        &*& iter::adapters::filter_map::FilterMap_own::<I, F>(?t0, ?v);
    ens type_interp::<I>() &*& type_interp::<F>()
        &*& iter::adapters::filter_map::FilterMap_own::<I, F>(t1, v);
{
    open iter::adapters::filter_map::FilterMap_own::<I, F>(t0, v);
    Send::send::<I>(t0, t1, v.iter);
    Send::send::<F>(t0, t1, v.f);
    close iter::adapters::filter_map::FilterMap_own::<I, F>(t1, v);
}

lem fm_take_update_at<T>(xs: list<T>, k: i32, v: T)
    req 0 <= k &*& k < length(xs);
    ens take(k, append(take(k, xs), cons(v, drop(k + 1, xs)))) == take(k, xs)
        &*& take(k + 1, append(take(k, xs), cons(v, drop(k + 1, xs)))) == append(take(k, xs), cons(v, nil))
        &*& length(append(take(k, xs), cons(v, drop(k + 1, xs)))) == length(xs);
{
    match xs {
        nil => {}
        cons(h, t) => {
            if k == 0 {
            } else {
                fm_take_update_at::<T>(t, k - 1, v);
            }
        }
    }
}

lem fm_take_all_eq<T>(xs: list<T>, n: i32)
    req length(xs) == n;
    ens take(n, xs) == xs;
{
    match xs {
        nil => {}
        cons(h, t) => {
            fm_take_all_eq::<T>(t, n - 1);
        }
    }
}

lem fm_drop_succ<T>(xs: list<T>, k: i32)
    req 0 <= k &*& k < length(xs);
    ens drop(k, xs) == cons(nth(k, xs), drop(k + 1, xs));
{
    match xs {
        nil => {}
        cons(h, t) => {
            if k == 0 {
            } else {
                fm_drop_succ::<T>(t, k - 1);
            }
        }
    }
}

lem fm_foreach_MaybeUninit_own<T>(xs: list<std::mem::MaybeUninit<T>>, t: thread_id_t)
    req true;
    ens foreach(xs, own::<std::mem::MaybeUninit<T>>(t));
{
    match xs {
        nil => {
            close foreach(nil, own::<std::mem::MaybeUninit<T>>(t));
        }
        cons(h, tl) => {
            std::mem::close_MaybeUninit_own::<T>(t, h);
            close own::<std::mem::MaybeUninit<T>>(t)(h);
            fm_foreach_MaybeUninit_own::<T>(tl, t);
            close foreach(cons(h, tl), own::<std::mem::MaybeUninit<T>>(t));
        }
    }
}

pred_ctor next_chunk__Guard_bor<T>(
    t_eff: thread_id_t,
    arr: *[std::mem::MaybeUninit<T>],
    init: usize,
    cid: i32
)() =
    (strip_pointer_metadata(arr as pointer) as *std::mem::MaybeUninit<T>)[..arr.len()] |-> ?ms
    &*& [1/2]ghost_cell::<bool>(cid, ?dropped)
    &*& if dropped { true } else { foreach(take(init, ms), std::mem::maybe_uninit_init_own::<T>(t_eff)) };

pred_ctor half_gc_true(cid: i32)() =
    [1/2]ghost_cell::<bool>(cid, true);

pred<'a, T> <iter::adapters::filter_map::next_chunk__Guard<'a, T>>.own(t, g) =
    0 <= g.initialized &*& g.initialized <= g.array.len()
    &*& exists::<i32>(?cid)
    &*& [1/2]ghost_cell::<bool>(cid, false)
    &*& full_borrow('a, next_chunk__Guard_bor::<T>(if is_Send(typeid(T)) { default_tid() } else { t }, g.array, g.initialized, cid));

lem iter::adapters::filter_map::next_chunk__Guard_own_mono<'a0, 'a1, T>()
    req type_interp::<T>()
        &*& iter::adapters::filter_map::next_chunk__Guard_own::<'a0, T>(?t, ?v)
        &*& lifetime_inclusion('a1, 'a0) == true;
    ens type_interp::<T>()
        &*& iter::adapters::filter_map::next_chunk__Guard_own::<'a1, T>(t, iter::adapters::filter_map::next_chunk__Guard::<'a1, T> { array: v.array, initialized: upcast(v.initialized) });
{
    open iter::adapters::filter_map::next_chunk__Guard_own::<'a0, T>(t, v);
    open exists::<i32>(?cid);
    std::marker::upcast_refl::<usize>(v.initialized);
    full_borrow_mono('a0, 'a1, next_chunk__Guard_bor::<T>(if is_Send(typeid(T)) { default_tid() } else { t }, v.array, v.initialized, cid));
    close exists::<i32>(cid);
    close iter::adapters::filter_map::next_chunk__Guard_own::<'a1, T>(t, iter::adapters::filter_map::next_chunk__Guard::<'a1, T> { array: v.array, initialized: upcast(v.initialized) });
}

lem iter::adapters::filter_map::next_chunk__Guard_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>()
        &*& is_Send(typeid(iter::adapters::filter_map::next_chunk__Guard<'a, T>)) == true
        &*& iter::adapters::filter_map::next_chunk__Guard_own::<'a, T>(?t0, ?v);
    ens type_interp::<T>()
        &*& iter::adapters::filter_map::next_chunk__Guard_own::<'a, T>(t1, v);
{
    open iter::adapters::filter_map::next_chunk__Guard_own::<'a, T>(t0, v);
    open exists::<i32>(?cid);
    std::mem::is_Send_mut_slice_MaybeUninit::<'a, T>();
    close exists::<i32>(cid);
    close iter::adapters::filter_map::next_chunk__Guard_own::<'a, T>(t1, v);
}

lem open_guard_own<A: ?Sized, T>(t: thread_id_t, p: *iter::adapters::filter_map::next_chunk__Guard<A, T>)
    req *p |-> ?g &*& <iter::adapters::filter_map::next_chunk__Guard<A, T>>.own(t, g);
    ens *p |-> g
        &*& 0 <= g.initialized &*& g.initialized <= g.array.len()
        &*& exists::<i32>(?cid)
        &*& [1/2]ghost_cell::<bool>(cid, false)
        &*& full_borrow(lft_of(typeid(A)), next_chunk__Guard_bor::<T>(if is_Send(typeid(T)) { default_tid() } else { t }, g.array, g.initialized, cid));
{
    open iter::adapters::filter_map::next_chunk__Guard_own::<A, T>(t, g);
}

pred_ctor fm_chunk_inv<B, F, N>(
    arr_sl: *[std::mem::MaybeUninit<B>],
    p_init: *usize,
    p_f: *F
)(
    t: thread_id_t,
    env: std_tuple_3_<&'static mut [std::mem::MaybeUninit<B>], &'static mut usize, &'static mut F>
) =
    env.0 == arr_sl &*& env.1 == p_init &*& env.2 == p_f
    &*& arr_sl.len() == int_of_const(typeid(N))
    &*& *p_init |-> ?k &*& 0 <= k &*& k < int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= usize::MAX
    &*& *p_f |-> ?fv &*& <F>.own(t, fv)
    &*& (strip_pointer_metadata(arr_sl as pointer) as *std::mem::MaybeUninit<B>)[..int_of_const(typeid(N))] |-> ?elems
    &*& foreach(take(k, elems), std::mem::maybe_uninit_init_own::<B>(t));

pred_ctor fm_chunk_done<B, F, N>(
    arr_sl: *[std::mem::MaybeUninit<B>],
    p_init: *usize,
    p_f: *F
)(
    t: thread_id_t,
    env: std_tuple_3_<&'static mut [std::mem::MaybeUninit<B>], &'static mut usize, &'static mut F>,
    r: ops::ControlFlow<(), ()>
) =
    env.0 == arr_sl &*& env.1 == p_init &*& env.2 == p_f
    &*& arr_sl.len() == int_of_const(typeid(N))
    &*& *p_init |-> int_of_const(typeid(N)) &*& 0 < int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= usize::MAX
    &*& *p_f |-> ?fv &*& <F>.own(t, fv)
    &*& (strip_pointer_metadata(arr_sl as pointer) as *std::mem::MaybeUninit<B>)[..int_of_const(typeid(N))] |-> ?elems
    &*& foreach(elems, std::mem::maybe_uninit_init_own::<B>(t));
@*/
impl<I, F> FilterMap<I, F> {
    pub(in crate::iter) const fn new(iter: I, f: F) -> FilterMap<I, F> {
        FilterMap { iter, f }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<I: fmt::Debug, F> fmt::Debug for FilterMap<I, F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FilterMap").field("iter", &self.iter).finish()
    }
}

fn filter_map_fold<T, B, Acc>(
    mut f: impl FnMut(T) -> Option<B>,
    mut fold: impl FnMut(Acc, B) -> Acc,
) -> impl FnMut(Acc, T) -> Acc {
    move |acc, item| match f(item) {
        Some(x) => fold(acc, x),
        None => acc,
    }
}

fn filter_map_try_fold<'a, T, B, Acc, R: Try<Output = Acc>>(
    f: &'a mut impl FnMut(T) -> Option<B>,
    mut fold: impl FnMut(Acc, B) -> R + 'a,
) -> impl FnMut(Acc, T) -> R + 'a {
    move |acc, item| match f(item) {
        Some(x) => fold(acc, x),
        None => try { acc },
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<B, I: Iterator, F> Iterator for FilterMap<I, F>
where
    F: FnMut(I::Item) -> Option<B>,
{
    type Item = B;

    #[inline]
    fn next(&mut self) -> Option<B> {
        self.iter.find_map(&mut self.f)
    }

    #[inline]
    fn next_chunk<const N: usize>(
        &mut self,
    ) -> Result<[Self::Item; N], array::IntoIter<Self::Item, N>>
    //@ req thread_token(?t) &*& 0 < int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= usize::MAX &*& *self |-> ?s0 &*& <FilterMap<I, F>>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& <FilterMap<I, F>>.own(t, s1) &*& <std::result::Result<[B; N], array::IntoIter<B, N>>>.own(t, result) &*& array::upper_bound_chunk_res(<FilterMap<I, F>>.iter_upper_bound(s0), int_of_const(typeid(N)), result) == true;
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?s1 &*& <FilterMap<I, F>>.own(t, s1);
    {
        //@ open <FilterMap<I, F>>.own(t, s0);
        //@ open_points_to(self);
        let mut array: [MaybeUninit<Self::Item>; N] = [const { MaybeUninit::uninit() }; N];
        //@ Array_to_array::<std::mem::MaybeUninit<B>, N>(&array);

        struct Guard<'a, T> {
            array: &'a mut [MaybeUninit<T>],
            initialized: usize,
        }

        impl<T> Drop for Guard<'_, T> {
            #[inline]
            fn drop(&mut self) {
                //@ open_full_borrow_content(_t, self);
                //@ open_guard_own(_t, self);
                //@ assert *self |-> ?g;
                //@ open exists::<i32>(?cid);
                //@ let t_eff = if is_Send(typeid(T)) { default_tid() } else { _t };
                //@ assert full_borrow(?k_arr, next_chunk__Guard_bor::<T>(t_eff, g.array, g.initialized, cid));
                //@ open_full_borrow_strong_(k_arr, next_chunk__Guard_bor::<T>(t_eff, g.array, g.initialized, cid));
                //@ open next_chunk__Guard_bor::<T>(t_eff, g.array, g.initialized, cid)();
                //@ assert (strip_pointer_metadata(g.array as pointer) as *std::mem::MaybeUninit<T>)[..g.array.len()] |-> ?ms0;
                /*@ {
                if is_Send(typeid(T)) {
                    produce_type_interp::<T>();
                    array::maybe_uninit_foreach_send::<T>(take(g.initialized, ms0), default_tid(), _t);
                    leak type_interp::<T>();
                }
                open_points_to(self);
                } @*/
                if const { crate::mem::needs_drop::<T>() } {
                    //@ array_split::<std::mem::MaybeUninit<T>>(strip_pointer_metadata(g.array as pointer) as *std::mem::MaybeUninit<T>, g.initialized);
                    // SAFETY: self.initialized is always <= N, which also is the length of the array.
                    unsafe {
                        self.array.get_unchecked_mut(..self.initialized).assume_init_drop();
                    }
                    //@ array_join::<std::mem::MaybeUninit<T>>(strip_pointer_metadata(g.array as pointer) as *std::mem::MaybeUninit<T>);
                } else {
                    //@ leak foreach(take(g.initialized, ms0), std::mem::maybe_uninit_init_own::<T>(_t));
                }
                /*@ {
                ghost_cell_mutate::<bool>(cid, true);
                leak [1/2]ghost_cell::<bool>(cid, true);
                close half_gc_true(cid)();
                assert (strip_pointer_metadata(g.array as pointer) as *std::mem::MaybeUninit<T>)[..g.array.len()] |-> ?ms_end;
                fm_foreach_MaybeUninit_own::<T>(ms_end, _t);
                close slice_full_borrow_content::<std::mem::MaybeUninit<T>>(_t, g.array)();
                produce_lem_ptr_chunk restore_full_borrow_(
                    half_gc_true(cid),
                    slice_full_borrow_content::<std::mem::MaybeUninit<T>>(_t, g.array),
                    next_chunk__Guard_bor::<T>(t_eff, g.array, g.initialized, cid)
                )() {
                    open half_gc_true(cid)();
                    open slice_full_borrow_content::<std::mem::MaybeUninit<T>>(_t, g.array)();
                    leak foreach(_, own::<std::mem::MaybeUninit<T>>(_t));
                    close next_chunk__Guard_bor::<T>(t_eff, g.array, g.initialized, cid)();
                } {
                    close_full_borrow_strong_();
                }
                } @*/
            }
        }

        let mut guard = Guard { array: &mut array, initialized: 0 };

        //@ open_points_to(&guard);
        //@ assert guard.array |-> ?arr_sl;
        //@ let p_init = &guard.initialized;
        //@ let p_f = &(*self).f;
        //@ close foreach(nil, std::mem::maybe_uninit_init_own::<B>(t));
        /*@ {
        close fm_chunk_inv::<B, F, N>(arr_sl, p_init, p_f)(
            t,
            std_tuple_3_::<&'static mut [std::mem::MaybeUninit<B>], &'static mut usize, &'static mut F> {
                0: arr_sl,
                1: p_init,
                2: p_f,
            }
        );
        produce_fn_ptr_chunk std::iter::TryForEachFn<
            'static,
            std_tuple_3_<&'static mut [std::mem::MaybeUninit<B>], &'static mut usize, &'static mut F>,
            <I as iter::Iterator>::Item,
            ops::ControlFlow<(), ()>
        >(next_chunk__closure_0::<B, I, F, N, 'static>)(
            ops::cf_is_continue,
            fm_chunk_inv::<B, F, N>(arr_sl, p_init, p_f),
            fm_chunk_done::<B, F, N>(arr_sl, p_init, p_f)
        )(closure_env, element) {
            open fm_chunk_inv::<B, F, N>(arr_sl, p_init, p_f)(?t_c, ?f0_c);
            let res_c = call();
            match res_c {
                ControlFlow::Continue(u_c) => {
                    close fm_chunk_inv::<B, F, N>(arr_sl, p_init, p_f)(t_c, f0_c);
                }
                ControlFlow::Break(u_c) => {
                    close fm_chunk_done::<B, F, N>(arr_sl, p_init, p_f)(t_c, f0_c, res_c);
                }
            }
        }
        } @*/
        let result = self.iter.try_for_each(|element| /*@
            req thread_token(?t_cl)
                &*& *closure_env |-> ?env0
                &*& env0.0.len() == int_of_const(typeid(N))
                &*& *env0.1 |-> ?k0 &*& 0 <= k0 &*& k0 < int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= usize::MAX
                &*& *env0.2 |-> ?f0 &*& <F>.own(t_cl, f0)
                &*& (strip_pointer_metadata(env0.0 as pointer) as *std::mem::MaybeUninit<B>)[..int_of_const(typeid(N))] |-> ?elems0
                &*& foreach(take(k0, elems0), std::mem::maybe_uninit_init_own::<B>(t_cl))
                &*& < <I as iter::Iterator>::Item>.own(t_cl, element);
            ens thread_token(t_cl)
                &*& *closure_env |-> env0
                &*& *env0.2 |-> ?f1 &*& <F>.own(t_cl, f1)
                &*& (strip_pointer_metadata(env0.0 as pointer) as *std::mem::MaybeUninit<B>)[..int_of_const(typeid(N))] |-> ?elems1
                &*& match result {
                    ControlFlow::Continue(u_c) =>
                        *env0.1 |-> ?k1 &*& 0 <= k1 &*& k1 < int_of_const(typeid(N))
                        &*& foreach(take(k1, elems1), std::mem::maybe_uninit_init_own::<B>(t_cl)),
                    ControlFlow::Break(u_b) =>
                        *env0.1 |-> int_of_const(typeid(N))
                        &*& foreach(elems1, std::mem::maybe_uninit_init_own::<B>(t_cl)),
                };
            on_unwind_ens thread_token(t_cl);
        @*/ {
            let idx = guard.initialized;
            //@ std::marker::close_tuple_1_own::< <I as iter::Iterator>::Item>(t_cl, std_tuple_1_::< <I as iter::Iterator>::Item> { 0: element });
            let val = (self.f)(element);
            //@ assert [?f_val](val |-> ?val_v);
            //@ let val_ref = precreate_ref(&val);
            //@ init_ref_readonly(val_ref, 1/2);
            guard.initialized = idx + val.is_some() as usize;
            //@ end_ref_readonly(val_ref);

            // SAFETY: Loop conditions ensure the index is in bounds.

            unsafe {
                //@ std::option::Option_Some_0_offset_within_limits::<B>(&val);
                let opt_payload_at: *const MaybeUninit<B> =
                    (&raw const val).byte_add(core::mem::offset_of!(Option<B>, Some.0)).cast();
                //@ let base_arr = strip_pointer_metadata(env0.0 as pointer) as *std::mem::MaybeUninit<B>;
                //@ fm_drop_succ::<std::mem::MaybeUninit<B>>(elems0, idx);
                //@ array_split::<std::mem::MaybeUninit<B>>(base_arr, idx);
                //@ open array(base_arr + idx, int_of_const(typeid(N)) - idx, drop(idx, elems0));
                let dst = guard.array.as_mut_ptr().add(idx);
                //@ std::option::open_Option_payload_as_MaybeUninit::<B>(&val);
                //@ assert [f_val](*opt_payload_at |-> ?mu_v);
                //@ points_to_limits::<std::mem::MaybeUninit<B>>(opt_payload_at);
                //@ close [f_val]array(opt_payload_at + 1, 0, nil);
                //@ close [f_val]array(opt_payload_at, 1, cons(mu_v, nil));
                //@ points_to_limits::<std::mem::MaybeUninit<B>>(dst);
                //@ assert *dst |-> ?old_dst_v;
                //@ close array(dst + 1, 0, nil);
                //@ close array(dst, 1, cons(old_dst_v, nil));
                crate::ptr::copy_nonoverlapping(opt_payload_at, dst, 1);
                //@ open [f_val]array(opt_payload_at, 1, cons(mu_v, nil));
                //@ open [f_val]array(opt_payload_at + 1, 0, nil);
                //@ std::option::close_Option_payload_as_MaybeUninit::<B>(&val);
                //@ open array(dst, 1, cons(mu_v, nil));
                //@ open array(dst + 1, 0, nil);
                //@ close array(base_arr + idx, int_of_const(typeid(N)) - idx, cons(mu_v, drop(idx + 1, elems0)));
                //@ array_join::<std::mem::MaybeUninit<B>>(base_arr);
                crate::mem::forget(val);
            };
            /*@ {
            fm_take_update_at::<std::mem::MaybeUninit<B>>(elems0, idx, mu_v);
            let elems_after = append(take(idx, elems0), cons(mu_v, drop(idx + 1, elems0)));
            open <std::option::Option<B>>.own(t_cl, val_v);
            match val_v {
                Option::Some(bv) => {
                    close std::mem::maybe_uninit_init_own::<B>(t_cl)(mu_v);
                    close foreach(nil, std::mem::maybe_uninit_init_own::<B>(t_cl));
                    close foreach(cons(mu_v, nil), std::mem::maybe_uninit_init_own::<B>(t_cl));
                    foreach_append(take(idx, elems0), cons(mu_v, nil));
                    if idx + 1 == int_of_const(typeid(N)) {
                        fm_take_all_eq::<std::mem::MaybeUninit<B>>(elems_after, int_of_const(typeid(N)));
                    }
                }
                Option::None => {}
            }
            } @*/

            if guard.initialized < N { ControlFlow::Continue(()) } else { ControlFlow::Break(()) }
        });

        /*@ {
        match result {
            ControlFlow::Break(u_b) => {
                open exists::<std_tuple_3_<&'static mut [std::mem::MaybeUninit<B>], &'static mut usize, &'static mut F>>(?env_end);
                open fm_chunk_done::<B, F, N>(arr_sl, p_init, p_f)(t, env_end, result);
            }
            ControlFlow::Continue(u_c) => {
                open exists::<std_tuple_3_<&'static mut [std::mem::MaybeUninit<B>], &'static mut usize, &'static mut F>>(?env_end);
                open fm_chunk_inv::<B, F, N>(arr_sl, p_init, p_f)(t, env_end);
            }
        }
        close_points_to(&guard);
        } @*/
        let guard = ManuallyDrop::new(guard);

        match result {
            ControlFlow::Break(()) => {
                /*@ {
                assert (&array as *std::mem::MaybeUninit<B>)[..int_of_const(typeid(N))] |-> ?elems_end;
                array_to_Array::<std::mem::MaybeUninit<B>, N>(&array);
                std::mem::Array_elems_Array_of_elems::<std::mem::MaybeUninit<B>, N>(elems_end);
                close_points_to(self);
                close <FilterMap<I, F>>.own(t, *self);
                } @*/
                // SAFETY: The loop above is only explicitly broken when the array has been fully initialized
                let res_arr = unsafe { MaybeUninit::array_assume_init(array) };
                //@ close Array_own::<B, N>()(t, res_arr);
                //@ close <std::result::Result<[B; N], array::IntoIter<B, N>>>.own(t, std::result::Result::Ok(res_arr));
                Ok(res_arr)
            }
            ControlFlow::Continue(()) => {
                /*@ {
                assert (&array as *std::mem::MaybeUninit<B>)[..int_of_const(typeid(N))] |-> ?elems_end;
                array_to_Array::<std::mem::MaybeUninit<B>, N>(&array);
                std::mem::Array_elems_Array_of_elems::<std::mem::MaybeUninit<B>, N>(elems_end);
                close_points_to(self);
                close <FilterMap<I, F>>.own(t, *self);
                } @*/
                let initialized = guard.initialized;
                // SAFETY: The range is in bounds since the loop breaks when reaching N elements.
                let it = unsafe { array::IntoIter::new_unchecked(array, 0..initialized) };
                //@ close <std::result::Result<[B; N], array::IntoIter<B, N>>>.own(t, std::result::Result::Err(it));
                Err(it)
            }
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let (_, upper) = self.iter.size_hint();
        (0, upper) // can't know a lower bound, due to the predicate
    }

    #[inline]
    fn try_fold<Acc, Fold, R>(&mut self, init: Acc, fold: Fold) -> R
    where
        Self: Sized,
        Fold: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        self.iter.try_fold(init, filter_map_try_fold(&mut self.f, fold))
    }

    #[inline]
    fn fold<Acc, Fold>(self, init: Acc, fold: Fold) -> Acc
    where
        Fold: FnMut(Acc, Self::Item) -> Acc,
    {
        self.iter.fold(init, filter_map_fold(self.f, fold))
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<B, I: DoubleEndedIterator, F> DoubleEndedIterator for FilterMap<I, F>
where
    F: FnMut(I::Item) -> Option<B>,
{
    #[inline]
    fn next_back(&mut self) -> Option<B> {
        #[inline]
        fn find<T, B>(
            f: &mut impl FnMut(T) -> Option<B>,
        ) -> impl FnMut((), T) -> ControlFlow<B> + '_ {
            move |(), x| match f(x) {
                Some(x) => ControlFlow::Break(x),
                None => ControlFlow::Continue(()),
            }
        }

        self.iter.try_rfold((), find(&mut self.f)).break_value()
    }

    #[inline]
    fn try_rfold<Acc, Fold, R>(&mut self, init: Acc, fold: Fold) -> R
    where
        Self: Sized,
        Fold: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        self.iter.try_rfold(init, filter_map_try_fold(&mut self.f, fold))
    }

    #[inline]
    fn rfold<Acc, Fold>(self, init: Acc, fold: Fold) -> Acc
    where
        Fold: FnMut(Acc, Self::Item) -> Acc,
    {
        self.iter.rfold(init, filter_map_fold(self.f, fold))
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl<B, I: FusedIterator, F> FusedIterator for FilterMap<I, F> where F: FnMut(I::Item) -> Option<B> {}

#[unstable(issue = "none", feature = "trusted_fused")]
unsafe impl<I: TrustedFused, F> TrustedFused for FilterMap<I, F> {}

#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<I, F> SourceIter for FilterMap<I, F>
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
unsafe impl<I: InPlaceIterable, F> InPlaceIterable for FilterMap<I, F> {
    const EXPAND_BY: Option<NonZero<usize>> = I::EXPAND_BY;
    const MERGE_BY: Option<NonZero<usize>> = I::MERGE_BY;
}
