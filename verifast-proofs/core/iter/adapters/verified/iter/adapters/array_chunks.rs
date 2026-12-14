use crate::array;
use crate::iter::adapters::SourceIter;
use crate::iter::{FusedIterator, InPlaceIterable, TrustedFused, TrustedRandomAccessNoCoerce};
use crate::num::NonZero;
use crate::ops::{ControlFlow, NeverShortCircuit, Try};

/// An iterator over `N` elements of the iterator at a time.
///
/// The chunks do not overlap. If `N` does not divide the length of the
/// iterator, then the last up to `N-1` elements will be omitted.
///
/// This `struct` is created by the [`array_chunks`][Iterator::array_chunks]
/// method on [`Iterator`]. See its documentation for more.
#[derive(Debug, Clone)]
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[unstable(feature = "iter_array_chunks", issue = "100450")]
pub struct ArrayChunks<I: Iterator, const N: usize> {
    iter: I,
    remainder: Option<array::IntoIter<I::Item, N>>,
}

/*@
pred<I, N> <iter::adapters::array_chunks::ArrayChunks<I, N>>.own(t, s) =
    0 < int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= usize::MAX
    &*& <I>.own(t, s.iter)
    &*& type_interp::<std::option::Option<array::IntoIter< <I as iter::Iterator>::Item, N>>>()
    &*& <std::option::Option<array::IntoIter< <I as iter::Iterator>::Item, N>>>.own(t, s.remainder);

lem iter::adapters::array_chunks::ArrayChunks_drop<I, N: ?Sized>()
    req iter::adapters::array_chunks::ArrayChunks_own::<I, N>(?t, ?s);
    ens <I>.own(t, s.iter) &*& <std::option::Option<array::IntoIter< <I as iter::Iterator>::Item, N>>>.own(t, s.remainder);
{
    open iter::adapters::array_chunks::ArrayChunks_own::<I, N>(t, s);
    leak type_interp::<std::option::Option<array::IntoIter< <I as iter::Iterator>::Item, N>>>();
}

lem iter::adapters::array_chunks::ArrayChunks_send<I, N: ?Sized>(t1: thread_id_t)
    req type_interp::<I>() &*& type_interp::<N>()
        &*& is_Send(typeid(iter::adapters::array_chunks::ArrayChunks<I, N>)) == true
        &*& iter::adapters::array_chunks::ArrayChunks_own::<I, N>(?t0, ?v);
    ens type_interp::<I>() &*& type_interp::<N>()
        &*& iter::adapters::array_chunks::ArrayChunks_own::<I, N>(t1, v);
{
    open iter::adapters::array_chunks::ArrayChunks_own::<I, N>(t0, v);
    Send::send::<I>(t0, t1, v.iter);
    Send::send::<std::option::Option<array::IntoIter< <I as iter::Iterator>::Item, N>>>(t0, t1, v.remainder);
    close iter::adapters::array_chunks::ArrayChunks_own::<I, N>(t1, v);
}

pred_ctor ac_from_fn_inv<I, N>(
    p_i: *usize,
    p_iter: *I,
    base_i: usize,
    tr_sz: usize,
    tr_id: usize
)(
    t: thread_id_t,
    env: std_tuple_2_<&'static usize, &'static mut I>,
    local: i32
) =
    env.0 == p_i &*& env.1 == p_iter
    &*& [1/2](*p_i |-> base_i)
    &*& 0 <= local &*& local <= int_of_const(typeid(N))
    &*& 0 <= base_i &*& base_i + int_of_const(typeid(N)) <= tr_sz &*& tr_sz <= usize::MAX
    &*& *p_iter |-> ?it &*& std::iter::tra_active::<I>(t, it, tr_id, tr_sz)
    &*& iter::tra_slots::<I>(t, tr_id, base_i + local, base_i + int_of_const(typeid(N)));
@*/

impl<I, const N: usize> ArrayChunks<I, N>
where
    I: Iterator,
{
    #[track_caller]
    pub(in crate::iter) const fn new(iter: I) -> Self
    //@ req thread_token(?t) &*& <I>.own(t, iter);
    //@ ens thread_token(t) &*& <iter::adapters::array_chunks::ArrayChunks<I, N>>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        assert!(N != 0, "chunk size must be non-zero");
        let rem = None;
        //@ produce_type_interp::<std::option::Option<array::IntoIter< <I as iter::Iterator>::Item, N>>>();
        //@ close <std::option::Option<array::IntoIter< <I as iter::Iterator>::Item, N>>>.own(t, rem);
        let res = Self { iter, remainder: rem };
        //@ close <iter::adapters::array_chunks::ArrayChunks<I, N>>.own(t, res);
        res
    }

    /// Returns an iterator over the remaining elements of the original iterator
    /// that are not going to be returned by this iterator. The returned
    /// iterator will yield at most `N-1` elements.
    ///
    /// # Example
    /// ```
    /// # // Also serves as a regression test for https://github.com/rust-lang/rust/issues/123333
    /// # #![feature(iter_array_chunks)]
    /// let x = [1,2,3,4,5].into_iter().array_chunks::<2>();
    /// let mut rem = x.into_remainder();
    /// assert_eq!(rem.next(), Some(5));
    /// assert_eq!(rem.next(), None);
    /// ```
    #[unstable(feature = "iter_array_chunks", issue = "100450")]
    #[inline]
    pub fn into_remainder(mut self) -> array::IntoIter<I::Item, N> {
        if self.remainder.is_none() {
            while let Some(_) = self.next() {}
        }
        self.remainder.unwrap_or_default()
    }
}

#[unstable(feature = "iter_array_chunks", issue = "100450")]
impl<I, const N: usize> Iterator for ArrayChunks<I, N>
where
    I: Iterator,
{
    type Item = [I::Item; N];

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.try_for_each(ControlFlow::Break).break_value()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let (lower, upper) = self.iter.size_hint();

        (lower / N, upper.map(|n| n / N))
    }

    #[inline]
    fn count(self) -> usize {
        self.iter.count() / N
    }

    fn try_fold<B, F, R>(&mut self, init: B, mut f: F) -> R
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> R,
        R: Try<Output = B>,
    {
        let mut acc = init;
        loop {
            match self.iter.next_chunk() {
                Ok(chunk) => acc = f(acc, chunk)?,
                Err(remainder) => {
                    // Make sure to not overwrite `self.remainder` with an empty array
                    // when `next` is called after `ArrayChunks` exhaustion.
                    self.remainder.get_or_insert(remainder);

                    break try { acc };
                }
            }
        }
    }

    fn fold<B, F>(self, init: B, f: F) -> B
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> B,
    {
        <Self as SpecFold>::fold(self, init, f)
    }
}

#[unstable(feature = "iter_array_chunks", issue = "100450")]
impl<I, const N: usize> DoubleEndedIterator for ArrayChunks<I, N>
where
    I: DoubleEndedIterator + ExactSizeIterator,
{
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.try_rfold((), |(), x| ControlFlow::Break(x)).break_value()
    }

    fn try_rfold<B, F, R>(&mut self, init: B, mut f: F) -> R
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> R,
        R: Try<Output = B>,
    {
        // We are iterating from the back we need to first handle the remainder.
        self.next_back_remainder();

        let mut acc = init;

        // NB remainder is handled by `next_back_remainder`, so
        // `next_chunk_back` can't return `Err` with non-empty remainder
        // (assuming correct `I as ExactSizeIterator` impl).
        while let Ok(chunk) = self.iter.next_chunk_back() {
            acc = f(acc, chunk)?
        }

        try { acc }
    }

    impl_fold_via_try_fold! { rfold -> try_rfold }
}

impl<I, const N: usize> ArrayChunks<I, N>
where
    I: DoubleEndedIterator + ExactSizeIterator,
{
    /// Updates `self.remainder` such that `self.iter.len` is divisible by `N`.
    fn next_back_remainder(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?s0 &*& <iter::adapters::array_chunks::ArrayChunks<I, N>>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& <iter::adapters::array_chunks::ArrayChunks<I, N>>.own(t, s1);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?s1 &*& <iter::adapters::array_chunks::ArrayChunks<I, N>>.own(t, s1);
    {
        //@ open <iter::adapters::array_chunks::ArrayChunks<I, N>>.own(t, s0);
        //@ open_points_to(self);
        //@ let rem_ref = precreate_ref(&(*self).remainder);
        //@ init_ref_readonly(rem_ref, 1/2);
        // Make sure to not override `self.remainder` with an empty array
        // when `next_back` is called after `ArrayChunks` exhaustion.
        if self.remainder.is_some() {
            //@ end_ref_readonly(rem_ref);
            //@ close_points_to(self);
            //@ close <iter::adapters::array_chunks::ArrayChunks<I, N>>.own(t, *self);
            return;
        }
        //@ end_ref_readonly(rem_ref);

        // We use the `ExactSizeIterator` implementation of the underlying
        // iterator to know how many remaining elements there are.
        //@ let k_len = begin_lifetime();
        //@ let it_ref = precreate_ref(&(*self).iter);
        //@ close_full_borrow_content::<I>(t, &(*self).iter);
        //@ borrow(k_len, <I>.full_borrow_content(t, &(*self).iter));
        //@ produce_type_interp::<I>();
        //@ share_full_borrow::<I>(k_len, t, &(*self).iter);
        //@ init_ref_share::<I>(k_len, t, it_ref);
        //@ leak type_interp::<I>();
        //@ open_frac_borrow(k_len, ref_initialized_(it_ref), 1/2);
        //@ open [?f_it]ref_initialized_::<I>(it_ref)();
        let iter_len = self.iter.len();
        //@ close [f_it]ref_initialized_::<I>(it_ref)();
        //@ close_frac_borrow(f_it, ref_initialized_(it_ref));
        //@ end_lifetime(k_len);
        //@ borrow_end(k_len, <I>.full_borrow_content(t, &(*self).iter));
        //@ open_full_borrow_content::<I>(t, &(*self).iter);
        //@ div_rem_nonneg(iter_len, int_of_const(typeid(N)));
        let rem = iter_len % N;

        //@ let k_rem = begin_lifetime();
        //@ close_full_borrow_content::<I>(t, &(*self).iter);
        //@ borrow(k_rem, <I>.full_borrow_content(t, &(*self).iter));
        // Take the last `rem` elements out of `self.iter`.
        let mut remainder;
        {
            //@ let_lft 'rem = k_rem;
            //@ close_ref_mut_own::<'rem, I>(t, &(*self).iter);
            // SAFETY: `unwrap_err` always succeeds because x % N < N for all x.
            remainder = unsafe {
                self.iter
                    .by_ref/*@::<I, 'rem>@*/()
                    .rev/*@::<&'rem mut I>@*/()
                    .take/*@::<iter::Rev<&'rem mut I>>@*/(rem)
                    .next_chunk()
                    .unwrap_err_unchecked()
            };
            //@ leak <iter::adapters::take::Take<iter::Rev<&'rem mut I>>>.own(t, _);
        }
        //@ end_lifetime(k_rem);
        //@ borrow_end(k_rem, <I>.full_borrow_content(t, &(*self).iter));
        //@ open_full_borrow_content::<I>(t, &(*self).iter);

        // We used `.rev()` above, so we need to re-reverse the reminder
        //@ open <std::result::Result<[ <I as iter::Iterator>::Item; N], array::IntoIter< <I as iter::Iterator>::Item, N>>>.own(t, _);
        //@ open <array::IntoIter< <I as iter::Iterator>::Item, N>>.own(t, _);
        //@ close_points_to(&remainder);
        //@ close <array::IntoIter< <I as iter::Iterator>::Item, N>>.own(t, remainder);
        let rem_sl = remainder.as_mut_slice();
        rem_sl.reverse();
        //@ array::IntoIter_slice_unborrow::< <I as iter::Iterator>::Item, N>(t, &remainder, rem_sl);
        //@ open_points_to(&remainder);
        let some_rem = Some(remainder);
        //@ close <std::option::Option<array::IntoIter< <I as iter::Iterator>::Item, N>>>.own(t, some_rem);
        self.remainder = some_rem;
        //@ close_points_to(self);
        //@ close <iter::adapters::array_chunks::ArrayChunks<I, N>>.own(t, *self);
    }
}

#[unstable(feature = "iter_array_chunks", issue = "100450")]
impl<I, const N: usize> FusedIterator for ArrayChunks<I, N> where I: FusedIterator {}

#[unstable(issue = "none", feature = "trusted_fused")]
unsafe impl<I, const N: usize> TrustedFused for ArrayChunks<I, N> where I: TrustedFused + Iterator {}

#[unstable(feature = "iter_array_chunks", issue = "100450")]
impl<I, const N: usize> ExactSizeIterator for ArrayChunks<I, N>
where
    I: ExactSizeIterator,
{
    #[inline]
    fn len(&self) -> usize {
        self.iter.len() / N
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.iter.len() < N
    }
}

trait SpecFold: Iterator {
    fn fold<B, F>(self, init: B, f: F) -> B
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> B;
}

impl<I, const N: usize> SpecFold for ArrayChunks<I, N>
where
    I: Iterator,
{
    #[inline]
    default fn fold<B, F>(mut self, init: B, f: F) -> B
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> B,
    {
        self.try_fold(init, NeverShortCircuit::wrap_mut_2(f)).0
    }
}

impl<I, const N: usize> SpecFold for ArrayChunks<I, N>
where
    I: Iterator + TrustedRandomAccessNoCoerce,
{
    #[inline]
    fn fold<B, F>(mut self, init: B, mut f: F) -> B
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> B,
    //@ req thread_token(?t) &*& <iter::adapters::array_chunks::ArrayChunks<I, N>>.own(t, self) &*& [_]std::iter::trusted_random_access::<I>() &*& <B>.own(t, init) &*& <F>.own(t, f);
    //@ ens thread_token(t) &*& <B>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        //@ open <iter::adapters::array_chunks::ArrayChunks<I, N>>.own(t, self);
        //@ open_points_to(&self);
        let mut accum = init;
        //@ assert self.iter |-> ?it0;
        //@ iter::open_tra_own::<I>(t, it0);
        //@ assert std::iter::tra_active::<I>(t, it0, ?tr_id, ?tr_sz);
        //@ let k_sz = begin_lifetime();
        //@ let it_ref = precreate_ref(&self.iter);
        //@ std::iter::tra_active_borrow_share::<I>(k_sz, t, &self.iter, it_ref);
        //@ open_frac_borrow(k_sz, ref_initialized_(it_ref), 1/2);
        //@ open [?f_sz]ref_initialized_::<I>(it_ref)();
        let inner_len = self.iter.size();
        //@ close [f_sz]ref_initialized_::<I>(it_ref)();
        //@ close_frac_borrow(f_sz, ref_initialized_(it_ref));
        //@ end_lifetime(k_sz);
        //@ std::iter::tra_active_size_hint::<I>(k_sz, t, &self.iter);
        //@ std::iter::tra_active_unborrow_share::<I>(k_sz, t, &self.iter);
        //@ assert std::iter::tra_active::<I>(t, it0, tr_id, inner_len);
        let mut i = 0;
        // Use a while loop because (0..len).step_by(N) doesn't optimize well.
        loop {
            /*@
            inv thread_token(t)
                &*& 0 < int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= usize::MAX
                &*& i |-> ?i_v &*& 0 <= i_v &*& i_v <= inner_len &*& inner_len <= usize::MAX
                &*& self.iter |-> ?it_cur &*& std::iter::tra_active::<I>(t, it_cur, tr_id, inner_len)
                &*& iter::tra_slots::<I>(t, tr_id, i_v, inner_len)
                &*& self.remainder |-> ?rem_cur &*& <std::option::Option<array::IntoIter< <I as iter::Iterator>::Item, N>>>.own(t, rem_cur)
                &*& type_interp::<std::option::Option<array::IntoIter< <I as iter::Iterator>::Item, N>>>()
                &*& <B>.own(t, accum)
                &*& f |-> ?f_cur &*& <F>.own(t, f_cur);
            @*/
            if !(inner_len - i >= N) {
                break;
            }
            //@ let base_i = i_v;
            //@ iter::tra_slots_split_at::<I>(t, tr_id, base_i, base_i + int_of_const(typeid(N)), inner_len);
            //@ let i_ref = precreate_ref(&i);
            //@ init_ref_readonly(i_ref, 1/2);
            //@ let p_iter = &self.iter;
            /*@ {
            close ac_from_fn_inv::<I, N>(i_ref, p_iter, base_i, inner_len, tr_id)(
                t,
                std_tuple_2_::<&'static usize, &'static mut I> {
                    0: i_ref,
                    1: p_iter,
                },
                0
            );
            produce_fn_ptr_chunk std::array::FromFn<
                'static,
                std_tuple_2_<&'static usize, &'static mut I>,
                <I as iter::Iterator>::Item
            >(fold__closure_0::<I, N, B, F, 'static>)(
                int_of_const(typeid(N)),
                ac_from_fn_inv::<I, N>(i_ref, p_iter, base_i, inner_len, tr_id)
            )(closure_env, idx) {
                open ac_from_fn_inv::<I, N>(i_ref, p_iter, base_i, inner_len, tr_id)(?t_c, ?f0_c, idx);
                let res_c = call();
                close ac_from_fn_inv::<I, N>(i_ref, p_iter, base_i, inner_len, tr_id)(t_c, f0_c, idx + 1);
            }
            } @*/
            let chunk = crate::array::from_fn(|local| /*@
                req thread_token(?t_cl)
                    &*& *closure_env |-> ?env0
                    &*& [1/2](*env0.0 |-> ?bi)
                    &*& 0 <= local &*& local < int_of_const(typeid(N))
                    &*& *env0.1 |-> ?it_cl0 &*& std::iter::tra_active::<I>(t_cl, it_cl0, ?id_cl, ?sz_cl)
                    &*& 0 <= bi &*& bi + int_of_const(typeid(N)) <= sz_cl &*& sz_cl <= usize::MAX
                    &*& iter::tra_slots::<I>(t_cl, id_cl, bi + local, bi + int_of_const(typeid(N)));
                ens thread_token(t_cl)
                    &*& *closure_env |-> env0
                    &*& [1/2](*env0.0 |-> bi)
                    &*& *env0.1 |-> ?it_cl1 &*& std::iter::tra_active::<I>(t_cl, it_cl1, id_cl, sz_cl)
                    &*& iter::tra_slots::<I>(t_cl, id_cl, bi + local + 1, bi + int_of_const(typeid(N)))
                    &*& < <I as iter::Iterator>::Item>.own(t_cl, result);
                on_unwind_ens thread_token(t_cl);
            @*/ {
                //@ open iter::tra_slots::<I>(t_cl, id_cl, bi + local, bi + int_of_const(typeid(N)));
                // SAFETY: The method consumes the iterator and the loop condition ensures that
                // all accesses are in bounds and only happen once.
                unsafe {
                    let idx = i + local;
                    self.iter.__iterator_get_unchecked(idx)
                }
            });
            /*@ {
            open exists::<std_tuple_2_<&'static usize, &'static mut I>>(?env_end);
            open ac_from_fn_inv::<I, N>(i_ref, p_iter, base_i, inner_len, tr_id)(t, env_end, int_of_const(typeid(N)));
            open iter::tra_slots::<I>(t, tr_id, base_i + int_of_const(typeid(N)), base_i + int_of_const(typeid(N)));
            end_ref_readonly(i_ref);
            std::marker::close_tuple_2_own::<B, [<I as iter::Iterator>::Item; N]>(t, std_tuple_2_::<B, [<I as iter::Iterator>::Item; N]> { 0: accum, 1: chunk });
            } @*/
            accum = f(accum, chunk);
            i += N;
        }
        //@ assert i |-> ?i_end &*& self.iter |-> ?it_end;
        //@ iter::tra_slots_discard::<I>(t, tr_id, i_end, inner_len);
        //@ std::iter::tra_active_to_own_for_drop::<I>(t, it_end);
        //@ leak type_interp::<std::option::Option<array::IntoIter< <I as iter::Iterator>::Item, N>>>();

        // unlike try_fold this method does not need to take care of the remainder
        // since `self` will be dropped

        accum
    }
}

#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<I, const N: usize> SourceIter for ArrayChunks<I, N>
where
    I: SourceIter + Iterator,
{
    type Source = I::Source;

    #[inline]
    unsafe fn as_inner(&mut self) -> &mut I::Source {
        // SAFETY: unsafe function forwarding to unsafe function with the same requirements
        unsafe { SourceIter::as_inner(&mut self.iter) }
    }
}

#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<I: InPlaceIterable + Iterator, const N: usize> InPlaceIterable for ArrayChunks<I, N> {
    const EXPAND_BY: Option<NonZero<usize>> = I::EXPAND_BY;
    const MERGE_BY: Option<NonZero<usize>> = const {
        match (I::MERGE_BY, NonZero::new(N)) {
            (Some(m), Some(n)) => m.checked_mul(n),
            _ => None,
        }
    };
}
