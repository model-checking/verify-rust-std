use crate::cmp;
use crate::iter::adapters::SourceIter;
use crate::iter::{FusedIterator, InPlaceIterable, TrustedFused, TrustedLen, TrustedRandomAccess};
use crate::num::NonZero;
use crate::ops::{ControlFlow, Try};

/// An iterator that only iterates over the first `n` iterations of `iter`.
///
/// This `struct` is created by the [`take`] method on [`Iterator`]. See its
/// documentation for more.
///
/// [`take`]: Iterator::take
/// [`Iterator`]: trait.Iterator.html
#[derive(Clone, Debug)]
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[stable(feature = "rust1", since = "1.0.0")]
pub struct Take<I> {
    iter: I,
    n: usize,
}

/*@
fix take_upper_bound<I>(s: iter::adapters::take::Take<I>) -> option<i32> {
    some(s.n)
}
type_pred_def for<I> <iter::adapters::take::Take<I>>.iter_upper_bound = take_upper_bound::<I>;

pred<I> <iter::adapters::take::Take<I>>.own(t, s) =
    <I>.own(t, s.iter) &*& 0 <= s.n &*& s.n <= usize::MAX;

// `Take<I>: TrustedLen` needs `I: TrustedLen`. The next `n` calls of `Take::next` return `Some` if
// the next `n` calls of `I::next` do and `n <= s.n`.
pred take_tl_owned_<I>(t: thread_id_t, s: iter::adapters::take::Take<I>, n: i32) =
    <I>.trusted_len_owned(t, s.iter, ?k) &*& 0 <= s.n &*& s.n <= usize::MAX &*& n <= k &*& n <= s.n;

pred_ctor take_tl_owned<I>()(t: thread_id_t, s: iter::adapters::take::Take<I>, n: i32) =
    take_tl_owned_::<I>(t, s, n);

type_pred_def for<I> <iter::adapters::take::Take<I>>.trusted_len_owned = take_tl_owned::<I>;

// What `Take::next` in mode `m` keeps while it calls `self.iter.next()` in mode `mi`; `n0` is `self.n`
// before the call.
pred take_next_frame(n0: i32, m: iter::next_mode, mi: iter::next_mode) =
    if !iter::next_mode_counted(m) {
        mi == iter::next_plain
    } else {
        iter::next_mode_counted(mi) == true &*&
        iter::next_mode_count(m) <= iter::next_mode_count(mi) &*& iter::next_mode_count(m) <= n0
    };

lem take_next_enter<I>(t: thread_id_t, s0: iter::adapters::take::Take<I>, m: iter::next_mode)
    req iter::next_pre::<iter::adapters::take::Take<I>>(t, s0, m) &*& s0.n != 0;
    ens iter::next_pre::<I>(t, s0.iter, ?mi) &*& take_next_frame(s0.n, m, mi) &*& 0 < s0.n &*& s0.n <= usize::MAX;
{
    open iter::next_pre::<iter::adapters::take::Take<I>>(t, s0, m);
    if !iter::next_mode_counted(m) {
        open <iter::adapters::take::Take<I>>.own(t, s0);
        close iter::next_pre::<I>(t, s0.iter, iter::next_plain);
        close take_next_frame(s0.n, m, iter::next_plain);
    } else {
        let n = iter::next_mode_count(m);
        open take_tl_owned::<I>()(t, s0, n);
        open take_tl_owned_::<I>(t, s0, n);
        assert <I>.trusted_len_owned(t, s0.iter, ?k);
        close iter::next_pre::<I>(t, s0.iter, iter::next_counted(k));
        close take_next_frame(s0.n, m, iter::next_counted(k));
    }
}

lem take_next_exit<I, T>(t: thread_id_t, s0: iter::adapters::take::Take<I>, it1: I, m: iter::next_mode, mi: iter::next_mode, r: std::option::Option<T>)
    req take_next_frame(s0.n, m, mi) &*& iter::next_post::<I, T>(t, s0.iter, it1, mi, r) &*& 0 < s0.n &*& s0.n <= usize::MAX;
    ens iter::next_post::<iter::adapters::take::Take<I>, T>(t, s0, iter::adapters::take::Take::<I> { iter: it1, n: s0.n - 1 }, m, r);
{
    let s1 = iter::adapters::take::Take::<I> { iter: it1, n: s0.n - 1 };
    open take_next_frame(s0.n, m, mi);
    open iter::next_post::<I, T>(t, s0.iter, it1, mi, r);
    if !iter::next_mode_counted(m) {
        close <iter::adapters::take::Take<I>>.own(t, s1);
        close iter::next_post::<iter::adapters::take::Take<I>, T>(t, s0, s1, m, r);
    } else {
        let n = iter::next_mode_count(m);
        close take_tl_owned_::<I>(t, s1, n - 1);
        close take_tl_owned::<I>()(t, s1, n - 1);
        close iter::next_post::<iter::adapters::take::Take<I>, T>(t, s0, s1, m, r);
    }
}

lem take_next_none<I, T>(t: thread_id_t, s0: iter::adapters::take::Take<I>, m: iter::next_mode)
    req iter::next_pre::<iter::adapters::take::Take<I>>(t, s0, m) &*& s0.n == 0;
    ens iter::next_post::<iter::adapters::take::Take<I>, T>(t, s0, s0, m, std::option::Option::None);
{
    open iter::next_pre::<iter::adapters::take::Take<I>>(t, s0, m);
    if !iter::next_mode_counted(m) {
        close iter::next_post::<iter::adapters::take::Take<I>, T>(t, s0, s0, m, std::option::Option::None);
    } else {
        let n = iter::next_mode_count(m);
        open take_tl_owned::<I>()(t, s0, n);
        open take_tl_owned_::<I>(t, s0, n);
        assert false;
    }
}

lem iter::adapters::take::Take_drop<I>()
    req iter::adapters::take::Take_own::<I>(?t, ?s);
    ens <I>.own(t, s.iter) &*& <usize>.own(t, s.n);
{
    open iter::adapters::take::Take_own::<I>(t, s);
    close usize_own(t, s.n);
}

lem iter::adapters::take::Take_own_mono<I0, I1>()
    req type_interp::<I0>() &*& type_interp::<I1>() &*& iter::adapters::take::Take_own::<I0>(?t, ?v) &*& is_subtype_of::<I0, I1>() == true;
    ens type_interp::<I0>() &*& type_interp::<I1>() &*& iter::adapters::take::Take_own::<I1>(t, iter::adapters::take::Take::<I1> { iter: upcast(v.iter), n: upcast(v.n) });
{
    open iter::adapters::take::Take_own::<I0>(t, v);
    std::marker::upcast_refl::<usize>(v.n);
    own_mono::<I0, I1>(t, v.iter);
    close iter::adapters::take::Take_own::<I1>(t, iter::adapters::take::Take::<I1> { iter: upcast(v.iter), n: upcast(v.n) });
}

lem iter::adapters::take::Take_send<I>(t1: thread_id_t)
    req type_interp::<I>() &*& is_Send(typeid(iter::adapters::take::Take<I>)) == true &*& iter::adapters::take::Take_own::<I>(?t0, ?v);
    ens type_interp::<I>() &*& iter::adapters::take::Take_own::<I>(t1, v);
{
    open iter::adapters::take::Take_own::<I>(t0, v);
    Send::send::<I>(t0, t1, v.iter);
    close iter::adapters::take::Take_own::<I>(t1, v);
}
@*/

impl<I> Take<I> {
    pub(in crate::iter) const fn new(iter: I, n: usize) -> Take<I>
    //@ req thread_token(?t) &*& <I>.own(t, iter) &*& 0 <= n &*& n <= usize::MAX;
    //@ ens thread_token(t) &*& <iter::adapters::take::Take<I>>.own(t, result) &*& result.n == n;
    //@ on_unwind_ens thread_token(t);
    {
        let res = Take { iter, n };
        //@ close <iter::adapters::take::Take<I>>.own(t, res);
        res
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<I> Iterator for Take<I>
where
    I: Iterator,
{
    type Item = <I as Iterator>::Item;

    #[inline]
    fn next(&mut self) -> Option<<I as Iterator>::Item>
    //@ req thread_token(?t) &*& *self |-> ?s0 &*& iter::next_pre::<iter::adapters::take::Take<I>>(t, s0, ?m);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& iter::next_post::<iter::adapters::take::Take<I>, <I as iter::Iterator>::Item>(t, s0, s1, m, result) &*& <std::option::Option< <I as iter::Iterator>::Item>>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?s1 &*& <iter::adapters::take::Take<I>>.own(t, s1);
    {
        //@ open_points_to(self);
        if self.n != 0 {
            //@ take_next_enter::<I>(t, s0, m);
            //@ assert take_next_frame(s0.n, m, ?mi);
            self.n -= 1;
            let opt = self.iter.next();
            //@ assert (*self).iter |-> ?it1;
            //@ take_next_exit::<I, <I as iter::Iterator>::Item>(t, s0, it1, m, mi, opt);
            //@ close_points_to(self);
            opt
        } else {
            //@ take_next_none::<I, <I as iter::Iterator>::Item>(t, s0, m);
            //@ close_points_to(self);
            let res = None;
            //@ close <std::option::Option< <I as iter::Iterator>::Item>>.own(t, res);
            res
        }
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<I::Item> {
        if self.n > n {
            self.n -= n + 1;
            self.iter.nth(n)
        } else {
            if self.n > 0 {
                self.iter.nth(self.n - 1);
                self.n = 0;
            }
            None
        }
    }

    #[inline]
    fn count(mut self) -> usize {
        if self.n == 0 {
            return 0;
        }
        // Advancing consumes the same elements `next` would have yielded,
        // while benefiting from the inner iterator's `advance_by` fast path.
        match self.iter.advance_by(self.n) {
            Ok(()) => self.n,
            Err(remaining) => self.n - remaining.get(),
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.n == 0 {
            return (0, Some(0));
        }

        let (lower, upper) = self.iter.size_hint();

        let lower = cmp::min(lower, self.n);

        let upper = match upper {
            Some(x) if x < self.n => Some(x),
            _ => Some(self.n),
        };

        (lower, upper)
    }

    #[inline]
    fn try_fold<Acc, Fold, R>(&mut self, init: Acc, fold: Fold) -> R
    where
        Fold: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        fn check<'a, T, Acc, R: Try<Output = Acc>>(
            n: &'a mut usize,
            mut fold: impl FnMut(Acc, T) -> R + 'a,
        ) -> impl FnMut(Acc, T) -> ControlFlow<R, Acc> + 'a {
            move |acc, x| {
                *n -= 1;
                let r = fold(acc, x);
                if *n == 0 { ControlFlow::Break(r) } else { ControlFlow::from_try(r) }
            }
        }

        if self.n == 0 {
            try { init }
        } else {
            let n = &mut self.n;
            self.iter.try_fold(init, check(n, fold)).into_try()
        }
    }

    #[inline]
    fn fold<B, F>(self, init: B, f: F) -> B
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> B,
    {
        Self::spec_fold(self, init, f)
    }

    #[inline]
    fn for_each<F: FnMut(Self::Item)>(self, f: F) {
        Self::spec_for_each(self, f)
    }

    #[inline]
    #[rustc_inherit_overflow_checks]
    fn advance_by(&mut self, n: usize) -> Result<(), NonZero<usize>> {
        let min = self.n.min(n);
        let rem = match self.iter.advance_by(min) {
            Ok(()) => 0,
            Err(rem) => rem.get(),
        };
        let advanced = min - rem;
        self.n -= advanced;
        NonZero::new(n - advanced).map_or(Ok(()), Err)
    }
}

#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<I> SourceIter for Take<I>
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
unsafe impl<I: InPlaceIterable> InPlaceIterable for Take<I> {
    const EXPAND_BY: Option<NonZero<usize>> = I::EXPAND_BY;
    const MERGE_BY: Option<NonZero<usize>> = I::MERGE_BY;
}

#[stable(feature = "double_ended_take_iterator", since = "1.38.0")]
impl<I> DoubleEndedIterator for Take<I>
where
    I: DoubleEndedIterator + ExactSizeIterator,
{
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.n == 0 {
            None
        } else {
            let n = self.n;
            self.n -= 1;
            self.iter.nth_back(self.iter.len().saturating_sub(n))
        }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        let len = self.iter.len();
        if self.n > n {
            let m = len.saturating_sub(self.n) + n;
            self.n -= n + 1;
            self.iter.nth_back(m)
        } else {
            if len > 0 {
                self.iter.nth_back(len - 1);
            }
            None
        }
    }

    #[inline]
    fn try_rfold<Acc, Fold, R>(&mut self, init: Acc, fold: Fold) -> R
    where
        Self: Sized,
        Fold: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        if self.n == 0 {
            try { init }
        } else {
            let len = self.iter.len();
            if len > self.n && self.iter.nth_back(len - self.n - 1).is_none() {
                try { init }
            } else {
                self.iter.try_rfold(init, fold)
            }
        }
    }

    #[inline]
    fn rfold<Acc, Fold>(mut self, init: Acc, fold: Fold) -> Acc
    where
        Self: Sized,
        Fold: FnMut(Acc, Self::Item) -> Acc,
    {
        if self.n == 0 {
            init
        } else {
            let len = self.iter.len();
            if len > self.n && self.iter.nth_back(len - self.n - 1).is_none() {
                init
            } else {
                self.iter.rfold(init, fold)
            }
        }
    }

    #[inline]
    #[rustc_inherit_overflow_checks]
    fn advance_back_by(&mut self, n: usize) -> Result<(), NonZero<usize>> {
        // The amount by which the inner iterator needs to be shortened for it to be
        // at most as long as the take() amount.
        let trim_inner = self.iter.len().saturating_sub(self.n);
        // The amount we need to advance inner to fulfill the caller's request.
        // take(), advance_by() and len() all can be at most usize, so we don't have to worry
        // about having to advance more than usize::MAX here.
        let advance_by = trim_inner.saturating_add(n);

        let remainder = match self.iter.advance_back_by(advance_by) {
            Ok(()) => 0,
            Err(rem) => rem.get(),
        };
        let advanced_by_inner = advance_by - remainder;
        let advanced_by = advanced_by_inner - trim_inner;
        self.n -= advanced_by;
        NonZero::new(n - advanced_by).map_or(Ok(()), Err)
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<I> ExactSizeIterator for Take<I> where I: ExactSizeIterator {}

#[stable(feature = "fused", since = "1.26.0")]
impl<I> FusedIterator for Take<I> where I: FusedIterator {}

#[unstable(issue = "none", feature = "trusted_fused")]
unsafe impl<I: TrustedFused> TrustedFused for Take<I> {}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<I: TrustedLen> TrustedLen for Take<I> {}

trait SpecTake: Iterator {
    fn spec_fold<B, F>(self, init: B, f: F) -> B
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> B;

    fn spec_for_each<F: FnMut(Self::Item)>(self, f: F);
}

impl<I: Iterator> SpecTake for Take<I> {
    #[inline]
    default fn spec_fold<B, F>(mut self, init: B, f: F) -> B
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> B,
    {
        use crate::ops::NeverShortCircuit;
        self.try_fold(init, NeverShortCircuit::wrap_mut_2(f)).0
    }

    #[inline]
    default fn spec_for_each<F: FnMut(Self::Item)>(mut self, f: F) {
        // The default implementation would use a unit accumulator, so we can
        // avoid a stateful closure by folding over the remaining number
        // of items we wish to return instead.
        fn check<'a, Item>(
            mut action: impl FnMut(Item) + 'a,
        ) -> impl FnMut(usize, Item) -> Option<usize> + 'a {
            move |more, x| {
                action(x);
                more.checked_sub(1)
            }
        }

        let remaining = self.n;
        if remaining > 0 {
            self.iter.try_fold(remaining - 1, check(f));
        }
    }
}

impl<I: Iterator + TrustedRandomAccess> SpecTake for Take<I> {
    #[inline]
    fn spec_fold<B, F>(mut self, init: B, mut f: F) -> B
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> B,
    //@ req thread_token(?t) &*& <iter::adapters::take::Take<I>>.own(t, self) &*& [_]std::iter::trusted_random_access::<I>() &*& <B>.own(t, init) &*& <F>.own(t, f);
    //@ ens thread_token(t) &*& <B>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        //@ open <iter::adapters::take::Take<I>>.own(t, self);
        //@ open_points_to(&self);
        //@ assert self.iter |-> ?it0 &*& self.n |-> ?n0;
        let mut acc = init;
        //@ iter::open_tra_own::<I>(t, it0);
        //@ assert std::iter::tra_active::<I>(t, it0, ?tr_id, ?tr_sz);
        //@ let k_sz = begin_lifetime();
        //@ let it_ref = precreate_ref(&self.iter);
        //@ std::iter::tra_active_borrow_share::<I>(k_sz, t, &self.iter, it_ref);
        //@ open_frac_borrow(k_sz, ref_initialized_(it_ref), 1/2);
        //@ open [?f_sz]ref_initialized_::<I>(it_ref)();
        let end = self.n.min(self.iter.size());
        //@ close [f_sz]ref_initialized_::<I>(it_ref)();
        //@ close_frac_borrow(f_sz, ref_initialized_(it_ref));
        //@ end_lifetime(k_sz);
        //@ std::iter::tra_active_size_hint::<I>(k_sz, t, &self.iter);
        //@ std::iter::tra_active_unborrow_share::<I>(k_sz, t, &self.iter);
        //@ iter::tra_slots_split_at::<I>(t, tr_id, 0, end, tr_sz);
        //@ iter::tra_slots_discard::<I>(t, tr_id, end, tr_sz);
        let r = 0..end;
        let mut r_iter = std::iter::IntoIterator::into_iter(r);
        loop { // for i in 0..end {
            //@ inv r_iter |-> ?r_iter_ &*& 0 <= r_iter_.start &*& r_iter_.start <= r_iter_.end &*& r_iter_.end == end &*& end <= tr_sz &*& tr_sz <= usize::MAX &*& thread_token(t) &*& self.iter |-> ?it_cur &*& std::iter::tra_active::<I>(t, it_cur, tr_id, tr_sz) &*& self.n |-> n0 &*& iter::tra_slots::<I>(t, tr_id, r_iter_.start, end) &*& <B>.own(t, acc) &*& f |-> ?f_cur &*& <F>.own(t, f_cur);
            let r_iter_ref = &mut r_iter;
            match std::iter::Iterator::next(r_iter_ref) {
                None => {
                    //@ open iter::tra_slots::<I>(t, tr_id, r_iter_.start, end);
                    break;
                }
                Some(i) => {
                    //@ open iter::tra_slots::<I>(t, tr_id, i, end);
                    // SAFETY: i < end <= self.iter.size() and we discard the iterator at the end
                    let val = unsafe { self.iter.__iterator_get_unchecked(i) };
                    //@ std::marker::close_tuple_2_own::<B, <I as iter::Iterator>::Item>(t, std_tuple_2_::<B, <I as iter::Iterator>::Item> { 0: acc, 1: val });
                    acc = f(acc, val);
                }
            }
        }
        //@ assert self.iter |-> ?it_end;
        //@ std::iter::tra_active_to_own_for_drop::<I>(t, it_end);
        acc
    }

    #[inline]
    fn spec_for_each<F: FnMut(Self::Item)>(mut self, mut f: F)
    //@ req thread_token(?t) &*& <iter::adapters::take::Take<I>>.own(t, self) &*& [_]std::iter::trusted_random_access::<I>() &*& <F>.own(t, f);
    //@ ens thread_token(t);
    //@ on_unwind_ens thread_token(t);
    {
        //@ open <iter::adapters::take::Take<I>>.own(t, self);
        //@ open_points_to(&self);
        //@ assert self.iter |-> ?it0 &*& self.n |-> ?n0;
        //@ iter::open_tra_own::<I>(t, it0);
        //@ assert std::iter::tra_active::<I>(t, it0, ?tr_id, ?tr_sz);
        //@ let k_sz = begin_lifetime();
        //@ let it_ref = precreate_ref(&self.iter);
        //@ std::iter::tra_active_borrow_share::<I>(k_sz, t, &self.iter, it_ref);
        //@ open_frac_borrow(k_sz, ref_initialized_(it_ref), 1/2);
        //@ open [?f_sz]ref_initialized_::<I>(it_ref)();
        let end = self.n.min(self.iter.size());
        //@ close [f_sz]ref_initialized_::<I>(it_ref)();
        //@ close_frac_borrow(f_sz, ref_initialized_(it_ref));
        //@ end_lifetime(k_sz);
        //@ std::iter::tra_active_size_hint::<I>(k_sz, t, &self.iter);
        //@ std::iter::tra_active_unborrow_share::<I>(k_sz, t, &self.iter);
        //@ iter::tra_slots_split_at::<I>(t, tr_id, 0, end, tr_sz);
        //@ iter::tra_slots_discard::<I>(t, tr_id, end, tr_sz);
        let r = 0..end;
        let mut r_iter = std::iter::IntoIterator::into_iter(r);
        loop { // for i in 0..end {
            //@ inv r_iter |-> ?r_iter_ &*& 0 <= r_iter_.start &*& r_iter_.start <= r_iter_.end &*& r_iter_.end == end &*& end <= tr_sz &*& tr_sz <= usize::MAX &*& thread_token(t) &*& self.iter |-> ?it_cur &*& std::iter::tra_active::<I>(t, it_cur, tr_id, tr_sz) &*& self.n |-> n0 &*& iter::tra_slots::<I>(t, tr_id, r_iter_.start, end) &*& f |-> ?f_cur &*& <F>.own(t, f_cur);
            let r_iter_ref = &mut r_iter;
            match std::iter::Iterator::next(r_iter_ref) {
                None => {
                    //@ open iter::tra_slots::<I>(t, tr_id, r_iter_.start, end);
                    break;
                }
                Some(i) => {
                    //@ open iter::tra_slots::<I>(t, tr_id, i, end);
                    // SAFETY: i < end <= self.iter.size() and we discard the iterator at the end
                    let val = unsafe { self.iter.__iterator_get_unchecked(i) };
                    //@ std::marker::close_tuple_1_own::< <I as iter::Iterator>::Item>(t, std_tuple_1_::< <I as iter::Iterator>::Item> { 0: val });
                    f(val);
                    //@ open_tuple_0_own(t);
                }
            }
        }
        //@ assert self.iter |-> ?it_end;
        //@ std::iter::tra_active_to_own_for_drop::<I>(t, it_end);
    }
}

#[stable(feature = "exact_size_take_repeat", since = "1.82.0")]
impl<T: Clone> DoubleEndedIterator for Take<crate::iter::Repeat<T>> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.next()
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        self.nth(n)
    }

    #[inline]
    fn try_rfold<Acc, Fold, R>(&mut self, init: Acc, fold: Fold) -> R
    where
        Self: Sized,
        Fold: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        self.try_fold(init, fold)
    }

    #[inline]
    fn rfold<Acc, Fold>(self, init: Acc, fold: Fold) -> Acc
    where
        Self: Sized,
        Fold: FnMut(Acc, Self::Item) -> Acc,
    {
        self.fold(init, fold)
    }

    #[inline]
    #[rustc_inherit_overflow_checks]
    fn advance_back_by(&mut self, n: usize) -> Result<(), NonZero<usize>> {
        self.advance_by(n)
    }
}

// Note: It may be tempting to impl DoubleEndedIterator for Take<RepeatWith>.
// One must fight that temptation since such implementation wouldn’t be correct
// because we have no way to return value of nth invocation of repeater followed
// by n-1st without remembering all results.

#[stable(feature = "exact_size_take_repeat", since = "1.82.0")]
impl<T: Clone> ExactSizeIterator for Take<crate::iter::Repeat<T>> {
    fn len(&self) -> usize {
        self.n
    }
}

#[stable(feature = "exact_size_take_repeat", since = "1.82.0")]
impl<F: FnMut() -> A, A> ExactSizeIterator for Take<crate::iter::RepeatWith<F>> {
    fn len(&self) -> usize {
        self.n
    }
}
