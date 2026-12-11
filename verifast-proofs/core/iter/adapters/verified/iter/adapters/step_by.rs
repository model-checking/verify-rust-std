use crate::intrinsics;
use crate::iter::{FusedIterator, TrustedLen, TrustedRandomAccess, from_fn};
#[cfg(kani)]
use crate::kani;
use crate::num::NonZero;
use crate::ops::{Range, Try};
use crate::range::RangeIter;
use crate::ub_checks::Invariant;

/// An iterator for stepping iterators by a custom amount.
///
/// This `struct` is created by the [`step_by`] method on [`Iterator`]. See
/// its documentation for more.
///
/// [`step_by`]: Iterator::step_by
/// [`Iterator`]: trait.Iterator.html
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[stable(feature = "iterator_step_by", since = "1.28.0")]
#[derive(Clone, Debug)]
pub struct StepBy<I> {
    /// This field is guaranteed to be preprocessed by the specialized `SpecRangeSetup::setup`
    /// in the constructor.
    /// For most iterators that processing is a no-op, but for Range<{integer}> types it is lossy
    /// which means the inner iterator cannot be returned to user code.
    /// Additionally this type-dependent preprocessing means specialized implementations
    /// cannot be used interchangeably.
    iter: I,
    /// This field is `step - 1`, aka the correct amount to pass to `nth` when iterating.
    /// It MUST NOT be `usize::MAX`, as `unsafe` code depends on being able to add one
    /// without the risk of overflow.  (This is important so that length calculations
    /// don't need to check for division-by-zero, for example.)
    step_minus_one: usize,
    first_take: bool,
}

/*@
pred_ctor StepBy_fields<I>(l: *iter::adapters::step_by::StepBy<I>, smo: usize, ft: bool)(;) =
    (*(&(*l).step_minus_one) |-> smo) &*& (*(&(*l).first_take) |-> ft) &*& iter::adapters::step_by::struct_StepBy_padding::<I>(l);

pred_ctor StepBy_fields_init<I>(l: *iter::adapters::step_by::StepBy<I>)(;) =
    ref_initialized(&(*l).step_minus_one) &*& ref_initialized(&(*l).first_take) &*& ref_padding_initialized(l);

pred<I> <iter::adapters::step_by::StepBy<I>>.own(t, s) =
    <I>.own(t, s.iter) &*& 0 <= s.step_minus_one &*& s.step_minus_one < usize::MAX;

pred<I> <iter::adapters::step_by::StepBy<I>>.share(k, t, l) =
    exists::<pair<usize, bool>>(pair(?smo, ?ft)) &*& 0 <= smo &*& smo < usize::MAX &*&
    [_](<I>.share(k, t, &(*l).iter)) &*&
    [_]frac_borrow(k, StepBy_fields::<I>(l, smo, ft));

lem iter::adapters::step_by::StepBy_drop<I>()
    req iter::adapters::step_by::StepBy_own::<I>(?t, ?s);
    ens <I>.own(t, s.iter) &*& <usize>.own(t, s.step_minus_one) &*& <bool>.own(t, s.first_take);
{
    open iter::adapters::step_by::StepBy_own::<I>(t, s);
    close usize_own(t, s.step_minus_one);
    close bool_own(t, s.first_take);
}

lem iter::adapters::step_by::StepBy_own_mono<I0, I1>()
    req type_interp::<I0>() &*& type_interp::<I1>() &*& iter::adapters::step_by::StepBy_own::<I0>(?t, ?v) &*& is_subtype_of::<I0, I1>() == true;
    ens type_interp::<I0>() &*& type_interp::<I1>() &*& iter::adapters::step_by::StepBy_own::<I1>(t, iter::adapters::step_by::StepBy::<I1> { iter: upcast(v.iter), step_minus_one: upcast(v.step_minus_one), first_take: upcast(v.first_take) });
{
    open iter::adapters::step_by::StepBy_own::<I0>(t, v);
    own_mono::<I0, I1>(t, v.iter);
    std::marker::upcast_refl::<usize>(v.step_minus_one);
    close iter::adapters::step_by::StepBy_own::<I1>(t, iter::adapters::step_by::StepBy::<I1> { iter: upcast(v.iter), step_minus_one: upcast(v.step_minus_one), first_take: upcast(v.first_take) });
}

lem iter::adapters::step_by::StepBy_share_mono<I>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *iter::adapters::step_by::StepBy<I>)
    req type_interp::<I>() &*& lifetime_inclusion(k1, k) == true &*& [_]iter::adapters::step_by::StepBy_share::<I>(k, t, l);
    ens type_interp::<I>() &*& [_]iter::adapters::step_by::StepBy_share::<I>(k1, t, l);
{
    open iter::adapters::step_by::StepBy_share::<I>(k, t, l);
    assert [_]exists::<pair<usize, bool>>(pair(?smo, ?ft));
    share_mono::<I>(k, k1, t, &(*l).iter);
    frac_borrow_mono(k, k1, StepBy_fields::<I>(l, smo, ft));
    close exists::<pair<usize, bool>>(pair(smo, ft));
    close iter::adapters::step_by::StepBy_share::<I>(k1, t, l);
    leak iter::adapters::step_by::StepBy_share::<I>(k1, t, l);
}

lem iter::adapters::step_by::StepBy_share_full<I>(k: lifetime_t, t: thread_id_t, l: *iter::adapters::step_by::StepBy<I>)
    req type_interp::<I>() &*& atomic_mask(MaskTop) &*& full_borrow(k, iter::adapters::step_by::StepBy_full_borrow_content::<I>(t, l)) &*& [?q]lifetime_token(k);
    ens type_interp::<I>() &*& atomic_mask(MaskTop) &*& [_]iter::adapters::step_by::StepBy_share::<I>(k, t, l) &*& [q]lifetime_token(k);
{
    let klong = open_full_borrow_strong_m(k, iter::adapters::step_by::StepBy_full_borrow_content::<I>(t, l), q);
    open iter::adapters::step_by::StepBy_full_borrow_content::<I>(t, l)();
    open iter::adapters::step_by::StepBy_own::<I>(t, ?s);
    open_points_to(l);
    let smo = s.step_minus_one;
    let ft = s.first_take;
    close_full_borrow_content::<I>(t, &(*l).iter);
    close StepBy_fields::<I>(l, smo, ft)();
    close sep(<I>.full_borrow_content(t, &(*l).iter), StepBy_fields::<I>(l, smo, ft))();
    produce_lem_ptr_chunk full_borrow_convert_strong(
        True,
        sep(<I>.full_borrow_content(t, &(*l).iter), StepBy_fields::<I>(l, smo, ft)),
        klong,
        iter::adapters::step_by::StepBy_full_borrow_content::<I>(t, l)
    )() {
        open True();
        open sep(<I>.full_borrow_content(t, &(*l).iter), StepBy_fields::<I>(l, smo, ft))();
        open_full_borrow_content::<I>(t, &(*l).iter);
        open StepBy_fields::<I>(l, smo, ft)();
        close_points_to(l);
        assert *l |-> ?s1;
        close iter::adapters::step_by::StepBy_own::<I>(t, s1);
        close iter::adapters::step_by::StepBy_full_borrow_content::<I>(t, l)();
    } {
        close True();
        close_full_borrow_strong_m(klong, iter::adapters::step_by::StepBy_full_borrow_content::<I>(t, l), sep(<I>.full_borrow_content(t, &(*l).iter), StepBy_fields::<I>(l, smo, ft)));
    }
    full_borrow_mono(klong, k, sep(<I>.full_borrow_content(t, &(*l).iter), StepBy_fields::<I>(l, smo, ft)));
    full_borrow_split_m(k, <I>.full_borrow_content(t, &(*l).iter), StepBy_fields::<I>(l, smo, ft));
    share_full_borrow_m::<I>(k, t, &(*l).iter);
    full_borrow_into_frac_m(k, StepBy_fields::<I>(l, smo, ft));
    close exists::<pair<usize, bool>>(pair(smo, ft));
    close iter::adapters::step_by::StepBy_share::<I>(k, t, l);
    leak iter::adapters::step_by::StepBy_share::<I>(k, t, l);
}

lem iter::adapters::step_by::init_ref_StepBy<I>(p: *iter::adapters::step_by::StepBy<I>)
    req type_interp::<I>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]iter::adapters::step_by::StepBy_share::<I>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<I>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]iter::adapters::step_by::StepBy_share::<I>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open iter::adapters::step_by::StepBy_share::<I>(k, t, x);
    assert [_]exists::<pair<usize, bool>>(pair(?smo, ?ft));
    iter::adapters::step_by::open_ref_init_perm_StepBy::<I>(p);
    init_ref_share_m::<I>(k, t, &(*p).iter);
    let klong = open_frac_borrow_strong_m(k, StepBy_fields::<I>(x, smo, ft), q);
    open [?f]StepBy_fields::<I>(x, smo, ft)();
    init_ref_readonly(&(*p).step_minus_one, 1/2);
    init_ref_readonly(&(*p).first_take, 1/2);
    iter::adapters::step_by::init_ref_padding_StepBy::<I>(p, 1/2);
    {
        pred P() = ref_padding_initialized(p) &*& ref_initialized(&(*p).step_minus_one) &*& ref_initialized(&(*p).first_take);
        close [1 - f/2]P();
        close [f/2]StepBy_fields_init::<I>(p)();
        open P();
    }
    {
        pred Ctx() =
            ref_padding_end_token(p, x, f/2) &*& [f/2]iter::adapters::step_by::struct_StepBy_padding::<I>(x) &*& [1 - f/2]ref_padding_initialized(p) &*&
            ref_readonly_end_token(&(*p).step_minus_one, &(*x).step_minus_one, f/2) &*& [f/2]((*x).step_minus_one |-> smo) &*& [1 - f/2]ref_initialized(&(*p).step_minus_one) &*&
            ref_readonly_end_token(&(*p).first_take, &(*x).first_take, f/2) &*& [f/2]((*x).first_take |-> ft) &*& [1 - f/2]ref_initialized(&(*p).first_take);
        produce_lem_ptr_chunk frac_borrow_convert_strong(
            Ctx,
            scaledp(f/2, sep_(StepBy_fields_init::<I>(p), StepBy_fields::<I>(p, smo, ft))),
            klong,
            f,
            StepBy_fields::<I>(x, smo, ft)
        )() {
            open scaledp(f/2, sep_(StepBy_fields_init::<I>(p), StepBy_fields::<I>(p, smo, ft)))();
            open sep_(StepBy_fields_init::<I>(p), StepBy_fields::<I>(p, smo, ft))();
            open StepBy_fields_init::<I>(p)();
            open StepBy_fields::<I>(p, smo, ft)();
            open Ctx();
            end_ref_readonly(&(*p).step_minus_one);
            end_ref_readonly(&(*p).first_take);
            iter::adapters::step_by::end_ref_padding_StepBy::<I>(p);
            close [f]StepBy_fields::<I>(x, smo, ft)();
        } {
            close Ctx();
            close [f/2]StepBy_fields::<I>(p, smo, ft)();
            close [f/2]sep_(StepBy_fields_init::<I>(p), StepBy_fields::<I>(p, smo, ft))();
            close scaledp(f/2, sep_(StepBy_fields_init::<I>(p), StepBy_fields::<I>(p, smo, ft)))();
            close_frac_borrow_strong_m();
            full_borrow_mono(klong, k, scaledp(f/2, sep_(StepBy_fields_init::<I>(p), StepBy_fields::<I>(p, smo, ft))));
            full_borrow_into_frac_m(k, scaledp(f/2, sep_(StepBy_fields_init::<I>(p), StepBy_fields::<I>(p, smo, ft))));
            frac_borrow_implies_scaled(k, f/2, sep_(StepBy_fields_init::<I>(p), StepBy_fields::<I>(p, smo, ft)));
            frac_borrow_split(k, StepBy_fields_init::<I>(p), StepBy_fields::<I>(p, smo, ft));
        }
    }
    frac_borrow_sep(k, ref_initialized_(&(*p).iter), StepBy_fields_init::<I>(p));
    produce_lem_ptr_chunk implies_frac(sep_(ref_initialized_(&(*p).iter), StepBy_fields_init::<I>(p)), ref_initialized_(p))() {
        open [?f1]sep_(ref_initialized_(&(*p).iter), StepBy_fields_init::<I>(p))();
        open [f1]ref_initialized_::<I>(&(*p).iter)();
        open [f1]StepBy_fields_init::<I>(p)();
        iter::adapters::step_by::close_ref_initialized_StepBy::<I>(p);
        close [f1]ref_initialized_::<iter::adapters::step_by::StepBy<I>>(p)();
    } {
        produce_lem_ptr_chunk implies_frac(ref_initialized_(p), sep_(ref_initialized_(&(*p).iter), StepBy_fields_init::<I>(p)))() {
            open [?f1]ref_initialized_::<iter::adapters::step_by::StepBy<I>>(p)();
            iter::adapters::step_by::open_ref_initialized_StepBy::<I>(p);
            close [f1]ref_initialized_::<I>(&(*p).iter)();
            close [f1]StepBy_fields_init::<I>(p)();
            close [f1]sep_(ref_initialized_(&(*p).iter), StepBy_fields_init::<I>(p))();
        } {
            frac_borrow_implies(k, sep_(ref_initialized_(&(*p).iter), StepBy_fields_init::<I>(p)), ref_initialized_(p));
        }
    }
    close exists::<pair<usize, bool>>(pair(smo, ft));
    close iter::adapters::step_by::StepBy_share::<I>(k, t, p);
    leak iter::adapters::step_by::StepBy_share::<I>(k, t, p);
}

lem iter::adapters::step_by::StepBy_send<I>(t1: thread_id_t)
    req type_interp::<I>() &*& is_Send(typeid(iter::adapters::step_by::StepBy<I>)) == true &*& iter::adapters::step_by::StepBy_own::<I>(?t0, ?v);
    ens type_interp::<I>() &*& iter::adapters::step_by::StepBy_own::<I>(t1, v);
{
    open iter::adapters::step_by::StepBy_own::<I>(t0, v);
    Send::send::<I>(t0, t1, v.iter);
    close iter::adapters::step_by::StepBy_own::<I>(t1, v);
}

lem iter::adapters::step_by::StepBy_sync<I>(t1: thread_id_t)
    req type_interp::<I>() &*& is_Sync(typeid(iter::adapters::step_by::StepBy<I>)) == true &*& [_]iter::adapters::step_by::StepBy_share::<I>(?k, ?t0, ?l);
    ens type_interp::<I>() &*& [_]iter::adapters::step_by::StepBy_share::<I>(k, t1, l);
{
    open iter::adapters::step_by::StepBy_share::<I>(k, t0, l);
    assert [_]exists::<pair<usize, bool>>(pair(?smo, ?ft));
    Sync::sync::<I>(k, t0, t1, &(*l).iter);
    close exists::<pair<usize, bool>>(pair(smo, ft));
    close iter::adapters::step_by::StepBy_share::<I>(k, t1, l);
    leak iter::adapters::step_by::StepBy_share::<I>(k, t1, l);
}
@*/

#[unstable(feature = "ub_checks", issue = "none")]
impl<I> Invariant for StepBy<I> {
    fn is_safe(&self) -> bool {
        self.step_minus_one < usize::MAX
    }
}

impl<I> StepBy<I> {
    #[inline]
    pub(in crate::iter) fn new(iter: I, step: usize) -> StepBy<I> {
        assert!(step != 0);
        let iter = <I as SpecRangeSetup<I>>::setup(iter, step);
        StepBy { iter, step_minus_one: step - 1, first_take: true }
    }

    /// The `step` that was originally passed to `Iterator::step_by(step)`,
    /// aka `self.step_minus_one + 1`.
    #[inline]
    fn original_step(&self) -> NonZero<usize>
    //@ req thread_token(?t) &*& [?q]lifetime_token(?k) &*& [_](<iter::adapters::step_by::StepBy<I>>.share(k, t, self));
    //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& <std::num::NonZero<usize>>.own(t, result) &*& result.get() > 0;
    //@ on_unwind_ens false;
    {
        //@ open <iter::adapters::step_by::StepBy<I>>.share(k, t, self);
        //@ assert [_]exists::<pair<usize, bool>>(pair(?smo, ?ft));
        //@ open_frac_borrow(k, StepBy_fields::<I>(self, smo, ft), q);
        //@ open [?f]StepBy_fields::<I>(self, smo, ft)();
        // SAFETY: By type invariant, `step_minus_one` cannot be `MAX`, which
        // means the addition cannot overflow and the result cannot be zero.
        let res = unsafe { NonZero::new_unchecked(intrinsics::unchecked_add(self.step_minus_one, 1)) };
        //@ close [f]StepBy_fields::<I>(self, smo, ft)();
        //@ close_frac_borrow(f, StepBy_fields::<I>(self, smo, ft));
        //@ std::num::close_NonZero_usize_own(t, res);
        res
    }
}

#[stable(feature = "iterator_step_by", since = "1.28.0")]
impl<I> Iterator for StepBy<I>
where
    I: Iterator,
{
    type Item = I::Item;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.spec_next()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.spec_size_hint()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        self.spec_nth(n)
    }

    fn try_fold<Acc, F, R>(&mut self, acc: Acc, f: F) -> R
    where
        F: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        self.spec_try_fold(acc, f)
    }

    #[inline]
    fn fold<Acc, F>(self, acc: Acc, f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    {
        self.spec_fold(acc, f)
    }
}

impl<I> StepBy<I>
where
    I: ExactSizeIterator,
{
    // The zero-based index starting from the end of the iterator of the
    // last element. Used in the `DoubleEndedIterator` implementation.
    fn next_back_index(&self) -> usize {
        let rem = self.iter.len() % self.original_step();
        if self.first_take { if rem == 0 { self.step_minus_one } else { rem - 1 } } else { rem }
    }
}

#[stable(feature = "double_ended_step_by_iterator", since = "1.38.0")]
impl<I> DoubleEndedIterator for StepBy<I>
where
    I: DoubleEndedIterator + ExactSizeIterator,
{
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.spec_next_back()
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        self.spec_nth_back(n)
    }

    fn try_rfold<Acc, F, R>(&mut self, init: Acc, f: F) -> R
    where
        F: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        self.spec_try_rfold(init, f)
    }

    #[inline]
    fn rfold<Acc, F>(self, init: Acc, f: F) -> Acc
    where
        Self: Sized,
        F: FnMut(Acc, Self::Item) -> Acc,
    {
        self.spec_rfold(init, f)
    }
}

// StepBy can only make the iterator shorter, so the len will still fit.
#[stable(feature = "iterator_step_by", since = "1.28.0")]
impl<I> ExactSizeIterator for StepBy<I> where I: ExactSizeIterator {}

// StepBy stops yielding items once the underlying iterator does, so it is fused
// whenever the underlying iterator is fused.
#[stable(feature = "step_by_fused", since = "1.99.0")]
impl<I> FusedIterator for StepBy<I> where I: FusedIterator {}

// SAFETY: This adapter is shortening. TrustedLen requires the upper bound to be calculated correctly.
// These requirements can only be satisfied when the upper bound of the inner iterator's upper
// bound is never `None`. I: TrustedRandomAccess happens to provide this guarantee while
// I: TrustedLen would not.
// This also covers the Range specializations since the ranges also implement TRA
#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<I> TrustedLen for StepBy<I> where I: Iterator + TrustedRandomAccess {}

trait SpecRangeSetup<T> {
    fn setup(inner: T, step: usize) -> T;
}

impl<T> SpecRangeSetup<T> for T {
    #[inline]
    default fn setup(inner: T, _step: usize) -> T {
        inner
    }
}

/// Specialization trait to optimize `StepBy<Range<{integer}>>` iteration.
///
/// # Safety
///
/// Technically this is safe to implement (look ma, no unsafe!), but in reality
/// a lot of unsafe code relies on ranges over integers being correct.
///
/// For correctness *all* public StepBy methods must be specialized
/// because `setup` drastically alters the meaning of the struct fields so that mixing
/// different implementations would lead to incorrect results.
unsafe trait StepByImpl<I> {
    type Item;

    fn spec_next(&mut self) -> Option<Self::Item>;

    fn spec_size_hint(&self) -> (usize, Option<usize>);

    fn spec_nth(&mut self, n: usize) -> Option<Self::Item>;

    fn spec_try_fold<Acc, F, R>(&mut self, acc: Acc, f: F) -> R
    where
        F: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>;

    fn spec_fold<Acc, F>(self, acc: Acc, f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc;
}

/// Specialization trait for double-ended iteration.
///
/// See also: `StepByImpl`
///
/// # Safety
///
/// The specializations must be implemented together with `StepByImpl`
/// where applicable. I.e. if `StepBy` does support backwards iteration
/// for a given iterator and that is specialized for forward iteration then
/// it must also be specialized for backwards iteration.
unsafe trait StepByBackImpl<I> {
    type Item;

    fn spec_next_back(&mut self) -> Option<Self::Item>
    where
        I: DoubleEndedIterator + ExactSizeIterator;

    fn spec_nth_back(&mut self, n: usize) -> Option<Self::Item>
    where
        I: DoubleEndedIterator + ExactSizeIterator;

    fn spec_try_rfold<Acc, F, R>(&mut self, init: Acc, f: F) -> R
    where
        I: DoubleEndedIterator + ExactSizeIterator,
        F: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>;

    fn spec_rfold<Acc, F>(self, init: Acc, f: F) -> Acc
    where
        I: DoubleEndedIterator + ExactSizeIterator,
        F: FnMut(Acc, Self::Item) -> Acc;
}

unsafe impl<I: Iterator> StepByImpl<I> for StepBy<I> {
    type Item = I::Item;

    #[inline]
    default fn spec_next(&mut self) -> Option<I::Item> {
        let step_size = if self.first_take { 0 } else { self.step_minus_one };
        self.first_take = false;
        self.iter.nth(step_size)
    }

    #[inline]
    default fn spec_size_hint(&self) -> (usize, Option<usize>) {
        #[inline]
        fn first_size(step: NonZero<usize>) -> impl Fn(usize) -> usize {
            move |n| if n == 0 { 0 } else { 1 + (n - 1) / step }
        }

        #[inline]
        fn other_size(step: NonZero<usize>) -> impl Fn(usize) -> usize {
            move |n| n / step
        }

        let (low, high) = self.iter.size_hint();

        if self.first_take {
            let f = first_size(self.original_step());
            (f(low), high.map(f))
        } else {
            let f = other_size(self.original_step());
            (f(low), high.map(f))
        }
    }

    #[inline]
    default fn spec_nth(&mut self, mut n: usize) -> Option<I::Item> {
        if self.first_take {
            self.first_take = false;
            let first = self.iter.next()?;
            if n == 0 {
                return Some(first);
            }
            n -= 1;
        }
        // n and self.step_minus_one are indices, we need to add 1 to get the amount of elements
        // When calling `.nth`, we need to subtract 1 again to convert back to an index
        let mut step = self.original_step().get();
        // n + 1 could overflow
        // thus, if n is usize::MAX, instead of adding one, we call .nth(step)
        if n == usize::MAX {
            self.iter.nth(step - 1)?;
        } else {
            n += 1;
        }

        // overflow handling
        loop {
            let mul = n.checked_mul(step);
            {
                if intrinsics::likely(mul.is_some()) {
                    return self.iter.nth(mul.unwrap() - 1);
                }
            }
            let div_n = usize::MAX / n;
            let div_step = usize::MAX / step;
            let nth_n = div_n * n;
            let nth_step = div_step * step;
            let nth = if nth_n > nth_step {
                step -= div_n;
                nth_n
            } else {
                n -= div_step;
                nth_step
            };

            self.iter.nth(nth - 1)?;
        }
    }

    default fn spec_try_fold<Acc, F, R>(&mut self, mut acc: Acc, mut f: F) -> R
    where
        F: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        #[inline]
        fn nth<I: Iterator>(
            iter: &mut I,
            step_minus_one: usize,
        ) -> impl FnMut() -> Option<I::Item> + '_ {
            move || iter.nth(step_minus_one)
        }

        if self.first_take {
            self.first_take = false;
            match self.iter.next() {
                None => return try { acc },
                Some(x) => acc = f(acc, x)?,
            }
        }
        from_fn(nth(&mut self.iter, self.step_minus_one)).try_fold(acc, f)
    }

    default fn spec_fold<Acc, F>(mut self, mut acc: Acc, mut f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    {
        #[inline]
        fn nth<I: Iterator>(
            iter: &mut I,
            step_minus_one: usize,
        ) -> impl FnMut() -> Option<I::Item> + '_ {
            move || iter.nth(step_minus_one)
        }

        if self.first_take {
            self.first_take = false;
            match self.iter.next() {
                None => return acc,
                Some(x) => acc = f(acc, x),
            }
        }
        from_fn(nth(&mut self.iter, self.step_minus_one)).fold(acc, f)
    }
}

unsafe impl<I: DoubleEndedIterator + ExactSizeIterator> StepByBackImpl<I> for StepBy<I> {
    type Item = I::Item;

    #[inline]
    default fn spec_next_back(&mut self) -> Option<Self::Item> {
        self.iter.nth_back(self.next_back_index())
    }

    #[inline]
    default fn spec_nth_back(&mut self, n: usize) -> Option<I::Item> {
        // `self.iter.nth_back(usize::MAX)` does the right thing here when `n`
        // is out of bounds because the length of `self.iter` does not exceed
        // `usize::MAX` (because `I: ExactSizeIterator`) and `nth_back` is
        // zero-indexed
        let n = n.saturating_mul(self.original_step().get()).saturating_add(self.next_back_index());
        self.iter.nth_back(n)
    }

    default fn spec_try_rfold<Acc, F, R>(&mut self, init: Acc, mut f: F) -> R
    where
        F: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        #[inline]
        fn nth_back<I: DoubleEndedIterator>(
            iter: &mut I,
            step_minus_one: usize,
        ) -> impl FnMut() -> Option<I::Item> + '_ {
            move || iter.nth_back(step_minus_one)
        }

        match self.next_back() {
            None => try { init },
            Some(x) => {
                let acc = f(init, x)?;
                from_fn(nth_back(&mut self.iter, self.step_minus_one)).try_fold(acc, f)
            }
        }
    }

    #[inline]
    default fn spec_rfold<Acc, F>(mut self, init: Acc, mut f: F) -> Acc
    where
        Self: Sized,
        F: FnMut(Acc, I::Item) -> Acc,
    {
        #[inline]
        fn nth_back<I: DoubleEndedIterator>(
            iter: &mut I,
            step_minus_one: usize,
        ) -> impl FnMut() -> Option<I::Item> + '_ {
            move || iter.nth_back(step_minus_one)
        }

        match self.next_back() {
            None => init,
            Some(x) => {
                let acc = f(init, x);
                from_fn(nth_back(&mut self.iter, self.step_minus_one)).fold(acc, f)
            }
        }
    }
}

/// For these implementations, `SpecRangeSetup` calculates the number
/// of iterations that will be needed and stores that in `iter.end`.
///
/// The various iterator implementations then rely on that to not need
/// overflow checking, letting loops just be counted instead.
///
/// These only work for unsigned types, and will need to be reworked
/// if you want to use it to specialize on signed types.
///
/// Currently these are only implemented for integers up to `usize` due to
/// correctness issues around `ExactSizeIterator` impls on 16bit platforms.
/// And since `ExactSizeIterator` is a prerequisite for backwards iteration
/// and we must consistently specialize backwards and forwards iteration
/// that makes the situation complicated enough that it's not covered
/// for now.
///
/// After `SpecRangeSetup::setup`, both `Range<T>` and its new-range wrapper
/// `RangeIter<T>` carry the cursor and countdown in the same underlying legacy
/// `Range`. This accessor exposes that shared range so one specialization can
/// serve both: it is an identity for `Range<T>` and unwraps the newtype for
/// `RangeIter<T>`, so it compiles away.
trait AsLegacyRange<T> {
    fn as_legacy_range(&self) -> &Range<T>;
    fn as_legacy_range_mut(&mut self) -> &mut Range<T>;
}

impl<T> AsLegacyRange<T> for Range<T> {
    #[inline]
    fn as_legacy_range(&self) -> &Range<T> {
        self
    }
    #[inline]
    fn as_legacy_range_mut(&mut self) -> &mut Range<T> {
        self
    }
}

impl<T> AsLegacyRange<T> for RangeIter<T> {
    #[inline]
    fn as_legacy_range(&self) -> &Range<T> {
        &self.0
    }
    #[inline]
    fn as_legacy_range_mut(&mut self) -> &mut Range<T> {
        &mut self.0
    }
}

macro_rules! spec_int_ranges {
    ($ctor:ident; $($t:ty)*) => ($(

        const _: () = assert!(usize::BITS >= <$t>::BITS);

        impl SpecRangeSetup<$ctor<$t>> for $ctor<$t> {
            #[inline]
            fn setup(mut r: $ctor<$t>, step: usize) -> $ctor<$t> {
                let inner_len = r.size_hint().0;
                // If step exceeds $t::MAX, then the count will be at most 1 and
                // thus always fit into $t.
                let yield_count = inner_len.div_ceil(step);
                // Turn the range end into an iteration counter
                r.as_legacy_range_mut().end = yield_count as $t;
                r
            }
        }

        unsafe impl StepByImpl<$ctor<$t>> for StepBy<$ctor<$t>> {
            #[inline]
            fn spec_next(&mut self) -> Option<$t> {
                // if a step size larger than the type has been specified fall back to
                // t::MAX, in which case remaining will be at most 1.
                let step = <$t>::try_from(self.original_step().get()).unwrap_or(<$t>::MAX);
                let r = self.iter.as_legacy_range_mut();
                let remaining = r.end;
                if remaining > 0 {
                    let val = r.start;
                    // this can only overflow during the last step, after which the value
                    // will not be used
                    r.start = val.wrapping_add(step);
                    r.end = remaining - 1;
                    Some(val)
                } else {
                    None
                }
            }

            #[inline]
            fn spec_size_hint(&self) -> (usize, Option<usize>) {
                let remaining = self.iter.as_legacy_range().end as usize;
                (remaining, Some(remaining))
            }

            // The methods below are all copied from the Iterator trait default impls.
            // We have to repeat them here so that the specialization overrides the StepByImpl defaults

            #[inline]
            fn spec_nth(&mut self, n: usize) -> Option<Self::Item> {
                self.advance_by(n).ok()?;
                self.next()
            }

            #[inline]
            fn spec_try_fold<Acc, F, R>(&mut self, init: Acc, mut f: F) -> R
                where
                    F: FnMut(Acc, Self::Item) -> R,
                    R: Try<Output = Acc>
            {
                let mut accum = init;
                while let Some(x) = self.next() {
                    accum = f(accum, x)?;
                }
                try { accum }
            }

            #[inline]
            fn spec_fold<Acc, F>(self, init: Acc, mut f: F) -> Acc
                where
                    F: FnMut(Acc, Self::Item) -> Acc
            {
                // if a step size larger than the type has been specified fall back to
                // t::MAX, in which case remaining will be at most 1.
                let step = <$t>::try_from(self.original_step().get()).unwrap_or(<$t>::MAX);
                let r = self.iter.as_legacy_range();
                let remaining = r.end;
                let mut acc = init;
                let mut val = r.start;
                for _ in 0..remaining {
                    acc = f(acc, val);
                    // this can only overflow during the last step, after which the value
                    // will no longer be used
                    val = val.wrapping_add(step);
                }
                acc
            }
        }
    )*)
}

macro_rules! spec_int_ranges_r {
    ($ctor:ident; $($t:ty)*) => ($(
        const _: () = assert!(usize::BITS >= <$t>::BITS);

        unsafe impl StepByBackImpl<$ctor<$t>> for StepBy<$ctor<$t>> {

            #[inline]
            fn spec_next_back(&mut self) -> Option<Self::Item> {
                let step = self.original_step().get() as $t;
                let r = self.iter.as_legacy_range_mut();
                let remaining = r.end;
                if remaining > 0 {
                    let start = r.start;
                    r.end = remaining - 1;
                    Some(start + step * (remaining - 1))
                } else {
                    None
                }
            }

            // The methods below are all copied from the Iterator trait default impls.
            // We have to repeat them here so that the specialization overrides the StepByImplBack defaults

            #[inline]
            fn spec_nth_back(&mut self, n: usize) -> Option<Self::Item> {
                if self.advance_back_by(n).is_err() {
                    return None;
                }
                self.next_back()
            }

            #[inline]
            fn spec_try_rfold<Acc, F, R>(&mut self, init: Acc, mut f: F) -> R
            where
                F: FnMut(Acc, Self::Item) -> R,
                R: Try<Output = Acc>
            {
                let mut accum = init;
                while let Some(x) = self.next_back() {
                    accum = f(accum, x)?;
                }
                try { accum }
            }

            #[inline]
            fn spec_rfold<Acc, F>(mut self, init: Acc, mut f: F) -> Acc
            where
                F: FnMut(Acc, Self::Item) -> Acc
            {
                let mut accum = init;
                while let Some(x) = self.next_back() {
                    accum = f(accum, x);
                }
                accum
            }
        }
    )*)
}

// The same specialization covers `Range<{integer}>` and the new-range iterator
// `RangeIter<{integer}>`, which wraps a `Range` (see `AsLegacyRange`).
//
// The backward (`_r`) specialization requires `ExactSizeIterator`. `RangeIter`
// implements it only for `usize`/`u8`/`u16` (see `range_exact_iter_impl!` in
// `range::iter`), narrower than `Range`, so `RangeIter`'s backward set omits
// `u32` even where `Range` includes it; `Range<u64>` is likewise omitted on
// 64-bit since its length can exceed `usize`.
#[cfg(target_pointer_width = "64")]
mod step_by_spec {
    use super::*;
    spec_int_ranges!(Range; u8 u16 u32 u64 usize);
    spec_int_ranges!(RangeIter; u8 u16 u32 u64 usize);
    spec_int_ranges_r!(Range; u8 u16 u32 usize);
    spec_int_ranges_r!(RangeIter; u8 u16 usize);
}

#[cfg(target_pointer_width = "32")]
mod step_by_spec {
    use super::*;
    spec_int_ranges!(Range; u8 u16 u32 usize);
    spec_int_ranges!(RangeIter; u8 u16 u32 usize);
    spec_int_ranges_r!(Range; u8 u16 u32 usize);
    spec_int_ranges_r!(RangeIter; u8 u16 usize);
}

#[cfg(target_pointer_width = "16")]
mod step_by_spec {
    use super::*;
    spec_int_ranges!(Range; u8 u16 usize);
    spec_int_ranges!(RangeIter; u8 u16 usize);
    spec_int_ranges_r!(Range; u8 u16 usize);
    spec_int_ranges_r!(RangeIter; u8 u16 usize);
}
