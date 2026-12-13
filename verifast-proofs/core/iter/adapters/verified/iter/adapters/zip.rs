use safety::requires;

use crate::cmp;
use crate::fmt::{self, Debug};
use crate::iter::{FusedIterator, InPlaceIterable, SourceIter, TrustedFused, TrustedLen};
#[cfg(kani)]
use crate::kani;
use crate::num::NonZero;

/// An iterator that iterates two other iterators simultaneously.
///
/// This `struct` is created by [`zip`] or [`Iterator::zip`].
/// See their documentation for more.
#[derive(Clone)]
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[stable(feature = "rust1", since = "1.0.0")]
pub struct Zip<A, B> {
    a: A,
    b: B,
    // index, len and a_len are only used by the specialized version of zip
    index: usize,
    len: usize,
}

/*@
fix zip_upper_bound<A, B>(s: iter::adapters::zip::Zip<A, B>) -> option<i32> {
    none
}
type_pred_def for<A, B> <iter::adapters::zip::Zip<A, B>>.iter_upper_bound = zip_upper_bound::<A, B>;

pred Zip_state<A, B>(t: thread_id_t, a: A, b: B, idx: usize, len: usize, is_tra: bool) =
    0 <= idx &*& idx <= len &*& len <= usize::MAX &*&
    if !is_tra {
        idx == 0 &*& len == 0 &*& <A>.own(t, a) &*& <B>.own(t, b)
    } else {
        std::iter::tra_active::<A>(t, a, ?id_a, ?sz_a) &*&
        std::iter::tra_active::<B>(t, b, ?id_b, ?sz_b) &*&
        len <= sz_a &*& sz_a <= usize::MAX &*&
        len <= sz_b &*& sz_b <= usize::MAX &*&
        iter::tra_slots::<A>(t, id_a, idx, len) &*&
        iter::tra_slots::<B>(t, id_b, idx, len) &*&
        (if len == sz_b && len < sz_a { iter::tra_slots::<A>(t, id_a, len, sz_a) } else { true }) &*&
        (if len == sz_a && len < sz_b { iter::tra_slots::<B>(t, id_b, len, sz_b) } else { true })
    };

pred<A, B> <iter::adapters::zip::Zip<A, B>>.own(t, s) =
    Zip_state::<A, B>(t, s.a, s.b, s.index, s.len, ?is_tra);

lem iter::adapters::zip::Zip_drop<A, B>()
    req iter::adapters::zip::Zip_own::<A, B>(?t, ?s);
    ens <A>.own(t, s.a) &*& <B>.own(t, s.b) &*& <usize>.own(t, s.index) &*& <usize>.own(t, s.len);
{
    open iter::adapters::zip::Zip_own::<A, B>(t, s);
    open Zip_state::<A, B>(t, s.a, s.b, s.index, s.len, ?is_tra);
    if is_tra {
        assert std::iter::tra_active::<A>(t, s.a, ?id_a, ?sz_a);
        assert std::iter::tra_active::<B>(t, s.b, ?id_b, ?sz_b);
        iter::tra_slots_discard::<A>(t, id_a, s.index, s.len);
        iter::tra_slots_discard::<B>(t, id_b, s.index, s.len);
        if s.len == sz_b && s.len < sz_a {
            iter::tra_slots_discard::<A>(t, id_a, s.len, sz_a);
        }
        if s.len == sz_a && s.len < sz_b {
            iter::tra_slots_discard::<B>(t, id_b, s.len, sz_b);
        }
        std::iter::tra_active_to_own_for_drop::<A>(t, s.a);
        std::iter::tra_active_to_own_for_drop::<B>(t, s.b);
    }
    close usize_own(t, s.index);
    close usize_own(t, s.len);
}

lem iter::adapters::zip::Zip_own_mono<A0, B0, A1, B1>()
    req type_interp::<A0>() &*& type_interp::<B0>() &*& type_interp::<A1>() &*& type_interp::<B1>() &*& iter::adapters::zip::Zip_own::<A0, B0>(?t, ?v) &*& is_subtype_of::<A0, A1>() == true &*& is_subtype_of::<B0, B1>() == true;
    ens type_interp::<A0>() &*& type_interp::<B0>() &*& type_interp::<A1>() &*& type_interp::<B1>() &*& iter::adapters::zip::Zip_own::<A1, B1>(t, iter::adapters::zip::Zip::<A1, B1> { a: upcast(v.a), b: upcast(v.b), index: upcast(v.index), len: upcast(v.len) });
{
    open iter::adapters::zip::Zip_own::<A0, B0>(t, v);
    open Zip_state::<A0, B0>(t, v.a, v.b, v.index, v.len, ?is_tra);
    std::marker::upcast_refl::<usize>(v.index);
    std::marker::upcast_refl::<usize>(v.len);
    if !is_tra {
        own_mono::<A0, A1>(t, v.a);
        own_mono::<B0, B1>(t, v.b);
    } else {
        assert std::iter::tra_active::<A0>(t, v.a, ?id_a, ?sz_a);
        assert std::iter::tra_active::<B0>(t, v.b, ?id_b, ?sz_b);
        std::iter::tra_active_mono::<A0, A1>(t, v.a, id_a, sz_a);
        std::iter::tra_active_mono::<B0, B1>(t, v.b, id_b, sz_b);
        iter::tra_slots_mono::<A0, A1>(t, id_a, v.index, v.len);
        iter::tra_slots_mono::<B0, B1>(t, id_b, v.index, v.len);
        if v.len == sz_b && v.len < sz_a {
            iter::tra_slots_mono::<A0, A1>(t, id_a, v.len, sz_a);
        }
        if v.len == sz_a && v.len < sz_b {
            iter::tra_slots_mono::<B0, B1>(t, id_b, v.len, sz_b);
        }
    }
    close Zip_state::<A1, B1>(t, upcast(v.a), upcast(v.b), upcast(v.index), upcast(v.len), is_tra);
    close iter::adapters::zip::Zip_own::<A1, B1>(t, iter::adapters::zip::Zip::<A1, B1> { a: upcast(v.a), b: upcast(v.b), index: upcast(v.index), len: upcast(v.len) });
}

lem iter::adapters::zip::Zip_send<A, B>(t1: thread_id_t)
    req type_interp::<A>() &*& type_interp::<B>() &*& is_Send(typeid(iter::adapters::zip::Zip<A, B>)) == true &*& iter::adapters::zip::Zip_own::<A, B>(?t0, ?v);
    ens type_interp::<A>() &*& type_interp::<B>() &*& iter::adapters::zip::Zip_own::<A, B>(t1, v);
{
    open iter::adapters::zip::Zip_own::<A, B>(t0, v);
    open Zip_state::<A, B>(t0, v.a, v.b, v.index, v.len, ?is_tra);
    if !is_tra {
        Send::send::<A>(t0, t1, v.a);
        Send::send::<B>(t0, t1, v.b);
    } else {
        assert std::iter::tra_active::<A>(t0, v.a, ?id_a, ?sz_a);
        assert std::iter::tra_active::<B>(t0, v.b, ?id_b, ?sz_b);
        std::iter::tra_active_send::<A>(t0, t1, v.a, id_a, sz_a);
        std::iter::tra_active_send::<B>(t0, t1, v.b, id_b, sz_b);
        iter::tra_slots_send::<A>(t0, t1, id_a, v.index, v.len);
        iter::tra_slots_send::<B>(t0, t1, id_b, v.index, v.len);
        if v.len == sz_b && v.len < sz_a {
            iter::tra_slots_send::<A>(t0, t1, id_a, v.len, sz_a);
        }
        if v.len == sz_a && v.len < sz_b {
            iter::tra_slots_send::<B>(t0, t1, id_b, v.len, sz_b);
        }
    }
    close Zip_state::<A, B>(t1, v.a, v.b, v.index, v.len, is_tra);
    close iter::adapters::zip::Zip_own::<A, B>(t1, v);
}

// Modes of `ZipImpl::size_hint`. `zip_hint_ref` is the safe use. `zip_hint_val` describes the
// `TrustedRandomAccess` bodies. `zip_hint_tl` is used by the `TrustedLen` `spec_fold`: it turns the
// ownership of `a` and `b` into `<_>.trusted_len_owned` tokens that carry the `TrustedLen` guarantee for
// the returned upper bound (see `zip_tl_post_`).
inductive zip_hint_mode<S> =
    | zip_hint_ref(lifetime_t)
    | zip_hint_val(S, bool, (usize, std::option::Option<usize>))
    | zip_hint_tl(S);

fix zip_hint_lo<A, B>(a: A, b: B, index: usize, len: usize, is_tra: bool) -> usize {
    if !is_tra {
        if iter::iter_size_hint(a).0 <= iter::iter_size_hint(b).0 {
            iter::iter_size_hint(a).0
        } else {
            iter::iter_size_hint(b).0
        }
    } else {
        len - index
    }
}

fix zip_hint_hi<A, B>(a: A, b: B, index: usize, len: usize, is_tra: bool) -> std::option::Option<usize> {
    if !is_tra {
        std::option::opt_min(iter::iter_size_hint(a).1, iter::iter_size_hint(b).1)
    } else {
        std::option::Option::Some(len - index)
    }
}

// `zip_hint_val` describes only the `TrustedRandomAccessNoCoerce` bodies, so it needs the bound for
// `A` and `B` (`trusted_random_access`, see `open_tra_own`).
pred zip_state_with_hint_<A, B>(t: thread_id_t, s: iter::adapters::zip::Zip<A, B>, is_tra: bool, h: (usize, std::option::Option<usize>)) =
    Zip_state::<A, B>(t, s.a, s.b, s.index, s.len, is_tra) &*&
    [_]std::iter::trusted_random_access::<A>() &*& [_]std::iter::trusted_random_access::<B>() &*&
    h.0 == zip_hint_lo(s.a, s.b, s.index, s.len, is_tra) &*&
    h.1 == zip_hint_hi(s.a, s.b, s.index, s.len, is_tra);

pred_ctor zip_state_with_hint<A, B>()(t: thread_id_t, s: iter::adapters::zip::Zip<A, B>, is_tra: bool, h: (usize, std::option::Option<usize>)) =
    zip_state_with_hint_::<A, B>(t, s, is_tra, h);

type_pred_def for<A, B> <iter::adapters::zip::Zip<A, B>>.zip_hint_state = zip_state_with_hint::<A, B>;

// `zip_hint_tl` requires the bounds `A: TrustedLen` and `B: TrustedLen` as ghost facts.
pred zip_tl_pre_<A, B>(t: thread_id_t, s: iter::adapters::zip::Zip<A, B>) =
    Zip_state::<A, B>(t, s.a, s.b, s.index, s.len, false) &*&
    [_]std::iter::trusted_len::<A>() &*& [_]std::iter::trusted_len::<B>();

pred_ctor zip_tl_pre<A, B>()(t: thread_id_t, s: iter::adapters::zip::Zip<A, B>) =
    zip_tl_pre_::<A, B>(t, s);

type_pred_def for<A, B> <iter::adapters::zip::Zip<A, B>>.zip_hint_tl_pre = zip_tl_pre::<A, B>;

// After `size_hint` returned `h`: by the `TrustedLen` contract, `next` on `a` and on `b` returns `Some`
// at least `u` more times if `h.1 == Some(u)`, and more than `usize::MAX` times if `h.1 == None`.
// This holds for every body that can run here. The general body (`self.a.size_hint()` and
// `self.b.size_hint()`, combined with `min`) gets exact upper bounds from `TrustedLen`. The
// `TrustedRandomAccessNoCoerce` body returns `min(a.size(), b.size())`, at most each exact count.
// The `TrustedRandomAccess` body returns `len - index`, which is 0 in the state `Zip_state(.., false)`.
pred zip_tl_post_<A, B>(t: thread_id_t, s: iter::adapters::zip::Zip<A, B>, h: (usize, std::option::Option<usize>)) =
    <A>.trusted_len_owned(t, s.a, ?na) &*& <B>.trusted_len_owned(t, s.b, ?nb) &*&
    match h.1 {
        Option::Some(u) => u <= na && u <= nb,
        Option::None => usize::MAX < na && usize::MAX < nb
    };

pred_ctor zip_tl_post<A, B>()(t: thread_id_t, s: iter::adapters::zip::Zip<A, B>, h: (usize, std::option::Option<usize>)) =
    zip_tl_post_::<A, B>(t, s, h);

type_pred_def for<A, B> <iter::adapters::zip::Zip<A, B>>.zip_hint_tl_post = zip_tl_post::<A, B>;

pred zip_hint_pre<S>(t: thread_id_t, p: *S, f: real, mode: zip_hint_mode<S>) =
    match mode {
        zip_hint_val(s, is_tra, h) =>
            [f](*p |-> s) &*& <S>.zip_hint_state(t, s, is_tra, h),
        zip_hint_ref(k) =>
            [_](<S>.share(k, t, p)) &*& [f]lifetime_token(k),
        zip_hint_tl(s) =>
            [f](*p |-> s) &*& <S>.zip_hint_tl_pre(t, s),
    };

pred zip_hint_post<S>(t: thread_id_t, p: *S, f: real, mode: zip_hint_mode<S>) =
    match mode {
        zip_hint_val(s, is_tra, h) =>
            [f](*p |-> s) &*& <S>.zip_hint_state(t, s, is_tra, h),
        zip_hint_ref(k) =>
            [f]lifetime_token(k),
        zip_hint_tl(s) =>
            [f](*p |-> s),
    };

fix iter::adapters::zip::ZipImpl::Item_typeid<A, B, S>() -> *_;
@*/
impl<A: Iterator, B: Iterator> Zip<A, B> {
    pub(in crate::iter) fn new(a: A, b: B) -> Zip<A, B> {
        ZipImpl::new(a, b)
    }
    fn super_nth(&mut self, mut n: usize) -> Option<(A::Item, B::Item)>
    //@ req thread_token(?t) &*& *self |-> ?s0 &*& <iter::adapters::zip::Zip<A, B>>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& <iter::adapters::zip::Zip<A, B>>.own(t, s1) &*& <std::option::Option<(<A as iter::Iterator>::Item, <B as iter::Iterator>::Item)>>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?s1 &*& <iter::adapters::zip::Zip<A, B>>.own(t, s1);
    {
        loop {
            //@ inv thread_token(t) &*& *self |-> ?s_cur &*& <iter::adapters::zip::Zip<A, B>>.own(t, s_cur) &*& 0 <= n &*& n <= usize::MAX &*& x |-> _;
            //@ close iter::next_pre::<iter::adapters::zip::Zip<A, B>>(t, s_cur, iter::next_plain);
            let opt = Iterator::next(self);
            //@ open iter::next_post::<iter::adapters::zip::Zip<A, B>, (<A as iter::Iterator>::Item, <B as iter::Iterator>::Item)>(t, s_cur, _, iter::next_plain, opt);
            //@ open <std::option::Option<(<A as iter::Iterator>::Item, <B as iter::Iterator>::Item)>>.own(t, opt);
            if let Some(mut x) = opt {
                if n == 0 {
                    let res = Some(x);
                    //@ close <std::option::Option<(<A as iter::Iterator>::Item, <B as iter::Iterator>::Item)>>.own(t, res);
                    return res;
                }
                n -= 1;
            } else {
                break;
            }
        }
        //@ close <std::option::Option<(<A as iter::Iterator>::Item, <B as iter::Iterator>::Item)>>.own(t, std::option::Option::None);
        None
    }
}

/// Converts the arguments to iterators and zips them.
///
/// See the documentation of [`Iterator::zip`] for more.
///
/// # Examples
///
/// ```
/// use std::iter::zip;
///
/// let xs = [1, 2, 3];
/// let ys = [4, 5, 6];
///
/// let mut iter = zip(xs, ys);
///
/// assert_eq!(iter.next().unwrap(), (1, 4));
/// assert_eq!(iter.next().unwrap(), (2, 5));
/// assert_eq!(iter.next().unwrap(), (3, 6));
/// assert!(iter.next().is_none());
///
/// // Nested zips are also possible:
/// let zs = [7, 8, 9];
///
/// let mut iter = zip(zip(xs, ys), zs);
///
/// assert_eq!(iter.next().unwrap(), ((1, 4), 7));
/// assert_eq!(iter.next().unwrap(), ((2, 5), 8));
/// assert_eq!(iter.next().unwrap(), ((3, 6), 9));
/// assert!(iter.next().is_none());
/// ```
#[stable(feature = "iter_zip", since = "1.59.0")]
pub fn zip<A, B>(a: A, b: B) -> Zip<A::IntoIter, B::IntoIter>
where
    A: IntoIterator,
    B: IntoIterator,
{
    ZipImpl::new(a.into_iter(), b.into_iter())
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<A, B> Iterator for Zip<A, B>
where
    A: Iterator,
    B: Iterator,
{
    type Item = (A::Item, B::Item);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        ZipImpl::next(self)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        ZipImpl::size_hint(self)
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        ZipImpl::nth(self, n)
    }

    #[inline]
    fn fold<Acc, F>(self, init: Acc, f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    {
        ZipImpl::fold(self, init, f)
    }

    #[inline]
    #[requires(idx < self.size_hint().0)]
    #[cfg_attr(kani, kani::modifies(self))]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item
    where
        Self: TrustedRandomAccessNoCoerce,
    //@ req thread_token(?t) &*& *self |-> ?s0 &*& std::iter::tra_active::<A>(t, s0.a, ?id_a, ?sz_a) &*& std::iter::tra_active::<B>(t, s0.b, ?id_b, ?sz_b) &*& 0 <= idx &*& s0.index + idx < sz_a &*& sz_a <= usize::MAX &*& s0.index + idx < sz_b &*& sz_b <= usize::MAX &*& iter::tra_slot::<A>(t, id_a, s0.index + idx) &*& iter::tra_slot::<B>(t, id_b, s0.index + idx);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& std::iter::tra_active::<A>(t, s1.a, id_a, sz_a) &*& std::iter::tra_active::<B>(t, s1.b, id_b, sz_b) &*& s1.index == s0.index &*& s1.len == s0.len &*& <(<A as iter::Iterator>::Item, <B as iter::Iterator>::Item)>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?s1 &*& std::iter::tra_active::<A>(t, s1.a, id_a, sz_a) &*& std::iter::tra_active::<B>(t, s1.b, id_b, sz_b);
    {
        // SAFETY: `ZipImpl::__iterator_get_unchecked` has same safety
        // requirements as `Iterator::__iterator_get_unchecked`.
        unsafe { ZipImpl::get_unchecked(self, idx) }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<A, B> DoubleEndedIterator for Zip<A, B>
where
    A: DoubleEndedIterator + ExactSizeIterator,
    B: DoubleEndedIterator + ExactSizeIterator,
{
    #[inline]
    fn next_back(&mut self) -> Option<(A::Item, B::Item)> {
        ZipImpl::next_back(self)
    }
}

// Zip specialization trait
trait ZipImpl<A, B> {
    type Item;
    fn new(a: A, b: B) -> Self;
    fn next(&mut self) -> Option<Self::Item>;
    //@ req thread_token(?t) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <std::option::Option< <Self as iter::adapters::zip::ZipImpl<A, B>>::Item>>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?s1 &*& <Self>.own(t, s1);
    fn size_hint(&self) -> (usize, Option<usize>);
    //@ req thread_token(?t) &*& zip_hint_pre::<Self>(t, self, ?f, ?mode);
    //@ ens thread_token(t) &*& zip_hint_post::<Self>(t, self, f, mode) &*& match mode { zip_hint_val(s0, is_tra, h) => result == h, zip_hint_ref(k) => [_](<Self>.size_hint_post(k, t, ref_origin(self), result)), zip_hint_tl(s0) => <Self>.zip_hint_tl_post(t, s0, result) } &*& 0 <= result.0 &*& result.0 <= usize::MAX &*& <(usize, std::option::Option<usize>)>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& zip_hint_post::<Self>(t, self, f, mode);
    /*@
    safety_proof {
        assert [_](<Self>.share(?k_a, _t, self)) &*& [?q_a]lifetime_token(k_a);
        close zip_hint_pre::<Self>(_t, self, q_a, zip_hint_ref(k_a));
        let result = call();
        open zip_hint_post::<Self>(_t, self, q_a, zip_hint_ref(k_a));
    }
    @*/
    fn nth(&mut self, n: usize) -> Option<Self::Item>;
    fn next_back(&mut self) -> Option<Self::Item>
    where
        A: DoubleEndedIterator + ExactSizeIterator,
        B: DoubleEndedIterator + ExactSizeIterator;
    fn fold<Acc, F>(self, init: Acc, f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc;
    // This has the same safety requirements as `Iterator::__iterator_get_unchecked`
    unsafe fn get_unchecked(&mut self, idx: usize) -> <Self as Iterator>::Item
    where
        Self: Iterator + TrustedRandomAccessNoCoerce;
}

// Work around limitations of specialization, requiring `default` impls to be repeated
// in intermediary impls.
macro_rules! zip_impl_general_defaults {
    () => {
        default fn new(a: A, b: B) -> Self {
            Zip {
                a,
                b,
                index: 0, // unused
                len: 0,   // unused
            }
        }

        #[inline]
        default fn next(&mut self) -> Option<(A::Item, B::Item)> {
            let x = self.a.next()?;
            let y = self.b.next()?;
            Some((x, y))
        }

        #[inline]
        default fn nth(&mut self, n: usize) -> Option<Self::Item> {
            self.super_nth(n)
        }

        #[inline]
        default fn next_back(&mut self) -> Option<(A::Item, B::Item)>
        where
            A: DoubleEndedIterator + ExactSizeIterator,
            B: DoubleEndedIterator + ExactSizeIterator,
        {
            // The function body below only uses `self.a/b.len()` and `self.a/b.next_back()`
            // and doesn’t call `next_back` too often, so this implementation is safe in
            // the `TrustedRandomAccessNoCoerce` specialization

            let a_sz = self.a.len();
            let b_sz = self.b.len();
            if a_sz != b_sz {
                // Adjust a, b to equal length
                if a_sz > b_sz {
                    for _ in 0..a_sz - b_sz {
                        self.a.next_back();
                    }
                } else {
                    for _ in 0..b_sz - a_sz {
                        self.b.next_back();
                    }
                }
            }
            match (self.a.next_back(), self.b.next_back()) {
                (Some(x), Some(y)) => Some((x, y)),
                (None, None) => None,
                _ => unreachable!(),
            }
        }
    };
}

// General Zip impl
impl<A, B> ZipImpl<A, B> for Zip<A, B>
where
    A: Iterator,
    B: Iterator,
{
    type Item = (A::Item, B::Item);

    zip_impl_general_defaults! {}

    #[inline]
    default fn size_hint(&self) -> (usize, Option<usize>) {
        let (a_lower, a_upper) = self.a.size_hint();
        let (b_lower, b_upper) = self.b.size_hint();

        let lower = cmp::min(a_lower, b_lower);

        let upper = match (a_upper, b_upper) {
            (Some(x), Some(y)) => Some(cmp::min(x, y)),
            (Some(x), None) => Some(x),
            (None, Some(y)) => Some(y),
            (None, None) => None,
        };

        (lower, upper)
    }

    default unsafe fn get_unchecked(&mut self, _idx: usize) -> <Self as Iterator>::Item
    where
        Self: TrustedRandomAccessNoCoerce,
    {
        unreachable!("Always specialized");
    }

    #[inline]
    default fn fold<Acc, F>(self, init: Acc, f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    {
        SpecFold::spec_fold(self, init, f)
    }
}

impl<A, B> ZipImpl<A, B> for Zip<A, B>
where
    A: TrustedRandomAccessNoCoerce + Iterator,
    B: TrustedRandomAccessNoCoerce + Iterator,
{
    zip_impl_general_defaults! {}

    #[inline]
    default fn size_hint(&self) -> (usize, Option<usize>) {
        let size = cmp::min(self.a.size(), self.b.size());
        (size, Some(size))
    }

    #[inline]
    #[cfg_attr(kani, kani::modifies(self))]
    unsafe fn get_unchecked(&mut self, idx: usize) -> <Self as Iterator>::Item
    //@ req thread_token(?t) &*& *self |-> ?s0 &*& std::iter::tra_active::<A>(t, s0.a, ?id_a, ?sz_a) &*& std::iter::tra_active::<B>(t, s0.b, ?id_b, ?sz_b) &*& 0 <= idx &*& s0.index + idx < sz_a &*& sz_a <= usize::MAX &*& s0.index + idx < sz_b &*& sz_b <= usize::MAX &*& iter::tra_slot::<A>(t, id_a, s0.index + idx) &*& iter::tra_slot::<B>(t, id_b, s0.index + idx);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& std::iter::tra_active::<A>(t, s1.a, id_a, sz_a) &*& std::iter::tra_active::<B>(t, s1.b, id_b, sz_b) &*& s1.index == s0.index &*& s1.len == s0.len &*& <(<A as iter::Iterator>::Item, <B as iter::Iterator>::Item)>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?s1 &*& std::iter::tra_active::<A>(t, s1.a, id_a, sz_a) &*& std::iter::tra_active::<B>(t, s1.b, id_b, sz_b);
    {
        //@ open_points_to(self);
        let idx = self.index + idx;
        // SAFETY: the caller must uphold the contract for
        // `Iterator::__iterator_get_unchecked`.
        let res = unsafe { (self.a.__iterator_get_unchecked(idx), self.b.__iterator_get_unchecked(idx)) };
        //@ close_points_to(self);
        //@ std::marker::close_tuple_2_own::< <A as iter::Iterator>::Item, <B as iter::Iterator>::Item>(t, res);
        res
    }

    #[inline]
    fn fold<Acc, F>(mut self, init: Acc, mut f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    //@ req thread_token(?t) &*& <iter::adapters::zip::Zip<A, B>>.own(t, self) &*& [_]std::iter::trusted_random_access::<A>() &*& [_]std::iter::trusted_random_access::<B>() &*& <Acc>.own(t, init) &*& <F>.own(t, f);
    //@ ens thread_token(t) &*& <Acc>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        //@ assert self |-> ?s0;
        //@ open <iter::adapters::zip::Zip<A, B>>.own(t, s0);
        //@ assert Zip_state::<A, B>(t, s0.a, s0.b, s0.index, s0.len, ?is_tra0);
        let mut accum = init;
        //@ let z_ref = precreate_ref(&self);
        //@ init_ref_readonly(z_ref, 1/2);
        //@ let h_exp = std_tuple_2_::<usize, std::option::Option<usize>> { 0: zip_hint_lo(s0.a, s0.b, s0.index, s0.len, is_tra0), 1: zip_hint_hi(s0.a, s0.b, s0.index, s0.len, is_tra0) };
        //@ close zip_state_with_hint_::<A, B>(t, s0, is_tra0, h_exp);
        //@ close zip_state_with_hint::<A, B>()(t, s0, is_tra0, h_exp);
        //@ close zip_hint_pre::<iter::adapters::zip::Zip<A, B>>(t, z_ref, 1/2, zip_hint_val(s0, is_tra0, h_exp));
        let h = ZipImpl::size_hint(&self);
        //@ open zip_hint_post::<iter::adapters::zip::Zip<A, B>>(t, z_ref, 1/2, zip_hint_val(s0, is_tra0, h_exp));
        //@ open zip_state_with_hint::<A, B>()(t, s0, is_tra0, h_exp);
        //@ open zip_state_with_hint_::<A, B>(t, s0, is_tra0, h_exp);
        //@ std::marker::open_tuple_2_own::<usize, std::option::Option<usize>>(t, h);
        //@ open usize_own(t, h.0);
        //@ open <std::option::Option<usize>>.own(t, h.1);
        //@ match h.1 { Option::None => {} Option::Some(u) => { open usize_own(t, u); } }
        let len = h.0;
        //@ end_ref_readonly(z_ref);
        //@ open Zip_state::<A, B>(t, s0.a, s0.b, s0.index, s0.len, is_tra0);
        /*@
        if !is_tra0 {
            iter::open_tra_own::<A>(t, s0.a);
            assert std::iter::tra_active::<A>(t, s0.a, ?id_a0, ?sz_a0);
            iter::tra_slots_split_at::<A>(t, id_a0, 0, len, sz_a0);
            iter::tra_slots_discard::<A>(t, id_a0, len, sz_a0);
            iter::open_tra_own::<B>(t, s0.b);
            assert std::iter::tra_active::<B>(t, s0.b, ?id_b0, ?sz_b0);
            iter::tra_slots_split_at::<B>(t, id_b0, 0, len, sz_b0);
            iter::tra_slots_discard::<B>(t, id_b0, len, sz_b0);
        } else {
            assert std::iter::tra_active::<A>(t, s0.a, ?id_a0, ?sz_a0);
            assert std::iter::tra_active::<B>(t, s0.b, ?id_b0, ?sz_b0);
            if s0.len == sz_b0 && s0.len < sz_a0 {
                iter::tra_slots_discard::<A>(t, id_a0, s0.len, sz_a0);
            }
            if s0.len == sz_a0 && s0.len < sz_b0 {
                iter::tra_slots_discard::<B>(t, id_b0, s0.len, sz_b0);
            }
        }
        @*/
        //@ assert std::iter::tra_active::<A>(t, s0.a, ?id_a, ?sz_a);
        //@ assert std::iter::tra_active::<B>(t, s0.b, ?id_b, ?sz_b);
        let r = 0..len;
        let mut r_iter = std::iter::IntoIterator::into_iter(r);
        loop { // for i in 0..len {
            //@ inv r_iter |-> ?r_iter_ &*& 0 <= r_iter_.start &*& r_iter_.start <= r_iter_.end &*& r_iter_.end == len &*& s0.index + len <= sz_a &*& sz_a <= usize::MAX &*& s0.index + len <= sz_b &*& sz_b <= usize::MAX &*& thread_token(t) &*& self |-> ?s_cur &*& std::iter::tra_active::<A>(t, s_cur.a, id_a, sz_a) &*& std::iter::tra_active::<B>(t, s_cur.b, id_b, sz_b) &*& s_cur.index == s0.index &*& s_cur.len == s0.len &*& iter::tra_slots::<A>(t, id_a, s0.index + r_iter_.start, s0.index + len) &*& iter::tra_slots::<B>(t, id_b, s0.index + r_iter_.start, s0.index + len) &*& <Acc>.own(t, accum) &*& f |-> ?f_cur &*& <F>.own(t, f_cur);
            let r_iter_ref = &mut r_iter;
            match std::iter::Iterator::next(r_iter_ref) {
                None => {
                    //@ open iter::tra_slots::<A>(t, id_a, s0.index + r_iter_.start, s0.index + len);
                    //@ open iter::tra_slots::<B>(t, id_b, s0.index + r_iter_.start, s0.index + len);
                    break;
                }
                Some(i) => {
                    //@ open iter::tra_slots::<A>(t, id_a, s0.index + i, s0.index + len);
                    //@ open iter::tra_slots::<B>(t, id_b, s0.index + i, s0.index + len);
                    // SAFETY: since Self: TrustedRandomAccessNoCoerce we can trust the size-hint to
                    // calculate the length and then use that to do unchecked iteration.
                    // fold consumes the iterator so we don't need to fixup any state.
                    unsafe {
                        let f_ref = &mut f;
                        let a0 = accum;
                        let item = self.get_unchecked(i);
                        //@ std::marker::close_tuple_2_own::<Acc, (<A as iter::Iterator>::Item, <B as iter::Iterator>::Item)>(t, std_tuple_2_::<Acc, (<A as iter::Iterator>::Item, <B as iter::Iterator>::Item)> { 0: a0, 1: item });
                        accum = (*f_ref)(a0, item);
                    }
                }
            }
        }
        //@ open_points_to(&self);
        //@ assert self.a |-> ?a_end &*& self.b |-> ?b_end;
        //@ std::iter::tra_active_to_own_for_drop::<A>(t, a_end);
        //@ std::iter::tra_active_to_own_for_drop::<B>(t, b_end);
        accum
    }
}

impl<A, B> ZipImpl<A, B> for Zip<A, B>
where
    A: TrustedRandomAccess + Iterator,
    B: TrustedRandomAccess + Iterator,
{
    fn new(a: A, b: B) -> Self
    //@ req thread_token(?t) &*& <A>.own(t, a) &*& <B>.own(t, b) &*& [_]std::iter::trusted_random_access::<A>() &*& [_]std::iter::trusted_random_access::<B>();
    //@ ens thread_token(t) &*& <iter::adapters::zip::Zip<A, B>>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        //@ assert [?fa](a |-> ?a0) &*& [?fb](b |-> ?b0);
        //@ iter::open_tra_own::<A>(t, a0);
        //@ assert std::iter::tra_active::<A>(t, a0, ?id_a, ?sz_a);
        //@ iter::open_tra_own::<B>(t, b0);
        //@ assert std::iter::tra_active::<B>(t, b0, ?id_b, ?sz_b);
        //@ let k_a = begin_lifetime();
        //@ let a_ref = precreate_ref(&a);
        //@ std::iter::tra_active_borrow_share::<A>(k_a, t, &a, a_ref);
        //@ open_frac_borrow(k_a, ref_initialized_(a_ref), 1/2);
        //@ open [?f_a]ref_initialized_::<A>(a_ref)();
        let sa = a.size();
        //@ close [f_a]ref_initialized_::<A>(a_ref)();
        //@ close_frac_borrow(f_a, ref_initialized_(a_ref));
        //@ end_lifetime(k_a);
        //@ std::iter::tra_active_size_hint::<A>(k_a, t, &a);
        //@ std::iter::tra_active_unborrow_share::<A>(k_a, t, &a);
        //@ let k_b = begin_lifetime();
        //@ let b_ref = precreate_ref(&b);
        //@ std::iter::tra_active_borrow_share::<B>(k_b, t, &b, b_ref);
        //@ open_frac_borrow(k_b, ref_initialized_(b_ref), 1/2);
        //@ open [?f_b]ref_initialized_::<B>(b_ref)();
        let sb = b.size();
        //@ close [f_b]ref_initialized_::<B>(b_ref)();
        //@ close_frac_borrow(f_b, ref_initialized_(b_ref));
        //@ end_lifetime(k_b);
        //@ std::iter::tra_active_size_hint::<B>(k_b, t, &b);
        //@ std::iter::tra_active_unborrow_share::<B>(k_b, t, &b);
        let len = cmp::min(sa, sb);
        //@ assert std::iter::tra_active::<A>(t, a0, id_a, sa);
        //@ iter::tra_slots_split_at::<A>(t, id_a, 0, len, sa);
        /*@
        if !(len == sb && len < sa) {
            iter::tra_slots_discard::<A>(t, id_a, len, sa);
        }
        @*/
        //@ assert std::iter::tra_active::<B>(t, b0, id_b, sb);
        //@ iter::tra_slots_split_at::<B>(t, id_b, 0, len, sb);
        /*@
        if !(len == sa && len < sb) {
            iter::tra_slots_discard::<B>(t, id_b, len, sb);
        }
        @*/
        let res = Zip { a, b, index: 0, len };
        //@ close Zip_state::<A, B>(t, res.a, res.b, 0, len, true);
        //@ close <iter::adapters::zip::Zip<A, B>>.own(t, res);
        res
    }

    #[inline]
    fn next(&mut self) -> Option<(A::Item, B::Item)>
    //@ req thread_token(?t) &*& *self |-> ?s0 &*& <iter::adapters::zip::Zip<A, B>>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& <iter::adapters::zip::Zip<A, B>>.own(t, s1) &*& <std::option::Option<(<A as iter::Iterator>::Item, <B as iter::Iterator>::Item)>>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?s1 &*& <iter::adapters::zip::Zip<A, B>>.own(t, s1);
    {
        //@ open <iter::adapters::zip::Zip<A, B>>.own(t, s0);
        //@ open Zip_state::<A, B>(t, s0.a, s0.b, s0.index, s0.len, ?is_tra);
        //@ open_points_to(self);
        if self.index < self.len {
            //@ assert std::iter::tra_active::<A>(t, s0.a, ?id_a, ?sz_a);
            //@ assert std::iter::tra_active::<B>(t, s0.b, ?id_b, ?sz_b);
            let i = self.index;
            // since get_unchecked executes code which can panic we increment the counters beforehand
            // so that the same index won't be accessed twice, as required by TrustedRandomAccess
            self.index += 1;
            //@ open iter::tra_slots::<A>(t, id_a, i, s0.len);
            //@ open iter::tra_slots::<B>(t, id_b, i, s0.len);
            // SAFETY: `i` is smaller than `self.len`, thus smaller than `self.a.len()` and `self.b.len()`
            let pair = unsafe {
                (self.a.__iterator_get_unchecked(i), self.b.__iterator_get_unchecked(i))
            };
            //@ close_points_to(self);
            //@ assert *self |-> ?s1_;
            //@ close Zip_state::<A, B>(t, s1_.a, s1_.b, s1_.index, s1_.len, true);
            //@ close <iter::adapters::zip::Zip<A, B>>.own(t, s1_);
            //@ std::marker::close_tuple_2_own::< <A as iter::Iterator>::Item, <B as iter::Iterator>::Item>(t, pair);
            let res = Some(pair);
            //@ close <std::option::Option<(<A as iter::Iterator>::Item, <B as iter::Iterator>::Item)>>.own(t, res);
            res
        } else {
            //@ close_points_to(self);
            //@ close Zip_state::<A, B>(t, s0.a, s0.b, s0.index, s0.len, is_tra);
            //@ close <iter::adapters::zip::Zip<A, B>>.own(t, s0);
            //@ close <std::option::Option<(<A as iter::Iterator>::Item, <B as iter::Iterator>::Item)>>.own(t, std::option::Option::None);
            None
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let len = self.len - self.index;
        (len, Some(len))
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item>
    //@ req thread_token(?t) &*& *self |-> ?s0 &*& <iter::adapters::zip::Zip<A, B>>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& <iter::adapters::zip::Zip<A, B>>.own(t, s1) &*& <std::option::Option<(<A as iter::Iterator>::Item, <B as iter::Iterator>::Item)>>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?s1 &*& <iter::adapters::zip::Zip<A, B>>.own(t, s1);
    {
        //@ open <iter::adapters::zip::Zip<A, B>>.own(t, s0);
        //@ open Zip_state::<A, B>(t, s0.a, s0.b, s0.index, s0.len, ?is_tra);
        //@ open_points_to(self);
        let delta = cmp::min(n, self.len - self.index);
        let end = self.index + delta;
        //@ close Zip_state::<A, B>(t, s0.a, s0.b, s0.index, s0.len, is_tra);
        loop { // while self.index < end {
            //@ inv thread_token(t) &*& (*self).a |-> ?a_cur &*& (*self).b |-> ?b_cur &*& (*self).index |-> ?idx_cur &*& (*self).len |-> s0.len &*& 0 <= idx_cur &*& idx_cur <= end &*& end <= s0.len &*& _drop_a |-> _ &*& _drop_b |-> _ &*& Zip_state::<A, B>(t, a_cur, b_cur, idx_cur, s0.len, is_tra);
            if !(self.index < end) {
                break;
            }
            //@ open Zip_state::<A, B>(t, a_cur, b_cur, idx_cur, s0.len, is_tra);
            //@ assert std::iter::tra_active::<A>(t, a_cur, ?id_a, ?sz_a);
            //@ assert std::iter::tra_active::<B>(t, b_cur, ?id_b, ?sz_b);
            let i = self.index;
            // since get_unchecked executes code which can panic we increment the counters beforehand
            // so that the same index won't be accessed twice, as required by TrustedRandomAccess
            self.index += 1;
            //@ open iter::tra_slots::<A>(t, id_a, i, s0.len);
            //@ open iter::tra_slots::<B>(t, id_b, i, s0.len);
            if A::MAY_HAVE_SIDE_EFFECT {
                // SAFETY: the usage of `cmp::min` to calculate `delta`
                // ensures that `end` is smaller than or equal to `self.len`,
                // so `i` is also smaller than `self.len`.
                let mut _drop_a = unsafe {
                    self.a.__iterator_get_unchecked(i)
                };
            } else {
                //@ open iter::tra_slot::<A>(t, id_a, i);
                //@ std::iter::tra_slot_discard::<A>(t, id_a, i);
            }
            if B::MAY_HAVE_SIDE_EFFECT {
                // SAFETY: same as above.
                let mut _drop_b = unsafe {
                    self.b.__iterator_get_unchecked(i)
                };
            } else {
                //@ open iter::tra_slot::<B>(t, id_b, i);
                //@ std::iter::tra_slot_discard::<B>(t, id_b, i);
            }
            //@ assert (*self).a |-> ?a_next &*& (*self).b |-> ?b_next;
            //@ close Zip_state::<A, B>(t, a_next, b_next, i + 1, s0.len, true);
        }
        //@ close_points_to(self);
        //@ assert *self |-> ?s_mid;
        //@ close <iter::adapters::zip::Zip<A, B>>.own(t, s_mid);
        self.super_nth(n - delta)
    }

    #[inline]
    fn next_back(&mut self) -> Option<(A::Item, B::Item)>
    where
        A: DoubleEndedIterator + ExactSizeIterator,
        B: DoubleEndedIterator + ExactSizeIterator,
    //@ req thread_token(?t) &*& *self |-> ?s0 &*& <iter::adapters::zip::Zip<A, B>>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& <iter::adapters::zip::Zip<A, B>>.own(t, s1) &*& <std::option::Option<(<A as iter::Iterator>::Item, <B as iter::Iterator>::Item)>>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?s1 &*& <iter::adapters::zip::Zip<A, B>>.own(t, s1);
    {
        //@ open <iter::adapters::zip::Zip<A, B>>.own(t, s0);
        //@ open Zip_state::<A, B>(t, s0.a, s0.b, s0.index, s0.len, ?is_tra);
        //@ open_points_to(self);
        // No effects when the iterator is exhausted, to reduce the number of
        // cases the unsafe code has to handle.
        // See #137255 for a case where where too many epicycles lead to unsoundness.
        if self.index < self.len {
            //@ assert std::iter::tra_active::<A>(t, s0.a, ?id_a, ?sz_a0);
            //@ assert std::iter::tra_active::<B>(t, s0.b, ?id_b, ?sz_b0);
            let old_len = self.len;

            // since get_unchecked and the side-effecting code can execute user code
            // which can panic we decrement the counter beforehand
            // so that the same index won't be accessed twice, as required by TrustedRandomAccess.
            // Additionally this will ensure that the side-effects code won't run a second time.
            self.len -= 1;

            //@ let trimmed_a = false;
            //@ let trimmed_b = false;
            // Adjust a, b to equal length if we're iterating backwards.
            if A::MAY_HAVE_SIDE_EFFECT || B::MAY_HAVE_SIDE_EFFECT {
                // note if some forward-iteration already happened then these aren't the real
                // remaining lengths of the inner iterators, so we have to relate them to
                // Zip's internal length-tracking.
                //@ let k_a = begin_lifetime();
                //@ let a_ref = precreate_ref(&(*self).a);
                //@ std::iter::tra_active_borrow_share::<A>(k_a, t, &(*self).a, a_ref);
                //@ open_frac_borrow(k_a, ref_initialized_(a_ref), 1/2);
                //@ open [?f_a]ref_initialized_::<A>(a_ref)();
                let sz_a = self.a.size();
                //@ close [f_a]ref_initialized_::<A>(a_ref)();
                //@ close_frac_borrow(f_a, ref_initialized_(a_ref));
                //@ end_lifetime(k_a);
                //@ std::iter::tra_active_size_hint::<A>(k_a, t, &(*self).a);
                //@ std::iter::tra_active_unborrow_share::<A>(k_a, t, &(*self).a);
                //@ let k_b = begin_lifetime();
                //@ let b_ref = precreate_ref(&(*self).b);
                //@ std::iter::tra_active_borrow_share::<B>(k_b, t, &(*self).b, b_ref);
                //@ open_frac_borrow(k_b, ref_initialized_(b_ref), 1/2);
                //@ open [?f_b]ref_initialized_::<B>(b_ref)();
                let sz_b = self.b.size();
                //@ close [f_b]ref_initialized_::<B>(b_ref)();
                //@ close_frac_borrow(f_b, ref_initialized_(b_ref));
                //@ end_lifetime(k_b);
                //@ std::iter::tra_active_size_hint::<B>(k_b, t, &(*self).b);
                //@ std::iter::tra_active_unborrow_share::<B>(k_b, t, &(*self).b);
                // This condition can and must only be true on the first `next_back` call,
                // otherwise we will break the restriction on calls to `self.next_back()`
                // after calling `get_unchecked()`.
                if sz_a != sz_b && (old_len == sz_a || old_len == sz_b) {
                    if A::MAY_HAVE_SIDE_EFFECT && sz_a > old_len {
                        let ra = 0..sz_a - old_len;
                        let mut ra_iter = std::iter::IntoIterator::into_iter(ra);
                        loop { // for _ in 0..sz_a - old_len {
                            //@ inv ra_iter |-> ?ra_iter_ &*& 0 <= ra_iter_.start &*& ra_iter_.start <= ra_iter_.end &*& ra_iter_.end == sz_a - old_len &*& thread_token(t) &*& (*self).a |-> ?a_cur &*& std::iter::tra_active::<A>(t, a_cur, id_a, sz_a - ra_iter_.start) &*& iter::tra_slots::<A>(t, id_a, old_len, sz_a - ra_iter_.start) &*& _drop_a |-> _;
                            let ra_iter_ref = &mut ra_iter;
                            match std::iter::Iterator::next(ra_iter_ref) {
                                None => {
                                    //@ open iter::tra_slots::<A>(t, id_a, old_len, sz_a - ra_iter_.start);
                                    break;
                                }
                                Some(_) => {
                                    //@ iter::tra_slots_split_last::<A>(t, id_a, old_len, sz_a - ra_iter_.start);
                                    //@ close iter::next_back_pre::<A>(t, a_cur, true, id_a, sz_a - ra_iter_.start);
                                    let mut _drop_a = self.a.next_back();
                                    //@ assert (*self).a |-> ?a_next;
                                    //@ open iter::next_back_post::<A>(t, a_next, true, id_a, sz_a - ra_iter_.start);
                                }
                            }
                        }
                        //@ trimmed_a = true;
                    }
                    if B::MAY_HAVE_SIDE_EFFECT && sz_b > old_len {
                        let rb = 0..sz_b - old_len;
                        let mut rb_iter = std::iter::IntoIterator::into_iter(rb);
                        loop { // for _ in 0..sz_b - old_len {
                            //@ inv rb_iter |-> ?rb_iter_ &*& 0 <= rb_iter_.start &*& rb_iter_.start <= rb_iter_.end &*& rb_iter_.end == sz_b - old_len &*& thread_token(t) &*& (*self).b |-> ?b_cur &*& std::iter::tra_active::<B>(t, b_cur, id_b, sz_b - rb_iter_.start) &*& iter::tra_slots::<B>(t, id_b, old_len, sz_b - rb_iter_.start) &*& _drop_b |-> _;
                            let rb_iter_ref = &mut rb_iter;
                            match std::iter::Iterator::next(rb_iter_ref) {
                                None => {
                                    //@ open iter::tra_slots::<B>(t, id_b, old_len, sz_b - rb_iter_.start);
                                    break;
                                }
                                Some(_) => {
                                    //@ iter::tra_slots_split_last::<B>(t, id_b, old_len, sz_b - rb_iter_.start);
                                    //@ close iter::next_back_pre::<B>(t, b_cur, true, id_b, sz_b - rb_iter_.start);
                                    let mut _drop_b = self.b.next_back();
                                    //@ assert (*self).b |-> ?b_next;
                                    //@ open iter::next_back_post::<B>(t, b_next, true, id_b, sz_b - rb_iter_.start);
                                }
                            }
                        }
                        //@ trimmed_b = true;
                    }
                    if cfg!(debug_assertions) { //~allow_dead_code
                        //@ assert (*self).a |-> ?a_chk &*& (*self).b |-> ?b_chk; //~allow_dead_code
                        //@ let k_ca = begin_lifetime(); //~allow_dead_code
                        //@ let ca_ref = precreate_ref(&(*self).a); //~allow_dead_code
                        //@ std::iter::tra_active_borrow_share::<A>(k_ca, t, &(*self).a, ca_ref); //~allow_dead_code
                        //@ open_frac_borrow(k_ca, ref_initialized_(ca_ref), 1/2); //~allow_dead_code
                        //@ open [?f_ca]ref_initialized_::<A>(ca_ref)(); //~allow_dead_code
                        let left_sz = self.a.size(); //~allow_dead_code
                        //@ close [f_ca]ref_initialized_::<A>(ca_ref)(); //~allow_dead_code
                        //@ close_frac_borrow(f_ca, ref_initialized_(ca_ref)); //~allow_dead_code
                        //@ end_lifetime(k_ca); //~allow_dead_code
                        //@ std::iter::tra_active_size_hint::<A>(k_ca, t, &(*self).a); //~allow_dead_code
                        //@ std::iter::tra_active_unborrow_share::<A>(k_ca, t, &(*self).a); //~allow_dead_code
                        //@ let k_cb = begin_lifetime(); //~allow_dead_code
                        //@ let cb_ref = precreate_ref(&(*self).b); //~allow_dead_code
                        //@ std::iter::tra_active_borrow_share::<B>(k_cb, t, &(*self).b, cb_ref); //~allow_dead_code
                        //@ open_frac_borrow(k_cb, ref_initialized_(cb_ref), 1/2); //~allow_dead_code
                        //@ open [?f_cb]ref_initialized_::<B>(cb_ref)(); //~allow_dead_code
                        let right_sz = self.b.size(); //~allow_dead_code
                        //@ close [f_cb]ref_initialized_::<B>(cb_ref)(); //~allow_dead_code
                        //@ close_frac_borrow(f_cb, ref_initialized_(cb_ref)); //~allow_dead_code
                        //@ end_lifetime(k_cb); //~allow_dead_code
                        //@ std::iter::tra_active_size_hint::<B>(k_cb, t, &(*self).b); //~allow_dead_code
                        //@ std::iter::tra_active_unborrow_share::<B>(k_cb, t, &(*self).b); //~allow_dead_code
                        match (&left_sz, &right_sz) { //~allow_dead_code
                            (left_val, right_val) => { //~allow_dead_code
                                if !(*left_val == *right_val) { //~allow_dead_code
                                    let kind = std::panicking::AssertKind::Eq; //~allow_dead_code
                                    std::panicking::assert_failed(kind, &*left_val, &*right_val, Option::None); //~allow_dead_code
                                } //~allow_dead_code
                            } //~allow_dead_code
                        } //~allow_dead_code
                    } //~allow_dead_code
                }
            }
            /*@ {
            if old_len == sz_b0 && old_len < sz_a0 && !trimmed_a {
                iter::tra_slots_discard::<A>(t, id_a, old_len, sz_a0);
            }
            if old_len == sz_a0 && old_len < sz_b0 && !trimmed_b {
                iter::tra_slots_discard::<B>(t, id_b, old_len, sz_b0);
            }
            } @*/
            let i = self.len;
            //@ iter::tra_slots_split_last::<A>(t, id_a, s0.index, old_len);
            //@ iter::tra_slots_split_last::<B>(t, id_b, s0.index, old_len);
            // SAFETY: `i` is smaller than the previous value of `self.len`,
            // which is also smaller than or equal to `self.a.len()` and `self.b.len()`
            let pair = unsafe {
                (self.a.__iterator_get_unchecked(i), self.b.__iterator_get_unchecked(i))
            };
            //@ close_points_to(self);
            //@ assert *self |-> ?s1_;
            //@ close Zip_state::<A, B>(t, s1_.a, s1_.b, s1_.index, s1_.len, true);
            //@ close <iter::adapters::zip::Zip<A, B>>.own(t, s1_);
            //@ std::marker::close_tuple_2_own::< <A as iter::Iterator>::Item, <B as iter::Iterator>::Item>(t, pair);
            let res = Some(pair);
            //@ close <std::option::Option<(<A as iter::Iterator>::Item, <B as iter::Iterator>::Item)>>.own(t, res);
            res
        } else {
            //@ close_points_to(self);
            //@ close Zip_state::<A, B>(t, s0.a, s0.b, s0.index, s0.len, is_tra);
            //@ close <iter::adapters::zip::Zip<A, B>>.own(t, s0);
            //@ close <std::option::Option<(<A as iter::Iterator>::Item, <B as iter::Iterator>::Item)>>.own(t, std::option::Option::None);
            None
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<A, B> ExactSizeIterator for Zip<A, B>
where
    A: ExactSizeIterator,
    B: ExactSizeIterator,
{
}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<A, B> TrustedRandomAccess for Zip<A, B>
where
    A: TrustedRandomAccess,
    B: TrustedRandomAccess,
{
}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<A, B> TrustedRandomAccessNoCoerce for Zip<A, B>
where
    A: TrustedRandomAccessNoCoerce,
    B: TrustedRandomAccessNoCoerce,
{
    const MAY_HAVE_SIDE_EFFECT: bool = A::MAY_HAVE_SIDE_EFFECT || B::MAY_HAVE_SIDE_EFFECT;
}

#[stable(feature = "fused", since = "1.26.0")]
impl<A, B> FusedIterator for Zip<A, B>
where
    A: FusedIterator,
    B: FusedIterator,
{
}

#[unstable(issue = "none", feature = "trusted_fused")]
unsafe impl<A, B> TrustedFused for Zip<A, B>
where
    A: TrustedFused,
    B: TrustedFused,
{
}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<A, B> TrustedLen for Zip<A, B>
where
    A: TrustedLen,
    B: TrustedLen,
{
}

// Arbitrarily selects the left side of the zip iteration as extractable "source"
// it would require negative trait bounds to be able to try both
#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<A, B> SourceIter for Zip<A, B>
where
    A: SourceIter,
{
    type Source = A::Source;

    #[inline]
    unsafe fn as_inner(&mut self) -> &mut A::Source {
        // SAFETY: unsafe function forwarding to unsafe function with the same requirements
        unsafe { SourceIter::as_inner(&mut self.a) }
    }
}

// Since SourceIter forwards the left hand side we do the same here
#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<A: InPlaceIterable, B> InPlaceIterable for Zip<A, B> {
    const EXPAND_BY: Option<NonZero<usize>> = A::EXPAND_BY;
    const MERGE_BY: Option<NonZero<usize>> = A::MERGE_BY;
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<A: Debug, B: Debug> Debug for Zip<A, B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        ZipFmt::fmt(self, f)
    }
}

trait ZipFmt<A, B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result;
}

impl<A: Debug, B: Debug> ZipFmt<A, B> for Zip<A, B> {
    default fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Zip").field("a", &self.a).field("b", &self.b).finish()
    }
}

impl<A: Debug + TrustedRandomAccessNoCoerce, B: Debug + TrustedRandomAccessNoCoerce> ZipFmt<A, B>
    for Zip<A, B>
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // It's *not safe* to call fmt on the contained iterators, since once
        // we start iterating they're in strange, potentially unsafe, states.
        f.debug_struct("Zip").finish()
    }
}

/// An iterator whose items are random-accessible efficiently
///
/// # Safety
///
/// The iterator's `size_hint` must be exact and cheap to call.
///
/// `TrustedRandomAccessNoCoerce::size` may not be overridden.
///
/// All subtypes and all supertypes of `Self` must also implement `TrustedRandomAccess`.
/// In particular, this means that types with non-invariant parameters usually can not have
/// an impl for `TrustedRandomAccess` that depends on any trait bounds on such parameters, except
/// for bounds that come from the respective struct/enum definition itself, or bounds involving
/// traits that themselves come with a guarantee similar to this one.
///
/// If `Self: ExactSizeIterator` then `self.len()` must always produce results consistent
/// with `self.size()`.
///
/// If `Self: Iterator`, then `<Self as Iterator>::__iterator_get_unchecked(&mut self, idx)`
/// must be safe to call provided the following conditions are met.
///
/// 1. `0 <= idx` and `idx < self.size()`.
/// 2. If `Self: !Clone`, then `self.__iterator_get_unchecked(idx)` is never called with the same
///    index on `self` more than once.
/// 3. After `self.__iterator_get_unchecked(idx)` has been called, then `self.next_back()` will
///    only be called at most `self.size() - idx - 1` times. If `Self: Clone` and `self` is cloned,
///    then this number is calculated for `self` and its clone individually,
///    but `self.next_back()` calls that happened before the cloning count for both `self` and the clone.
/// 4. After `self.__iterator_get_unchecked(idx)` has been called, then only the following methods
///    will be called on `self` or on any new clones of `self`:
///     * `std::clone::Clone::clone`
///     * `std::iter::Iterator::size_hint`
///     * `std::iter::DoubleEndedIterator::next_back`
///     * `std::iter::ExactSizeIterator::len`
///     * `std::iter::Iterator::__iterator_get_unchecked`
///     * `std::iter::TrustedRandomAccessNoCoerce::size`
/// 5. If `Self` is a subtype of `T`, then `self` is allowed to be coerced
///    to `T`. If `self` is coerced to `T` after `self.__iterator_get_unchecked(idx)` has already
///    been called, then no methods except for the ones listed under 4. are allowed to be called
///    on the resulting value of type `T`, either. Multiple such coercion steps are allowed.
///    Regarding 2. and 3., the number of times `__iterator_get_unchecked(idx)` or `next_back()` is
///    called on `self` and the resulting value of type `T` (and on further coercion results with
///    super-supertypes) are added together and their sums must not exceed the specified bounds.
///
/// Further, given that these conditions are met, it must guarantee that:
///
/// * It does not change the value returned from `size_hint`
/// * It must be safe to call the methods listed above on `self` after calling
///   `self.__iterator_get_unchecked(idx)`, assuming that the required traits are implemented.
/// * It must also be safe to drop `self` after calling `self.__iterator_get_unchecked(idx)`.
/// * If `Self` is a subtype of `T`, then it must be safe to coerce `self` to `T`.
//
// FIXME: Clarify interaction with SourceIter/InPlaceIterable. Calling `SourceIter::as_inner`
// after `__iterator_get_unchecked` is supposed to be allowed.
#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
#[rustc_specialization_trait]
pub unsafe trait TrustedRandomAccess: TrustedRandomAccessNoCoerce {}

/// Like [`TrustedRandomAccess`] but without any of the requirements / guarantees around
/// coercions to supertypes after `__iterator_get_unchecked` (they aren’t allowed here!), and
/// without the requirement that subtypes / supertypes implement `TrustedRandomAccessNoCoerce`.
///
/// This trait was created in PR #85874 to fix soundness issue #85873 without performance regressions.
/// It is subject to change as we might want to build a more generally useful (for performance
/// optimizations) and more sophisticated trait or trait hierarchy that replaces or extends
/// [`TrustedRandomAccess`] and `TrustedRandomAccessNoCoerce`.
#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
#[rustc_specialization_trait]
pub unsafe trait TrustedRandomAccessNoCoerce: Sized {
    // Convenience method.
    fn size(&self) -> usize
    where
        Self: Iterator,
    //@ req thread_token(?t) &*& [_](<Self>.share(?k, t, self)) &*& [?q]lifetime_token(k);
    //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& [_](<Self>.size_hint_post(k, t, ref_origin(self), ?h)) &*& result == h.0 &*& 0 <= result &*& result <= usize::MAX;
    //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token(k);
    {
        //@ produce_type_interp::<Self>();
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_share::<Self>(k, t, self_ref);
        //@ leak type_interp::<Self>();
        //@ open_frac_borrow(k, ref_initialized_(self_ref), q / 2);
        //@ open [?f]ref_initialized_::<Self>(self_ref)();
        let h = unsafe { &*(self as *const Self) }.size_hint();
        //@ std::marker::open_tuple_2_own::<usize, std::option::Option<usize>>(t, h);
        //@ open usize_own(t, h.0);
        //@ open <std::option::Option<usize>>.own(t, h.1);
        //@ match h.1 { Option::None => {} Option::Some(u) => { open usize_own(t, u); } }
        let res = h.0;
        //@ close [f]ref_initialized_::<Self>(self_ref)();
        //@ close_frac_borrow(f, ref_initialized_(self_ref));
        res
    }
    /// `true` if getting an iterator element may have side effects.
    /// Remember to take inner iterators into account.
    const MAY_HAVE_SIDE_EFFECT: bool;
}

/// Like `Iterator::__iterator_get_unchecked`, but doesn't require the compiler to
/// know that `U: TrustedRandomAccess`.
///
/// ## Safety
///
/// Same requirements calling `get_unchecked` directly.
#[doc(hidden)]
#[inline]
pub(in crate::iter::adapters) unsafe fn try_get_unchecked<I>(it: &mut I, idx: usize) -> I::Item
where
    I: Iterator,
//@ req thread_token(?t) &*& *it |-> ?s0 &*& std::iter::tra_active::<I>(t, s0, ?id, ?sz) &*& 0 <= idx &*& idx < sz &*& sz <= usize::MAX &*& iter::tra_slot::<I>(t, id, idx);
//@ ens thread_token(t) &*& *it |-> ?s1 &*& std::iter::tra_active::<I>(t, s1, id, sz) &*& < <I as iter::Iterator>::Item>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& *it |-> ?s1 &*& std::iter::tra_active::<I>(t, s1, id, sz);
{
    // SAFETY: the caller must uphold the contract for
    // `Iterator::__iterator_get_unchecked`.
    unsafe { it.try_get_unchecked(idx) }
}

unsafe trait SpecTrustedRandomAccess: Iterator {
    /// If `Self: TrustedRandomAccess`, it must be safe to call
    /// `Iterator::__iterator_get_unchecked(self, index)`.
    unsafe fn try_get_unchecked(&mut self, index: usize) -> Self::Item;
    //@ req thread_token(?t) &*& *self |-> ?s0 &*& std::iter::tra_active::<Self>(t, s0, ?id, ?sz) &*& 0 <= index &*& index < sz &*& sz <= usize::MAX &*& iter::tra_slot::<Self>(t, id, index);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& std::iter::tra_active::<Self>(t, s1, id, sz) &*& < <Self as iter::Iterator>::Item>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?s1 &*& std::iter::tra_active::<Self>(t, s1, id, sz);
}

unsafe impl<I: Iterator> SpecTrustedRandomAccess for I {
    default unsafe fn try_get_unchecked(&mut self, _: usize) -> Self::Item {
        panic!("Should only be called on TrustedRandomAccess iterators");
    }
}

unsafe impl<I: Iterator + TrustedRandomAccessNoCoerce> SpecTrustedRandomAccess for I {
    #[inline]
    unsafe fn try_get_unchecked(&mut self, index: usize) -> Self::Item
    //@ req thread_token(?t) &*& *self |-> ?s0 &*& std::iter::tra_active::<I>(t, s0, ?id, ?sz) &*& 0 <= index &*& index < sz &*& sz <= usize::MAX &*& iter::tra_slot::<I>(t, id, index);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& std::iter::tra_active::<I>(t, s1, id, sz) &*& < <I as iter::Iterator>::Item>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?s1 &*& std::iter::tra_active::<I>(t, s1, id, sz);
    {
        // SAFETY: the caller must uphold the contract for
        // `Iterator::__iterator_get_unchecked`.
        unsafe { self.__iterator_get_unchecked(index) }
    }
}

trait SpecFold: Iterator {
    fn spec_fold<B, F>(self, init: B, f: F) -> B
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> B;
}

impl<A: Iterator, B: Iterator> SpecFold for Zip<A, B> {
    // Adapted from default impl from the Iterator trait
    #[inline]
    default fn spec_fold<Acc, F>(mut self, init: Acc, mut f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    {
        let mut accum = init;
        while let Some(x) = ZipImpl::next(&mut self) {
            accum = f(accum, x);
        }
        accum
    }
}

impl<A: TrustedLen, B: TrustedLen> SpecFold for Zip<A, B> {
    #[inline]
    fn spec_fold<Acc, F>(mut self, init: Acc, mut f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    //@ req thread_token(?t) &*& Zip_state::<A, B>(t, self.a, self.b, self.index, self.len, false) &*& [_]std::iter::trusted_len::<A>() &*& [_]std::iter::trusted_len::<B>() &*& <Acc>.own(t, init) &*& <F>.own(t, f);
    //@ ens thread_token(t) &*& <Acc>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        let mut accum = init;
        loop {
            //@ inv thread_token(t) &*& self |-> ?s_cur &*& Zip_state::<A, B>(t, s_cur.a, s_cur.b, s_cur.index, s_cur.len, false) &*& [_]std::iter::trusted_len::<A>() &*& [_]std::iter::trusted_len::<B>() &*& <Acc>.own(t, accum) &*& f |-> ?f_cur &*& <F>.own(t, f_cur) &*& r_iter |-> _;
            //@ let z_ref = precreate_ref(&self);
            //@ init_ref_readonly(z_ref, 1/2);
            //@ open Zip_state::<A, B>(t, s_cur.a, s_cur.b, s_cur.index, s_cur.len, false);
            //@ close Zip_state::<A, B>(t, s_cur.a, s_cur.b, s_cur.index, s_cur.len, false);
            //@ close zip_tl_pre_::<A, B>(t, s_cur);
            //@ close zip_tl_pre::<A, B>()(t, s_cur);
            //@ close zip_hint_pre::<iter::adapters::zip::Zip<A, B>>(t, z_ref, 1/2, zip_hint_tl(s_cur));
            let h = ZipImpl::size_hint(&self);
            //@ open zip_hint_post::<iter::adapters::zip::Zip<A, B>>(t, z_ref, 1/2, zip_hint_tl(s_cur));
            //@ open zip_tl_post::<A, B>()(t, s_cur, h);
            //@ open zip_tl_post_::<A, B>(t, s_cur, h);
            //@ std::marker::open_tuple_2_own::<usize, std::option::Option<usize>>(t, h);
            //@ open usize_own(t, h.0);
            //@ open <std::option::Option<usize>>.own(t, h.1);
            //@ match h.1 { Option::None => {} Option::Some(u) => { open usize_own(t, u); } }
            //@ end_ref_readonly(z_ref);
            let (upper, more) = if let Some(upper) = h.1 {
                (upper, false)
            } else {
                // Per TrustedLen contract a None upper bound means more than usize::MAX items
                (usize::MAX, true)
            };
            //@ open_points_to(&self);
            let mut r_iter = std::iter::IntoIterator::into_iter(0..upper);
            loop { // for _ in 0..upper {
                //@ inv r_iter |-> ?r_iter_ &*& 0 <= r_iter_.start &*& r_iter_.start <= r_iter_.end &*& r_iter_.end == upper &*& thread_token(t) &*& self.a |-> ?a_cur &*& <A>.trusted_len_owned(t, a_cur, ?na) &*& upper - r_iter_.start <= na &*& self.b |-> ?b_cur &*& <B>.trusted_len_owned(t, b_cur, ?nb) &*& upper - r_iter_.start <= nb &*& self.index |-> 0 &*& self.len |-> 0 &*& <Acc>.own(t, accum) &*& f |-> ?f_in &*& <F>.own(t, f_in);
                let r_iter_ref = &mut r_iter;
                match std::iter::Iterator::next(r_iter_ref) {
                    None => break,
                    Some(_) => {
                        //@ close iter::next_pre::<A>(t, a_cur, iter::next_counted(na));
                        let opt_a = self.a.next();
                        //@ open iter::next_post::<A, <A as iter::Iterator>::Item>(t, a_cur, _, iter::next_counted(na), opt_a);
                        //@ open <std::option::Option< <A as iter::Iterator>::Item>>.own(t, opt_a);
                        // SAFETY: TrustedLen guarantees that at least `upper` many items are available
                        // therefore we know they can't be None
                        let val_a = unsafe { opt_a.unwrap_unchecked() };
                        //@ close iter::next_pre::<B>(t, b_cur, iter::next_counted(nb));
                        let opt_b = self.b.next();
                        //@ open iter::next_post::<B, <B as iter::Iterator>::Item>(t, b_cur, _, iter::next_counted(nb), opt_b);
                        //@ open <std::option::Option< <B as iter::Iterator>::Item>>.own(t, opt_b);
                        let val_b = unsafe { opt_b.unwrap_unchecked() };
                        let pair = (val_a, val_b);
                        //@ std::marker::close_tuple_2_own::< <A as iter::Iterator>::Item, <B as iter::Iterator>::Item>(t, pair);
                        //@ std::marker::close_tuple_2_own::<Acc, (<A as iter::Iterator>::Item, <B as iter::Iterator>::Item)>(t, std_tuple_2_::<Acc, (<A as iter::Iterator>::Item, <B as iter::Iterator>::Item)> { 0: accum, 1: pair });
                        accum = f(accum, pair);
                    }
                }
            }
            //@ assert self.a |-> ?a_end &*& self.b |-> ?b_end;
            //@ std::iter::trusted_len_owned_end::<A>(t, a_end);
            //@ std::iter::trusted_len_owned_end::<B>(t, b_end);
            if !more {
                break;
            }
            //@ close_points_to(&self);
            //@ assert self |-> ?s_next;
            //@ close Zip_state::<A, B>(t, s_next.a, s_next.b, 0, 0, false);
        }
        accum
    }
}
