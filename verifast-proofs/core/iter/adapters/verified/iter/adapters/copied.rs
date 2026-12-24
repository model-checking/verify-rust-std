use safety::requires;

use crate::iter::adapters::zip::try_get_unchecked;
use crate::iter::adapters::{SourceIter, TrustedRandomAccess, TrustedRandomAccessNoCoerce};
use crate::iter::{FusedIterator, InPlaceIterable, TrustedLen};
#[cfg(kani)]
use crate::kani;
use crate::mem::{MaybeUninit, SizedTypeProperties};
use crate::num::NonZero;
use crate::ops::Try;
use crate::{array, ptr};

/// An iterator that copies the elements of an underlying iterator.
///
/// This `struct` is created by the [`copied`] method on [`Iterator`]. See its
/// documentation for more.
///
/// [`copied`]: Iterator::copied
/// [`Iterator`]: trait.Iterator.html
#[stable(feature = "iter_copied", since = "1.36.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[derive(Clone, Debug)]
pub struct Copied<I> {
    it: I,
}

/*@
pred<I> <iter::adapters::copied::Copied<I>>.own(t, s) = <I>.own(t, s.it);

lem iter::adapters::copied::Copied_drop<I>()
    req iter::adapters::copied::Copied_own::<I>(?t, ?s);
    ens <I>.own(t, s.it);
{
    open iter::adapters::copied::Copied_own::<I>(t, s);
}

lem iter::adapters::copied::Copied_own_mono<I0, I1>()
    req type_interp::<I0>() &*& type_interp::<I1>() &*& iter::adapters::copied::Copied_own::<I0>(?t, ?v) &*& is_subtype_of::<I0, I1>() == true;
    ens type_interp::<I0>() &*& type_interp::<I1>() &*& iter::adapters::copied::Copied_own::<I1>(t, iter::adapters::copied::Copied::<I1> { it: upcast(v.it) });
{
    open iter::adapters::copied::Copied_own::<I0>(t, v);
    own_mono::<I0, I1>(t, v.it);
    close iter::adapters::copied::Copied_own::<I1>(t, iter::adapters::copied::Copied::<I1> { it: upcast(v.it) });
}

lem iter::adapters::copied::Copied_send<I>(t1: thread_id_t)
    req type_interp::<I>() &*& is_Send(typeid(iter::adapters::copied::Copied<I>)) == true &*& iter::adapters::copied::Copied_own::<I>(?t0, ?v);
    ens type_interp::<I>() &*& iter::adapters::copied::Copied_own::<I>(t1, v);
{
    open iter::adapters::copied::Copied_own::<I>(t0, v);
    Send::send::<I>(t0, t1, v.it);
    close iter::adapters::copied::Copied_own::<I>(t1, v);
}
@*/

impl<I> Copied<I> {
    pub(in crate::iter) const fn new(it: I) -> Copied<I> {
        Copied { it }
    }

    #[doc(hidden)]
    #[unstable(feature = "copied_into_inner", issue = "none")]
    pub fn into_inner(self) -> I {
        self.it
    }
}

fn copy_fold<T: Copy, Acc>(mut f: impl FnMut(Acc, T) -> Acc) -> impl FnMut(Acc, &T) -> Acc {
    move |acc, &elt| f(acc, elt)
}

fn copy_try_fold<T: Copy, Acc, R>(mut f: impl FnMut(Acc, T) -> R) -> impl FnMut(Acc, &T) -> R {
    move |acc, &elt| f(acc, elt)
}

#[stable(feature = "iter_copied", since = "1.36.0")]
impl<'a, I, T: 'a> Iterator for Copied<I>
where
    I: Iterator<Item = &'a T>,
    T: Copy,
{
    type Item = T;

    fn next(&mut self) -> Option<T> {
        self.it.next().copied()
    }

    fn next_chunk<const N: usize>(
        &mut self,
    ) -> Result<[Self::Item; N], array::IntoIter<Self::Item, N>>
    where
        Self: Sized,
    {
        <I as SpecNextChunk<'_, N, T>>::spec_next_chunk(&mut self.it)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.it.size_hint()
    }

    #[inline]
    fn try_fold<B, F, R>(&mut self, init: B, f: F) -> R
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> R,
        R: Try<Output = B>,
    {
        self.it.try_fold(init, copy_try_fold(f))
    }

    #[inline]
    fn fold<Acc, F>(self, init: Acc, f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    {
        self.it.fold(init, copy_fold(f))
    }

    fn nth(&mut self, n: usize) -> Option<T> {
        self.it.nth(n).copied()
    }

    fn last(self) -> Option<T> {
        self.it.last().copied()
    }

    fn count(self) -> usize {
        self.it.count()
    }

    #[inline]
    fn advance_by(&mut self, n: usize) -> Result<(), NonZero<usize>> {
        self.it.advance_by(n)
    }

    #[requires(idx < self.it.size_hint().0)]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> T
    where
        Self: TrustedRandomAccessNoCoerce,
    //@ req thread_token(?t) &*& [_]std::marker::is_copy::<T>() &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& std::iter::tra_active::<I>(t, s0.it, ?id, ?sz) &*& 0 <= idx &*& idx < sz &*& sz <= usize::MAX &*& iter::tra_slot::<I>(t, id, idx);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& std::iter::tra_active::<I>(t, s1.it, id, sz) &*& <T>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& std::iter::tra_active::<I>(t, s1.it, id, sz);
    {
        //@ open_points_to(self);
        // SAFETY: the caller must uphold the contract for
        // `Iterator::__iterator_get_unchecked`.
        let r = unsafe { try_get_unchecked(&mut self.it, idx) };
        //@ close_points_to(self);
        //@ std::marker::open_ref_own::<'a, T>(t, r);
        //@ std::marker::copy_share_open::<T>('a, t, r, qa);
        let v = *r;
        //@ std::marker::copy_share_close::<T>('a, t, r);
        v
    }
}

#[stable(feature = "iter_copied", since = "1.36.0")]
impl<'a, I, T: 'a> DoubleEndedIterator for Copied<I>
where
    I: DoubleEndedIterator<Item = &'a T>,
    T: Copy,
{
    fn next_back(&mut self) -> Option<T> {
        self.it.next_back().copied()
    }

    #[inline]
    fn try_rfold<B, F, R>(&mut self, init: B, f: F) -> R
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> R,
        R: Try<Output = B>,
    {
        self.it.try_rfold(init, copy_try_fold(f))
    }

    #[inline]
    fn rfold<Acc, F>(self, init: Acc, f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    {
        self.it.rfold(init, copy_fold(f))
    }

    #[inline]
    fn advance_back_by(&mut self, n: usize) -> Result<(), NonZero<usize>> {
        self.it.advance_back_by(n)
    }
}

#[stable(feature = "iter_copied", since = "1.36.0")]
impl<'a, I, T: 'a> ExactSizeIterator for Copied<I>
where
    I: ExactSizeIterator<Item = &'a T>,
    T: Copy,
{
    fn len(&self) -> usize {
        self.it.len()
    }

    fn is_empty(&self) -> bool {
        self.it.is_empty()
    }
}

#[stable(feature = "iter_copied", since = "1.36.0")]
impl<'a, I, T: 'a> FusedIterator for Copied<I>
where
    I: FusedIterator<Item = &'a T>,
    T: Copy,
{
}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<I> TrustedRandomAccess for Copied<I> where I: TrustedRandomAccess {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<I> TrustedRandomAccessNoCoerce for Copied<I>
where
    I: TrustedRandomAccessNoCoerce,
{
    const MAY_HAVE_SIDE_EFFECT: bool = I::MAY_HAVE_SIDE_EFFECT;
}

#[stable(feature = "iter_copied", since = "1.36.0")]
unsafe impl<'a, I, T: 'a> TrustedLen for Copied<I>
where
    I: TrustedLen<Item = &'a T>,
    T: Copy,
{
}

trait SpecNextChunk<'a, const N: usize, T: 'a>: Iterator<Item = &'a T>
where
    T: Copy,
{
    fn spec_next_chunk(&mut self) -> Result<[T; N], array::IntoIter<T, N>>;
}

impl<'a, const N: usize, I, T: 'a> SpecNextChunk<'a, N, T> for I
where
    I: Iterator<Item = &'a T>,
    T: Copy,
{
    default fn spec_next_chunk(&mut self) -> Result<[T; N], array::IntoIter<T, N>> {
        array::iter_next_chunk(&mut self.copied())
    }
}

/*@
lem open_array_MaybeUninit<T>(p: *std::mem::MaybeUninit<T>, n: usize)
    req array::<std::mem::MaybeUninit<T>>(p, n, ?elems);
    ens array_::<T>(p as *T, n, _);
{
    open array::<std::mem::MaybeUninit<T>>(p, n, elems);
    if n == 0 {
        close array_::<T>(p as *T, 0, nil);
    } else {
        std::mem::open_MaybeUninit::<T>(p);
        open_array_MaybeUninit::<T>(p + 1, n - 1);
        close array_::<T>(p as *T, n, _);
    }
}

lem close_array_MaybeUninit<T>(p: *std::mem::MaybeUninit<T>, n: usize)
    req array::<T>(p as *T, n, ?vs);
    ens array::<std::mem::MaybeUninit<T>>(p, n, map(std::mem::MaybeUninit::new, vs));
{
    open array::<T>(p as *T, n, vs);
    if n == 0 {
        close array::<std::mem::MaybeUninit<T>>(p, 0, nil);
    } else {
        std::mem::close_MaybeUninit::<T>(p);
        close_array_MaybeUninit::<T>(p + 1, n - 1);
        close array::<std::mem::MaybeUninit<T>>(p, n, _);
    }
}

lem foreach_own_to_maybe_uninit<T>(vs: list<T>, t: thread_id_t)
    req foreach(vs, own::<T>(t));
    ens foreach(map(std::mem::MaybeUninit::new, vs), std::mem::maybe_uninit_init_own::<T>(t));
{
    open foreach(vs, own::<T>(t));
    match vs {
        nil => {
            close foreach(nil, std::mem::maybe_uninit_init_own::<T>(t));
        }
        cons(v, vs0) => {
            open own::<T>(t)(v);
            close std::mem::maybe_uninit_init_own::<T>(t)(std::mem::MaybeUninit::new(v));
            foreach_own_to_maybe_uninit::<T>(vs0, t);
            close foreach(cons(std::mem::MaybeUninit::new(v), map(std::mem::MaybeUninit::new, vs0)), std::mem::maybe_uninit_init_own::<T>(t));
        }
    }
}

lem take_all_eq_mu<T>(xs: list<T>, n: i32)
    req length(xs) == n;
    ens take(n, xs) == xs;
{
    match xs {
        nil => {}
        cons(h, t) => {
            take_all_eq_mu::<T>(t, n - 1);
        }
    }
}

lem length_take_pos<T>(xs: list<T>, n: i32)
    req 0 < n &*& n <= length(xs);
    ens length(take(n, xs)) == n;
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if n > 1 {
                length_take_pos::<T>(xs0, n - 1);
            }
        }
    }
}

lem take_append_exact<T>(xs: list<T>, ys: list<T>, n: i32)
    req length(xs) == n;
    ens take(n, append(xs, ys)) == xs;
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            take_append_exact::<T>(xs0, ys, n - 1);
        }
    }
}

lem length_map_mu<T>(xs: list<T>)
    req true;
    ens length(map(std::mem::MaybeUninit::new, xs)) == length(xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            length_map_mu::<T>(xs0);
        }
    }
}

lem discard_advance_result(t: thread_id_t, r: std::result::Result<(), std::num::NonZero<usize>>)
    req <std::result::Result<(), std::num::NonZero<usize>>>.own(t, r);
    ens true;
{
    open <std::result::Result<(), std::num::NonZero<usize>>>.own(t, r);
    match r {
        Result::Ok(u) => {
            open_tuple_0_own(t);
        }
        Result::Err(nz) => {
            leak <std::num::NonZero<usize>>.own(t, nz);
        }
    }
}
@*/

impl<'a, const N: usize, T: 'a> SpecNextChunk<'a, N, T> for crate::slice::Iter<'a, T>
where
    T: Copy,
{
    // The lifetime of `&mut self` is named `'b` (the original elides it) so that the ghost calls of the
    // `std::slice::slice_iter_mut_len_*` and `*_slice_iter_as_ref` lemmas below can name the type of `self`.
    fn spec_next_chunk<'b>(&'b mut self) -> Result<[T; N], array::IntoIter<T, N>>
    //@ req thread_token(?t) &*& [_]std::marker::is_copy::<T>() &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <std::slice::Iter<'a, T>>.own(t, s0) &*& 0 <= int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= usize::MAX;
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <std::slice::Iter<'a, T>>.own(t, s1) &*& <std::result::Result<[T; N], array::IntoIter<T, N>>>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <std::slice::Iter<'a, T>>.own(t, s1);
    {
        let mut raw_array = [const { MaybeUninit::uninit() }; N];

        //@ let k_len = begin_lifetime();
        //@ std::slice::slice_iter_mut_len_begin::<'b, 'a, T>(k_len, t, &self, self, self as *std::slice::Iter<'a, T>);
        let len = self.len();
        //@ end_lifetime(k_len);
        //@ std::slice::slice_iter_mut_len_finish::<'b, 'a, T>(k_len, t, &self);

        if T::IS_ZST {
            if len < N {
                /*@
                if len == 0 {
                    close foreach(nil, std::mem::maybe_uninit_init_own::<T>(t));
                } else {
                    std::slice::slice_iter_open_copy::<'a, T>(t, s0, 1);
                    assert [?f_z]std::slice::slice_iter_ptr::<std::slice::Iter<'a, T>, T>(s0)[..len] |-> ?vs_z;
                    assert foreach(take(1, vs_z), own::<T>(t));
                    match vs_z {
                        nil => {}
                        cons(v0, vs_z0) => {
                            open foreach(cons(v0, nil), own::<T>(t));
                            open own::<T>(t)(v0);
                            open foreach(nil, own::<T>(t));
                            Array_to_array::<std::mem::MaybeUninit<T>, N>(&raw_array);
                            std::slice::zst_copy_maybe_uninit_array_init::<T>(t, v0, &raw_array as *std::mem::MaybeUninit<T>, len);
                            assert (&raw_array as *std::mem::MaybeUninit<T>)[..int_of_const(typeid(N))] |-> ?ms_z;
                            array_to_Array::<std::mem::MaybeUninit<T>, N>(&raw_array);
                            std::mem::Array_elems_Array_of_elems::<std::mem::MaybeUninit<T>, N>(ms_z);
                        }
                    }
                    std::slice::slice_iter_close_copy::<'a, T>(t, s0);
                }
                @*/
                let _ = self.advance_by(len);
                //@ assert <std::result::Result<(), std::num::NonZero<usize>>>.own(t, ?_r1);
                //@ discard_advance_result(t, _r1);
                // SAFETY: ZSTs can be conjured ex nihilo; only the amount has to be correct
                let res1 = Err(unsafe { array::IntoIter::new_unchecked(raw_array, 0..len) });
                //@ close <std::result::Result<[T; N], array::IntoIter<T, N>>>.own(t, res1);
                return res1;
            }

            /*@
            if int_of_const(typeid(N)) == 0 {
                std::mem::length_Array_elems::<std::mem::MaybeUninit<T>, N>(raw_array);
                match Array_elems::<std::mem::MaybeUninit<T>, N>(raw_array) {
                    nil => {
                        close foreach(nil, std::mem::maybe_uninit_init_own::<T>(t));
                    }
                    cons(h_e, t_e) => {}
                }
            } else {
                std::slice::slice_iter_open_copy::<'a, T>(t, s0, 1);
                assert [?f_z2]std::slice::slice_iter_ptr::<std::slice::Iter<'a, T>, T>(s0)[..len] |-> ?vs_z2;
                match vs_z2 {
                    nil => {}
                    cons(v0, vs_z20) => {
                        open foreach(cons(v0, nil), own::<T>(t));
                        open own::<T>(t)(v0);
                        open foreach(nil, own::<T>(t));
                        Array_to_array::<std::mem::MaybeUninit<T>, N>(&raw_array);
                        std::slice::zst_copy_maybe_uninit_array_init::<T>(t, v0, &raw_array as *std::mem::MaybeUninit<T>, int_of_const(typeid(N)));
                        assert (&raw_array as *std::mem::MaybeUninit<T>)[..int_of_const(typeid(N))] |-> ?ms_z2;
                        array_to_Array::<std::mem::MaybeUninit<T>, N>(&raw_array);
                        std::mem::Array_elems_Array_of_elems::<std::mem::MaybeUninit<T>, N>(ms_z2);
                        take_all_eq_mu::<std::mem::MaybeUninit<T>>(ms_z2, int_of_const(typeid(N)));
                    }
                }
                std::slice::slice_iter_close_copy::<'a, T>(t, s0);
            }
            @*/
            let _ = self.advance_by(N);
            //@ assert <std::result::Result<(), std::num::NonZero<usize>>>.own(t, ?_r2);
            //@ discard_advance_result(t, _r2);
            // SAFETY: ditto
            let arr2 = unsafe { MaybeUninit::array_assume_init(raw_array) };
            //@ close Array_own::<T, N>()(t, arr2);
            let res2 = Ok(arr2);
            //@ close <std::result::Result<[T; N], array::IntoIter<T, N>>>.own(t, res2);
            return res2;
        }

        if len < N {
            // SAFETY: `len` indicates that this many elements are available and we just checked that
            // it fits into the array.
            unsafe {
                //@ std::slice::slice_iter_open_copy::<'a, T>(t, s0, len);
                //@ assert [?f_c1]std::slice::slice_iter_ptr::<std::slice::Iter<'a, T>, T>(s0)[..len] |-> ?vs_c1;
                //@ Array_to_array::<std::mem::MaybeUninit<T>, N>(&raw_array);
                //@ array_split::<std::mem::MaybeUninit<T>>(&raw_array as *std::mem::MaybeUninit<T>, len);
                //@ assert ((&raw_array as *std::mem::MaybeUninit<T>) + len)[..int_of_const(typeid(N)) - len] |-> ?suf_c1;
                //@ open_array_MaybeUninit::<T>(&raw_array as *std::mem::MaybeUninit<T>, len);
                //@ std::slice::open_slice_iter_as_ref::<'b, 'a, T>(&self, self, self as *std::slice::Iter<'a, T>, 0 as *T);
                ptr::copy_nonoverlapping(
                    self.as_ref().as_ptr(),
                    raw_array.as_mut_ptr() as *mut T,
                    len,
                );
                //@ std::slice::close_slice_iter_as_ref::<'b, 'a, T>(&self, 0 as *T);
                //@ close_array_MaybeUninit::<T>(&raw_array as *std::mem::MaybeUninit<T>, len);
                //@ array_join::<std::mem::MaybeUninit<T>>(&raw_array as *std::mem::MaybeUninit<T>);
                //@ array_to_Array::<std::mem::MaybeUninit<T>, N>(&raw_array);
                //@ length_map_mu::<T>(vs_c1);
                //@ std::mem::Array_elems_Array_of_elems::<std::mem::MaybeUninit<T>, N>(append(map(std::mem::MaybeUninit::new, vs_c1), suf_c1));
                //@ take_append_exact::<std::mem::MaybeUninit<T>>(map(std::mem::MaybeUninit::new, vs_c1), suf_c1, len);
                //@ foreach_own_to_maybe_uninit::<T>(vs_c1, t);
                //@ std::slice::slice_iter_close_copy::<'a, T>(t, s0);
                let _ = self.advance_by(len);
                //@ assert <std::result::Result<(), std::num::NonZero<usize>>>.own(t, ?_r3);
                //@ discard_advance_result(t, _r3);
                let res3 = Err(array::IntoIter::new_unchecked(raw_array, 0..len));
                //@ close <std::result::Result<[T; N], array::IntoIter<T, N>>>.own(t, res3);
                return res3;
            }
        }

        // SAFETY: `len` is larger than the array size. Copy a fixed amount here to fully initialize
        // the array.
        unsafe {
            //@ std::slice::slice_iter_open_copy::<'a, T>(t, s0, int_of_const(typeid(N)));
            //@ assert [?f_c2]std::slice::slice_iter_ptr::<std::slice::Iter<'a, T>, T>(s0)[..len] |-> ?vs_c2;
            //@ array_split::<T>(std::slice::slice_iter_ptr::<std::slice::Iter<'a, T>, T>(s0), int_of_const(typeid(N)));
            //@ Array_to_array::<std::mem::MaybeUninit<T>, N>(&raw_array);
            //@ open_array_MaybeUninit::<T>(&raw_array as *std::mem::MaybeUninit<T>, int_of_const(typeid(N)));
            //@ std::slice::open_slice_iter_as_ref::<'b, 'a, T>(&self, self, self as *std::slice::Iter<'a, T>, 0 as *T);
            ptr::copy_nonoverlapping(self.as_ref().as_ptr(), raw_array.as_mut_ptr() as *mut T, N);
            //@ std::slice::close_slice_iter_as_ref::<'b, 'a, T>(&self, 0 as *T);
            //@ close_array_MaybeUninit::<T>(&raw_array as *std::mem::MaybeUninit<T>, int_of_const(typeid(N)));
            //@ array_to_Array::<std::mem::MaybeUninit<T>, N>(&raw_array);
            //@ length_map_mu::<T>(take(int_of_const(typeid(N)), vs_c2));
            //@ std::mem::Array_elems_Array_of_elems::<std::mem::MaybeUninit<T>, N>(map(std::mem::MaybeUninit::new, take(int_of_const(typeid(N)), vs_c2)));
            //@ foreach_own_to_maybe_uninit::<T>(take(int_of_const(typeid(N)), vs_c2), t);
            //@ array_join::<T>(std::slice::slice_iter_ptr::<std::slice::Iter<'a, T>, T>(s0));
            //@ std::slice::slice_iter_close_copy::<'a, T>(t, s0);
            let _ = self.advance_by(N);
            //@ assert <std::result::Result<(), std::num::NonZero<usize>>>.own(t, ?_r4);
            //@ discard_advance_result(t, _r4);
            let arr4 = MaybeUninit::array_assume_init(raw_array);
            //@ close Array_own::<T, N>()(t, arr4);
            let res4 = Ok(arr4);
            //@ close <std::result::Result<[T; N], array::IntoIter<T, N>>>.own(t, res4);
            res4
        }
    }
}

#[stable(feature = "default_iters", since = "1.70.0")]
impl<I: Default> Default for Copied<I> {
    /// Creates a `Copied` iterator from the default value of `I`
    /// ```
    /// # use core::slice;
    /// # use core::iter::Copied;
    /// let iter: Copied<slice::Iter<'_, u8>> = Default::default();
    /// assert_eq!(iter.len(), 0);
    /// ```
    fn default() -> Self {
        Self::new(Default::default())
    }
}

#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<I> SourceIter for Copied<I>
where
    I: SourceIter,
{
    type Source = I::Source;

    #[inline]
    unsafe fn as_inner(&mut self) -> &mut I::Source {
        // SAFETY: unsafe function forwarding to unsafe function with the same requirements
        unsafe { SourceIter::as_inner(&mut self.it) }
    }
}

#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<I: InPlaceIterable> InPlaceIterable for Copied<I> {
    const EXPAND_BY: Option<NonZero<usize>> = I::EXPAND_BY;
    const MERGE_BY: Option<NonZero<usize>> = I::MERGE_BY;
}
