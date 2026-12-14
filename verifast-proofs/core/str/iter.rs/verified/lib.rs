// verifast_options{skip_specless_fns ignore_unwind_paths}

// Crate root for verifying library/core/src/str/iter.rs (Challenge 22).
// str/iter.rs is copied unchanged. Everything in this file and in str/mod.rs is SCAFFOLDING: it supplies the
// `crate::` and `super::` items iter.rs uses. Where iter.rs needs a core-private field or method, a local
// stand-in with the same field names is given (Map, Filter, FlatMap, slice::Split). No function of the stand-ins is in scope.

#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![allow(unused_imports)]
#![allow(unused_features)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![feature(pattern)]
#![feature(slice_internals)]
#![feature(portable_simd)]
#![feature(trusted_len)]
#![feature(trusted_random_access)]
#![feature(try_trait_v2)]
#![feature(iter_advance_by)]
#![feature(exact_size_is_empty)]
#![feature(unboxed_closures)]
#![feature(fn_traits)]
#![feature(str_internals)]
#![feature(min_specialization)]
#![stable(feature = "rust1", since = "1.0.0")]

mod cmp { pub use core::cmp::*; }
mod fmt { pub use core::fmt::*; }
mod convert { pub use core::convert::*; }
mod ops { pub use core::ops::*; }
mod simd { pub use core::simd::*; }
/// Stand-ins for the core::char escape iterators (out of scope; VeriFast's prelude does not declare them).
mod char {
    macro_rules! escape_stand_in { ($($Name:ident)+) => {$(
        #[derive(Clone, Debug)]
        #[stable(feature = "rust1", since = "1.0.0")]
        pub struct $Name { pub(crate) c: Option<char> }
        #[stable(feature = "rust1", since = "1.0.0")]
        impl Iterator for $Name {
            type Item = char;
            fn next(&mut self) -> Option<char> { self.c.take() }
        }
    )+} }
    escape_stand_in! { EscapeDebug EscapeDefault EscapeUnicode }
}
mod num { pub use core::num::*; }

mod slice {
    pub use core::slice::{Iter, memchr};

    /// Stand-in for core::slice::Split (same fields; the private `pred` is called `pred_`, as `pred` is a VeriFast keyword).
    #[stable(feature = "rust1", since = "1.0.0")]
    pub struct Split<'a, T: 'a, P> where P: FnMut(&T) -> bool {
        pub(crate) v: &'a [T],
        pred_: P,
        pub(crate) finished: bool,
    }

    /*@

    // SCAFFOLDING: the part of the stand-in's ownership that has drop glue.
    pred<'a, T, P> <Split<'a, T, P>>.own(t, s) = <P>.own(t, s.pred_);

    lem Split_own_mono<'a0, 'a1, T0, T1, P0, P1>()
        req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<P0>() &*& type_interp::<P1>() &*& Split_own::<'a0, T0, P0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<P0, P1>() == true;
        ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<P0>() &*& type_interp::<P1>() &*& Split_own::<'a1, T1, P1>(t, Split::<'a1, T1, P1> { v: v.v as *[T1], pred_: upcast(v.pred_), finished: upcast(v.finished) });
    {
        open Split_own::<'a0, T0, P0>(t, v);
        own_mono::<P0, P1>(t, v.pred_);
        close Split_own::<'a1, T1, P1>(t, Split::<'a1, T1, P1> { v: v.v as *[T1], pred_: upcast(v.pred_), finished: upcast(v.finished) });
    }

    lem Split_drop<'a, T, P>()
        req Split_own::<'a, T, P>(?t, ?v);
        ens <P>.own(t, v.pred_);
    {
        open Split_own::<'a, T, P>(t, v);
    }

    lem Split_send<'a, T, P>(t1: thread_id_t)
        req type_interp::<T>() &*& type_interp::<P>() &*& Split_own::<'a, T, P>(?t, ?v) &*& is_Send(typeid(P)) == true;
        ens type_interp::<T>() &*& type_interp::<P>() &*& Split_own::<'a, T, P>(t1, v);
    {
        open Split_own::<'a, T, P>(t, v);
        Send::send::<P>(t, t1, v.pred_);
        close Split_own::<'a, T, P>(t1, v);
    }

    @*/
    #[stable(feature = "rust1", since = "1.0.0")]
    impl<T: core::fmt::Debug, P: FnMut(&T) -> bool> core::fmt::Debug for Split<'_, T, P> {
        fn fmt(&self, _f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result { Ok(()) }
    }
    #[stable(feature = "rust1", since = "1.0.0")]
    impl<T, P: Clone + FnMut(&T) -> bool> Clone for Split<'_, T, P> {
        fn clone(&self) -> Self { Split { v: self.v, pred_: self.pred_.clone(), finished: self.finished } }
    }
    #[stable(feature = "rust1", since = "1.0.0")]
    impl<'a, T, P: FnMut(&T) -> bool> Iterator for Split<'a, T, P> {
        type Item = &'a [T];
        fn next(&mut self) -> Option<&'a [T]> { None }
    }
    #[stable(feature = "rust1", since = "1.0.0")]
    impl<'a, T, P: FnMut(&T) -> bool> DoubleEndedIterator for Split<'a, T, P> {
        fn next_back(&mut self) -> Option<&'a [T]> { None }
    }
}

mod iter {
    pub use core::iter::{FusedIterator, TrustedLen, TrustedRandomAccess, TrustedRandomAccessNoCoerce};

    /// core::iter::Copied (iter/adapters/copied.rs). The struct and the body of `__iterator_get_unchecked` are upstream's.
    /// Upstream's impl is for every `I: Iterator<Item = &'a T>`; this one is for the only I that iter.rs uses,
    /// `slice::Iter<'a, T>` (VeriFast cannot find 'a and T from the general form). The other methods are stand-ins.
    #[derive(Clone, Debug)]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub struct Copied<I> {
        pub(crate) it: I,
    }
    #[stable(feature = "rust1", since = "1.0.0")]
    impl<'a, T: Copy> DoubleEndedIterator for Copied<core::slice::Iter<'a, T>> {
        fn next_back(&mut self) -> Option<T> { self.it.next_back().copied() }
    }
    #[stable(feature = "rust1", since = "1.0.0")]
    impl<'a, T: Copy> ExactSizeIterator for Copied<core::slice::Iter<'a, T>> {}
    #[unstable(feature = "trusted_random_access", issue = "none")]
    unsafe impl<I: TrustedRandomAccessNoCoerce> TrustedRandomAccessNoCoerce for Copied<I> {
        const MAY_HAVE_SIDE_EFFECT: bool = I::MAY_HAVE_SIDE_EFFECT;
    }

    // From iter/adapters/zip.rs: upstream's bodies, for I = slice::Iter<'a, T>, as for Copied above. Upstream's are for every
    // I: Iterator, and choose by specialization between this impl (I: TrustedRandomAccessNoCoerce, as slice::Iter is) and
    // one that only panics, which is left out here.
    #[inline]
    pub(crate) unsafe fn try_get_unchecked<'a, T>(it: &mut core::slice::Iter<'a, T>, idx: usize) -> &'a T
    //@ req *it |-> ?i &*& idx < i.as_slice().len() &*& std::slice::elems_alive::<T>(i.as_slice() as *T, i.as_slice().len(), ?a);
    // The reborrow of `it` for the call hasn't ended yet, nor has that inside the call: the caller ends both (end_ref_mut_).
    //@ ens ref_mut_end_token(?p1, it) &*& ref_mut_end_token(?p2, p1) &*& *p2 |-> i &*& std::slice::elems_alive::<T>(i.as_slice() as *T, i.as_slice().len(), a) &*& result as *T == i.as_slice() as *T + idx;
    //@ on_unwind_ens false;
    {
        // SAFETY: the caller must uphold the contract for
        // `Iterator::__iterator_get_unchecked`.
        unsafe { it.try_get_unchecked(idx) }
    }

    unsafe trait SpecTrustedRandomAccess: Iterator {
        /// If `Self: TrustedRandomAccess`, it must be safe to call
        /// `Iterator::__iterator_get_unchecked(self, index)`.
        unsafe fn try_get_unchecked(&mut self, index: usize) -> Self::Item;
    }

    unsafe impl<'a, T> SpecTrustedRandomAccess for core::slice::Iter<'a, T> {
        #[inline]
        unsafe fn try_get_unchecked(&mut self, index: usize) -> &'a T
        //@ req *self |-> ?i &*& index < i.as_slice().len() &*& std::slice::elems_alive::<T>(i.as_slice() as *T, i.as_slice().len(), ?a);
        //@ ens ref_mut_end_token(?p, self) &*& *p |-> i &*& std::slice::elems_alive::<T>(i.as_slice() as *T, i.as_slice().len(), a) &*& result as *T == i.as_slice() as *T + index;
        //@ on_unwind_ens false;
        {
            // SAFETY: the caller must uphold the contract for
            // `Iterator::__iterator_get_unchecked`.
            unsafe { self.__iterator_get_unchecked(index) }
        }
    }

    /// Stand-in for core::iter::Map (same fields).
    #[derive(Clone)]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub struct Map<I, F> { pub(crate) iter: I, f: F }

    /*@

    // SCAFFOLDING: ownership of the stand-in is ownership of its fields.
    pred<I, F> <Map<I, F>>.own(t, v) = <I>.own(t, v.iter) &*& <F>.own(t, v.f);

    lem Map_own_mono<I0, I1, F0, F1>()
        req type_interp::<I0>() &*& type_interp::<I1>() &*& type_interp::<F0>() &*& type_interp::<F1>() &*& Map_own::<I0, F0>(?t, ?v) &*& is_subtype_of::<I0, I1>() == true &*& is_subtype_of::<F0, F1>() == true;
        ens type_interp::<I0>() &*& type_interp::<I1>() &*& type_interp::<F0>() &*& type_interp::<F1>() &*& Map_own::<I1, F1>(t, Map::<I1, F1> { iter: upcast(v.iter), f: upcast(v.f) });
    {
        open Map_own::<I0, F0>(t, v);
        own_mono::<I0, I1>(t, v.iter);
        own_mono::<F0, F1>(t, v.f);
        close Map_own::<I1, F1>(t, Map::<I1, F1> { iter: upcast(v.iter), f: upcast(v.f) });
    }

    lem Map_drop<I, F>()
        req Map_own::<I, F>(?t, ?v);
        ens <I>.own(t, v.iter) &*& <F>.own(t, v.f);
    {
        open Map_own::<I, F>(t, v);
    }

    lem Map_send<I, F>(t1: thread_id_t)
        req type_interp::<I>() &*& type_interp::<F>() &*& Map_own::<I, F>(?t, ?v) &*& is_Send(typeid(I)) && is_Send(typeid(F));
        ens type_interp::<I>() &*& type_interp::<F>() &*& Map_own::<I, F>(t1, v);
    {
        open Map_own::<I, F>(t, v);
        Send::send::<I>(t, t1, v.iter);
        Send::send::<F>(t, t1, v.f);
        close Map_own::<I, F>(t1, v);
    }

    @*/
    #[stable(feature = "rust1", since = "1.0.0")]
    impl<I: core::fmt::Debug, F> core::fmt::Debug for Map<I, F> {
        fn fmt(&self, _f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result { Ok(()) }
    }
    #[stable(feature = "rust1", since = "1.0.0")]
    impl<B, I: Iterator, F: FnMut(I::Item) -> B> Iterator for Map<I, F> {
        type Item = B;
        fn next(&mut self) -> Option<B> { self.iter.next().map(&mut self.f) }
    }
    #[stable(feature = "rust1", since = "1.0.0")]
    impl<B, I: DoubleEndedIterator, F: FnMut(I::Item) -> B> DoubleEndedIterator for Map<I, F> {
        fn next_back(&mut self) -> Option<B> { self.iter.next_back().map(&mut self.f) }
    }

    /// Stand-in for core::iter::Filter (same fields).
    #[derive(Clone)]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub struct Filter<I, P> { pub(crate) iter: I, predicate: P }

    /*@

    // SCAFFOLDING: ownership of the stand-in is ownership of its fields.
    pred<I, P> <Filter<I, P>>.own(t, v) = <I>.own(t, v.iter) &*& <P>.own(t, v.predicate);

    lem Filter_own_mono<I0, I1, P0, P1>()
        req type_interp::<I0>() &*& type_interp::<I1>() &*& type_interp::<P0>() &*& type_interp::<P1>() &*& Filter_own::<I0, P0>(?t, ?v) &*& is_subtype_of::<I0, I1>() == true &*& is_subtype_of::<P0, P1>() == true;
        ens type_interp::<I0>() &*& type_interp::<I1>() &*& type_interp::<P0>() &*& type_interp::<P1>() &*& Filter_own::<I1, P1>(t, Filter::<I1, P1> { iter: upcast(v.iter), predicate: upcast(v.predicate) });
    {
        open Filter_own::<I0, P0>(t, v);
        own_mono::<I0, I1>(t, v.iter);
        own_mono::<P0, P1>(t, v.predicate);
        close Filter_own::<I1, P1>(t, Filter::<I1, P1> { iter: upcast(v.iter), predicate: upcast(v.predicate) });
    }

    lem Filter_drop<I, P>()
        req Filter_own::<I, P>(?t, ?v);
        ens <I>.own(t, v.iter) &*& <P>.own(t, v.predicate);
    {
        open Filter_own::<I, P>(t, v);
    }

    lem Filter_send<I, P>(t1: thread_id_t)
        req type_interp::<I>() &*& type_interp::<P>() &*& Filter_own::<I, P>(?t, ?v) &*& is_Send(typeid(I)) && is_Send(typeid(P));
        ens type_interp::<I>() &*& type_interp::<P>() &*& Filter_own::<I, P>(t1, v);
    {
        open Filter_own::<I, P>(t, v);
        Send::send::<I>(t, t1, v.iter);
        Send::send::<P>(t, t1, v.predicate);
        close Filter_own::<I, P>(t1, v);
    }

    @*/
    #[stable(feature = "rust1", since = "1.0.0")]
    impl<I: core::fmt::Debug, P> core::fmt::Debug for Filter<I, P> {
        fn fmt(&self, _f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result { Ok(()) }
    }
    #[stable(feature = "rust1", since = "1.0.0")]
    impl<I: Iterator, P: FnMut(&I::Item) -> bool> Iterator for Filter<I, P> {
        type Item = I::Item;
        fn next(&mut self) -> Option<I::Item> { self.iter.find(&mut self.predicate) }
    }
    #[stable(feature = "rust1", since = "1.0.0")]
    impl<I: DoubleEndedIterator, P: FnMut(&I::Item) -> bool> DoubleEndedIterator for Filter<I, P> {
        fn next_back(&mut self) -> Option<I::Item> { self.iter.rfind(&mut self.predicate) }
    }

    /// Stand-in for core::iter::FlatMap, with its crate-private `into_parts`.
    #[derive(Clone)]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub struct FlatMap<I, U, F> { iter: I, f: F, front: Option<U>, back: Option<U> }
    impl<I, U, F> FlatMap<I, U, F> {
        pub(crate) fn into_parts(self) -> (Option<U>, Option<I>, Option<U>) { (self.front, Some(self.iter), self.back) }
    }
    #[stable(feature = "rust1", since = "1.0.0")]
    impl<I: core::fmt::Debug, U: core::fmt::Debug, F> core::fmt::Debug for FlatMap<I, U, F> {
        fn fmt(&self, _f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result { Ok(()) }
    }
    #[stable(feature = "rust1", since = "1.0.0")]
    impl<I: Iterator, U: Iterator, F: FnMut(I::Item) -> U> Iterator for FlatMap<I, U, F> {
        type Item = U::Item;
        fn next(&mut self) -> Option<U::Item> { None }
    }
}

// At the crate root, not in `mod iter`: VeriFast finds an impl's fn from another module only there.
#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T: Copy> Iterator for iter::Copied<core::slice::Iter<'a, T>> {
    type Item = T;
    fn next(&mut self) -> Option<T> { self.it.next().copied() }

    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> T
    where
        Self: iter::TrustedRandomAccessNoCoerce,
    /*@
    req *self |-> ?c &*& [?f](c.it.as_slice() as *T)[..c.it.as_slice().len()] |-> ?vs &*& idx < c.it.as_slice().len();
    @*/
    //@ ens *self |-> c &*& [f](c.it.as_slice() as *T)[..c.it.as_slice().len()] |-> vs &*& result == nth(idx, vs);
    //@ on_unwind_ens false;
    {
        //@ open_points_to(self);
        // SAFETY: the caller must uphold the contract for
        // `Iterator::__iterator_get_unchecked`.
        //@ let p = c.it.as_slice() as *T;
        //@ close std::slice::elems_alive::<T>(p, c.it.as_slice().len(), std::slice::ReadAccess(f, vs));
        let r = unsafe { iter::try_get_unchecked(&mut self.it, idx) };
        // The borrows end, the innermost first: the one inside the second helper, the one inside the first, and `&mut self.it`.
        //@ end_ref_mut_::<core::slice::Iter<'a, T>>();
        //@ end_ref_mut_::<core::slice::Iter<'a, T>>();
        //@ end_ref_mut_::<core::slice::Iter<'a, T>>();
        //@ open std::slice::elems_alive::<T>(p, c.it.as_slice().len(), _);
        //@ close_points_to(self);
        //@ array_split(p, idx);
        //@ drop_n_plus_one(idx, vs);
        //@ open array::<T>(p + idx, _, _);
        let v = *r;
        //@ close [f]array::<T>(p + idx, c.it.as_slice().len() - idx, drop(idx, vs));
        //@ array_join(p);
        v
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
pub mod str;
