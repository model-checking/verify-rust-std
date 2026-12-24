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
    {
        // SAFETY: the caller must uphold the contract for
        // `Iterator::__iterator_get_unchecked`.
        *unsafe { iter::try_get_unchecked(&mut self.it, idx) }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
pub mod str;
