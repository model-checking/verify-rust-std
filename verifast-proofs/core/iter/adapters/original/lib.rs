#![no_core]
#![allow(
    internal_features,
    incomplete_features,
    unused_imports,
    dead_code,
    unused_variables,
    unused_mut,
    non_camel_case_types,
    unreachable_code,
    unreachable_patterns,
    deprecated,
    unstable_features,
    unused_unsafe
)]
#![feature(
    no_core,
    prelude_import,
    core_intrinsics,
    staged_api,
    rustc_attrs,
    specialization,
    trusted_len,
    trusted_random_access,
    trusted_step,
    trusted_fused,
    inplace_iteration,
    try_trait_v2,
    iter_next_chunk,
    iter_array_chunks,
    iter_map_windows,
    maybe_uninit_array_assume_init,
    array_try_from_fn,
    exact_size_is_empty,
    iter_advance_by,
    sized_type_properties,
    never_type,
    new_range_api,
    offset_of_enum,
    try_blocks,
    const_trait_impl,
    const_iter,
    step_trait,
    ptr_as_uninit,
    slice_ptr_get,
    ub_checks,
    maybe_uninit_slice,
    array_into_iter_constructors,
    maybe_uninit_uninit_array_transpose,
    cast_maybe_uninit,
    ptr_cast_slice,
    panic_internals,
    try_trait_v2_residual
)]
#![allow(ineffective_unstable_trait_impl)]

extern crate core as std;
extern crate self as core;
extern crate safety;

pub(crate) mod prelude {
    pub use std::clone::Clone;
    pub use std::cmp::{Eq, Ord, PartialEq, PartialOrd};
    pub use std::convert::{AsMut, AsRef, From, Into, TryFrom, TryInto};
    pub use std::default::Default;
    pub use std::marker::{Copy, Send, Sized, Sync, Unpin};
    pub use std::mem::drop;
    pub use std::ops::{Drop, Fn, FnMut, FnOnce};
    pub use std::option::Option::{self, None, Some};
    pub use std::result::Result::{self, Err, Ok};
    pub use std::{
        assert, assert_eq, cfg, debug_assert, debug_assert_eq, panic, todo, unreachable,
    };
    pub use std::prelude::rust_2024::{derive, Debug, Hash};
    pub use crate::iter::{DoubleEndedIterator, ExactSizeIterator, IntoIterator, Iterator};
}

#[prelude_import]
#[allow(unused)]
use prelude::*;

pub use std::clone;
pub use std::cmp;
pub use std::convert;
pub use std::default;
pub use std::fmt;
pub use std::hash;
pub use std::hint;
pub use std::intrinsics;
pub use std::marker;
pub mod mem {
    pub use std::mem::*;

    #[inline]
    pub(crate) const fn forget<T>(t: T) {
        let _ = std::mem::ManuallyDrop::new(t);
    }
}
pub use std::num;
pub use std::option;
pub use std::pin;
pub use std::ptr;
pub use std::result;
pub use std::slice;

pub mod ub_checks {
    #[unstable(feature = "ub_checks", issue = "none")]
    pub trait Invariant {
        fn is_safe(&self) -> bool;
    }
}

pub mod ops {
    pub use std::ops::{
        Add, AddAssign, BitAnd, BitAndAssign, BitOr, BitOrAssign, BitXor, BitXorAssign, Bound,
        Deref, DerefMut, Div, DivAssign, Drop, Fn, FnMut, FnOnce, FromResidual, Index, IndexMut,
        Mul, MulAssign, Neg, Not, Range, RangeBounds, RangeFrom, RangeFull, RangeInclusive,
        RangeTo, RangeToInclusive, Rem, RemAssign, Residual, Shl, ShlAssign, Shr, ShrAssign, Sub,
        SubAssign, Try,
    };

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum ControlFlow<B, C = ()> {
        Continue(C),
        Break(B),
    }

    impl<B, C> ControlFlow<B, C> {
        #[inline]
        pub fn break_value(self) -> Option<B> {
            match self {
                ControlFlow::Continue(..) => None,
                ControlFlow::Break(x) => Some(x),
            }
        }

        #[inline]
        pub fn from_try(r: B) -> Self
        where
            B: Try<Output = C>,
        {
            match r.branch() {
                std::ops::ControlFlow::Continue(c) => ControlFlow::Continue(c),
                std::ops::ControlFlow::Break(b) => {
                    ControlFlow::Break(FromResidual::from_residual(b))
                }
            }
        }

        #[inline]
        pub fn into_try(self) -> B
        where
            B: Try<Output = C>,
        {
            match self {
                ControlFlow::Continue(c) => B::from_output(c),
                ControlFlow::Break(b) => b,
            }
        }
    }

    impl<B, C> FromResidual<ControlFlow<B, !>> for ControlFlow<B, C> {
        #[inline]
        fn from_residual(residual: ControlFlow<B, !>) -> Self {
            match residual {
                ControlFlow::Break(b) => ControlFlow::Break(b),
                ControlFlow::Continue(never) => match never {},
            }
        }
    }

    impl<B, C> Residual<C> for ControlFlow<B, !> {
        type TryType = ControlFlow<B, C>;
    }

    impl<B, C> Try for ControlFlow<B, C> {
        type Output = C;
        type Residual = ControlFlow<B, !>;

        #[inline]
        fn from_output(output: C) -> Self {
            ControlFlow::Continue(output)
        }

        #[inline]
        fn branch(self) -> std::ops::ControlFlow<Self::Residual, Self::Output> {
            match self {
                ControlFlow::Continue(c) => std::ops::ControlFlow::Continue(c),
                ControlFlow::Break(b) => std::ops::ControlFlow::Break(ControlFlow::Break(b)),
            }
        }
    }

    pub(crate) struct NeverShortCircuit<T>(pub T);

    pub(crate) enum NeverShortCircuitResidual {}

    impl<T> NeverShortCircuit<T> {
        #[inline]
        pub fn wrap_mut_2<A, B>(mut f: impl FnMut(A, B) -> T) -> impl FnMut(A, B) -> Self {
            move |a, b| NeverShortCircuit(f(a, b))
        }
    }

    impl<T> FromResidual<NeverShortCircuitResidual> for NeverShortCircuit<T> {
        #[inline]
        fn from_residual(never: NeverShortCircuitResidual) -> Self {
            match never {}
        }
    }

    impl<T> Residual<T> for NeverShortCircuitResidual {
        type TryType = NeverShortCircuit<T>;
    }

    impl<T> Try for NeverShortCircuit<T> {
        type Output = T;
        type Residual = NeverShortCircuitResidual;

        #[inline]
        fn from_output(output: T) -> Self {
            NeverShortCircuit(output)
        }

        #[inline]
        fn branch(self) -> std::ops::ControlFlow<Self::Residual, Self::Output> {
            std::ops::ControlFlow::Continue(self.0)
        }
    }
}

pub mod range {
    use crate::ops::Range;

    #[derive(Clone, Debug)]
    pub struct RangeIter<T>(pub Range<T>);
}

pub mod array {
    use crate::fmt;
    use crate::mem::{ManuallyDrop, MaybeUninit};
    use crate::ops::Range;
    use crate::ptr;

    pub use std::array::from_fn;

    #[derive(Debug)]
    pub struct IntoIter<T, const N: usize> {
        data: [MaybeUninit<T>; N],
        alive: Range<usize>,
    }

    impl<T, const N: usize> IntoIter<T, N> {
        #[inline]
        pub unsafe fn new_unchecked(array: [MaybeUninit<T>; N], alive: Range<usize>) -> Self {
            Self { data: array, alive }
        }

        #[inline]
        pub fn as_mut_slice(&mut self) -> &mut [T] {
            unsafe {
                let len = self.alive.end - self.alive.start;
                let ptr = self.data.as_mut_ptr().add(self.alive.start) as *mut T;
                &mut *crate::ptr::slice_from_raw_parts_mut(ptr, len)
            }
        }
    }

    impl<T, const N: usize> Default for IntoIter<T, N> {
        fn default() -> Self {
            Self { data: [const { MaybeUninit::uninit() }; N], alive: 0..0 }
        }
    }

    impl<T: Clone, const N: usize> Clone for IntoIter<T, N> {
        fn clone(&self) -> Self {
            let mut data = [const { MaybeUninit::uninit() }; N];
            let mut i = self.alive.start;
            while i < self.alive.end {
                unsafe {
                    data[i].write(self.data[i].assume_init_ref().clone());
                }
                i += 1;
            }
            Self { data, alive: self.alive.start..self.alive.end }
        }
    }

    impl<T, const N: usize> Drop for IntoIter<T, N> {
        fn drop(&mut self) {
            let mut i = self.alive.start;
            while i < self.alive.end {
                unsafe {
                    ptr::drop_in_place(self.data[i].as_mut_ptr());
                }
                i += 1;
            }
        }
    }

    pub(crate) fn iter_next_chunk<T, const N: usize>(
        iter: &mut impl crate::iter::Iterator<Item = T>,
    ) -> Result<[T; N], IntoIter<T, N>> {
        iter_next_chunk_inner(iter)
    }

    pub(crate) fn iter_next_chunk_inner<I: crate::iter::Iterator<Item = T>, T, const N: usize>(
        iter: &mut I,
    ) -> Result<[T; N], IntoIter<T, N>> {
        let mut array = [const { MaybeUninit::uninit() }; N];
        let mut i = 0;
        loop {
            if !(i < N) {
                break;
            }
            let opt = iter.next();
            match opt {
                Some(x) => {
                    unsafe { array.get_unchecked_mut(i) }.write(x);
                    i += 1;
                }
                None => break,
            }
        }
        if i < N {
            let it = unsafe { IntoIter::new_unchecked(array, 0..i) };
            return Err(it);
        }
        let res_arr = unsafe { MaybeUninit::array_assume_init(array) };
        Ok(res_arr)
    }
}

pub mod iter {
    use crate::array;
    use crate::num::NonZero;
    use crate::ops::{ControlFlow, NeverShortCircuit, Range, Try};

    macro_rules! impl_fold_via_try_fold {
        (fold -> try_fold) => {
            impl_fold_via_try_fold! { @internal fold -> try_fold }
        };
        (rfold -> try_rfold) => {
            impl_fold_via_try_fold! { @internal rfold -> try_rfold }
        };
        (spec_fold -> spec_try_fold) => {
            impl_fold_via_try_fold! { @internal spec_fold -> spec_try_fold }
        };
        (spec_rfold -> spec_try_rfold) => {
            impl_fold_via_try_fold! { @internal spec_rfold -> spec_try_rfold }
        };
        (@internal $fold:ident -> $try_fold:ident) => {
            #[inline]
            fn $fold<AAA, FFF>(mut self, init: AAA, fold: FFF) -> AAA
            where
                FFF: FnMut(AAA, Self::Item) -> AAA,
            {
                use crate::ops::NeverShortCircuit;

                self.$try_fold(init, NeverShortCircuit::wrap_mut_2(fold)).0
            }
        };
    }

    pub trait Iterator {
        type Item;

        fn next(&mut self) -> Option<Self::Item>;

        fn size_hint(&self) -> (usize, Option<usize>);

        fn count(self) -> usize
        where
            Self: Sized,
        {
            self.fold(0, |count, _| count + 1)
        }

        fn last(self) -> Option<Self::Item>
        where
            Self: Sized,
        {
            self.fold(None, |_, x| Some(x))
        }

        fn advance_by(&mut self, n: usize) -> Result<(), NonZero<usize>> {
            for i in 0..n {
                if let Some(v) = self.next() {
                    std::mem::drop(v);
                } else {
                    return Err(unsafe { NonZero::new_unchecked(n - i) });
                }
            }
            Ok(())
        }

        fn nth(&mut self, n: usize) -> Option<Self::Item> {
            self.advance_by(n).ok()?;
            self.next()
        }

        fn by_ref<'a>(&'a mut self) -> &'a mut Self
        where
            Self: Sized,
        {
            self
        }

        fn map<B, F>(self, f: F) -> adapters::map::Map<Self, F>
        where
            Self: Sized,
            F: FnMut(Self::Item) -> B,
        {
            adapters::map::Map::new(self, f)
        }

        fn take(self, n: usize) -> adapters::take::Take<Self>
        where
            Self: Sized,
        {
            adapters::take::Take::new(self, n)
        }

        fn copied<'a, T: 'a>(self) -> adapters::copied::Copied<Self>
        where
            Self: Sized + Iterator<Item = &'a T>,
            T: Copy,
        {
            adapters::copied::Copied::new(self)
        }

        fn rev(self) -> Rev<Self>
        where
            Self: Sized + DoubleEndedIterator,
        {
            Rev { iter: self }
        }

        fn next_chunk<const N: usize>(
            &mut self,
        ) -> Result<[Self::Item; N], array::IntoIter<Self::Item, N>>
        where
            Self: Sized,
        {
            array::iter_next_chunk_inner(self)
        }

        fn try_fold<B, F, R>(&mut self, init: B, mut f: F) -> R
        where
            Self: Sized,
            F: FnMut(B, Self::Item) -> R,
            R: Try<Output = B>,
        {
            let mut accum = init;
            while let Some(x) = self.next() {
                accum = f(accum, x)?;
            }
            try { accum }
        }

        fn try_for_each<F, R>(&mut self, mut f: F) -> R
        where
            Self: Sized,
            F: FnMut(Self::Item) -> R,
            R: Try<Output = ()>,
        {
            let mut adapter = StdIterAdapter(self as *mut Self);
            let r = try_for_each_adapter::<StdIterAdapter<Self>, Self, F, R>(&mut adapter, f);
            r
        }

        fn fold<B, F>(mut self, init: B, mut f: F) -> B
        where
            Self: Sized,
            F: FnMut(B, Self::Item) -> B,
        {
            let mut accum = init;
            while let Some(x) = self.next() {
                accum = f(accum, x);
            }
            accum
        }

        fn for_each<F>(self, mut f: F)
        where
            Self: Sized,
            F: FnMut(Self::Item),
        {
            self.fold((), move |(), x| f(x))
        }

        fn find<P>(&mut self, mut predicate: P) -> Option<Self::Item>
        where
            Self: Sized,
            P: FnMut(&Self::Item) -> bool,
        {
            while let Some(x) = self.next() {
                if predicate(&x) {
                    return Some(x);
                }
            }
            None
        }

        fn find_map<B, F>(&mut self, mut f: F) -> Option<B>
        where
            Self: Sized,
            F: FnMut(Self::Item) -> Option<B>,
        {
            while let Some(x) = self.next() {
                if let Some(y) = f(x) {
                    return Some(y);
                }
            }
            None
        }

        fn sum(self) -> usize
        where
            Self: Sized + Iterator<Item = usize>,
        {
            self.fold(0, |a, b| a + b)
        }

        unsafe fn __iterator_get_unchecked(&mut self, _idx: usize) -> Self::Item
        where
            Self: TrustedRandomAccessNoCoerce,
        {
            unreachable!("Always specialized");
        }
    }

    impl<I: Iterator + ?Sized> Iterator for &mut I {
        type Item = I::Item;
        fn next(&mut self) -> Option<I::Item> {
            (**self).next()
        }
        fn size_hint(&self) -> (usize, Option<usize>) {
            (**self).size_hint()
        }
    }

    pub trait DoubleEndedIterator: Iterator {
        fn next_back(&mut self) -> Option<Self::Item>;

        fn advance_back_by(&mut self, n: usize) -> Result<(), NonZero<usize>> {
            for i in 0..n {
                if self.next_back().is_none() {
                    return Err(unsafe { NonZero::new_unchecked(n - i) });
                }
            }
            Ok(())
        }

        fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
            self.advance_back_by(n).ok()?;
            self.next_back()
        }

        fn try_rfold<B, F, R>(&mut self, init: B, mut f: F) -> R
        where
            Self: Sized,
            F: FnMut(B, Self::Item) -> R,
            R: Try<Output = B>,
        {
            let mut accum = init;
            while let Some(x) = self.next_back() {
                accum = f(accum, x)?;
            }
            try { accum }
        }

        fn rfold<B, F>(mut self, init: B, mut f: F) -> B
        where
            Self: Sized,
            F: FnMut(B, Self::Item) -> B,
        {
            let mut accum = init;
            while let Some(x) = self.next_back() {
                accum = f(accum, x);
            }
            accum
        }

        fn rfind<P>(&mut self, mut predicate: P) -> Option<Self::Item>
        where
            Self: Sized,
            P: FnMut(&Self::Item) -> bool,
        {
            while let Some(x) = self.next_back() {
                if predicate(&x) {
                    return Some(x);
                }
            }
            None
        }

        fn next_chunk_back<const N: usize>(
            &mut self,
        ) -> Result<[Self::Item; N], array::IntoIter<Self::Item, N>>
        where
            Self: Sized,
        {
            let mut res = array::iter_next_chunk(&mut self.by_ref().rev())?;
            res.reverse();
            Ok(res)
        }
    }

    impl<I: DoubleEndedIterator + ?Sized> DoubleEndedIterator for &mut I {
        fn next_back(&mut self) -> Option<I::Item> {
            (**self).next_back()
        }
    }

    pub trait ExactSizeIterator: Iterator + Sized {
        fn len(&self) -> usize {
            let sh = self.size_hint();
            let (lower, upper) = sh;
            match upper {
                Some(u) => {
                    if u == lower {
                        lower
                    } else {
                        panic!("ExactSizeIterator::len mismatch")
                    }
                }
                None => panic!("ExactSizeIterator::len mismatch"),
            }
        }

        fn is_empty(&self) -> bool {
            self.len() == 0
        }
    }

    impl<I: ExactSizeIterator> ExactSizeIterator for &mut I {
        fn len(&self) -> usize {
            (**self).len()
        }
    }

    pub trait FusedIterator: Iterator {}

    pub trait IntoIterator {
        type Item;
        type IntoIter: Iterator<Item = Self::Item>;
        fn into_iter(self) -> Self::IntoIter;
    }

    impl<I: Iterator> IntoIterator for I {
        type Item = I::Item;
        type IntoIter = I;
        fn into_iter(self) -> I {
            self
        }
    }

    #[rustc_specialization_trait]
    #[unstable(feature = "trusted_len", issue = "37572")]
    pub unsafe trait TrustedLen: Iterator {}

    #[rustc_specialization_trait]
    #[unstable(issue = "none", feature = "trusted_fused")]
    pub unsafe trait TrustedFused {}

    #[unstable(issue = "none", feature = "inplace_iteration")]
    pub unsafe trait SourceIter {
        type Source;
        unsafe fn as_inner(&mut self) -> &mut Self::Source;
    }

    #[unstable(issue = "none", feature = "inplace_iteration")]
    pub unsafe trait InPlaceIterable {
        const EXPAND_BY: Option<NonZero<usize>>;
        const MERGE_BY: Option<NonZero<usize>>;
    }

    pub(crate) struct StdIterAdapter<I>(*mut I);

    impl<I: Iterator> std::iter::Iterator for StdIterAdapter<I> {
        type Item = I::Item;

        #[inline]
        fn next(&mut self) -> Option<Self::Item> {
            unsafe { (&mut *self.0).next() }
        }
    }

    #[inline]
    fn try_for_each_adapter<A, I, F, R>(adapter: &mut A, f: F) -> R
    where
        I: Iterator,
        A: std::iter::Iterator<Item = I::Item>,
        F: FnMut(I::Item) -> R,
        R: Try<Output = ()>,
    {
        std::iter::Iterator::try_for_each(adapter, f)
    }

    pub struct Rev<T> {
        iter: T,
    }

    impl<I: DoubleEndedIterator> Iterator for Rev<I> {
        type Item = I::Item;
        fn next(&mut self) -> Option<I::Item> {
            self.iter.next_back()
        }
        fn size_hint(&self) -> (usize, Option<usize>) {
            self.iter.size_hint()
        }
    }

    impl<I: DoubleEndedIterator> DoubleEndedIterator for Rev<I> {
        fn next_back(&mut self) -> Option<I::Item> {
            self.iter.next()
        }
    }

    impl<I: DoubleEndedIterator + ExactSizeIterator> ExactSizeIterator for Rev<I> {
        fn len(&self) -> usize {
            self.iter.len()
        }
    }

    pub struct FromFn<F>(F);

    pub fn from_fn<T, F: FnMut() -> Option<T>>(f: F) -> FromFn<F> {
        FromFn(f)
    }

    impl<T, F: FnMut() -> Option<T>> Iterator for FromFn<F> {
        type Item = T;
        fn next(&mut self) -> Option<T> {
            (self.0)()
        }
        fn size_hint(&self) -> (usize, Option<usize>) {
            (0, None)
        }
    }

    pub struct Repeat<A>(A);

    impl<A: Clone> Iterator for Repeat<A> {
        type Item = A;
        fn next(&mut self) -> Option<A> {
            Some(self.0.clone())
        }
        fn size_hint(&self) -> (usize, Option<usize>) {
            (usize::MAX, None)
        }
    }

    pub struct RepeatWith<F>(F);

    impl<A, F: FnMut() -> A> Iterator for RepeatWith<F> {
        type Item = A;
        fn next(&mut self) -> Option<A> {
            Some((self.0)())
        }
        fn size_hint(&self) -> (usize, Option<usize>) {
            (usize::MAX, None)
        }
    }

    impl<'a, T> Iterator for crate::slice::Iter<'a, T> {
        type Item = &'a T;
        fn next(&mut self) -> Option<&'a T> {
            std::iter::Iterator::next(self)
        }
        fn size_hint(&self) -> (usize, Option<usize>) {
            std::iter::Iterator::size_hint(self)
        }
        fn advance_by(&mut self, n: usize) -> Result<(), NonZero<usize>> {
            std::iter::Iterator::advance_by(self, n)
        }
    }

    impl<'a, T> DoubleEndedIterator for crate::slice::Iter<'a, T> {
        fn next_back(&mut self) -> Option<&'a T> {
            std::iter::DoubleEndedIterator::next_back(self)
        }
    }

    impl<'a, T> ExactSizeIterator for crate::slice::Iter<'a, T> {
        fn len(&self) -> usize {
            std::iter::ExactSizeIterator::len(self)
        }
    }

    unsafe impl<'a, T> TrustedLen for crate::slice::Iter<'a, T> {}

    macro_rules! impl_range_iter {
        ($($t:ty)*) => ($(
            impl Iterator for Range<$t> {
                type Item = $t;
                fn next(&mut self) -> Option<$t> {
                    if self.start < self.end {
                        let v = self.start;
                        self.start += 1;
                        Some(v)
                    } else {
                        None
                    }
                }
                fn size_hint(&self) -> (usize, Option<usize>) {
                    let len = self.end.saturating_sub(self.start) as usize;
                    (len, Some(len))
                }
            }
            impl DoubleEndedIterator for Range<$t> {
                fn next_back(&mut self) -> Option<$t> {
                    if self.start < self.end {
                        self.end -= 1;
                        Some(self.end)
                    } else {
                        None
                    }
                }
            }
            impl ExactSizeIterator for Range<$t> {
                fn len(&self) -> usize {
                    self.end.saturating_sub(self.start) as usize
                }
            }
            impl Iterator for crate::range::RangeIter<$t> {
                type Item = $t;
                fn next(&mut self) -> Option<$t> {
                    self.0.next()
                }
                fn size_hint(&self) -> (usize, Option<usize>) {
                    self.0.size_hint()
                }
            }
            impl DoubleEndedIterator for crate::range::RangeIter<$t> {
                fn next_back(&mut self) -> Option<$t> {
                    self.0.next_back()
                }
            }
            impl ExactSizeIterator for crate::range::RangeIter<$t> {
                fn len(&self) -> usize {
                    self.0.len()
                }
            }
        )*)
    }

    impl_range_iter!(u8 u16 u32 u64 usize);

    pub mod adapters {
        pub mod array_chunks;
        pub mod cloned;
        pub mod copied;
        pub mod enumerate;
        pub mod filter;
        pub mod filter_map;
        pub mod fuse;
        pub mod map;
        pub mod map_windows;
        pub mod skip;
        pub mod step_by;
        pub mod take;
        pub mod zip;

        pub use super::SourceIter;
        pub use zip::{TrustedRandomAccess, TrustedRandomAccessNoCoerce};
    }

    pub use adapters::{TrustedRandomAccess, TrustedRandomAccessNoCoerce};
}
