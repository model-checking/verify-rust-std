#![feature(
    specialization,
    vf,
    no_core,
    rustc_attrs,
    lang_items,
    staged_api,
    prelude_import,
    stmt_expr_attributes,
    negative_impls,
    unboxed_closures,
    intrinsics
)]
#![no_core]
#![rustc_coherence_is_core]
#![allow(
    incomplete_features,
    ineffective_unstable_trait_impl,
    internal_features,
    unused_imports,
    dead_code,
    unused_variables,
    unused_unsafe
)]
#![unstable(feature = "vf", issue = "none")]

// Bind the shim as std so the checker can inline std::option::Option::map.
extern crate std;
#[prelude_import]
use crate::*;
pub(crate) use std::option::{Option, Option::*};
pub(crate) use std::*;
use std::{cmp, fmt, hint, intrinsics, marker, num, ptr, ub_checks};

mod core {
    pub mod mem {
        pub use std::intrinsics::{size_of, transmute};
        pub trait SizedTypeProperties: Sized {
            const IS_ZST: bool = size_of::<Self>() == 0;
        }
        impl<T> SizedTypeProperties for T {}
        pub fn replace<T>(p: &mut T, value: T) -> T { loop {} }
        pub fn take<T>(p: &mut T) -> T { loop {} }
    }
}
use core::mem;
mod iter {
    pub trait FusedIterator {}
    pub unsafe trait TrustedRandomAccess {}
    pub unsafe trait TrustedRandomAccessNoCoerce {
        const MAY_HAVE_SIDE_EFFECT: bool;
    }
    pub unsafe trait TrustedLen {}
}
mod array {
    pub struct IntoIter<T, const N: usize>(T);
    pub fn iter_next_chunk<T, const N: usize>(
        i: &mut impl Iterator<Item = T>,
    ) -> Result<[T; N], IntoIter<T, N>> {
        loop {}
    }
}

#[lang = "iterator"]
pub(crate) trait Iterator: Sized {
    type Item;
    #[lang = "next"]
    fn next(&mut self) -> Option<Self::Item>;
    fn size_hint(&self) -> (usize, Option<usize>);
    fn nth(&mut self, n: usize) -> Option<Self::Item> { loop {} }
    fn last(self) -> Option<Self::Item> { loop {} }
    fn count(self) -> usize { loop {} }
    fn advance_by(&mut self, n: usize) -> Result<(), num::NonZero<usize>> { loop {} }
    fn next_chunk<const N: usize>(
        &mut self,
    ) -> Result<[Self::Item; N], array::IntoIter<Self::Item, N>> {
        loop {}
    }
    fn fold<B, F: FnMut(B, Self::Item) -> B>(self, init: B, f: F) -> B { loop {} }
    fn for_each<F: FnMut(Self::Item)>(self, f: F) { loop {} }
    fn all<F: FnMut(Self::Item) -> bool>(&mut self, f: F) -> bool { loop {} }
    fn any<F: FnMut(Self::Item) -> bool>(&mut self, f: F) -> bool { loop {} }
    fn find<F: FnMut(&Self::Item) -> bool>(&mut self, f: F) -> Option<Self::Item> { loop {} }
    fn find_map<B, F: FnMut(Self::Item) -> Option<B>>(&mut self, f: F) -> Option<B> { loop {} }
    fn position<P: FnMut(Self::Item) -> bool>(&mut self, p: P) -> Option<usize> { loop {} }
    fn rposition<P: FnMut(Self::Item) -> bool>(&mut self, p: P) -> Option<usize>
    where
        Self: ExactSizeIterator + DoubleEndedIterator,
    {
        loop {}
    }
    fn is_sorted_by<F: FnMut(&Self::Item, &Self::Item) -> bool>(self, f: F) -> bool { loop {} }
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item { loop {} }
}
pub(crate) trait DoubleEndedIterator: Iterator {
    fn next_back(&mut self) -> Option<Self::Item>;
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> { loop {} }
    fn advance_back_by(&mut self, n: usize) -> Result<(), num::NonZero<usize>> { loop {} }
}
pub(crate) trait ExactSizeIterator: Iterator {
    fn len(&self) -> usize { self.size_hint().0 }
    fn is_empty(&self) -> bool { self.len() == 0 }
}
pub(crate) trait IntoIterator {
    type Item;
    type IntoIter: Iterator<Item = Self::Item>;
    #[lang = "into_iter"]
    fn into_iter(self) -> Self::IntoIter;
}
impl<T> [T] {
    fn iter(&self) -> slice::iter::Iter<'_, T> { loop {} }
    fn iter_mut(&mut self) -> slice::iter::IterMut<'_, T> { loop {} }
    fn windows(&self, n: usize) -> slice::iter::Windows<'_, T> { loop {} }
}
mod slice {
    pub use std::slice::{from_raw_parts, from_raw_parts_mut};
    pub mod iter;
}
impl<'a, T, const N: usize> IntoIterator for &'a mut [T; N] {
    type Item = &'a mut T;
    type IntoIter = slice::iter::IterMut<'a, T>;
    fn into_iter(self) -> Self::IntoIter { self.iter_mut() }
}
impl<'a, T, const N: usize> IntoIterator for &'a [T; N] {
    type Item = &'a T;
    type IntoIter = slice::iter::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter { self.iter() }
}
