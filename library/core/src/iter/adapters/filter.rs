use core::array;
use core::mem::MaybeUninit;
use core::ops::ControlFlow;

use crate::fmt;
use crate::iter::adapters::SourceIter;
use crate::iter::{FusedIterator, InPlaceIterable, TrustedFused, TrustedLen};
#[cfg(kani)]
use crate::kani;
use crate::num::NonZero;
use crate::ops::Try;

/// An iterator that filters the elements of `iter` with `predicate`.
///
/// This `struct` is created by the [`filter`] method on [`Iterator`]. See its
/// documentation for more.
///
/// [`filter`]: Iterator::filter
/// [`Iterator`]: trait.Iterator.html
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[stable(feature = "rust1", since = "1.0.0")]
#[derive(Clone)]
pub struct Filter<I, P> {
    // Used for `SplitWhitespace` and `SplitAsciiWhitespace` `as_str` methods
    pub(crate) iter: I,
    predicate: P,
}
impl<I, P> Filter<I, P> {
    pub(in crate::iter) const fn new(iter: I, predicate: P) -> Filter<I, P> {
        Filter { iter, predicate }
    }
}

impl<I, P> Filter<I, P>
where
    I: Iterator,
    P: FnMut(&I::Item) -> bool,
{
    #[inline]
    fn next_chunk_dropless<const N: usize>(
        &mut self,
    ) -> Result<[I::Item; N], array::IntoIter<I::Item, N>> {
        let mut array: [MaybeUninit<I::Item>; N] = [const { MaybeUninit::uninit() }; N];
        let mut initialized = 0;

        #[cfg(kani)]
        let _kani_chunk_guard = crate::iter::adapters::verify_common::register_chunk_ghost::<
            I::Item,
            N,
        >(&raw mut initialized, array.as_mut_ptr());

        let result = self.iter.try_for_each(|element| {
            let idx = initialized;
            // branchless index update combined with unconditionally copying the value even when
            // it is filtered reduces branching and dependencies in the loop.
            initialized = idx + (self.predicate)(&element) as usize;
            // SAFETY: Loop conditions ensure the index is in bounds.
            unsafe { array.get_unchecked_mut(idx) }.write(element);

            if initialized < N { ControlFlow::Continue(()) } else { ControlFlow::Break(()) }
        });

        match result {
            ControlFlow::Break(()) => {
                // SAFETY: The loop above is only explicitly broken when the array has been fully initialized
                Ok(unsafe { MaybeUninit::array_assume_init(array) })
            }
            ControlFlow::Continue(()) => {
                // SAFETY: The range is in bounds since the loop breaks when reaching N elements.
                Err(unsafe { array::IntoIter::new_unchecked(array, 0..initialized) })
            }
        }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<I: fmt::Debug, P> fmt::Debug for Filter<I, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Filter").field("iter", &self.iter).finish()
    }
}

fn filter_fold<T, Acc>(
    mut predicate: impl FnMut(&T) -> bool,
    mut fold: impl FnMut(Acc, T) -> Acc,
) -> impl FnMut(Acc, T) -> Acc {
    move |acc, item| if predicate(&item) { fold(acc, item) } else { acc }
}

fn filter_try_fold<'a, T, Acc, R: Try<Output = Acc>>(
    predicate: &'a mut impl FnMut(&T) -> bool,
    mut fold: impl FnMut(Acc, T) -> R + 'a,
) -> impl FnMut(Acc, T) -> R + 'a {
    move |acc, item| if predicate(&item) { fold(acc, item) } else { try { acc } }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<I: Iterator, P> Iterator for Filter<I, P>
where
    P: FnMut(&I::Item) -> bool,
{
    type Item = I::Item;

    #[inline]
    fn next(&mut self) -> Option<I::Item> {
        self.iter.find(&mut self.predicate)
    }

    #[inline]
    fn next_chunk<const N: usize>(
        &mut self,
    ) -> Result<[Self::Item; N], array::IntoIter<Self::Item, N>> {
        // avoid codegen for the dead branch
        let fun = const {
            if crate::mem::needs_drop::<I::Item>() {
                array::iter_next_chunk::<I::Item, N>
            } else {
                Self::next_chunk_dropless::<N>
            }
        };

        fun(self)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let (_, upper) = self.iter.size_hint();
        (0, upper) // can't know a lower bound, due to the predicate
    }

    // this special case allows the compiler to make `.filter(_).count()`
    // branchless. Barring perfect branch prediction (which is unattainable in
    // the general case), this will be much faster in >90% of cases (containing
    // virtually all real workloads) and only a tiny bit slower in the rest.
    //
    // Having this specialization thus allows us to write `.filter(p).count()`
    // where we would otherwise write `.map(|x| p(x) as usize).sum()`, which is
    // less readable and also less backwards-compatible to Rust before 1.10.
    //
    // Using the branchless version will also simplify the LLVM byte code, thus
    // leaving more budget for LLVM optimizations.
    #[inline]
    fn count(self) -> usize {
        #[inline]
        fn to_usize<T>(mut predicate: impl FnMut(&T) -> bool) -> impl FnMut(T) -> usize {
            move |x| predicate(&x) as usize
        }

        let before = self.iter.size_hint().1.unwrap_or(usize::MAX);
        let total = self.iter.map(to_usize(self.predicate)).sum();
        // SAFETY: `total` and `before` came from the same iterator of type `I`
        unsafe {
            <I as SpecAssumeCount>::assume_count_le_upper_bound(total, before);
        }
        total
    }

    #[inline]
    fn try_fold<Acc, Fold, R>(&mut self, init: Acc, fold: Fold) -> R
    where
        Self: Sized,
        Fold: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        self.iter.try_fold(init, filter_try_fold(&mut self.predicate, fold))
    }

    #[inline]
    fn fold<Acc, Fold>(self, init: Acc, fold: Fold) -> Acc
    where
        Fold: FnMut(Acc, Self::Item) -> Acc,
    {
        self.iter.fold(init, filter_fold(self.predicate, fold))
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<I: DoubleEndedIterator, P> DoubleEndedIterator for Filter<I, P>
where
    P: FnMut(&I::Item) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<I::Item> {
        self.iter.rfind(&mut self.predicate)
    }

    #[inline]
    fn try_rfold<Acc, Fold, R>(&mut self, init: Acc, fold: Fold) -> R
    where
        Self: Sized,
        Fold: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        self.iter.try_rfold(init, filter_try_fold(&mut self.predicate, fold))
    }

    #[inline]
    fn rfold<Acc, Fold>(self, init: Acc, fold: Fold) -> Acc
    where
        Fold: FnMut(Acc, Self::Item) -> Acc,
    {
        self.iter.rfold(init, filter_fold(self.predicate, fold))
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl<I: FusedIterator, P> FusedIterator for Filter<I, P> where P: FnMut(&I::Item) -> bool {}

#[unstable(issue = "none", feature = "trusted_fused")]
unsafe impl<I: TrustedFused, F> TrustedFused for Filter<I, F> {}

#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<P, I> SourceIter for Filter<I, P>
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
unsafe impl<I: InPlaceIterable, P> InPlaceIterable for Filter<I, P> {
    const EXPAND_BY: Option<NonZero<usize>> = I::EXPAND_BY;
    const MERGE_BY: Option<NonZero<usize>> = I::MERGE_BY;
}

trait SpecAssumeCount {
    /// # Safety
    ///
    /// `count` must be an number of items actually read from the iterator.
    ///
    /// `upper` must either:
    /// - have come from `size_hint().1` on the iterator, or
    /// - be `usize::MAX` which will vacuously do nothing.
    unsafe fn assume_count_le_upper_bound(count: usize, upper: usize);
}

impl<I: Iterator> SpecAssumeCount for I {
    #[inline]
    #[rustc_inherit_overflow_checks]
    default unsafe fn assume_count_le_upper_bound(count: usize, upper: usize) {
        // In the default we can't trust the `upper` for soundness
        // because it came from an untrusted `size_hint`.

        // In debug mode we might as well check that the size_hint wasn't too small
        let _ = upper - count;
    }
}

impl<I: TrustedLen> SpecAssumeCount for I {
    #[inline]
    unsafe fn assume_count_le_upper_bound(count: usize, upper: usize) {
        // SAFETY: The `upper` is trusted because it came from a `TrustedLen` iterator.
        unsafe { crate::hint::assert_unchecked(count <= upper) }
    }
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    //! Unbounded Kani verification harnesses for `Filter::next_chunk_dropless`.
    //!
    //! # Upstream soundness note (`rust-lang/rust#153803`)
    //!
    //! Shipping `Filter::next_chunk_dropless` has two open upstream soundness bugs
    //! (tracked in `rust-lang/rust#153803`, fix PR `rust-lang/rust#153813` unmerged):
    //! 1. Calling `next_chunk_dropless::<0>()` on a non-empty iterator performs an
    //!    out-of-bounds write at `array.get_unchecked_mut(0)` on `[MaybeUninit<T>; 0]`.
    //! 2. An adversarial `Iterator::try_for_each` that ignores `ControlFlow::Break(())`
    //!    causes `initialized` to grow past `N`, overrunning `array`.
    //!
    //! Because `next_chunk_dropless` is only dispatched when `!needs_drop::<T>()`
    //! (`Filter::next_chunk`, line 115), the generic harness below is instantiated across
    //! all `!needs_drop` Option A shapes (ZST, small `Copy`, over-aligned, >1 KiB) and
    //! const chunk sizes `N ∈ {1, 2, 3, 4, 8, 17}` (with `N == 0` excluded due to `#153803`)
    //! for compliant `try_for_each` iterators over slices of arbitrary unbounded length.

    use super::*;
    use crate::iter::adapters::verify_common::{
        AlignedWord, AlignedZst, LargeBytes, Padded, SymbolicSlice, UnboundedChunkGenIter,
        UnboundedChunkSliceIter, ValidFill,
    };

    fn verify_filter_next_chunk_dropless_gen_n1<T: ValidFill + Copy>() {
        let len: usize = kani::any();
        let tag: u8 = kani::any();
        kani::cover(len == 0, "empty iterator");
        kani::cover(len > 100, "unbounded iterator > 100");
        let iter = UnboundedChunkGenIter::<T, 1>::new_eq(len, tag);
        let mut filter = Filter::new(iter, |_: &T| kani::any());
        let res = filter.next_chunk_dropless::<1>();
        match res {
            Ok(chunk) => {
                kani::cover(true, "Ok 1-element chunk");
                if size_of::<T>() > 0 {
                    let b = unsafe { *(&raw const chunk[0] as *const u8) };
                    kani::assert(b == tag, "written chunk[0] matches yielded tag byte");
                }
            }
            Err(rem) => {
                kani::cover(true, "Err empty remainder");
                kani::assert(rem.len() == 0, "N=1 remainder must be empty");
                drop(rem);
            }
        }
    }

    fn verify_filter_next_chunk_dropless_n1<T: ValidFill + Copy>() {
        let backing = SymbolicSlice::<T>::any();
        let len = backing.len();
        let tag = backing.fill_byte();
        kani::cover(len == 0, "empty slice");
        kani::cover(len > 100, "unbounded slice > 100");
        let iter = UnboundedChunkSliceIter::<T, T, 1>::new_eq(backing.as_slice(), tag);
        let mut filter = Filter::new(iter, |_: &T| kani::any());
        let res = filter.next_chunk_dropless::<1>();
        match res {
            Ok(chunk) => {
                kani::cover(true, "Ok 1-element chunk");
                if size_of::<T>() > 0 {
                    let b = unsafe { *(&raw const chunk[0] as *const u8) };
                    kani::assert(b == tag, "written chunk[0] matches yielded tag byte");
                }
            }
            Err(rem) => {
                kani::cover(true, "Err empty remainder");
                kani::assert(rem.len() == 0, "N=1 remainder must be empty");
                drop(rem);
            }
        }
    }

    fn verify_filter_next_chunk_dropless<T: ValidFill + Copy, const N: usize>() {
        let backing = SymbolicSlice::<T>::any();
        let len = backing.len();
        let tag = backing.fill_byte();
        kani::cover(len == 0, "empty slice");
        kani::cover(len > 100, "unbounded slice > 100");
        let iter = UnboundedChunkSliceIter::<T, T, N>::new_eq(backing.as_slice(), tag);
        let mut filter = Filter::new(iter, |_: &T| kani::any());
        let res = filter.next_chunk_dropless::<N>();
        match res {
            Ok(chunk) => {
                kani::cover(true, "Ok full chunk produced");
                if size_of::<T>() > 0 {
                    let b0 = unsafe { *(&raw const chunk[0] as *const u8) };
                    let blast = unsafe { *(&raw const chunk[N - 1] as *const u8) };
                    kani::assert(b0 == tag && blast == tag, "written chunk matches yielded tag");
                }
            }
            Err(mut rem) => {
                kani::cover(rem.len() == 0, "Err empty remainder");
                kani::cover(rem.len() > 0 && rem.len() < N, "Err partial remainder");
                kani::assert(rem.len() < N, "remainder length strictly < N");
                if let Some(v) = rem.next() {
                    if size_of::<T>() > 0 {
                        let b = unsafe { *(&raw const v as *const u8) };
                        kani::assert(b == tag, "remainder item matches yielded tag");
                    }
                }
                drop(rem);
            }
        }
    }

    macro_rules! instantiate_filter_next_chunk_dropless_n1 {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            fn $name() {
                verify_filter_next_chunk_dropless_n1::<$ty>();
            }
        };
    }

    macro_rules! instantiate_filter_next_chunk_dropless {
        ($name:ident, $ty:ty, $n:expr) => {
            #[kani::proof]
            fn $name() {
                verify_filter_next_chunk_dropless::<$ty, $n>();
            }
        };
    }

    instantiate_filter_next_chunk_dropless!(check_filter_next_chunk_dropless_unit_n4, (), 4);
    instantiate_filter_next_chunk_dropless!(
        check_filter_next_chunk_dropless_aligned_zst_n4,
        AlignedZst,
        4
    );
    instantiate_filter_next_chunk_dropless_n1!(check_filter_next_chunk_dropless_u8_n1, u8);
    instantiate_filter_next_chunk_dropless!(check_filter_next_chunk_dropless_u8_n2, u8, 2);
    instantiate_filter_next_chunk_dropless!(check_filter_next_chunk_dropless_u8_n4, u8, 4);
    instantiate_filter_next_chunk_dropless!(check_filter_next_chunk_dropless_u8_n8, u8, 8);
    instantiate_filter_next_chunk_dropless!(check_filter_next_chunk_dropless_u8_n17, u8, 17);
    instantiate_filter_next_chunk_dropless!(check_filter_next_chunk_dropless_bool_n4, bool, 4);
    instantiate_filter_next_chunk_dropless!(
        check_filter_next_chunk_dropless_nonzero_n4,
        NonZero<u8>,
        4
    );
    instantiate_filter_next_chunk_dropless!(check_filter_next_chunk_dropless_arr3_n3, [u8; 3], 3);
    instantiate_filter_next_chunk_dropless!(check_filter_next_chunk_dropless_padded_n4, Padded, 4);
    instantiate_filter_next_chunk_dropless!(
        check_filter_next_chunk_dropless_aligned_word_n2,
        AlignedWord,
        2
    );
    // Uses synthetic `UnboundedChunkGenIter` for 2 KiB `LargeBytes` so unbounded
    // chunk-assembly safety is checked without allocating a symbolic multi-KiB slice.
    #[kani::proof]
    fn check_filter_next_chunk_dropless_large_bytes_n1() {
        verify_filter_next_chunk_dropless_gen_n1::<LargeBytes>();
    }

    // Re-entrant nested `next_chunk_dropless` inside predicate:
    // proves `ChunkGhostGuard` save/restore preserves outer ghost registration across nested calls.
    #[kani::proof]
    fn check_filter_next_chunk_dropless_reentrant_u8_n2() {
        let outer_buf = SymbolicSlice::<u8>::any();
        let inner_buf = SymbolicSlice::<u8>::any();
        let outer_tag = outer_buf.fill_byte();
        let inner_tag = inner_buf.fill_byte();
        kani::cover(outer_buf.len() > 10, "unbounded outer slice");
        let outer_iter =
            UnboundedChunkSliceIter::<u8, u8, 2>::new_eq(outer_buf.as_slice(), outer_tag);
        let mut outer = Filter::new(outer_iter, |_: &u8| {
            let inner_iter =
                UnboundedChunkSliceIter::<u8, u8, 2>::new_eq(inner_buf.as_slice(), inner_tag);
            let mut inner = Filter::new(inner_iter, |_: &u8| kani::any());
            let _ = inner.next_chunk_dropless::<2>();
            kani::any()
        });
        let res = outer.next_chunk_dropless::<2>();
        match res {
            Ok(chunk) => {
                kani::cover(true, "reentrant Ok chunk");
                kani::assert(chunk[0] == outer_tag && chunk[1] == outer_tag, "outer chunk written");
            }
            Err(rem) => {
                kani::cover(true, "reentrant Err remainder");
                kani::assert(rem.len() < 2, "reentrant remainder len < 2");
            }
        }
    }

    #[kani::proof]
    fn check_filter_next_chunk_dropless_distinct_u8_n4() {
        let backing = SymbolicSlice::any_distinct_u8();
        let sl = backing.as_slice();
        let forbidden: u8 = kani::any();
        kani::cover(sl.len() >= 4 && sl[0] != sl[1], "distinct adjacent bytes filtered");
        let iter = UnboundedChunkSliceIter::<u8, u8, 4>::new_ne(sl, forbidden);
        let mut filter = Filter::new(iter, |x: &u8| *x != forbidden && kani::any());
        match filter.next_chunk_dropless::<4>() {
            Ok(chunk) => {
                kani::cover(true, "distinct Ok chunk");
                kani::assert(
                    chunk[0] != forbidden && chunk[3] != forbidden,
                    "distinct written chunk excludes forbidden byte",
                );
            }
            Err(rem) => {
                kani::cover(true, "distinct Err remainder");
                kani::assert(rem.len() < 4, "distinct remainder len < 4");
            }
        }
    }

    // Direct, unstubbed, zero-`#[kani::unwind]` verification over real `core::slice::Iter`
    // on fixed-size arrays (`[u8; 5]`, `[NonZero<u8>; 4]`), executing unmodified
    // `slice::Iter -> Iterator::try_for_each -> Iterator::try_fold`.
    // (Unbounded verification over real `slice::Iter` directly is blocked because annotating
    // `Iterator::try_fold` triggers CBMC #9164 and kani#4893/#5147; the unbounded harnesses
    // above iterate arbitrary-length `&[T]` slices via `UnboundedChunkSliceIter` plus the
    // `#[cfg(kani)]` `register_chunk_ghost` call in `next_chunk_dropless`, while these
    // fixed-size harnesses tie `Filter::next_chunk_dropless` directly to `slice::Iter`'s
    // default `try_for_each`.)
    #[kani::proof]
    fn check_filter_next_chunk_dropless_real_slice_iter_u8_n4() {
        let arr: [u8; 5] = kani::any();
        let mut filter = Filter::new(arr.iter().copied(), |_: &u8| kani::any());
        match filter.next_chunk_dropless::<4>() {
            Ok(chunk) => {
                kani::cover(true, "real slice::Iter Ok chunk");
                let _ = chunk[0];
            }
            Err(rem) => {
                kani::cover(rem.len() == 0, "real slice::Iter Err empty");
                kani::cover(rem.len() > 0 && rem.len() < 4, "real slice::Iter Err partial");
                kani::assert(rem.len() < 4, "remainder len < 4");
            }
        }
    }

    #[kani::proof]
    fn check_filter_next_chunk_dropless_real_slice_iter_nonzero_n3() {
        let arr: [NonZero<u8>; 4] = [
            crate::iter::adapters::verify_common::any_nonzero_u8(),
            crate::iter::adapters::verify_common::any_nonzero_u8(),
            crate::iter::adapters::verify_common::any_nonzero_u8(),
            crate::iter::adapters::verify_common::any_nonzero_u8(),
        ];
        let mut filter = Filter::new(arr.iter().copied(), |_: &NonZero<u8>| kani::any());
        match filter.next_chunk_dropless::<3>() {
            Ok(chunk) => {
                kani::cover(true, "real slice::Iter NonZero Ok");
                kani::assert(chunk[0].get() != 0 && chunk[2].get() != 0, "valid NonZero chunk");
            }
            Err(mut rem) => {
                kani::cover(rem.len() < 3, "real slice::Iter NonZero Err");
                if let Some(v) = rem.next() {
                    kani::assert(v.get() != 0, "valid NonZero remainder");
                }
            }
        }
    }
}
