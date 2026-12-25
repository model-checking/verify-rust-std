use crate::iter::adapters::SourceIter;
use crate::iter::{FusedIterator, InPlaceIterable, TrustedFused};
#[cfg(kani)]
use crate::kani;
use crate::mem::{ManuallyDrop, MaybeUninit};
use crate::num::NonZero;
use crate::ops::{ControlFlow, Try};
use crate::{array, fmt};

/// An iterator that uses `f` to both filter and map elements from `iter`.
///
/// This `struct` is created by the [`filter_map`] method on [`Iterator`]. See its
/// documentation for more.
///
/// [`filter_map`]: Iterator::filter_map
/// [`Iterator`]: trait.Iterator.html
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[stable(feature = "rust1", since = "1.0.0")]
#[derive(Clone)]
pub struct FilterMap<I, F> {
    iter: I,
    f: F,
}
impl<I, F> FilterMap<I, F> {
    pub(in crate::iter) const fn new(iter: I, f: F) -> FilterMap<I, F> {
        FilterMap { iter, f }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<I: fmt::Debug, F> fmt::Debug for FilterMap<I, F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FilterMap").field("iter", &self.iter).finish()
    }
}

fn filter_map_fold<T, B, Acc>(
    mut f: impl FnMut(T) -> Option<B>,
    mut fold: impl FnMut(Acc, B) -> Acc,
) -> impl FnMut(Acc, T) -> Acc {
    move |acc, item| match f(item) {
        Some(x) => fold(acc, x),
        None => acc,
    }
}

fn filter_map_try_fold<'a, T, B, Acc, R: Try<Output = Acc>>(
    f: &'a mut impl FnMut(T) -> Option<B>,
    mut fold: impl FnMut(Acc, B) -> R + 'a,
) -> impl FnMut(Acc, T) -> R + 'a {
    move |acc, item| match f(item) {
        Some(x) => fold(acc, x),
        None => try { acc },
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<B, I: Iterator, F> Iterator for FilterMap<I, F>
where
    F: FnMut(I::Item) -> Option<B>,
{
    type Item = B;

    #[inline]
    fn next(&mut self) -> Option<B> {
        self.iter.find_map(&mut self.f)
    }

    #[inline]
    fn next_chunk<const N: usize>(
        &mut self,
    ) -> Result<[Self::Item; N], array::IntoIter<Self::Item, N>> {
        let mut array: [MaybeUninit<Self::Item>; N] = [const { MaybeUninit::uninit() }; N];

        struct Guard<'a, T> {
            array: &'a mut [MaybeUninit<T>],
            initialized: usize,
        }

        impl<T> Drop for Guard<'_, T> {
            #[inline]
            fn drop(&mut self) {
                if const { crate::mem::needs_drop::<T>() } {
                    // SAFETY: self.initialized is always <= N, which also is the length of the array.
                    unsafe {
                        self.array.get_unchecked_mut(..self.initialized).assume_init_drop();
                    }
                }
            }
        }

        let mut guard = Guard { array: &mut array, initialized: 0 };

        #[cfg(kani)]
        let _kani_chunk_guard = crate::iter::adapters::verify_common::register_chunk_ghost::<
            Self::Item,
            N,
        >(&raw mut guard.initialized, guard.array.as_mut_ptr());

        let result = self.iter.try_for_each(|element| {
            let idx = guard.initialized;
            let val = (self.f)(element);
            guard.initialized = idx + val.is_some() as usize;

            // SAFETY: Loop conditions ensure the index is in bounds.

            unsafe {
                let opt_payload_at: *const MaybeUninit<B> =
                    (&raw const val).byte_add(core::mem::offset_of!(Option<B>, Some.0)).cast();
                let dst = guard.array.as_mut_ptr().add(idx);
                crate::ptr::copy_nonoverlapping(opt_payload_at, dst, 1);
                crate::mem::forget(val);
            };

            if guard.initialized < N { ControlFlow::Continue(()) } else { ControlFlow::Break(()) }
        });

        let guard = ManuallyDrop::new(guard);

        match result {
            ControlFlow::Break(()) => {
                // SAFETY: The loop above is only explicitly broken when the array has been fully initialized
                Ok(unsafe { MaybeUninit::array_assume_init(array) })
            }
            ControlFlow::Continue(()) => {
                let initialized = guard.initialized;
                // SAFETY: The range is in bounds since the loop breaks when reaching N elements.
                Err(unsafe { array::IntoIter::new_unchecked(array, 0..initialized) })
            }
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let (_, upper) = self.iter.size_hint();
        (0, upper) // can't know a lower bound, due to the predicate
    }

    #[inline]
    fn try_fold<Acc, Fold, R>(&mut self, init: Acc, fold: Fold) -> R
    where
        Self: Sized,
        Fold: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        self.iter.try_fold(init, filter_map_try_fold(&mut self.f, fold))
    }

    #[inline]
    fn fold<Acc, Fold>(self, init: Acc, fold: Fold) -> Acc
    where
        Fold: FnMut(Acc, Self::Item) -> Acc,
    {
        self.iter.fold(init, filter_map_fold(self.f, fold))
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<B, I: DoubleEndedIterator, F> DoubleEndedIterator for FilterMap<I, F>
where
    F: FnMut(I::Item) -> Option<B>,
{
    #[inline]
    fn next_back(&mut self) -> Option<B> {
        #[inline]
        fn find<T, B>(
            f: &mut impl FnMut(T) -> Option<B>,
        ) -> impl FnMut((), T) -> ControlFlow<B> + '_ {
            move |(), x| match f(x) {
                Some(x) => ControlFlow::Break(x),
                None => ControlFlow::Continue(()),
            }
        }

        self.iter.try_rfold((), find(&mut self.f)).break_value()
    }

    #[inline]
    fn try_rfold<Acc, Fold, R>(&mut self, init: Acc, fold: Fold) -> R
    where
        Self: Sized,
        Fold: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        self.iter.try_rfold(init, filter_map_try_fold(&mut self.f, fold))
    }

    #[inline]
    fn rfold<Acc, Fold>(self, init: Acc, fold: Fold) -> Acc
    where
        Fold: FnMut(Acc, Self::Item) -> Acc,
    {
        self.iter.rfold(init, filter_map_fold(self.f, fold))
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl<B, I: FusedIterator, F> FusedIterator for FilterMap<I, F> where F: FnMut(I::Item) -> Option<B> {}

#[unstable(issue = "none", feature = "trusted_fused")]
unsafe impl<I: TrustedFused, F> TrustedFused for FilterMap<I, F> {}

#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<I, F> SourceIter for FilterMap<I, F>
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
unsafe impl<I: InPlaceIterable, F> InPlaceIterable for FilterMap<I, F> {
    const EXPAND_BY: Option<NonZero<usize>> = I::EXPAND_BY;
    const MERGE_BY: Option<NonZero<usize>> = I::MERGE_BY;
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    //! Unbounded Kani verification harnesses for `FilterMap::next_chunk`.
    //!
    //! # Upstream soundness note (`rust-lang/rust#153803`)
    //!
    //! Shipping `FilterMap::next_chunk` has the same two open upstream soundness bugs
    //! as `Filter::next_chunk_dropless` (`rust-lang/rust#153803`, fix PR `rust-lang/rust#153813`):
    //! 1. `N == 0` overruns `[MaybeUninit<B>; 0]` on the first element.
    //! 2. An adversarial `Iterator::try_for_each` ignoring `ControlFlow::Break(())`
    //!    overruns `array`.
    //!
    //! The generic harness below is instantiated across the full Option A type coverage set
    //! (ZST, small `Copy`, over-aligned, >1 KiB, and `Drop` with/without `Option<B>` niche)
    //! and const chunk sizes `N ∈ {1, 2, 3, 4, 8, 17}` (with `N == 0` excluded due to `#153803`)
    //! for compliant `try_for_each` iterators over slices of arbitrary unbounded length.
    //!
    //! # Unwind-path and `drop_glue::<[T]>` limitations
    //!
    //! 1. Kani compiles with `-C panic=abort` and does not model stack unwinding. Because normal
    //!    returns wrap `guard` in `ManuallyDrop::new(guard)` (line 118), `Guard::drop` (line 86)
    //!    executes only on stack unwinding if `self.f` or `self.iter` panics mid-loop; therefore
    //!    `Guard::drop` is **not reached and not proven** by Kani.
    //! 2. In non-panicking `needs_drop` harnesses, `Err(rem)` has a symbolic remainder length
    //!    `0..N`; CBMC symex cannot statically bound compiler-generated `ptr::drop_glue::<[T]>`
    //!    without `--unwind`, so non-panicking `needs_drop` harnesses explicitly drain and drop
    //!    every initialized item via `rem.next()` and forget the empty `rem`. The actual
    //!    `array::IntoIter::drop` `needs_drop` branch (`library/core/src/array/iter.rs:349`) is
    //!    directly executed (without `mem::forget`) by `check_filter_map_next_chunk_panicking_drop_n4`.

    use super::*;
    use crate::iter::adapters::verify_common::{
        AlignedWord, AlignedZst, CountedDrop, LargeBytes, Padded, PanickingDrop, SymbolicSlice,
        TrackedDrop, TrackedDropNoNiche, UnboundedChunkSliceIter, ValidFill, drop_counter,
        reset_drop_counter,
    };

    fn verify_filter_map_next_chunk_n1<Out: ValidFill>() {
        let backing = SymbolicSlice::<u8>::any();
        let len = backing.len();
        let tag: u8 = if size_of::<Out>() == 0 {
            0
        } else if size_of::<Out>() > 16 {
            kani::any()
        } else {
            Out::valid_fill_byte()
        };
        kani::cover(len == 0, "empty input slice");
        kani::cover(len > 100, "unbounded input slice > 100");
        let iter = UnboundedChunkSliceIter::<u8, Out, 1>::new_eq(backing.as_slice(), tag);
        let mut fm = FilterMap::new(iter, |_x: u8| -> Option<Out> {
            if kani::any() { Some(<Out as ValidFill>::any_valid_with_tag(tag)) } else { None }
        });
        let res = fm.next_chunk::<1>();
        match res {
            Ok(chunk) => {
                kani::cover(true, "Ok 1-element chunk");
                if size_of::<Out>() > 0 {
                    let b = unsafe { *(&raw const chunk[0] as *const u8) };
                    kani::assert(b == tag, "written chunk[0] matches yielded tag byte");
                }
                drop(chunk);
            }
            Err(rem) => {
                kani::cover(true, "Err empty remainder");
                kani::assert(rem.len() == 0, "N=1 remainder must be empty");
                drop(rem);
            }
        }
    }

    fn verify_filter_map_next_chunk<Out: ValidFill, const N: usize>() {
        let backing = SymbolicSlice::<u8>::any();
        let len = backing.len();
        let tag: u8 = Out::valid_fill_byte();
        kani::cover(len == 0, "empty input slice");
        kani::cover(len > 100, "unbounded input slice > 100");
        let iter = UnboundedChunkSliceIter::<u8, Out, N>::new_eq(backing.as_slice(), tag);
        let mut fm = FilterMap::new(iter, |_x: u8| -> Option<Out> {
            if kani::any() { Some(<Out as ValidFill>::any_valid_with_tag(tag)) } else { None }
        });
        let res = fm.next_chunk::<N>();
        match res {
            Ok(chunk) => {
                kani::cover(true, "Ok full chunk produced");
                if size_of::<Out>() > 0 {
                    let b0 = unsafe { *(&raw const chunk[0] as *const u8) };
                    let blast = unsafe { *(&raw const chunk[N - 1] as *const u8) };
                    kani::assert(b0 == tag && blast == tag, "written chunk matches yielded tag");
                }
                drop(chunk);
            }
            Err(mut rem) => {
                let rem_len = rem.len();
                kani::cover(rem_len == 0, "Err empty remainder");
                kani::cover(rem_len > 0 && rem_len < N, "Err partial remainder");
                kani::assert(rem_len < N, "remainder length strictly < N");
                let mut drained = 0usize;
                for _ in 0..N {
                    if let Some(v) = rem.next() {
                        if size_of::<Out>() > 0 {
                            let b = unsafe { *(&raw const v as *const u8) };
                            kani::assert(b == tag, "remainder item matches yielded tag");
                        }
                        drained += 1;
                        drop(v);
                    }
                }
                kani::assert(drained == rem_len, "every initialized remainder item yielded");
                kani::assert(rem.len() == 0, "remainder fully drained");
                crate::mem::forget(rem);
            }
        }
    }

    macro_rules! instantiate_filter_map_next_chunk_n1 {
        ($name:ident, $out_ty:ty) => {
            #[kani::proof]
            fn $name() {
                verify_filter_map_next_chunk_n1::<$out_ty>();
            }
        };
    }

    macro_rules! instantiate_filter_map_next_chunk {
        ($name:ident, $out_ty:ty, $n:expr) => {
            #[kani::proof]
            fn $name() {
                verify_filter_map_next_chunk::<$out_ty, $n>();
            }
        };
    }

    instantiate_filter_map_next_chunk!(check_filter_map_next_chunk_unit_n4, (), 4);
    instantiate_filter_map_next_chunk!(check_filter_map_next_chunk_aligned_zst_n4, AlignedZst, 4);
    instantiate_filter_map_next_chunk_n1!(check_filter_map_next_chunk_u8_n1, u8);
    instantiate_filter_map_next_chunk!(check_filter_map_next_chunk_u8_n2, u8, 2);
    instantiate_filter_map_next_chunk!(check_filter_map_next_chunk_u8_n4, u8, 4);
    instantiate_filter_map_next_chunk!(check_filter_map_next_chunk_u8_n8, u8, 8);
    instantiate_filter_map_next_chunk!(check_filter_map_next_chunk_u8_n17, u8, 17);
    instantiate_filter_map_next_chunk!(check_filter_map_next_chunk_bool_n4, bool, 4);
    instantiate_filter_map_next_chunk!(check_filter_map_next_chunk_nonzero_n4, NonZero<u8>, 4);
    instantiate_filter_map_next_chunk!(check_filter_map_next_chunk_arr3_n3, [u8; 3], 3);
    instantiate_filter_map_next_chunk!(check_filter_map_next_chunk_padded_n4, Padded, 4);
    instantiate_filter_map_next_chunk!(check_filter_map_next_chunk_aligned_word_n2, AlignedWord, 2);
    instantiate_filter_map_next_chunk_n1!(check_filter_map_next_chunk_large_bytes_n1, LargeBytes);
    instantiate_filter_map_next_chunk!(check_filter_map_next_chunk_tracked_drop_n4, TrackedDrop, 4);
    instantiate_filter_map_next_chunk!(
        check_filter_map_next_chunk_drop_noniche_n4,
        TrackedDropNoNiche,
        4
    );

    // Exact drop-count verification for `CountedDrop` (non-trivial Drop + NonZero niche):
    // proves `Ok` drops all N initialized items and `Err(IntoIter)` yields and drops
    // exactly `rem.len()` initialized items via `rem.next()` (forgetting the empty `rem`
    // because CBMC symex cannot statically bound compiler-generated `ptr::drop_glue::<[T]>`
    // without `--unwind`; direct `array::IntoIter::drop` execution is covered separately by
    // `check_filter_map_next_chunk_panicking_drop_n4`).
    #[kani::proof]
    fn check_filter_map_next_chunk_counted_drop_n4() {
        reset_drop_counter();
        let backing = SymbolicSlice::<u8>::any();
        let len = backing.len();
        let tag = CountedDrop::valid_fill_byte();
        kani::cover(len > 100, "unbounded input slice > 100");
        let iter = UnboundedChunkSliceIter::<u8, CountedDrop, 4>::new_eq(backing.as_slice(), tag);
        let mut fm = FilterMap::new(iter, |_x: u8| -> Option<CountedDrop> {
            if kani::any() { Some(CountedDrop::any_valid_with_tag(tag)) } else { None }
        });
        let res = fm.next_chunk::<4>();
        kani::assert(drop_counter() == 0, "no drops during next_chunk (val forgotten)");
        match res {
            Ok(chunk) => {
                kani::cover(true, "Ok full CountedDrop chunk");
                kani::assert(
                    chunk[0].0.get() == tag && chunk[3].0.get() == tag,
                    "written CountedDrop chunk matches yielded tag",
                );
                drop(chunk);
                kani::assert(drop_counter() == 4, "Ok drops exactly 4 elements");
            }
            Err(mut rem) => {
                let rem_len = rem.len();
                kani::cover(rem_len == 0, "Err 0 drops");
                kani::cover(rem_len > 0 && rem_len < 4, "Err partial drops");
                let mut drained = 0usize;
                for _ in 0..4 {
                    if let Some(v) = rem.next() {
                        kani::assert(v.0.get() == tag, "remainder CountedDrop matches yielded tag");
                        drained += 1;
                        drop(v);
                    }
                }
                kani::assert(drained == rem_len, "every initialized remainder item yielded");
                kani::assert(rem.len() == 0, "remainder fully drained");
                crate::mem::forget(rem);
                kani::assert(drop_counter() == rem_len, "Err drops exactly rem_len elements");
            }
        }
    }

    // Panicking-drop coverage for `FilterMap::next_chunk` output `PanickingDrop` (B2/B15).
    // Note: Kani compiles with `-C panic=abort` and does not model stack unwinding, so
    // `Guard::drop` unwind paths when `self.f` panics mid-loop are not modeled by Kani.
    // No trailing `kani::assert(false)` is placed after `drop(...)` so `#[kani::should_panic]`
    // can only be satisfied by `PanickingDrop::drop` panicking.
    #[kani::proof]
    #[kani::should_panic]
    fn check_filter_map_next_chunk_panicking_drop_n4() {
        let backing = SymbolicSlice::<u8>::any();
        let tag = PanickingDrop::valid_fill_byte();
        let iter = UnboundedChunkSliceIter::<u8, PanickingDrop, 4>::new_eq(backing.as_slice(), tag);
        let mut fm = FilterMap::new(iter, |_x: u8| -> Option<PanickingDrop> {
            if kani::any() { Some(PanickingDrop::any_valid_with_tag(tag)) } else { None }
        });
        let res = fm.next_chunk::<4>();
        match res {
            Ok(chunk) => {
                kani::cover(true, "Ok PanickingDrop chunk dropped");
                drop(chunk);
            }
            Err(rem) => {
                let rem_len = rem.len();
                kani::assume(rem_len > 0);
                kani::cover(true, "Err non-empty PanickingDrop remainder dropped");
                drop(rem);
            }
        }
    }

    // Direct, unstubbed, zero-`#[kani::unwind]` verification over real `core::slice::Iter`
    // on fixed-size arrays (`[u8; 5]`, `[u8; 4]`), executing unmodified
    // `slice::Iter -> Iterator::try_for_each -> Iterator::try_fold`.
    #[kani::proof]
    fn check_filter_map_next_chunk_real_slice_iter_u8_n4() {
        let arr: [u8; 5] = kani::any();
        let mut fm = FilterMap::new(arr.iter().copied(), |x: u8| -> Option<u8> {
            if kani::any() { Some(x) } else { None }
        });
        match fm.next_chunk::<4>() {
            Ok(chunk) => {
                kani::cover(true, "real slice::Iter FilterMap Ok chunk");
                let _ = chunk[0];
            }
            Err(rem) => {
                kani::cover(rem.len() == 0, "real slice::Iter FilterMap Err empty");
                kani::cover(
                    rem.len() > 0 && rem.len() < 4,
                    "real slice::Iter FilterMap Err partial",
                );
                kani::assert(rem.len() < 4, "remainder len < 4");
            }
        }
    }

    #[kani::proof]
    fn check_filter_map_next_chunk_real_slice_iter_counted_drop_n3() {
        reset_drop_counter();
        let arr: [u8; 4] = kani::any();
        let tag = CountedDrop::valid_fill_byte();
        let mut fm = FilterMap::new(arr.iter().copied(), |_x: u8| -> Option<CountedDrop> {
            if kani::any() { Some(CountedDrop::any_valid_with_tag(tag)) } else { None }
        });
        let res = fm.next_chunk::<3>();
        kani::assert(drop_counter() == 0, "no drops during next_chunk");
        match res {
            Ok(chunk) => {
                kani::cover(true, "real slice::Iter CountedDrop Ok");
                drop(chunk);
                kani::assert(drop_counter() == 3, "Ok drops all 3 elements");
            }
            Err(mut rem) => {
                let rem_len = rem.len();
                kani::cover(rem_len == 0, "real slice::Iter CountedDrop Err 0");
                kani::cover(rem_len > 0 && rem_len < 3, "real slice::Iter CountedDrop Err partial");
                for _ in 0..3 {
                    if let Some(v) = rem.next() {
                        drop(v);
                    }
                }
                crate::mem::forget(rem);
                kani::assert(drop_counter() == rem_len, "Err drops exact rem_len elements");
            }
        }
    }
}
