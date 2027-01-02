#[cfg(kani)]
use super::verify_common::{KaniFoldProgress, KaniIndexedLoop};
use crate::array;
use crate::iter::adapters::SourceIter;
use crate::iter::{FusedIterator, InPlaceIterable, TrustedFused, TrustedRandomAccessNoCoerce};
#[cfg(kani)]
use crate::kani;
use crate::num::NonZero;
use crate::ops::{ControlFlow, NeverShortCircuit, Try};

/// An iterator over `N` elements of the iterator at a time.
///
/// The chunks do not overlap. If `N` does not divide the length of the
/// iterator, then the last up to `N-1` elements will be omitted.
///
/// This `struct` is created by the [`array_chunks`][Iterator::array_chunks]
/// method on [`Iterator`]. See its documentation for more.
#[derive(Debug, Clone)]
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[unstable(feature = "iter_array_chunks", issue = "100450")]
pub struct ArrayChunks<I: Iterator, const N: usize> {
    iter: I,
    remainder: Option<array::IntoIter<I::Item, N>>,
}

impl<I, const N: usize> ArrayChunks<I, N>
where
    I: Iterator,
{
    #[track_caller]
    pub(in crate::iter) const fn new(iter: I) -> Self {
        assert!(N != 0, "chunk size must be non-zero");
        Self { iter, remainder: None }
    }

    /// Returns an iterator over the remaining elements of the original iterator
    /// that are not going to be returned by this iterator. The returned
    /// iterator will yield at most `N-1` elements.
    ///
    /// # Example
    /// ```
    /// # // Also serves as a regression test for https://github.com/rust-lang/rust/issues/123333
    /// # #![feature(iter_array_chunks)]
    /// let x = [1,2,3,4,5].into_iter().array_chunks::<2>();
    /// let mut rem = x.into_remainder();
    /// assert_eq!(rem.next(), Some(5));
    /// assert_eq!(rem.next(), None);
    /// ```
    #[unstable(feature = "iter_array_chunks", issue = "100450")]
    #[inline]
    pub fn into_remainder(mut self) -> array::IntoIter<I::Item, N> {
        if self.remainder.is_none() {
            while let Some(_) = self.next() {}
        }
        self.remainder.unwrap_or_default()
    }
}

#[unstable(feature = "iter_array_chunks", issue = "100450")]
impl<I, const N: usize> Iterator for ArrayChunks<I, N>
where
    I: Iterator,
{
    type Item = [I::Item; N];

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.try_for_each(ControlFlow::Break).break_value()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let (lower, upper) = self.iter.size_hint();

        (lower / N, upper.map(|n| n / N))
    }

    #[inline]
    fn count(self) -> usize {
        self.iter.count() / N
    }

    fn try_fold<B, F, R>(&mut self, init: B, mut f: F) -> R
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> R,
        R: Try<Output = B>,
    {
        let mut acc = init;
        loop {
            match self.iter.next_chunk() {
                Ok(chunk) => acc = f(acc, chunk)?,
                Err(remainder) => {
                    // Make sure to not overwrite `self.remainder` with an empty array
                    // when `next` is called after `ArrayChunks` exhaustion.
                    self.remainder.get_or_insert(remainder);

                    break try { acc };
                }
            }
        }
    }

    fn fold<B, F>(self, init: B, f: F) -> B
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> B,
    {
        <Self as SpecFold>::fold(self, init, f)
    }
}

#[unstable(feature = "iter_array_chunks", issue = "100450")]
impl<I, const N: usize> DoubleEndedIterator for ArrayChunks<I, N>
where
    I: DoubleEndedIterator + ExactSizeIterator,
{
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.try_rfold((), |(), x| ControlFlow::Break(x)).break_value()
    }

    fn try_rfold<B, F, R>(&mut self, init: B, mut f: F) -> R
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> R,
        R: Try<Output = B>,
    {
        // We are iterating from the back we need to first handle the remainder.
        self.next_back_remainder();

        let mut acc = init;

        // NB remainder is handled by `next_back_remainder`, so
        // `next_chunk_back` can't return `Err` with non-empty remainder
        // (assuming correct `I as ExactSizeIterator` impl).
        while let Ok(chunk) = self.iter.next_chunk_back() {
            acc = f(acc, chunk)?
        }

        try { acc }
    }

    impl_fold_via_try_fold! { rfold -> try_rfold }
}

impl<I, const N: usize> ArrayChunks<I, N>
where
    I: DoubleEndedIterator + ExactSizeIterator,
{
    /// Updates `self.remainder` such that `self.iter.len` is divisible by `N`.
    fn next_back_remainder(&mut self) {
        // Make sure to not override `self.remainder` with an empty array
        // when `next_back` is called after `ArrayChunks` exhaustion.
        if self.remainder.is_some() {
            return;
        }

        // We use the `ExactSizeIterator` implementation of the underlying
        // iterator to know how many remaining elements there are.
        let rem = self.iter.len() % N;

        // Take the last `rem` elements out of `self.iter`.
        let mut remainder =
            // SAFETY: `unwrap_err` always succeeds because x % N < N for all x.
            unsafe { self.iter.by_ref().rev().take(rem).next_chunk().unwrap_err_unchecked() };

        // We used `.rev()` above, so we need to re-reverse the reminder
        remainder.as_mut_slice().reverse();
        self.remainder = Some(remainder);
    }
}

#[unstable(feature = "iter_array_chunks", issue = "100450")]
impl<I, const N: usize> FusedIterator for ArrayChunks<I, N> where I: FusedIterator {}

#[unstable(issue = "none", feature = "trusted_fused")]
unsafe impl<I, const N: usize> TrustedFused for ArrayChunks<I, N> where I: TrustedFused + Iterator {}

#[unstable(feature = "iter_array_chunks", issue = "100450")]
impl<I, const N: usize> ExactSizeIterator for ArrayChunks<I, N>
where
    I: ExactSizeIterator,
{
    #[inline]
    fn len(&self) -> usize {
        self.iter.len() / N
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.iter.len() < N
    }
}

trait SpecFold: Iterator {
    fn fold<B, F>(self, init: B, f: F) -> B
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> B;
}

impl<I, const N: usize> SpecFold for ArrayChunks<I, N>
where
    I: Iterator,
{
    #[inline]
    default fn fold<B, F>(mut self, init: B, f: F) -> B
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> B,
    {
        self.try_fold(init, NeverShortCircuit::wrap_mut_2(f)).0
    }
}

impl<I, const N: usize> SpecFold for ArrayChunks<I, N>
where
    I: Iterator + TrustedRandomAccessNoCoerce,
{
    #[inline]
    fn fold<B, F>(mut self, init: B, mut f: F) -> B
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> B,
    {
        let mut accum = init;
        let inner_len = self.iter.size();
        let mut i = 0;
        // Use a while loop because (0..len).step_by(N) doesn't optimize well.
        #[safety::loop_invariant({
            let entry = on_entry(self.iter.kani_indexed_token());
            N != 0
                && inner_len == entry.remaining
                && i <= inner_len
                && i % N == 0
                && self.iter.kani_indexed_valid(entry, i)
                && accum.kani_fold_progress(i / N)
        })]
        #[cfg_attr(kani, kani::loop_modifies(
            &raw mut i, &raw mut accum, self.iter.kani_indexed_effects(),
        ))]
        while inner_len - i >= N {
            let chunk = crate::array::from_fn(|local| {
                // SAFETY: The method consumes the iterator and the loop condition ensures that
                // all accesses are in bounds and only happen once.
                unsafe {
                    let idx = i + local;
                    self.iter.__iterator_get_unchecked(idx)
                }
            });
            accum = f(accum, chunk);
            i += N;
        }

        // unlike try_fold this method does not need to take care of the remainder
        // since `self` will be dropped

        accum
    }
}

#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<I, const N: usize> SourceIter for ArrayChunks<I, N>
where
    I: SourceIter + Iterator,
{
    type Source = I::Source;

    #[inline]
    unsafe fn as_inner(&mut self) -> &mut I::Source {
        // SAFETY: unsafe function forwarding to unsafe function with the same requirements
        unsafe { SourceIter::as_inner(&mut self.iter) }
    }
}

#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<I: InPlaceIterable + Iterator, const N: usize> InPlaceIterable for ArrayChunks<I, N> {
    const EXPAND_BY: Option<NonZero<usize>> = I::EXPAND_BY;
    const MERGE_BY: Option<NonZero<usize>> = const {
        match (I::MERGE_BY, NonZero::new(N)) {
            (Some(m), Some(n)) => m.checked_mul(n),
            _ => None,
        }
    };
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    use super::*;
    use crate::iter::verify_common::{Padded, SymbolicSlice, verify_chunk_prefix};
    use crate::ptr;

    mod remainder {
        use super::*;

        fn verify_remainder_refs<T, const N: usize>(remainder: &[&T], input: &[T], rem: usize) {
            assert_eq!(remainder.len(), rem);
            // Upstream `slice::revswap` abstracts slice contents with `loop_invariant(i <= n)`
            // when `rem >= 2`; exact element identity for `rem < N` is checked directly before
            // `reverse()` in `write_quota` and `write_rev_range`.
            if rem <= 1 {
                for k in 0..N {
                    if k < rem {
                        assert!(ptr::eq(remainder[k], &input[input.len() - rem + k]));
                    }
                }
            }
        }

        fn verify_next_back_remainder<T, const N: usize>(input: &[T], full_cover: bool) {
            let mut chunks = ArrayChunks::<_, N>::new(input.iter());
            let rem = input.len() % N;

            chunks.next_back_remainder();
            assert_eq!(chunks.iter.len(), input.len() - rem);
            verify_remainder_refs::<_, N>(
                chunks.remainder.as_ref().unwrap().as_slice(),
                input,
                rem,
            );
            chunks.next_back_remainder();
            assert_eq!(chunks.iter.len(), input.len() - rem);
            verify_remainder_refs::<_, N>(
                chunks.remainder.as_ref().unwrap().as_slice(),
                input,
                rem,
            );
            if full_cover {
                kani::cover(rem == 0, "exact number of chunks");
                kani::cover(rem > 0, "non-empty remainder");
            }
            kani::cover(input.len() > 100, "long source slice");
        }

        macro_rules! check_remainder {
            ($($name:ident: $ty:ty, $n:literal, $full_cover:literal;)*) => {
                $(
                    #[kani::proof]
                    fn $name() {
                        let input = SymbolicSlice::<$ty>::any_valid();
                        verify_next_back_remainder::<_, $n>(input.as_slice(), $full_cover);
                    }
                )*
            };
        }

        check_remainder! {
            check_array_chunks_next_back_remainder_u8_n1: u8, 1, false;
            check_array_chunks_next_back_remainder_u8_n2: u8, 2, false;
            check_array_chunks_next_back_remainder_u8_n4: u8, 4, true;
            check_array_chunks_next_back_remainder_unit: (), 4, true;
            check_array_chunks_next_back_remainder_padded: Padded, 4, false;
        }

        #[kani::proof]
        fn check_array_chunks_next_back_remainder_unit_owned() {
            const N: usize = 4;
            let input = SymbolicSlice::<()>::any_valid();
            let len = input.as_slice().len();
            let rem = len % N;
            // By-value `()` via `TrustedLen` (`Copied<slice::Iter<()>>`), distinct from `&()`.
            let mut chunks = ArrayChunks::<_, N>::new(input.as_slice().iter().copied());
            for _ in 0..2 {
                chunks.next_back_remainder();
                assert_eq!(chunks.iter.len(), len - rem);
                assert_eq!(chunks.remainder.as_ref().unwrap().len(), rem);
            }
            kani::cover(rem == 0, "exact ZST chunks");
            kani::cover(len == usize::MAX && rem == usize::MAX % N, "maximum ZST length");
        }

        #[kani::proof]
        #[kani::should_panic]
        fn check_array_chunks_next_back_remainder_zero_chunk() {
            let _ = ArrayChunks::<_, 0>::new(crate::iter::empty::<()>());
            // `kani::assert` has class `assertion`, so any non-panicking return fails.
            kani::assert(false, "expected the constructor to reject a zero chunk size");
        }

        #[kani::proof]
        fn check_array_chunks_next_back_remainder_write_quota() {
            const N: usize = 4;
            let input = SymbolicSlice::<u8>::any_valid();
            let slice = input.as_slice();
            let quota = kani::any_where(|quota: &usize| *quota > N);
            let mut iter = slice.iter();
            let mut source = iter.by_ref().rev().take(quota);
            let chunk = source.next_chunk::<N>();
            verify_chunk_prefix(&chunk, slice.len(), |k, item| {
                assert!(ptr::eq(*item, &slice[slice.len() - 1 - k]));
            });
            assert_eq!(source.len(), quota.min(slice.len()) - slice.len().min(N));
            assert_eq!(iter.len(), slice.len().saturating_sub(N));
            kani::cover(slice.len() > 100 && quota > slice.len(), "quota exceeds both limits");
            kani::cover(slice.len() < N, "source runs out before the chunk fills");
        }

        #[kani::proof]
        fn check_array_chunks_next_back_remainder_write_range() {
            let mut source = kani::any::<usize>()..kani::any::<usize>();
            let start = source.start;
            let len = source.len();
            let chunk = crate::array::iter_next_chunk::<_, 2>(&mut source);
            verify_chunk_prefix(&chunk, len, |k, item| assert_eq!(*item, start + k));
            assert_eq!(source.len(), len.saturating_sub(2));
            kani::cover(len > 100, "long range source");
            kani::cover(len < 2, "range source has a partial chunk");
        }

        #[kani::proof]
        fn check_array_chunks_next_back_remainder_write_slice() {
            let input = SymbolicSlice::<Padded>::any_valid();
            let slice = input.as_slice();
            let mut source = slice.iter();
            let len = source.len();
            let chunk = crate::array::iter_next_chunk::<_, 2>(&mut source);
            verify_chunk_prefix(&chunk, len, |k, item| assert!(ptr::eq(*item, &slice[k])));
            assert_eq!(source.len(), len.saturating_sub(2));
            kani::cover(len > 100, "long forward source");
            kani::cover(len < 2, "forward source has a partial chunk");
        }

        #[kani::proof]
        fn check_array_chunks_next_back_remainder_range() {
            const N: usize = 4;
            let (start, end) = (kani::any::<usize>(), kani::any::<usize>());
            let len = end.saturating_sub(start);
            let rem = len % N;
            let mut chunks = (start..end).array_chunks::<N>();
            chunks.next_back_remainder();

            assert_eq!(chunks.iter.start, start);
            assert_eq!(chunks.iter.end, end - rem);
            let remainder = chunks.remainder.as_ref().unwrap().as_slice();
            assert_eq!(remainder.len(), rem);
            // `slice::revswap` abstracts contents for `rem >= 2`; exact reversed elements for
            // `rem < 4` are verified directly before `reverse()` in `write_rev_range`.
            if rem == 1 {
                assert_eq!(remainder[0], end - 1);
            }
            kani::cover(rem == 0, "exact range chunks");
            kani::cover(len > 100 && rem == 3, "long range with three leftover elements");
        }

        #[kani::proof]
        fn check_array_chunks_next_back_remainder_write_rev_range() {
            const N: usize = 4;
            let (start, end) = (kani::any::<usize>(), kani::any::<usize>());
            let len = end.saturating_sub(start);
            let rem = len % N;
            let mut iter = start..end;
            let chunk = iter.by_ref().rev().take(rem).next_chunk::<N>();
            assert!(chunk.is_err());
            assert_eq!(iter.start, start);
            assert_eq!(iter.end, end - rem);
            verify_chunk_prefix(&chunk, rem, |k, item| assert_eq!(*item, end - 1 - k));
            kani::cover(rem == 0, "empty reversed range remainder");
            kani::cover(len > 100 && rem == 3, "three reversed range elements");
        }

        // Omits `TrustedLen` so `next_back_remainder`'s `next_chunk` uses the general collector.
        // Note: owned `Drop` element types in `next_back_remainder` are blocked by compiler-generated
        // symbolic-length `ptr::drop_glue::<[T]>` on `self.remainder = Some(remainder)` in CBMC
        // without `#[kani::unwind]`; owned `TrackedDrop` is verified unbounded in `ArrayChunks::fold`.
        struct NonTrustedLenSliceIter<'a, T>(crate::slice::Iter<'a, T>);

        impl<'a, T> Iterator for NonTrustedLenSliceIter<'a, T> {
            type Item = &'a T;

            fn next(&mut self) -> Option<Self::Item> {
                self.0.next()
            }

            fn size_hint(&self) -> (usize, Option<usize>) {
                self.0.size_hint()
            }
        }

        impl<T> DoubleEndedIterator for NonTrustedLenSliceIter<'_, T> {
            fn next_back(&mut self) -> Option<Self::Item> {
                self.0.next_back()
            }
        }

        impl<T> ExactSizeIterator for NonTrustedLenSliceIter<'_, T> {
            fn len(&self) -> usize {
                self.0.len()
            }
        }

        #[kani::proof]
        fn check_array_chunks_next_back_remainder_non_trusted_len() {
            const N: usize = 4;
            let input = SymbolicSlice::<u8>::any_valid();
            let slice = input.as_slice();
            let rem = slice.len() % N;
            let mut chunks = ArrayChunks::<_, N>::new(NonTrustedLenSliceIter(slice.iter()));
            for _ in 0..2 {
                chunks.next_back_remainder();
                assert_eq!(chunks.iter.0.len(), slice.len() - rem);
                verify_remainder_refs::<_, N>(
                    chunks.remainder.as_ref().unwrap().as_slice(),
                    slice,
                    rem,
                );
            }
            // Verify exact element identity for all `rem in 0..N` (including `rem >= 2`) before
            // `slice::revswap` abstracts multi-element contents on the general collector path.
            let mut raw = NonTrustedLenSliceIter(slice.iter());
            let collected = raw.by_ref().rev().take(rem).next_chunk::<N>();
            assert!(collected.is_err());
            assert_eq!(raw.0.len(), slice.len() - rem);
            verify_chunk_prefix(&collected, rem, |k, item| {
                assert!(ptr::eq(*item, &slice[slice.len() - 1 - k]));
            });
            kani::cover(rem == 0, "exact number of chunks");
            kani::cover(slice.len() > 100 && rem == 3, "long source with three leftover elements");
        }

        #[kani::proof]
        fn check_array_chunks_next_back_remainder_non_trusted_len_unit_owned() {
            struct NonTrustedLenZstIter(usize);

            impl Iterator for NonTrustedLenZstIter {
                type Item = ();

                fn next(&mut self) -> Option<()> {
                    self.0 = self.0.checked_sub(1)?;
                    Some(())
                }

                fn size_hint(&self) -> (usize, Option<usize>) {
                    (self.0, Some(self.0))
                }
            }

            impl DoubleEndedIterator for NonTrustedLenZstIter {
                fn next_back(&mut self) -> Option<()> {
                    self.next()
                }
            }

            impl ExactSizeIterator for NonTrustedLenZstIter {
                fn len(&self) -> usize {
                    self.0
                }
            }

            const N: usize = 4;
            let len: usize = kani::any();
            let rem = len % N;
            let mut chunks = ArrayChunks::<_, N>::new(NonTrustedLenZstIter(len));
            for _ in 0..2 {
                chunks.next_back_remainder();
                assert_eq!(chunks.iter.len(), len - rem);
                assert_eq!(chunks.remainder.as_ref().unwrap().len(), rem);
            }
            kani::cover(rem == 0, "exact ZST chunks");
            kani::cover(len == usize::MAX && rem == usize::MAX % N, "maximum ZST length");
        }
    }

    mod fold {
        use super::*;
        use crate::iter::verify_common::{
            AlignedWord, AlignedZst, LargeElem, SideEffectSliceIter, TrackedDrop, verify_fold_count,
        };

        fn verify_fold<I: Iterator + TrustedRandomAccessNoCoerce, const N: usize>(
            source: I,
            len: usize,
            full_cover: bool,
            check: impl Fn(usize, [I::Item; N]),
        ) {
            verify_fold_count(ArrayChunks::<_, N>::new(source), len / N, |index, chunk| {
                check(index * N, chunk);
            });
            if full_cover {
                kani::cover(len == 0, "empty input");
                kani::cover(len >= N && len % N == 0, "one or more complete chunks");
                if N > 1 {
                    kani::cover(len > 0 && len < N, "input shorter than one chunk");
                }
                kani::cover(len > 100 && (N == 1 || len % N != 0), "long input with its remainder");
            } else {
                kani::cover(len > 100, "long input");
            }
        }

        fn verify_refs<'a, T: 'a, I, const N: usize>(source: I, input: &'a [T], full_cover: bool)
        where
            I: Iterator<Item = &'a T> + TrustedRandomAccessNoCoerce,
        {
            verify_fold::<_, N>(source, input.len(), full_cover, |start, chunk| {
                for offset in 0..N {
                    assert!(ptr::eq(chunk[offset], &input[start + offset]));
                }
            });
        }

        macro_rules! check_fold {
            ($($name:ident: $ty:ty, $n:literal, $full_cover:literal;)*) => {
                $(
                    #[kani::proof]
                    fn $name() {
                        let input = SymbolicSlice::<$ty>::any_valid();
                        let slice = input.as_slice();
                        verify_refs::<_, _, $n>(slice.iter(), slice, $full_cover);
                    }
                )*
            };
        }

        check_fold! {
            check_array_chunks_fold_unit: (), 1, true;
            check_array_chunks_fold_aligned_zst: AlignedZst, 4, false;
            check_array_chunks_fold_u8: u8, 8, true;
            check_array_chunks_fold_bool: bool, 2, false;
            check_array_chunks_fold_nonzero: NonZero<u8>, 3, false;
            check_array_chunks_fold_array3: [u8; 3], 3, false;
            check_array_chunks_fold_padded: Padded, 4, false;
            check_array_chunks_fold_aligned_word: AlignedWord, 2, false;
            check_array_chunks_fold_large: LargeElem, 1, false;
            check_array_chunks_fold_tracked_drop: TrackedDrop, 4, false;
        }

        #[kani::proof]
        fn check_array_chunks_fold_side_effect() {
            let input = SymbolicSlice::<u8>::any_valid();
            let slice = input.as_slice();
            verify_refs::<_, _, 2>(SideEffectSliceIter::new(slice), slice, true);
        }

        #[kani::proof]
        fn check_array_chunks_fold_cloned_drop() {
            let input = SymbolicSlice::<TrackedDrop>::any_valid();
            let slice = input.as_slice();
            verify_fold::<_, 2>(slice.iter().cloned(), slice.len(), true, |i, [first, second]| {
                assert_eq!(first, slice[i]);
                assert_eq!(second, slice[i + 1]);
                drop(first);
                drop(second);
            });
        }

        #[kani::proof]
        fn check_array_chunks_fold_distinct_u8() {
            let input = SymbolicSlice::any_distinct_u8();
            let slice = input.as_slice();
            verify_fold::<_, 2>(slice.iter(), slice.len(), true, |i, [first, second]| {
                assert_eq!(*first, slice[i]);
                assert_eq!(*second, slice[i + 1]);
            });
            kani::cover(
                slice.len() > 100 && slice[0] != slice[1],
                "distinct bytes folded in a large chunked slice",
            );
        }

        #[kani::proof]
        fn check_array_chunks_fold_range_map() {
            let (start, end) = (kani::any::<usize>(), kani::any::<usize>());
            let source = (start..end).map(crate::convert::identity as fn(usize) -> usize);
            verify_fold::<_, 2>(source, end.saturating_sub(start), true, |i, [first, second]| {
                assert_eq!(first, start + i);
                assert_eq!(second, start + i + 1);
            });
        }
    }
}
