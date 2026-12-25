use crate::array;
use crate::iter::adapters::SourceIter;
#[cfg(kani)]
use crate::iter::adapters::verify_common::{
    KaniIterInv, kani_iter_rem_or_default, kani_iter_valid_or_default,
};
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
        #[safety::loop_invariant(
            i <= inner_len
            && kani_iter_valid_or_default(&self.iter, on_entry(self.iter.kani_backing_token()))
            && kani_iter_rem_or_default(&self.iter) >= inner_len as u128
        )]
        #[cfg_attr(
            kani,
            kani::loop_modifies(&i, &accum, &f, self.iter.kani_get_unchecked_mod_bytes())
        )]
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
    use crate::iter::adapters::verify_common::{
        AlignedWord, AlignedZst, LargeBytes, Padded, SideEffectSliceIter, SymbolicSlice,
        TrackedDrop, ValidFill,
    };

    fn verify_array_chunks_fold_n1<T: ValidFill>() {
        let backing = SymbolicSlice::<T>::any();
        let len = backing.len();
        kani::cover(len == 0, "empty slice");
        kani::cover(len > 100, "unbounded slice > 100");
        let chunks = ArrayChunks::<_, 1>::new(backing.iter());
        let _ = <ArrayChunks<_, 1> as SpecFold>::fold(chunks, 0usize, |acc, chunk| {
            let _ = chunk[0];
            acc.wrapping_add(1)
        });
    }

    fn verify_array_chunks_fold<T: ValidFill, const N: usize>() {
        let backing = SymbolicSlice::<T>::any();
        let len = backing.len();
        kani::cover(len == 0, "empty slice");
        kani::cover(len > 0 && len < N, "remainder-only slice (< N)");
        kani::cover(len >= N && len % N == 0, "exact multiple of N");
        kani::cover(len > 100 && len % N != 0, "unbounded slice > 100 with remainder");
        let chunks = ArrayChunks::<_, N>::new(backing.iter());
        // Generic `SpecFold` loop contract abstracts the fold accumulator `B`; memory safety
        // and valid element reads across the full chunk `[0..N]` are verified inside `f`.
        let res = <ArrayChunks<_, N> as SpecFold>::fold(chunks, 0usize, |acc, chunk| {
            let _ = chunk[0];
            let _ = chunk[N - 1];
            acc.wrapping_add(1)
        });
        crate::hint::black_box(res);
    }

    macro_rules! instantiate_array_chunks_fold {
        ($name:ident, $ty:ty, $n:expr) => {
            #[kani::proof]
            fn $name() {
                verify_array_chunks_fold::<$ty, $n>();
            }
        };
    }

    #[kani::proof]
    fn check_array_chunks_fold_u8_n1() {
        verify_array_chunks_fold_n1::<u8>();
    }

    instantiate_array_chunks_fold!(check_array_chunks_fold_unit_n4, (), 4);
    instantiate_array_chunks_fold!(check_array_chunks_fold_aligned_zst_n4, AlignedZst, 4);
    instantiate_array_chunks_fold!(check_array_chunks_fold_u8_n2, u8, 2);
    instantiate_array_chunks_fold!(check_array_chunks_fold_u8_n4, u8, 4);
    instantiate_array_chunks_fold!(check_array_chunks_fold_u8_n8, u8, 8);
    instantiate_array_chunks_fold!(check_array_chunks_fold_u8_n17, u8, 17);
    instantiate_array_chunks_fold!(check_array_chunks_fold_bool_n4, bool, 4);
    instantiate_array_chunks_fold!(check_array_chunks_fold_nonzero_n4, NonZero<u8>, 4);
    instantiate_array_chunks_fold!(check_array_chunks_fold_arr3_n3, [u8; 3], 3);
    instantiate_array_chunks_fold!(check_array_chunks_fold_padded_n4, Padded, 4);
    instantiate_array_chunks_fold!(check_array_chunks_fold_aligned_word_n2, AlignedWord, 2);
    instantiate_array_chunks_fold!(check_array_chunks_fold_large_bytes_n2, LargeBytes, 2);
    instantiate_array_chunks_fold!(check_array_chunks_fold_tracked_drop_n4, TrackedDrop, 4);

    #[kani::proof]
    fn check_array_chunks_fold_side_effect_u8_n4() {
        let backing = SymbolicSlice::<u8>::any();
        let len = backing.len();
        kani::cover(len >= 4, "side-effect fold with chunks");
        let chunks = ArrayChunks::<_, 4>::new(SideEffectSliceIter::new(backing.as_slice()));
        let res = <ArrayChunks<_, 4> as SpecFold>::fold(chunks, 0u8, |acc, chunk| {
            acc.wrapping_add(*chunk[0])
        });
        crate::hint::black_box(res);
    }

    #[kani::proof]
    fn check_array_chunks_fold_distinct_u8_n4() {
        let backing = SymbolicSlice::any_distinct_u8();
        let sl = backing.as_slice();
        kani::cover(sl.len() >= 4 && sl[0] != sl[1], "distinct adjacent bytes in chunk");
        let chunks = ArrayChunks::<_, 4>::new(backing.iter());
        let res = <ArrayChunks<_, 4> as SpecFold>::fold(chunks, 0u8, |acc, chunk| {
            acc.wrapping_add(*chunk[0] ^ *chunk[3])
        });
        crate::hint::black_box(res);
    }

    #[kani::proof]
    fn check_array_chunks_fold_owned_drop_n4() {
        let backing = SymbolicSlice::<TrackedDrop>::any();
        let len = backing.len();
        kani::cover(len >= 4, "owned-drop array_chunks fold");
        let chunks = ArrayChunks::<_, 4>::new(backing.iter().cloned());
        let res = <ArrayChunks<_, 4> as SpecFold>::fold(chunks, 0usize, |acc, chunk| {
            let [a, b, c, d] = chunk;
            drop(a);
            drop(b);
            drop(c);
            drop(d);
            acc.wrapping_add(1)
        });
        crate::hint::black_box(res);
    }

    #[kani::proof]
    #[kani::should_panic]
    fn check_array_chunks_new_n0_panics() {
        let backing = SymbolicSlice::<u8>::any();
        kani::cover(true, "N == 0 rejected at ArrayChunks::new");
        let _ = ArrayChunks::<_, 0>::new(backing.iter());
    }

    fn verify_array_chunks_next_back_remainder_n1<T: ValidFill>() {
        let backing = SymbolicSlice::<T>::any();
        let orig_len = backing.len();
        kani::cover(orig_len == 0, "empty slice");
        kani::cover(orig_len > 100, "unbounded slice > 100");
        let mut chunks = ArrayChunks::<_, 1>::new(backing.iter());
        chunks.next_back_remainder();
        kani::assert(chunks.iter.len() == orig_len, "N=1 leaves full iter");
        kani::assert(chunks.remainder.as_ref().unwrap().len() == 0, "N=1 remainder is empty");
    }

    fn verify_array_chunks_next_back_remainder<T: ValidFill, const N: usize>() {
        let backing = SymbolicSlice::<T>::any();
        let orig_len = backing.len();
        let expected_rem = orig_len % N;
        kani::cover(orig_len == 0, "empty slice");
        kani::cover(expected_rem > 0 && orig_len > 100, "unbounded non-zero remainder");
        kani::cover(expected_rem == 0 && orig_len >= N, "unbounded exact multiple");
        let mut chunks = ArrayChunks::<_, N>::new(backing.iter());
        chunks.next_back_remainder();
        kani::assert(chunks.iter.len() == orig_len - expected_rem, "iter len divisible by N");
        kani::assert(chunks.iter.len() % N == 0, "remaining len divisible by N");
        let rem = chunks.remainder.as_ref().expect("remainder populated");
        kani::assert(rem.len() == expected_rem, "remainder length equals orig_len % N");
        // Calling a second time exercises the early-return `remainder.is_some()` branch.
        chunks.next_back_remainder();
        kani::assert(chunks.iter.len() == orig_len - expected_rem, "idempotent second call");
    }

    macro_rules! instantiate_array_chunks_next_back_remainder {
        ($name:ident, $ty:ty, $n:expr) => {
            #[kani::proof]
            fn $name() {
                verify_array_chunks_next_back_remainder::<$ty, $n>();
            }
        };
    }

    #[kani::proof]
    fn check_array_chunks_next_back_remainder_u8_n1() {
        verify_array_chunks_next_back_remainder_n1::<u8>();
    }

    instantiate_array_chunks_next_back_remainder!(
        check_array_chunks_next_back_remainder_unit_n4,
        (),
        4
    );
    instantiate_array_chunks_next_back_remainder!(
        check_array_chunks_next_back_remainder_aligned_zst_n4,
        AlignedZst,
        4
    );
    instantiate_array_chunks_next_back_remainder!(
        check_array_chunks_next_back_remainder_u8_n2,
        u8,
        2
    );
    instantiate_array_chunks_next_back_remainder!(
        check_array_chunks_next_back_remainder_u8_n4,
        u8,
        4
    );
    instantiate_array_chunks_next_back_remainder!(
        check_array_chunks_next_back_remainder_u8_n8,
        u8,
        8
    );
    instantiate_array_chunks_next_back_remainder!(
        check_array_chunks_next_back_remainder_u8_n9,
        u8,
        9
    );
    instantiate_array_chunks_next_back_remainder!(
        check_array_chunks_next_back_remainder_bool_n4,
        bool,
        4
    );
    instantiate_array_chunks_next_back_remainder!(
        check_array_chunks_next_back_remainder_nonzero_n4,
        NonZero<u8>,
        4
    );
    instantiate_array_chunks_next_back_remainder!(
        check_array_chunks_next_back_remainder_arr3_n3,
        [u8; 3],
        3
    );
    instantiate_array_chunks_next_back_remainder!(
        check_array_chunks_next_back_remainder_padded_n4,
        Padded,
        4
    );
    instantiate_array_chunks_next_back_remainder!(
        check_array_chunks_next_back_remainder_aligned_word_n2,
        AlignedWord,
        2
    );
    instantiate_array_chunks_next_back_remainder!(
        check_array_chunks_next_back_remainder_large_bytes_n2,
        LargeBytes,
        2
    );
    instantiate_array_chunks_next_back_remainder!(
        check_array_chunks_next_back_remainder_tracked_drop_n4,
        TrackedDrop,
        4
    );

    // Note: `ArrayChunks::next_back_remainder` over an iterator yielding owned `needs_drop`
    // items (`Cloned<slice::Iter<'_, CountedDrop>>`) triggers unbounded CBMC symex on the
    // compiler-generated `ptr::drop_glue::<[T]>` slice-drop loop inside `array::IntoIter::drop`
    // (reachable in MIR at `self.remainder = Some(remainder)` / `unwrap_err_unchecked`); owned
    // `needs_drop` items in `ArrayChunks` are verified on `ArrayChunks::fold` above, and
    // `array::IntoIter::drop` (`array/iter.rs:349`) is verified directly via
    // `filter_map::verify::check_filter_map_next_chunk_panicking_drop_n4`.

    // Proves `core::array::write`'s `KaniWriteIter` invariant holds for arbitrary
    // `Take` quota `quota >= N` (not only `quota == rem < N`) and for ordinary
    // generic `TrustedLen` iterators (`Range<usize>`).
    #[kani::proof]
    fn check_array_write_take_quota_gt_len_u8() {
        let backing = SymbolicSlice::<u8>::any();
        let quota: usize = kani::any();
        kani::cover(quota > 4 && backing.len() >= 4, "take quota strictly greater than chunk N");
        let mut iter = backing.iter();
        let res = iter.by_ref().rev().take(quota).next_chunk::<4>();
        match res {
            Ok(chunk) => {
                kani::cover(true, "Ok full chunk with quota >= 4");
                let _ = chunk[0];
            }
            Err(rem) => {
                kani::cover(true, "Err partial chunk");
                kani::assert(rem.len() < 4, "partial chunk len < 4");
            }
        }
    }

    #[kani::proof]
    fn check_array_write_range_trusted_len() {
        let start: usize = kani::any();
        let end: usize = kani::any();
        let len = end.saturating_sub(start);
        kani::cover(start > end, "Range inverted empty");
        kani::cover(len >= 4, "Range full chunk");
        kani::cover(start <= end && len < 4, "Range partial chunk");
        let mut r = start..end;
        kani::assert(
            crate::iter::KaniWriteIter::kani_write_is_specialized_outside(&r),
            "Range<usize> uses specialized KaniWriteIter",
        );
        let res = r.next_chunk::<4>();
        match res {
            Ok(chunk) => {
                let _ = chunk[0];
                kani::assert(
                    start <= end && r.start == start + 4 && r.end == end,
                    "range advanced by 4",
                );
            }
            Err(rem) => {
                kani::assert(rem.len() == len, "range remainder matches len");
                if start > end {
                    kani::assert(r.start == start && r.end == end, "inverted range unchanged");
                }
            }
        }
    }

    // Repo-wide non-regression proofs for `core::array::write`: verifies that unrelated
    // specialized stdlib `TrustedLen` iterators (`slice::Iter`, `slice::IterMut`,
    // `array::IntoIter`, `iter::Empty`, plus compositional `&mut I`, `Copied<I>`, `Cloned<I>`)
    // AND unlisted pointer-free, niche-free `TrustedLen` iterators (`Range<u32>`, custom
    // `UnlistedCounterIter` hitting the default `size_hint()` fallback) all pass cleanly.
    // (Unlisted iterators carrying raw pointers or enum/niche discriminants, e.g. `iter::Once`
    // or `Map<slice::Iter, _>`, require a `KaniWriteIter` specialization.)
    #[kani::proof]
    fn check_array_write_slice_iter_u8() {
        let backing = SymbolicSlice::<u8>::any();
        let orig_len = backing.len();
        kani::cover(orig_len < 4, "slice::Iter partial next_chunk via array::write");
        kani::cover(orig_len >= 4, "slice::Iter full next_chunk");
        let mut it = backing.iter();
        match it.next_chunk::<4>() {
            Ok(chunk) => {
                let _ = chunk[0];
                kani::assert(it.len() == orig_len - 4, "slice::Iter advanced by 4");
            }
            Err(rem) => {
                kani::assert(rem.len() == orig_len, "slice::Iter partial len matches");
                kani::assert(it.len() == 0, "slice::Iter exhausted");
            }
        }
    }

    #[kani::proof]
    fn check_array_write_slice_iter_unit() {
        let backing = SymbolicSlice::<()>::any();
        let orig_len = backing.len();
        kani::cover(orig_len < 4, "ZST slice::Iter partial next_chunk via array::write");
        kani::cover(orig_len >= 4, "ZST slice::Iter full next_chunk via array::write");
        let mut it = backing.iter();
        match it.next_chunk::<4>() {
            Ok(_) => kani::assert(it.len() == orig_len - 4, "ZST slice::Iter advanced by 4"),
            Err(rem) => kani::assert(rem.len() == orig_len && it.len() == 0, "ZST remainder"),
        }
    }

    #[kani::proof]
    fn check_array_write_slice_iter_mut_u8() {
        let mut arr: [u8; 6] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= 6);
        kani::cover(len < 4, "IterMut partial next_chunk via array::write");
        kani::cover(len >= 4, "IterMut full next_chunk");
        let mut it = arr[..len].iter_mut();
        match it.next_chunk::<4>() {
            Ok(chunk) => {
                *chunk[0] = 1;
                kani::assert(it.len() == len - 4, "IterMut advanced by 4");
            }
            Err(rem) => {
                kani::assert(rem.len() == len && it.len() == 0, "IterMut partial remainder");
            }
        }
    }

    #[kani::proof]
    fn check_array_write_array_into_iter_u8() {
        let arr: [u8; 5] = kani::any();
        let mut it = arr.into_iter();
        if kani::any() {
            let _ = it.next();
        }
        if kani::any() {
            let _ = it.next();
        }
        let rem_before = it.len();
        kani::cover(rem_before < 4, "array::IntoIter partial next_chunk");
        kani::cover(rem_before >= 4, "array::IntoIter full next_chunk");
        match it.next_chunk::<4>() {
            Ok(chunk) => {
                let _ = chunk[0];
                kani::assert(it.len() == rem_before - 4, "array::IntoIter advanced by 4");
            }
            Err(rem) => {
                kani::assert(rem.len() == rem_before && it.len() == 0, "array::IntoIter remainder");
            }
        }
    }

    #[kani::proof]
    fn check_array_write_empty_u8() {
        let mut it = crate::iter::empty::<u8>();
        kani::cover(true, "Empty::next_chunk");
        let rem = it.next_chunk::<4>().unwrap_err();
        kani::assert(rem.len() == 0, "Empty remainder is empty");
    }

    #[kani::proof]
    fn check_array_write_range_u32_default() {
        let start: u32 = kani::any();
        let end: u32 = kani::any();
        kani::assume(start <= end);
        let len = (end - start) as usize;
        kani::cover(len >= 4, "Range<u32> full chunk via default KaniWriteIter");
        kani::cover(len < 4, "Range<u32> partial chunk via default KaniWriteIter");
        let mut r = start..end;
        kani::assert(
            !crate::iter::KaniWriteIter::kani_write_is_specialized_outside(&r),
            "Range<u32> exercises generic non-breaking default KaniWriteIter",
        );
        match r.next_chunk::<4>() {
            Ok(chunk) => {
                let _ = chunk[0];
                kani::assert(len >= 4, "Range<u32> Ok only when len >= 4");
            }
            Err(rem) => {
                kani::assert(rem.len() == len, "Range<u32> remainder matches len");
            }
        }
    }

    #[kani::proof]
    fn check_array_write_unlisted_custom_trusted_len() {
        struct UnlistedCounterIter {
            rem: usize,
        }
        impl Iterator for UnlistedCounterIter {
            type Item = u8;
            fn next(&mut self) -> Option<u8> {
                if self.rem > 0 {
                    self.rem -= 1;
                    Some(kani::any())
                } else {
                    None
                }
            }
            fn size_hint(&self) -> (usize, Option<usize>) {
                (self.rem, Some(self.rem))
            }
        }
        unsafe impl crate::iter::TrustedLen for UnlistedCounterIter {}

        let orig: usize = kani::any();
        kani::cover(orig >= 4, "unlisted custom TrustedLen full chunk");
        kani::cover(orig < 4, "unlisted custom TrustedLen partial chunk");
        let mut it = UnlistedCounterIter { rem: orig };
        kani::assert(
            !crate::iter::KaniWriteIter::kani_write_is_specialized_outside(&it),
            "unlisted custom iter exercises generic non-breaking default KaniWriteIter",
        );
        match it.next_chunk::<4>() {
            Ok(chunk) => {
                let _ = chunk[0];
                kani::assert(orig >= 4, "unlisted custom Ok only when orig >= 4");
            }
            Err(rem) => {
                kani::assert(rem.len() == orig, "unlisted custom remainder len matches orig");
            }
        }
    }

    #[kani::proof]
    fn check_array_write_by_ref_slice_iter_u8() {
        let backing = SymbolicSlice::<u8>::any();
        let orig_len = backing.len();
        kani::cover(orig_len < 4, "by_ref slice::Iter partial next_chunk");
        kani::cover(orig_len >= 4, "by_ref slice::Iter full next_chunk");
        let mut it = backing.iter();
        let mut br = it.by_ref();
        kani::assert(
            crate::iter::KaniWriteIter::kani_write_is_specialized_outside(&br),
            "&mut slice::Iter uses compositional KaniWriteIter",
        );
        match br.next_chunk::<4>() {
            Ok(chunk) => {
                let _ = chunk[0];
                kani::assert(it.len() == orig_len - 4, "by_ref slice::Iter advanced by 4");
            }
            Err(rem) => {
                kani::assert(
                    rem.len() == orig_len && it.len() == 0,
                    "by_ref slice::Iter remainder",
                );
            }
        }
    }

    #[kani::proof]
    fn check_array_write_cloned_slice_iter_u8() {
        let backing = SymbolicSlice::<u8>::any();
        let orig_len = backing.len();
        kani::cover(orig_len < 4, "Cloned<slice::Iter> partial next_chunk");
        kani::cover(orig_len >= 4, "Cloned<slice::Iter> full next_chunk");
        let mut it = backing.iter().cloned();
        kani::assert(
            crate::iter::KaniWriteIter::kani_write_is_specialized_outside(&it),
            "Cloned<slice::Iter> uses compositional KaniWriteIter",
        );
        match it.next_chunk::<4>() {
            Ok(chunk) => {
                let _ = chunk[0];
                kani::assert(it.len() == orig_len - 4, "Cloned<slice::Iter> advanced by 4");
            }
            Err(rem) => {
                kani::assert(
                    rem.len() == orig_len && it.len() == 0,
                    "Cloned<slice::Iter> remainder",
                );
            }
        }
    }

    #[kani::proof]
    fn check_array_write_copied_slice_iter_u8() {
        let backing = SymbolicSlice::<u8>::any();
        let orig_len = backing.len();
        kani::cover(orig_len < 4, "Copied<slice::Iter> partial next_chunk");
        kani::cover(orig_len >= 4, "Copied<slice::Iter> full next_chunk");
        let mut it = backing.iter().copied();
        kani::assert(
            crate::iter::KaniWriteIter::kani_write_is_specialized_outside(&it),
            "Copied<slice::Iter> uses compositional KaniWriteIter",
        );
        match it.next_chunk::<4>() {
            Ok(chunk) => {
                let _ = chunk[0];
                kani::assert(it.len() == orig_len - 4, "Copied<slice::Iter> advanced by 4");
            }
            Err(rem) => {
                kani::assert(
                    rem.len() == orig_len && it.len() == 0,
                    "Copied<slice::Iter> remainder",
                );
            }
        }
    }
}
