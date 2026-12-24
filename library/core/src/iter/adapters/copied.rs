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

impl<I> Copied<I> {
    pub(in crate::iter) const fn new(it: I) -> Copied<I> {
        Copied { it }
    }

    #[doc(hidden)]
    #[unstable(feature = "copied_into_inner", issue = "none")]
    pub fn into_inner(self) -> I {
        self.it
    }

    #[cfg(kani)]
    #[inline(always)]
    pub(crate) const fn kani_inner(&self) -> &I {
        &self.it
    }

    #[cfg(kani)]
    #[inline(always)]
    pub(crate) const fn kani_inv_inner(&self) -> &I {
        &self.it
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
    #[cfg_attr(kani, kani::modifies(self))]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> T
    where
        Self: TrustedRandomAccessNoCoerce,
    {
        // SAFETY: the caller must uphold the contract for
        // `Iterator::__iterator_get_unchecked`.
        *unsafe { try_get_unchecked(&mut self.it, idx) }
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

impl<'a, const N: usize, T: 'a> SpecNextChunk<'a, N, T> for crate::slice::Iter<'a, T>
where
    T: Copy,
{
    fn spec_next_chunk(&mut self) -> Result<[T; N], array::IntoIter<T, N>> {
        let mut raw_array = [const { MaybeUninit::uninit() }; N];

        let len = self.len();

        if T::IS_ZST {
            if len < N {
                let _ = self.advance_by(len);
                // SAFETY: ZSTs can be conjured ex nihilo; only the amount has to be correct
                return Err(unsafe { array::IntoIter::new_unchecked(raw_array, 0..len) });
            }

            let _ = self.advance_by(N);
            // SAFETY: ditto
            return Ok(unsafe { MaybeUninit::array_assume_init(raw_array) });
        }

        if len < N {
            // SAFETY: `len` indicates that this many elements are available and we just checked that
            // it fits into the array.
            unsafe {
                ptr::copy_nonoverlapping(
                    self.as_ref().as_ptr(),
                    raw_array.as_mut_ptr() as *mut T,
                    len,
                );
                let _ = self.advance_by(len);
                return Err(array::IntoIter::new_unchecked(raw_array, 0..len));
            }
        }

        // SAFETY: `len` is larger than the array size. Copy a fixed amount here to fully initialize
        // the array.
        unsafe {
            ptr::copy_nonoverlapping(self.as_ref().as_ptr(), raw_array.as_mut_ptr() as *mut T, N);
            let _ = self.advance_by(N);
            Ok(MaybeUninit::array_assume_init(raw_array))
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

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    use super::*;
    use crate::iter::Iterator;
    use crate::iter::adapters::verify_common::{
        AlignedWord, AlignedZst, LargeBytes, Padded, SideEffectSliceIter, SymbolicSlice, ValidFill,
    };
    use crate::slice;

    // Note: `Copied` requires `T: Copy`, which is mutually exclusive with `Drop` in Rust.
    // The Option A coverage set therefore spans all `!Drop` shapes: ZST (`()`, `AlignedZst`),
    // small `Copy` (`u8`, `bool`, `NonZero<u8>`, `[u8; 3]`, `Padded`), over-aligned
    // (`AlignedWord`), and >1 KiB (`LargeBytes`, 2048 bytes).
    fn verify_copied_get_unchecked<T: ValidFill + Copy>() {
        let mut backing = SymbolicSlice::<T>::any();
        let idx: usize = kani::any();
        if idx < backing.len() {
            backing.poke(idx, kani::any());
        }
        let mut iter = Copied::new(backing.iter());
        kani::cover(idx < iter.it.size_hint().0, "valid in-bounds index");
        kani::cover(
            iter.it.size_hint().0 > 16 && idx < iter.it.size_hint().0,
            "unbounded slice length > 16",
        );
        let _ = unsafe { iter.__iterator_get_unchecked(idx) };
    }

    macro_rules! instantiate_copied_get_unchecked {
        ($name:ident, $ty:ty) => {
            #[kani::proof_for_contract(<Copied<slice::Iter<'static, $ty>> as Iterator>::__iterator_get_unchecked)]
            fn $name() {
                verify_copied_get_unchecked::<$ty>();
            }
        };
    }

    instantiate_copied_get_unchecked!(check_copied_get_unchecked_unit, ());
    instantiate_copied_get_unchecked!(check_copied_get_unchecked_aligned_zst, AlignedZst);
    instantiate_copied_get_unchecked!(check_copied_get_unchecked_u8, u8);
    instantiate_copied_get_unchecked!(check_copied_get_unchecked_bool, bool);
    instantiate_copied_get_unchecked!(check_copied_get_unchecked_nonzero, NonZero<u8>);
    instantiate_copied_get_unchecked!(check_copied_get_unchecked_arr3, [u8; 3]);
    instantiate_copied_get_unchecked!(check_copied_get_unchecked_padded, Padded);
    instantiate_copied_get_unchecked!(check_copied_get_unchecked_aligned_word, AlignedWord);
    instantiate_copied_get_unchecked!(check_copied_get_unchecked_large_bytes, LargeBytes);

    #[kani::proof_for_contract(<Copied<SideEffectSliceIter<'static, u8>> as Iterator>::__iterator_get_unchecked)]
    fn check_copied_get_unchecked_side_effect_u8() {
        let mut backing = SymbolicSlice::<u8>::any();
        let idx: usize = kani::any();
        if idx < backing.len() {
            backing.poke(idx, kani::any());
        }
        let mut iter = Copied::new(SideEffectSliceIter::new(backing.as_slice()));
        kani::cover(idx < iter.it.size_hint().0, "valid side-effect index");
        let _ = unsafe { iter.__iterator_get_unchecked(idx) };
    }

    fn verify_copied_spec_next_chunk_n0<T: ValidFill + Copy>() {
        let backing = SymbolicSlice::<T>::any();
        let orig_len = backing.len();
        let mut iter = backing.iter();
        kani::cover(orig_len == 0, "empty slice");
        kani::cover(orig_len > 100, "large unbounded slice (> 100)");
        let res = <slice::Iter<'_, T> as SpecNextChunk<'_, 0, T>>::spec_next_chunk(&mut iter);
        kani::assert(res.is_ok(), "N=0 always succeeds with empty chunk");
        kani::assert(iter.len() == orig_len, "N=0 preserves remaining len");
    }

    fn verify_copied_spec_next_chunk_n1<T: ValidFill + Copy>() {
        let backing = SymbolicSlice::<T>::any();
        let orig_len = backing.len();
        kani::cover(orig_len == 0, "empty slice (short < 1)");
        kani::cover(orig_len >= 1, "full chunk (>= 1)");
        kani::cover(orig_len > 100, "large unbounded slice (> 100)");
        // Branch on `orig_len == 0` vs `orig_len >= 1` and avoid projecting into the
        // empty `Err(IntoIter)` payload's union storage on `N == 1` so CBMC's formula
        // slicer can eliminate the dead variable-length `byte_update` when `len == 0`
        // (while still checking every `copy_nonoverlapping`, `advance_by`, and
        // `IntoIter::new_unchecked` safety property on both paths).
        if orig_len == 0 {
            let mut iter = backing.iter();
            let res = <slice::Iter<'_, T> as SpecNextChunk<'_, 1, T>>::spec_next_chunk(&mut iter);
            match res {
                Ok(_) => kani::assert(false, "empty slice cannot yield 1-element chunk"),
                Err(rem) => {
                    kani::assert(iter.len() == 0, "iterator exhausted after Err");
                    crate::mem::forget(rem);
                }
            }
        } else {
            let mut iter = backing.iter();
            let res = <slice::Iter<'_, T> as SpecNextChunk<'_, 1, T>>::spec_next_chunk(&mut iter);
            match res {
                Ok(chunk) => {
                    kani::assert(iter.len() == orig_len - 1, "remaining len after Ok");
                    let _ = &chunk[0];
                }
                Err(rem) => {
                    crate::mem::forget(rem);
                    kani::assert(false, "non-empty slice must yield 1-element chunk");
                }
            }
        }
    }

    fn verify_copied_spec_next_chunk<T: ValidFill + Copy, const N: usize>() {
        let backing = SymbolicSlice::<T>::any();
        let orig_len = backing.len();
        let mut iter = backing.iter();
        kani::cover(orig_len == 0, "empty slice");
        kani::cover(orig_len < N, "short slice (< N)");
        kani::cover(orig_len >= N, "full chunk (>= N)");
        kani::cover(orig_len > 100, "large unbounded slice (> 100)");
        let res = <slice::Iter<'_, T> as SpecNextChunk<'_, N, T>>::spec_next_chunk(&mut iter);
        match res {
            Ok(chunk) => {
                kani::assert(orig_len >= N, "Ok chunk requires len >= N");
                kani::assert(iter.len() == orig_len - N, "remaining len after Ok");
                let _ = chunk[0];
                let _ = chunk[N - 1];
            }
            Err(mut rem) => {
                kani::assert(orig_len < N, "Err remainder requires len < N");
                kani::assert(iter.len() == 0, "iterator exhausted after Err");
                kani::assert(rem.len() == orig_len, "remainder len matches orig_len");
                if orig_len > 0 {
                    let _ = rem.next();
                }
            }
        }
    }

    macro_rules! instantiate_copied_spec_next_chunk_n0 {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            fn $name() {
                verify_copied_spec_next_chunk_n0::<$ty>();
            }
        };
    }

    macro_rules! instantiate_copied_spec_next_chunk {
        ($name:ident, $ty:ty, $n:expr) => {
            #[kani::proof]
            fn $name() {
                verify_copied_spec_next_chunk::<$ty, $n>();
            }
        };
    }

    instantiate_copied_spec_next_chunk_n0!(check_copied_spec_next_chunk_unit_n0, ());
    instantiate_copied_spec_next_chunk_n0!(check_copied_spec_next_chunk_u8_n0, u8);
    instantiate_copied_spec_next_chunk!(check_copied_spec_next_chunk_unit_n4, (), 4);
    instantiate_copied_spec_next_chunk!(check_copied_spec_next_chunk_aligned_zst_n4, AlignedZst, 4);
    #[kani::proof]
    fn check_copied_spec_next_chunk_u8_n1() {
        verify_copied_spec_next_chunk_n1::<u8>();
    }
    instantiate_copied_spec_next_chunk!(check_copied_spec_next_chunk_u8_n2, u8, 2);
    instantiate_copied_spec_next_chunk!(check_copied_spec_next_chunk_u8_n4, u8, 4);
    instantiate_copied_spec_next_chunk!(check_copied_spec_next_chunk_u8_n8, u8, 8);
    instantiate_copied_spec_next_chunk!(check_copied_spec_next_chunk_u8_n17, u8, 17);
    instantiate_copied_spec_next_chunk!(check_copied_spec_next_chunk_u8_n64, u8, 64);
    instantiate_copied_spec_next_chunk!(check_copied_spec_next_chunk_bool_n4, bool, 4);
    instantiate_copied_spec_next_chunk!(check_copied_spec_next_chunk_nonzero_n4, NonZero<u8>, 4);
    instantiate_copied_spec_next_chunk!(check_copied_spec_next_chunk_arr3_n4, [u8; 3], 4);
    instantiate_copied_spec_next_chunk!(check_copied_spec_next_chunk_padded_n4, Padded, 4);
    instantiate_copied_spec_next_chunk!(
        check_copied_spec_next_chunk_aligned_word_n2,
        AlignedWord,
        2
    );
    #[kani::proof]
    fn check_copied_spec_next_chunk_large_bytes_n1() {
        verify_copied_spec_next_chunk_n1::<LargeBytes>();
    }

    #[kani::proof]
    fn check_copied_spec_next_chunk_distinct_u8_n4() {
        let backing = SymbolicSlice::any_distinct_u8();
        let sl = backing.as_slice();
        let orig_len = sl.len();
        kani::cover(orig_len >= 4 && sl[0] != sl[1], "distinct adjacent bytes copied");
        let expected_first = if orig_len >= 1 { Some(sl[0]) } else { None };
        let expected_second = if orig_len >= 2 { Some(sl[1]) } else { None };
        let mut iter = backing.iter();
        match <slice::Iter<'_, u8> as SpecNextChunk<'_, 4, u8>>::spec_next_chunk(&mut iter) {
            Ok(chunk) => {
                kani::assert(orig_len >= 4, "Ok requires len >= 4");
                kani::assert(chunk[0] == expected_first.unwrap(), "chunk[0] matches sl[0]");
                kani::assert(chunk[1] == expected_second.unwrap(), "chunk[1] matches sl[1]");
            }
            Err(rem) => {
                kani::assert(orig_len < 4 && rem.len() == orig_len, "Err preserves remainder len");
            }
        }
    }

    #[kani::proof]
    fn check_copied_spec_next_chunk_distinct_padded_n4() {
        let backing = SymbolicSlice::any_distinct_padded();
        let sl = backing.as_slice();
        let orig_len = sl.len();
        kani::cover(orig_len >= 4 && sl[0] != sl[1], "distinct adjacent Padded copied");
        let expected_first = if orig_len >= 1 { Some(sl[0]) } else { None };
        let expected_second = if orig_len >= 2 { Some(sl[1]) } else { None };
        let mut iter = backing.iter();
        match <slice::Iter<'_, Padded> as SpecNextChunk<'_, 4, Padded>>::spec_next_chunk(&mut iter)
        {
            Ok(chunk) => {
                kani::assert(orig_len >= 4, "Ok requires len >= 4");
                kani::assert(chunk[0] == expected_first.unwrap(), "chunk[0] matches sl[0]");
                kani::assert(chunk[1] == expected_second.unwrap(), "chunk[1] matches sl[1]");
            }
            Err(rem) => {
                kani::assert(orig_len < 4 && rem.len() == orig_len, "Err preserves remainder len");
            }
        }
    }
}
