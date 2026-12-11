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
    use crate::iter::verify_common::{
        AlignedWord, AlignedZst, KaniIterInv, LargeElem, Padded, SideEffectSliceIter,
        SymbolicSlice, ValidFill,
    };
    use crate::slice;

    macro_rules! check_copied {
        ($name:ident, $ty:ty, $fill:expr) => {
            #[kani::proof_for_contract(
                <Copied<slice::Iter<'static, $ty>> as Iterator>::__iterator_get_unchecked
            )]
            fn $name() {
                type Adapter<'a> = Copied<slice::Iter<'a, $ty>>;
                // SAFETY: Each invocation supplies a valid fill byte for its element type.
                let mut backing = unsafe { SymbolicSlice::<$ty>::any_filled($fill) };
                let len = backing.as_slice().len();
                let idx: usize = kani::any();
                kani::assume(idx < len);
                let expected: $ty = kani::any();
                // A symbolic byte checks every payload byte of LargeElem.
                let byte: usize = kani::any_where(|byte| *byte < <$ty as ValidFill>::OBSERVED_BYTES);
                let witness = expected.witness(byte);
                backing.poke(idx, expected);

                let mut iter: Adapter<'_> = backing.as_slice().iter().copied();
                let size = iter.size_hint();
                // SAFETY: The selected index is in bounds and this is the only access.
                let value = unsafe { <Adapter<'_> as Iterator>::__iterator_get_unchecked(&mut iter, idx) };
                assert!(value.witness(byte) == witness);
                assert_eq!(iter.size_hint(), size);
                kani::cover(idx == 0, "first element");
                kani::cover(idx == len - 1, "last element");
                kani::cover(len > 100 && idx > 0 && idx < len - 1, "large slice interior");
            }
        };
    }

    check_copied!(check_copied_get_unchecked_unit, (), 0);
    check_copied!(check_copied_get_unchecked_aligned_zst, AlignedZst, 0);
    check_copied!(check_copied_get_unchecked_u8, u8, 0);
    check_copied!(check_copied_get_unchecked_bool, bool, 0);
    check_copied!(check_copied_get_unchecked_nonzero, NonZero<u8>, 1);
    check_copied!(check_copied_get_unchecked_array, [u8; 3], 0);
    check_copied!(check_copied_get_unchecked_padded, Padded, 0);
    check_copied!(check_copied_get_unchecked_aligned_word, AlignedWord, 0);

    #[kani::proof_for_contract(
        <Copied<slice::Iter<'static, LargeElem>> as Iterator>::__iterator_get_unchecked
    )]
    fn check_copied_get_unchecked_large() {
        // SAFETY: The all-zero representation is valid for LargeElem.
        let backing = unsafe { SymbolicSlice::<LargeElem>::any_filled(0) };
        let len = backing.as_slice().len();
        let idx: usize = kani::any_where(|idx| *idx < len);
        let mut iter = backing.as_slice().iter().copied();

        // SAFETY: The selected index is in bounds and this is the only access.
        let out = unsafe { iter.__iterator_get_unchecked(idx) };
        assert!(out.head == 0 && out.tail == 0);
        assert_eq!(iter.size_hint(), (len, Some(len)));
        kani::cover(idx == 0, "first element");
        kani::cover(idx == len - 1, "last element");
        kani::cover(len > 100 && idx > 0 && idx < len - 1, "large slice interior");
    }

    #[kani::proof_for_contract(
        <Copied<SideEffectSliceIter<'static, u8>> as Iterator>::__iterator_get_unchecked
    )]
    fn check_copied_get_unchecked_side_effect() {
        type Adapter<'a> = Copied<SideEffectSliceIter<'a, u8>>;
        let mut backing = unsafe { SymbolicSlice::<u8>::any_filled(0) };
        let len = backing.as_slice().len();
        let idx: usize = kani::any();
        kani::assume(idx < len);
        let expected: u8 = kani::any();
        backing.poke(idx, expected);

        let mut iter: Adapter<'_> = SideEffectSliceIter::new(backing.as_slice()).copied();
        let size = iter.size_hint();
        let value = unsafe { <Adapter<'_> as Iterator>::__iterator_get_unchecked(&mut iter, idx) };
        assert_eq!(value, expected);
        assert_eq!(iter.it.kani_effect_count(), 1);
        assert_eq!(iter.size_hint(), size);
        kani::cover(len > 100 && idx > 0, "side effect on a large slice");
    }

    #[kani::proof_for_contract(
        <Copied<slice::Iter<'static, u8>> as Iterator>::__iterator_get_unchecked
    )]
    fn check_copied_get_unchecked_distinct() {
        type Adapter<'a> = Copied<slice::Iter<'a, u8>>;
        let mut backing = unsafe { SymbolicSlice::<u8>::any_filled(0) };
        let len = backing.as_slice().len();
        let idx: usize = kani::any();
        let first: u8 = kani::any();
        let expected: u8 = kani::any();
        kani::assume(idx > 0 && idx < len && first != expected);
        backing.poke(0, first);
        backing.poke(idx, expected);

        let mut iter: Adapter<'_> = backing.as_slice().iter().copied();
        let value = unsafe { <Adapter<'_> as Iterator>::__iterator_get_unchecked(&mut iter, idx) };
        assert_eq!(value, expected);
        assert_ne!(value, first);
        assert_eq!(iter.size_hint(), (len, Some(len)));
        kani::cover(len > 100 && idx == len - 1, "different first and last elements");
    }

    fn check_chunk<T: Copy, const N: usize>(input: &[T], matches: impl Fn(&T, usize) -> bool) {
        let len = input.len();
        let consumed = len.min(N);
        let mut iter = input.iter().copied();
        let result = iter.next_chunk::<N>();
        assert_eq!(iter.len(), len - consumed);
        assert!(ptr::eq(iter.it.as_slice(), &input[consumed..]));

        let items = match &result {
            Ok(chunk) => {
                assert!(len >= N);
                chunk.as_slice()
            }
            Err(rem) => {
                assert!(len < N);
                assert_eq!(rem.len(), len);
                rem.as_slice()
            }
        };
        assert_eq!(items.len(), consumed);
        for index in 0..N {
            if index < consumed {
                assert!(matches(&items[index], index));
            }
        }

        kani::cover(len == 0, "empty input");
        kani::cover(
            if N == 0 { len != 0 } else { len < N },
            "zero-width chunk on nonempty input or short input",
        );
        kani::cover(len >= N, "full chunk");
        kani::cover(len > 100, "large input slice");
    }

    macro_rules! check_filled_chunk {
        ($name:ident, $ty:ty, $n:literal) => {
            #[kani::proof]
            fn $name() {
                // SAFETY: ValidFill supplies a valid repeated-byte representation for each type.
                let backing =
                    unsafe { SymbolicSlice::<$ty>::any_filled(<$ty as ValidFill>::FILL_BYTE) };
                let input = backing.as_slice();
                check_chunk::<_, $n>(input, |value, index| *value == input[index]);
            }
        };
    }

    check_filled_chunk!(check_copied_spec_next_chunk_unit_n0, (), 0);
    check_filled_chunk!(check_copied_spec_next_chunk_u8_n0, u8, 0);
    check_filled_chunk!(check_copied_spec_next_chunk_u8_n1, u8, 1);
    check_filled_chunk!(check_copied_spec_next_chunk_u8_n2, u8, 2);
    check_filled_chunk!(check_copied_spec_next_chunk_u8_n4, u8, 4);
    check_filled_chunk!(check_copied_spec_next_chunk_u8_n8, u8, 8);
    check_filled_chunk!(check_copied_spec_next_chunk_u8_n17, u8, 17);
    check_filled_chunk!(check_copied_spec_next_chunk_unit, (), 4);
    check_filled_chunk!(check_copied_spec_next_chunk_aligned_zst, AlignedZst, 4);
    check_filled_chunk!(check_copied_spec_next_chunk_bool, bool, 4);
    check_filled_chunk!(check_copied_spec_next_chunk_nonzero, NonZero<u8>, 4);
    check_filled_chunk!(check_copied_spec_next_chunk_array3, [u8; 3], 4);
    check_filled_chunk!(check_copied_spec_next_chunk_padded, Padded, 4);
    check_filled_chunk!(check_copied_spec_next_chunk_aligned_word, AlignedWord, 4);

    #[kani::proof]
    fn check_copied_spec_next_chunk_large_n1() {
        // SAFETY: The all-zero representation is valid for LargeElem.
        let backing = unsafe { SymbolicSlice::<LargeElem>::any_filled(0) };
        let input = backing.as_slice();
        let len = input.len();
        let mut iter = input.iter();
        if len == 0 {
            let Err(rem) = <_ as SpecNextChunk<'_, 1, LargeElem>>::spec_next_chunk(&mut iter)
            else {
                panic!("empty input must return a remainder");
            };
            assert_eq!(iter.len(), 0);
            // The empty remainder owns no elements; even reading `rem.len()` keeps the
            // 2 KiB `IntoIter` payload live and blows CBMC >8 GiB, while smaller types
            // assert `rem.len() == len` directly.
            crate::mem::forget(rem);
        } else {
            let Ok(chunk) = <_ as SpecNextChunk<'_, 1, LargeElem>>::spec_next_chunk(&mut iter)
            else {
                panic!("nonempty input must fill the chunk");
            };
            assert_eq!(iter.len(), len - 1);
            // Reading fields out of a 2 KiB `copy_nonoverlapping` result triggers CBMC SSA
            // blowup (>8 GiB); value equality is verified by all smaller-layout harnesses.
            let _ = &chunk[0];
        }
        kani::cover(len == 0, "empty input");
        kani::cover(len < 1, "short input");
        kani::cover(len >= 1, "full chunk");
        kani::cover(len > 100, "large input slice");
    }

    #[kani::proof]
    fn check_copied_spec_next_chunk_distinct_u8() {
        let backing = SymbolicSlice::any_distinct_u8();
        let input = backing.as_slice();
        check_chunk::<_, 2>(input, |value, index| *value == input[index]);
    }

    #[kani::proof]
    fn check_copied_spec_next_chunk_distinct_padded() {
        let backing = SymbolicSlice::any_distinct_padded();
        let input = backing.as_slice();
        let len = input.len();
        kani::assume(len >= 2);
        let mut iter = input.iter();
        let result = <_ as SpecNextChunk<'_, 2, Padded>>::spec_next_chunk(&mut iter);
        let Ok(chunk) = &result else { panic!("two available items must fill the chunk") };
        assert_eq!(chunk[0], input[0]);
        assert_eq!(chunk[1], input[1]);
        assert_eq!(iter.len(), len - 2);
        kani::cover(len > 100, "distinct items in a large input slice");
    }
}
