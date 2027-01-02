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

// Separate accessors keep `on_entry`, invariant, and `loop_modifies` call graphs disjoint for DFCC.
#[cfg(kani)]
impl<I> Copied<I> {
    pub(in crate::iter) const fn kani_write_inner(&self) -> &I {
        &self.it
    }

    pub(in crate::iter) const fn kani_write_inv_inner(&self) -> &I {
        &self.it
    }

    pub(in crate::iter) const fn kani_write_cursor_inner(&self) -> &I {
        &self.it
    }
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    use super::*;
    use crate::iter::Iterator;
    use crate::iter::verify_common::{
        AlignedWord, AlignedZst, KaniIterInv, LargeElem, Padded, SideEffectSliceIter, SlotWitness,
        SymbolicSlice, verify_chunk_prefix, verify_large_get_unchecked, verify_value_get_unchecked,
    };
    use crate::{mem, slice};

    macro_rules! check_copied {
        ($($name:ident: $ty:ty, $full_cover:literal;)*) => {
            $(
                #[kani::proof_for_contract(
                    <Copied<slice::Iter<'static, $ty>> as Iterator>::__iterator_get_unchecked
                )]
                fn $name() {
                    type Adapter<'a> = Copied<slice::Iter<'a, $ty>>;
                    let (backing, obs, expected) = SymbolicSlice::<$ty>::any_with_observed();
                    let slice = backing.as_slice();
                    let mut iter: Adapter<'_> = slice.iter().copied();
                    verify_value_get_unchecked(
                        &mut iter,
                        slice,
                        (obs, &expected),
                        $full_cover,
                        |v| v.witness(0),
                        |iter, idx| {
                            // SAFETY: The target contract supplies the index bound.
                            unsafe {
                                <Adapter<'_> as Iterator>::__iterator_get_unchecked(iter, idx)
                            }
                        },
                        |_| {},
                    );
                }
            )*
        };
    }

    check_copied! {
        check_copied_get_unchecked_unit: (), true;
        check_copied_get_unchecked_aligned_zst: AlignedZst, false;
        check_copied_get_unchecked_u8: u8, true;
        check_copied_get_unchecked_bool: bool, false;
        check_copied_get_unchecked_nonzero: NonZero<u8>, false;
        check_copied_get_unchecked_array3: [u8; 3], false;
        check_copied_get_unchecked_padded: Padded, false;
        check_copied_get_unchecked_aligned_word: AlignedWord, false;
    }

    #[kani::proof_for_contract(
        <Copied<slice::Iter<'static, LargeElem>> as Iterator>::__iterator_get_unchecked
    )]
    fn check_copied_get_unchecked_large() {
        let backing = SymbolicSlice::<LargeElem>::any_valid();
        let slice = backing.as_slice();
        let mut iter = slice.iter().copied();
        verify_large_get_unchecked(
            &mut iter,
            &backing,
            |iter, idx| {
                // SAFETY: The target contract supplies the index bound.
                unsafe { iter.__iterator_get_unchecked(idx) }
            },
            |_| {},
        );
    }

    #[kani::proof_for_contract(
        <Copied<SideEffectSliceIter<'static, u8>> as Iterator>::__iterator_get_unchecked
    )]
    fn check_copied_get_unchecked_side_effect() {
        type Adapter<'a> = Copied<SideEffectSliceIter<'a, u8>>;
        let (backing, obs, expected) = SymbolicSlice::<u8>::any_with_observed();
        let slice = backing.as_slice();
        let mut iter: Adapter<'_> = SideEffectSliceIter::new(slice).copied();
        verify_value_get_unchecked(
            &mut iter,
            slice,
            (obs, &expected),
            true,
            |v| v.witness(0),
            |iter, idx| {
                // SAFETY: The target contract supplies the index bound.
                unsafe { <Adapter<'_> as Iterator>::__iterator_get_unchecked(iter, idx) }
            },
            |iter| assert_eq!(iter.it.kani_effect_count(), 1),
        );
    }

    #[kani::proof_for_contract(
        <Copied<slice::Iter<'static, u8>> as Iterator>::__iterator_get_unchecked
    )]
    fn check_copied_get_unchecked_distinct() {
        type Adapter<'a> = Copied<slice::Iter<'a, u8>>;
        let mut backing = SymbolicSlice::<u8>::any_valid();
        let len = backing.as_slice().len();
        let idx: usize = kani::any();
        let obs: usize = kani::any();
        let first: u8 = kani::any();
        let expected: u8 = kani::any();
        kani::assume(first != expected);
        if obs > 0 && obs < len {
            backing.poke(0, first);
            backing.poke(obs, expected);
        }

        let slice = backing.as_slice();
        let mut iter: Adapter<'_> = slice.iter().copied();
        // SAFETY: The target contract supplies the index bound.
        let value = unsafe { <Adapter<'_> as Iterator>::__iterator_get_unchecked(&mut iter, idx) };
        assert_eq!(value, slice[idx]);
        if idx == obs && obs > 0 {
            assert_eq!(value, expected);
            assert_ne!(value, first);
        }
        assert_eq!(iter.size_hint(), (len, Some(len)));
        kani::cover(
            len > 100 && idx == obs && obs == len - 1 && first != expected,
            "different first and last elements",
        );
    }

    fn check_chunk_core<T: Copy, const N: usize>(input: &[T], matches: impl Fn(&T, usize) -> bool) {
        let len = input.len();
        let consumed = len.min(N);
        let mut iter = input.iter().copied();
        let result = iter.next_chunk::<N>();
        assert_eq!(iter.len(), len - consumed);
        assert!(ptr::eq(iter.it.as_slice(), &input[consumed..]));
        verify_chunk_prefix(&result, len, |index, value| assert!(matches(value, index)));
    }

    fn cover_chunk<const N: usize>(len: usize, full_cover: bool) {
        if full_cover {
            kani::cover(len == 0, "empty input");
            kani::cover(
                if N == 0 { len != 0 } else { len > 0 && len < N },
                "zero-width chunk on nonempty input or nonempty short input",
            );
            if N > 0 {
                kani::cover(len >= N, "full chunk");
            }
        }
        kani::cover(len > 100, "large input slice");
    }

    fn check_chunk<T: Copy, const N: usize>(
        input: &[T],
        full_cover: bool,
        matches: impl Fn(&T, usize) -> bool,
    ) {
        check_chunk_core::<T, N>(input, matches);
        cover_chunk::<N>(input.len(), full_cover);
    }

    macro_rules! check_filled_chunk {
        ($($name:ident: $ty:ty, $n:literal, $full_cover:literal;)*) => {
            $(
                #[kani::proof]
                fn $name() {
                    let backing = SymbolicSlice::<$ty>::any_valid();
                    let input = backing.as_slice();
                    check_chunk::<_, $n>(input, $full_cover, |value, index| *value == input[index]);
                }
            )*
        };
    }

    macro_rules! check_poked_chunk_n4 {
        ($($name:ident: $ty:ty, $full_cover:literal;)*) => {
            $(
                #[kani::proof]
                fn $name() {
                    // Unbounded `SymbolicSlice` verifies bounds, alignment, non-overlap, cursor
                    // updates, `rem.len() == len`, and `Ok(chunk)` element equality for arbitrary
                    // lengths. For `N = 4`, `Err(rem)` occurs exhaustively on `len in 0..=3`;
                    // checking those four lengths on a stack `[T; 3]` verifies exact `Err(rem)`
                    // payloads without hitting CBMC's symbolic-allocation `ARRAY_REPLACE` bug.
                    let mut backing = SymbolicSlice::<$ty>::any_valid();
                    let len = backing.as_slice().len();
                    for i in 0..4 {
                        if i < len {
                            backing.poke(i, kani::any());
                        }
                    }
                    let input = backing.as_slice();
                    let consumed = len.min(4);
                    let mut iter = input.iter().copied();
                    let result = iter.next_chunk::<4>();
                    assert_eq!(iter.len(), len - consumed);
                    assert!(ptr::eq(iter.it.as_slice(), &input[consumed..]));
                    match &result {
                        Ok(chunk) => {
                            assert!(len >= 4);
                            for i in 0..4 {
                                assert_eq!(chunk[i], input[i]);
                            }
                        }
                        Err(rem) => {
                            assert!(len < 4);
                            assert_eq!(rem.len(), len);
                        }
                    }
                    let short: [$ty; 3] = kani::any();
                    match len {
                        0 => check_chunk_core::<_, 4>(&short[..0], |v, i| *v == short[i]),
                        1 => check_chunk_core::<_, 4>(&short[..1], |v, i| *v == short[i]),
                        2 => check_chunk_core::<_, 4>(&short[..2], |v, i| *v == short[i]),
                        3 => check_chunk_core::<_, 4>(&short[..3], |v, i| *v == short[i]),
                        _ => {}
                    }
                    kani::cover(len > 0 && len < 4, "nonempty partial chunk");
                    cover_chunk::<4>(len, $full_cover);
                }
            )*
        };
    }

    check_filled_chunk! {
        check_copied_spec_next_chunk_unit_n0: (), 0, true;
        check_copied_spec_next_chunk_u8_n0: u8, 0, true;
        check_copied_spec_next_chunk_u8_n1: u8, 1, false;
        check_copied_spec_next_chunk_u8_n2: u8, 2, false;
        check_copied_spec_next_chunk_u8_n4: u8, 4, true;
        check_copied_spec_next_chunk_u8_n8: u8, 8, false;
        check_copied_spec_next_chunk_u8_n17: u8, 17, false;
        check_copied_spec_next_chunk_unit: (), 4, true;
        check_copied_spec_next_chunk_aligned_zst: AlignedZst, 4, false;
        check_copied_spec_next_chunk_bool: bool, 4, false;
        check_copied_spec_next_chunk_nonzero: NonZero<u8>, 4, false;
    }

    check_poked_chunk_n4! {
        check_copied_spec_next_chunk_array3: [u8; 3], false;
        check_copied_spec_next_chunk_padded: Padded, false;
        check_copied_spec_next_chunk_aligned_word: AlignedWord, false;
    }

    #[kani::proof]
    fn check_copied_spec_next_chunk_large_n1() {
        let backing = SymbolicSlice::<LargeElem>::any_valid();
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
            mem::forget(rem);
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
        kani::cover(len > 100, "large input slice");
    }

    #[kani::proof]
    fn check_copied_spec_next_chunk_distinct_u8() {
        let backing = SymbolicSlice::any_distinct_u8();
        let input = backing.as_slice();
        check_chunk::<_, 2>(input, true, |value, index| *value == input[index]);
        kani::cover(
            input.len() > 100 && input[0] != input[1],
            "distinct bytes consumed from a large input slice",
        );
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
        kani::cover(
            len > 100 && input[0] != input[1],
            "distinct padded items consumed from a large input slice",
        );
    }
}
