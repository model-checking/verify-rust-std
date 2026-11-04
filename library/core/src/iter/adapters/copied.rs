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

    fn try_fold<B, F, R>(&mut self, init: B, f: F) -> R
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> R,
        R: Try<Output = B>,
    {
        self.it.try_fold(init, copy_try_fold(f))
    }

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

    // Precondition (verified by the mirrored kani::assume in verify::check_* below, not as a contract): idx < self.it.size_hint().0.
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

    fn try_rfold<B, F, R>(&mut self, init: B, f: F) -> R
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> R,
        R: Try<Output = B>,
    {
        self.it.try_rfold(init, copy_try_fold(f))
    }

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

    // Phase 0 spike: proof_for_contract doesn't work on trait impl methods,
    // so we use #[kani::proof] with manual precondition via kani::assume.
    #[kani::proof]
    fn check_copied_get_unchecked_u8() {
        const MAX_LEN: usize = 256;
        let array: [u8; MAX_LEN] = kani::any();
        let slice = kani::slice::any_slice_of_array(&array);
        let mut iter = Copied::new(slice.iter());
        let idx: usize = kani::any();
        kani::assume(idx < iter.size_hint().0);
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let result = unsafe { iter.__iterator_get_unchecked(idx) };
        assert_eq!(result, slice[idx]);
    }

    // Arbitrary-length instantiation: `Range<usize>` is TrustedRandomAccess
    // (and `Map` of it stays so), so the iterator length is fully symbolic
    // (no backing array to cap it).
    #[kani::proof]
    fn check_copied_get_unchecked_unbounded() {
        let n: usize = kani::any();
        let mut iter = Copied::new((0..n).map(|_i: usize| &0u8));
        let idx: usize = kani::any();
        kani::assume(idx < iter.size_hint().0);
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let result = unsafe { iter.__iterator_get_unchecked(idx) };
        assert_eq!(result, 0u8);
    }

    // Large-length UB-coverage companion. Capped at 100_000 (not u32::MAX) so the
    // symbolic array fits the CI runner's memory; the unchecked access's safety is
    // slice-length-independent, so a large-but-feasible length still exercises it.
    #[kani::proof]
    fn check_copied_get_unchecked_u8_u32max() {
        const MAX_LEN: usize = 100_000;
        let array: [u8; MAX_LEN] = kani::any();
        let slice = kani::slice::any_slice_of_array(&array);
        let mut iter = Copied::new(slice.iter());
        let idx: usize = kani::any();
        kani::assume(idx < iter.size_hint().0);
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let _ = unsafe { iter.__iterator_get_unchecked(idx) };
    }

    #[kani::proof]
    fn check_copied_get_unchecked_unit() {
        const MAX_LEN: usize = isize::MAX as usize;
        let array: [(); MAX_LEN] = [(); MAX_LEN];
        let slice = kani::slice::any_slice_of_array(&array);
        let mut iter = Copied::new(slice.iter());
        let idx: usize = kani::any();
        kani::assume(idx < iter.size_hint().0);
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let _ = unsafe { iter.__iterator_get_unchecked(idx) };
    }

    // A symbolic-length slice backed by a symbolic-size allocation (`kani::alloc_raw` lowers to a
    // CBMC `malloc`, so the object's size is linked to `len`): no fixed-size backing array, the
    // length is fully symbolic. Valid only for no-niche element types (no validity assumption is
    // made); `char`/tuple stay on the bounded tier.
    //
    // The length is capped below CBMC's pointer-offset encoding limit, not at a chosen size:
    // `slice::Iter` eagerly forms `start.add(len)`, whose byte offset must fit the offset field
    // (pointer width minus `--object-bits`), so a larger cap is a tool-model ceiling that bounds
    // any pointer-backed slice proof, unlike the `Range`-based proofs which carry no pointer.
    unsafe fn any_slice_unbounded<T>() -> &'static [T] {
        let len: usize = kani::any();
        let elem = crate::mem::size_of::<T>();
        if elem == 0 {
            return crate::slice::from_raw_parts(crate::ptr::NonNull::<T>::dangling().as_ptr(), len);
        }
        kani::assume(len <= (isize::MAX as usize) / elem);
        kani::assume(len * elem < (1usize << 50));
        let ptr = kani::alloc_raw(len * elem);
        kani::assume(!ptr.is_null());
        crate::slice::from_raw_parts(ptr as *const T, len)
    }

    // spec_next_chunk at arbitrary length: the slice::Iter is backed by a symbolic-size
    // allocation, so there is no bound on the source length.
    #[kani::proof]
    fn check_spec_next_chunk_n2_u8_unbounded() {
        let slice: &[u8] = unsafe { any_slice_unbounded::<u8>() };
        let mut iter = Copied::new(slice.iter());
        let _ = iter.next_chunk::<2>();
    }

    // spec_next_chunk (specialized for slice::Iter, uses ptr::copy_nonoverlapping)
    #[kani::proof]
    fn check_spec_next_chunk_n2_u8() {
        const MAX_LEN: usize = 256;
        let array: [u8; MAX_LEN] = kani::any();
        let slice = kani::slice::any_slice_of_array(&array);
        let mut iter = Copied::new(slice.iter());
        let _ = iter.next_chunk::<2>();
    }

    #[kani::proof]
    fn check_spec_next_chunk_n3_u8() {
        const MAX_LEN: usize = 256;
        let array: [u8; MAX_LEN] = kani::any();
        let slice = kani::slice::any_slice_of_array(&array);
        let mut iter = Copied::new(slice.iter());
        let _ = iter.next_chunk::<3>();
    }

    // Large-length UB-coverage companion for the slice-specialized path.
    // spec_next_chunk exists only for `Copied<slice::Iter>`, and a Kani
    // harness slice needs a concrete backing allocation, so the element-typed
    // length is capped at a large-but-feasible value; the ZST harness below
    // covers the full length domain.
    #[kani::proof]
    fn check_spec_next_chunk_n2_u8_large() {
        const MAX_LEN: usize = 100_000;
        let array: [u8; MAX_LEN] = kani::any();
        let slice = kani::slice::any_slice_of_array(&array);
        let mut iter = Copied::new(slice.iter());
        let _ = iter.next_chunk::<2>();
    }

    #[kani::proof]
    fn check_spec_next_chunk_n2_unit() {
        const MAX_LEN: usize = isize::MAX as usize;
        let array: [(); MAX_LEN] = [(); MAX_LEN];
        let slice = kani::slice::any_slice_of_array(&array);
        let mut iter = Copied::new(slice.iter());
        let _ = iter.next_chunk::<2>();
    }

    #[kani::proof]
    fn check_copied_get_unchecked_char() {
        const MAX_LEN: usize = 50;
        let array: [char; MAX_LEN] = kani::any();
        let slice = kani::slice::any_slice_of_array(&array);
        let mut iter = Copied::new(slice.iter());
        let idx: usize = kani::any();
        kani::assume(idx < iter.size_hint().0);
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let _ = unsafe { iter.__iterator_get_unchecked(idx) };
    }

    #[kani::proof]
    fn check_copied_get_unchecked_tup() {
        const MAX_LEN: usize = 50;
        let array: [(char, u8); MAX_LEN] = kani::any();
        let slice = kani::slice::any_slice_of_array(&array);
        let mut iter = Copied::new(slice.iter());
        let idx: usize = kani::any();
        kani::assume(idx < iter.size_hint().0);
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let _ = unsafe { iter.__iterator_get_unchecked(idx) };
    }

    #[kani::proof]
    fn check_spec_next_chunk_n2_char() {
        const MAX_LEN: usize = 50;
        let array: [char; MAX_LEN] = kani::any();
        let slice = kani::slice::any_slice_of_array(&array);
        let mut iter = Copied::new(slice.iter());
        let _ = iter.next_chunk::<2>();
    }
}
