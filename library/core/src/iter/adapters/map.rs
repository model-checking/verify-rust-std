use safety::requires;

use crate::fmt;
use crate::iter::adapters::zip::try_get_unchecked;
use crate::iter::adapters::{SourceIter, TrustedRandomAccess, TrustedRandomAccessNoCoerce};
use crate::iter::{FusedIterator, InPlaceIterable, TrustedFused, TrustedLen};
#[cfg(kani)]
use crate::kani;
use crate::num::NonZero;
use crate::ops::Try;

/// An iterator that maps the values of `iter` with `f`.
///
/// This `struct` is created by the [`map`] method on [`Iterator`]. See its
/// documentation for more.
///
/// [`map`]: Iterator::map
/// [`Iterator`]: trait.Iterator.html
///
/// # Notes about side effects
///
/// The [`map`] iterator implements [`DoubleEndedIterator`], meaning that
/// you can also [`map`] backwards:
///
/// ```rust
/// let v: Vec<i32> = [1, 2, 3].into_iter().map(|x| x + 1).rev().collect();
///
/// assert_eq!(v, [4, 3, 2]);
/// ```
///
/// [`DoubleEndedIterator`]: trait.DoubleEndedIterator.html
///
/// But if your closure has state, iterating backwards may act in a way you do
/// not expect. Let's go through an example. First, in the forward direction:
///
/// ```rust
/// let mut c = 0;
///
/// for pair in ['a', 'b', 'c'].into_iter()
///                                .map(|letter| { c += 1; (letter, c) }) {
///     println!("{pair:?}");
/// }
/// ```
///
/// This will print `('a', 1), ('b', 2), ('c', 3)`.
///
/// Now consider this twist where we add a call to `rev`. This version will
/// print `('c', 1), ('b', 2), ('a', 3)`. Note that the letters are reversed,
/// but the values of the counter still go in order. This is because `map()` is
/// still being called lazily on each item, but we are popping items off the
/// back of the vector now, instead of shifting them from the front.
///
/// ```rust
/// let mut c = 0;
///
/// for pair in ['a', 'b', 'c'].into_iter()
///                                .map(|letter| { c += 1; (letter, c) })
///                                .rev() {
///     println!("{pair:?}");
/// }
/// ```
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[stable(feature = "rust1", since = "1.0.0")]
#[derive(Clone)]
pub struct Map<I, F> {
    // Used for `SplitWhitespace` and `SplitAsciiWhitespace` `as_str` methods
    pub(crate) iter: I,
    f: F,
}

impl<I, F> Map<I, F> {
    pub(in crate::iter) const fn new(iter: I, f: F) -> Map<I, F> {
        Map { iter, f }
    }

    pub(crate) fn into_inner(self) -> I {
        self.iter
    }

    #[cfg(kani)]
    #[rustc_force_inline]
    pub(super) fn kani_inner(&self) -> &I {
        &self.iter
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<I: fmt::Debug, F> fmt::Debug for Map<I, F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Map").field("iter", &self.iter).finish()
    }
}

fn map_fold<T, B, Acc>(
    mut f: impl FnMut(T) -> B,
    mut g: impl FnMut(Acc, B) -> Acc,
) -> impl FnMut(Acc, T) -> Acc {
    move |acc, elt| g(acc, f(elt))
}

fn map_try_fold<'a, T, B, Acc, R>(
    f: &'a mut impl FnMut(T) -> B,
    mut g: impl FnMut(Acc, B) -> R + 'a,
) -> impl FnMut(Acc, T) -> R + 'a {
    move |acc, elt| g(acc, f(elt))
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<B, I: Iterator, F> Iterator for Map<I, F>
where
    F: FnMut(I::Item) -> B,
{
    type Item = B;

    #[inline]
    fn next(&mut self) -> Option<B> {
        self.iter.next().map(&mut self.f)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.iter.size_hint()
    }

    #[inline]
    fn try_fold<Acc, G, R>(&mut self, init: Acc, g: G) -> R
    where
        Self: Sized,
        G: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        self.iter.try_fold(init, map_try_fold(&mut self.f, g))
    }

    #[inline]
    fn fold<Acc, G>(self, init: Acc, g: G) -> Acc
    where
        G: FnMut(Acc, Self::Item) -> Acc,
    {
        self.iter.fold(init, map_fold(self.f, g))
    }

    #[inline]
    #[requires(idx < self.iter.size_hint().0)]
    #[cfg_attr(kani, kani::modifies(self))]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> B
    where
        Self: TrustedRandomAccessNoCoerce,
    {
        // SAFETY: the caller must uphold the contract for
        // `Iterator::__iterator_get_unchecked`.
        unsafe { (self.f)(try_get_unchecked(&mut self.iter, idx)) }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<B, I: DoubleEndedIterator, F> DoubleEndedIterator for Map<I, F>
where
    F: FnMut(I::Item) -> B,
{
    #[inline]
    fn next_back(&mut self) -> Option<B> {
        self.iter.next_back().map(&mut self.f)
    }

    #[inline]
    fn try_rfold<Acc, G, R>(&mut self, init: Acc, g: G) -> R
    where
        Self: Sized,
        G: FnMut(Acc, Self::Item) -> R,
        R: Try<Output = Acc>,
    {
        self.iter.try_rfold(init, map_try_fold(&mut self.f, g))
    }

    #[inline]
    fn rfold<Acc, G>(self, init: Acc, g: G) -> Acc
    where
        G: FnMut(Acc, Self::Item) -> Acc,
    {
        self.iter.rfold(init, map_fold(self.f, g))
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<B, I: ExactSizeIterator, F> ExactSizeIterator for Map<I, F>
where
    F: FnMut(I::Item) -> B,
{
    fn len(&self) -> usize {
        self.iter.len()
    }

    fn is_empty(&self) -> bool {
        self.iter.is_empty()
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl<B, I: FusedIterator, F> FusedIterator for Map<I, F> where F: FnMut(I::Item) -> B {}

#[unstable(issue = "none", feature = "trusted_fused")]
unsafe impl<I: TrustedFused, F> TrustedFused for Map<I, F> {}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<B, I, F> TrustedLen for Map<I, F>
where
    I: TrustedLen,
    F: FnMut(I::Item) -> B,
{
}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<I, F> TrustedRandomAccess for Map<I, F> where I: TrustedRandomAccess {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<I, F> TrustedRandomAccessNoCoerce for Map<I, F>
where
    I: TrustedRandomAccessNoCoerce,
{
    const MAY_HAVE_SIDE_EFFECT: bool = true;
}

#[unstable(issue = "none", feature = "inplace_iteration")]
unsafe impl<I, F> SourceIter for Map<I, F>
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
unsafe impl<I: InPlaceIterable, F> InPlaceIterable for Map<I, F> {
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
        SymbolicSlice, TrackedDrop, TrackedDropNoNiche, ValidFill,
    };
    use crate::slice;

    type MapFn<T> = for<'a> fn(&'a T) -> T;

    struct CountCalls<T> {
        calls: usize,
        project: MapFn<T>,
    }

    impl<T> CountCalls<T> {
        fn new(project: MapFn<T>) -> Self {
            Self { calls: 0, project }
        }
    }

    impl<'a, T> FnOnce<(&'a T,)> for CountCalls<T> {
        type Output = T;

        extern "rust-call" fn call_once(mut self, args: (&'a T,)) -> T {
            self.call_mut(args)
        }
    }

    impl<'a, T> FnMut<(&'a T,)> for CountCalls<T> {
        extern "rust-call" fn call_mut(&mut self, (value,): (&'a T,)) -> T {
            self.calls += 1;
            (self.project)(value)
        }
    }

    macro_rules! check_map {
        ($name:ident, $ty:ty, $fill:expr) => {
            #[kani::proof_for_contract(
                <Map<slice::Iter<'static, $ty>, CountCalls<$ty>> as Iterator>::__iterator_get_unchecked
            )]
            fn $name() {
                type Adapter<'a> = Map<slice::Iter<'a, $ty>, CountCalls<$ty>>;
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

                let mut iter: Adapter<'_> =
                    backing.as_slice().iter().map(CountCalls::new(<$ty>::clone));
                let size = iter.size_hint();
                // SAFETY: The selected index is in bounds and this is the only access.
                let value = unsafe { <Adapter<'_> as Iterator>::__iterator_get_unchecked(&mut iter, idx) };
                assert!(value.witness(byte) == witness);
                assert_eq!(iter.f.calls, 1);
                assert_eq!(iter.size_hint(), size);
                kani::cover(idx == 0, "first element");
                kani::cover(idx == len - 1, "last element");
                kani::cover(len > 100 && idx > 0 && idx < len - 1, "large slice interior");
            }
        };
    }

    check_map!(check_map_get_unchecked_unit, (), 0);
    check_map!(check_map_get_unchecked_aligned_zst, AlignedZst, 0);
    check_map!(check_map_get_unchecked_u8, u8, 0);
    check_map!(check_map_get_unchecked_bool, bool, 0);
    check_map!(check_map_get_unchecked_nonzero, NonZero<u8>, 1);
    check_map!(check_map_get_unchecked_array, [u8; 3], 0);
    check_map!(check_map_get_unchecked_padded, Padded, 0);
    check_map!(check_map_get_unchecked_aligned_word, AlignedWord, 0);
    check_map!(check_map_get_unchecked_tracked_drop, TrackedDrop, 1);
    check_map!(check_map_get_unchecked_drop_no_niche, TrackedDropNoNiche, 0);

    #[kani::proof_for_contract(
        <Map<slice::Iter<'static, LargeElem>, CountCalls<LargeElem>> as Iterator>::__iterator_get_unchecked
    )]
    fn check_map_get_unchecked_large() {
        // SAFETY: The all-zero representation is valid for LargeElem.
        let backing = unsafe { SymbolicSlice::<LargeElem>::any_filled(0) };
        let len = backing.as_slice().len();
        let idx: usize = kani::any_where(|idx| *idx < len);
        let mut iter = backing.as_slice().iter().map(CountCalls::new(LargeElem::clone));

        // SAFETY: The selected index is in bounds and this is the only access.
        let out = unsafe { iter.__iterator_get_unchecked(idx) };
        assert!(out.head == 0 && out.tail == 0);
        assert_eq!(iter.f.calls, 1);
        assert_eq!(iter.size_hint(), (len, Some(len)));
        kani::cover(idx == 0, "first element");
        kani::cover(idx == len - 1, "last element");
        kani::cover(len > 100 && idx > 0 && idx < len - 1, "large slice interior");
    }

    // Spell out MapFn<u8> in this path because Kani resolves the attribute itself.
    #[kani::proof_for_contract(
        <Map<slice::Iter<'static, u8>, for<'a> fn(&'a u8) -> u8> as Iterator>::__iterator_get_unchecked
    )]
    fn check_map_get_unchecked_fn_pointer() {
        type Adapter<'a> = Map<slice::Iter<'a, u8>, MapFn<u8>>;
        let mut backing = unsafe { SymbolicSlice::<u8>::any_filled(0) };
        let len = backing.as_slice().len();
        let idx: usize = kani::any();
        kani::assume(idx < len);
        let expected: u8 = kani::any();
        backing.poke(idx, expected);

        let project: MapFn<u8> = |value| !*value;
        let mut iter: Adapter<'_> = backing.as_slice().iter().map(project);
        let value = unsafe { <Adapter<'_> as Iterator>::__iterator_get_unchecked(&mut iter, idx) };
        assert_eq!(value, !expected);
        assert_eq!(iter.size_hint(), (len, Some(len)));
        kani::cover(len > 100 && idx == len - 1, "function pointer on a large slice");
    }

    #[kani::proof_for_contract(
        <Map<SideEffectSliceIter<'static, u8>, CountCalls<u8>> as Iterator>::__iterator_get_unchecked
    )]
    fn check_map_get_unchecked_side_effect() {
        type Adapter<'a> = Map<SideEffectSliceIter<'a, u8>, CountCalls<u8>>;
        let mut backing = unsafe { SymbolicSlice::<u8>::any_filled(0) };
        let len = backing.as_slice().len();
        let idx: usize = kani::any();
        kani::assume(idx < len);
        let expected: u8 = kani::any();
        backing.poke(idx, expected);

        let project = CountCalls::new(|value: &u8| !*value);
        let mut iter: Adapter<'_> = SideEffectSliceIter::new(backing.as_slice()).map(project);
        let size = iter.size_hint();
        let value = unsafe { <Adapter<'_> as Iterator>::__iterator_get_unchecked(&mut iter, idx) };
        assert_eq!(value, !expected);
        assert_eq!(iter.f.calls, 1);
        assert_eq!(iter.iter.kani_effect_count(), 1);
        assert_eq!(iter.size_hint(), size);
        kani::cover(len > 100 && idx > 0, "projection and source effects on a large slice");
    }
}
