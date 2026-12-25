//! Defines the `IntoIter` owned iterator for arrays.

use crate::clone::TrivialClone;
use crate::mem::MaybeUninit;
use crate::num::NonZero;
use crate::ops::{IndexRange, NeverShortCircuit, Try};
use crate::{fmt, iter, ptr};

#[allow(private_bounds)]
trait PartialDrop {
    /// # Safety
    /// `self[alive]` are all initialized before the call,
    /// then are never used (without reinitializing them) after it.
    unsafe fn partial_drop(&mut self, alive: IndexRange);
}
impl<T> PartialDrop for [MaybeUninit<T>] {
    unsafe fn partial_drop(&mut self, alive: IndexRange) {
        // SAFETY: We know that all elements within `alive` are properly initialized.
        unsafe { self.get_unchecked_mut(alive).assume_init_drop() }
    }
}
impl<T, const N: usize> PartialDrop for [MaybeUninit<T>; N] {
    unsafe fn partial_drop(&mut self, alive: IndexRange) {
        let slice: &mut [MaybeUninit<T>] = self;
        // SAFETY: Initialized elements in the array are also initialized in the slice.
        unsafe { slice.partial_drop(alive) }
    }
}

/// The internals of a by-value array iterator.
///
/// The real `array::IntoIter<T, N>` stores a `PolymorphicIter<[MaybeUninit<T>, N]>`
/// which it unsizes to `PolymorphicIter<[MaybeUninit<T>]>` to iterate.
#[allow(private_bounds)]
pub(super) struct PolymorphicIter<DATA: ?Sized>
where
    DATA: PartialDrop,
{
    /// The elements in `data` that have not been yielded yet.
    ///
    /// Invariants:
    /// - `alive.end <= N`
    ///
    /// (And the `IndexRange` type requires `alive.start <= alive.end`.)
    alive: IndexRange,

    /// This is the array we are iterating over.
    ///
    /// Elements with index `i` where `alive.start <= i < alive.end` have not
    /// been yielded yet and are valid array entries. Elements with indices `i
    /// < alive.start` or `i >= alive.end` have been yielded already and must
    /// not be accessed anymore! Those dead elements might even be in a
    /// completely uninitialized state!
    ///
    /// So the invariants are:
    /// - `data[alive]` is alive (i.e. contains valid elements)
    /// - `data[..alive.start]` and `data[alive.end..]` are dead (i.e. the
    ///   elements were already read and must not be touched anymore!)
    data: DATA,
}

#[allow(private_bounds)]
impl<DATA: ?Sized> PolymorphicIter<DATA>
where
    DATA: PartialDrop,
{
    #[inline]
    pub(super) const fn len(&self) -> usize {
        self.alive.len()
    }
}

#[allow(private_bounds)]
impl<DATA: ?Sized> Drop for PolymorphicIter<DATA>
where
    DATA: PartialDrop,
{
    #[inline]
    fn drop(&mut self) {
        // SAFETY: by our type invariant `self.alive` is exactly the initialized
        // items, and this is drop so nothing can use the items afterwards.
        unsafe { self.data.partial_drop(self.alive.clone()) }
    }
}

impl<T, const N: usize> PolymorphicIter<[MaybeUninit<T>; N]> {
    #[inline]
    pub(super) const fn empty() -> Self {
        Self { alive: IndexRange::zero_to(0), data: [const { MaybeUninit::uninit() }; N] }
    }

    /// # Safety
    /// `data[alive]` are all initialized.
    #[inline]
    pub(super) const unsafe fn new_unchecked(alive: IndexRange, data: [MaybeUninit<T>; N]) -> Self {
        Self { alive, data }
    }
}

impl<T: Clone, const N: usize> Clone for PolymorphicIter<[MaybeUninit<T>; N]> {
    #[inline]
    fn clone(&self) -> Self {
        SpecPolymorphicIterClone::<N>::spec_clone(self)
    }
}

trait SpecPolymorphicIterClone<const N: usize> {
    fn spec_clone(
        this: &PolymorphicIter<[MaybeUninit<Self>; N]>,
    ) -> PolymorphicIter<[MaybeUninit<Self>; N]>
    where
        Self: Sized;
}

impl<T: Clone, const N: usize> SpecPolymorphicIterClone<N> for T {
    #[inline]
    default fn spec_clone(
        this: &PolymorphicIter<[MaybeUninit<Self>; N]>,
    ) -> PolymorphicIter<[MaybeUninit<Self>; N]> {
        // Note, we don't really need to match the exact same alive range, so
        // we can just clone into offset 0 regardless of where `self` is.
        let mut new = PolymorphicIter::<[MaybeUninit<T>; N]>::empty();

        fn clone_into_new<U: Clone>(
            source: &PolymorphicIter<[MaybeUninit<U>]>,
            target: &mut PolymorphicIter<[MaybeUninit<U>]>,
        ) {
            // Clone all alive elements.
            for (src, dst) in iter::zip(source.as_slice(), &mut target.data) {
                // Write a clone into the new array, then update its alive range.
                // If cloning panics, we'll correctly drop the previous items.
                dst.write(src.clone());
                // This addition cannot overflow as we're iterating a slice,
                // the length of which always fits in usize.
                target.alive = IndexRange::zero_to(target.alive.end() + 1);
            }
        }

        clone_into_new(this, &mut new);
        new
    }
}

impl<T: TrivialClone, const N: usize> SpecPolymorphicIterClone<N> for T {
    #[inline]
    fn spec_clone(
        this: &PolymorphicIter<[MaybeUninit<Self>; N]>,
    ) -> PolymorphicIter<[MaybeUninit<Self>; N]> {
        // Note, we don't really need to match the exact same alive range, so
        // we can just clone into offset 0 regardless of where `self` is.
        let mut new = PolymorphicIter::<[MaybeUninit<T>; N]>::empty();

        let len = this.alive.len();

        // SAFETY: These two allocations can not overlap since `new` is allocated
        // on the stack of this function.
        unsafe {
            ptr::copy_nonoverlapping(
                this.data.as_ptr().add(this.alive.start()),
                new.data.as_mut_ptr(),
                len,
            );
            new.alive = IndexRange::zero_to(len);
        }

        new
    }
}

impl<T> PolymorphicIter<[MaybeUninit<T>]> {
    #[inline]
    pub(super) fn as_slice(&self) -> &[T] {
        // SAFETY: We know that all elements within `alive` are properly initialized.
        unsafe {
            let slice = self.data.get_unchecked(self.alive.clone());
            slice.assume_init_ref()
        }
    }

    #[inline]
    #[rustc_const_unstable(feature = "const_iter", issue = "92476")]
    pub(super) const fn as_mut_slice(&mut self) -> &mut [T] {
        // SAFETY: We know that all elements within `alive` are properly initialized.
        unsafe {
            let slice = self.data.get_unchecked_mut(self.alive.clone());
            slice.assume_init_mut()
        }
    }
}

impl<T: fmt::Debug> fmt::Debug for PolymorphicIter<[MaybeUninit<T>]> {
    #[inline]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Only print the elements that were not yielded yet: we cannot
        // access the yielded elements anymore.
        f.debug_tuple("IntoIter").field(&self.as_slice()).finish()
    }
}

/// Iterator-equivalent methods.
///
/// We don't implement the actual iterator traits because we want to implement
/// things like `try_fold` that require `Self: Sized` (which we're not).
impl<T> PolymorphicIter<[MaybeUninit<T>]> {
    #[inline]
    pub(super) fn next(&mut self) -> Option<T> {
        // Get the next index from the front.
        //
        // Increasing `alive.start` by 1 maintains the invariant regarding
        // `alive`. However, due to this change, for a short time, the alive
        // zone is not `data[alive]` anymore, but `data[idx..alive.end]`.
        self.alive.next().map(|idx| {
            // Read the element from the array.
            // SAFETY: `idx` is an index into the former "alive" region of the
            // array. Reading this element means that `data[idx]` is regarded as
            // dead now (i.e. do not touch). As `idx` was the start of the
            // alive-zone, the alive zone is now `data[alive]` again, restoring
            // all invariants.
            unsafe { self.data.get_unchecked(idx).assume_init_read() }
        })
    }

    #[inline]
    pub(super) fn size_hint(&self) -> (usize, Option<usize>) {
        let len = self.len();
        (len, Some(len))
    }

    #[inline]
    pub(super) fn advance_by(&mut self, n: usize) -> Result<(), NonZero<usize>> {
        // This also moves the start, which marks them as conceptually "dropped",
        // so if anything goes bad then our drop impl won't double-free them.
        let range_to_drop = self.alive.take_prefix(n);
        let remaining = n - range_to_drop.len();

        // SAFETY: These elements are currently initialized, so it's fine to drop them.
        unsafe {
            let slice = self.data.get_unchecked_mut(range_to_drop);
            slice.assume_init_drop();
        }

        NonZero::new(remaining).map_or(Ok(()), Err)
    }

    #[inline]
    pub(super) fn fold<B>(&mut self, init: B, f: impl FnMut(B, T) -> B) -> B {
        self.try_fold(init, NeverShortCircuit::wrap_mut_2(f)).0
    }

    #[inline]
    pub(super) fn try_fold<B, F, R>(&mut self, init: B, mut f: F) -> R
    where
        F: FnMut(B, T) -> R,
        R: Try<Output = B>,
    {
        // `alive` is an `IndexRange`, not an arbitrary iterator, so we can
        // trust that its `try_fold` isn't going to do something weird like
        // call the fold-er multiple times for the same index.
        let data = &mut self.data;
        self.alive.try_fold(init, move |accum, idx| {
            // SAFETY: `idx` has been removed from the alive range, so we're not
            // going to drop it (even if `f` panics) and thus its ok to give
            // out ownership of that item to `f` to handle.
            let elem = unsafe { data.get_unchecked(idx).assume_init_read() };
            f(accum, elem)
        })
    }

    #[inline]
    pub(super) fn next_back(&mut self) -> Option<T> {
        // Get the next index from the back.
        //
        // Decreasing `alive.end` by 1 maintains the invariant regarding
        // `alive`. However, due to this change, for a short time, the alive
        // zone is not `data[alive]` anymore, but `data[alive.start..=idx]`.
        self.alive.next_back().map(|idx| {
            // Read the element from the array.
            // SAFETY: `idx` is an index into the former "alive" region of the
            // array. Reading this element means that `data[idx]` is regarded as
            // dead now (i.e. do not touch). As `idx` was the end of the
            // alive-zone, the alive zone is now `data[alive]` again, restoring
            // all invariants.
            unsafe { self.data.get_unchecked(idx).assume_init_read() }
        })
    }

    #[inline]
    pub(super) fn advance_back_by(&mut self, n: usize) -> Result<(), NonZero<usize>> {
        // This also moves the end, which marks them as conceptually "dropped",
        // so if anything goes bad then our drop impl won't double-free them.
        let range_to_drop = self.alive.take_suffix(n);
        let remaining = n - range_to_drop.len();

        // SAFETY: These elements are currently initialized, so it's fine to drop them.
        unsafe {
            let slice = self.data.get_unchecked_mut(range_to_drop);
            slice.assume_init_drop();
        }

        NonZero::new(remaining).map_or(Ok(()), Err)
    }

    #[inline]
    pub(super) fn rfold<B>(&mut self, init: B, f: impl FnMut(B, T) -> B) -> B {
        self.try_rfold(init, NeverShortCircuit::wrap_mut_2(f)).0
    }

    #[inline]
    pub(super) fn try_rfold<B, F, R>(&mut self, init: B, mut f: F) -> R
    where
        F: FnMut(B, T) -> R,
        R: Try<Output = B>,
    {
        // `alive` is an `IndexRange`, not an arbitrary iterator, so we can
        // trust that its `try_rfold` isn't going to do something weird like
        // call the fold-er multiple times for the same index.
        let data = &mut self.data;
        self.alive.try_rfold(init, move |accum, idx| {
            // SAFETY: `idx` has been removed from the alive range, so we're not
            // going to drop it (even if `f` panics) and thus its ok to give
            // out ownership of that item to `f` to handle.
            let elem = unsafe { data.get_unchecked(idx).assume_init_read() };
            f(accum, elem)
        })
    }
}

#[cfg(kani)]
impl<T> PolymorphicIter<[MaybeUninit<T>]> {
    #[inline(never)]
    fn kani_fold_step1<B, F: FnMut(B, T) -> B>(
        p: *const MaybeUninit<T>,
        i: usize,
        end: usize,
        acc: B,
        f: &mut F,
    ) -> (usize, B) {
        if i == end {
            return (i, acc);
        }
        // SAFETY: callers guarantee `start <= i < end <= self.data.len()`, so
        // slot `i` is initialized and no longer owned by `self.alive`.
        let elem = unsafe {
            crate::intrinsics::read_via_copy(
                crate::intrinsics::arith_offset(p, i as isize).cast::<T>(),
            )
        };
        (i.wrapping_add(1), f(acc, elem))
    }

    #[inline(never)]
    fn kani_fold_step2<B, F: FnMut(B, T) -> B>(
        p: *const MaybeUninit<T>,
        i: usize,
        end: usize,
        acc: B,
        f: &mut F,
    ) -> (usize, B) {
        let (i, acc) = Self::kani_fold_step1(p, i, end, acc, f);
        Self::kani_fold_step1(p, i, end, acc, f)
    }

    #[inline(never)]
    fn kani_fold_step4<B, F: FnMut(B, T) -> B>(
        p: *const MaybeUninit<T>,
        i: usize,
        end: usize,
        acc: B,
        f: &mut F,
    ) -> (usize, B) {
        let (i, acc) = Self::kani_fold_step2(p, i, end, acc, f);
        Self::kani_fold_step2(p, i, end, acc, f)
    }

    #[inline(never)]
    fn kani_fold_step8<B, F: FnMut(B, T) -> B>(
        p: *const MaybeUninit<T>,
        i: usize,
        end: usize,
        acc: B,
        f: &mut F,
    ) -> (usize, B) {
        let (i, acc) = Self::kani_fold_step4(p, i, end, acc, f);
        Self::kani_fold_step4(p, i, end, acc, f)
    }

    #[inline(never)]
    fn kani_fold_step16<B, F: FnMut(B, T) -> B>(
        p: *const MaybeUninit<T>,
        i: usize,
        end: usize,
        acc: B,
        f: &mut F,
    ) -> (usize, B) {
        let (i, acc) = Self::kani_fold_step8(p, i, end, acc, f);
        Self::kani_fold_step8(p, i, end, acc, f)
    }

    /// Loop-free exact stub for `PolymorphicIter::fold` on arrays of length `<= 32`
    /// (scoped via `#[kani::stub]` to `check_chars_advance_by_chunked` and the `n >= 32`
    /// safe-caller regression harnesses).
    ///
    /// Invokes the real caller closure `f` on every alive element `start..end` in order
    /// via a loop-free binary call DAG (`16 + 16 = 32` steps), never reading dead slots
    /// outside `start..end` and draining `self.alive` to `end..end` identically to real
    /// `PolymorphicIter::fold`. Any bug or `unreachable!()` inside the caller's `.map(..)`
    /// or `.sum()` closure executes directly and is caught by Kani. Required only because
    /// `PolymorphicIter::fold` calls `IndexRange::try_fold` (`kani#4893`), which CBMC
    /// rejects as an uncontracted loop nested inside `Chars::advance_by`'s contracted chunk
    /// loop (and whose automatic loop-assigns inference otherwise aliases `IndexRange::start`
    /// onto an uninitialized chunk temporary).
    pub(crate) fn kani_fold_arity32<B>(&mut self, acc: B, mut f: impl FnMut(B, T) -> B) -> B {
        let start = self.alive.start();
        let end = self.alive.end();
        assert!(start <= end && end <= self.data.len() && self.data.len() <= 32);
        // SAFETY: `end <= end <= self.data.len()`. Drains `self.alive` to `end..end`
        // identically to real `PolymorphicIter::fold`.
        self.alive = unsafe { IndexRange::new_unchecked(end, end) };
        let p = self.data.as_ptr();
        let (i, acc) = Self::kani_fold_step16(p, start, end, acc, &mut f);
        let (_, acc) = Self::kani_fold_step16(p, i, end, acc, &mut f);
        acc
    }
}

#[cfg(kani)]
impl super::IntoIter<(), 0> {
    /// Exhaustive full-range (`0..32`) refinement proof body for `PolymorphicIter::kani_fold_arity32`:
    /// proves bit-for-bit equality (both return value and drained `alive == 32..32`) against
    /// real `PolymorphicIter::fold` and `arr.into_iter().map(|i| i as u8).sum::<u8>()` across
    /// all `2^32` `[bool; 32]` arrays and all non-overflowing `init: u8` (zero `#[kani::unwind]`),
    /// as well as a general non-summation closure on `[u8; 32]` to verify closure fidelity.
    /// Invoked from `core::str::iter::verify_support::check_kani_fold_arity32_full_refinement`.
    pub(crate) fn kani_check_fold_arity32_full_refinement() {
        use crate::kani;
        let arr: [bool; 32] = kani::any();
        let init: u8 = kani::any();
        kani::assume(init <= u8::MAX - 32);

        // SAFETY: `[bool; 32]` and `[MaybeUninit<bool>; 32]` have identical layout.
        let data1: [MaybeUninit<bool>; 32] = unsafe { crate::intrinsics::transmute_unchecked(arr) };
        let data2: [MaybeUninit<bool>; 32] = unsafe { crate::intrinsics::transmute_unchecked(arr) };
        let mut real_iter =
            unsafe { PolymorphicIter::new_unchecked(IndexRange::zero_to(32), data1) };
        let mut stub_full =
            unsafe { PolymorphicIter::new_unchecked(IndexRange::zero_to(32), data2) };
        let real_slice: &mut PolymorphicIter<[MaybeUninit<bool>]> = &mut real_iter;
        let stub_full_slice: &mut PolymorphicIter<[MaybeUninit<bool>]> = &mut stub_full;

        let real_res = real_slice.fold(init, |acc, b| acc + (b as u8));
        let stub_full_res = stub_full_slice.kani_fold_arity32(init, |acc, b| acc + (b as u8));
        assert_eq!(real_res, stub_full_res);
        assert_eq!(real_iter.len(), 0);
        assert_eq!(stub_full.len(), 0);
        assert_eq!(real_iter.alive.start(), 32);
        assert_eq!(stub_full.alive.start(), 32);
        assert_eq!(real_iter.alive.end(), 32);
        assert_eq!(stub_full.alive.end(), 32);

        if init == 0 {
            let sum_res: u8 = arr.into_iter().map(|i| i as u8).sum::<u8>();
            assert_eq!(sum_res, stub_full_res);
        }

        // Also verify with a general non-commutative closure (`u8` shift/xor) over `[u8; 32]`.
        let bytes: [u8; 32] = kani::any();
        let seed: u32 = kani::any();
        let b1: [MaybeUninit<u8>; 32] = unsafe { crate::intrinsics::transmute_unchecked(bytes) };
        let b2: [MaybeUninit<u8>; 32] = unsafe { crate::intrinsics::transmute_unchecked(bytes) };
        let mut r_u8 = unsafe { PolymorphicIter::new_unchecked(IndexRange::zero_to(32), b1) };
        let mut s_u8 = unsafe { PolymorphicIter::new_unchecked(IndexRange::zero_to(32), b2) };
        let r_u8_slice: &mut PolymorphicIter<[MaybeUninit<u8>]> = &mut r_u8;
        let s_u8_slice: &mut PolymorphicIter<[MaybeUninit<u8>]> = &mut s_u8;
        let r_mix = r_u8_slice.fold(seed, |a, x| a.rotate_left(1) ^ (x as u32));
        let s_mix = s_u8_slice.kani_fold_arity32(seed, |a, x| a.rotate_left(1) ^ (x as u32));
        assert_eq!(r_mix, s_mix);
        assert_eq!(s_u8.len(), 0);

        let delta = stub_full_res - init;
        kani::cover(delta == 0, "fold_arity32 full all false");
        kani::cover(delta == 32, "fold_arity32 full all true");
        kani::cover(init == 0 && delta > 0 && delta < 32, "fold_arity32 full mixed sum");
    }

    /// Exhaustive subrange refinement proof body for `PolymorphicIter::kani_fold_arity32`:
    /// initializes ONLY the alive subrange `start..end` (leaving dead slots `0..start` and
    /// `end..32` genuinely `MaybeUninit::uninit()`), and proves exact closure execution and
    /// drained `alive == end..end` across all `0 <= start <= end <= 32`.
    /// Invoked from `core::str::iter::verify_support::check_kani_fold_arity32_subrange_refinement`.
    pub(crate) fn kani_check_fold_arity32_subrange_refinement() {
        use crate::kani;
        let arr: [u8; 32] = kani::any();
        let seed: u32 = kani::any();
        let start: usize = kani::any();
        let end: usize = kani::any();
        kani::assume(start <= end && end <= 32);

        let mut data: [MaybeUninit<u8>; 32] = [const { MaybeUninit::uninit() }; 32];
        let mut expected = seed;
        let mut idx = 0usize;
        while idx < 32 {
            if idx >= start && idx < end {
                data[idx] = MaybeUninit::new(arr[idx]);
                expected = expected.rotate_left(1) ^ (arr[idx] as u32);
            }
            idx += 1;
        }
        // SAFETY: `start <= end <= 32` and every element in `start..end` was initialized above.
        let alive = unsafe { IndexRange::new_unchecked(start, end) };
        let mut stub_sub = unsafe { PolymorphicIter::new_unchecked(alive, data) };
        let stub_sub_slice: &mut PolymorphicIter<[MaybeUninit<u8>]> = &mut stub_sub;
        let stub_sub_res =
            stub_sub_slice.kani_fold_arity32(seed, |a, x| a.rotate_left(1) ^ (x as u32));

        assert_eq!(stub_sub_res, expected);
        assert_eq!(stub_sub.len(), 0);
        assert_eq!(stub_sub.alive.start(), end);
        assert_eq!(stub_sub.alive.end(), end);

        kani::cover(start == end, "fold_arity32 empty range");
        kani::cover(start > 0 && end < 32 && start < end, "fold_arity32 proper subrange");
    }
}
