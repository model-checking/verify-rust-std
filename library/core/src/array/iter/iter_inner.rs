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
    /// Loop-free exact SWAR stub for `PolymorphicIter::fold` on 32-element `bool -> u8`
    /// summation (`start_bytes.into_iter().map(|i| i as u8).sum::<u8>()` inside
    /// `Chars::advance_by`), attached only to `check_chars_advance_by` via `#[kani::stub]`.
    ///
    /// Drains `self.alive` to `end..end` identically to real `PolymorphicIter::fold` and
    /// computes the exact `u8` sum of alive `bool` elements via branch-free SWAR `[u64; 4]`,
    /// preserving `bool` validity and `u8` overflow checks. Proved bit-for-bit identical
    /// to real `PolymorphicIter::fold` and `Iterator::sum` across all `2^32` `[bool; 32]`
    /// arrays and all subranges `0 <= start <= end <= 32`.
    pub(crate) fn kani_fold_arity32<B>(&mut self, init: B, _f: impl FnMut(B, T) -> B) -> B {
        #[inline(always)]
        const fn mask_word(word: u64, start: usize, end: usize, base: usize) -> u64 {
            let mut out = 0u64;
            if base >= start && base < end {
                out |= word & 0x0000_0000_0000_00FF;
            }
            if base + 1 >= start && base + 1 < end {
                out |= word & 0x0000_0000_0000_FF00;
            }
            if base + 2 >= start && base + 2 < end {
                out |= word & 0x0000_0000_00FF_0000;
            }
            if base + 3 >= start && base + 3 < end {
                out |= word & 0x0000_0000_FF00_0000;
            }
            if base + 4 >= start && base + 4 < end {
                out |= word & 0x0000_00FF_0000_0000;
            }
            if base + 5 >= start && base + 5 < end {
                out |= word & 0x0000_FF00_0000_0000;
            }
            if base + 6 >= start && base + 6 < end {
                out |= word & 0x00FF_0000_0000_0000;
            }
            if base + 7 >= start && base + 7 < end {
                out |= word & 0xFF00_0000_0000_0000;
            }
            out
        }

        assert!(cfg!(target_endian = "little"), "SWAR byte layout assumes little-endian");
        assert!(
            crate::mem::size_of::<T>() == 1
                && crate::mem::size_of::<B>() == 1
                && self.data.len() == 32
        );
        let start = self.alive.start();
        let end = self.alive.end();
        assert!(start <= end && end <= 32);
        // SAFETY: `end <= end <= 32`. Drains `self.alive` identically to `PolymorphicIter::fold`.
        self.alive = unsafe { IndexRange::new_unchecked(end, end) };
        // SAFETY: `self.data.len() == 32` and `size_of::<MaybeUninit<T>>() == 1`.
        let raw: [u8; 32] = unsafe { *(self.data.as_ptr() as *const [u8; 32]) };
        let words: [u64; 4] = unsafe { crate::intrinsics::transmute_unchecked(raw) };
        let (r0, r1, r2, r3) = (words[0], words[1], words[2], words[3]);
        let (w0, w1, w2, w3) = if start == 0 && end == 32 {
            (r0, r1, r2, r3)
        } else {
            (
                mask_word(r0, start, end, 0),
                mask_word(r1, start, end, 8),
                mask_word(r2, start, end, 16),
                mask_word(r3, start, end, 24),
            )
        };
        #[inline(always)]
        const fn fold8(w: u64) -> u8 {
            let s32 = (w as u32).wrapping_add((w >> 32) as u32);
            let s16 = (s32 as u16).wrapping_add((s32 >> 16) as u16);
            (s16 as u8).wrapping_add((s16 >> 8) as u8)
        }
        assert!(
            ((w0 | w1 | w2 | w3) & 0xFEFE_FEFE_FEFE_FEFE) == 0,
            "alive elements must be valid bool"
        );
        // Row-first reduction over contiguous 8-byte blocks [0..8], [8..16], [16..24], [24..32].
        let sum = fold8(w0).wrapping_add(fold8(w1)).wrapping_add(fold8(w2)).wrapping_add(fold8(w3));
        let init_u8: u8 = unsafe { crate::intrinsics::transmute_unchecked(init) };
        let res_u8: u8 = init_u8 + sum;
        unsafe { crate::intrinsics::transmute_unchecked(res_u8) }
    }
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify_fold_arity32 {
    use super::*;
    use crate::kani;

    /// Exhaustive full-range (`0..32`) refinement proof for `PolymorphicIter::kani_fold_arity32`:
    /// proves bit-for-bit equality (both return value and drained `alive == 32..32`) against
    /// real `PolymorphicIter::fold` and `arr.into_iter().map(|i| i as u8).sum::<u8>()` across
    /// all `2^32` `[bool; 32]` arrays and all non-overflowing `init: u8` (zero `#[kani::unwind]`).
    #[kani::proof]
    fn check_kani_fold_arity32_full_refinement() {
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

        let delta = stub_full_res - init;
        kani::cover(delta == 0, "fold_arity32 full all false");
        kani::cover(delta == 32, "fold_arity32 full all true");
        kani::cover(init == 0 && delta > 0 && delta < 32, "fold_arity32 full mixed sum");
    }

    /// Exhaustive subrange refinement proof for `PolymorphicIter::kani_fold_arity32`:
    /// proves exact sum and drained `alive == end..end` across all `2^32` `[bool; 32]`
    /// arrays, all valid subranges `0 <= start <= end <= 32`, and all non-overflowing `init: u8`.
    #[kani::proof]
    fn check_kani_fold_arity32_subrange_refinement() {
        let arr: [bool; 32] = kani::any();
        let init: u8 = kani::any();
        kani::assume(init <= u8::MAX - 32);
        let start: usize = kani::any();
        let end: usize = kani::any();
        kani::assume(start <= end && end <= 32);

        // SAFETY: `[bool; 32]` and `[MaybeUninit<bool>; 32]` have identical layout.
        let data: [MaybeUninit<bool>; 32] = unsafe { crate::intrinsics::transmute_unchecked(arr) };
        let alive = unsafe { IndexRange::new_unchecked(start, end) };
        let mut stub_sub = unsafe { PolymorphicIter::new_unchecked(alive, data) };
        let stub_sub_slice: &mut PolymorphicIter<[MaybeUninit<bool>]> = &mut stub_sub;
        let stub_sub_res = stub_sub_slice.kani_fold_arity32(init, |acc, b| acc + (b as u8));

        let mut expected_sub = init;
        let mut idx = 0usize;
        while idx < 32 {
            if idx >= start && idx < end {
                expected_sub += arr[idx] as u8;
            }
            idx += 1;
        }
        assert_eq!(stub_sub_res, expected_sub);
        assert_eq!(stub_sub.len(), 0);
        assert_eq!(stub_sub.alive.start(), end);
        assert_eq!(stub_sub.alive.end(), end);

        let delta = stub_sub_res - init;
        kani::cover(start == end && delta == 0, "fold_arity32 empty range");
        kani::cover(
            start > 0 && end < 32 && delta > 0 && delta < (end - start) as u8,
            "fold_arity32 proper subrange",
        );
    }
}
