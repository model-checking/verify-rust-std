use core::iter::{Copied, Rev, TrustedLen};
use core::slice;

use super::{Drain, VecDeque};
use crate::alloc::Allocator;
#[cfg(not(test))]
use crate::vec;

// Specialization trait used for VecDeque::extend
pub(super) trait SpecExtend<T, I> {
    fn spec_extend(&mut self, iter: I);
}

impl<T, I, A: Allocator> SpecExtend<T, I> for VecDeque<T, A>
where
    I: Iterator<Item = T>,
{
    default fn spec_extend(&mut self, mut iter: I) {
        // This function should be the moral equivalent of:
        //
        // for item in iter {
        //     self.push_back(item);
        // }

        while let Some(element) = iter.next() {
            let (lower, _) = iter.size_hint();
            self.reserve(lower.saturating_add(1));

            // SAFETY: We just reserved space for at least one element.
            unsafe { self.push_unchecked(element) };

            // Inner loop to avoid repeatedly calling `reserve`.
            while self.len < self.capacity() {
                let Some(element) = iter.next() else {
                    return;
                };
                // SAFETY: The loop condition guarantees that `self.len() < self.capacity()`.
                unsafe { self.push_unchecked(element) };
            }
        }
    }
}

impl<T, I, A: Allocator> SpecExtend<T, I> for VecDeque<T, A>
where
    I: TrustedLen<Item = T>,
{
    default fn spec_extend(&mut self, iter: I) {
        // This is the case for a TrustedLen iterator.
        let (low, high) = iter.size_hint();
        if let Some(additional) = high {
            debug_assert_eq!(
                low,
                additional,
                "TrustedLen iterator's size hint is not exact: {:?}",
                (low, high)
            );
            self.reserve(additional);

            // ignore-tidy-undocumented-unsafe
            let written = unsafe {
                self.write_iter_wrapping(self.to_wrapped_index(self.len), iter, additional)
            };

            debug_assert_eq!(
                additional, written,
                "The number of items written to VecDeque doesn't match the TrustedLen size hint"
            );
        } else {
            // Per TrustedLen contract a `None` upper bound means that the iterator length
            // truly exceeds usize::MAX, which would eventually lead to a capacity overflow anyway.
            // Since the other branch already panics eagerly (via `reserve()`) we do the same here.
            // This avoids additional codegen for a fallback code path which would eventually
            // panic anyway.
            panic!("capacity overflow");
        }
    }
}

#[cfg(not(test))]
impl<T, A1: Allocator, A2: Allocator> SpecExtend<T, vec::IntoIter<T, A2>> for VecDeque<T, A1> {
    fn spec_extend(&mut self, iterator: vec::IntoIter<T, A2>) {
        let slice = iterator.as_slice();
        self.reserve(slice.len());

        // ignore-tidy-undocumented-unsafe
        unsafe {
            self.copy_slice(self.to_wrapped_index(self.len), slice);
        }
        self.len += slice.len();
        iterator.forget_remaining_elements_and_dealloc();
    }
}

impl<'a, T: 'a, I, A: Allocator> SpecExtend<&'a T, I> for VecDeque<T, A>
where
    I: Iterator<Item = &'a T>,
    T: Copy,
{
    default fn spec_extend(&mut self, iterator: I) {
        self.spec_extend(iterator.copied())
    }
}

impl<'a, T: 'a, A: Allocator> SpecExtend<&'a T, slice::Iter<'a, T>> for VecDeque<T, A>
where
    T: Copy,
{
    fn spec_extend(&mut self, iterator: slice::Iter<'a, T>) {
        let slice = iterator.as_slice();
        self.reserve(slice.len());

        // ignore-tidy-undocumented-unsafe
        unsafe {
            self.copy_slice(self.to_wrapped_index(self.len), slice);
        }
        self.len += slice.len();
    }
}

// Specialization trait used for VecDeque::extend_front
pub(super) trait SpecExtendFront<T, I> {
    #[track_caller]
    fn spec_extend_front(&mut self, iter: I);
}

impl<T, I, A: Allocator> SpecExtendFront<T, I> for VecDeque<T, A>
where
    I: Iterator<Item = T>,
{
    #[track_caller]
    default fn spec_extend_front(&mut self, mut iter: I) {
        // This function should be the moral equivalent of:
        //
        // for item in iter {
        //     self.push_front(item);
        // }

        while let Some(element) = iter.next() {
            let (lower, _) = iter.size_hint();
            self.reserve(lower.saturating_add(1));

            // SAFETY: We just reserved space for at least one element.
            unsafe { self.push_front_unchecked(element) };

            // Inner loop to avoid repeatedly calling `reserve`.
            while self.len < self.capacity() {
                let Some(element) = iter.next() else {
                    return;
                };
                // SAFETY: The loop condition guarantees that `self.len() < self.capacity()`.
                unsafe { self.push_front_unchecked(element) };
            }
        }
    }
}

#[cfg(not(test))]
impl<T, A1: Allocator, A2: Allocator> SpecExtendFront<T, vec::IntoIter<T, A2>> for VecDeque<T, A1> {
    #[track_caller]
    fn spec_extend_front(&mut self, iterator: vec::IntoIter<T, A2>) {
        let slice = iterator.as_slice();
        self.reserve(slice.len());
        // SAFETY: `slice.len()` space was just reserved and elements in the slice are forgotten after this call
        unsafe { prepend_reversed(self, slice) };
        iterator.forget_remaining_elements_and_dealloc();
    }
}

#[cfg(not(test))]
impl<T, A1: Allocator, A2: Allocator> SpecExtendFront<T, Rev<vec::IntoIter<T, A2>>>
    for VecDeque<T, A1>
{
    #[track_caller]
    fn spec_extend_front(&mut self, iterator: Rev<vec::IntoIter<T, A2>>) {
        let iterator = iterator.into_inner();
        let slice = iterator.as_slice();
        self.reserve(slice.len());
        // SAFETY: `slice.len()` space was just reserved and elements in the slice are forgotten after this call
        unsafe { prepend(self, slice) };
        iterator.forget_remaining_elements_and_dealloc();
    }
}

impl<'a, T, A: Allocator> SpecExtendFront<T, Copied<slice::Iter<'a, T>>> for VecDeque<T, A>
where
    Copied<slice::Iter<'a, T>>: Iterator<Item = T>,
{
    #[track_caller]
    fn spec_extend_front(&mut self, iter: Copied<slice::Iter<'a, T>>) {
        let slice = iter.into_inner().as_slice();
        self.reserve(slice.len());
        // SAFETY: `slice.len()` space was just reserved and T is Copy because Copied<slice::Iter<'a, T>> is Iterator
        unsafe { prepend_reversed(self, slice) };
    }
}

impl<'a, T, A: Allocator> SpecExtendFront<T, Rev<Copied<slice::Iter<'a, T>>>> for VecDeque<T, A>
where
    Rev<Copied<slice::Iter<'a, T>>>: Iterator<Item = T>,
{
    #[track_caller]
    fn spec_extend_front(&mut self, iter: Rev<Copied<slice::Iter<'a, T>>>) {
        let slice = iter.into_inner().into_inner().as_slice();
        self.reserve(slice.len());
        // SAFETY: `slice.len()` space was just reserved and T is Copy because Rev<Copied<slice::Iter<'a, T>>> is Iterator
        unsafe { prepend(self, slice) };
    }
}

impl<'a, T, A1: Allocator, A2: Allocator> SpecExtendFront<T, Drain<'a, T, A2>> for VecDeque<T, A1> {
    #[track_caller]
    fn spec_extend_front(&mut self, mut iter: Drain<'a, T, A2>) {
        if iter.remaining == 0 {
            return;
        }

        self.reserve(iter.remaining);

        // SAFETY: iter.remaining != 0.
        let (left, right) = unsafe { iter.as_slices() };
        // SAFETY:
        // - `iter.remaining` space was reserved, `iter.remaining == left.len() + right.len()`.
        // - The elements in `left` and `right` are forgotten after these calls.
        unsafe {
            prepend_reversed(self, &*left);
            prepend_reversed(self, &*right)
        };

        iter.idx += iter.remaining;
        iter.remaining = 0;
    }
}

impl<'a, T, A1: Allocator, A2: Allocator> SpecExtendFront<T, Rev<Drain<'a, T, A2>>>
    for VecDeque<T, A1>
{
    #[track_caller]
    fn spec_extend_front(&mut self, iter: Rev<Drain<'a, T, A2>>) {
        let mut iter = iter.into_inner();

        if iter.remaining == 0 {
            return;
        }

        self.reserve(iter.remaining);

        // SAFETY: iter.remaining != 0.
        let (left, right) = unsafe { iter.as_slices() };
        // SAFETY:
        // - `iter.remaining` space was reserved, `iter.remaining == left.len() + right.len()`.
        // - The elements in `left` and `right` are forgotten after these calls.
        unsafe {
            prepend(self, &*right);
            prepend(self, &*left);
        }

        iter.idx += iter.remaining;
        iter.remaining = 0;
    }
}

/// Prepends elements of `slice` to `deque` using a copy.
///
/// # Safety
///
/// - `deque` must have space for `slice.len()` new elements.
/// - Elements of `slice` will be copied into the deque, make sure to forget the elements if `T` is not `Copy`.
unsafe fn prepend<T, A: Allocator>(deque: &mut VecDeque<T, A>, slice: &[T]) {
    // SAFETY: Upheld by caller.
    unsafe {
        deque.head = deque.wrap_sub(deque.head, slice.len());
        deque.copy_slice(deque.head, slice);
        deque.len += slice.len();
    }
}

/// Prepends elements of `slice` to `deque` in reverse order using a copy.
///
/// # Safety
///
/// - `deque` must have space for `slice.len()` new elements.
/// - Elements of `slice` will be copied into the deque, make sure to forget the elements if `T` is not `Copy`.
unsafe fn prepend_reversed<T, A: Allocator>(deque: &mut VecDeque<T, A>, slice: &[T]) {
    // SAFETY: Upheld by caller.
    unsafe {
        deque.head = deque.wrap_sub(deque.head, slice.len());
        deque.copy_slice_reversed(deque.head, slice);
        deque.len += slice.len();
    }
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
pub(super) mod verify_ch25_kani {
    use core::iter::{ByRefSized, Enumerate, RepeatWith, Take};
    use core::kani;
    use core::marker::PhantomData;
    use core::mem::SizedTypeProperties;
    use core::num::NonZero;
    use core::sync::atomic::{AtomicPtr, Ordering};

    use super::super::{VecDeque, WrappedIndex};
    use crate::alloc::{Allocator, Global};
    use crate::raw_vec::RawVec;

    /// Harness-private pointer to the `VecDeque<T>` under verification (distinct non-zero
    /// sentinel per `kani#5088`), stored strictly inside `#[cfg(kani)]` harness helpers in
    /// this module (never touched by shipped `VecDeque` methods and never read inside any
    /// `#[kani::loop_invariant]`). Read once before the `EnumerateLoopFold::fold` loop to
    /// identify which captured closure word is `&mut VecDeque` via plain pointer equality.
    static ACTIVE_DEQUE_PTR: AtomicPtr<u8> =
        AtomicPtr::new(core::ptr::without_provenance_mut(0x10));

    /// Maximum single-object allocation in bytes permitted under CBMC `--object-bits 12`.
    /// With 12 object-ID bits on 64-bit targets, CBMC reserves 52 offset bits (51 signed bits),
    /// so `isize::MAX as usize >> 12` is the largest allocation size CBMC's memory model admits.
    const MAX_CBMC_ALLOC_BYTES: usize = (isize::MAX as usize) >> 12;

    /// Cover witnesses cap buffer capacity (and total bytes) so CBMC does not
    /// exhaust memory while formatting witness traces (`kani#4905`); all proofs
    /// remain 100% unbounded up to `MAX_CBMC_ALLOC_BYTES` (or `usize::MAX` for ZSTs).
    const WITNESS_CAP: usize = 64;
    const WITNESS_MAX_BYTES: usize = 1 << 16;

    fn witness_ok<T>(cap: usize) -> bool {
        if T::IS_ZST {
            true
        } else if size_of::<T>() > 1024 {
            cap <= 8
        } else {
            cap <= WITNESS_CAP && cap.saturating_mul(size_of::<T>()) <= WITNESS_MAX_BYTES
        }
    }

    /// Over-aligned zero-sized element shape (`size == 0`, `align == 16`).
    #[repr(align(16))]
    #[derive(Copy, Clone, PartialEq, Eq)]
    struct Align16Zst;

    impl kani::Arbitrary for Align16Zst {
        fn any() -> Self {
            Align16Zst
        }
    }

    /// Over-aligned non-ZST element shape (`size == 16`, `align == 16`).
    #[repr(align(16))]
    #[derive(Copy, Clone, PartialEq, Eq)]
    struct Align16(u8);

    impl kani::Arbitrary for Align16 {
        fn any() -> Self {
            Align16(kani::any())
        }
    }

    /// Large element shape (`size == 2048 > 1024`, `align == 1`) exercising the
    /// `RawVecInner::MIN_NON_ZERO_CAP == 1` branch (`#734`).
    #[repr(C)]
    #[derive(Copy, Clone, PartialEq, Eq)]
    struct LargeElem {
        tag: u8,
        pad: [u8; 2047],
    }

    impl kani::Arbitrary for LargeElem {
        fn any() -> Self {
            Self { tag: kani::any(), pad: [0; 2047] }
        }
    }

    /// Needs-drop element shape (`size == 1`, `align == 1`, `needs_drop == true`).
    struct TrackDrop(u8);

    impl Drop for TrackDrop {
        fn drop(&mut self) {
            self.0 = 0;
        }
    }

    impl kani::Arbitrary for TrackDrop {
        fn any() -> Self {
            TrackDrop(kani::any())
        }
    }

    /// Unbounded symbolic iterator yielding `actual` arbitrary `T` items, reporting
    /// `size_hint() == (lower, Some(upper))` with `lower <= actual <= upper`.
    /// Implements O(1) `advance_by` and `nth` so `ByRefSized(&mut iter).take(k)` and
    /// `Enumerate::nth` advance without loops.
    struct SymbolicIter<T> {
        actual: usize,
        lower: usize,
        upper: usize,
        _marker: PhantomData<T>,
    }

    impl<T> SymbolicIter<T> {
        fn new(lower: usize, actual: usize, upper: usize) -> Self {
            assert!(lower <= actual && actual <= upper);
            Self { actual, lower, upper, _marker: PhantomData }
        }
    }

    impl<T: kani::Arbitrary> Iterator for SymbolicIter<T> {
        type Item = T;

        fn next(&mut self) -> Option<T> {
            if self.actual == 0 {
                self.lower = 0;
                self.upper = 0;
                None
            } else {
                self.actual -= 1;
                self.lower = self.lower.saturating_sub(1);
                self.upper = self.upper.saturating_sub(1);
                Some(kani::any())
            }
        }

        fn size_hint(&self) -> (usize, Option<usize>) {
            (self.lower, Some(self.upper))
        }

        fn advance_by(&mut self, n: usize) -> Result<(), NonZero<usize>> {
            let step = self.actual.min(n);
            self.actual -= step;
            self.lower = self.lower.saturating_sub(step);
            self.upper = self.upper.saturating_sub(step);
            NonZero::new(n - step).map_or(Ok(()), Err)
        }

        fn nth(&mut self, n: usize) -> Option<T> {
            self.advance_by(n).ok()?;
            self.next()
        }
    }

    /// Small unrolled exact iterator (`0..=3` items) with loop-free `fold`/`try_fold`
    /// for 100% unstubbed end-to-end verification of `write_iter` and `write_iter_wrapping`.
    struct SmallExactIter<T> {
        pos: usize,
        len: usize,
        vals: [T; 3],
    }

    impl<T: Copy> Iterator for SmallExactIter<T> {
        type Item = T;

        fn next(&mut self) -> Option<T> {
            if self.pos < self.len {
                let v = self.vals[self.pos];
                self.pos += 1;
                Some(v)
            } else {
                None
            }
        }

        fn size_hint(&self) -> (usize, Option<usize>) {
            let rem = self.len - self.pos;
            (rem, Some(rem))
        }

        fn try_fold<B, F, R>(&mut self, mut init: B, mut f: F) -> R
        where
            Self: Sized,
            F: FnMut(B, Self::Item) -> R,
            R: core::ops::Try<Output = B>,
        {
            if self.pos < self.len {
                let v = self.vals[self.pos];
                self.pos += 1;
                init = f(init, v)?;
            }
            if self.pos < self.len {
                let v = self.vals[self.pos];
                self.pos += 1;
                init = f(init, v)?;
            }
            if self.pos < self.len {
                let v = self.vals[self.pos];
                self.pos += 1;
                init = f(init, v)?;
            }
            try { init }
        }

        fn fold<B, F>(mut self, mut init: B, mut f: F) -> B
        where
            Self: Sized,
            F: FnMut(B, Self::Item) -> B,
        {
            if self.pos < self.len {
                init = f(init, self.vals[self.pos]);
                self.pos += 1;
            }
            if self.pos < self.len {
                init = f(init, self.vals[self.pos]);
                self.pos += 1;
            }
            if self.pos < self.len {
                init = f(init, self.vals[self.pos]);
                self.pos += 1;
            }
            init
        }

        fn advance_by(&mut self, n: usize) -> Result<(), NonZero<usize>> {
            let rem = self.len - self.pos;
            let step = rem.min(n);
            self.pos += step;
            NonZero::new(n - step).map_or(Ok(()), Err)
        }
    }

    /// Construct an arbitrary well-formed `VecDeque<T>` with unbounded symbolic capacity
    /// (up to `MAX_CBMC_ALLOC_BYTES`), arbitrary symbolic `head`, and arbitrary symbolic `len`
    /// (covering empty, contiguous, and wrapped ring-buffer states, plus ZST `cap == usize::MAX`).
    /// Uses O(1) `RawVec::with_capacity` (`__rust_alloc`) so CBMC models arbitrary byte contents
    /// without a symbolic `calloc` array explosion across `loop_modifies` buffer slices.
    fn any_unbounded_deque<T>() -> VecDeque<T> {
        if T::IS_ZST {
            let head_idx: usize = kani::any_where(|&h| h < usize::MAX);
            let len: usize = kani::any();
            VecDeque {
                head: WrappedIndex::from_arbitrary_number(head_idx),
                len,
                buf: RawVec::new_in(Global),
            }
        } else {
            let max_cap = MAX_CBMC_ALLOC_BYTES / size_of::<T>();
            let cap: usize = kani::any_where(|&c| c <= max_cap);
            let buf = if cap == 0 { RawVec::new_in(Global) } else { RawVec::with_capacity(cap) };
            let head_idx: usize = if cap == 0 { 0 } else { kani::any_where(|&h| h < cap) };
            let len: usize = kani::any_where(|&l| l <= cap);
            VecDeque { head: WrappedIndex::from_arbitrary_number(head_idx), len, buf }
        }
    }

    /// O(1) slice-drop stub for `TrackDrop` harnesses (`VecDeque::drop`, `Dropper::drop`,
    /// `VecDeque::truncate`): checks full slice validity/alignment/bounds via `&mut *to_drop`
    /// and invokes the real `<TrackDrop as Drop>::drop` on an arbitrary element `0 <= i < len`
    /// without unwinding an O(`len`) slice-drop loop.
    unsafe fn drop_in_place_track_drop_stub<T: ?Sized>(to_drop: *mut T) {
        // SAFETY: Caller passes a valid mutable pointer to initialized `TrackDrop` slice elements.
        let slice_ref = unsafe { &mut *to_drop };
        assert_eq!(core::mem::align_of_val(slice_ref), align_of::<TrackDrop>());
        let bytes = core::mem::size_of_val(slice_ref);
        if bytes > 0 {
            let i: usize = kani::any_where(|&idx| idx < bytes);
            // SAFETY: `size_of::<TrackDrop>() == 1` and `i < bytes == slice.len()`.
            let elem_ptr = unsafe { (to_drop as *mut u8).add(i) as *mut TrackDrop };
            // Read out one element and run the real `TrackDrop::drop` destructor on it.
            let val = unsafe { core::ptr::read(elem_ptr) };
            drop(val);
        }
    }

    #[inline(always)]
    fn empty_mod_slice() -> *const [core::mem::MaybeUninit<u8>] {
        core::ptr::slice_from_raw_parts(
            core::ptr::NonNull::<core::mem::MaybeUninit<u8>>::dangling().as_ptr().cast_const(),
            0,
        )
    }

    /// Per-iterator inductive loop state and exact field-level write-set for
    /// `EnumerateLoopFold::fold`. Excludes immutable pointer fields (`ByRefSized.0`
    /// and `RepeatWith.repeater`) from `#[kani::loop_modifies]` so CBMC never
    /// havocs iterator references or function pointers. Default impl returns `false`
    /// conservatively so unlisted iterators can never vacuously pass an invariant.
    trait KaniLoopIter {
        fn capture_state(&mut self) -> (usize, usize);
        fn check_inv(&self, init: (usize, usize), steps: usize) -> bool;
        fn modifies_targets(
            &mut self,
        ) -> (*const [core::mem::MaybeUninit<u8>], *const [core::mem::MaybeUninit<u8>]);
    }

    impl<I> KaniLoopIter for I {
        #[inline(always)]
        default fn capture_state(&mut self) -> (usize, usize) {
            (0, 0)
        }

        #[inline(always)]
        default fn check_inv(&self, _init: (usize, usize), _steps: usize) -> bool {
            false
        }

        #[inline(always)]
        default fn modifies_targets(
            &mut self,
        ) -> (*const [core::mem::MaybeUninit<u8>], *const [core::mem::MaybeUninit<u8>]) {
            (empty_mod_slice(), empty_mod_slice())
        }
    }

    impl<T> KaniLoopIter for SymbolicIter<T> {
        #[inline(always)]
        fn capture_state(&mut self) -> (usize, usize) {
            (self.actual, 0)
        }

        #[inline(always)]
        fn check_inv(&self, init: (usize, usize), steps: usize) -> bool {
            steps <= init.0
                && self.actual == core::intrinsics::wrapping_sub(init.0, steps)
                && self.lower <= self.actual
                && self.actual <= self.upper
        }

        #[inline(always)]
        fn modifies_targets(
            &mut self,
        ) -> (*const [core::mem::MaybeUninit<u8>], *const [core::mem::MaybeUninit<u8>]) {
            (
                core::ptr::slice_from_raw_parts(
                    self as *const SymbolicIter<T> as *const core::mem::MaybeUninit<u8>,
                    size_of::<SymbolicIter<T>>(),
                ),
                empty_mod_slice(),
            )
        }
    }

    impl<T> KaniLoopIter for Take<ByRefSized<'_, SymbolicIter<T>>> {
        #[inline(always)]
        fn capture_state(&mut self) -> (usize, usize) {
            let (br, n_ptr) = self.kani_parts_mut();
            (unsafe { *n_ptr }, br.0.actual)
        }

        #[inline(always)]
        fn check_inv(&self, init: (usize, usize), steps: usize) -> bool {
            let (br, take_n) = self.kani_inv_parts();
            let limit = if init.0 < init.1 { init.0 } else { init.1 };
            steps <= limit
                && take_n == core::intrinsics::wrapping_sub(init.0, steps)
                && br.0.actual == core::intrinsics::wrapping_sub(init.1, steps)
                && br.0.lower <= br.0.actual
                && br.0.actual <= br.0.upper
        }

        #[inline(always)]
        fn modifies_targets(
            &mut self,
        ) -> (*const [core::mem::MaybeUninit<u8>], *const [core::mem::MaybeUninit<u8>]) {
            let (br, n_ptr) = self.kani_parts_mut();
            (
                core::ptr::slice_from_raw_parts(
                    n_ptr as *const core::mem::MaybeUninit<u8>,
                    size_of::<usize>(),
                ),
                core::ptr::slice_from_raw_parts(
                    br.0 as *const SymbolicIter<T> as *const core::mem::MaybeUninit<u8>,
                    size_of::<SymbolicIter<T>>(),
                ),
            )
        }
    }

    impl<F> KaniLoopIter for Take<RepeatWith<F>> {
        #[inline(always)]
        fn capture_state(&mut self) -> (usize, usize) {
            let (_, n_ptr) = self.kani_parts_mut();
            (unsafe { *n_ptr }, 0)
        }

        #[inline(always)]
        fn check_inv(&self, init: (usize, usize), steps: usize) -> bool {
            steps <= init.0
                && self.kani_inv_parts().1 == core::intrinsics::wrapping_sub(init.0, steps)
        }

        #[inline(always)]
        fn modifies_targets(
            &mut self,
        ) -> (*const [core::mem::MaybeUninit<u8>], *const [core::mem::MaybeUninit<u8>]) {
            let (_, n_ptr) = self.kani_parts_mut();
            (
                core::ptr::slice_from_raw_parts(
                    n_ptr as *const core::mem::MaybeUninit<u8>,
                    size_of::<usize>(),
                ),
                empty_mod_slice(),
            )
        }
    }

    impl<F> KaniLoopIter for Take<ByRefSized<'_, Take<RepeatWith<F>>>> {
        #[inline(always)]
        fn capture_state(&mut self) -> (usize, usize) {
            let (br, outer_n_ptr) = self.kani_parts_mut();
            let (_, inner_n_ptr) = br.0.kani_parts_mut();
            (unsafe { *outer_n_ptr }, unsafe { *inner_n_ptr })
        }

        #[inline(always)]
        fn check_inv(&self, init: (usize, usize), steps: usize) -> bool {
            let (br, outer_n) = self.kani_inv_parts();
            let inner_n = br.0.kani_inv_parts().1;
            let limit = if init.0 < init.1 { init.0 } else { init.1 };
            steps <= limit
                && outer_n == core::intrinsics::wrapping_sub(init.0, steps)
                && inner_n == core::intrinsics::wrapping_sub(init.1, steps)
        }

        #[inline(always)]
        fn modifies_targets(
            &mut self,
        ) -> (*const [core::mem::MaybeUninit<u8>], *const [core::mem::MaybeUninit<u8>]) {
            let (br, outer_n_ptr) = self.kani_parts_mut();
            let (_, inner_n_ptr) = br.0.kani_parts_mut();
            (
                core::ptr::slice_from_raw_parts(
                    outer_n_ptr as *const core::mem::MaybeUninit<u8>,
                    size_of::<usize>(),
                ),
                core::ptr::slice_from_raw_parts(
                    inner_n_ptr as *const core::mem::MaybeUninit<u8>,
                    size_of::<usize>(),
                ),
            )
        }
    }

    /// Exact default `Iterator::fold` loop with genuine unbounded CBMC DFCC
    /// `#[kani::loop_invariant]` and explicit field-level `#[kani::loop_modifies]`
    /// for `Enumerate<I>`. Zero `static mut` globals, zero edits to `VecDeque::write_iter`'s
    /// body, and zero globals read inside `#[kani::loop_invariant]`: peels iteration 0 to
    /// execute the real closure once and identify `(&mut VecDeque, &WrappedIndex, &mut usize)`
    /// inside `write_iter`'s closure, then verifies all remaining `1..` iterations
    /// inductively via CBMC loop contracts while executing 100% real unstubbed
    /// `VecDeque::write_iter`, `VecDeque::write_iter_wrapping`, `VecDeque::resize_with`,
    /// `Enumerate::next`, `Take::next`, `ByRefSized::next`, `RepeatWith::next`,
    /// `Guard::drop`, and `VecDeque::buffer_write`.
    trait EnumerateLoopFold: Iterator {
        fn fold<Acc, Fold>(self, init: Acc, fold: Fold) -> Acc
        where
            Self: Sized,
            Fold: FnMut(Acc, Self::Item) -> Acc;
    }

    impl<I: Iterator> EnumerateLoopFold for Enumerate<I> {
        fn fold<Acc, Fold>(mut self, mut init: Acc, mut fold: Fold) -> Acc
        where
            Fold: FnMut(Acc, Self::Item) -> Acc,
        {
            let Some(first) = self.next() else {
                return init;
            };
            assert!(size_of::<Fold>() == 3 * size_of::<usize>());
            assert!(align_of::<Fold>() == align_of::<usize>());
            let f_ptrs = (&raw const fold).cast::<*mut usize>();
            let w0 = unsafe { f_ptrs.read() };
            let w1 = unsafe { f_ptrs.add(1).read() };
            let w2 = unsafe { f_ptrs.add(2).read() };

            // All three captures in `write_iter`'s non-`move` closure are live stack
            // references in capture order (`&mut VecDeque<T, Global>`, `&WrappedIndex`,
            // `&mut usize`). Assert the exact layout dynamically (zero silent assumption;
            // fails loudly if rustc ever reorders fields) while avoiding multi-way pointer
            // unions inside CBMC DFCC's value-set analysis.
            let dq_raw = ACTIVE_DEQUE_PTR.load(Ordering::Relaxed);
            assert!(w0.cast::<u8>() == dq_raw);
            let dq_ptr = w0.cast::<VecDeque<I::Item, Global>>();
            let dst_ptr = w1;
            let written_ptr = w2;

            // Execute real iteration 0 and verify `*written` incremented by 1 while `*dst` is unchanged.
            let dst_idx = unsafe { *dst_ptr };
            let before_w = unsafe { *written_ptr };
            init = fold(init, first);
            assert!(unsafe { *written_ptr } == before_w.wrapping_add(1));
            assert!(unsafe { *dst_ptr } == dst_idx);

            let (iter_mut, count_ptr) = self.kani_parts_mut();
            let init_state = iter_mut.capture_state();
            let init_count = unsafe { *count_ptr };
            let start_written = unsafe { *written_ptr };
            let (iter_mod_0, iter_mod_1) = iter_mut.modifies_targets();
            let count_mod = core::ptr::slice_from_raw_parts(
                count_ptr as *const core::mem::MaybeUninit<u8>,
                size_of::<usize>(),
            );
            let written_mod = core::ptr::slice_from_raw_parts(
                written_ptr as *const core::mem::MaybeUninit<u8>,
                size_of::<usize>(),
            );
            let buf_mod = if I::Item::IS_ZST {
                empty_mod_slice()
            } else {
                let dq = unsafe { &*dq_ptr };
                let cap = dq.capacity();
                if dst_idx >= cap {
                    empty_mod_slice()
                } else {
                    let start =
                        unsafe { dq.buf.ptr().add(dst_idx) } as *const core::mem::MaybeUninit<u8>;
                    core::ptr::slice_from_raw_parts(start, (cap - dst_idx) * size_of::<I::Item>())
                }
            };

            #[kani::loop_invariant(
                self.kani_inv_parts().1 >= init_count
                && self.kani_inv_parts().0.check_inv(
                    init_state,
                    core::intrinsics::wrapping_sub(self.kani_inv_parts().1, init_count),
                )
                && unsafe { *written_ptr }
                    == core::intrinsics::wrapping_add(
                        start_written,
                        core::intrinsics::wrapping_sub(self.kani_inv_parts().1, init_count),
                    )
            )]
            #[kani::loop_modifies(count_mod, iter_mod_0, iter_mod_1, written_mod, buf_mod)]
            loop {
                match self.next() {
                    Some(item) => init = fold(init, item),
                    None => break,
                }
            }
            init
        }
    }

    impl<T, A: Allocator> VecDeque<T, A> {
        /// Modular O(1) contract-composition stub for `VecDeque::write_iter`, used ONLY
        /// on the three shapes (`()`, `Align16Zst`, `[u8; 3]`) where combining three
        /// CBMC 6.11.0 DFCC loop write-sets inside `write_iter_wrapping` hits CBMC's
        /// 4096-element ZST `obj_set` blowup or non-power-of-two `bvmul(..., 3)` timeout.
        /// Soundness is discharged by the unbounded real-loop DFCC `#[kani::proof_for_contract(VecDeque::write_iter)]`
        /// proofs across all 10 shapes (`check_write_iter_*`). Needed because stock Kani 0.68.0's
        /// `#[kani::stub_verified]` lowers slice `kani::modifies` targets via `WriteAnySliceModel`
        /// (`(*slice).fill_with(T::any)`, an O(`cap`) loop) and `write_iter`'s generic `impl Iterator`
        /// contract cannot bound `*written` against the iterator's remaining yield count.
        unsafe fn write_iter_contract_stub(
            &mut self,
            dst: WrappedIndex,
            mut iter: impl Iterator<Item = T>,
            written: &mut usize,
        ) {
            let cap = self.capacity();
            assert!(self.head.as_index() < cap || (cap == 0 && self.head.as_index() == 0));
            assert!(self.len <= cap);
            assert!(dst.as_index() <= cap);
            let (low, high) = iter.size_hint();
            let upper = high.expect("write_iter harness iterator requires finite upper bound");
            assert!(low <= upper);
            assert!(upper <= cap - dst.as_index());
            assert!((*written).checked_add(upper).is_some());

            let advanced = if upper == 0 {
                assert!(iter.next().is_none());
                0
            } else {
                match iter.next() {
                    None => 0,
                    Some(elem) => {
                        let rest_budget = upper - 1;
                        let rest = match iter.advance_by(rest_budget) {
                            Ok(()) => rest_budget,
                            Err(rem) => rest_budget - rem.get(),
                        };
                        let total = 1 + rest;
                        let k: usize = kani::any_where(|&idx| idx < total);
                        // SAFETY: Checked above (`dst + k < dst + total <= dst + upper <= cap`).
                        unsafe {
                            self.buffer_write(dst.add(k), elem);
                        }
                        total
                    }
                }
            };
            assert!(advanced >= low && advanced <= upper);
            *written += advanced;
        }

        /// Modular O(1) contract-composition stub for `VecDeque::write_iter_wrapping`,
        /// used in `check_resize_with_*` across all 10 shapes (paired with real-loop DFCC
        /// `check_resize_with_*_real_loop_*` and 100%-unstubbed exact harnesses).
        /// Soundness is discharged by the 10 unbounded `#[kani::proof_for_contract(VecDeque::write_iter_wrapping)]`
        /// harnesses covering all 10 shapes. Needed because Kani 0.68.0's `#[kani::stub_verified]`
        /// expands slice `kani::modifies` into an O(`cap`) `fill_with` loop and `SpecExtend::spec_extend`
        /// asserts `debug_assert_eq!(additional, written)` on `TrustedLen` iterators.
        unsafe fn write_iter_wrapping_contract_stub(
            &mut self,
            dst: WrappedIndex,
            mut iter: impl Iterator<Item = T>,
            len: usize,
        ) -> usize {
            let cap = self.capacity();
            assert!(self.head.as_index() < cap || (cap == 0 && self.head.as_index() == 0));
            assert!(self.len <= cap);
            assert!(dst.as_index() == self.to_wrapped_index(self.len).as_index());
            assert!(cap == 0 || dst.as_index() < cap);
            assert!(len <= cap - self.len);
            let (low, high) = iter.size_hint();
            assert!(low <= len);
            let upper = high.expect("write_iter_wrapping harness iterator requires finite bound");
            assert!(upper <= len);
            assert!(low <= upper);

            let actual: usize = kani::any_where(|&a| a >= low && a <= upper);
            if actual > 0 {
                let elem =
                    iter.next().expect("iterator yielded fewer items than size_hint lower bound");
                let k: usize = kani::any_where(|&idx| idx < actual);
                let slot = self.wrap_add(dst, k);
                // SAFETY: `cap > 0` (since `len >= actual > 0` and `len <= cap - self.len`)
                // and `wrap_add` returns `< cap`.
                unsafe {
                    self.buffer_write(slot, elem);
                }
            }
            self.len += actual;
            actual
        }
    }

    fn verify_write_iter_zst_impl<T: kani::Arbitrary>() {
        let mut deque: VecDeque<T> = any_unbounded_deque();
        let cap = deque.capacity();
        let dst_idx: usize = kani::any_where(|&d| d <= cap);
        let headroom = cap - dst_idx;
        let iter_len: usize = kani::any_where(|&n| n <= headroom);
        let iter: SymbolicIter<T> = SymbolicIter::new(iter_len, iter_len, iter_len);
        let start_written: usize = kani::any_where(|&w| w <= usize::MAX - iter_len);
        let mut written = start_written;

        kani::cover(iter_len == 0, "write_iter empty");
        kani::cover(iter_len == 1, "write_iter single callback");
        kani::cover(iter_len >= 2, "write_iter subsequent callbacks");
        kani::cover(iter_len > 0 && iter_len < headroom, "write_iter non-empty interior");
        kani::cover(iter_len > 0 && iter_len == headroom, "write_iter full headroom");

        ACTIVE_DEQUE_PTR.store((&raw mut deque).cast::<u8>(), Ordering::Relaxed);
        // SAFETY: `dst_idx <= cap`, `iter_len <= cap - dst_idx`, and `written + iter_len <= usize::MAX`.
        unsafe {
            deque.write_iter(WrappedIndex::from_arbitrary_number(dst_idx), iter, &mut written);
        }
        assert_eq!(written, start_written + iter_len);
        kani::cover(written == start_written + iter_len && iter_len >= 2, "write_iter post multi");
    }

    fn verify_write_iter_impl<T: kani::Arbitrary>() {
        let mut deque: VecDeque<T> = any_unbounded_deque();
        let cap = deque.capacity();
        let dst_idx: usize = kani::any_where(|&d| d <= cap);
        let headroom = cap - dst_idx;
        let iter_len: usize = kani::any_where(|&n| n <= headroom);
        let iter: SymbolicIter<T> = SymbolicIter::new(iter_len, iter_len, iter_len);
        let start_written: usize = kani::any_where(|&w| w <= usize::MAX - iter_len);
        let mut written = start_written;

        let small = witness_ok::<T>(cap);
        kani::cover(small && iter_len == 0, "write_iter empty");
        kani::cover(small && iter_len == 1, "write_iter single callback");
        kani::cover(small && iter_len >= 2, "write_iter subsequent callbacks");
        kani::cover(small && iter_len > 0 && iter_len < headroom, "write_iter non-empty interior");
        kani::cover(small && iter_len > 0 && iter_len == headroom, "write_iter full headroom");
        kani::cover(cap == 0, "write_iter zero capacity");
        kani::cover(small && deque.head.as_index() + deque.len > cap, "write_iter wrapped deque");

        ACTIVE_DEQUE_PTR.store((&raw mut deque).cast::<u8>(), Ordering::Relaxed);
        // SAFETY: `dst_idx <= cap`, `iter_len <= cap - dst_idx`, and `written + iter_len <= usize::MAX`.
        unsafe {
            deque.write_iter(WrappedIndex::from_arbitrary_number(dst_idx), iter, &mut written);
        }
        assert_eq!(written, start_written + iter_len);
        kani::cover(
            small && written == start_written + iter_len && iter_len >= 2,
            "write_iter post multi",
        );
    }

    fn verify_write_iter_unstubbed_exact_impl<T: kani::Arbitrary + Copy + PartialEq>() {
        let cap: usize = if T::IS_ZST { usize::MAX } else { kani::any_where(|&c| c <= 6) };
        let buf =
            if T::IS_ZST || cap == 0 { RawVec::new_in(Global) } else { RawVec::with_capacity(cap) };
        let head_idx: usize = if T::IS_ZST {
            kani::any_where(|&h| h < usize::MAX)
        } else if cap == 0 {
            0
        } else {
            kani::any_where(|&h| h < cap)
        };
        let old_len: usize = if T::IS_ZST { kani::any() } else { kani::any_where(|&l| l <= cap) };
        let mut deque: VecDeque<T> =
            VecDeque { head: WrappedIndex::from_arbitrary_number(head_idx), len: old_len, buf };
        let dst_idx: usize = kani::any_where(|&d| d <= cap);
        let headroom = cap - dst_idx;
        let count: usize = kani::any_where(|&n| n <= 3 && n <= headroom);
        let v0: T = kani::any();
        let v1: T = kani::any();
        let v2: T = kani::any();
        let iter = SmallExactIter { pos: 0, len: count, vals: [v0, v1, v2] };
        let start_written: usize = kani::any_where(|&w| w <= usize::MAX - count);
        let mut written = start_written;

        kani::cover(count == 0, "write_iter unstubbed empty");
        kani::cover(count == 1, "write_iter unstubbed single");
        kani::cover(count == 2, "write_iter unstubbed pair");
        kani::cover(count == 3, "write_iter unstubbed triple");

        // SAFETY: `dst_idx + count <= cap` and `start_written + count <= usize::MAX`.
        unsafe {
            deque.write_iter(WrappedIndex::from_arbitrary_number(dst_idx), iter, &mut written);
        }
        assert_eq!(written, start_written + count);
        if !T::IS_ZST && count >= 1 {
            // SAFETY: `dst_idx < cap` was just written by `write_iter`.
            assert!(unsafe { deque.ptr().add(dst_idx).read() } == v0);
        }
        if !T::IS_ZST && count >= 2 {
            // SAFETY: `dst_idx + 1 < cap` was just written by `write_iter`.
            assert!(unsafe { deque.ptr().add(dst_idx + 1).read() } == v1);
        }
        if !T::IS_ZST && count == 3 {
            // SAFETY: `dst_idx + 2 < cap` was just written by `write_iter`.
            assert!(unsafe { deque.ptr().add(dst_idx + 2).read() } == v2);
        }
    }

    fn verify_write_iter_wrapping_impl<T: kani::Arbitrary>() {
        let mut deque: VecDeque<T> = any_unbounded_deque();
        let cap = deque.capacity();
        let dst = deque.to_wrapped_index(deque.len);
        let free = cap - deque.len;
        let len: usize = kani::any_where(|&l| l <= free);
        let actual: usize = kani::any_where(|&a| a <= len);
        let lower: usize = kani::any_where(|&lo| lo <= actual);
        let upper: usize = kani::any_where(|&hi| hi >= actual && hi <= len);
        let iter: SymbolicIter<T> = SymbolicIter::new(lower, actual, upper);

        let head_room = cap - dst.as_index();
        let small = witness_ok::<T>(cap);
        kani::cover(
            small && head_room >= len && actual == len && len > 0,
            "write_iter_wrapping contiguous",
        );
        kani::cover(small && head_room < len && actual == len, "write_iter_wrapping wrapped exact");
        kani::cover(
            small && head_room < len && actual > head_room && actual < len,
            "write_iter_wrapping wrapped partial",
        );
        kani::cover(small && actual == 0, "write_iter_wrapping empty yield");

        let old_len = deque.len;
        ACTIVE_DEQUE_PTR.store((&raw mut deque).cast::<u8>(), Ordering::Relaxed);
        // SAFETY: `dst == to_wrapped_index(self.len)`, `len <= cap - deque.len`, and `iter` yields `actual <= len`.
        let written = unsafe { deque.write_iter_wrapping(dst, iter, len) };
        assert_eq!(written, actual);
        assert_eq!(deque.len, old_len + actual);
        kani::cover(
            small && head_room < len && written == actual && actual > 0,
            "write_iter_wrapping post wrapped",
        );
    }

    fn verify_write_iter_wrapping_contiguous_impl<T: kani::Arbitrary>() {
        let mut deque: VecDeque<T> = any_unbounded_deque();
        let cap = deque.capacity();
        let dst = deque.to_wrapped_index(deque.len);
        let free = cap - deque.len;
        let len: usize = kani::any_where(|&l| l <= free);
        let head_room = cap - dst.as_index();
        kani::assume(head_room >= len);
        let actual: usize = kani::any_where(|&a| a <= len);
        let lower: usize = kani::any_where(|&lo| lo <= actual);
        let upper: usize = kani::any_where(|&hi| hi >= actual && hi <= len);
        let iter: SymbolicIter<T> = SymbolicIter::new(lower, actual, upper);

        let small = witness_ok::<T>(cap);
        kani::cover(small && actual == len && len > 0, "write_iter_wrapping contiguous");
        kani::cover(small && actual == 0, "write_iter_wrapping contiguous empty yield");

        let old_len = deque.len;
        ACTIVE_DEQUE_PTR.store((&raw mut deque).cast::<u8>(), Ordering::Relaxed);
        // SAFETY: `dst == to_wrapped_index(self.len)`, `len <= cap - deque.len`, and `iter` yields `actual <= len`.
        let written = unsafe { deque.write_iter_wrapping(dst, iter, len) };
        assert_eq!(written, actual);
        assert_eq!(deque.len, old_len + actual);
    }

    fn verify_write_iter_wrapping_wrapped_impl<T: kani::Arbitrary>() {
        let mut deque: VecDeque<T> = any_unbounded_deque();
        let cap = deque.capacity();
        let dst = deque.to_wrapped_index(deque.len);
        let free = cap - deque.len;
        let len: usize = kani::any_where(|&l| l <= free);
        let head_room = cap - dst.as_index();
        kani::assume(head_room < len);
        let actual: usize = kani::any_where(|&a| a <= len);
        let lower: usize = kani::any_where(|&lo| lo <= actual);
        let upper: usize = kani::any_where(|&hi| hi >= actual && hi <= len);
        let iter: SymbolicIter<T> = SymbolicIter::new(lower, actual, upper);

        let small = witness_ok::<T>(cap);
        kani::cover(small && actual == len, "write_iter_wrapping wrapped exact");
        kani::cover(
            small && actual > head_room && actual < len,
            "write_iter_wrapping wrapped partial",
        );
        kani::cover(small && actual == 0, "write_iter_wrapping wrapped empty yield");

        let old_len = deque.len;
        ACTIVE_DEQUE_PTR.store((&raw mut deque).cast::<u8>(), Ordering::Relaxed);
        // SAFETY: `dst == to_wrapped_index(self.len)`, `len <= cap - deque.len`, and `iter` yields `actual <= len`.
        let written = unsafe { deque.write_iter_wrapping(dst, iter, len) };
        assert_eq!(written, actual);
        assert_eq!(deque.len, old_len + actual);
    }

    fn verify_resize_with_shrink_impl<T: kani::Arbitrary>() {
        let mut deque: VecDeque<T> = any_unbounded_deque();
        let cap = deque.capacity();
        let old_len = deque.len;
        let new_len: usize = kani::any_where(|&n| n <= old_len);

        let small = witness_ok::<T>(cap);
        kani::cover(small && new_len < old_len, "resize_with shrink");
        kani::cover(small && new_len == old_len, "resize_with unchanged");
        kani::cover(
            small && new_len < old_len && deque.head.as_index() > cap - old_len,
            "resize_with shrink wrapped",
        );

        deque.resize_with(new_len, kani::any::<T> as fn() -> T);
        assert_eq!(deque.len(), new_len);
        assert!(deque.len() <= deque.capacity());
        assert!(deque.capacity() == 0 || deque.head.as_index() < deque.capacity());
    }

    fn verify_resize_with_zst_impl<T: kani::Arbitrary>() {
        let mut deque: VecDeque<T> = any_unbounded_deque();
        let cap = deque.capacity();
        let old_len = deque.len;
        let new_len: usize = kani::any();

        kani::cover(new_len < old_len, "resize_with zst shrink");
        kani::cover(new_len == old_len, "resize_with zst unchanged");
        kani::cover(new_len > old_len && new_len <= cap, "resize_with zst grow in-place");

        deque.resize_with(new_len, kani::any::<T> as fn() -> T);
        assert_eq!(deque.len(), new_len);
        assert!(deque.len() <= deque.capacity());
        assert!(deque.head.as_index() < deque.capacity());
        kani::cover(new_len > old_len && deque.len() == new_len, "resize_with zst post grow");
        kani::cover(new_len < old_len && deque.len() == new_len, "resize_with zst post shrink");
    }

    fn verify_resize_with_impl<T: kani::Arbitrary>() {
        let mut deque: VecDeque<T> = any_unbounded_deque();
        let cap = deque.capacity();
        let old_len = deque.len;
        let max_final_cap = MAX_CBMC_ALLOC_BYTES / size_of::<T>();
        let new_len: usize = kani::any_where(|&n| n <= max_final_cap);
        // Only the reallocating grow branch (`new_len > cap`) calls `grow_amortized`
        // (`max(2 * cap, new_len)`), so shrink and in-place grow allow full `max_final_cap`.
        kani::assume(new_len <= cap || cap <= max_final_cap / 2);

        let small = witness_ok::<T>(cap) && witness_ok::<T>(new_len);
        kani::cover(small && new_len < old_len, "resize_with shrink");
        kani::cover(small && new_len == old_len, "resize_with unchanged");
        kani::cover(small && new_len > old_len && new_len <= cap, "resize_with grow in-place");
        kani::cover(small && new_len > cap, "resize_with grow reallocate");
        kani::cover(
            small && new_len > old_len && deque.head.as_index() > cap - old_len,
            "resize_with grow wrapped",
        );

        ACTIVE_DEQUE_PTR.store((&raw mut deque).cast::<u8>(), Ordering::Relaxed);
        deque.resize_with(new_len, kani::any::<T> as fn() -> T);
        assert_eq!(deque.len(), new_len);
        assert!(deque.len() <= deque.capacity());
        assert!(deque.capacity() == 0 || deque.head.as_index() < deque.capacity());
        kani::cover(small && new_len > cap && deque.len() == new_len, "resize_with post realloc");
        kani::cover(
            small && new_len < old_len && deque.len() == new_len,
            "resize_with post shrink",
        );
    }

    fn verify_resize_with_grow_in_place_impl<T: kani::Arbitrary>() {
        let mut deque: VecDeque<T> = any_unbounded_deque();
        let cap = deque.capacity();
        let old_len = deque.len;
        kani::assume(old_len < cap);
        let new_len: usize = kani::any_where(|&n| n > old_len && n <= cap);

        let small = witness_ok::<T>(cap);
        kani::cover(
            small && deque.head.as_index() <= cap - old_len,
            "resize_with grow in-place contiguous",
        );
        kani::cover(
            small && deque.head.as_index() > cap - old_len,
            "resize_with grow in-place wrapped",
        );

        ACTIVE_DEQUE_PTR.store((&raw mut deque).cast::<u8>(), Ordering::Relaxed);
        deque.resize_with(new_len, kani::any::<T> as fn() -> T);
        assert_eq!(deque.len(), new_len);
        assert_eq!(deque.capacity(), cap);
        assert!(deque.head.as_index() < deque.capacity());
        kani::cover(small && deque.len() == new_len, "resize_with grow in-place post");
    }

    fn verify_resize_with_grow_reallocate_impl<T: kani::Arbitrary>() {
        let mut deque: VecDeque<T> = any_unbounded_deque();
        let cap = deque.capacity();
        let old_len = deque.len;
        let max_final_cap = MAX_CBMC_ALLOC_BYTES / size_of::<T>();
        kani::assume(cap <= max_final_cap / 2);
        let new_len: usize = kani::any_where(|&n| n > cap && n <= max_final_cap);

        let small = witness_ok::<T>(cap) && witness_ok::<T>(new_len);
        kani::cover(small && cap == 0, "resize_with grow reallocate from empty");
        kani::cover(
            small && cap > 0 && deque.head.as_index() <= cap - old_len,
            "resize_with grow reallocate contiguous",
        );
        kani::cover(
            small && cap > 0 && deque.head.as_index() > cap - old_len,
            "resize_with grow reallocate wrapped",
        );

        ACTIVE_DEQUE_PTR.store((&raw mut deque).cast::<u8>(), Ordering::Relaxed);
        deque.resize_with(new_len, kani::any::<T> as fn() -> T);
        assert_eq!(deque.len(), new_len);
        assert!(deque.capacity() >= new_len);
        assert!(deque.head.as_index() < deque.capacity());
    }

    macro_rules! define_zst_shape_harnesses {
        ($wi:ident, $wiw:ident, $rw:ident, $ty:ty) => {
            #[kani::proof_for_contract(VecDeque::write_iter)]
            #[kani::stub(
                            <Enumerate<SymbolicIter<$ty>> as core::iter::Iterator>::fold,
                            <Enumerate<SymbolicIter<$ty>> as EnumerateLoopFold>::fold
                        )]
            fn $wi() {
                verify_write_iter_zst_impl::<$ty>();
            }

            #[kani::proof_for_contract(VecDeque::write_iter_wrapping)]
            #[kani::stub(VecDeque::write_iter, VecDeque::write_iter_contract_stub)]
            fn $wiw() {
                verify_write_iter_wrapping_impl::<$ty>();
            }

            #[kani::proof]
            #[kani::stub(
                VecDeque::write_iter_wrapping,
                VecDeque::write_iter_wrapping_contract_stub
            )]
            fn $rw() {
                verify_resize_with_zst_impl::<$ty>();
            }
        };
    }

    macro_rules! define_pow2_shape_harnesses {
        ($wi:ident, $wiw:ident, $rw:ident, $ty:ty) => {
            #[kani::proof_for_contract(VecDeque::write_iter)]
            #[kani::stub(
                <Enumerate<SymbolicIter<$ty>> as core::iter::Iterator>::fold,
                <Enumerate<SymbolicIter<$ty>> as EnumerateLoopFold>::fold
            )]
            fn $wi() {
                verify_write_iter_impl::<$ty>();
            }

            #[kani::proof_for_contract(VecDeque::write_iter_wrapping)]
            #[kani::stub(
                <Enumerate<SymbolicIter<$ty>> as core::iter::Iterator>::fold,
                <Enumerate<SymbolicIter<$ty>> as EnumerateLoopFold>::fold
            )]
            #[kani::stub(
                <Enumerate<Take<ByRefSized<'_, SymbolicIter<$ty>>>> as core::iter::Iterator>::fold,
                <Enumerate<Take<ByRefSized<'_, SymbolicIter<$ty>>>> as EnumerateLoopFold>::fold
            )]
            fn $wiw() {
                verify_write_iter_wrapping_impl::<$ty>();
            }

            #[kani::proof]
            #[kani::stub(
                VecDeque::write_iter_wrapping,
                VecDeque::write_iter_wrapping_contract_stub
            )]
            fn $rw() {
                verify_resize_with_impl::<$ty>();
            }
        };
    }

    // 1. ZST shapes (`()`, `Align16Zst`): unbounded real-loop DFCC on `write_iter`
    //    (up to `usize::MAX`) + unbounded modular contract composition on `write_iter_wrapping`
    //    and `resize_with` (up to `usize::MAX`).
    define_zst_shape_harnesses!(
        check_write_iter_zst,
        check_write_iter_wrapping_zst,
        check_resize_with_zst,
        ()
    );
    define_zst_shape_harnesses!(
        check_write_iter_align16_zst,
        check_write_iter_wrapping_align16_zst,
        check_resize_with_align16_zst,
        Align16Zst
    );

    // 2. Power-of-two non-ZST shapes (`u8`, `bool`, `NonZero<u8>`, `u64`, `Align16`, `LargeElem`):
    //    unbounded real-loop DFCC on BOTH `write_iter` and `write_iter_wrapping`, plus fast
    //    unbounded modular contract composition on `resize_with` (full `max_final_cap` on
    //    shrink and in-place grow).
    define_pow2_shape_harnesses!(
        check_write_iter_u8,
        check_write_iter_wrapping_u8,
        check_resize_with_u8,
        u8
    );
    define_pow2_shape_harnesses!(
        check_write_iter_bool,
        check_write_iter_wrapping_bool,
        check_resize_with_bool,
        bool
    );
    define_pow2_shape_harnesses!(
        check_write_iter_nonzero_u8,
        check_write_iter_wrapping_nonzero_u8,
        check_resize_with_nonzero_u8,
        NonZero<u8>
    );
    define_pow2_shape_harnesses!(
        check_write_iter_u64,
        check_write_iter_wrapping_u64,
        check_resize_with_u64,
        u64
    );
    define_pow2_shape_harnesses!(
        check_write_iter_align16,
        check_write_iter_wrapping_align16,
        check_resize_with_align16,
        Align16
    );
    define_pow2_shape_harnesses!(
        check_write_iter_large,
        check_write_iter_wrapping_large,
        check_resize_with_large,
        LargeElem
    );

    // 3. Non-power-of-two stride (`[u8; 3]`): unbounded real-loop DFCC on `write_iter`
    //    + unbounded modular contract composition on `write_iter_wrapping` and `resize_with`
    //    (partitioned cleanly by branch/layout for fast merge-queue runtime margin).
    #[kani::proof_for_contract(VecDeque::write_iter)]
    #[kani::stub(
        <Enumerate<SymbolicIter<[u8; 3]>> as core::iter::Iterator>::fold,
        <Enumerate<SymbolicIter<[u8; 3]>> as EnumerateLoopFold>::fold
    )]
    fn check_write_iter_arr3() {
        verify_write_iter_impl::<[u8; 3]>();
    }

    #[kani::proof_for_contract(VecDeque::write_iter_wrapping)]
    #[kani::stub(VecDeque::write_iter, VecDeque::write_iter_contract_stub)]
    fn check_write_iter_wrapping_arr3_contiguous() {
        verify_write_iter_wrapping_contiguous_impl::<[u8; 3]>();
    }

    #[kani::proof_for_contract(VecDeque::write_iter_wrapping)]
    #[kani::stub(VecDeque::write_iter, VecDeque::write_iter_contract_stub)]
    fn check_write_iter_wrapping_arr3_wrapped() {
        verify_write_iter_wrapping_wrapped_impl::<[u8; 3]>();
    }

    #[kani::proof]
    #[kani::stub(VecDeque::write_iter_wrapping, VecDeque::write_iter_wrapping_contract_stub)]
    fn check_resize_with_arr3_shrink() {
        verify_resize_with_shrink_impl::<[u8; 3]>();
    }

    #[kani::proof]
    #[kani::stub(VecDeque::write_iter_wrapping, VecDeque::write_iter_wrapping_contract_stub)]
    fn check_resize_with_arr3_grow_in_place() {
        verify_resize_with_grow_in_place_impl::<[u8; 3]>();
    }

    #[kani::proof]
    #[kani::stub(VecDeque::write_iter_wrapping, VecDeque::write_iter_wrapping_contract_stub)]
    fn check_resize_with_arr3_grow_reallocate() {
        verify_resize_with_grow_reallocate_impl::<[u8; 3]>();
    }

    // 4. Needs-drop shape (`TrackDrop`): unbounded real-loop DFCC on `write_iter` and
    //    `write_iter_wrapping` (split cleanly across contiguous and wrapped branches),
    //    plus fast unbounded modular contract composition on `resize_with`.
    #[kani::proof_for_contract(VecDeque::write_iter)]
    #[kani::stub(
        <Enumerate<SymbolicIter<TrackDrop>> as core::iter::Iterator>::fold,
        <Enumerate<SymbolicIter<TrackDrop>> as EnumerateLoopFold>::fold
    )]
    #[kani::stub(core::ptr::drop_in_place, drop_in_place_track_drop_stub)]
    fn check_write_iter_track_drop() {
        verify_write_iter_impl::<TrackDrop>();
    }

    #[kani::proof_for_contract(VecDeque::write_iter_wrapping)]
    #[kani::stub(
        <Enumerate<SymbolicIter<TrackDrop>> as core::iter::Iterator>::fold,
        <Enumerate<SymbolicIter<TrackDrop>> as EnumerateLoopFold>::fold
    )]
    #[kani::stub(
        <Enumerate<Take<ByRefSized<'_, SymbolicIter<TrackDrop>>>> as core::iter::Iterator>::fold,
        <Enumerate<Take<ByRefSized<'_, SymbolicIter<TrackDrop>>>> as EnumerateLoopFold>::fold
    )]
    #[kani::stub(core::ptr::drop_in_place, drop_in_place_track_drop_stub)]
    fn check_write_iter_wrapping_track_drop_contiguous() {
        verify_write_iter_wrapping_contiguous_impl::<TrackDrop>();
    }

    #[kani::proof_for_contract(VecDeque::write_iter_wrapping)]
    #[kani::stub(
        <Enumerate<SymbolicIter<TrackDrop>> as core::iter::Iterator>::fold,
        <Enumerate<SymbolicIter<TrackDrop>> as EnumerateLoopFold>::fold
    )]
    #[kani::stub(
        <Enumerate<Take<ByRefSized<'_, SymbolicIter<TrackDrop>>>> as core::iter::Iterator>::fold,
        <Enumerate<Take<ByRefSized<'_, SymbolicIter<TrackDrop>>>> as EnumerateLoopFold>::fold
    )]
    #[kani::stub(core::ptr::drop_in_place, drop_in_place_track_drop_stub)]
    fn check_write_iter_wrapping_track_drop_wrapped() {
        verify_write_iter_wrapping_wrapped_impl::<TrackDrop>();
    }

    #[kani::proof]
    #[kani::stub(VecDeque::write_iter_wrapping, VecDeque::write_iter_wrapping_contract_stub)]
    #[kani::stub(core::ptr::drop_in_place, drop_in_place_track_drop_stub)]
    fn check_resize_with_track_drop() {
        verify_resize_with_impl::<TrackDrop>();
    }

    // 5. End-to-end real-loop DFCC companion harnesses for `resize_with` (ZERO contract stubs;
    //    executes real `resize_with -> extend -> SpecExtend::spec_extend -> write_iter_wrapping
    //    -> write_iter` via `EnumerateLoopFold::fold`, split cleanly across in-place and
    //    reallocating growth to stay well below merge-queue timeouts).
    #[kani::proof]
    #[kani::stub(
        <Enumerate<Take<RepeatWith<fn() -> u8>>> as core::iter::Iterator>::fold,
        <Enumerate<Take<RepeatWith<fn() -> u8>>> as EnumerateLoopFold>::fold
    )]
    #[kani::stub(
        <Enumerate<Take<ByRefSized<'_, Take<RepeatWith<fn() -> u8>>>>> as core::iter::Iterator>::fold,
        <Enumerate<Take<ByRefSized<'_, Take<RepeatWith<fn() -> u8>>>>> as EnumerateLoopFold>::fold
    )]
    fn check_resize_with_u8_real_loop_grow_in_place() {
        verify_resize_with_grow_in_place_impl::<u8>();
    }

    #[kani::proof]
    #[kani::stub(
        <Enumerate<Take<RepeatWith<fn() -> u8>>> as core::iter::Iterator>::fold,
        <Enumerate<Take<RepeatWith<fn() -> u8>>> as EnumerateLoopFold>::fold
    )]
    #[kani::stub(
        <Enumerate<Take<ByRefSized<'_, Take<RepeatWith<fn() -> u8>>>>> as core::iter::Iterator>::fold,
        <Enumerate<Take<ByRefSized<'_, Take<RepeatWith<fn() -> u8>>>>> as EnumerateLoopFold>::fold
    )]
    fn check_resize_with_u8_real_loop_grow_reallocate() {
        verify_resize_with_grow_reallocate_impl::<u8>();
    }

    /// 100% unstubbed end-to-end verification of `VecDeque::write_iter` (zero stubs,
    /// zero `#[kani::unwind]`), checking exact written values across `()`, `Align16Zst`,
    /// `u8`, `bool`, `NonZero<u8>`, and `[u8; 3]`.
    #[kani::proof]
    fn check_write_iter_unstubbed_exact() {
        verify_write_iter_unstubbed_exact_impl::<()>();
        verify_write_iter_unstubbed_exact_impl::<Align16Zst>();
        verify_write_iter_unstubbed_exact_impl::<u8>();
        verify_write_iter_unstubbed_exact_impl::<bool>();
        verify_write_iter_unstubbed_exact_impl::<NonZero<u8>>();
        verify_write_iter_unstubbed_exact_impl::<[u8; 3]>();
    }

    /// 100% unstubbed end-to-end verification of `VecDeque::write_iter_wrapping` (zero stubs,
    /// zero `#[kani::unwind]`): executes the real `Enumerate::fold -> Take::try_fold ->
    /// ByRefSized::try_fold` chain across contiguous, wrapped, and partial-yield paths on
    /// `u8`, `()`, and `Align16Zst`, verifying every written element value at its wrapped
    /// ring-buffer slot.
    #[kani::proof]
    fn check_write_iter_wrapping_unstubbed_exact() {
        let cap: usize = kani::any_where(|&c| c <= 4);
        let buf = if cap == 0 { RawVec::new_in(Global) } else { RawVec::with_capacity(cap) };
        let head_idx: usize = if cap == 0 { 0 } else { kani::any_where(|&h| h < cap) };
        let old_len: usize = kani::any_where(|&l| l <= cap);
        let mut deque: VecDeque<u8> =
            VecDeque { head: WrappedIndex::from_arbitrary_number(head_idx), len: old_len, buf };
        let dst = deque.to_wrapped_index(old_len);
        let free = cap - old_len;
        let len: usize = kani::any_where(|&l| l <= free && l <= 3);
        let actual: usize = kani::any_where(|&a| a <= len);
        let vals: [u8; 3] = kani::any();
        let iter = SmallExactIter { pos: 0, len: actual, vals };

        let head_room = cap - dst.as_index();
        kani::cover(head_room >= len && actual == len && len > 0, "wiw unstubbed contiguous");
        kani::cover(head_room < len && actual == len, "wiw unstubbed wrapped exact");
        kani::cover(head_room < len && actual < len && actual > 0, "wiw unstubbed wrapped partial");
        kani::cover(actual == 0, "wiw unstubbed empty");

        // SAFETY: `dst == to_wrapped_index(old_len)`, `len <= cap - old_len`, `actual <= len`.
        let written = unsafe { deque.write_iter_wrapping(dst, iter, len) };
        assert_eq!(written, actual);
        assert_eq!(deque.len(), old_len + actual);
        if actual >= 1 {
            assert_eq!(deque[old_len], vals[0]);
        }
        if actual >= 2 {
            assert_eq!(deque[old_len + 1], vals[1]);
        }
        if actual == 3 {
            assert_eq!(deque[old_len + 2], vals[2]);
        }

        // Unstubbed ZST (`()` and `Align16Zst`) contiguous and wrapped around `usize::MAX`.
        #[inline(always)]
        fn run_zst_wiw<T: kani::Arbitrary + Copy>() {
            let head_idx: usize = kani::any_where(|&h| h >= usize::MAX - 3 && h < usize::MAX);
            let old_len: usize = kani::any_where(|&l| l <= 3);
            let mut d: VecDeque<T> = VecDeque {
                head: WrappedIndex::from_arbitrary_number(head_idx),
                len: old_len,
                buf: RawVec::new_in(Global),
            };
            let dst = d.to_wrapped_index(old_len);
            let len: usize = kani::any_where(|&l| l <= 3);
            let actual: usize = kani::any_where(|&a| a <= len);
            let iter = SmallExactIter {
                pos: 0,
                len: actual,
                vals: [kani::any(), kani::any(), kani::any()],
            };
            // SAFETY: `dst == to_wrapped_index(old_len)`, `len <= usize::MAX - old_len`, `actual <= len`.
            let w = unsafe { d.write_iter_wrapping(dst, iter, len) };
            assert_eq!(w, actual);
            assert_eq!(d.len(), old_len + actual);
        }
        run_zst_wiw::<()>();
        run_zst_wiw::<Align16Zst>();

        // Unstubbed non-power-of-two `[u8; 3]` wrapped `write_iter_wrapping` check:
        // `cap = 3, head = 1, len = 1` => `dst_arr3 = 2`, `head_room = 3 - 2 = 1 < 2`,
        // exercising the wrapping `else` branch across slots 2 and 0.
        let mut d_arr3: VecDeque<[u8; 3]> = VecDeque {
            head: WrappedIndex::from_arbitrary_number(1),
            len: 1,
            buf: RawVec::with_capacity(3),
        };
        let a0: [u8; 3] = kani::any();
        let a1: [u8; 3] = kani::any();
        let iter_arr3 = SmallExactIter { pos: 0, len: 2, vals: [a0, a1, [0; 3]] };
        let dst_arr3 = d_arr3.to_wrapped_index(1);
        assert_eq!(dst_arr3.as_index(), 2);
        // SAFETY: `dst_arr3 == 2`, `head_room == 1 < 2`, free space == 2, `iter_arr3` yields 2 items.
        let w_arr3 = unsafe { d_arr3.write_iter_wrapping(dst_arr3, iter_arr3, 2) };
        assert_eq!(w_arr3, 2);
        assert_eq!(d_arr3.len(), 3);
        assert_eq!(d_arr3[1], a0);
        assert_eq!(d_arr3[2], a1);
        kani::cover(d_arr3.len() == 3 && d_arr3[2] == a1, "wiw unstubbed arr3 wrapped post");
    }

    /// 100% unstubbed end-to-end verification of `VecDeque::resize_with` (zero stubs,
    /// zero `#[kani::unwind]`): verifies a stateful `FnMut` generator across shrink,
    /// unchanged, grow-in-place (contiguous and wrapped), and grow-reallocate (empty and
    /// wrapped) paths with symbolic values, ZST (`()` and `Align16Zst`) contiguous and
    /// wrapped around `usize::MAX`, real compiler `ptr::drop_in_place` drop glue on a
    /// counting `Drop` type, and `LargeElem` (`size == 2048 > 1024`) hitting
    /// `RawVecInner::MIN_NON_ZERO_CAP == 1`. Concrete `(cap, head, old_len, new_len)`
    /// dispatch gives `Take::try_fold` constant repeat counts so CBMC terminates
    /// `RepeatWith::try_fold`'s `loop {}` with zero stubs and zero unwinds.
    #[kani::proof]
    fn check_resize_with_unstubbed_exact() {
        #[inline(always)]
        fn run_u8_case(cap: usize, head_idx: usize, old_len: usize, new_len: usize) {
            let buf =
                if cap == 0 { RawVec::new_in(Global) } else { RawVec::with_capacity_zeroed(cap) };
            let mut deque: VecDeque<u8> =
                VecDeque { head: WrappedIndex::from_arbitrary_number(head_idx), len: old_len, buf };
            let seed: u8 = kani::any();
            let mut next_val = seed;
            deque.resize_with(new_len, || {
                let v = next_val;
                next_val = next_val.wrapping_add(1);
                v
            });
            assert_eq!(deque.len(), new_len);
            if new_len > old_len {
                let added = new_len - old_len;
                assert_eq!(next_val, seed.wrapping_add(added as u8));
                assert_eq!(deque[old_len], seed);
                if added >= 2 {
                    assert_eq!(deque[old_len + 1], seed.wrapping_add(1));
                }
            } else {
                assert_eq!(next_val, seed);
            }
        }

        let case: u8 = kani::any_where(|&c| c < 6);
        kani::cover(case == 0, "rw unstubbed shrink wrapped");
        kani::cover(case == 1, "rw unstubbed unchanged");
        kani::cover(case == 2, "rw unstubbed grow in place contiguous");
        kani::cover(case == 3, "rw unstubbed grow in place wrapped");
        kani::cover(case == 4, "rw unstubbed grow reallocate from empty");
        kani::cover(case == 5, "rw unstubbed grow reallocate wrapped");
        match case {
            0 => run_u8_case(3, 2, 3, 1),
            1 => run_u8_case(3, 1, 2, 2),
            2 => run_u8_case(3, 0, 1, 3),
            // `cap = 3, head = 1, old_len = 1` => `dst = 2, head_room = 1 < 2`, hitting
            // `write_iter_wrapping`'s wrapping `else` branch across slots 2 and 0.
            3 => run_u8_case(3, 1, 1, 3),
            4 => run_u8_case(0, 0, 0, 3),
            5 => run_u8_case(2, 1, 2, 3),
            _ => unreachable!(),
        }
        kani::cover(case == 3, "rw unstubbed grow in place wrapped post");
        kani::cover(case == 5, "rw unstubbed grow reallocate wrapped post");

        // 2. Unstubbed ZST (`()` and `Align16Zst`) shrink, contiguous grow, and wrapped grow.
        #[inline(always)]
        fn run_zst_rw<T: kani::Arbitrary>(head_idx: usize, old_len: usize, new_len: usize) {
            let mut d: VecDeque<T> = VecDeque {
                head: WrappedIndex::from_arbitrary_number(head_idx),
                len: old_len,
                buf: RawVec::new_in(Global),
            };
            let mut calls = 0usize;
            d.resize_with(new_len, || {
                calls += 1;
                kani::any::<T>()
            });
            assert_eq!(d.len(), new_len);
            assert_eq!(calls, new_len.saturating_sub(old_len));
        }
        let zst_case: u8 = kani::any_where(|&c| c < 3);
        match zst_case {
            0 => {
                run_zst_rw::<()>(0, 0, 2);
                run_zst_rw::<Align16Zst>(0, 0, 2);
            }
            1 => {
                run_zst_rw::<()>(usize::MAX - 2, 1, 3);
                run_zst_rw::<Align16Zst>(usize::MAX - 2, 1, 3);
            }
            2 => {
                run_zst_rw::<()>(usize::MAX - 2, 3, 1);
                run_zst_rw::<Align16Zst>(usize::MAX - 2, 3, 1);
            }
            _ => unreachable!(),
        }

        // 3. Real unstubbed compiler drop glue on counting Drop elements during shrink + final drop.
        struct CountDrop<'a>(&'a core::cell::Cell<usize>);
        impl Drop for CountDrop<'_> {
            fn drop(&mut self) {
                self.0.set(self.0.get() + 1);
            }
        }
        #[inline(always)]
        fn run_drop_case(init_n: usize, shrink_n: usize) {
            let drops = core::cell::Cell::new(0usize);
            let mut d_drop: VecDeque<CountDrop<'_>> = VecDeque::with_capacity(3);
            d_drop.resize_with(init_n, || CountDrop(&drops));
            assert_eq!(drops.get(), 0);
            d_drop.resize_with(shrink_n, || CountDrop(&drops));
            assert_eq!(drops.get(), init_n - shrink_n);
            drop(d_drop);
            assert_eq!(drops.get(), init_n);
        }
        let drop_case: u8 = kani::any_where(|&c| c < 4);
        match drop_case {
            0 => run_drop_case(0, 0),
            1 => run_drop_case(2, 2),
            2 => run_drop_case(3, 1),
            3 => run_drop_case(3, 0),
            _ => unreachable!(),
        }

        // 4. Non-power-of-two `[u8; 3]` wrapped grow + reallocate via resize_with.
        let mut d_arr3: VecDeque<[u8; 3]> = VecDeque {
            head: WrappedIndex::from_arbitrary_number(1),
            len: 2,
            buf: RawVec::with_capacity_zeroed(2),
        };
        let fill_arr3: [u8; 3] = kani::any();
        d_arr3.resize_with(3, || fill_arr3);
        assert_eq!(d_arr3.len(), 3);
        assert_eq!(d_arr3[2], fill_arr3);

        // 5. LargeElem (size == 2048 > 1024) hits RawVecInner::MIN_NON_ZERO_CAP == 1.
        let mut d_large: VecDeque<LargeElem> = VecDeque::new();
        let tag: u8 = kani::any();
        d_large.resize_with(1, || LargeElem { tag, pad: [0; 2047] });
        assert_eq!(d_large.len(), 1);
        assert_eq!(d_large.capacity(), 1);
        assert_eq!(d_large[0].tag, tag);
    }
}
