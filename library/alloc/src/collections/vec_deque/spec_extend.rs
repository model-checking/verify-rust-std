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
mod verify_ch25_kani {
    use core::iter::Enumerate;
    use core::kani;
    use core::marker::PhantomData;
    use core::mem::SizedTypeProperties;
    use core::num::NonZero;

    use super::super::{VecDeque, WrappedIndex};
    use crate::alloc::{Allocator, Global};
    use crate::raw_vec::RawVec;

    /// Maximum single-object allocation in bytes permitted under CBMC `--object-bits 12`.
    /// With 12 object-ID bits on 64-bit targets, CBMC reserves 52 offset bits (51 signed bits),
    /// so `isize::MAX as usize >> 12` is the largest allocation size CBMC's memory model admits.
    const MAX_CBMC_ALLOC_BYTES: usize = (isize::MAX as usize) >> 12;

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

    /// Small unrolled exact iterator (`0..=2` items) with loop-free `fold` for unstubbed
    /// end-to-end checks and stub refinement of `VecDeque::write_iter`.
    struct SmallExactIter<T> {
        remaining: usize,
        vals: [T; 2],
    }

    impl<T: Copy> Iterator for SmallExactIter<T> {
        type Item = T;

        fn next(&mut self) -> Option<T> {
            match self.remaining {
                0 => None,
                1 => {
                    self.remaining = 0;
                    Some(self.vals[1])
                }
                _ => {
                    self.remaining = 1;
                    Some(self.vals[0])
                }
            }
        }

        fn size_hint(&self) -> (usize, Option<usize>) {
            (self.remaining, Some(self.remaining))
        }

        fn fold<B, F>(self, mut init: B, mut f: F) -> B
        where
            Self: Sized,
            F: FnMut(B, Self::Item) -> B,
        {
            match self.remaining {
                0 => init,
                1 => f(init, self.vals[0]),
                _ => {
                    init = f(init, self.vals[0]);
                    f(init, self.vals[1])
                }
            }
        }

        fn advance_by(&mut self, n: usize) -> Result<(), NonZero<usize>> {
            let step = self.remaining.min(n);
            self.remaining -= step;
            NonZero::new(n - step).map_or(Ok(()), Err)
        }
    }

    /// Construct an arbitrary well-formed `VecDeque<T>` with unbounded symbolic capacity
    /// (up to `MAX_CBMC_ALLOC_BYTES`), arbitrary symbolic `head`, and arbitrary symbolic `len`
    /// (covering empty, contiguous, and wrapped ring-buffer states, plus ZST `cap == usize::MAX`).
    /// Uses O(1) `RawVec::with_capacity_zeroed` so all `self.len` live elements have valid
    /// initialized storage for every tested shape (including `bool`, `Align16`, `TrackDrop`).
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
            let buf =
                if cap == 0 { RawVec::new_in(Global) } else { RawVec::with_capacity_zeroed(cap) };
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

    /// Inductive two-step model of `Enumerate::fold` for `VecDeque::write_iter`:
    /// for an unbounded iterator yielding `n` items, executes `fold` 0 times if `n == 0`,
    /// once at `i == 0` when `i == 0`, and twice consecutively at `(i - 1, prev)` then
    /// `(i, curr)` when `1 <= i < n` so the callback at `i` executes in a genuine
    /// subsequent-callback state (`*written > old_written`).
    trait EnumerateFoldStub: Iterator {
        fn fold<Acc, Fold>(self, init: Acc, fold: Fold) -> Acc
        where
            Self: Sized,
            Fold: FnMut(Acc, Self::Item) -> Acc;
    }

    impl<I: Iterator> EnumerateFoldStub for Enumerate<I> {
        fn fold<Acc, Fold>(mut self, mut init: Acc, mut fold: Fold) -> Acc
        where
            Fold: FnMut(Acc, Self::Item) -> Acc,
        {
            let (_, high) = self.size_hint();
            let n = high.expect("Enumerate::fold inductive stub requires finite upper bound");
            if n == 0 {
                init
            } else {
                let i: usize = kani::any_where(|&idx| idx < n);
                if i == 0 {
                    match self.nth(0) {
                        Some(item) => fold(init, item),
                        None => init,
                    }
                } else {
                    if let Some(prev) = self.nth(i - 1) {
                        init = fold(init, prev);
                        if let Some(curr) = self.next() {
                            init = fold(init, curr);
                        }
                    }
                    init
                }
            }
        }
    }

    impl<T, A: Allocator> VecDeque<T, A> {
        /// Contract-checking O(1) stub for `VecDeque::write_iter` used inside
        /// `check_write_iter_wrapping_*`: asserts `write_iter`'s structural precondition
        /// and exact headroom on the harness's `SymbolicIter`/`Take<ByRefSized<SymbolicIter>>`,
        /// advances `iter` in O(1) via `next` + `advance_by` (preserving `ByRefSized(&mut iter)`
        /// state across the two wrapped writes), executes `buffer_write` at an arbitrary
        /// symbolic index in `0..actual` with the real yielded item, and updates
        /// `*written += actual`.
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

        /// Contract-checking O(1) stub for `VecDeque::write_iter_wrapping` used inside
        /// `check_resize_with_*`: asserts `write_iter_wrapping`'s full `#[safety::requires]`
        /// contract (including `dst == self.to_wrapped_index(self.len)`), samples a real
        /// yielded item from `iter.next()` and writes it at an arbitrary logical offset
        /// `0 <= k < actual` (wrapped modulo `cap` via `self.wrap_add(dst, k)`), updates
        /// `self.len += actual`, and returns `actual`.
        /// Needed because Kani 0.68.0's `#[kani::stub_verified]` havocs slice `modifies`
        /// targets via an O(`cap`) `slice::fill_with` loop; soundness is discharged by
        /// `check_write_iter_wrapping_*` (`#[kani::proof_for_contract(VecDeque::write_iter_wrapping)]`).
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
        let mut written: usize = kani::any_where(|&w| w <= usize::MAX - iter_len);

        kani::cover(iter_len == 0, "write_iter empty");
        kani::cover(iter_len == 1, "write_iter single callback");
        kani::cover(iter_len >= 2, "write_iter subsequent callbacks");
        kani::cover(iter_len > 0 && iter_len < headroom, "write_iter non-empty interior");
        kani::cover(iter_len > 0 && iter_len == headroom, "write_iter full headroom");

        // SAFETY: `dst_idx <= cap`, `iter_len <= cap - dst_idx`, and `written + iter_len <= usize::MAX`.
        unsafe {
            deque.write_iter(WrappedIndex::from_arbitrary_number(dst_idx), iter, &mut written);
        }
    }

    fn verify_write_iter_impl<T: kani::Arbitrary>() {
        let mut deque: VecDeque<T> = any_unbounded_deque();
        let cap = deque.capacity();
        let dst_idx: usize = kani::any_where(|&d| d <= cap);
        let headroom = cap - dst_idx;
        let iter_len: usize = kani::any_where(|&n| n <= headroom);
        let iter: SymbolicIter<T> = SymbolicIter::new(iter_len, iter_len, iter_len);
        let mut written: usize = kani::any_where(|&w| w <= usize::MAX - iter_len);

        kani::cover(iter_len == 0, "write_iter empty");
        kani::cover(iter_len == 1, "write_iter single callback");
        kani::cover(iter_len >= 2, "write_iter subsequent callbacks");
        kani::cover(iter_len > 0 && iter_len < headroom, "write_iter non-empty interior");
        kani::cover(iter_len > 0 && iter_len == headroom, "write_iter full headroom");
        kani::cover(cap == 0, "write_iter zero capacity");
        kani::cover(deque.head.as_index() + deque.len > cap, "write_iter wrapped deque");

        // SAFETY: `dst_idx <= cap`, `iter_len <= cap - dst_idx`, and `written + iter_len <= usize::MAX`.
        unsafe {
            deque.write_iter(WrappedIndex::from_arbitrary_number(dst_idx), iter, &mut written);
        }
    }

    fn verify_write_iter_unstubbed_exact_impl<T: kani::Arbitrary + Copy + PartialEq>() {
        let mut deque: VecDeque<T> = any_unbounded_deque();
        let cap = deque.capacity();
        let dst_idx: usize = kani::any_where(|&d| d <= cap);
        let headroom = cap - dst_idx;
        let count: usize = kani::any_where(|&n| n <= 2 && n <= headroom);
        let v0: T = kani::any();
        let v1: T = kani::any();
        let iter = SmallExactIter { remaining: count, vals: [v0, v1] };
        let start_written: usize = kani::any_where(|&w| w <= usize::MAX - count);
        let mut written = start_written;

        kani::cover(count == 0, "write_iter unstubbed empty");
        kani::cover(count == 1, "write_iter unstubbed single");
        kani::cover(count == 2, "write_iter unstubbed pair");

        // SAFETY: `dst_idx + count <= cap` and `start_written + count <= usize::MAX`.
        unsafe {
            deque.write_iter(WrappedIndex::from_arbitrary_number(dst_idx), iter, &mut written);
        }
        assert_eq!(written, start_written + count);
        if !T::IS_ZST && count >= 1 {
            // SAFETY: `dst_idx < cap` was just written by `write_iter`.
            assert!(unsafe { deque.ptr().add(dst_idx).read() } == v0);
        }
        if !T::IS_ZST && count == 2 {
            // SAFETY: `dst_idx + 1 < cap` was just written by `write_iter`.
            assert!(unsafe { deque.ptr().add(dst_idx + 1).read() } == v1);
        }

        // Stub refinement check: `write_iter_contract_stub` agrees on exact `*written` delta
        // and consumes the iterator completely on the same inputs.
        let mut stub_written = start_written;
        let stub_iter = SmallExactIter { remaining: count, vals: [v0, v1] };
        unsafe {
            deque.write_iter_contract_stub(
                WrappedIndex::from_arbitrary_number(dst_idx),
                stub_iter,
                &mut stub_written,
            );
        }
        assert_eq!(stub_written, written);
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
        kani::cover(head_room >= len && actual == len, "write_iter_wrapping contiguous exact");
        kani::cover(head_room < len && actual == len, "write_iter_wrapping wrapped exact");
        kani::cover(head_room < len && actual < len, "write_iter_wrapping wrapped partial");
        kani::cover(actual == 0, "write_iter_wrapping empty yield");

        let old_len = deque.len;
        // SAFETY: `dst == to_wrapped_index(self.len)`, `len <= cap - deque.len`, and `iter` yields `actual <= len`.
        let written = unsafe { deque.write_iter_wrapping(dst, iter, len) };
        assert_eq!(written, actual);
        assert_eq!(deque.len, old_len + actual);
    }

    fn verify_resize_with_zst_impl<T: kani::Arbitrary>() {
        let mut deque: VecDeque<T> = any_unbounded_deque();
        let cap = deque.capacity();
        let old_len = deque.len;
        let new_len: usize = kani::any();

        kani::cover(new_len < old_len, "resize_with shrink");
        kani::cover(new_len == old_len, "resize_with unchanged");
        kani::cover(new_len > old_len && new_len <= cap, "resize_with grow in place");

        deque.resize_with(new_len, || kani::any());
        assert_eq!(deque.len(), new_len);
        assert!(deque.len() <= deque.capacity());
        assert!(deque.head.as_index() < deque.capacity());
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

        kani::cover(new_len < old_len, "resize_with shrink");
        kani::cover(new_len == old_len, "resize_with unchanged");
        kani::cover(new_len > old_len && new_len <= cap, "resize_with grow in place");
        kani::cover(new_len > cap, "resize_with grow reallocate");
        kani::cover(
            new_len > cap && deque.head.as_index() + old_len > cap,
            "resize_with grow reallocate wrapped",
        );

        deque.resize_with(new_len, || kani::any());
        assert_eq!(deque.len(), new_len);
        assert!(deque.len() <= deque.capacity());
        assert!(deque.capacity() == 0 || deque.head.as_index() < deque.capacity());
    }

    fn verify_resize_with_shrink_impl<T: kani::Arbitrary>() {
        let mut deque: VecDeque<T> = any_unbounded_deque();
        let cap = deque.capacity();
        let old_len = deque.len;
        let new_len: usize = kani::any_where(|&n| n <= old_len);

        kani::cover(new_len < old_len, "resize_with shrink");
        kani::cover(new_len == old_len, "resize_with unchanged");
        kani::cover(
            new_len < old_len && deque.head.as_index() + old_len > cap,
            "resize_with shrink wrapped",
        );

        deque.resize_with(new_len, || kani::any());
        assert_eq!(deque.len(), new_len);
        assert!(deque.len() <= deque.capacity());
        assert!(deque.capacity() == 0 || deque.head.as_index() < deque.capacity());
    }

    fn verify_resize_with_grow_impl<T: kani::Arbitrary>() {
        let mut deque: VecDeque<T> = any_unbounded_deque();
        let cap = deque.capacity();
        let old_len = deque.len;
        let max_final_cap = MAX_CBMC_ALLOC_BYTES / size_of::<T>();
        let new_len: usize = kani::any_where(|&n| n > old_len && n <= max_final_cap);
        kani::assume(new_len <= cap || cap <= max_final_cap / 2);

        kani::cover(new_len <= cap, "resize_with grow in place");
        kani::cover(new_len > cap && cap == 0, "resize_with grow reallocate from empty");
        kani::cover(
            new_len > cap && cap > 0 && deque.head.as_index() + old_len > cap,
            "resize_with grow reallocate wrapped",
        );

        deque.resize_with(new_len, || kani::any());
        assert_eq!(deque.len(), new_len);
        assert!(deque.len() <= deque.capacity());
        assert!(deque.head.as_index() < deque.capacity());
    }

    macro_rules! define_zst_shape_harnesses {
        ($wi_name:ident, $wiw_name:ident, $rw_name:ident, $ty:ty) => {
            #[kani::proof_for_contract(VecDeque::write_iter)]
            #[kani::stub(
                            <Enumerate<SymbolicIter<$ty>> as core::iter::Iterator>::fold,
                            <Enumerate<SymbolicIter<$ty>> as EnumerateFoldStub>::fold
                        )]
            fn $wi_name() {
                verify_write_iter_zst_impl::<$ty>();
            }

            #[kani::proof_for_contract(VecDeque::write_iter_wrapping)]
            #[kani::stub(VecDeque::write_iter, VecDeque::write_iter_contract_stub)]
            fn $wiw_name() {
                verify_write_iter_wrapping_impl::<$ty>();
            }

            #[kani::proof]
            #[kani::stub(
                VecDeque::write_iter_wrapping,
                VecDeque::write_iter_wrapping_contract_stub
            )]
            fn $rw_name() {
                verify_resize_with_zst_impl::<$ty>();
            }
        };
    }

    macro_rules! define_shape_harnesses {
        ($wi_name:ident, $wiw_name:ident, $rw_name:ident, $ty:ty) => {
            #[kani::proof_for_contract(VecDeque::write_iter)]
            #[kani::stub(
                            <Enumerate<SymbolicIter<$ty>> as core::iter::Iterator>::fold,
                            <Enumerate<SymbolicIter<$ty>> as EnumerateFoldStub>::fold
                        )]
            fn $wi_name() {
                verify_write_iter_impl::<$ty>();
            }

            #[kani::proof_for_contract(VecDeque::write_iter_wrapping)]
            #[kani::stub(VecDeque::write_iter, VecDeque::write_iter_contract_stub)]
            fn $wiw_name() {
                verify_write_iter_wrapping_impl::<$ty>();
            }

            #[kani::proof]
            #[kani::stub(
                VecDeque::write_iter_wrapping,
                VecDeque::write_iter_wrapping_contract_stub
            )]
            fn $rw_name() {
                verify_resize_with_impl::<$ty>();
            }
        };
    }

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
    define_shape_harnesses!(
        check_write_iter_u8,
        check_write_iter_wrapping_u8,
        check_resize_with_u8,
        u8
    );
    define_shape_harnesses!(
        check_write_iter_bool,
        check_write_iter_wrapping_bool,
        check_resize_with_bool,
        bool
    );
    define_shape_harnesses!(
        check_write_iter_u64,
        check_write_iter_wrapping_u64,
        check_resize_with_u64,
        u64
    );
    define_shape_harnesses!(
        check_write_iter_align16,
        check_write_iter_wrapping_align16,
        check_resize_with_align16,
        Align16
    );

    #[kani::proof_for_contract(VecDeque::write_iter)]
    #[kani::stub(
        <Enumerate<SymbolicIter<TrackDrop>> as core::iter::Iterator>::fold,
        <Enumerate<SymbolicIter<TrackDrop>> as EnumerateFoldStub>::fold
    )]
    #[kani::stub(core::ptr::drop_in_place, drop_in_place_track_drop_stub)]
    fn check_write_iter_track_drop() {
        verify_write_iter_impl::<TrackDrop>();
    }

    #[kani::proof_for_contract(VecDeque::write_iter_wrapping)]
    #[kani::stub(VecDeque::write_iter, VecDeque::write_iter_contract_stub)]
    #[kani::stub(core::ptr::drop_in_place, drop_in_place_track_drop_stub)]
    fn check_write_iter_wrapping_track_drop() {
        verify_write_iter_wrapping_impl::<TrackDrop>();
    }

    #[kani::proof]
    #[kani::stub(VecDeque::write_iter_wrapping, VecDeque::write_iter_wrapping_contract_stub)]
    #[kani::stub(core::ptr::drop_in_place, drop_in_place_track_drop_stub)]
    fn check_resize_with_track_drop() {
        verify_resize_with_impl::<TrackDrop>();
    }

    #[kani::proof_for_contract(VecDeque::write_iter)]
    #[kani::stub(
        <Enumerate<SymbolicIter<[u8; 3]>> as core::iter::Iterator>::fold,
        <Enumerate<SymbolicIter<[u8; 3]>> as EnumerateFoldStub>::fold
    )]
    fn check_write_iter_arr3() {
        verify_write_iter_impl::<[u8; 3]>();
    }

    #[kani::proof_for_contract(VecDeque::write_iter_wrapping)]
    #[kani::stub(VecDeque::write_iter, VecDeque::write_iter_contract_stub)]
    fn check_write_iter_wrapping_arr3() {
        verify_write_iter_wrapping_impl::<[u8; 3]>();
    }

    #[kani::proof]
    #[kani::stub(VecDeque::write_iter_wrapping, VecDeque::write_iter_wrapping_contract_stub)]
    fn check_resize_with_arr3_shrink() {
        verify_resize_with_shrink_impl::<[u8; 3]>();
    }

    #[kani::proof]
    #[kani::stub(VecDeque::write_iter_wrapping, VecDeque::write_iter_wrapping_contract_stub)]
    fn check_resize_with_arr3_grow() {
        verify_resize_with_grow_impl::<[u8; 3]>();
    }

    #[kani::proof]
    fn check_write_iter_unstubbed_exact() {
        verify_write_iter_unstubbed_exact_impl::<()>();
        verify_write_iter_unstubbed_exact_impl::<u8>();
    }
}
