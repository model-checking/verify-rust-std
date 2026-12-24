use core::iter::{
    FusedIterator, InPlaceIterable, SourceIter, TrustedFused, TrustedLen,
    TrustedRandomAccessNoCoerce,
};
#[cfg(kani)]
use core::kani;
use core::marker::PhantomData;
use core::mem::{ManuallyDrop, MaybeUninit, SizedTypeProperties};
use core::num::NonZero;
#[cfg(not(no_global_oom_handling))]
use core::ops::Deref;
use core::panic::UnwindSafe;
use core::ptr::{self, NonNull};
use core::{array, fmt, slice};

use safety::requires;

#[cfg(not(no_global_oom_handling))]
use super::AsVecIntoIter;
use crate::alloc::{Allocator, Global};
#[cfg(not(no_global_oom_handling))]
use crate::collections::VecDeque;
use crate::raw_vec::RawVec;

macro non_null {
    (mut $place:expr, $t:ident) => {{
        #![allow(unused_unsafe)] // we're sometimes used within an unsafe block
        // ignore-tidy-undocumented-unsafe
        unsafe { &mut *((&raw mut $place) as *mut NonNull<$t>) }
    }},
    ($place:expr, $t:ident) => {{
        #![allow(unused_unsafe)] // we're sometimes used within an unsafe block
        // ignore-tidy-undocumented-unsafe
        unsafe { *((&raw const $place) as *const NonNull<$t>) }
    }},
}

/// An iterator that moves out of a vector.
///
/// This `struct` is created by the `into_iter` method on [`Vec`](super::Vec)
/// (provided by the [`IntoIterator`] trait).
///
/// # Example
///
/// ```
/// let v = vec![0, 1, 2];
/// let iter: std::vec::IntoIter<_> = v.into_iter();
/// ```
#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_insignificant_dtor]
pub struct IntoIter<
    T,
    #[stable(feature = "vec_into_iter_allocator", since = "1.101.0")] A: Allocator = Global,
> {
    pub(super) buf: NonNull<T>,
    pub(super) phantom: PhantomData<T>,
    pub(super) cap: usize,
    // the drop impl reconstructs a RawVec from buf, cap and alloc
    // to avoid dropping the allocator twice we need to wrap it into ManuallyDrop
    pub(super) alloc: ManuallyDrop<A>,
    pub(super) ptr: NonNull<T>,
    /// If T is a ZST, this is actually ptr+len. This encoding is picked so that
    /// ptr == end is a quick test for the Iterator being empty, that works
    /// for both ZST and non-ZST.
    /// For non-ZSTs the pointer is treated as `NonNull<T>`
    pub(super) end: *const T,
}

// Manually mirroring what `Vec` has,
// because otherwise we get `T: RefUnwindSafe` from `NonNull`.
#[stable(feature = "catch_unwind", since = "1.9.0")]
impl<T: UnwindSafe, A: Allocator + UnwindSafe> UnwindSafe for IntoIter<T, A> {}

#[stable(feature = "vec_intoiter_debug", since = "1.13.0")]
impl<T: fmt::Debug, A: Allocator> fmt::Debug for IntoIter<T, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("IntoIter").field(&self.as_slice()).finish()
    }
}

impl<T, A: Allocator> IntoIter<T, A> {
    /// Returns the remaining items of this iterator as a slice.
    ///
    /// # Examples
    ///
    /// ```
    /// let vec = vec!['a', 'b', 'c'];
    /// let mut into_iter = vec.into_iter();
    /// assert_eq!(into_iter.as_slice(), &['a', 'b', 'c']);
    /// let _ = into_iter.next().unwrap();
    /// assert_eq!(into_iter.as_slice(), &['b', 'c']);
    /// ```
    #[stable(feature = "vec_into_iter_as_slice", since = "1.15.0")]
    pub fn as_slice(&self) -> &[T] {
        // ignore-tidy-undocumented-unsafe
        unsafe { slice::from_raw_parts(self.ptr.as_ptr(), self.len()) }
    }

    /// Returns the remaining items of this iterator as a mutable slice.
    ///
    /// # Examples
    ///
    /// ```
    /// let vec = vec!['a', 'b', 'c'];
    /// let mut into_iter = vec.into_iter();
    /// assert_eq!(into_iter.as_slice(), &['a', 'b', 'c']);
    /// into_iter.as_mut_slice()[2] = 'z';
    /// assert_eq!(into_iter.next().unwrap(), 'a');
    /// assert_eq!(into_iter.next().unwrap(), 'b');
    /// assert_eq!(into_iter.next().unwrap(), 'z');
    /// ```
    #[stable(feature = "vec_into_iter_as_slice", since = "1.15.0")]
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        // ignore-tidy-undocumented-unsafe
        unsafe { &mut *self.as_raw_mut_slice() }
    }

    /// Returns a reference to the underlying allocator.
    #[stable(feature = "vec_into_iter_allocator", since = "1.101.0")]
    #[inline]
    pub fn allocator(&self) -> &A {
        &self.alloc
    }

    fn as_raw_mut_slice(&mut self) -> *mut [T] {
        self.ptr.as_ptr().cast_slice(self.len())
    }

    /// Drops remaining elements and relinquishes the backing allocation.
    ///
    /// This method guarantees it won't panic before relinquishing the backing
    /// allocation.
    ///
    /// This is roughly equivalent to the following, but more efficient
    ///
    /// ```
    /// # let mut vec = Vec::<u8>::with_capacity(10);
    /// # let ptr = vec.as_mut_ptr();
    /// # let mut into_iter = vec.into_iter();
    /// let mut into_iter = std::mem::replace(&mut into_iter, Vec::new().into_iter());
    /// (&mut into_iter).for_each(drop);
    /// std::mem::forget(into_iter);
    /// # // FIXME(https://github.com/rust-lang/miri/issues/3670):
    /// # // use -Zmiri-disable-leak-check instead of unleaking in tests meant to leak.
    /// # drop(unsafe { Vec::<u8>::from_raw_parts(ptr, 0, 10) });
    /// ```
    ///
    /// This method is used by in-place iteration, refer to the vec::in_place_collect
    /// documentation for an overview.
    #[cfg(not(no_global_oom_handling))]
    pub(super) fn forget_allocation_drop_remaining(&mut self) {
        let remaining = self.as_raw_mut_slice();

        // overwrite the individual fields instead of creating a new
        // struct and then overwriting &mut self.
        // this creates less assembly
        self.cap = 0;
        self.buf = RawVec::new().non_null();
        self.ptr = self.buf;
        self.end = self.buf.as_ptr();

        // Dropping the remaining elements can panic, so this needs to be
        // done only after updating the other fields.
        // ignore-tidy-undocumented-unsafe
        unsafe {
            ptr::drop_in_place(remaining);
        }
    }

    /// Forgets to Drop the remaining elements while still allowing the backing allocation to be freed.
    ///
    /// This method does not consume `self`, and leaves deallocation to `impl Drop for IntoIter`.
    /// If consuming `self` is possible, consider calling
    /// [`Self::forget_remaining_elements_and_dealloc()`] instead.
    pub(crate) fn forget_remaining_elements(&mut self) {
        // For the ZST case, it is crucial that we mutate `end` here, not `ptr`.
        // `ptr` must stay aligned, while `end` may be unaligned.
        self.end = self.ptr.as_ptr();
    }

    /// Forgets to Drop the remaining elements and frees the backing allocation.
    /// Consuming version of [`Self::forget_remaining_elements()`].
    ///
    /// This can be used in place of `drop(self)` when `self` is known to be exhausted,
    /// to avoid producing a needless `drop_in_place::<[T]>()`.
    #[inline]
    pub(crate) fn forget_remaining_elements_and_dealloc(self) {
        let mut this = ManuallyDrop::new(self);
        // SAFETY: `this` is in ManuallyDrop, so it will not be double-freed.
        unsafe {
            this.dealloc_only();
        }
    }

    /// Frees the allocation, without checking or dropping anything else.
    ///
    /// The safe version of this method is [`Self::forget_remaining_elements_and_dealloc()`].
    /// This function exists only to share code between that method and the `impl Drop`.
    ///
    /// # Safety
    ///
    /// This function must only be called with an [`IntoIter`] that is not going to be dropped
    /// or otherwise used in any way, either because it is being forgotten or because its `Drop`
    /// is already executing; otherwise a double-free will occur, and possibly a read from freed
    /// memory if there are any remaining elements.
    #[inline]
    unsafe fn dealloc_only(&mut self) {
        // SAFETY: our caller promises not to touch `*self` again.
        let alloc = unsafe { ManuallyDrop::take(&mut self.alloc) };
        // SAFETY: We're using this to deallocate a preexisting `RawVec`.
        let _ = unsafe { RawVec::from_nonnull_in(self.buf, self.cap, alloc) };
    }

    #[cfg(not(no_global_oom_handling))]
    #[inline]
    pub(crate) fn into_vecdeque(self) -> VecDeque<T, A> {
        // Keep our `Drop` impl from dropping the elements and the allocator
        let mut this = ManuallyDrop::new(self);

        let buf = this.buf.as_ptr();
        let initialized = if T::IS_ZST || this.len() == 0 {
            // All the pointers are the same for ZSTs, so it's fine to
            // say that they're all at the beginning of the "allocation".
            // For non-ZSTs, we have length 0, so we can choose the (empty)
            // range to be at the start of the buffer.
            //
            // Due to `0` ≤ `this.len()` ≤ `this.cap`, the range is well-formed,
            // and due to the argument above it spans exactly the elements of
            // this iterator. Because `init.start` = `0`, it follows that either
            // `init.start` < `cap` or `cap` = `init.start` = `0`; thus the range
            // satisfies the requirements of `from_contiguous_raw_parts_in`.
            0..this.len()
        } else {
            // SAFETY: `this.ptr` and `this.end` are created via offsets of `this.buf`,
            // so they point to the same allocation. We have `this.buf` ≤ `this.ptr` ≤ `this.end`,
            // so this cannot wrap, and will produce a well-formed range that spans exactly
            // the elements of this iterator.
            //
            // Additionally, due to `end ≤ buf + cap`, we have `init.start` ≤ `init.end` ≤ `cap`.
            // Due to the length check above, `init.start < cap`, so the range satisfies the
            // requirements of `from_contiguous_raw_parts_in`.
            unsafe { this.ptr.offset_from_unsigned(this.buf)..this.end.offset_from_unsigned(buf) }
        };

        let cap = this.cap;
        // SAFETY: `this` is forgotten afterwards, so we can move out the allocator.
        let alloc = unsafe { ManuallyDrop::take(&mut this.alloc) };

        // SAFETY: This allocation originally came from a `Vec`, so it satisfies all
        // requirements for the `buf` pointer with capacity `cap` allocated in `alloc`.
        // Correctness of `initialized` was shown above.
        unsafe { VecDeque::from_contiguous_raw_parts_in(buf, initialized, cap, alloc) }
    }
}

#[stable(feature = "vec_intoiter_as_ref", since = "1.46.0")]
impl<T, A: Allocator> AsRef<[T]> for IntoIter<T, A> {
    fn as_ref(&self) -> &[T] {
        self.as_slice()
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T: Send, A: Allocator + Send> Send for IntoIter<T, A> {}
#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T: Sync, A: Allocator + Sync> Sync for IntoIter<T, A> {}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A: Allocator> Iterator for IntoIter<T, A> {
    type Item = T;

    #[inline]
    fn next(&mut self) -> Option<T> {
        let ptr = if T::IS_ZST {
            if self.ptr.as_ptr() == self.end as *mut T {
                return None;
            }
            // `ptr` has to stay where it is to remain aligned, so we reduce the length by 1 by
            // reducing the `end`.
            self.end = self.end.wrapping_byte_sub(1);
            self.ptr
        } else {
            if self.ptr.as_ptr() == self.end.cast_mut() {
                return None;
            }
            let old = self.ptr;
            // ignore-tidy-undocumented-unsafe
            self.ptr = unsafe { old.add(1) };
            old
        };
        // ignore-tidy-undocumented-unsafe
        Some(unsafe { ptr.read() })
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let exact = if T::IS_ZST {
            self.end.addr().wrapping_sub(self.ptr.as_ptr().addr())
        } else {
            // ignore-tidy-undocumented-unsafe
            unsafe { self.end.offset_from_unsigned(self.ptr.as_ptr()) }
        };
        (exact, Some(exact))
    }

    #[inline]
    fn advance_by(&mut self, n: usize) -> Result<(), NonZero<usize>> {
        let step_size = self.len().min(n);
        let to_drop = self.ptr.as_ptr().cast_slice(step_size);
        if T::IS_ZST {
            // See `next` for why we sub `end` here.
            self.end = self.end.wrapping_byte_sub(step_size);
        } else {
            // SAFETY: the min() above ensures that step_size is in bounds
            self.ptr = unsafe { self.ptr.add(step_size) };
        }
        // SAFETY: the min() above ensures that step_size is in bounds
        unsafe {
            ptr::drop_in_place(to_drop);
        }
        NonZero::new(n - step_size).map_or(Ok(()), Err)
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn last(mut self) -> Option<T> {
        self.next_back()
    }

    #[inline]
    fn next_chunk<const N: usize>(&mut self) -> Result<[T; N], core::array::IntoIter<T, N>> {
        let mut raw_ary = [const { MaybeUninit::uninit() }; N];

        let len = self.len();

        if T::IS_ZST {
            if len < N {
                self.forget_remaining_elements();
                // SAFETY: ZSTs can be conjured ex nihilo, only the amount has to be correct
                return Err(unsafe { array::IntoIter::new_unchecked(raw_ary, 0..len) });
            }

            self.end = self.end.wrapping_byte_sub(N);
            // SAFETY: ditto
            return Ok(unsafe { raw_ary.transpose().assume_init() });
        }

        if len < N {
            // SAFETY: `len` indicates that this many elements are available and we
            // just checked that it fits into the array.
            unsafe {
                ptr::copy_nonoverlapping(self.ptr.as_ptr(), raw_ary.as_mut_ptr() as *mut T, len);
                self.forget_remaining_elements();
                return Err(array::IntoIter::new_unchecked(raw_ary, 0..len));
            }
        }

        // SAFETY: `len` is larger than the array size. Copy a fixed amount here to fully initialize
        // the array.
        unsafe {
            ptr::copy_nonoverlapping(self.ptr.as_ptr(), raw_ary.as_mut_ptr() as *mut T, N);
            self.ptr = self.ptr.add(N);
            Ok(raw_ary.transpose().assume_init())
        }
    }

    #[inline]
    fn fold<B, F>(mut self, mut accum: B, mut f: F) -> B
    where
        F: FnMut(B, T) -> B,
    {
        if T::IS_ZST {
            #[cfg_attr(
                all(kani, not(no_global_oom_handling)),
                safety::loop_invariant(verify::zst_cursor(self.buf, self.ptr))
            )]
            while self.ptr.as_ptr() != self.end.cast_mut() {
                // SAFETY: we just checked that `self.ptr` is in bounds.
                let tmp = unsafe { self.ptr.read() };
                // See `next` for why we subtract from `end` here.
                self.end = self.end.wrapping_byte_sub(1);
                accum = f(accum, tmp);
            }
        } else {
            // SAFETY: `self.end` can only be null if `T` is a ZST.
            #[cfg_attr(
                all(kani, not(no_global_oom_handling)),
                safety::loop_invariant(verify::cursor_range(
                    self.buf,
                    self.ptr,
                    self.end,
                    self.cap,
                    on_entry((self.buf, self.ptr, self.end, self.cap)),
                ))
            )]
            while self.ptr.as_ptr() != self.end.cast_mut() {
                // SAFETY: we just checked that `self.ptr` is in bounds.
                let tmp = unsafe { self.ptr.read() };
                // SAFETY: the maximum this can be is `self.end`.
                // Increment `self.ptr` first to avoid double dropping in the event of a panic.
                self.ptr = unsafe { self.ptr.add(1) };
                accum = f(accum, tmp);
            }
        }

        // There are in fact no remaining elements to forget, but by doing this we can avoid
        // potentially generating a needless loop to drop the elements that cannot exist at
        // this point.
        self.forget_remaining_elements_and_dealloc();

        accum
    }

    #[inline]
    fn try_fold<B, F, R>(&mut self, mut accum: B, mut f: F) -> R
    where
        Self: Sized,
        F: FnMut(B, Self::Item) -> R,
        R: core::ops::Try<Output = B>,
    {
        if T::IS_ZST {
            #[cfg_attr(
                all(kani, not(no_global_oom_handling)),
                safety::loop_invariant(verify::zst_cursor(self.buf, self.ptr))
            )]
            while self.ptr.as_ptr() != self.end.cast_mut() {
                // SAFETY: we just checked that `self.ptr` is in bounds.
                let tmp = unsafe { self.ptr.read() };
                // See `next` for why we subtract from `end` here.
                self.end = self.end.wrapping_byte_sub(1);
                accum = f(accum, tmp)?;
            }
        } else {
            // SAFETY: `self.end` can only be null if `T` is a ZST.
            #[cfg_attr(
                all(kani, not(no_global_oom_handling)),
                safety::loop_invariant(verify::cursor_range(
                    self.buf,
                    self.ptr,
                    self.end,
                    self.cap,
                    on_entry((self.buf, self.ptr, self.end, self.cap)),
                ))
            )]
            while self.ptr != non_null!(self.end, T) {
                // SAFETY: we just checked that `self.ptr` is in bounds.
                let tmp = unsafe { self.ptr.read() };
                // SAFETY: the maximum this can be is `self.end`.
                // Increment `self.ptr` first to avoid double dropping in the event of a panic.
                self.ptr = unsafe { self.ptr.add(1) };
                accum = f(accum, tmp)?;
            }
        }
        R::from_output(accum)
    }

    #[requires(i < self.len())]
    #[cfg_attr(kani, kani::modifies(self))]
    unsafe fn __iterator_get_unchecked(&mut self, i: usize) -> T
    where
        Self: TrustedRandomAccessNoCoerce,
    {
        // SAFETY: the caller must guarantee that `i` is in bounds of the
        // `Vec<T>`, so `i` cannot overflow an `isize`, and the `self.ptr.add(i)`
        // is guaranteed to pointer to an element of the `Vec<T>` and
        // thus guaranteed to be valid to dereference.
        //
        // Also note the implementation of `Self: TrustedRandomAccess` requires
        // that `T: Copy` so reading elements from the buffer doesn't invalidate
        // them for `Drop`.
        unsafe { self.ptr.add(i).read() }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A: Allocator> DoubleEndedIterator for IntoIter<T, A> {
    #[inline]
    fn next_back(&mut self) -> Option<T> {
        if T::IS_ZST {
            if self.ptr.as_ptr() == self.end as *mut _ {
                return None;
            }
            // See above for why 'ptr.offset' isn't used
            self.end = self.end.wrapping_byte_sub(1);
            // Note that even though this is next_back() we're reading from `self.ptr`, not
            // `self.end`. We track our length using the byte offset from `self.ptr` to `self.end`,
            // so the end pointer may not be suitably aligned for T.
            // ignore-tidy-undocumented-unsafe
            Some(unsafe { ptr::read(self.ptr.as_ptr()) })
        } else {
            if self.ptr.as_ptr() == self.end.cast_mut() {
                return None;
            }
            // ignore-tidy-undocumented-unsafe
            unsafe {
                self.end = self.end.sub(1);
                Some(ptr::read(self.end))
            }
        }
    }

    #[inline]
    fn next_chunk_back<const N: usize>(&mut self) -> Result<[T; N], core::array::IntoIter<T, N>> {
        let mut raw_ary = [const { MaybeUninit::uninit() }; N];

        let len = self.len();

        if T::IS_ZST {
            if len < N {
                self.forget_remaining_elements();
                // SAFETY: ZSTs can be conjured ex nihilo, only the amount has to be correct
                return Err(unsafe { array::IntoIter::new_unchecked(raw_ary, N - len..N) });
            }

            self.end = self.end.wrapping_byte_sub(N);
            // SAFETY: ditto
            return Ok(unsafe { MaybeUninit::array_assume_init(raw_ary) });
        }

        if len < N {
            // SAFETY: `len` indicates that this many elements are available
            // and we just checked that it fits into the array.
            unsafe {
                ptr::copy_nonoverlapping(self.ptr.as_ptr(), raw_ary.as_mut_ptr() as *mut T, len);
                self.forget_remaining_elements();
                return Err(array::IntoIter::new_unchecked(raw_ary, 0..len));
            }
        }

        // SAFETY: `len` is larger than the array size. Copy a fixed amount here to fully initialize
        // the array.
        unsafe {
            ptr::copy_nonoverlapping(
                self.ptr.add(len - N).as_ptr(),
                raw_ary.as_mut_ptr() as *mut T,
                N,
            );
            self.end = self.end.sub(N);
            Ok(MaybeUninit::array_assume_init(raw_ary))
        }
    }

    #[inline]
    fn advance_back_by(&mut self, n: usize) -> Result<(), NonZero<usize>> {
        let step_size = self.len().min(n);
        if T::IS_ZST {
            // SAFETY: same as for advance_by()
            self.end = self.end.wrapping_byte_sub(step_size);
        } else {
            // SAFETY: same as for advance_by()
            self.end = unsafe { self.end.sub(step_size) };
        }
        let to_drop = if T::IS_ZST {
            // ZST may cause unalignment
            ptr::NonNull::<T>::dangling().as_ptr().cast_slice(step_size)
        } else {
            self.end.cast::<T>().cast_mut().cast_slice(step_size)
        };
        // SAFETY: same as for advance_by()
        unsafe {
            ptr::drop_in_place(to_drop);
        }
        NonZero::new(n - step_size).map_or(Ok(()), Err)
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A: Allocator> ExactSizeIterator for IntoIter<T, A> {
    fn is_empty(&self) -> bool {
        if T::IS_ZST {
            self.ptr.as_ptr() == self.end as *mut _
        } else {
            self.ptr == non_null!(self.end, T)
        }
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl<T, A: Allocator> FusedIterator for IntoIter<T, A> {}

#[doc(hidden)]
#[unstable(issue = "none", feature = "trusted_fused")]
unsafe impl<T, A: Allocator> TrustedFused for IntoIter<T, A> {}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T, A: Allocator> TrustedLen for IntoIter<T, A> {}

#[stable(feature = "default_iters", since = "1.70.0")]
impl<T, A> Default for IntoIter<T, A>
where
    A: Allocator + Default,
{
    /// Creates an empty `vec::IntoIter`.
    ///
    /// ```
    /// # use std::vec;
    /// let iter: vec::IntoIter<u8> = Default::default();
    /// assert_eq!(iter.len(), 0);
    /// assert_eq!(iter.as_slice(), &[]);
    /// ```
    fn default() -> Self {
        super::Vec::new_in(Default::default()).into_iter()
    }
}

#[doc(hidden)]
#[unstable(issue = "none", feature = "std_internals")]
#[unsafe(rustc_allow_lifetime_dependent_specialization)]
trait NonDrop {}

// T: Copy as approximation for !Drop since get_unchecked does not advance self.ptr
// and thus we can't implement drop-handling
#[unstable(issue = "none", feature = "std_internals")]
impl<T: Copy> NonDrop for T {}

#[doc(hidden)]
#[unstable(issue = "none", feature = "std_internals")]
// TrustedRandomAccess (without NoCoerce) must not be implemented because
// subtypes/supertypes of `T` might not be `NonDrop`
unsafe impl<T, A: Allocator> TrustedRandomAccessNoCoerce for IntoIter<T, A>
where
    T: NonDrop,
{
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "vec_into_iter_clone", since = "1.8.0")]
impl<T: Clone, A: Allocator + Clone> Clone for IntoIter<T, A> {
    fn clone(&self) -> Self {
        self.as_slice().to_vec_in(self.alloc.deref().clone()).into_iter()
    }
}

struct IntoIterDropGuard<'a, T, A: Allocator>(*mut IntoIter<T, A>, PhantomData<&'a ()>);

impl<'a, T, A: Allocator> Drop for IntoIterDropGuard<'a, T, A> {
    fn drop(&mut self) {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            (*self.0).dealloc_only();
        }
    }
}

unsafe fn drop_with_guard<'a, T, A: Allocator>(this: *mut IntoIter<T, A>) {
    let guard: IntoIterDropGuard<'a, T, A> = IntoIterDropGuard(this, PhantomData);
    // destroy the remaining elements
    // ignore-tidy-undocumented-unsafe
    unsafe {
        let remaining = (*guard.0).as_raw_mut_slice();
        ptr::drop_in_place(remaining);
    }
    // now `guard` will be dropped and do the rest
}

#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<#[may_dangle] T, A: Allocator> Drop for IntoIter<T, A> {
    fn drop(&mut self) {
        unsafe { drop_with_guard(self) };
    }
}

// In addition to the SAFETY invariants of the following three unsafe traits
// also refer to the vec::in_place_collect module documentation to get an overview
#[unstable(issue = "none", feature = "inplace_iteration")]
#[doc(hidden)]
unsafe impl<T, A: Allocator> InPlaceIterable for IntoIter<T, A> {
    const EXPAND_BY: Option<NonZero<usize>> = NonZero::new(1);
    const MERGE_BY: Option<NonZero<usize>> = NonZero::new(1);
}

#[unstable(issue = "none", feature = "inplace_iteration")]
#[doc(hidden)]
unsafe impl<T, A: Allocator> SourceIter for IntoIter<T, A> {
    type Source = Self;

    #[inline]
    unsafe fn as_inner(&mut self) -> &mut Self::Source {
        self
    }
}

#[cfg(not(no_global_oom_handling))]
unsafe impl<T> AsVecIntoIter for IntoIter<T> {
    type Item = T;

    fn as_into_iter(&mut self) -> &mut IntoIter<Self::Item> {
        self
    }
}

#[cfg(kani)]
pub(super) mod verify {
    use core::cell::Cell;
    use core::clone::TrivialClone;
    use core::intrinsics::{arith_offset, transmute_unchecked, wrapping_sub};
    use core::mem::{align_of, size_of};
    use core::ops::ControlFlow;

    use super::*;
    use crate::alloc::{AllocError, Layout};
    use crate::vec::Vec;

    // Non-ZST symbolic cap for CBMC (`--object-bits 12` leaves 52 offset bits,
    // signed `< 2^51`). `2^48` bytes matches 48-bit VA and leaves headroom for
    // `2 * cap` growth and alignment. ZST lengths use the full `usize` range.
    pub(in crate::vec) const MODEL_BYTES: usize = 1 << 48;

    // ---- loop invariants ----

    #[inline(always)]
    pub(super) fn zst_cursor<T>(buf: NonNull<T>, ptr: NonNull<T>) -> bool {
        // SAFETY: Thin pointers (`NonNull<T>`, `*mut T`) and `usize` share layout for sized `T`;
        // provenance is discarded and the integer is only used for alignment checks.
        let (buf, ptr, addr): (*mut T, *mut T, usize) = unsafe {
            (transmute_unchecked(buf), transmute_unchecked(ptr), transmute_unchecked(ptr))
        };
        ptr == buf && addr & const { align_of::<T>() - 1 } == 0
    }

    #[inline(always)]
    pub(super) fn cursor_range<T>(
        buf: NonNull<T>,
        ptr: NonNull<T>,
        end: *const T,
        cap: usize,
        (start_buf, start_ptr, start_end, start_cap): (NonNull<T>, NonNull<T>, *const T, usize),
    ) -> bool {
        // SAFETY: Thin pointers (`NonNull<T>`, `*const T`) and `usize` share layout for sized `T`;
        // provenance is discarded and the integers are only used for address comparisons.
        let (buf, ptr, base, front, back, start_buf, first): (
            *const T,
            *const T,
            usize,
            usize,
            usize,
            *const T,
            usize,
        ) = unsafe {
            (
                transmute_unchecked(buf),
                transmute_unchecked(ptr),
                transmute_unchecked(buf),
                transmute_unchecked(ptr),
                transmute_unchecked(end),
                transmute_unchecked(start_buf),
                transmute_unchecked(start_ptr),
            )
        };
        let size = const { size_of::<T>() };
        let front_bytes = wrapping_sub(front, base);
        let back_bytes = wrapping_sub(back, base);
        buf == start_buf
            && end == start_end
            && cap == start_cap
            && base != 0
            && base & const { align_of::<T>() - 1 } == 0
            && front >= base
            && front >= first
            && back >= front
            && cap <= const { if T::IS_ZST { 0 } else { (MODEL_BYTES - 1) / size_of::<T>() } }
            && back_bytes <= cap * size
            && stride::<T>(front_bytes)
            && stride::<T>(back_bytes)
            // SAFETY: `arith_offset` is a wrapping byte offset (valid even on dangling `cap == 0` pointers);
            // the result is only compared against `ptr` while bounds above keep `front_bytes <= cap * size < MODEL_BYTES <= isize::MAX`.
            && ptr == unsafe { arith_offset(buf as *const u8, front_bytes as isize) } as *const T
            // SAFETY: Same wrapping comparison for `back_bytes`.
            && end == unsafe { arith_offset(buf as *const u8, back_bytes as isize) } as *const T
    }

    #[inline(always)]
    fn stride<T>(bytes: usize) -> bool {
        if const { size_of::<T>().is_power_of_two() } {
            bytes & const { size_of::<T>().saturating_sub(1) } == 0
        } else if const { size_of::<T>() == 3 } {
            // This arm covers [u8; 3]. Since 2^16 = 1 (mod 3), fold the
            // offset down to a short remainder instead of dividing a full word.
            let sum = (bytes & 0xffff)
                + ((bytes >> 16) & 0xffff)
                + ((bytes >> 32) & 0xffff)
                + (bytes >> 48);
            (sum as u32) % 3 == 0
        } else {
            bytes % const { if T::IS_ZST { 1 } else { size_of::<T>() } } == 0
        }
    }

    // ---- element and window fixtures ----

    // All implementations are inhabited, `!needs_drop`, and valid under a
    // repeated `FILL` byte; `write_marker` preserves validity.
    pub(in crate::vec) unsafe trait Elem: Sized {
        const FILL: u8 = 0;

        unsafe fn write_marker(dst: *mut Self, marker: u8);
        fn marker(&self) -> u8;
    }

    macro_rules! element {
        ($ty:ty, $fill:literal, $make:expr, $read:expr) => {
            // SAFETY: The repeated fill byte denotes a valid value of `$ty`.
            unsafe impl Elem for $ty {
                const FILL: u8 = $fill;

                unsafe fn write_marker(dst: *mut Self, marker: u8) {
                    // SAFETY: Caller supplies a writable slot and valid marker byte.
                    unsafe { dst.write(($make)(marker)) };
                }

                fn marker(&self) -> u8 {
                    ($read)(self)
                }
            }
        };
    }

    pub(in crate::vec) type NonPow2 = [u8; 3];

    #[repr(C)]
    #[derive(Clone, Copy)]
    pub(in crate::vec) struct PaddedNiche(char, u8);

    #[repr(C, align(16))]
    #[derive(Clone, Copy)]
    pub(in crate::vec) struct LargeElem<const WORDS: usize = 127> {
        marker: u8,
        tail: MaybeUninit<[u128; WORDS]>,
    }

    #[repr(align(64))]
    #[derive(Clone, Copy)]
    pub(in crate::vec) struct AlignedZst;

    #[derive(Clone)]
    pub(in crate::vec) struct TrivialCloneElem(u8);

    // SAFETY: The derived Clone just copies the byte.
    unsafe impl TrivialClone for TrivialCloneElem {}

    element!(u8, 0, |x| x, |x: &u8| *x);
    element!(usize, 0, |x: u8| x as usize, |x: &usize| *x as u8);
    element!(NonPow2, 0, |x| [x, 0, 0], |x: &NonPow2| {
        assert!(x[1] == 0 && x[2] == 0);
        x[0]
    });
    element!(NonZero<u8>, 1, |x| NonZero::new(x).unwrap(), |x: &NonZero<u8>| x.get());
    element!(PaddedNiche, 0, |x| PaddedNiche('\u{10ffff}', x), |x: &PaddedNiche| {
        assert!(x.0 == if x.1 == 0 { '\0' } else { '\u{10ffff}' });
        x.1
    });
    element!(TrivialCloneElem, 1, TrivialCloneElem, |x: &TrivialCloneElem| x.0);
    element!((), 0, |_| (), |_: &()| 0);
    element!(AlignedZst, 0, |_| AlignedZst, |_: &AlignedZst| 0);

    // SAFETY: A zero marker and uninitialized-capable tail are both valid.
    unsafe impl<const WORDS: usize> Elem for LargeElem<WORDS> {
        unsafe fn write_marker(dst: *mut Self, marker: u8) {
            // SAFETY: Only the marker field of the writable slot is updated.
            unsafe { (&raw mut (*dst).marker).write(marker) };
        }

        fn marker(&self) -> u8 {
            self.marker
        }
    }

    fn model_count<T>() -> usize {
        let mask = const {
            if T::IS_ZST {
                usize::MAX
            } else {
                let values = 1 + (MODEL_BYTES - 1) / size_of::<T>();
                values.next_power_of_two() - 1
            }
        };
        // Remove only high bits that are already zero for every model input.
        kani::any::<usize>() & mask
    }

    #[derive(Clone, Copy)]
    pub(in crate::vec) struct Window {
        pub(in crate::vec) cap: usize,
        pub(in crate::vec) old_len: usize,
        pub(in crate::vec) front: usize,
        len: usize,
        span: usize,
    }

    impl Window {
        pub(in crate::vec) fn arbitrary<T>() -> Self {
            let cap = if T::IS_ZST { usize::MAX } else { model_count::<T>() };
            let old_len = model_count::<T>();
            let front = model_count::<T>();
            if !T::IS_ZST {
                kani::assume(cap <= (MODEL_BYTES - 1) / size_of::<T>());
            }
            kani::assume(old_len <= cap);
            kani::assume(front <= old_len);

            let len = model_count::<T>();
            kani::assume(len <= old_len.wrapping_sub(front));
            let span = if T::IS_ZST { len } else { len.wrapping_mul(size_of::<T>()) };
            if const { size_of::<T>() == 3 } {
                // Exact signed division identity for `span = 3 * len < MODEL_BYTES`.
                kani::assume((span as isize) % 3 == 0 && (span as isize) / 3 == len as isize);
            }
            Self { cap, old_len, front, len, span }
        }

        pub(in crate::vec) fn back(self) -> usize {
            self.front.wrapping_add(self.len)
        }

        pub(in crate::vec) fn len(self) -> usize {
            self.len
        }

        pub(in crate::vec) fn small_witness<T>(self) -> bool {
            // Guard `kani::cover` call sites to avoid symbolic witness OOM.
            T::IS_ZST || self.cap <= 16
        }
    }

    #[derive(Clone, Copy)]
    pub(in crate::vec) struct Marker {
        pub(in crate::vec) index: usize,
        pub(in crate::vec) value: u8,
    }

    impl Marker {
        pub(in crate::vec) fn arbitrary<T: Elem>(len: usize) -> Self {
            if T::IS_ZST || len == 0 {
                return Self { index: 0, value: T::FILL };
            }
            let index = model_count::<T>();
            let value = kani::any();
            kani::assume(index < len && value != T::FILL);
            kani::assume(T::FILL != 1 || value != 0);
            Self { index, value }
        }

        pub(in crate::vec) fn expected<T: Elem>(self, index: usize) -> u8 {
            if index == self.index { self.value } else { T::FILL }
        }
    }

    fn buffer<T, A: Allocator>(cap: usize, alloc: &A, fill: u8) -> NonNull<T> {
        if T::IS_ZST || cap == 0 {
            return NonNull::dangling();
        }

        let layout = Layout::array::<T>(cap).unwrap();
        if fill == 0 {
            alloc.allocate_zeroed(layout).unwrap().cast()
        } else {
            let block = alloc.allocate(layout).unwrap();
            // SAFETY: Allocation holds at least `layout.size()` writable bytes.
            unsafe { block.cast::<u8>().as_ptr().write_bytes(fill, layout.size()) };
            block.cast()
        }
    }

    // Build an `IntoIter` after advancing both ends; `T::FILL` keeps all slots valid.
    pub(in crate::vec) fn marked<T: Elem, A: Allocator>(
        window: Window,
        marker: Marker,
        alloc: A,
    ) -> IntoIter<T, A> {
        let buf = buffer::<T, _>(window.cap, &alloc, T::FILL);
        if !T::IS_ZST && window.len() != 0 {
            // SAFETY: Marker index lies inside the remaining initialized window.
            unsafe {
                T::write_marker(buf.as_ptr().add(window.front).add(marker.index), marker.value)
            };
        }
        // SAFETY: `buf` matches `window.cap`, elements up to `old_len` are valid, and `T: !needs_drop`.
        unsafe { from_allocation(buf, alloc, window) }
    }

    pub(in crate::vec) fn marked_vec<T: Elem, A: Allocator>(
        cap: usize,
        len: usize,
        marker: Marker,
        alloc: A,
    ) -> Vec<T, A> {
        let buf = buffer::<T, _>(cap, &alloc, T::FILL);
        if !T::IS_ZST && len != 0 {
            // SAFETY: Marker index lies within `0..len`.
            unsafe { T::write_marker(buf.as_ptr().add(marker.index), marker.value) };
        }
        // SAFETY: `buf` matches `cap` and `0..len` are initialized.
        unsafe { Vec::from_parts_in(buf, len, cap, alloc) }
    }

    unsafe fn from_allocation<T, A: Allocator>(
        buf: NonNull<T>,
        alloc: A,
        window: Window,
    ) -> IntoIter<T, A> {
        // SAFETY: Caller supplies a valid allocation with `window.old_len` initialized elements.
        let v = unsafe { Vec::from_parts_in(buf, window.old_len, window.cap, alloc) };
        let mut iter = v.into_iter();
        if T::IS_ZST {
            // SAFETY: Thin pointers (`NonNull<T>`, `*const T`) and `usize` share layout for sized `T`;
            // provenance is discarded and the wrapped ZST `end` only encodes logical length.
            unsafe {
                let addr: usize = transmute_unchecked(iter.ptr);
                iter.end = transmute_unchecked(addr.wrapping_add(window.span));
            }
        } else {
            // SAFETY: `front` and `front + len` lie within `0..=cap`.
            unsafe {
                iter.ptr = buf.add(window.front);
                iter.end = iter.ptr.as_ptr().wrapping_byte_add(window.span);
            }
        }
        iter
    }

    pub(in crate::vec) fn model<T: Elem, A: Allocator>(
        alloc: A,
    ) -> (IntoIter<T, A>, Window, Marker) {
        let window = Window::arbitrary::<T>();
        let marker = Marker::arbitrary::<T>(window.len());
        (marked(window, marker, alloc), window, marker)
    }

    // ---- allocator fixtures ----

    pub(in crate::vec) struct OverAlloc;

    impl OverAlloc {
        fn rounded(layout: Layout) -> Result<Layout, AllocError> {
            // A minimum allocation gives real excess capacity while keeping
            // larger requests entirely symbolic.
            if layout.size() == 0 || layout.size() >= 8 {
                Ok(layout)
            } else {
                Layout::from_size_align(8, layout.align()).map_err(|_| AllocError)
            }
        }
    }

    // SAFETY: The returned block satisfies the requested alignment and size.
    // Every fitting size maps to the same backing layout.
    unsafe impl Allocator for OverAlloc {
        fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            Global.allocate(Self::rounded(layout)?)
        }

        fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            Global.allocate_zeroed(Self::rounded(layout)?)
        }

        unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
            // SAFETY: The fitting layout rounds to the exact one used with Global.
            unsafe { Global.deallocate(ptr, Self::rounded(layout).unwrap()) };
        }

        unsafe fn grow(
            &self,
            ptr: NonNull<u8>,
            old_layout: Layout,
            new_layout: Layout,
        ) -> Result<NonNull<[u8]>, AllocError> {
            let old_rounded = Self::rounded(old_layout)?;
            let new_rounded = Self::rounded(new_layout)?;
            if old_rounded == new_rounded {
                return Ok(NonNull::slice_from_raw_parts(ptr, new_rounded.size()));
            }
            // SAFETY: `ptr` was allocated with `old_rounded` and `new_rounded.size() >= old_rounded.size()`.
            unsafe { Global.grow(ptr, old_rounded, new_rounded) }
        }
    }

    #[derive(Default)]
    struct AllocState {
        live: Cell<Option<(NonNull<u8>, Layout)>>,
        frees: Cell<usize>,
        drops: Cell<usize>,
    }

    impl AllocState {
        fn allocator(&self) -> DropAlloc<'_> {
            DropAlloc(self)
        }

        fn check(&self, allocated: bool) {
            assert!(self.live.get().is_none());
            assert!(self.frees.get() == usize::from(allocated));
            assert!(self.drops.get() == 1);
        }
    }

    pub(in crate::vec) fn check_drop_alloc(f: impl FnOnce(DropAlloc<'_>) -> bool) {
        let state = AllocState::default();
        let allocated = f(state.allocator());
        state.check(allocated);
    }

    pub(in crate::vec) struct DropAlloc<'a>(&'a AllocState);

    impl DropAlloc<'_> {
        fn allocate_in(&self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
            if self.0.live.get().is_some() {
                return Err(AllocError);
            }
            let block =
                if zeroed { Global.allocate_zeroed(layout)? } else { Global.allocate(layout)? };
            self.0.live.set(Some((block.cast(), layout)));
            Ok(block)
        }

        fn check_layout(&self, ptr: NonNull<u8>, layout: Layout) {
            assert!(self.0.live.get() == Some((ptr, layout)));
        }
    }

    // SAFETY: Global supplies the storage. The fixture tracks one live block and
    // verifies the exact pointer and layout before forwarding a release.
    unsafe impl Allocator for DropAlloc<'_> {
        fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            self.allocate_in(layout, false)
        }

        fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            self.allocate_in(layout, true)
        }

        unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
            self.check_layout(ptr, layout);
            // SAFETY: This is the live block with the checked Global layout.
            unsafe { Global.deallocate(ptr, layout) };
            self.0.live.set(None);
            self.0.frees.set(self.0.frees.get().wrapping_add(1));
        }

        unsafe fn grow(
            &self,
            ptr: NonNull<u8>,
            old: Layout,
            new: Layout,
        ) -> Result<NonNull<[u8]>, AllocError> {
            self.check_layout(ptr, old);
            // SAFETY: This is the live Global allocation and the caller supplies a grow layout.
            let block = unsafe { Global.grow(ptr, old, new)? };
            self.0.live.set(Some((block.cast(), new)));
            Ok(block)
        }
    }

    impl Drop for DropAlloc<'_> {
        fn drop(&mut self) {
            self.0.drops.set(self.0.drops.get().wrapping_add(1));
        }
    }

    // ---- IntoIter::__iterator_get_unchecked ----

    fn get_unchecked<T: Elem + Copy, A: Allocator>(alloc: A) {
        let (mut iter, window, marker) = model::<T, _>(alloc);
        let start = (iter.ptr, iter.end);
        let i: usize = kani::any();
        // SAFETY: The contract is responsible for restricting this unconstrained index.
        let element = unsafe { iter.__iterator_get_unchecked(i) };
        assert!((iter.ptr, iter.end) == start);
        assert!(i < window.len());
        if i == marker.index {
            assert!(element.marker() == marker.value);
        }
        if window.small_witness::<T>() {
            kani::cover(i == marker.index, "reads the marker");
            kani::cover(
                window.back() == window.cap && window.len() != 0 && i == window.len() - 1,
                "reads the last slot at full capacity",
            );
        }
        iter.forget_remaining_elements_and_dealloc();
    }

    #[kani::proof_for_contract(<IntoIter<[u8; 3]> as core::iter::Iterator>::__iterator_get_unchecked)]
    #[kani::solver(kissat)]
    fn check_get_unchecked_nonpow2() {
        let window = Window::arbitrary::<NonPow2>();
        let i: usize = kani::any();
        let value: u8 = kani::any();
        kani::assume(value != 0);
        // Use the first slot for out-of-range indices, so the target sees
        // the full symbolic index. With a full allocation, admitting i == len
        // would read one past the end.
        let marker = Marker { index: if i < window.len() { i } else { 0 }, value };
        let mut iter = marked::<NonPow2, _>(window, marker, Global);
        let start = (iter.ptr, iter.end);
        // SAFETY: The checked contract supplies the bound on i.
        let item = unsafe { iter.__iterator_get_unchecked(i) };
        assert!(i < window.len());
        assert!((iter.ptr, iter.end) == start);
        assert!(item == [value, 0, 0]);
        if window.small_witness::<NonPow2>() {
            kani::cover(i == marker.index, "reads the marker");
            kani::cover(
                window.back() == window.cap && i + 1 == window.len(),
                "reads the last slot at full capacity",
            );
        }
        iter.forget_remaining_elements_and_dealloc();
    }

    macro_rules! t7 {
        ($($name:ident: $ty:ty, $alloc:ident);+ $(;)?) => {$(
            #[kani::proof_for_contract(<IntoIter<$ty, $alloc> as core::iter::Iterator>::__iterator_get_unchecked)]
            fn $name() {
                get_unchecked::<$ty, _>($alloc);
            }
        )+};
    }

    t7! {
        check_get_unchecked_u8: u8, Global;
        check_get_unchecked_padded: PaddedNiche, Global;
        check_get_unchecked_large: LargeElem, Global;
        check_get_unchecked_overalloc: u8, OverAlloc;
    }

    macro_rules! t7_zst {
        ($name:ident, $ty:ty) => {
            #[kani::proof_for_contract(<IntoIter<$ty> as core::iter::Iterator>::__iterator_get_unchecked)]
            fn $name() {
                let (mut iter, window, _) = model::<$ty, _>(Global);
                let i: usize = kani::any();
                // SAFETY: Bounds are supplied by the checked contract.
                let _ = unsafe { iter.__iterator_get_unchecked(i) };
                assert!(i < window.len());
                assert!(iter.len() == window.len());
                kani::cover(window.len() == usize::MAX && i == usize::MAX - 1, "reads the last ZST at maximum length");
                drop(iter);
            }
        };
    }

    t7_zst!(check_get_unchecked_unit, ());
    t7_zst!(check_get_unchecked_aligned_zst, AlignedZst);

    #[kani::proof]
    fn check_get_unchecked_caller() {
        let (mut iter, window, marker) = model::<u8, _>(Global);
        let i: usize = kani::any();
        if i < iter.len() {
            // SAFETY: The index has just been checked against this iterator.
            let element = unsafe { iter.__iterator_get_unchecked(i) };
            assert!(element == marker.expected::<u8>(i));
            if window.small_witness::<u8>() {
                kani::cover(i == marker.index, "caller reaches the marker");
            }
        }
        drop(iter);
    }

    macro_rules! prove {
        ($check:ident; $($name:ident: $ty:ty),+ $(,)?) => {$(
            #[kani::proof]
            fn $name() {
                $check::<$ty, _>(Global);
            }
        )+};
    }

    macro_rules! prove_alloc {
        ($check:ident $(, overalloc: $over:ident)? $(, drop_alloc: $drop:ident)?) => {
            $(
                #[kani::proof]
                fn $over() {
                    $check::<u8, _>(OverAlloc);
                }
            )?
            $(
                #[kani::proof]
                fn $drop() {
                    check_drop_alloc(|a| $check::<u8, _>(a));
                }
            )?
        };
    }

    // ---- IntoIter::as_slice / as_mut_slice / size_hint ----

    fn views<T: Elem, A: Allocator>(alloc: A) {
        let (mut iter, window, marker) = model::<T, _>(alloc);
        let len = window.len();
        let data = iter.ptr.as_ptr();
        assert!(iter.size_hint() == (len, Some(len)));

        let view = iter.as_slice();
        assert!(view.as_ptr() == data && view.len() == len);
        if len > 0 {
            assert!(view[marker.index].marker() == marker.value);
        }

        let view = iter.as_mut_slice();
        assert!(view.as_mut_ptr() == data && view.len() == len);
        if len > 0 {
            let slot = &mut view[marker.index];
            assert!(slot.marker() == marker.value);
            if !T::IS_ZST {
                // SAFETY: A mutable reference provides an aligned, writable slot.
                unsafe { T::write_marker(slot, u8::MAX) };
                assert!(iter.as_slice()[marker.index].marker() == u8::MAX);
            }
        }
        if window.small_witness::<T>() {
            kani::cover(len == 0, "views of an empty iterator");
            kani::cover(
                window.front > 0 && window.back() < window.old_len && len > 0,
                "views after consuming from both ends",
            );
        }
        iter.forget_remaining_elements_and_dealloc();
    }

    prove!(views;
        check_slice_views_u8: u8,
        check_slice_views_usize: usize,
        check_slice_views_nonpow2: NonPow2,
        check_slice_views_nonzero: NonZero<u8>,
        check_slice_views_padded: PaddedNiche,
        check_slice_views_large: LargeElem,
        check_slice_views_unit: (),
        check_slice_views_aligned_zst: AlignedZst,
        check_slice_views_trivial_clone: TrivialCloneElem,
    );

    // ---- IntoIter::next / next_back ----

    fn assert_cursors<T, A: Allocator>(
        iter: &IntoIter<T, A>,
        ptr: NonNull<T>,
        end: *const T,
        front: usize,
        back: usize,
    ) {
        if T::IS_ZST {
            assert!(iter.ptr == ptr);
            assert!(iter.end == end.wrapping_byte_sub(front + back));
        } else {
            assert!(iter.ptr.as_ptr() == ptr.as_ptr().wrapping_add(front));
            assert!(iter.end == end.wrapping_sub(back));
        }
    }

    fn assert_remaining<T, A: Allocator>(
        iter: &IntoIter<T, A>,
        start: NonNull<T>,
        end: *const T,
        len: usize,
        taken: usize,
    ) {
        if T::IS_ZST {
            // The cursor check uses the backend's pointer operation. Verify the
            // Rust address arithmetic separately: CBMC reserves object ID bits
            // and cannot faithfully represent all wrapping address updates.
            let end_after = end.addr().wrapping_sub(taken);
            assert!(end_after.wrapping_sub(start.as_ptr().addr()) == len - taken);
        } else if size_of::<T>() != 3 {
            assert!(iter.len() == len - taken);
        }
        // For stride three, the cursor check establishes the same result
        // without another division of the post-call byte span.
    }

    fn step<T: Elem, A: Allocator>(alloc: A) -> bool {
        let (mut iter, window, marker) = model::<T, _>(alloc);
        let (ptr, end) = (iter.ptr, iter.end);
        let len = window.len();
        let back = kani::any();
        let item = if back { iter.next_back() } else { iter.next() };

        if let Some(item) = item {
            assert!(len > 0);
            let i = if back { len - 1 } else { 0 };
            assert!(item.marker() == marker.expected::<T>(i));
            assert_cursors(&iter, ptr, end, usize::from(!back), usize::from(back));
            if window.small_witness::<T>() {
                kani::cover(!back && i == marker.index, "reads the front");
                kani::cover(back && i == marker.index, "reads the back");
            }
        } else {
            assert!(len == 0);
            assert_cursors(&iter, ptr, end, 0, 0);
        }
        assert_remaining(&iter, ptr, end, len, usize::from(len != 0));
        if window.small_witness::<T>() {
            kani::cover(len == 0, "steps an exhausted iterator");
        }
        iter.forget_remaining_elements_and_dealloc();
        !T::IS_ZST && window.cap != 0
    }

    prove!(step;
        check_iter_next_u8: u8,
        check_iter_next_usize: usize,
        check_iter_next_nonpow2: NonPow2,
        check_iter_next_nonzero: NonZero<u8>,
        check_iter_next_padded: PaddedNiche,
        check_iter_next_large: LargeElem,
        check_iter_next_unit: (),
        check_iter_next_aligned_zst: AlignedZst,
    );
    prove_alloc!(step, drop_alloc: check_iter_next_drop_alloc);

    // Each proof has its own execution. Finite step and chunk proofs count
    // ownership transfers, and the loop instantiation checks the tag.
    static mut TRACKED_DROPS: usize = 0;

    trait DropEffect {
        fn on_drop(tag: &u8);
    }

    struct CountDrop;
    struct ObserveDrop;

    impl DropEffect for CountDrop {
        fn on_drop(tag: &u8) {
            assert!(*tag <= 1);
            if *tag != 0 {
                // SAFETY: Only the active proof accesses the counter.
                unsafe { TRACKED_DROPS = TRACKED_DROPS.wrapping_add(1) };
            }
        }
    }

    impl DropEffect for ObserveDrop {
        fn on_drop(tag: &u8) {
            // SAFETY: The reference supplies a live byte owned by this element.
            unsafe { core::ptr::read_volatile(tag) };
        }
    }

    #[repr(transparent)]
    struct DropTracker<Effect: DropEffect = CountDrop>(u8, PhantomData<Effect>);

    impl<Effect: DropEffect> Drop for DropTracker<Effect> {
        fn drop(&mut self) {
            Effect::on_drop(&self.0);
        }
    }

    fn tracked_drops() -> usize {
        // SAFETY: Only the active proof accesses the counter.
        unsafe { TRACKED_DROPS }
    }

    fn tracked<Effect: DropEffect>(window: Window, index: usize) -> IntoIter<DropTracker<Effect>> {
        // SAFETY: Only the active proof accesses the counter.
        unsafe { TRACKED_DROPS = 0 };
        let buf = buffer::<DropTracker<Effect>, _>(window.cap, &Global, 0);
        if window.len() != 0 {
            // SAFETY: The marked slot is in the remaining window.
            unsafe { buf.as_ptr().add(window.front).add(index).write(DropTracker(1, PhantomData)) };
        }
        // SAFETY: The slots contain a zero byte or the one watched value.
        // Skipped elements have no observable destruction.
        unsafe { from_allocation(buf, Global, window) }
    }

    #[kani::proof]
    fn check_iter_next_drop_tracker() {
        let window = Window::arbitrary::<DropTracker>();
        kani::assume(window.len() == 1);
        let mut iter = tracked::<CountDrop>(window, 0);
        let back: bool = kani::any();
        let item = if back { iter.next_back() } else { iter.next() };
        assert!(item.is_some());
        assert!(tracked_drops() == 0);
        drop(item);
        assert!(iter.is_empty());
        iter.forget_remaining_elements_and_dealloc();
        assert!(tracked_drops() == 1);
        if window.small_witness::<DropTracker>() {
            kani::cover(!back, "front transfers drop ownership");
            kani::cover(back, "back transfers drop ownership");
        }
    }

    // ---- IntoIter::advance_by / advance_back_by / forget_allocation_drop_remaining ----

    fn advance<T: Elem, A: Allocator>(alloc: A) -> bool {
        let (mut iter, window, marker) = model::<T, _>(alloc);
        let len = window.len();
        let n: usize = kani::any();
        let from_back: bool = kani::any();
        let (ptr, end) = (iter.ptr, iter.end);
        let result = if from_back { iter.advance_back_by(n) } else { iter.advance_by(n) };
        let taken = n.min(len);
        let front = if from_back { 0 } else { taken };
        let back = if from_back { taken } else { 0 };
        assert!(result == NonZero::new(n - taken).map_or(Ok(()), Err));
        assert_cursors(&iter, ptr, end, front, back);
        assert_remaining(&iter, ptr, end, len, taken);

        if !T::IS_ZST && len != 0 && front <= marker.index && marker.index < len - back {
            if const { size_of::<T>() == 3 } {
                let marker_ptr = iter.ptr.as_ptr().wrapping_add(marker.index - front);
                // SAFETY: The cursor checks above keep the still-live marker
                // inside the original initialized allocation.
                assert!(unsafe { &*marker_ptr }.marker() == marker.value);
            } else {
                assert!(iter.as_slice()[marker.index - front].marker() == marker.value);
            }
        }
        if window.small_witness::<T>() {
            kani::cover(!from_back && n < len && n != 0, "partial advance at the front");
            kani::cover(from_back && n < len && n != 0, "partial advance at the back");
            kani::cover(n > len, "returns the unfulfilled distance");
        }

        if const { size_of::<T>() == 3 } {
            // The detached-allocation proof below starts with the original
            // symbolic span. Avoid composing two stride-three divisions.
            iter.forget_remaining_elements_and_dealloc();
            window.cap != 0
        } else {
            detach(iter, window)
        }
    }

    fn detach<T: Elem, A: Allocator>(mut iter: IntoIter<T, A>, window: Window) -> bool {
        // This path hands the allocation back to the caller. Free it using the
        // original layout, then drop the iterator with its new empty layout.
        let original_buf = iter.buf;
        iter.forget_allocation_drop_remaining();
        assert!(iter.buf == NonNull::dangling() && iter.cap == 0);
        assert!(iter.ptr == iter.buf && iter.end == iter.buf.as_ptr() && iter.is_empty());
        let allocated = !T::IS_ZST && window.cap != 0;
        if allocated {
            // SAFETY: The call just relinquished this live allocation to us.
            unsafe {
                iter.allocator()
                    .deallocate(original_buf.cast(), Layout::array::<T>(window.cap).unwrap())
            };
        }
        drop(iter);
        allocated
    }

    prove!(advance;
        check_advance_by_u8: u8,
        check_advance_by_usize: usize,
        check_advance_by_nonpow2: NonPow2,
        check_advance_by_nonzero: NonZero<u8>,
        check_advance_by_padded: PaddedNiche,
        check_advance_by_large: LargeElem,
        check_advance_by_unit: (),
        check_advance_by_aligned_zst: AlignedZst,
        check_advance_by_trivial_clone: TrivialCloneElem,
    );
    prove_alloc!(
        advance,
        overalloc: check_advance_by_overalloc,
        drop_alloc: check_advance_by_drop_alloc
    );

    #[kani::proof]
    fn check_advance_by_nonpow2_forget() {
        let (iter, window, _) = model::<NonPow2, _>(Global);
        if window.small_witness::<NonPow2>() {
            kani::cover(
                window.front > 0 && window.len() != 0,
                "relinquishes a partially consumed three-byte allocation",
            );
        }
        detach(iter, window);
    }

    // ---- IntoIter::into_vecdeque ----

    fn deque<T: Elem, A: Allocator>(alloc: A) -> bool {
        let (iter, window, marker) = model::<T, _>(alloc);
        let len = window.len();
        let expected = if len == 0 { iter.buf } else { iter.ptr };
        if const { size_of::<T>() == 3 } {
            // Unlike len(), the conversion divides both offsets from buf.
            let front_bytes = (window.front * 3) as isize;
            let back_bytes = front_bytes + window.span as isize;
            kani::assume(front_bytes % 3 == 0 && front_bytes / 3 == window.front as isize);
            kani::assume(back_bytes % 3 == 0 && back_bytes / 3 == window.back() as isize);
        }
        let result = iter.into_vecdeque();
        assert!(result.len() == len && result.capacity() == window.cap);
        let (first, second) = result.as_slices();
        assert!(second.is_empty() && first.len() == len);
        assert!(first.as_ptr() == expected.as_ptr());
        if len != 0 {
            assert!(first[marker.index].marker() == marker.value);
        }

        if window.small_witness::<T>() {
            kani::cover(len != 0, "transfers the remaining contiguous range");
            kani::cover(
                len == 0 && (T::IS_ZST || (window.front == window.cap && window.cap > 0)),
                "canonical empty range after exhaustion",
            );
        }
        drop(result);
        !T::IS_ZST && window.cap != 0
    }

    prove!(deque;
        check_into_vecdeque_u8: u8,
        check_into_vecdeque_nonpow2: NonPow2,
        check_into_vecdeque_large: LargeElem,
        check_into_vecdeque_unit: (),
        check_into_vecdeque_aligned_zst: AlignedZst,
    );
    prove_alloc!(deque, drop_alloc: check_into_vecdeque_drop_alloc);

    // ---- IntoIter::next_chunk ----

    #[kani::proof]
    fn check_next_chunk_nonpow2() {
        let window = Window::arbitrary::<NonPow2>();
        let len = window.len();
        let value: u8 = kani::any();
        kani::assume(value != 0);
        if window.small_witness::<NonPow2>() {
            kani::cover(len != 0, "copies one three-byte element");
            kani::cover(len == 0, "returns an empty partial chunk");
        }

        // With N=1, only the front element can be returned.
        let mut iter = marked::<NonPow2, _>(window, Marker { index: 0, value }, Global);
        let (ptr, end) = (iter.ptr, iter.end);
        let result = iter.next_chunk::<1>();
        match &result {
            Ok(items) => {
                assert!(len != 0 && items[0] == [value, 0, 0]);
                assert_cursors(&iter, ptr, end, 1, 0);
            }
            Err(items) => {
                assert!(len == 0 && items.is_empty());
                assert!(iter.is_empty());
            }
        }
        drop(result);
        iter.forget_remaining_elements_and_dealloc();
    }

    macro_rules! tracked_chunks {
        ($($name:ident: $n:literal, $len:literal);+ $(;)?) => {$(
            #[kani::proof]
            fn $name() {
                tracked_chunk::<$n, $len>();
            }
        )+};
    }

    tracked_chunks! {
        check_next_chunk_drop_0: 0, 0;
        check_next_chunk_drop_1: 1, 1;
        check_next_chunk_drop_1_empty: 1, 0;
        check_next_chunk_drop_4: 4, 4;
        check_next_chunk_drop_4_short_0: 4, 0;
        check_next_chunk_drop_4_short_1: 4, 1;
        check_next_chunk_drop_4_short_2: 4, 2;
        check_next_chunk_drop_4_short_3: 4, 3;
    }

    fn chunk<T: Elem, A: Allocator, const N: usize>(alloc: A) -> bool {
        let window = Window::arbitrary::<T>();
        let len = window.len();
        if window.small_witness::<T>() {
            kani::cover(len >= N, "returns a full chunk");
            kani::cover(
                if N == 0 { len == 0 } else { len < N },
                "handles empty input for N=0 or returns a partial chunk",
            );
        }
        let marker = Marker::arbitrary::<T>(len);
        let mut iter = marked::<T, _>(window, marker, alloc);
        let (ptr, end) = (iter.ptr, iter.end);
        let result = iter.next_chunk::<N>();
        let taken = len.min(N);
        match &result {
            Ok(items) => {
                assert!(len >= N && items.len() == taken);
                if marker.index < taken {
                    assert!(items[marker.index].marker() == marker.value);
                }
            }
            Err(items) => {
                assert!(len < N && items.len() == taken);
                if marker.index < taken {
                    assert!(items.as_slice()[marker.index].marker() == marker.value);
                }
            }
        }
        if len < N {
            assert!(iter.is_empty());
        } else {
            assert_cursors(&iter, ptr, end, taken, 0);
        }
        assert_remaining(&iter, ptr, end, len, taken);
        if !T::IS_ZST && len != 0 && taken <= marker.index {
            assert!(iter.as_slice()[marker.index - taken].marker() == marker.value);
        }

        drop(result);
        drop(iter);
        !T::IS_ZST && window.cap != 0
    }

    macro_rules! chunks {
        ($($name:ident: $ty:ty, $n:literal);+ $(;)?) => {$(
            #[kani::proof]
            fn $name() {
                chunk::<$ty, _, $n>(Global);
            }
        )+};
    }

    chunks! {
        check_next_chunk_u8_0: u8, 0;
        check_next_chunk_u8_1: u8, 1;
        check_next_chunk_u8_2: u8, 2;
        check_next_chunk_u8_4: u8, 4;
        check_next_chunk_u8_8: u8, 8;
        check_next_chunk_nonzero: NonZero<u8>, 4;
        check_next_chunk_padded: PaddedNiche, 1;
        check_next_chunk_large_0: LargeElem, 0;
        check_next_chunk_unit: (), 8;
        check_next_chunk_aligned_zst: AlignedZst, 4;
    }

    #[kani::proof]
    fn check_next_chunk_overalloc() {
        chunk::<u8, _, 4>(OverAlloc);
    }

    #[kani::proof]
    fn check_next_chunk_drop_alloc() {
        check_drop_alloc(|a| chunk::<u8, _, 2>(a));
    }

    fn tracked_chunk<const N: usize, const ACTUAL: usize>() {
        let mut window = Window::arbitrary::<DropTracker>();
        // Expose the actual length of each partial array to the destructor.
        // All longer windows remain symbolic in the full-chunk proof.
        if const { ACTUAL < N } {
            kani::assume(ACTUAL <= window.old_len - window.front);
            window.len = ACTUAL;
            window.span = ACTUAL * size_of::<DropTracker>();
        } else {
            kani::assume(window.len() >= N);
        }
        let len = window.len();
        let index = if len == 0 { 0 } else { kani::any_where(|i: &usize| *i < len) };
        let mut iter = tracked::<CountDrop>(window, index);
        let result = iter.next_chunk::<N>();
        let taken = len.min(N);
        assert!(iter.len() == len - taken);
        assert!(tracked_drops() == 0);
        match result {
            Ok(items) => {
                assert!(len >= N);
                drop(items);
            }
            Err(mut items) if const { ACTUAL < N } => {
                assert!(len < N && items.len() == ACTUAL);
                // Run each owned element's destructor. The exhausted array
                // iterator has no allocation and no remaining elements.
                for _ in 0..ACTUAL {
                    drop(items.next().unwrap());
                }
                assert!(items.is_empty());
                core::mem::forget(items);
            }
            Err(items) => {
                // Reject an unexpected result before running its dynamic drop glue.
                core::mem::forget(items);
                panic!("a full chunk returned a partial array");
            }
        }
        assert!(tracked_drops() == usize::from(index < taken));

        // The watched value has exactly one owner. Unwatched values have
        // no observable destruction.
        if len != 0 && taken <= index {
            let remaining = &mut iter.as_mut_slice()[index - taken];
            assert!(remaining.0 == 1);
            // SAFETY: This slot is initialized and no slice destructor will run.
            unsafe { ptr::drop_in_place(remaining) };
        }
        iter.forget_remaining_elements_and_dealloc();
        assert!(tracked_drops() == usize::from(len != 0));
        if window.small_witness::<DropTracker>() {
            kani::cover(len == ACTUAL, "drops the full or partial chunk at the selected length");
            kani::cover(
                if ACTUAL < N { window.front != 0 } else { len > N },
                "handles an advanced partial chunk or retains the suffix",
            );
        }
    }

    // ---- IntoIter::fold ----

    fn fold<T: Elem, A: Allocator>(alloc: A) -> bool {
        let (iter, window, _) = model::<T, _>(alloc);
        iter.fold((), |(), _| ());
        if window.small_witness::<T>() {
            kani::cover(window.len() != 0, "fold consumes a nonempty window");
            kani::cover(window.len() == 0, "fold starts exhausted");
        }
        !T::IS_ZST && window.cap != 0
    }

    prove!(fold;
        check_fold_u8: u8,
        check_fold_nonzero: NonZero<u8>,
        check_fold_padded: PaddedNiche,
        check_fold_large: LargeElem,
        check_fold_unit: (),
        check_fold_aligned_zst: AlignedZst,
    );
    prove_alloc!(fold, drop_alloc: check_fold_drop_alloc);

    #[kani::proof]
    fn check_fold_drop_tracker() {
        let window = Window::arbitrary::<DropTracker>();
        // `ObserveDrop` runs inside the loop; finite step/chunk harnesses count drops.
        let iter = tracked::<ObserveDrop>(window, 0);
        iter.fold((), |(), element| {
            if window.small_witness::<DropTracker>() {
                kani::cover(element.0 == 1, "fold reaches the watched element");
            }
            drop(element);
        });
    }

    // ---- IntoIter::try_fold ----

    fn try_fold<T: Elem, A: Allocator>(alloc: A) -> bool {
        let (mut iter, window, marker) = model::<T, _>(alloc);
        let storage = iter.ptr;
        let stop: usize = kani::any();
        let result = iter.try_fold((), |(), _| {
            if kani::any() { ControlFlow::Break(stop) } else { ControlFlow::Continue(()) }
        });
        let remaining = iter.len();
        match result {
            ControlFlow::Continue(()) => assert!(remaining == 0),
            ControlFlow::Break(code) => {
                assert!(code == stop);
                if !T::IS_ZST {
                    assert!(remaining < window.len());
                }
            }
        }
        if T::IS_ZST {
            assert!(iter.ptr == storage);
        } else {
            let eaten = window.len() - remaining;
            if remaining != 0 && marker.index >= eaten {
                assert!(iter.as_slice()[marker.index - eaten].marker() == marker.value);
            }
        }
        if window.small_witness::<T>() {
            kani::cover(
                window.len() > 0 && result == ControlFlow::Continue(()),
                "try_fold consumes the window",
            );
            kani::cover(
                remaining != 0 && result == ControlFlow::Break(stop),
                "try_fold returns early with a nonempty window",
            );
        }
        drop(iter);
        !T::IS_ZST && window.cap != 0
    }

    fn try_fold_continue<T: Elem, A: Allocator>(alloc: A) -> bool {
        let (mut iter, window, _) = model::<T, _>(alloc);
        let result: ControlFlow<()> = iter.try_fold((), |(), _| ControlFlow::Continue(()));
        assert!(result == ControlFlow::Continue(()) && iter.is_empty());
        if window.small_witness::<T>() {
            kani::cover(window.len() != 0, "continues through a nonempty window");
            kani::cover(window.len() == 0, "continues through an empty window");
        }
        drop(iter);
        !T::IS_ZST && window.cap != 0
    }

    prove!(try_fold;
        check_try_fold_u8: u8,
        check_try_fold_padded: PaddedNiche,
    );
    prove!(try_fold_continue;
        check_try_fold_usize: usize,
        check_try_fold_nonzero: NonZero<u8>,
        check_try_fold_large: LargeElem,
        check_try_fold_unit: (),
        check_try_fold_aligned_zst: AlignedZst,
        check_try_fold_trivial_clone: TrivialCloneElem,
    );
    prove_alloc!(
        try_fold_continue,
        overalloc: check_try_fold_overalloc,
        drop_alloc: check_try_fold_drop_alloc
    );

    #[kani::proof]
    fn check_try_fold_option() {
        let (mut iter, window, _) = model::<u8, _>(Global);
        let output = iter.try_fold((), |(), _| if kani::any() { Some(()) } else { None });
        if output.is_some() {
            assert!(iter.is_empty());
        } else {
            assert!(iter.len() < window.len());
        }
        if window.small_witness::<u8>() {
            kani::cover(window.len() > 0 && output.is_some(), "Option continues");
            kani::cover(output.is_none() && !iter.is_empty(), "Option breaks");
        }
        drop(iter);
    }

    #[kani::proof]
    fn check_try_fold_result() {
        let (mut iter, window, _) = model::<AlignedZst, _>(Global);
        let error: usize = kani::any();
        let storage = iter.ptr;
        let output = iter.try_fold((), |(), _| if kani::any() { Ok(()) } else { Err(error) });
        assert!(iter.ptr == storage);
        if let Err(value) = output {
            assert!(value == error);
        } else {
            assert!(iter.is_empty());
        }
        kani::cover(
            window.len() == usize::MAX && output.is_ok(),
            "Result continues at maximum length",
        );
        kani::cover(output == Err(error) && !iter.is_empty(), "Result breaks");
        drop(iter);
    }

    #[kani::proof]
    fn check_try_fold_zst_break() {
        let (mut iter, window, _) = model::<AlignedZst, _>(Global);
        kani::assume(window.len() != 0);
        let orig_ptr = iter.ptr;
        let orig_end = iter.end;
        let result = iter.try_fold(0usize, |seen, _| ControlFlow::Break(seen + 1));
        assert!(result == ControlFlow::Break(1));
        assert!(iter.ptr == orig_ptr);
        assert!(iter.end == orig_end.wrapping_byte_sub(1));
        assert_remaining(&iter, orig_ptr, orig_end, window.len(), 1);
        kani::cover(window.len() == 1, "single ZST breaks and empties the iterator");
        kani::cover(window.len() == usize::MAX, "ZST breaks at maximum length after advancing end");
        if window.len() == 1 {
            assert!(iter.is_empty());
            assert!(iter.next().is_none());
        }
        drop(iter);
    }

    // Uses `ObserveDrop` rather than `CountDrop` because CBMC's loop-contract
    // assigns check rejects writes to `static mut TRACKED_DROPS` inside the
    // loop body; exact single-drop counting (`tracked_drops() == 1`) is checked
    // in `check_try_fold_drop_break` below by returning `Break(element)` out of
    // the loop before dropping with `CountDrop`.
    #[kani::proof]
    fn check_try_fold_drop_continue() {
        let window = Window::arbitrary::<DropTracker>();
        let mut iter = tracked::<ObserveDrop>(window, 0);
        let result: ControlFlow<()> = iter.try_fold((), |(), element| {
            if window.small_witness::<DropTracker>() {
                kani::cover(element.0 == 1, "continuing reaches the watched element");
            }
            drop(element);
            ControlFlow::Continue(())
        });
        assert!(result == ControlFlow::Continue(()) && iter.is_empty());
        // The callback destroyed every element. Release the empty allocation.
        iter.forget_remaining_elements_and_dealloc();
    }

    #[kani::proof]
    fn check_try_fold_drop_break() {
        let window = Window::arbitrary::<DropTracker>();
        kani::assume(window.len() > 1);
        let watch_first: bool = kani::any();
        let mut iter = tracked::<CountDrop>(window, usize::from(!watch_first));
        let result: ControlFlow<DropTracker<CountDrop>, ()> =
            iter.try_fold((), |(), element| ControlFlow::Break(element));
        let ControlFlow::Break(first) = result else { unreachable!() };
        assert!(tracked_drops() == 0);
        assert!(iter.len() == window.len() - 1);
        let second = iter.next().unwrap();
        assert!(tracked_drops() == 0);
        assert!(first.0 == u8::from(watch_first) && second.0 == u8::from(!watch_first));
        drop(first);
        assert!(tracked_drops() == usize::from(watch_first));
        drop(second);
        assert!(tracked_drops() == 1);
        iter.forget_remaining_elements_and_dealloc();
        assert!(tracked_drops() == 1);
        if window.small_witness::<DropTracker>() {
            kani::cover(watch_first, "break transfers and drops the watched first element once");
            kani::cover(!watch_first, "break retains and later drops the next owned element once");
        }
    }

    // ---- IntoIter::drop ----

    fn drop_iter<T: Elem, A: Allocator>(alloc: A) -> bool {
        let (iter, window, _) = model::<T, _>(alloc);
        drop(iter);
        if window.small_witness::<T>() {
            kani::cover(window.len() != 0, "drops a nonempty iterator");
            kani::cover(
                window.len() == 0 && (T::IS_ZST || window.cap > 0),
                "drops an exhausted iterator",
            );
        }
        !T::IS_ZST && window.cap != 0
    }

    prove!(drop_iter;
        check_into_iter_drop_u8: u8,
        check_into_iter_drop_usize: usize,
        check_into_iter_drop_nonpow2: NonPow2,
        check_into_iter_drop_nonzero: NonZero<u8>,
        check_into_iter_drop_padded: PaddedNiche,
        check_into_iter_drop_large: LargeElem,
        check_into_iter_drop_unit: (),
        check_into_iter_drop_aligned_zst: AlignedZst,
        check_into_iter_drop_trivial_clone: TrivialCloneElem,
    );
    prove_alloc!(
        drop_iter,
        overalloc: check_into_iter_drop_overalloc,
        drop_alloc: check_into_iter_drop_drop_alloc
    );
}
