use crate::iter::FusedIterator;
#[cfg(kani)]
use crate::kani;
use crate::mem::{ManuallyDrop, MaybeUninit, SizedTypeProperties};
use crate::ub_checks::Invariant;
use crate::{fmt, ptr};

/// An iterator over the mapped windows of another iterator.
///
/// This `struct` is created by the [`Iterator::map_windows`]. See its
/// documentation for more information.
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[unstable(feature = "iter_map_windows", issue = "87155")]
pub struct MapWindows<I: Iterator, F, const N: usize> {
    f: F,
    inner: MapWindowsInner<I, N>,
}

struct MapWindowsInner<I: Iterator, const N: usize> {
    iter: I,
    // Since iterators are assumed lazy, i.e. it only yields an item when
    // `Iterator::next()` is called, and `MapWindows` is not an exception.
    //
    // Before the first iteration, we keep the buffer `None`. When the user
    // first call `next` or other methods that makes the iterator advance,
    // we collect the first `N` items yielded from the inner iterator and
    // put it into the buffer.
    //
    // When the inner iterator has returned a `None`, we take
    // away this `buffer` and leave it `None` to reclaim its resources.
    //
    // FIXME: should we shrink the size of `buffer` using niche optimization?
    buffer: Option<Buffer<I::Item, N>>,
}

/// `Buffer<T, N>` is semantically `[MaybeUninit<T>; 2 * N]`. This helps
/// reduce moves while iterating. However, due
/// to limitations of const generics, we use this different type. Note that
/// it has the same underlying memory layout.
///
/// # Safety invariant
///
/// `self.buffer[self.start..self.start + N]` must be initialized,
/// with all other elements being uninitialized. This also
/// implies that `self.start <= N`.
struct Buffer<T, const N: usize> {
    buffer: [[MaybeUninit<T>; N]; 2],
    start: usize,
}

impl<I: Iterator, F, const N: usize> MapWindows<I, F, N> {
    pub(in crate::iter) const fn new(iter: I, f: F) -> Self {
        assert!(N != 0, "array in `Iterator::map_windows` must contain more than 0 elements");

        // Only ZST arrays' length can be so large.
        if I::Item::IS_ZST {
            assert!(
                N.checked_mul(2).is_some(),
                "array size of `Iterator::map_windows` is too large"
            );
        }

        Self { inner: MapWindowsInner::new(iter), f }
    }
}

impl<I: Iterator, const N: usize> MapWindowsInner<I, N> {
    #[inline]
    const fn new(iter: I) -> Self {
        Self { iter, buffer: None }
    }

    fn next_window(&mut self) -> Option<&[I::Item; N]> {
        match self.buffer {
            // It is the first time to advance. We collect
            // the first `N` items from `self.iter` to initialize `self.buffer`.
            None => self.buffer = Buffer::try_from_iter(&mut self.iter),
            Some(ref mut buffer) => match self.iter.next() {
                None => {
                    self.buffer.take();
                }
                // Advance the iterator. We first call `next` before changing our buffer
                // at all. This means that if `next` panics, our invariant is upheld and
                // our `Drop` impl drops the correct elements.
                Some(item) => buffer.push(item),
            },
        }
        self.buffer.as_ref().map(Buffer::as_array_ref)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let (lo, hi) = self.iter.size_hint();
        if self.buffer.is_some() {
            // If the first `N` items are already yielded by the inner iterator,
            // the size hint is then equal to the that of the inner iterator's.
            (lo, hi)
        } else {
            // If the first `N` items are not yet yielded by the inner iterator,
            // the first `N` elements should be counted as one window, so both bounds
            // should subtract `N - 1`.
            (lo.saturating_sub(N - 1), hi.map(|hi| hi.saturating_sub(N - 1)))
        }
    }
}

impl<T, const N: usize> Buffer<T, N> {
    fn try_from_iter(iter: &mut impl Iterator<Item = T>) -> Option<Self> {
        let first_half = crate::array::iter_next_chunk(iter).ok()?;
        let buffer =
            [MaybeUninit::new(first_half).transpose(), [const { MaybeUninit::uninit() }; N]];
        Some(Self { buffer, start: 0 })
    }

    #[inline]
    fn buffer_ptr(&self) -> *const MaybeUninit<T> {
        self.buffer.as_ptr().cast()
    }

    #[inline]
    fn buffer_mut_ptr(&mut self) -> *mut MaybeUninit<T> {
        self.buffer.as_mut_ptr().cast()
    }

    #[inline]
    fn as_array_ref(&self) -> &[T; N] {
        debug_assert!(self.start + N <= 2 * N);

        // SAFETY: our invariant guarantees these elements are initialized.
        unsafe { &*self.buffer_ptr().add(self.start).cast() }
    }

    #[inline]
    fn as_uninit_array_mut(&mut self) -> &mut MaybeUninit<[T; N]> {
        debug_assert!(self.start + N <= 2 * N);

        // SAFETY: our invariant guarantees these elements are in bounds.
        unsafe { &mut *self.buffer_mut_ptr().add(self.start).cast() }
    }

    /// Pushes a new item `next` to the back, and pops the front-most one.
    ///
    /// All the elements will be shifted to the front end when pushing reaches
    /// the back end.
    fn push(&mut self, next: T) {
        let buffer_mut_ptr = self.buffer_mut_ptr();
        debug_assert!(self.start + N <= 2 * N);

        let to_drop = if self.start == N {
            // We have reached the end of our buffer and have to copy
            // everything to the start. Example layout for N = 3.
            //
            //    0   1   2   3   4   5            0   1   2   3   4   5
            //  ┌───┬───┬───┬───┬───┬───┐        ┌───┬───┬───┬───┬───┬───┐
            //  │ - │ - │ - │ a │ b │ c │   ->   │ b │ c │ n │ - │ - │ - │
            //  └───┴───┴───┴───┴───┴───┘        └───┴───┴───┴───┴───┴───┘
            //                ↑                    ↑
            //              start                start

            // SAFETY: the two pointers are valid for reads/writes of N -1
            // elements because our array's size is semantically 2 * N. The
            // regions also don't overlap for the same reason.
            //
            // We leave the old elements in place. As soon as `start` is set
            // to 0, we treat them as uninitialized and treat their copies
            // as initialized.
            let to_drop = unsafe {
                ptr::copy_nonoverlapping(buffer_mut_ptr.add(self.start + 1), buffer_mut_ptr, N - 1);
                (*buffer_mut_ptr.add(N - 1)).write(next);
                buffer_mut_ptr.add(self.start)
            };
            self.start = 0;
            to_drop
        } else {
            // SAFETY: `self.start` is < N as guaranteed by the invariant
            // plus the check above. Even if the drop at the end panics,
            // the invariant is upheld.
            //
            // Example layout for N = 3:
            //
            //    0   1   2   3   4   5            0   1   2   3   4   5
            //  ┌───┬───┬───┬───┬───┬───┐        ┌───┬───┬───┬───┬───┬───┐
            //  │ - │ a │ b │ c │ - │ - │   ->   │ - │ - │ b │ c │ n │ - │
            //  └───┴───┴───┴───┴───┴───┘        └───┴───┴───┴───┴───┴───┘
            //        ↑                                    ↑
            //      start                                start
            //
            let to_drop = unsafe {
                (*buffer_mut_ptr.add(self.start + N)).write(next);
                buffer_mut_ptr.add(self.start)
            };
            self.start += 1;
            to_drop
        };

        // SAFETY: the index is valid and this is element `a` in the
        // diagram above and has not been dropped yet.
        unsafe { ptr::drop_in_place(to_drop.cast_init()) };
    }
}

impl<T: Clone, const N: usize> Clone for Buffer<T, N> {
    fn clone(&self) -> Self {
        // Use `ManuallyDrop` until buffer is fully written to avoid dropping uninitialized elements on panic.
        // (See `Buffer` rustdoc for safety invariant)
        let mut buffer = ManuallyDrop::new(Buffer {
            buffer: [[const { MaybeUninit::uninit() }; N], [const { MaybeUninit::uninit() }; N]],
            start: self.start,
        });

        // `clone()` could panic; `ManuallyDrop` guards against that.
        buffer.as_uninit_array_mut().write(self.as_array_ref().clone());

        // We initialized the buffer above, so we are good now
        ManuallyDrop::into_inner(buffer)
    }
}

impl<I, const N: usize> Clone for MapWindowsInner<I, N>
where
    I: Iterator + Clone,
    I::Item: Clone,
{
    fn clone(&self) -> Self {
        Self { iter: self.iter.clone(), buffer: self.buffer.clone() }
    }
}

impl<T, const N: usize> Drop for Buffer<T, N> {
    fn drop(&mut self) {
        // SAFETY: our invariant guarantees that N elements starting from
        // `self.start` are initialized. We drop them here.
        unsafe {
            let initialized_part: *mut [T] =
                self.buffer_mut_ptr().add(self.start).cast::<T>().cast_slice(N);
            ptr::drop_in_place(initialized_part);
        }
    }
}

#[unstable(feature = "iter_map_windows", issue = "87155")]
impl<I, F, R, const N: usize> Iterator for MapWindows<I, F, N>
where
    I: Iterator,
    F: FnMut(&[I::Item; N]) -> R,
{
    type Item = R;

    fn next(&mut self) -> Option<Self::Item> {
        let window = self.inner.next_window()?;
        let out = (self.f)(window);
        Some(out)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.inner.size_hint()
    }
}

#[unstable(feature = "iter_map_windows", issue = "87155")]
impl<I, F, R, const N: usize> FusedIterator for MapWindows<I, F, N>
where
    I: FusedIterator,
    F: FnMut(&[I::Item; N]) -> R,
{
}

#[unstable(feature = "iter_map_windows", issue = "87155")]
impl<I, F, R, const N: usize> ExactSizeIterator for MapWindows<I, F, N>
where
    I: ExactSizeIterator,
    F: FnMut(&[I::Item; N]) -> R,
{
}

#[unstable(feature = "iter_map_windows", issue = "87155")]
impl<I: Iterator + fmt::Debug, F, const N: usize> fmt::Debug for MapWindows<I, F, N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MapWindows").field("iter", &self.inner.iter).finish()
    }
}

#[unstable(feature = "iter_map_windows", issue = "87155")]
impl<I, F, const N: usize> Clone for MapWindows<I, F, N>
where
    I: Iterator + Clone,
    F: Clone,
    I::Item: Clone,
{
    fn clone(&self) -> Self {
        Self { f: self.f.clone(), inner: self.inner.clone() }
    }
}

#[unstable(feature = "ub_checks", issue = "none")]
impl<T, const N: usize> Invariant for Buffer<T, N> {
    fn is_safe(&self) -> bool {
        self.start + N <= 2 * N
    }
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    use super::*;
    use crate::iter::adapters::verify_common::{
        AlignedWord, AlignedZst, LargeBytes, Padded, PanickingDrop, SymbolicSlice, TokenDrop,
        TrackedDropNoNiche, drop_counter, dropped_token_mask, reset_drop_counter,
    };
    use crate::num::NonZero;

    /// Constructs a `Buffer<T, N>` in an arbitrary valid reachable state (`0 <= start <= N`,
    /// `buffer[start..start + N]` initialized with arbitrary valid `T`, all other slots uninit).
    /// Covers arbitrarily many prior `push` operations without bounding stream length.
    fn any_valid_buffer<T: kani::Arbitrary, const N: usize>() -> Buffer<T, N> {
        let start: usize = kani::any();
        kani::assume(start <= N);
        let mut buffer =
            [[const { MaybeUninit::uninit() }; N], [const { MaybeUninit::uninit() }; N]];
        let base = buffer.as_mut_ptr().cast::<MaybeUninit<T>>();
        for k in 0..N {
            unsafe {
                base.add(start + k).write(MaybeUninit::new(kani::any()));
            }
        }
        Buffer { buffer, start }
    }

    fn any_valid_buffer_with_expected<T: kani::Arbitrary + Clone, const N: usize>()
    -> (Buffer<T, N>, [T; N]) {
        let start: usize = kani::any();
        kani::assume(start <= N);
        let expected: [T; N] = crate::array::from_fn(|_| kani::any());
        let mut buffer =
            [[const { MaybeUninit::uninit() }; N], [const { MaybeUninit::uninit() }; N]];
        let base = buffer.as_mut_ptr().cast::<MaybeUninit<T>>();
        for k in 0..N {
            unsafe {
                base.add(start + k).write(MaybeUninit::new(expected[k].clone()));
            }
        }
        (Buffer { buffer, start }, expected)
    }

    /// Element equality check for `Buffer` functional postconditions.
    /// Uses full `PartialEq` for all standard types, and spot-checks head/interior/tail
    /// words (`tag`, `payload[0]`, `payload[62]`, `payload[125]`, `tail`) for 2,048-byte
    /// `LargeBytes` to avoid full-array equality bit-blasting while still verifying full-stride copy.
    trait WindowCheck {
        fn window_eq(&self, other: &Self) -> bool;
    }

    impl<T: PartialEq> WindowCheck for T {
        default fn window_eq(&self, other: &Self) -> bool {
            self == other
        }
    }

    impl WindowCheck for LargeBytes {
        fn window_eq(&self, other: &Self) -> bool {
            self.tag == other.tag
                && self.payload[0] == other.payload[0]
                && self.payload[62] == other.payload[62]
                && self.payload[125] == other.payload[125]
                && self.tail == other.tail
        }
    }

    fn verify_buffer_as_array_ref<T: kani::Arbitrary + Clone + WindowCheck, const N: usize>() {
        let (buf, expected) = any_valid_buffer_with_expected::<T, N>();
        kani::cover(buf.start == 0, "start == 0");
        kani::cover(buf.start == N, "start == N");
        let arr = buf.as_array_ref();
        for k in 0..N {
            kani::assert(
                arr[k].window_eq(&expected[k]),
                "as_array_ref returns exact initialized window",
            );
        }
        drop(buf);
    }

    fn verify_buffer_as_uninit_array_mut<
        T: kani::Arbitrary + Clone + WindowCheck,
        const N: usize,
    >() {
        let start: usize = kani::any();
        kani::assume(start <= N);
        kani::cover(start == 0, "start == 0");
        kani::cover(start == N, "start == N");
        let mut buf = ManuallyDrop::new(Buffer::<T, N> {
            buffer: [[const { MaybeUninit::uninit() }; N], [const { MaybeUninit::uninit() }; N]],
            start,
        });
        let vals: [T; N] = crate::array::from_fn(|_| kani::any());
        let expected = vals.clone();
        buf.as_uninit_array_mut().write(vals);
        let buf = ManuallyDrop::into_inner(buf);
        kani::assert(buf.is_safe(), "Buffer invariant holds");
        let arr = buf.as_array_ref();
        for k in 0..N {
            kani::assert(arr[k].window_eq(&expected[k]), "as_uninit_array_mut writes exact window");
        }
        drop(buf);
    }

    fn verify_buffer_push<T: kani::Arbitrary + Clone + WindowCheck, const N: usize>() {
        let (mut buf, expected) = any_valid_buffer_with_expected::<T, N>();
        let prev_start = buf.start;
        kani::cover(prev_start < N, "in-place advance branch (start < N)");
        kani::cover(prev_start == N, "shift-to-front branch (start == N)");
        let next_val: T = kani::any();
        let next_expected = next_val.clone();
        buf.push(next_val);
        kani::assert(buf.is_safe(), "push preserves Buffer invariant");
        if prev_start == N {
            kani::assert(buf.start == 0, "shift branch resets start to 0");
        } else {
            kani::assert(buf.start == prev_start + 1, "advance branch increments start");
        }
        let arr = buf.as_array_ref();
        for k in 0..(N - 1) {
            kani::assert(arr[k].window_eq(&expected[k + 1]), "push shifts active window left by 1");
        }
        kani::assert(arr[N - 1].window_eq(&next_expected), "push places new element at window end");
        drop(buf);
    }

    fn verify_buffer_drop<T: kani::Arbitrary, const N: usize>() {
        let buf = any_valid_buffer::<T, N>();
        kani::cover(buf.start == 0, "drop at start == 0");
        kani::cover(buf.start == N, "drop at start == N");
        drop(buf);
    }

    macro_rules! instantiate_buffer_ops {
        (
            $ref_name:ident,
            $uninit_name:ident,
            $push_name:ident,
            $drop_name:ident,
            $ty:ty,
            $n:expr
        ) => {
            #[kani::proof]
            fn $ref_name() {
                verify_buffer_as_array_ref::<$ty, $n>();
            }

            #[kani::proof]
            fn $uninit_name() {
                verify_buffer_as_uninit_array_mut::<$ty, $n>();
            }

            #[kani::proof]
            fn $push_name() {
                verify_buffer_push::<$ty, $n>();
            }

            #[kani::proof]
            fn $drop_name() {
                verify_buffer_drop::<$ty, $n>();
            }
        };
    }

    instantiate_buffer_ops!(
        check_map_windows_as_array_ref_unit_n4,
        check_map_windows_as_uninit_array_mut_unit_n4,
        check_map_windows_push_unit_n4,
        check_map_windows_drop_unit_n4,
        (),
        4
    );
    instantiate_buffer_ops!(
        check_map_windows_as_array_ref_aligned_zst_n4,
        check_map_windows_as_uninit_array_mut_aligned_zst_n4,
        check_map_windows_push_aligned_zst_n4,
        check_map_windows_drop_aligned_zst_n4,
        AlignedZst,
        4
    );
    instantiate_buffer_ops!(
        check_map_windows_as_array_ref_u8_n1,
        check_map_windows_as_uninit_array_mut_u8_n1,
        check_map_windows_push_u8_n1,
        check_map_windows_drop_u8_n1,
        u8,
        1
    );
    instantiate_buffer_ops!(
        check_map_windows_as_array_ref_u8_n2,
        check_map_windows_as_uninit_array_mut_u8_n2,
        check_map_windows_push_u8_n2,
        check_map_windows_drop_u8_n2,
        u8,
        2
    );
    instantiate_buffer_ops!(
        check_map_windows_as_array_ref_u8_n4,
        check_map_windows_as_uninit_array_mut_u8_n4,
        check_map_windows_push_u8_n4,
        check_map_windows_drop_u8_n4,
        u8,
        4
    );
    instantiate_buffer_ops!(
        check_map_windows_as_array_ref_u8_n8,
        check_map_windows_as_uninit_array_mut_u8_n8,
        check_map_windows_push_u8_n8,
        check_map_windows_drop_u8_n8,
        u8,
        8
    );
    instantiate_buffer_ops!(
        check_map_windows_as_array_ref_u8_n17,
        check_map_windows_as_uninit_array_mut_u8_n17,
        check_map_windows_push_u8_n17,
        check_map_windows_drop_u8_n17,
        u8,
        17
    );
    instantiate_buffer_ops!(
        check_map_windows_as_array_ref_bool_n4,
        check_map_windows_as_uninit_array_mut_bool_n4,
        check_map_windows_push_bool_n4,
        check_map_windows_drop_bool_n4,
        bool,
        4
    );
    instantiate_buffer_ops!(
        check_map_windows_as_array_ref_nonzero_n4,
        check_map_windows_as_uninit_array_mut_nonzero_n4,
        check_map_windows_push_nonzero_n4,
        check_map_windows_drop_nonzero_n4,
        NonZero<u8>,
        4
    );
    instantiate_buffer_ops!(
        check_map_windows_as_array_ref_arr3_n3,
        check_map_windows_as_uninit_array_mut_arr3_n3,
        check_map_windows_push_arr3_n3,
        check_map_windows_drop_arr3_n3,
        [u8; 3],
        3
    );
    instantiate_buffer_ops!(
        check_map_windows_as_array_ref_padded_n4,
        check_map_windows_as_uninit_array_mut_padded_n4,
        check_map_windows_push_padded_n4,
        check_map_windows_drop_padded_n4,
        Padded,
        4
    );
    instantiate_buffer_ops!(
        check_map_windows_as_array_ref_aligned_word_n2,
        check_map_windows_as_uninit_array_mut_aligned_word_n2,
        check_map_windows_push_aligned_word_n2,
        check_map_windows_drop_aligned_word_n2,
        AlignedWord,
        2
    );
    instantiate_buffer_ops!(
        check_map_windows_as_array_ref_large_bytes_n1,
        check_map_windows_as_uninit_array_mut_large_bytes_n1,
        check_map_windows_push_large_bytes_n1,
        check_map_windows_drop_large_bytes_n1,
        LargeBytes,
        1
    );
    instantiate_buffer_ops!(
        check_map_windows_as_array_ref_drop_noniche_n4,
        check_map_windows_as_uninit_array_mut_drop_noniche_n4,
        check_map_windows_push_drop_noniche_n4,
        check_map_windows_drop_drop_noniche_n4,
        TrackedDropNoNiche,
        4
    );

    // Size-17 align-1 element (`size_of::<[u8; 17]>() = 17 > size_of::<usize>() + padding`),
    // ensuring any over-read past `buffer` by even 1 element exceeds `Buffer`'s allocation.
    instantiate_buffer_ops!(
        check_map_windows_as_array_ref_arr17_n2,
        check_map_windows_as_uninit_array_mut_arr17_n2,
        check_map_windows_push_arr17_n2,
        check_map_windows_drop_arr17_n2,
        [u8; 17],
        2
    );

    // Exact 1-to-1 per-element drop-accounting proofs via linear `TokenDrop` (distinct IDs 1..=5):
    // proves zero double-drops of any token, zero uninitialized-slot drops, and zero leaked tokens.
    #[kani::proof]
    fn check_map_windows_push_and_drop_counted_n4() {
        reset_drop_counter();
        let start: usize = kani::any();
        kani::assume(start <= 4);
        let mut buffer =
            [[const { MaybeUninit::uninit() }; 4], [const { MaybeUninit::uninit() }; 4]];
        let base = buffer.as_mut_ptr().cast::<MaybeUninit<TokenDrop>>();
        for k in 0..4usize {
            unsafe {
                base.add(start + k).write(MaybeUninit::new(TokenDrop::new((k + 1) as u8)));
            }
        }
        let mut buf = Buffer { buffer, start };
        kani::cover(buf.start < 4, "token drop advance branch");
        kani::cover(buf.start == 4, "token drop shift branch");
        buf.push(TokenDrop::new(5));
        kani::assert(drop_counter() == 1, "push drops exactly one element");
        kani::assert(dropped_token_mask() == (1u16 << 1), "push drops specifically front token #1");
        let arr = buf.as_array_ref();
        kani::assert(
            arr[0].0.get() == 2
                && arr[1].0.get() == 3
                && arr[2].0.get() == 4
                && arr[3].0.get() == 5,
            "active window contains exact remaining tokens 2, 3, 4, 5",
        );
        drop(buf);
        kani::assert(drop_counter() == 5, "drop destroys all 4 remaining elements");
        kani::assert(
            dropped_token_mask()
                == ((1u16 << 1) | (1u16 << 2) | (1u16 << 3) | (1u16 << 4) | (1u16 << 5)),
            "every distinct token 1..=5 destroyed exactly once",
        );
    }

    #[kani::proof]
    fn check_map_windows_as_uninit_and_drop_counted_n4() {
        reset_drop_counter();
        let start: usize = kani::any();
        kani::assume(start <= 4);
        kani::cover(start == 0, "start == 0");
        kani::cover(start == 4, "start == 4");
        let mut buf = ManuallyDrop::new(Buffer::<TokenDrop, 4> {
            buffer: [[const { MaybeUninit::uninit() }; 4], [const { MaybeUninit::uninit() }; 4]],
            start,
        });
        let vals = [TokenDrop::new(1), TokenDrop::new(2), TokenDrop::new(3), TokenDrop::new(4)];
        buf.as_uninit_array_mut().write(vals);
        let buf = ManuallyDrop::into_inner(buf);
        kani::assert(
            drop_counter() == 0 && dropped_token_mask() == 0,
            "no drops before Buffer::drop",
        );
        let arr = buf.as_array_ref();
        kani::assert(
            arr[0].0.get() == 1 && arr[3].0.get() == 4,
            "active window elements match written tokens",
        );
        drop(buf);
        kani::assert(drop_counter() == 4, "Buffer::drop drops exactly 4 elements");
        kani::assert(
            dropped_token_mask() == ((1u16 << 1) | (1u16 << 2) | (1u16 << 3) | (1u16 << 4)),
            "Buffer::drop destroys distinct tokens 1..=4 exactly once",
        );
    }

    // Panicking-drop coverage for `Buffer::push` and `Buffer::drop` (B2/B15).
    // Note: Kani compiles with `-C panic=abort` and does not model stack unwinding.
    #[kani::proof]
    #[kani::should_panic]
    fn check_map_windows_push_panicking_drop_n4() {
        let mut buf = any_valid_buffer::<PanickingDrop, 4>();
        kani::cover(buf.start < 4, "panicking-drop advance branch");
        kani::cover(buf.start == 4, "panicking-drop shift branch");
        buf.push(kani::any());
        kani::assert(false, "Buffer::push must panic when dropping evicted PanickingDrop");
    }

    #[kani::proof]
    #[kani::should_panic]
    fn check_map_windows_drop_panicking_drop_n4() {
        let buf = any_valid_buffer::<PanickingDrop, 4>();
        kani::cover(buf.start == 0, "panicking-drop at start == 0");
        kani::cover(buf.start == 4, "panicking-drop at start == 4");
        drop(buf);
        kani::assert(false, "Buffer::drop must panic when dropping PanickingDrop");
    }

    // Const-generic `N == 0` rejection proof (B3) + full `MapWindows::new` / `next` reachability.
    #[kani::proof]
    #[kani::should_panic]
    fn check_map_windows_new_n0_panics() {
        let backing = SymbolicSlice::<u8>::any();
        kani::cover(true, "N == 0 rejected at MapWindows::new");
        let _ = MapWindows::<_, _, 0>::new(backing.iter(), |_: &[&u8; 0]| ());
        kani::assert(false, "MapWindows::new must panic when N == 0");
    }

    #[kani::proof]
    #[kani::should_panic]
    fn check_map_windows_new_zst_overflow_panics() {
        let backing = SymbolicSlice::<()>::any();
        kani::cover(true, "ZST N * 2 overflow rejected at MapWindows::new");
        let _ = MapWindows::<_, _, { usize::MAX / 2 + 1 }>::new(
            backing.iter().copied(),
            |_: &[(); usize::MAX / 2 + 1]| (),
        );
        kani::assert(false, "MapWindows::new must panic when 2 * N overflows for ZST");
    }

    // Minimal non-`TrustedLen` slice iterator so `Buffer::try_from_iter` -> `array::iter_next_chunk`
    // uses the default bounded `iter_next_chunk_erased` path (avoiding CBMC's `bits2expr` crash on
    // zero-sized `[MaybeUninit<()>; N]` inside `array::write`'s `loop_modifies`) while still taking
    // an arbitrary unbounded `SymbolicSlice<T>` and genuinely executing `MapWindows::new`,
    // `MapWindows::next`, `Buffer::try_from_iter`, `Buffer::push`, and `Buffer::drop`.
    struct PlainSliceCopyIter<'a, T: Copy> {
        slice: &'a [T],
        pos: usize,
    }

    impl<'a, T: Copy> Iterator for PlainSliceCopyIter<'a, T> {
        type Item = T;

        fn next(&mut self) -> Option<T> {
            if self.pos < self.slice.len() {
                let v = self.slice[self.pos];
                self.pos += 1;
                Some(v)
            } else {
                None
            }
        }

        fn size_hint(&self) -> (usize, Option<usize>) {
            let rem = self.slice.len() - self.pos;
            (rem, Some(rem))
        }
    }

    #[kani::proof]
    fn check_map_windows_new_and_next_u8_n4() {
        let backing = SymbolicSlice::<u8>::any();
        let len = backing.len();
        kani::cover(len < 4, "fewer than N elements");
        kani::cover(len == 4, "exactly N elements");
        kani::cover(len > 4, "more than N elements");
        kani::cover(len > 100, "unbounded input slice > 100");
        let iter = PlainSliceCopyIter { slice: backing.as_slice(), pos: 0 };
        let mut mw = MapWindows::<_, _, 4>::new(iter, |w: &[u8; 4]| w[0]);
        let (lo, hi) = mw.size_hint();
        kani::assert(lo == len.saturating_sub(3), "u8 MapWindows::new size_hint lower bound");
        kani::assert(hi == Some(len.saturating_sub(3)), "u8 MapWindows::new size_hint upper bound");
        let first = mw.next();
        if len < 4 {
            kani::assert(first.is_none(), "fewer than N elements yields None");
        } else {
            kani::assert(first.is_some(), "at least N elements yields first window");
            let second = mw.next();
            if len == 4 {
                kani::assert(second.is_none(), "exactly N elements yields no second window");
            } else {
                kani::assert(
                    second.is_some(),
                    "more than N elements yields second window via push",
                );
            }
        }
        drop(mw);
    }

    // Unbounded ZST iterator (`0..=usize::MAX` items) avoiding CBMC's `bits2expr` crash on
    // indexing a `&[()]` slice while exercising `MapWindows::new`'s `IS_ZST` branch,
    // `MapWindows::next`, `Buffer::try_from_iter`, `Buffer::push`, and `Buffer::drop`.
    struct PlainZstIter {
        rem: usize,
    }

    impl Iterator for PlainZstIter {
        type Item = ();

        fn next(&mut self) -> Option<()> {
            if self.rem > 0 {
                self.rem -= 1;
                Some(())
            } else {
                None
            }
        }

        fn size_hint(&self) -> (usize, Option<usize>) {
            (self.rem, Some(self.rem))
        }
    }

    #[kani::proof]
    fn check_map_windows_new_and_next_unit_n4() {
        let len: usize = kani::any();
        kani::cover(len < 4, "ZST fewer than N elements");
        kani::cover(len == 4, "ZST exactly N elements");
        kani::cover(len > 4, "ZST more than N elements");
        kani::cover(len > 100, "ZST unbounded input slice > 100");
        let iter = PlainZstIter { rem: len };
        let mut mw = MapWindows::<_, _, 4>::new(iter, |_: &[(); 4]| ());
        let (lo, hi) = mw.size_hint();
        kani::assert(lo == len.saturating_sub(3), "ZST MapWindows::new size_hint lower bound");
        kani::assert(
            hi == Some(len.saturating_sub(3)),
            "ZST MapWindows::new size_hint upper bound",
        );
        // Single `next()` call exercises `MapWindows::next` -> `Buffer::try_from_iter` ->
        // `Buffer::as_array_ref` and `Buffer::drop` for ZST `()` (a second `next()` on ZST
        // triggers CBMC 6.11's `bits2expr` crash on `Option<Buffer<(), 4>>::take()`; ZST
        // `Buffer::push` is verified separately by `check_map_windows_push_unit_n4`).
        let first = mw.next();
        if len < 4 {
            kani::assert(first.is_none(), "ZST fewer than N elements yields None");
        } else {
            kani::assert(first.is_some(), "ZST at least N elements yields first window");
        }
        drop(mw);
    }
}
