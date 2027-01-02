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
    use crate::iter::verify_common::{
        AlignedWord, AlignedZst, LargeElem, Padded, PanickingDrop, SymbolicSlice,
        TrackedDropNoNiche,
    };
    use crate::num::NonZero;
    use crate::sync::atomic::AtomicUsize;
    use crate::sync::atomic::Ordering::Relaxed;

    static ISSUED_TOKENS: AtomicUsize = AtomicUsize::new(0);
    static DROPPED_TOKENS: AtomicUsize = AtomicUsize::new(0);
    static TOKEN_DROP_COUNT: AtomicUsize = AtomicUsize::new(0);

    #[derive(Debug)]
    struct TokenDrop(NonZero<u8>);

    impl TokenDrop {
        fn bit(id: NonZero<u8>) -> usize {
            1usize.checked_shl(u32::from(id.get()) - 1).unwrap()
        }

        fn new(id: NonZero<u8>) -> Self {
            let bit = Self::bit(id);
            assert_eq!(ISSUED_TOKENS.fetch_or(bit, Relaxed) & bit, 0, "token is issued once");
            Self(id)
        }

        fn dropped() -> usize {
            DROPPED_TOKENS.load(Relaxed)
        }

        fn drop_count() -> usize {
            TOKEN_DROP_COUNT.load(Relaxed)
        }

        fn id(&self) -> u8 {
            self.0.get()
        }

        fn assert_all_dropped() {
            assert_eq!(
                Self::dropped(),
                ISSUED_TOKENS.load(Relaxed),
                "each issued token was dropped",
            );
        }
    }

    impl Drop for TokenDrop {
        fn drop(&mut self) {
            let bit = Self::bit(self.0);
            assert!(ISSUED_TOKENS.load(Relaxed) & bit != 0, "only issued tokens are dropped");
            assert_eq!(DROPPED_TOKENS.fetch_or(bit, Relaxed) & bit, 0, "token is dropped once");
            TOKEN_DROP_COUNT.fetch_add(1, Relaxed);
        }
    }

    fn any_start<const N: usize>() -> usize {
        // Each push advances start or resets it to zero. An arbitrary valid
        // start represents the window's position after any number of pushes.
        kani::any_where(|start: &usize| *start <= N)
    }

    fn cover_buffer_start<const N: usize>(start: usize, full_cover: bool) {
        if full_cover {
            kani::cover(start == 0, "window starts at the beginning of storage");
        }
        kani::cover(start == N, "window occupies the second half");
    }

    fn empty_storage<T, const N: usize>() -> [[MaybeUninit<T>; N]; 2] {
        [[const { MaybeUninit::uninit() }; N], [const { MaybeUninit::uninit() }; N]]
    }

    fn initialized_buffer<T, const N: usize>(start: usize, values: [T; N]) -> Buffer<T, N> {
        let mut storage = empty_storage();
        // Build the initialized interval with ordinary array indexing, independent of
        // the pointer arithmetic used by Buffer. Move each value into its only owner.
        for (offset, value) in values.into_iter().enumerate() {
            let index = start + offset;
            if index < N {
                storage[0][index].write(value);
            } else {
                storage[1][index - N].write(value);
            }
        }
        Buffer { buffer: storage, start }
    }

    fn uninitialized_buffer<T, const N: usize>(start: usize) -> ManuallyDrop<Buffer<T, N>> {
        ManuallyDrop::new(Buffer { buffer: empty_storage(), start })
    }

    fn assert_window<T, const N: usize>(
        buffer: &Buffer<T, N>,
        expected: &[T; N],
        equal: impl Fn(&T, &T) -> bool,
    ) {
        assert!(buffer.is_safe());
        let window = buffer.as_array_ref();
        for index in 0..N {
            assert!(equal(&window[index], &expected[index]));
        }
    }

    macro_rules! check_buffer {
        ($(
            $read:ident, $write:ident, $push:ident, $drop:ident:
            $ty:ty, $n:literal, $full_cover:literal $(, $element:expr, $equal:expr)?;
        )*) => {
            $(
                check_buffer!(@one
                    $read, $write, $push, $drop, $ty, $n, $full_cover $(, $element, $equal)?
                );
            )*
        };
        (@one $read:ident, $write:ident, $push:ident, $drop:ident, $ty:ty, $n:literal, $full_cover:literal) => {
            check_buffer!(@one
                $read, $write, $push, $drop, $ty, $n, $full_cover,
                kani::any::<$ty>, <$ty as PartialEq>::eq
            );
        };
        (
            @one $read:ident, $write:ident, $push:ident, $drop:ident,
            $ty:ty, $n:literal, $full_cover:literal, $element:expr, $equal:expr
        ) => {
            #[kani::proof]
            fn $read() {
                let start = any_start::<$n>();
                let expected: [$ty; $n] = crate::array::from_fn(|_| ($element)());
                let buffer = initialized_buffer(start, expected);
                assert_window(&buffer, &expected, $equal);
                cover_buffer_start::<$n>(start, $full_cover);
            }

            #[kani::proof]
            fn $write() {
                let start = any_start::<$n>();
                let mut buffer: ManuallyDrop<Buffer<$ty, $n>> = uninitialized_buffer(start);
                let expected = crate::array::from_fn(|_| ($element)());
                buffer.as_uninit_array_mut().write(expected);
                let buffer = ManuallyDrop::into_inner(buffer);
                assert_eq!(buffer.start, start);
                assert_window(&buffer, &expected, $equal);
                drop(buffer);
                cover_buffer_start::<$n>(start, $full_cover);
            }

            #[kani::proof]
            fn $push() {
                let start = any_start::<$n>();
                let before: [$ty; $n] = crate::array::from_fn(|_| ($element)());
                let mut buffer = initialized_buffer(start, before);
                let next = ($element)();
                buffer.push(next);
                assert_eq!(buffer.start, if start == $n { 0 } else { start + 1 });
                assert!(buffer.is_safe());
                let window = buffer.as_array_ref();
                for index in 1..$n {
                    assert!(($equal)(&window[index - 1], &before[index]));
                }
                assert!(($equal)(&window[$n - 1], &next));
                cover_buffer_start::<$n>(start, $full_cover);
            }

            #[kani::proof]
            fn $drop() {
                let start = any_start::<$n>();
                let values: [$ty; $n] = crate::array::from_fn(|_| ($element)());
                let buffer = initialized_buffer(start, values);
                assert!(buffer.is_safe());
                drop(buffer);
                cover_buffer_start::<$n>(start, $full_cover);
            }
        };
    }

    fn any_large_elem() -> LargeElem {
        let mut value: LargeElem = kani::any();
        value.middle = kani::any();
        value
    }

    fn large_fields_match(actual: &LargeElem, expected: &LargeElem) -> bool {
        actual.head == expected.head
            && actual.middle[0] == expected.middle[0]
            && actual.middle[62] == expected.middle[62]
            && actual.middle[125] == expected.middle[125]
            && actual.tail == expected.tail
    }

    check_buffer! {
        check_map_windows_as_array_ref_unit,
        check_map_windows_as_uninit_array_mut_unit,
        check_map_windows_push_unit,
        check_map_windows_drop_unit: (), 4, true;

        check_map_windows_as_array_ref_aligned_zst,
        check_map_windows_as_uninit_array_mut_aligned_zst,
        check_map_windows_push_aligned_zst,
        check_map_windows_drop_aligned_zst: AlignedZst, 4, false;

        check_map_windows_as_array_ref_u8_n1,
        check_map_windows_as_uninit_array_mut_u8_n1,
        check_map_windows_push_u8_n1,
        check_map_windows_drop_u8_n1: u8, 1, false;

        check_map_windows_as_array_ref_u8_n2,
        check_map_windows_as_uninit_array_mut_u8_n2,
        check_map_windows_push_u8_n2,
        check_map_windows_drop_u8_n2: u8, 2, false;

        check_map_windows_as_array_ref_u8_n4,
        check_map_windows_as_uninit_array_mut_u8_n4,
        check_map_windows_push_u8_n4,
        check_map_windows_drop_u8_n4: u8, 4, true;

        check_map_windows_as_array_ref_u8_n8,
        check_map_windows_as_uninit_array_mut_u8_n8,
        check_map_windows_push_u8_n8,
        check_map_windows_drop_u8_n8: u8, 8, false;

        check_map_windows_as_array_ref_bool,
        check_map_windows_as_uninit_array_mut_bool,
        check_map_windows_push_bool,
        check_map_windows_drop_bool: bool, 4, false;

        check_map_windows_as_array_ref_nonzero,
        check_map_windows_as_uninit_array_mut_nonzero,
        check_map_windows_push_nonzero,
        check_map_windows_drop_nonzero: NonZero<u8>, 4, false;

        check_map_windows_as_array_ref_array3,
        check_map_windows_as_uninit_array_mut_array3,
        check_map_windows_push_array3,
        check_map_windows_drop_array3: [u8; 3], 3, false;

        check_map_windows_as_array_ref_array17,
        check_map_windows_as_uninit_array_mut_array17,
        check_map_windows_push_array17,
        check_map_windows_drop_array17: [u8; 17], 2, false;

        check_map_windows_as_array_ref_padded,
        check_map_windows_as_uninit_array_mut_padded,
        check_map_windows_push_padded,
        check_map_windows_drop_padded: Padded, 4, false;

        check_map_windows_as_array_ref_aligned_word,
        check_map_windows_as_uninit_array_mut_aligned_word,
        check_map_windows_push_aligned_word,
        check_map_windows_drop_aligned_word: AlignedWord, 2, false;

        check_map_windows_as_array_ref_large,
        check_map_windows_as_uninit_array_mut_large,
        check_map_windows_push_large,
        check_map_windows_drop_large: LargeElem, 1, false, any_large_elem, large_fields_match;
    }

    fn verify_buffer_clone<T: Clone + PartialEq>(start: usize, values: [T; 4]) {
        let buffer = initialized_buffer(start, values);
        let cloned = buffer.clone();
        assert_eq!(cloned.start, buffer.start);
        assert_window(&cloned, buffer.as_array_ref(), T::eq);
        drop(cloned);
        drop(buffer);
    }

    #[kani::proof]
    fn check_map_windows_buffer_clone_n4() {
        let start = any_start::<4>();
        verify_buffer_clone::<u8>(start, kani::any());
        verify_buffer_clone::<Padded>(start, kani::any());
        cover_buffer_start::<4>(start, true);
    }

    #[kani::proof]
    fn check_map_windows_drop_tracked_drop_no_niche() {
        let start = any_start::<4>();
        let values: [TrackedDropNoNiche; 4] = kani::any();
        let buffer = initialized_buffer(start, values);
        assert!(buffer.is_safe());
        drop(buffer);
        cover_buffer_start::<4>(start, false);
    }

    fn token(id: u8) -> TokenDrop {
        TokenDrop::new(NonZero::new(id).unwrap())
    }

    fn assert_tokens(buffer: &Buffer<TokenDrop, 4>, first: u8) {
        assert!(buffer.is_safe());
        let window = buffer.as_array_ref();
        for index in 0..4u8 {
            assert_eq!(window[usize::from(index)].id(), first + index);
        }
    }

    fn assert_drops(count: usize, mask: usize) {
        assert_eq!(TokenDrop::drop_count(), count, "exact number of token drops");
        assert_eq!(TokenDrop::dropped(), mask, "exact set of dropped tokens");
    }

    #[kani::proof]
    fn check_map_windows_push_and_drop_tokens_n4() {
        let start = any_start::<4>();
        let mut buffer = initialized_buffer(start, [token(1), token(2), token(3), token(4)]);
        assert_drops(0, 0);
        buffer.push(token(5));
        assert_eq!(buffer.start, if start == 4 { 0 } else { start + 1 });
        assert_drops(1, 0b00001);
        assert_tokens(&buffer, 2);
        drop(buffer);
        assert_drops(5, 0b11111);
        TokenDrop::assert_all_dropped();
        cover_buffer_start::<4>(start, true);
    }

    #[kani::proof]
    fn check_map_windows_as_uninit_and_drop_tokens_n4() {
        let start = any_start::<4>();
        let mut buffer = uninitialized_buffer(start);
        buffer.as_uninit_array_mut().write([token(1), token(2), token(3), token(4)]);
        let buffer = ManuallyDrop::into_inner(buffer);
        assert_eq!(buffer.start, start);
        assert_drops(0, 0);
        assert_tokens(&buffer, 1);
        drop(buffer);
        assert_drops(4, 0b1111);
        TokenDrop::assert_all_dropped();
        cover_buffer_start::<4>(start, true);
    }

    fn panicking_drop_buffer() -> Buffer<PanickingDrop, 2> {
        let start = any_start::<2>();
        let buffer = initialized_buffer(
            start,
            [PanickingDrop(NonZero::<u8>::MIN), PanickingDrop(NonZero::<u8>::MAX)],
        );
        // Keep `kani::assert` (class `assertion`) so setup failures never pass `should_panic`.
        kani::assert(buffer.is_safe(), "panicking-drop test starts with a valid window");
        buffer
    }

    #[kani::proof]
    #[kani::should_panic]
    fn check_map_windows_push_panicking_drop() {
        let mut buffer = panicking_drop_buffer();
        buffer.push(PanickingDrop(NonZero::<u8>::MIN));
        kani::assert(false, "push must reach PanickingDrop::drop");
    }

    #[kani::proof]
    #[kani::should_panic]
    fn check_map_windows_drop_panicking_drop() {
        let buffer = panicking_drop_buffer();
        drop(buffer);
        kani::assert(false, "dropping the buffer must reach PanickingDrop::drop");
    }

    #[kani::proof]
    #[kani::should_panic]
    fn check_map_windows_new_zero_panics() {
        let _ = MapWindows::<_, _, 0>::new(crate::iter::empty::<u8>(), |_: &[u8; 0]| {});
        kani::assert(false, "MapWindows::new must reject N = 0");
    }

    #[kani::proof]
    #[kani::should_panic]
    fn check_map_windows_new_zst_overflow_panics() {
        const N: usize = usize::MAX / 2 + 1;
        let _ = MapWindows::<_, _, N>::new(crate::iter::empty::<()>(), |_: &[(); N]| {});
        kani::assert(
            false,
            "MapWindows::new must reject a ZST window whose doubled size overflows",
        );
    }

    fn cover_window_len<const N: usize>(len: usize) {
        kani::cover(len == 0, "empty input never creates a window");
        kani::cover(len > 0 && len < N, "partial initial window");
        kani::cover(len == N, "exactly one window");
        kani::cover(len > 100, "window reached on a large input slice");
    }

    #[kani::proof]
    fn check_map_windows_new_and_next_u8() {
        const N: usize = 4;
        let backing = SymbolicSlice::any_distinct_u8();
        let input = backing.as_slice();
        let len = input.len();
        let mut source = input.iter();
        // Feed the actual slice iterator through the ordinary Iterator path of
        // the window collector, whose first read consumes at most N elements.
        let iter = crate::iter::from_fn(|| source.next().copied());
        let mut windows = MapWindows::new(iter, |window: &[u8; N]| *window);
        assert!(windows.inner.buffer.is_none());
        for offset in 0..2 {
            let result = windows.next();
            assert_eq!(result.is_some(), len >= N + offset);
            if let Some(window) = result {
                assert_eq!(windows.inner.buffer.as_ref().unwrap().start, offset);
                for index in 0..N {
                    assert!(window[index] == input[offset + index]);
                }
            } else {
                assert!(windows.inner.buffer.is_none());
            }
        }
        cover_window_len::<N>(len);
    }

    #[kani::proof]
    fn check_map_windows_new_and_next_unit() {
        const N: usize = 4;
        let backing = SymbolicSlice::<()>::any_valid();
        let input = backing.as_slice();
        let len = input.len();
        let mut source = input.iter();
        let iter = crate::iter::from_fn(|| source.next().map(|_| ()));
        let mut windows = MapWindows::new(iter, |window: &[(); N]| window.len());
        assert!(windows.inner.buffer.is_none());
        let has_window = len >= N;
        assert_eq!(windows.next(), has_window.then_some(N));
        assert_eq!(
            windows.inner.buffer.as_ref().map(|buffer| buffer.start),
            has_window.then_some(0)
        );
        cover_window_len::<N>(len);
    }
}
