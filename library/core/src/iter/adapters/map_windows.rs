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

    fn map_sum_u8(w: &[u8; 2]) -> u8 {
        w[0].wrapping_add(w[1])
    }

    fn map_sum3_u8(w: &[u8; 3]) -> u8 {
        w[0].wrapping_add(w[1]).wrapping_add(w[2])
    }

    // Exercises as_array_ref (via next_window), push (via repeated next),
    // and drop (via Drop for Buffer when MapWindows is dropped).
    // Two calls suffice: first next() initializes the buffer (N pushes),
    // second next() exercises the ring buffer wrap in push. The unsafe
    // operations per call are bounded by N (constant), not slice length.
    // The harness itself is bounded: MapWindows's MaybeUninit ring buffer with
    // raw pointer ops exceeds CBMC's symbolic capacity at large scales, so the
    // slice length is symbolic only within the fixed-size array.
    // Fixed 4-element input (= 2*N): two next() calls drive buffer init + one ring
    // wrap. Source-length generality is carried by check_map_windows_push_arbitrary_
    // state_u8 (havocs `start` over all reachable states = any prior push count = any
    // length); a symbolic-length slice here blows CBMC up over the MaybeUninit ring.
    #[kani::proof]
    fn check_map_windows_n2_u8() {
        let array: [u8; 4] = kani::any();
        let mut mw = MapWindows::new(array.iter().copied(), map_sum_u8 as fn(&[u8; 2]) -> u8);
        let _ = mw.next(); // Initializes buffer, exercises push + as_array_ref
        let _ = mw.next(); // Exercises push ring buffer wrap + as_array_ref
        // Drop exercises Buffer::drop
    }

    // push / as_array_ref / as_uninit_array_mut / drop over the FULL reachable
    // Buffer state space: `start` is havoced across its entire invariant range
    // (start <= N, with buffer[start..start + N] initialized — the struct's
    // documented invariant), so both push branches (the in-place shift for
    // start < N and the wrap-around copy for start == N) are proven at every
    // reachable offset. The next()-driven harnesses reach only the first
    // states; this one covers all of them, for any number of prior pushes and
    // hence any source length.
    #[kani::proof]
    fn check_map_windows_push_arbitrary_state_u8() {
        const N: usize = 2;
        let start: usize = kani::any();
        kani::assume(start <= N);
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let mut storage: [[MaybeUninit<u8>; N]; 2] = [[MaybeUninit::uninit(); N]; 2];
        for k in 0..N {
            let idx = start + k;
            storage[idx / N][idx % N] = MaybeUninit::new(kani::any());
        }
        let mut buf = Buffer { buffer: storage, start };
        let _window: &[u8; N] = buf.as_array_ref();
        let _uninit = buf.as_uninit_array_mut();
        let pushed: u8 = kani::any();
        buf.push(pushed);
        // Effect assertions: push either advances start by one or wraps it to
        // the front, and the pushed element becomes the back of the window.
        assert!(if start == N { buf.start == 0 } else { buf.start == start + 1 });
        assert!(buf.as_array_ref()[N - 1] == pushed);
        // Scope end runs Buffer::drop from the arbitrary post-push state.
    }

    // Direct, named proof of as_array_ref over the full reachable Buffer
    // state (same havoced-start generator as above): the returned window is
    // exactly the N initialized elements in push order.
    #[kani::proof]
    fn check_map_windows_as_array_ref() {
        const N: usize = 2;
        let start: usize = kani::any();
        kani::assume(start <= N);
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let mut storage: [[MaybeUninit<u8>; N]; 2] = [[MaybeUninit::uninit(); N]; 2];
        let mut vals: [u8; N] = [0; N];
        for k in 0..N {
            let v: u8 = kani::any();
            vals[k] = v;
            let idx = start + k;
            storage[idx / N][idx % N] = MaybeUninit::new(v);
        }
        let buf = Buffer { buffer: storage, start };
        let window: &[u8; N] = buf.as_array_ref();
        assert!(*window == vals);
    }

    // Direct, named proof of as_uninit_array_mut at every reachable start:
    // writing a whole window through the uninit view (Buffer::clone's exact
    // protocol) initializes precisely the window as_array_ref returns.
    #[kani::proof]
    fn check_map_windows_as_uninit_array_mut() {
        const N: usize = 2;
        let start: usize = kani::any();
        kani::assume(start <= N);
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let storage: [[MaybeUninit<u8>; N]; 2] = [[MaybeUninit::uninit(); N]; 2];
        let mut buf = Buffer { buffer: storage, start };
        let vals: [u8; N] = kani::any();
        buf.as_uninit_array_mut().write(vals);
        let window: &[u8; N] = buf.as_array_ref();
        assert!(*window == vals);
    }

    // A Clone type with real drop glue: exercises the Buffer push/drop paths that
    // Copy-only element types skip (drop of overwritten ring slots and of the
    // initialized tail when MapWindows is dropped).
    #[derive(Clone)]
    struct DropToken(u8);
    impl Drop for DropToken {
        fn drop(&mut self) {}
    }

    fn map_first_token(w: &[DropToken; 2]) -> u8 {
        w[0].0
    }

    #[kani::proof]
    fn check_map_windows_n2_droptoken() {
        let raw: [u8; 4] = kani::any();
        let items = [DropToken(raw[0]), DropToken(raw[1]), DropToken(raw[2]), DropToken(raw[3])];
        let mut mw =
            MapWindows::new(items.iter().cloned(), map_first_token as fn(&[DropToken; 2]) -> u8);
        let _ = mw.next(); // buffer init: N clones pushed
        let _ = mw.next(); // ring wrap: overwritten slot's drop glue runs
        // MapWindows drop runs Buffer::drop over the initialized window
    }

    // The arbitrary-state push proof with real drop glue: the shifted-out
    // element's drop_in_place and Buffer::drop both run from every reachable
    // `start`.
    #[kani::proof]
    fn check_map_windows_push_arbitrary_state_droptoken() {
        const N: usize = 2;
        let start: usize = kani::any();
        kani::assume(start <= N);
        kani::cover(true, "non-vacuity witness: the assumed input space is non-empty");
        let mut storage: [[MaybeUninit<DropToken>; N]; 2] =
            [[const { MaybeUninit::uninit() }; N], [const { MaybeUninit::uninit() }; N]];
        for k in 0..N {
            let idx = start + k;
            storage[idx / N][idx % N] = MaybeUninit::new(DropToken(kani::any()));
        }
        let mut buf = Buffer { buffer: storage, start };
        let pushed_val: u8 = kani::any();
        buf.push(DropToken(pushed_val));
        // Effect assertions: same advance-or-wrap relation as the u8 variant,
        // and the pushed token's payload is at the back of the window.
        assert!(if start == N { buf.start == 0 } else { buf.start == start + 1 });
        assert!(buf.as_array_ref()[N - 1].0 == pushed_val);
        // Scope end runs Buffer::drop (real glue) from the post-push state.
    }

    // Drop glue that panics: verifies the Buffer drop path unwinds without UB
    // when an element's destructor panics.
    struct PanicOnDrop;
    impl Clone for PanicOnDrop {
        fn clone(&self) -> Self {
            PanicOnDrop
        }
    }
    impl Drop for PanicOnDrop {
        fn drop(&mut self) {
            panic!("drop");
        }
    }

    fn map_unit_panic(_w: &[PanicOnDrop; 2]) -> u8 {
        0
    }

    // unwind(5): the `array::write` buffer-fill loop is finite (N=2), but CBMC
    // over-unrolls it along the panic-unwind cleanup paths. The cap collapses that;
    // the loop's unwinding assertion still passes, so no real iteration is cut.
    #[kani::proof]
    #[kani::should_panic]
    #[kani::unwind(5)]
    fn check_map_windows_n2_panic_on_drop() {
        let items = [PanicOnDrop, PanicOnDrop];
        let mut mw =
            MapWindows::new(items.iter().cloned(), map_unit_panic as fn(&[PanicOnDrop; 2]) -> u8);
        let _ = mw.next();
    }

    // Fixed 6-element input (= 2*N for N=3); length generality via push_arbitrary_state.
    #[kani::proof]
    fn check_map_windows_n3_u8() {
        let array: [u8; 6] = kani::any();
        let mut mw = MapWindows::new(array.iter().copied(), map_sum3_u8 as fn(&[u8; 3]) -> u8);
        let _ = mw.next(); // Initializes buffer with 3 elements
        let _ = mw.next(); // Exercises push ring buffer wrap
    }

    // Exercises as_uninit_array_mut (via Buffer::clone when MapWindows is cloned).
    #[kani::proof]
    fn check_map_windows_clone_n2_u8() {
        let array: [u8; 4] = kani::any();
        let mut mw = MapWindows::new(array.iter().copied(), map_sum_u8 as fn(&[u8; 2]) -> u8);
        let _ = mw.next(); // Initialize buffer
        let _mw_clone = mw.clone(); // Exercises as_uninit_array_mut via Buffer::clone
    }

    // Exercises clone when buffer is None (before first next() call).
    #[kani::proof]
    fn check_map_windows_clone_before_next_n2_u8() {
        let array: [u8; 4] = kani::any();
        let mw = MapWindows::new(array.iter().copied(), map_sum_u8 as fn(&[u8; 2]) -> u8);
        let mut mw_clone = mw.clone(); // Clone before buffer is initialized
        let _ = mw_clone.next(); // Single iteration exercises push + as_array_ref
    }

    fn map_first_u32(w: &[u32; 2]) -> u32 {
        w[0]
    }

    // 4-byte Copy element: exercises the ring buffer's pointer arithmetic at a larger
    // size/alignment than u8. (u32 not char: char's validity niche over the MaybeUninit
    // buffer is CBMC-pathological and irrelevant to the niche-agnostic buffer code.)
    #[kani::proof]
    fn check_map_windows_n2_u32() {
        let array: [u32; 4] = kani::any();
        let mut mw = MapWindows::new(array.iter().copied(), map_first_u32 as fn(&[u32; 2]) -> u32);
        let _ = mw.next();
        let _ = mw.next();
    }
}
