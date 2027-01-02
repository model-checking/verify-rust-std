#![unstable(feature = "core_io_borrowed_buf", issue = "117693")]

use crate::fmt::{self, Debug, Formatter};
#[cfg(kani)]
use crate::kani;
use crate::mem::MaybeUninit;
use crate::ptr::NonNull;
use crate::slice;

/// A borrowed buffer of initially uninitialized elements, which is incrementally filled.
///
/// This type makes it safer to work with `MaybeUninit` buffers, such as to read into a buffer
/// without having to initialize it first. It tracks the region of elements that have been filled
/// and whether the unfilled region was initialized.
///
/// In summary, the contents of the buffer can be visualized as:
/// ```not_rust
/// [                capacity                ]
/// [ filled | unfilled (may be initialized) ]
/// ```
///
/// A `BorrowedBuf` is created around some existing elements (or capacity for elements) via a unique
/// reference (`&mut`). The `BorrowedBuf` can be configured (e.g., using `clear` or `set_init`), but
/// cannot be directly written. To write into the buffer, use `unfilled` to create a
/// `BorrowedCursor`. The cursor has write-only access to the unfilled portion of the buffer (you
/// can think of it as a write-only iterator).
///
/// The lifetime `'data` is a bound on the lifetime of the underlying elements.
///
/// The type is most commonly used to manage bytes, but can manage any type of elements.
pub struct BorrowedBuf<'data, T> {
    /// The buffer's underlying elements.
    buf: &'data mut [MaybeUninit<T>],
    /// The number of elements of `self.buf` that are known to be filled.
    filled: usize,
    /// Whether the entire unfilled part of `self.buf` has explicitly been initialized.
    init: bool,
}

impl<T> Debug for BorrowedBuf<'_, T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        BorrowedBufDebug { init: self.init, filled: self.filled, capacity: self.capacity() }.fmt(f)
    }
}

struct BorrowedBufDebug {
    init: bool,
    filled: usize,
    capacity: usize,
}

impl Debug for BorrowedBufDebug {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_struct("BorrowedBuf")
            .field("init", &self.init)
            .field("filled", &self.filled)
            .field("capacity", &self.capacity)
            .finish()
    }
}

/// Creates a new `BorrowedBuf` from a fully initialized slice.
impl<'data, T: Copy> From<&'data mut [T]> for BorrowedBuf<'data, T> {
    #[inline]
    fn from(slice: &'data mut [T]) -> BorrowedBuf<'data, T> {
        BorrowedBuf {
            // SAFETY: no initialized element is ever uninitialized as per `BorrowedBuf`'s invariant
            buf: unsafe { &mut *(slice as *mut [T] as *mut [MaybeUninit<T>]) },
            filled: 0,
            init: true,
        }
    }
}

/// Creates a new `BorrowedBuf` from an uninitialized buffer.
impl<'data, T: Copy> From<&'data mut [MaybeUninit<T>]> for BorrowedBuf<'data, T> {
    #[inline]
    fn from(buf: &'data mut [MaybeUninit<T>]) -> BorrowedBuf<'data, T> {
        BorrowedBuf { buf, filled: 0, init: false }
    }
}

/// Creates a new `BorrowedBuf` from a cursor.
///
/// Use `BorrowedCursor::with_unfilled_buf` instead for a safer alternative.
impl<'data, T: Copy> From<BorrowedCursor<'data, T>> for BorrowedBuf<'data, T> {
    #[inline]
    fn from(buf: BorrowedCursor<'data, T>) -> BorrowedBuf<'data, T> {
        let filled = buf.filled();
        let init = buf.is_buf_init();
        let len = buf.buf_len();
        BorrowedBuf {
            // SAFETY: no initialized element is ever uninitialized as per `BorrowedBuf`'s
            // invariant, and the cursor holds the unique access to those elements for `'data`
            buf: unsafe { slice::from_raw_parts_mut(buf.buf.as_ptr().add(filled), len - filled) },
            filled: 0,
            init,
        }
    }
}

impl<'data, T> BorrowedBuf<'data, T> {
    /// Returns the total capacity of the buffer.
    #[inline]
    pub fn capacity(&self) -> usize {
        self.buf.len()
    }

    /// Returns the length of the filled part of the buffer.
    #[inline]
    pub fn len(&self) -> usize {
        self.filled
    }

    /// Returns `true` if the buffer is initialized.
    #[unstable(feature = "borrowed_buf_init", issue = "160476")]
    #[inline]
    pub fn is_init(&self) -> bool {
        self.init
    }
}

impl<'data, T: Copy> BorrowedBuf<'data, T> {
    /// Returns a shared reference to the filled portion of the buffer.
    #[inline]
    pub fn filled(&self) -> &[T] {
        // SAFETY: We only slice the filled part of the buffer, which is always valid
        unsafe {
            let buf = self.buf.get_unchecked(..self.filled);
            buf.assume_init_ref()
        }
    }

    /// Returns a mutable reference to the filled portion of the buffer.
    #[inline]
    pub fn filled_mut(&mut self) -> &mut [T] {
        // SAFETY: We only slice the filled part of the buffer, which is always valid
        unsafe {
            let buf = self.buf.get_unchecked_mut(..self.filled);
            buf.assume_init_mut()
        }
    }

    /// Returns a shared reference to the filled portion of the buffer with its original lifetime.
    #[inline]
    pub fn into_filled(self) -> &'data [T] {
        // SAFETY: We only slice the filled part of the buffer, which is always valid
        unsafe {
            let buf = self.buf.get_unchecked(..self.filled);
            buf.assume_init_ref()
        }
    }

    /// Returns a mutable reference to the filled portion of the buffer with its original lifetime.
    #[inline]
    pub fn into_filled_mut(self) -> &'data mut [T] {
        // SAFETY: We only slice the filled part of the buffer, which is always valid
        unsafe {
            let buf = self.buf.get_unchecked_mut(..self.filled);
            buf.assume_init_mut()
        }
    }

    /// Returns a cursor over the unfilled part of the buffer.
    #[inline]
    pub fn unfilled<'this>(&'this mut self) -> BorrowedCursor<'this, T> {
        let borrowed_buf = NonNull::from_mut(self);
        BorrowedCursor { buf: NonNull::from_mut(self.buf).cast(), borrowed_buf }
    }

    /// Clears the buffer, resetting the filled region to empty.
    ///
    /// The contents of the buffer are not modified.
    #[inline]
    pub fn clear(&mut self) -> &mut Self {
        self.filled = 0;
        self
    }

    /// Asserts that the unfilled part of the buffer is initialized.
    ///
    /// # Safety
    ///
    /// All the elements of the buffer must be initialized.
    #[unstable(feature = "borrowed_buf_init", issue = "160476")]
    #[inline]
    #[cfg_attr(kani, kani::requires(self.filled <= self.buf.len()))]
    #[cfg_attr(kani, kani::modifies(&self.init))]
    #[cfg_attr(
        kani,
        kani::ensures(|result: &&mut Self|
            result.is_init()
                && result.len() == old(self.len())
                && result.capacity() == old(self.capacity())
                && crate::ptr::addr_eq(result.buf.as_ptr(), old(self.buf.as_ptr()))
                && crate::ptr::addr_eq((*result) as *const Self, old(self as *const Self))
        )
    )]
    pub unsafe fn set_init(&mut self) -> &mut Self {
        self.init = true;
        self
    }
}

/// A writeable view of the unfilled portion of a [`BorrowedBuf`].
///
/// The unfilled portion may be uninitialized; see [`BorrowedBuf`] for details.
///
/// Data can be written directly to the cursor by using [`append`](BorrowedCursor::append) or
/// indirectly by getting a slice of part or all of the cursor and writing into the slice. In the
/// indirect case, the caller must call [`advance`](BorrowedCursor::advance) after writing to inform
/// the cursor how many elements have been written.
///
/// Once elements are written to the cursor, they become part of the filled portion of the
/// underlying `BorrowedBuf` and can no longer be accessed or re-written by the cursor. In other
/// words, the cursor tracks the unfilled part of the underlying `BorrowedBuf`.
///
/// The lifetime `'a` is a bound on the lifetime of the underlying buffer (which means it is a bound
/// on the elements in that buffer by transitivity).
pub struct BorrowedCursor<'a, T> {
    /// The start of the elements of the buffer this cursor was created from.
    /// Safety invariant: this points to the start of the *whole* buffer of `*borrowed_buf` and is
    /// valid for reads and writes of `(*borrowed_buf).buf.len()` elements, so that
    /// `(*borrowed_buf).filled` indexes into it.
    buf: NonNull<MaybeUninit<T>>,
    /// The buffer this cursor was created from.
    /// Safety invariants:
    /// 1. `(*borrowed_buf).buf` is *never* accessed by the owner of the pointee while the `buf`
    ///    field above is alive, because there is a `&mut` of the pointee while the cursor is alive.
    /// 2. We promise to only access the `filled` and `init` fields and the metadata of the `buf`
    ///    field through the `borrowed_buf` pointer, never triggering any retag of `buf`'s pointer,
    ///    as the `buf` field above holds a reborrow of it and reaching the parent again would be a
    ///    foreign access for that reborrow. This includes not making a reference to the whole
    ///    pointee out of `borrowed_buf`, but only accessing those fields directly through pointer
    ///    manipulation.
    borrowed_buf: NonNull<BorrowedBuf<'a, T>>,
}

// SAFETY: A `BorrowedCursor<'a, T>` is a unique borrow of a `BorrowedBuf<'a, T>`, which is a
// `&'a mut [MaybeUninit<T>]` and two `Copy` fields. The `buf` raw pointer is used like
// `&mut [MaybeUninit<T>]` so `T: Send` -> `Send` and  is: `T: Sync` -> `Sync`, and the
// `borrowed_buf` only touches two `Copy` fields, without depending of `T`.
unsafe impl<T: Send> Send for BorrowedCursor<'_, T> {}
// SAFETY: See the `Send` impl above.
unsafe impl<T: Sync> Sync for BorrowedCursor<'_, T> {}

impl<T> Debug for BorrowedCursor<'_, T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let buf = BorrowedBufDebug {
            init: self.is_buf_init(),
            filled: self.filled(),
            capacity: self.buf_len(),
        };

        f.debug_struct("BorrowedCursor").field("buf", &buf).finish()
    }
}

// Helpers to access underlying buffer state.
impl<'a, T> BorrowedCursor<'a, T> {
    #[inline]
    fn buf_mut(&mut self) -> &mut [MaybeUninit<T>] {
        let len = self.buf_len();
        // SAFETY: `buf` points to `len` elements that this cursor borrows exclusively.
        unsafe { slice::from_raw_parts_mut(self.buf.as_ptr(), len) }
    }

    #[inline]
    fn buf_len(&self) -> usize {
        // SAFETY: We read just the metadata of `buf` and avoid retagging the reference.
        unsafe {
            let borrowed_buf = self.borrowed_buf.as_ptr();
            let buf_ptr: *const &'a mut [MaybeUninit<T>] = &raw const (*borrowed_buf).buf;
            // Same layout:
            // https://doc.rust-lang.org/reference/type-layout.html#r-layout.pointer.intro
            let buf_ptr: *const *const [MaybeUninit<T>] = buf_ptr.cast();
            let buf: *const [MaybeUninit<T>] = *buf_ptr;
            buf.len()
        }
    }

    #[inline]
    fn unfilled_slice(&mut self) -> &mut [MaybeUninit<T>] {
        let filled = self.filled();
        // SAFETY: always in bounds
        unsafe { self.buf_mut().get_unchecked_mut(filled..) }
    }

    #[inline]
    fn filled(&self) -> usize {
        // SAFETY: We access just `filled` and avoid foreign read on `buf`.
        unsafe { (*self.borrowed_buf.as_ptr()).filled }
    }

    #[inline]
    fn is_buf_init(&self) -> bool {
        // SAFETY: We access just `init` and avoid foreign read on `buf`.
        unsafe { (*self.borrowed_buf.as_ptr()).init }
    }

    /// # Safety
    ///
    /// In case of `true` all the elements of the cursor must be initialized.
    #[inline]
    #[cfg_attr(kani, kani::requires(verify::cursor_inv(self)))]
    #[cfg_attr(kani, kani::modifies(unsafe { &raw const (*self.borrowed_buf.as_ptr()).init }))]
    #[cfg_attr(
        kani,
        kani::ensures(|_|
            self.is_buf_init() == init
                && self.filled() == old(self.filled())
                && self.buf_len() == old(self.buf_len())
                && verify::cursor_inv(self)
        )
    )]
    unsafe fn set_buf_init(&mut self, init: bool) {
        // SAFETY: We access just `init` and avoid foreign read on `buf`.
        unsafe {
            (*self.borrowed_buf.as_ptr()).init = init;
        }
    }

    /// # Safety
    ///
    /// The next `n` elements of the cursor must be initialized.
    #[inline]
    #[cfg_attr(
        kani,
        kani::requires(verify::cursor_inv(self) && n <= self.buf_len() - self.filled())
    )]
    #[cfg_attr(kani, kani::modifies(unsafe { &raw const (*self.borrowed_buf.as_ptr()).filled }))]
    #[cfg_attr(
        kani,
        kani::ensures(|_|
            self.filled() == old(self.filled()) + n
                && self.buf_len() == old(self.buf_len())
                && self.is_buf_init() == old(self.is_buf_init())
                && verify::cursor_inv(self)
        )
    )]
    unsafe fn add_filled(&mut self, n: usize) {
        // SAFETY: We access just `filled` and avoid foreign read on `buf`.
        unsafe {
            (*self.borrowed_buf.as_ptr()).filled += n;
        }
    }
}

impl<'a, T: Copy> BorrowedCursor<'a, T> {
    /// Reborrows this cursor by cloning it with a smaller lifetime.
    ///
    /// Since a cursor maintains unique access to its underlying buffer, the borrowed cursor is
    /// not accessible while the new cursor exists.
    #[inline]
    pub fn reborrow<'this>(&'this mut self) -> BorrowedCursor<'this, T> {
        BorrowedCursor { buf: self.buf, borrowed_buf: self.borrowed_buf }
    }

    /// Returns the available space in the cursor.
    #[inline]
    pub fn capacity(&self) -> usize {
        self.buf_len() - self.filled()
    }

    /// Returns the number of elements written to the `BorrowedBuf` this cursor was created from.
    ///
    /// In particular, the count returned is shared by all reborrows of the cursor.
    #[inline]
    pub fn written(&self) -> usize {
        self.filled()
    }

    /// Returns `true` if the buffer is initialized.
    #[unstable(feature = "borrowed_buf_init", issue = "160476")]
    #[inline]
    pub fn is_init(&self) -> bool {
        self.is_buf_init()
    }

    /// Set the buffer as fully initialized.
    ///
    /// # Safety
    ///
    /// All the elements of the cursor must be initialized.
    #[unstable(feature = "borrowed_buf_init", issue = "160476")]
    #[inline]
    #[cfg_attr(kani, kani::requires(verify::cursor_inv(self)))]
    #[cfg_attr(kani, kani::modifies(unsafe { &raw const (*self.borrowed_buf.as_ptr()).init }))]
    #[cfg_attr(
        kani,
        kani::ensures(|_|
            self.is_init()
                && self.written() == old(self.written())
                && self.capacity() == old(self.capacity())
                && verify::cursor_inv(self)
        )
    )]
    pub unsafe fn set_init(&mut self) {
        // SAFETY: the caller guarantees that all the elements of the cursor are initialized.
        unsafe { self.set_buf_init(true) }
    }

    /// Returns a mutable reference to the whole cursor.
    ///
    /// # Safety
    ///
    /// The caller must not uninitialize any elements of the cursor if it is initialized.
    #[inline]
    #[cfg_attr(kani, kani::requires(verify::cursor_inv(self)))]
    #[cfg_attr(
        kani,
        kani::ensures(|result: &&mut [MaybeUninit<T>]|
            result.len() == old(self.capacity())
                && crate::ptr::addr_eq(
                    result.as_ptr(),
                    old(self.buf.as_ptr().wrapping_add(self.filled())),
                )
        )
    )]
    pub unsafe fn as_mut(&mut self) -> &mut [MaybeUninit<T>] {
        self.unfilled_slice()
    }

    /// Advances the cursor by asserting that `n` elements have been filled.
    ///
    /// After advancing, the `n` elements are no longer accessible via the cursor and can only be
    /// accessed via the underlying buffer. I.e., the buffer's filled portion grows by `n` elements
    /// and its unfilled portion (and the capacity of this cursor) shrinks by `n` elements.
    ///
    /// If less than `n` elements initialized (by the cursor's point of view), `set_init` should be
    /// called first.
    ///
    /// # Panics
    ///
    /// Panics if there are less than `n` elements initialized.
    #[unstable(feature = "borrowed_buf_init", issue = "160476")]
    #[inline]
    pub fn advance_checked(&mut self, n: usize) -> &mut Self {
        // The subtraction cannot underflow by invariant of this type.
        let init_unfilled = if self.is_buf_init() { self.buf_len() - self.filled() } else { 0 };
        assert!(n <= init_unfilled);

        // SAFETY: the next `n` elements are initialized, as asserted above.
        unsafe { self.advance(n) };
        self
    }

    /// Advances the cursor by asserting that `n` elements have been filled.
    ///
    /// After advancing, the `n` elements are no longer accessible via the cursor and can only be
    /// accessed via the underlying buffer. I.e., the buffer's filled portion grows by `n` elements
    /// and its unfilled portion (and the capacity of this cursor) shrinks by `n` elements.
    ///
    /// # Safety
    ///
    /// The caller must ensure that the first `n` elements of the cursor have been initialized.
    #[inline]
    #[cfg_attr(kani, kani::requires(verify::cursor_inv(self) && n <= self.capacity()))]
    #[cfg_attr(kani, kani::modifies(unsafe { &raw const (*self.borrowed_buf.as_ptr()).filled }))]
    #[cfg_attr(
        kani,
        kani::ensures(|result: &&mut Self|
            result.written() == old(self.written()) + n
                && result.capacity() == old(self.capacity()) - n
                && result.is_init() == old(self.is_init())
                && verify::cursor_inv(result)
                && crate::ptr::addr_eq((*result) as *const Self, old(self as *const Self))
        )
    )]
    pub unsafe fn advance(&mut self, n: usize) -> &mut Self {
        // SAFETY: the caller guarantees that the first `n` elements of the cursor are initialized.
        unsafe { self.add_filled(n) };
        self
    }

    /// Append elements to the cursor, advancing position within its buffer.
    ///
    /// # Panics
    ///
    /// Panics if `self.capacity()` is less than `buf.len()`.
    #[inline]
    pub fn append(&mut self, buf: &[T]) {
        assert!(self.capacity() >= buf.len());

        // SAFETY: we do not de-initialize any of the elements of the slice
        unsafe {
            self.as_mut()[..buf.len()].write_copy_of_slice(buf);
        }

        // SAFETY: these elements have just been initialized.
        unsafe { self.advance(buf.len()) };
    }

    /// Runs the given closure with a `BorrowedBuf` containing the unfilled part
    /// of the cursor.
    ///
    /// This enables inspecting what was written to the cursor.
    ///
    /// # Panics
    ///
    /// Panics if the `BorrowedBuf` given to the closure is replaced by another
    /// one.
    pub fn with_unfilled_buf<R>(&mut self, f: impl FnOnce(&mut BorrowedBuf<'_, T>) -> R) -> R {
        let mut buf = BorrowedBuf::from(self.reborrow());
        let prev_ptr = buf.buf as *const _;
        let res = f(&mut buf);

        // Check that the caller didn't replace the `BorrowedBuf`.
        // This is necessary for the safety of the code below: if the check wasn't
        // there, one could mark some elements as initialized even though they aren't.
        assert!(core::ptr::eq(prev_ptr, buf.buf));

        let filled = buf.filled;
        let init = buf.init;

        // Update `init` and `filled` fields with what was written to the buffer.
        // `self.buf.filled` was the starting length of the `BorrowedBuf`.
        //
        // SAFETY: These elements were initialized/filled in the `BorrowedBuf`, and therefore they
        // are initialized/filled in the cursor too, because the buffer wasn't replaced.
        unsafe {
            self.set_buf_init(init);
            self.advance(filled);
        }

        res
    }
}

impl<'a, T: Default + Copy> BorrowedCursor<'a, T> {
    /// Initializes all elements in the cursor with their default value and
    /// returns them.
    #[unstable(feature = "borrowed_buf_init", issue = "160476")]
    #[inline]
    pub fn ensure_init(&mut self) -> &mut [T] {
        if !self.is_buf_init() {
            self.unfilled_slice().write_default();
            // SAFETY: buf is now initialized.
            unsafe { self.set_buf_init(true) };
        }

        // SAFETY: these elements have just been initialized if they weren't before
        unsafe { self.unfilled_slice().assume_init_mut() }
    }
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    use super::*;
    use crate::mem::{align_of, size_of};
    use crate::num::NonZero;

    /// CBMC with `--object-bits 12` reserves 12 bits for object ID and 1 sign bit
    /// for offsets, bounding each live allocation to `2^51 - 1` bytes.
    /// Zero-sized types (`size_of::<T>() == 0`) bypass allocation and cover full `0..=usize::MAX`.
    const MAX_CBMC_BYTES: usize = (1usize << 51) - 1;

    unsafe extern "C" {
        fn posix_memalign(
            memptr: *mut *mut crate::ffi::c_void,
            alignment: usize,
            size: usize,
        ) -> crate::ffi::c_int;
        fn free(ptr: *mut crate::ffi::c_void);
    }

    #[derive(Copy, Clone, Default, PartialEq, Eq)]
    #[repr(align(16))]
    struct Align16(u8);

    #[derive(Copy, Clone, PartialEq, Eq)]
    struct Large([u8; 2048]);
    impl Default for Large {
        fn default() -> Self {
            Self([0; 2048])
        }
    }

    struct NonCopyDrop(u8);
    impl Drop for NonCopyDrop {
        fn drop(&mut self) {}
    }

    trait VerifyShape: Sized {
        fn valid_fill_byte() -> u8;
        fn cover_same_len_replace(cond: bool) {
            kani::cover(cond, "same-len replacement");
        }
        fn cover_zst(_cond: bool) {}
    }
    impl VerifyShape for () {
        fn valid_fill_byte() -> u8 {
            0
        }
        fn cover_same_len_replace(_cond: bool) {}
        fn cover_zst(cond: bool) {
            kani::cover(cond, "zst > isize::MAX");
        }
    }
    impl VerifyShape for u8 {
        fn valid_fill_byte() -> u8 {
            kani::any()
        }
    }
    impl VerifyShape for [u8; 3] {
        fn valid_fill_byte() -> u8 {
            kani::any()
        }
    }
    impl VerifyShape for u64 {
        fn valid_fill_byte() -> u8 {
            kani::any()
        }
    }
    impl VerifyShape for NonZero<u8> {
        fn valid_fill_byte() -> u8 {
            kani::any_where(|b: &u8| *b != 0)
        }
    }
    impl VerifyShape for Align16 {
        fn valid_fill_byte() -> u8 {
            kani::any()
        }
    }
    impl VerifyShape for Large {
        fn valid_fill_byte() -> u8 {
            kani::any()
        }
    }
    impl VerifyShape for NonCopyDrop {
        fn valid_fill_byte() -> u8 {
            kani::any()
        }
    }

    trait VerifyEq: VerifyShape {
        fn write_distinct_sample(
            ptr: *mut MaybeUninit<Self>,
            idx: usize,
            byte_idx: usize,
            avoid1: u8,
            avoid2: u8,
        ) -> u8;
        fn assert_sample_byte(elem: &Self, byte_idx: usize, expected: u8);
        fn sample_byte_idx() -> usize {
            0
        }
        fn make_distinct_byte(avoid1: u8, avoid2: u8) -> u8 {
            kani::any_where(|b: &u8| *b != avoid1 && *b != avoid2)
        }
    }
    impl VerifyEq for () {
        fn write_distinct_sample(
            _ptr: *mut MaybeUninit<Self>,
            _idx: usize,
            _byte_idx: usize,
            _avoid1: u8,
            _avoid2: u8,
        ) -> u8 {
            0
        }
        fn assert_sample_byte(_elem: &Self, _byte_idx: usize, _expected: u8) {}
    }
    impl VerifyEq for u8 {
        fn write_distinct_sample(
            ptr: *mut MaybeUninit<Self>,
            idx: usize,
            _byte_idx: usize,
            avoid1: u8,
            avoid2: u8,
        ) -> u8 {
            let b = Self::make_distinct_byte(avoid1, avoid2);
            unsafe { ptr.add(idx).write_bytes(b, 1) };
            b
        }
        fn assert_sample_byte(elem: &Self, _byte_idx: usize, expected: u8) {
            assert_eq!(*elem, expected);
        }
    }
    impl VerifyEq for [u8; 3] {
        fn write_distinct_sample(
            ptr: *mut MaybeUninit<Self>,
            idx: usize,
            _byte_idx: usize,
            avoid1: u8,
            avoid2: u8,
        ) -> u8 {
            let b = Self::make_distinct_byte(avoid1, avoid2);
            unsafe { ptr.add(idx).write_bytes(b, 1) };
            b
        }
        fn assert_sample_byte(elem: &Self, _byte_idx: usize, expected: u8) {
            assert_eq!(*elem, [expected; 3]);
        }
    }
    impl VerifyEq for u64 {
        fn write_distinct_sample(
            ptr: *mut MaybeUninit<Self>,
            idx: usize,
            _byte_idx: usize,
            avoid1: u8,
            avoid2: u8,
        ) -> u8 {
            let b = Self::make_distinct_byte(avoid1, avoid2);
            unsafe { ptr.add(idx).write_bytes(b, 1) };
            b
        }
        fn assert_sample_byte(elem: &Self, _byte_idx: usize, expected: u8) {
            assert_eq!(*elem, u64::from_ne_bytes([expected; 8]));
        }
    }
    impl VerifyEq for NonZero<u8> {
        fn make_distinct_byte(avoid1: u8, avoid2: u8) -> u8 {
            kani::any_where(|b: &u8| *b != 0 && *b != avoid1 && *b != avoid2)
        }
        fn write_distinct_sample(
            ptr: *mut MaybeUninit<Self>,
            idx: usize,
            _byte_idx: usize,
            avoid1: u8,
            avoid2: u8,
        ) -> u8 {
            let b = Self::make_distinct_byte(avoid1, avoid2);
            unsafe { ptr.add(idx).write_bytes(b, 1) };
            b
        }
        fn assert_sample_byte(elem: &Self, _byte_idx: usize, expected: u8) {
            assert_eq!(elem.get(), expected);
        }
    }
    impl VerifyEq for Align16 {
        fn write_distinct_sample(
            ptr: *mut MaybeUninit<Self>,
            idx: usize,
            _byte_idx: usize,
            avoid1: u8,
            avoid2: u8,
        ) -> u8 {
            let b = Self::make_distinct_byte(avoid1, avoid2);
            unsafe { ptr.add(idx).write_bytes(b, 1) };
            b
        }
        fn assert_sample_byte(elem: &Self, _byte_idx: usize, expected: u8) {
            assert_eq!(elem.0, expected);
        }
    }
    impl VerifyEq for Large {
        fn sample_byte_idx() -> usize {
            kani::any_where(|i: &usize| *i < 2048)
        }
        fn write_distinct_sample(
            ptr: *mut MaybeUninit<Self>,
            idx: usize,
            byte_idx: usize,
            avoid1: u8,
            avoid2: u8,
        ) -> u8 {
            let b = Self::make_distinct_byte(avoid1, avoid2);
            // Write a single distinct byte at symbolic `byte_idx < 2048` instead of
            // layering extra 2048-byte memsets on top of `write_bytes` + `memcpy`.
            unsafe { ptr.cast::<u8>().add(idx * 2048 + byte_idx).write(b) };
            b
        }
        fn assert_sample_byte(elem: &Self, byte_idx: usize, expected: u8) {
            assert_eq!(elem.0[byte_idx], expected);
        }
    }

    pub(super) fn buf_inv<T>(b: &BorrowedBuf<'_, T>) -> bool {
        b.filled <= b.buf.len()
            && crate::ub_checks::is_valid_allocation_size(size_of::<T>(), b.buf.len())
            && b.buf.as_ptr().is_aligned()
    }

    /// Reads parent `buf` pointer/length metadata and `filled` via raw pointer
    /// projections without forming a reference to `(*borrowed_buf).buf`.
    pub(super) fn cursor_inv<T>(c: &BorrowedCursor<'_, T>) -> bool {
        unsafe {
            let bb: *const BorrowedBuf<'_, T> = c.borrowed_buf.as_ptr();
            let buf_field: *const *const [MaybeUninit<T>] = (&raw const (*bb).buf).cast();
            let raw_slice: *const [MaybeUninit<T>] = *buf_field;
            let filled: usize = (*bb).filled;
            let len: usize = raw_slice.len();
            let start: *const MaybeUninit<T> = raw_slice.cast();
            crate::ptr::addr_eq(c.buf.as_ptr(), start)
                && filled <= len
                && crate::ub_checks::is_valid_allocation_size(size_of::<T>(), len)
                && c.buf.as_ptr().is_aligned()
        }
    }

    struct RawBuf<T> {
        ptr: *mut MaybeUninit<T>,
        cap: usize,
        raw_alloc: Option<*mut crate::ffi::c_void>,
    }

    impl<T> Drop for RawBuf<T> {
        fn drop(&mut self) {
            if let Some(p) = self.raw_alloc.take() {
                unsafe { free(p) };
            }
        }
    }

    fn alloc_buf_with_max<T: VerifyShape>(max_cap: usize, init_all: bool) -> RawBuf<T> {
        if size_of::<T>() == 0 {
            let cap: usize = kani::any_where(|c: &usize| *c <= max_cap);
            RawBuf { ptr: NonNull::dangling().as_ptr(), cap, raw_alloc: None }
        } else {
            let cbmc_max = MAX_CBMC_BYTES / size_of::<T>();
            let bound = if max_cap < cbmc_max { max_cap } else { cbmc_max };
            let cap: usize = kani::any_where(|c: &usize| *c <= bound);
            if cap == 0 {
                RawBuf { ptr: NonNull::dangling().as_ptr(), cap: 0, raw_alloc: None }
            } else {
                let bytes = cap * size_of::<T>();
                let align = align_of::<T>().max(size_of::<*mut ()>());
                let mut raw: *mut crate::ffi::c_void = crate::ptr::null_mut();
                let rc = unsafe { posix_memalign(&mut raw, align, bytes) };
                kani::assume(rc == 0 && !raw.is_null());
                let ptr = raw.cast::<MaybeUninit<T>>();
                assert!(ptr.is_aligned());
                if init_all {
                    let b = T::valid_fill_byte();
                    unsafe { ptr.write_bytes(b, cap) };
                }
                RawBuf { ptr, cap, raw_alloc: Some(raw) }
            }
        }
    }

    fn alloc_any_buf<T: VerifyShape>(init_all: bool) -> RawBuf<T> {
        alloc_buf_with_max::<T>(usize::MAX, init_all)
    }

    fn init_range<T: VerifyShape>(ptr: *mut MaybeUninit<T>, start: usize, count: usize) {
        if size_of::<T>() > 0 && count > 0 {
            let b = T::valid_fill_byte();
            unsafe { ptr.add(start).write_bytes(b, count) };
        }
    }

    /// Initializes `[..filled]` always, and `[filled..cap]` when `init` is true,
    /// honoring the `#733` precondition discipline before calling unsafe methods.
    fn init_per_state<T: VerifyShape>(
        ptr: *mut MaybeUninit<T>,
        cap: usize,
        filled: usize,
        init: bool,
    ) {
        if init {
            init_range::<T>(ptr, 0, cap);
        } else {
            init_range::<T>(ptr, 0, filled);
        }
    }

    fn stub_write_default_bytes<T: Default + VerifyShape>(buf: &mut [MaybeUninit<T>]) -> &mut [T] {
        if size_of::<T>() > 0 && !buf.is_empty() {
            let b = T::valid_fill_byte();
            unsafe { buf.as_mut_ptr().write_bytes(b, buf.len()) };
        }
        unsafe { buf.assume_init_mut() }
    }

    struct Sink;
    impl fmt::Write for Sink {
        fn write_str(&mut self, _s: &str) -> fmt::Result {
            Ok(())
        }
    }

    // ---------------------------------------------------------------------
    // Generic harness bodies (instantiated over the 8 spec shapes per bound)
    // ---------------------------------------------------------------------

    fn body_buf_accessors<T: VerifyShape>() {
        let rb = alloc_any_buf::<T>(false);
        let filled: usize = kani::any_where(|f| *f <= rb.cap);
        let init: bool = kani::any();
        init_per_state::<T>(rb.ptr, rb.cap, filled, init);
        let slice = unsafe { slice::from_raw_parts_mut(rb.ptr, rb.cap) };
        let bb = BorrowedBuf { buf: slice, filled, init };
        assert!(buf_inv(&bb));
        assert_eq!(bb.capacity(), rb.cap);
        assert_eq!(bb.len(), filled);
        assert_eq!(bb.is_init(), init);
        kani::cover(rb.cap == 0 && !init, "empty uninit");
        kani::cover(rb.cap > 0 && filled == rb.cap && init, "full init");
        kani::cover(rb.cap > 1 && filled > 0 && filled < rb.cap, "partial");
        T::cover_zst(rb.cap > isize::MAX as usize);
    }

    fn body_cursor_helpers<T: VerifyShape>() {
        let rb = alloc_any_buf::<T>(false);
        let filled: usize = kani::any_where(|f| *f <= rb.cap);
        let init: bool = kani::any();
        init_per_state::<T>(rb.ptr, rb.cap, filled, init);
        let orig_ptr = rb.ptr;
        let slice = unsafe { slice::from_raw_parts_mut(rb.ptr, rb.cap) };
        let mut bb = BorrowedBuf { buf: slice, filled, init };
        let mut c = BorrowedCursor {
            buf: NonNull::from_mut(bb.buf).cast(),
            borrowed_buf: NonNull::from_mut(&mut bb),
        };
        assert!(cursor_inv(&c));
        assert_eq!(c.buf_len(), rb.cap);
        assert_eq!(c.filled(), filled);
        assert_eq!(c.is_buf_init(), init);
        {
            let bm = c.buf_mut();
            assert_eq!(bm.len(), rb.cap);
            assert!(crate::ptr::addr_eq(bm.as_ptr(), orig_ptr));
        }
        {
            let un = c.unfilled_slice();
            assert_eq!(un.len(), rb.cap - filled);
            assert!(crate::ptr::addr_eq(un.as_ptr(), orig_ptr.wrapping_add(filled)));
        }
        assert!(cursor_inv(&c));
        kani::cover(rb.cap == 0, "empty");
        kani::cover(rb.cap > 0 && filled == 0 && !init, "nonempty unfilled uninit");
        kani::cover(rb.cap > 0 && filled == rb.cap && init, "full init");
    }

    fn body_contract_set_buf_init<T: VerifyShape>() {
        let rb = alloc_any_buf::<T>(false);
        let filled: usize = kani::any_where(|f| *f <= rb.cap);
        let init: bool = kani::any();
        let arg: bool = kani::any();
        if arg || init {
            init_range::<T>(rb.ptr, 0, rb.cap);
        } else {
            init_range::<T>(rb.ptr, 0, filled);
        }
        let slice = unsafe { slice::from_raw_parts_mut(rb.ptr, rb.cap) };
        let mut bb = BorrowedBuf { buf: slice, filled, init };
        let mut c = BorrowedCursor {
            buf: NonNull::from_mut(bb.buf).cast(),
            borrowed_buf: NonNull::from_mut(&mut bb),
        };
        unsafe { c.set_buf_init(arg) };
        kani::cover(arg && !init, "false -> true");
        kani::cover(!arg && init, "true -> false");
        kani::cover(rb.cap == 0, "empty");
    }

    fn body_contract_add_filled<T: VerifyShape>() {
        let rb = alloc_any_buf::<T>(false);
        let filled: usize = kani::any_where(|f| *f <= rb.cap);
        let init: bool = kani::any();
        let n: usize = kani::any_where(|n| *n <= rb.cap - filled);
        if init {
            init_range::<T>(rb.ptr, 0, rb.cap);
        } else {
            init_range::<T>(rb.ptr, 0, filled + n);
        }
        let slice = unsafe { slice::from_raw_parts_mut(rb.ptr, rb.cap) };
        let mut bb = BorrowedBuf { buf: slice, filled, init };
        let mut c = BorrowedCursor {
            buf: NonNull::from_mut(bb.buf).cast(),
            borrowed_buf: NonNull::from_mut(&mut bb),
        };
        unsafe { c.add_filled(n) };
        kani::cover(n == 0, "n == 0");
        kani::cover(rb.cap > 0 && n == rb.cap - filled, "fill to cap");
        T::cover_zst(filled > isize::MAX as usize && n > 0);
    }

    fn body_debug_fmt<T: VerifyShape>() {
        let rb = alloc_any_buf::<T>(false);
        let filled: usize = kani::any_where(|f| *f <= rb.cap);
        let init: bool = kani::any();
        let slice = unsafe { slice::from_raw_parts_mut(rb.ptr, rb.cap) };
        let mut bb = BorrowedBuf { buf: slice, filled, init };
        let mut sink = Sink;
        assert!(fmt::write(&mut sink, format_args!("{bb:?}")).is_ok());
        let dbg = BorrowedBufDebug { init, filled, capacity: rb.cap };
        assert!(fmt::write(&mut sink, format_args!("{dbg:?}")).is_ok());
        let c = BorrowedCursor {
            buf: NonNull::from_mut(bb.buf).cast(),
            borrowed_buf: NonNull::from_mut(&mut bb),
        };
        assert!(fmt::write(&mut sink, format_args!("{c:?}")).is_ok());
        kani::cover(rb.cap == 0 && !init, "debug empty uninit");
        kani::cover(rb.cap > 0 && filled > 0 && init, "debug nonempty init");
    }

    fn body_constructors<T: Copy + VerifyShape>() {
        // 1. From<&mut [T]>
        {
            let rb = alloc_any_buf::<T>(true);
            let orig_ptr = rb.ptr;
            let s = unsafe { slice::from_raw_parts_mut(rb.ptr.cast::<T>(), rb.cap) };
            let bb: BorrowedBuf<'_, T> = BorrowedBuf::from(s);
            assert!(buf_inv(&bb));
            assert_eq!(bb.capacity(), rb.cap);
            assert_eq!(bb.len(), 0);
            assert!(bb.is_init());
            assert!(crate::ptr::addr_eq(bb.buf.as_ptr(), orig_ptr));
            kani::cover(rb.cap == 0, "from_init empty");
            kani::cover(rb.cap > 0, "from_init nonempty");
            T::cover_zst(rb.cap > isize::MAX as usize);
        }
        // 2. From<&mut [MaybeUninit<T>]>
        {
            let rb = alloc_any_buf::<T>(false);
            let orig_ptr = rb.ptr;
            let s = unsafe { slice::from_raw_parts_mut(rb.ptr, rb.cap) };
            let bb: BorrowedBuf<'_, T> = BorrowedBuf::from(s);
            assert!(buf_inv(&bb));
            assert_eq!(bb.capacity(), rb.cap);
            assert_eq!(bb.len(), 0);
            assert!(!bb.is_init());
            assert!(crate::ptr::addr_eq(bb.buf.as_ptr(), orig_ptr));
            kani::cover(rb.cap == 0, "from_uninit empty");
            kani::cover(rb.cap > 0, "from_uninit nonempty");
        }
        // 3. unfilled -> reborrow -> From<BorrowedCursor>
        {
            let rb = alloc_any_buf::<T>(false);
            let filled: usize = kani::any_where(|f| *f <= rb.cap);
            let init: bool = kani::any();
            init_per_state::<T>(rb.ptr, rb.cap, filled, init);
            let orig_ptr = rb.ptr;
            let slice = unsafe { slice::from_raw_parts_mut(rb.ptr, rb.cap) };
            let mut bb = BorrowedBuf { buf: slice, filled, init };
            let bb_ptr = &raw const bb;
            let mut c = bb.unfilled();
            assert!(cursor_inv(&c));
            assert!(crate::ptr::addr_eq(c.buf.as_ptr(), orig_ptr));
            assert!(crate::ptr::addr_eq(c.borrowed_buf.as_ptr(), bb_ptr));
            assert_eq!(c.capacity(), rb.cap - filled);
            assert_eq!(c.written(), filled);
            assert_eq!(c.is_init(), init);
            let c_buf_ptr = c.buf.as_ptr();
            let c_bb_ptr = c.borrowed_buf.as_ptr();
            let c2 = c.reborrow();
            assert!(cursor_inv(&c2));
            assert!(crate::ptr::addr_eq(c2.buf.as_ptr(), c_buf_ptr));
            assert!(crate::ptr::addr_eq(c2.borrowed_buf.as_ptr(), c_bb_ptr));
            assert_eq!(c2.capacity(), rb.cap - filled);
            assert_eq!(c2.written(), filled);
            assert_eq!(c2.is_init(), init);
            let sub: BorrowedBuf<'_, T> = BorrowedBuf::from(c2);
            assert!(buf_inv(&sub));
            assert_eq!(sub.capacity(), rb.cap - filled);
            assert_eq!(sub.len(), 0);
            assert_eq!(sub.is_init(), init);
            assert!(crate::ptr::addr_eq(sub.buf.as_ptr(), orig_ptr.wrapping_add(filled)));
            kani::cover(rb.cap > 0 && filled > 0 && filled < rb.cap && init, "cursor partial init");
            kani::cover(rb.cap > 0 && filled == rb.cap && !init, "cursor full uninit");
            T::cover_zst(filled > isize::MAX as usize);
        }
    }

    fn body_filled_and_clear<T: Copy + VerifyShape>() {
        let rb = alloc_any_buf::<T>(false);
        let filled: usize = kani::any_where(|f| *f <= rb.cap);
        let init: bool = kani::any();
        init_per_state::<T>(rb.ptr, rb.cap, filled, init);
        let orig_ptr = rb.ptr;
        let slice = unsafe { slice::from_raw_parts_mut(rb.ptr, rb.cap) };
        let mut bb = BorrowedBuf { buf: slice, filled, init };
        {
            let f = bb.filled();
            assert_eq!(f.len(), filled);
            assert!(crate::ptr::addr_eq(f.as_ptr(), orig_ptr));
        }
        {
            let fm = bb.filled_mut();
            assert_eq!(fm.len(), filled);
            assert!(crate::ptr::addr_eq(fm.as_ptr(), orig_ptr));
        }
        assert!(buf_inv(&bb));
        let mode: bool = kani::any();
        if mode {
            let fi = bb.into_filled();
            assert_eq!(fi.len(), filled);
            assert!(crate::ptr::addr_eq(fi.as_ptr(), orig_ptr));
        } else {
            let mut bb2 = bb;
            let bb2_ptr = &raw const bb2;
            let cleared = bb2.clear();
            assert!(crate::ptr::addr_eq(cleared, bb2_ptr));
            assert_eq!(cleared.len(), 0);
            assert_eq!(cleared.capacity(), rb.cap);
            assert_eq!(cleared.is_init(), init);
            assert!(crate::ptr::addr_eq(cleared.buf.as_ptr(), orig_ptr));
            assert!(buf_inv(cleared));
        }
        let rb2 = alloc_any_buf::<T>(false);
        let filled2: usize = kani::any_where(|f| *f <= rb2.cap);
        let init2: bool = kani::any();
        init_per_state::<T>(rb2.ptr, rb2.cap, filled2, init2);
        let orig_ptr2 = rb2.ptr;
        let slice2 = unsafe { slice::from_raw_parts_mut(rb2.ptr, rb2.cap) };
        let bb3 = BorrowedBuf { buf: slice2, filled: filled2, init: init2 };
        let fim = bb3.into_filled_mut();
        assert_eq!(fim.len(), filled2);
        assert!(crate::ptr::addr_eq(fim.as_ptr(), orig_ptr2));
        kani::cover(mode && filled > 0 && !init, "into_filled nonempty uninit");
        kani::cover(!mode && filled > 0 && init, "clear nonempty init");
        kani::cover(filled == 0, "filled == 0");
    }

    fn body_cursor_accessors<T: Copy + VerifyShape>() {
        let rb = alloc_any_buf::<T>(false);
        let filled: usize = kani::any_where(|f| *f <= rb.cap);
        let init: bool = kani::any();
        init_per_state::<T>(rb.ptr, rb.cap, filled, init);
        let slice = unsafe { slice::from_raw_parts_mut(rb.ptr, rb.cap) };
        let mut bb = BorrowedBuf { buf: slice, filled, init };
        let c = bb.unfilled();
        assert!(cursor_inv(&c));
        assert_eq!(c.capacity(), rb.cap - filled);
        assert_eq!(c.written(), filled);
        assert_eq!(c.capacity() + c.written(), rb.cap);
        assert_eq!(c.is_init(), init);
        kani::cover(rb.cap == 0, "empty");
        kani::cover(rb.cap > 0 && filled > 0 && filled < rb.cap, "partial");
        T::cover_zst(rb.cap > isize::MAX as usize);
    }

    fn body_contract_buf_set_init<T: Copy + VerifyShape>() {
        let rb = alloc_any_buf::<T>(true);
        let filled: usize = kani::any_where(|f| *f <= rb.cap);
        let init: bool = kani::any();
        let slice = unsafe { slice::from_raw_parts_mut(rb.ptr, rb.cap) };
        let mut bb = BorrowedBuf { buf: slice, filled, init };
        unsafe { bb.set_init() };
        kani::cover(!init && rb.cap > 0, "false -> true nonempty");
        kani::cover(init && rb.cap == 0, "true empty");
    }

    fn body_contract_cursor_set_init<T: Copy + VerifyShape>() {
        let rb = alloc_any_buf::<T>(true);
        let filled: usize = kani::any_where(|f| *f <= rb.cap);
        let init: bool = kani::any();
        let slice = unsafe { slice::from_raw_parts_mut(rb.ptr, rb.cap) };
        let mut bb = BorrowedBuf { buf: slice, filled, init };
        let mut c = bb.unfilled();
        unsafe { c.set_init() };
        kani::cover(!init && rb.cap > 0, "false -> true nonempty");
        kani::cover(init && rb.cap == 0, "true empty");
    }

    fn body_contract_cursor_as_mut<T: Copy + VerifyShape>() {
        let rb = alloc_any_buf::<T>(false);
        let filled: usize = kani::any_where(|f| *f <= rb.cap);
        let init: bool = kani::any();
        init_per_state::<T>(rb.ptr, rb.cap, filled, init);
        let slice = unsafe { slice::from_raw_parts_mut(rb.ptr, rb.cap) };
        let mut bb = BorrowedBuf { buf: slice, filled, init };
        let mut c = bb.unfilled();
        {
            let _out = unsafe { c.as_mut() };
        }
        assert!(cursor_inv(&c));
        assert_eq!(c.written(), filled);
        assert_eq!(c.capacity(), rb.cap - filled);
        assert_eq!(c.is_init(), init);
        kani::cover(rb.cap == 0, "empty");
        kani::cover(rb.cap > 0 && filled > 0 && filled < rb.cap, "partial");
        T::cover_zst(filled > isize::MAX as usize);
    }

    fn body_contract_cursor_advance<T: Copy + VerifyShape>() {
        let rb = alloc_any_buf::<T>(false);
        let filled: usize = kani::any_where(|f| *f <= rb.cap);
        let init: bool = kani::any();
        let n: usize = kani::any_where(|n| *n <= rb.cap - filled);
        if init {
            init_range::<T>(rb.ptr, 0, rb.cap);
        } else {
            init_range::<T>(rb.ptr, 0, filled + n);
        }
        let slice = unsafe { slice::from_raw_parts_mut(rb.ptr, rb.cap) };
        let mut bb = BorrowedBuf { buf: slice, filled, init };
        let mut c = bb.unfilled();
        unsafe { c.advance(n) };
        kani::cover(n == 0, "n == 0");
        kani::cover(rb.cap > 0 && n == rb.cap - filled, "advance to cap");
        kani::cover(!init && n > 0, "advance uninit");
    }

    fn body_advance_checked_ok<T: Copy + VerifyShape>() {
        let rb = alloc_any_buf::<T>(false);
        let filled: usize = kani::any_where(|f| *f <= rb.cap);
        let init: bool = kani::any();
        init_per_state::<T>(rb.ptr, rb.cap, filled, init);
        let init_unfilled = if init { rb.cap - filled } else { 0 };
        let n: usize = kani::any_where(|n| *n <= init_unfilled);
        let slice = unsafe { slice::from_raw_parts_mut(rb.ptr, rb.cap) };
        let mut bb = BorrowedBuf { buf: slice, filled, init };
        let mut c = bb.unfilled();
        let c_ptr = &raw const c;
        let r = c.advance_checked(n);
        assert!(crate::ptr::addr_eq(r, c_ptr));
        assert_eq!(r.written(), filled + n);
        assert_eq!(r.capacity(), rb.cap - (filled + n));
        assert_eq!(r.is_init(), init);
        assert!(cursor_inv(r));
        assert!(buf_inv(&bb));
        kani::cover(!init && n == 0, "uninit n == 0 succeeds");
        kani::cover(init && n > 0, "init n > 0 succeeds");
        kani::cover(init && rb.cap > filled && n == rb.cap - filled, "init full advance");
    }

    fn body_advance_checked_panic_uninit<T: Copy + VerifyShape>() {
        let rb = alloc_any_buf::<T>(false);
        let filled: usize = kani::any_where(|f| *f <= rb.cap);
        let n: usize = kani::any_where(|n| *n > 0);
        init_range::<T>(rb.ptr, 0, filled);
        let slice = unsafe { slice::from_raw_parts_mut(rb.ptr, rb.cap) };
        let mut bb = BorrowedBuf { buf: slice, filled, init: false };
        let mut c = bb.unfilled();
        kani::cover(n <= rb.cap - filled, "uninit within cap panics");
        kani::cover(n > rb.cap - filled, "uninit beyond cap panics");
        let _ = c.advance_checked(n);
        kani::assert(false, "advance_checked must panic when init == false and n > 0");
    }

    fn body_advance_checked_panic_oob<T: Copy + VerifyShape>() {
        let rb = alloc_any_buf::<T>(true);
        let max_cap =
            if size_of::<T>() == 0 { usize::MAX } else { MAX_CBMC_BYTES / size_of::<T>() };
        kani::assume(rb.cap > 0 || max_cap > 0);
        let filled: usize = kani::any_where(|f| *f <= rb.cap);
        let rem = rb.cap - filled;
        kani::assume(rem < usize::MAX);
        let n: usize = kani::any_where(|n| *n > rem);
        let slice = unsafe { slice::from_raw_parts_mut(rb.ptr, rb.cap) };
        let mut bb = BorrowedBuf { buf: slice, filled, init: true };
        let mut c = bb.unfilled();
        kani::cover(rem == 0 && n == 1, "init rem == 0 n == 1 panics");
        kani::cover(rem > 0 && n == rem + 1, "init off-by-one panics");
        let _ = c.advance_checked(n);
        kani::assert(false, "advance_checked must panic when n > capacity");
    }

    fn body_append_ok<T: Copy + VerifyShape>() {
        let rb = alloc_any_buf::<T>(false);
        let filled: usize = kani::any_where(|f| *f <= rb.cap);
        let init: bool = kani::any();
        init_per_state::<T>(rb.ptr, rb.cap, filled, init);
        let src_rb = alloc_buf_with_max::<T>(rb.cap - filled, true);
        let src = unsafe { slice::from_raw_parts(src_rb.ptr.cast::<T>(), src_rb.cap) };
        let slice = unsafe { slice::from_raw_parts_mut(rb.ptr, rb.cap) };
        let mut bb = BorrowedBuf { buf: slice, filled, init };
        {
            let mut c = bb.unfilled();
            c.append(src);
            assert_eq!(c.written(), filled + src.len());
            assert_eq!(c.capacity(), rb.cap - (filled + src.len()));
            assert_eq!(c.is_init(), init);
            assert!(cursor_inv(&c));
        }
        assert!(buf_inv(&bb));
        assert_eq!(bb.filled().len(), filled + src.len());
        kani::cover(src.is_empty(), "append empty");
        kani::cover(!src.is_empty() && !init, "append nonempty uninit");
        kani::cover(rb.cap > filled && src.len() == rb.cap - filled, "append exact fit");
    }

    fn body_append_eq_bounded<T: Copy + VerifyEq>(max_len: usize) {
        let rb = alloc_buf_with_max::<T>(max_len, false);
        let filled: usize = kani::any_where(|f| *f <= rb.cap);
        let init: bool = kani::any();
        let pref_fill = T::valid_fill_byte();
        if size_of::<T>() > 0 {
            let count = if init { rb.cap } else { filled };
            if count > 0 {
                unsafe { rb.ptr.write_bytes(pref_fill, count) };
            }
        }
        let src_rb = alloc_buf_with_max::<T>(rb.cap - filled, false);
        let src_fill = T::make_distinct_byte(pref_fill, pref_fill);
        if size_of::<T>() > 0 && src_rb.cap > 0 {
            unsafe { src_rb.ptr.write_bytes(src_fill, src_rb.cap) };
        }
        let byte_idx = T::sample_byte_idx();
        let has_prefix = filled > 0;
        let p: usize = if has_prefix { kani::any_where(|i| *i < filled) } else { 0 };
        let saved_prefix = if has_prefix {
            T::write_distinct_sample(rb.ptr, p, byte_idx, pref_fill, src_fill)
        } else {
            0
        };
        let has_src = src_rb.cap > 0;
        let idx: usize = if has_src { kani::any_where(|i| *i < src_rb.cap) } else { 0 };
        let distinct_src = if has_src {
            T::write_distinct_sample(src_rb.ptr, idx, byte_idx, src_fill, saved_prefix)
        } else {
            0
        };
        let src = unsafe { slice::from_raw_parts(src_rb.ptr.cast::<T>(), src_rb.cap) };
        let slice = unsafe { slice::from_raw_parts_mut(rb.ptr, rb.cap) };
        let mut bb = BorrowedBuf { buf: slice, filled, init };
        {
            let mut c = bb.unfilled();
            c.append(src);
        }
        let f = bb.filled();
        assert_eq!(f.len(), filled + src.len());
        if has_prefix {
            // Prefix `[..filled]` must survive untouched (kills offset-0 clobbering).
            T::assert_sample_byte(&f[p], byte_idx, saved_prefix);
        }
        if has_src {
            // Unique symbolic element placed at `src[idx]` must land at `filled + idx`
            // (kills src[0]-only, reversed, and shifted copies).
            T::assert_sample_byte(&f[filled + idx], byte_idx, distinct_src);
        }
        kani::cover(has_src, "append_eq nonempty");
        kani::cover(has_prefix && has_src, "append_eq prefix preserved with nonempty src");
        kani::cover(src_rb.cap > 1 && idx > 0, "append_eq distinct interior/tail index");
    }

    fn body_append_panic<T: Copy + VerifyShape>() {
        let rb = alloc_any_buf::<T>(false);
        let filled: usize = kani::any_where(|f| *f <= rb.cap);
        let init: bool = kani::any();
        init_per_state::<T>(rb.ptr, rb.cap, filled, init);
        let rem = rb.cap - filled;
        let max_src =
            if size_of::<T>() == 0 { usize::MAX } else { MAX_CBMC_BYTES / size_of::<T>() };
        kani::assume(rem < max_src);
        let src_rb = alloc_buf_with_max::<T>(max_src, true);
        kani::assume(src_rb.cap > rem);
        let src = unsafe { slice::from_raw_parts(src_rb.ptr.cast::<T>(), src_rb.cap) };
        let slice = unsafe { slice::from_raw_parts_mut(rb.ptr, rb.cap) };
        let mut bb = BorrowedBuf { buf: slice, filled, init };
        let mut c = bb.unfilled();
        kani::cover(src.len() == rem + 1, "append off-by-one panics");
        c.append(src);
        kani::assert(false, "append must panic when src.len() > capacity");
    }

    fn body_with_unfilled_buf_ok<T: Copy + VerifyShape>() {
        let rb = alloc_any_buf::<T>(false);
        let filled: usize = kani::any_where(|f| *f <= rb.cap);
        let init: bool = kani::any();
        init_per_state::<T>(rb.ptr, rb.cap, filled, init);
        let orig_ptr = rb.ptr;
        let rem = rb.cap - filled;
        let do_clear: bool = kani::any();
        let do_set_init: bool = kani::any();
        let do_nested: bool = kani::any();
        let k: usize = kani::any_where(|x| *x <= rem);
        let token: u32 = kani::any();
        let expected_delta = k;
        let expected_init = init || do_set_init;
        let slice = unsafe { slice::from_raw_parts_mut(rb.ptr, rb.cap) };
        let mut bb = BorrowedBuf { buf: slice, filled, init };
        {
            let mut c = bb.unfilled();
            let ret = c.with_unfilled_buf(|buf| {
                assert!(buf_inv(buf));
                assert_eq!(buf.capacity(), rem);
                assert_eq!(buf.len(), 0);
                assert_eq!(buf.is_init(), init);
                assert!(crate::ptr::addr_eq(buf.buf.as_ptr(), orig_ptr.wrapping_add(filled)));
                if do_clear {
                    buf.clear();
                }
                if do_set_init {
                    if !buf.is_init() {
                        init_range::<T>(orig_ptr, filled, rem);
                    }
                    unsafe { buf.set_init() };
                }
                if do_nested {
                    buf.unfilled().with_unfilled_buf(|inner| {
                        assert_eq!(inner.capacity(), rem);
                        assert_eq!(inner.len(), 0);
                        assert_eq!(inner.is_init(), expected_init);
                        if !inner.is_init() {
                            init_range::<T>(orig_ptr, filled, k);
                        }
                        unsafe { inner.unfilled().advance(k) };
                    });
                } else if k > 0 {
                    if !buf.is_init() {
                        init_range::<T>(orig_ptr, filled, k);
                    }
                    unsafe { buf.unfilled().advance(k) };
                }
                token
            });
            assert_eq!(ret, token);
            assert_eq!(c.written(), filled + expected_delta);
            assert_eq!(c.capacity(), rb.cap - (filled + expected_delta));
            assert_eq!(c.is_init(), expected_init);
            assert!(cursor_inv(&c));
        }
        assert!(buf_inv(&bb));
        kani::cover(!init && !do_set_init && !do_clear && k == 0, "noop uninit");
        kani::cover(do_clear && !do_set_init && k == 0, "clear only");
        kani::cover(!init && do_set_init && k == 0, "set_init only");
        kani::cover(!init && !do_set_init && k > 0, "advance only uninit");
        kani::cover(!init && do_set_init && k > 0 && !do_nested, "simultaneous set_init + advance");
        kani::cover(
            !init && do_set_init && k > 0 && do_nested,
            "nested simultaneous set_init + advance",
        );
    }

    fn body_with_unfilled_buf_panic_replace<T: Copy + VerifyShape>() {
        let rb = alloc_any_buf::<T>(false);
        let filled: usize = kani::any_where(|f| *f <= rb.cap);
        let init: bool = kani::any();
        init_per_state::<T>(rb.ptr, rb.cap, filled, init);
        let rem = rb.cap - filled;
        let other_rb = alloc_any_buf::<T>(false);
        // Two zero-length slices share `NonNull::dangling()` (identical fat pointer),
        // which is sound to treat as the same buffer; require distinct length or
        // distinct non-empty non-ZST allocations.
        kani::assume(other_rb.cap != rem || (size_of::<T>() > 0 && rem > 0));
        let slice = unsafe { slice::from_raw_parts_mut(rb.ptr, rb.cap) };
        let mut bb = BorrowedBuf { buf: slice, filled, init };
        let mut c = bb.unfilled();
        T::cover_same_len_replace(other_rb.cap == rem && rem > 0);
        kani::cover(other_rb.cap != rem, "diff-len replacement");
        c.with_unfilled_buf(|buf| {
            let other = unsafe { slice::from_raw_parts_mut(other_rb.ptr, other_rb.cap) };
            *buf = BorrowedBuf::<'_, T>::from(other);
        });
        kani::assert(false, "with_unfilled_buf must panic when closure replaces buffer");
    }

    fn body_with_unfilled_buf_panic_subslice<T: Copy + VerifyShape>() {
        let rb = alloc_any_buf::<T>(false);
        kani::assume(rb.cap > 0);
        let filled: usize = kani::any_where(|f| *f < rb.cap);
        let init: bool = kani::any();
        init_per_state::<T>(rb.ptr, rb.cap, filled, init);
        let rem = rb.cap - filled;
        let short_len: usize = kani::any_where(|l| *l < rem);
        let slice = unsafe { slice::from_raw_parts_mut(rb.ptr, rb.cap) };
        let mut bb = BorrowedBuf { buf: slice, filled, init };
        let mut c = bb.unfilled();
        kani::cover(short_len == 0, "replace with empty subslice");
        kani::cover(short_len > 0, "replace with nonempty shorter subslice");
        c.with_unfilled_buf(|buf| {
            let sub = unsafe { slice::from_raw_parts_mut(buf.buf.as_mut_ptr(), short_len) };
            *buf = BorrowedBuf::<'_, T>::from(sub);
        });
        kani::assert(
            false,
            "with_unfilled_buf must panic when closure replaces with shorter subslice",
        );
    }

    fn body_ensure_init<T: Default + Copy + VerifyShape>() {
        let rb = alloc_any_buf::<T>(false);
        let filled: usize = kani::any_where(|f| *f <= rb.cap);
        let init: bool = kani::any();
        init_per_state::<T>(rb.ptr, rb.cap, filled, init);
        let orig_ptr = rb.ptr;
        let slice = unsafe { slice::from_raw_parts_mut(rb.ptr, rb.cap) };
        let mut bb = BorrowedBuf { buf: slice, filled, init };
        {
            let mut c = bb.unfilled();
            let out = c.ensure_init();
            assert_eq!(out.len(), rb.cap - filled);
            assert!(crate::ptr::addr_eq(out.as_ptr(), orig_ptr.wrapping_add(filled)));
            assert!(c.is_init());
            assert_eq!(c.written(), filled);
            assert_eq!(c.capacity(), rb.cap - filled);
            assert!(cursor_inv(&c));
        }
        assert!(buf_inv(&bb));
        assert!(bb.is_init());
        kani::cover(!init && rb.cap > filled, "uninit nonempty");
        kani::cover(init && rb.cap > filled, "already init nonempty");
        kani::cover(rb.cap == filled, "empty unfilled");
    }

    fn body_ensure_init_zero_bounded<T: Default + Copy + PartialEq + VerifyShape>(zero: T) {
        let rb = alloc_buf_with_max::<T>(16, false);
        let filled: usize = kani::any_where(|f| *f <= rb.cap);
        init_range::<T>(rb.ptr, 0, filled);
        let slice = unsafe { slice::from_raw_parts_mut(rb.ptr, rb.cap) };
        let mut bb = BorrowedBuf { buf: slice, filled, init: false };
        let mut c = bb.unfilled();
        let out = c.ensure_init();
        if !out.is_empty() {
            let idx: usize = kani::any_where(|i| *i < out.len());
            assert!(out[idx] == zero);
        }
        kani::cover(!out.is_empty(), "ensure_init wrote zero");
    }

    // ---------------------------------------------------------------------
    // Macro instantiations across all 8 spec shapes per trait bound (#734)
    // ---------------------------------------------------------------------

    macro_rules! verify_non_copy_surface {
        ($mod_name:ident, $ty:ty) => {
            mod $mod_name {
                use super::*;

                #[kani::proof]
                fn buf_accessors() {
                    body_buf_accessors::<$ty>();
                }

                #[kani::proof]
                fn cursor_helpers() {
                    body_cursor_helpers::<$ty>();
                }

                #[kani::proof_for_contract(BorrowedCursor::set_buf_init)]
                fn contract_set_buf_init() {
                    body_contract_set_buf_init::<$ty>();
                }

                #[kani::proof_for_contract(BorrowedCursor::add_filled)]
                fn contract_add_filled() {
                    body_contract_add_filled::<$ty>();
                }
            }
        };
    }

    macro_rules! verify_copy_surface {
        ($mod_name:ident, $ty:ty, $eq_max:expr) => {
            mod $mod_name {
                use super::*;

                #[kani::proof]
                fn constructors() {
                    body_constructors::<$ty>();
                }

                #[kani::proof]
                fn filled_and_clear() {
                    body_filled_and_clear::<$ty>();
                }

                #[kani::proof]
                fn cursor_accessors() {
                    body_cursor_accessors::<$ty>();
                }

                #[kani::proof_for_contract(BorrowedBuf::set_init)]
                fn contract_buf_set_init() {
                    body_contract_buf_set_init::<$ty>();
                }

                #[kani::proof_for_contract(BorrowedCursor::set_init)]
                fn contract_cursor_set_init() {
                    body_contract_cursor_set_init::<$ty>();
                }

                #[kani::proof_for_contract(BorrowedCursor::as_mut)]
                fn contract_cursor_as_mut() {
                    body_contract_cursor_as_mut::<$ty>();
                }

                #[kani::proof_for_contract(BorrowedCursor::advance)]
                fn contract_cursor_advance() {
                    body_contract_cursor_advance::<$ty>();
                }

                #[kani::proof]
                fn advance_checked_ok() {
                    body_advance_checked_ok::<$ty>();
                }

                #[kani::proof]
                #[kani::should_panic]
                fn advance_checked_panic_uninit() {
                    body_advance_checked_panic_uninit::<$ty>();
                }

                #[kani::proof]
                #[kani::should_panic]
                fn advance_checked_panic_oob() {
                    body_advance_checked_panic_oob::<$ty>();
                }

                #[kani::proof]
                fn append_ok() {
                    body_append_ok::<$ty>();
                }

                #[kani::proof]
                fn append_eq_bounded() {
                    body_append_eq_bounded::<$ty>($eq_max);
                }

                #[kani::proof]
                #[kani::should_panic]
                fn append_panic() {
                    body_append_panic::<$ty>();
                }

                #[kani::proof]
                fn with_unfilled_buf_ok() {
                    body_with_unfilled_buf_ok::<$ty>();
                }

                #[kani::proof]
                #[kani::should_panic]
                fn with_unfilled_buf_panic_replace() {
                    body_with_unfilled_buf_panic_replace::<$ty>();
                }

                #[kani::proof]
                #[kani::should_panic]
                fn with_unfilled_buf_panic_subslice() {
                    body_with_unfilled_buf_panic_subslice::<$ty>();
                }
            }
        };
    }

    // Surface 1: Arbitrary T (all 8 spec shapes)
    verify_non_copy_surface!(nc_zst, ());
    verify_non_copy_surface!(nc_u8, u8);
    verify_non_copy_surface!(nc_arr3, [u8; 3]);
    verify_non_copy_surface!(nc_u64, u64);
    verify_non_copy_surface!(nc_nonzero_u8, NonZero<u8>);
    verify_non_copy_surface!(nc_align16, Align16);
    verify_non_copy_surface!(nc_large, Large);
    verify_non_copy_surface!(nc_non_copy_drop, NonCopyDrop);

    // All 3 Debug::fmt bodies exercised for ZST, u8, and NonCopyDrop
    #[kani::proof]
    fn debug_fmt_zst() {
        body_debug_fmt::<()>();
    }
    #[kani::proof]
    fn debug_fmt_u8() {
        body_debug_fmt::<u8>();
    }
    #[kani::proof]
    fn debug_fmt_non_copy_drop() {
        body_debug_fmt::<NonCopyDrop>();
    }

    // Surface 2: T: Copy (all 7 Copy spec shapes)
    verify_copy_surface!(cp_zst, (), 16);
    verify_copy_surface!(cp_u8, u8, 16);
    verify_copy_surface!(cp_arr3, [u8; 3], 16);
    verify_copy_surface!(cp_u64, u64, 16);
    verify_copy_surface!(cp_nonzero_u8, NonZero<u8>, 16);
    verify_copy_surface!(cp_align16, Align16, 16);
    verify_copy_surface!(cp_large, Large, 3);

    // Surface 3: T: Default + Copy (all 6 Default + Copy spec shapes;
    // NonZero<u8> does not implement Default).
    // `u8` and `u64` hit `spec_default_zero!` and are verified WITHOUT stubbing.
    #[kani::proof]
    fn ensure_init_u8() {
        body_ensure_init::<u8>();
    }
    #[kani::proof]
    fn ensure_init_u64() {
        body_ensure_init::<u64>();
    }
    #[kani::proof]
    fn ensure_init_zero_bounded_u8() {
        body_ensure_init_zero_bounded::<u8>(0u8);
    }
    #[kani::proof]
    fn ensure_init_zero_bounded_u64() {
        body_ensure_init_zero_bounded::<u64>(0u64);
    }
    // `()`, `[u8; 3]`, `Align16`, and `Large` hit the looping `write_with` fallback
    // in `write_default` and use an over-approximating stub (disclosed in TCB).
    #[kani::proof]
    #[kani::stub(<[MaybeUninit<()>]>::write_default, stub_write_default_bytes::<()>)]
    fn ensure_init_zst() {
        body_ensure_init::<()>();
    }
    #[kani::proof]
    #[kani::stub(<[MaybeUninit<[u8; 3]>]>::write_default, stub_write_default_bytes::<[u8; 3]>)]
    fn ensure_init_arr3() {
        body_ensure_init::<[u8; 3]>();
    }
    #[kani::proof]
    #[kani::stub(<[MaybeUninit<Align16>]>::write_default, stub_write_default_bytes::<Align16>)]
    fn ensure_init_align16() {
        body_ensure_init::<Align16>();
    }
    #[kani::proof]
    #[kani::stub(<[MaybeUninit<Large>]>::write_default, stub_write_default_bytes::<Large>)]
    fn ensure_init_large() {
        body_ensure_init::<Large>();
    }
}
