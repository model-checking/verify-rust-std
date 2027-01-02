// verifast_options{skip_specless_fns}

#![allow(dead_code)]
#![no_std]
#![allow(internal_features)]
#![allow(incomplete_features)]
#![feature(allocator_ext)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![feature(dropck_eyepatch)]
#![feature(specialization)]
#![feature(extend_one)]
#![feature(exact_size_is_empty)]
#![feature(hasher_prefixfree_extras)]
#![feature(try_trait_v2)]
#![feature(optimize_attribute)]
#![feature(temporary_niche_types)]
#![feature(ptr_internals)]
#![feature(ptr_alignment_type)]
#![feature(ptr_cast_slice)]
#![feature(const_closures)]
#![feature(const_result_trait_fn)]
#![feature(sized_type_properties)]
#![feature(std_internals)]
#![feature(const_cmp)]
#![feature(const_convert)]
#![feature(const_destruct)]
#![feature(const_heap)]
#![feature(const_option_ops)]
#![feature(const_trait_impl)]
#![feature(const_try)]
#![feature(panic_internals)]
#![feature(decl_macro)]
#![feature(trusted_len)]
#![feature(trusted_fused)]
#![feature(trusted_random_access)]
#![feature(inplace_iteration)]
#![feature(iter_next_chunk)]
#![feature(iter_advance_by)]
#![feature(array_into_iter_constructors)]
#![feature(maybe_uninit_array_assume_init)]
#![feature(maybe_uninit_uninit_array_transpose)]
#![feature(proc_macro_hygiene)]
#![feature(stmt_expr_attributes)]
#![feature(lang_items)]
#![feature(trivial_clone)]
#![feature(core_intrinsics)]
#![feature(slice_ptr_get)]
#![feature(fmt_arguments_from_str)]

#![stable(feature = "rust1", since = "1.0.0")]

#[stable(feature = "rust1", since = "1.0.0")]
pub mod alloc {
    #[stable(feature = "rust1", since = "1.0.0")]
    pub use core::alloc::*;
    use core::ptr::NonNull;

    #[stable(feature = "rust1", since = "1.0.0")]
    #[derive(Copy, Clone, Default, Debug)]
    #[lang = "global_alloc_ty"]
    pub struct Global;

    #[stable(feature = "rust1", since = "1.0.0")]
    unsafe impl Allocator for Global {
        fn allocate(&self, _layout: Layout) -> Result<NonNull<[u8]>, AllocError> { loop {} }
        unsafe fn deallocate(&self, _ptr: NonNull<u8>, _layout: Layout) { loop {} }
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_unstable(feature = "const_alloc_error", issue = "none")]
    pub const fn handle_alloc_error(_layout: Layout) -> ! { loop {} }
}

#[stable(feature = "rust1", since = "1.0.0")]
pub mod boxed {
    use core::ptr::Unique;
    use crate::alloc::{Allocator, Global};

    #[stable(feature = "rust1", since = "1.0.0")]
    #[lang = "owned_box"]
    pub struct Box<T: ?Sized, #[stable(feature = "rust1", since = "1.0.0")] A: Allocator = Global>(Unique<T>, A);

    impl<T: ?Sized, A: Allocator> Box<T, A> {
        #[stable(feature = "rust1", since = "1.0.0")]
        pub unsafe fn from_raw_in(_raw: *mut T, _alloc: A) -> Self { loop {} }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
pub mod collections {
    use core::marker::PhantomData;
    use crate::alloc::{Allocator, Global, Layout};

    #[stable(feature = "rust1", since = "1.0.0")]
    #[derive(Copy, Clone, PartialEq, Eq, Debug)]
    pub struct TryReserveError {
        kind: TryReserveErrorKind,
    }

    impl TryReserveError {
        #[stable(feature = "rust1", since = "1.0.0")]
        #[rustc_const_unstable(feature = "const_try_reserve", issue = "none")]
        pub(crate) const fn kind(&self) -> TryReserveErrorKind {
            self.kind
        }
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    #[derive(Copy, Clone, PartialEq, Eq, Debug)]
    pub enum TryReserveErrorKind {
        CapacityOverflow,
        AllocError { layout: Layout, non_exhaustive: () },
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_unstable(feature = "const_convert", issue = "143773")]
    const impl From<TryReserveErrorKind> for TryReserveError {
        fn from(kind: TryReserveErrorKind) -> Self { let r = Self { kind }; r }
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    pub struct VecDeque<T, #[stable(feature = "rust1", since = "1.0.0")] A: Allocator = Global>(PhantomData<(T, A)>);

    impl<T, A: Allocator> VecDeque<T, A> {
        #[stable(feature = "rust1", since = "1.0.0")]
        pub(crate) unsafe fn from_contiguous_raw_parts_in(
            _ptr: *mut T,
            _initialized: core::ops::Range<usize>,
            _cap: usize,
            _alloc: A,
        ) -> Self { loop {} }
    }
}

impl<T> [T] {
    #[rustc_allow_incoherent_impl]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn to_vec_in<A: crate::alloc::Allocator>(&self, _alloc: A) -> crate::Vec<T, A>
    where
        T: Clone,
    {
        loop {}
    }
}

pub mod raw_vec;
#[stable(feature = "rust1", since = "1.0.0")]
pub mod into_iter;
mod spec_extend;
mod spec_from_iter;
mod spec_from_iter_nested;

use core::intrinsics;
use core::iter;
use core::mem::SizedTypeProperties;
use core::ptr::{self, NonNull};
use crate::alloc::{Allocator, Global};
use crate::raw_vec::RawVec;

#[stable(feature = "rust1", since = "1.0.0")]
pub use self::into_iter::IntoIter;
use self::spec_extend::SpecExtend;
use self::spec_from_iter::SpecFromIter;
use self::spec_from_iter_nested::SpecFromIterNested;

#[stable(feature = "rust1", since = "1.0.0")]
pub(crate) unsafe trait AsVecIntoIter {
    type Item;
    fn as_into_iter(&mut self) -> &mut IntoIter<Self::Item>;
}

#[stable(feature = "rust1", since = "1.0.0")]
pub struct Vec<T, #[stable(feature = "rust1", since = "1.0.0")] A: Allocator = Global> {
    buf: RawVec<T, A>,
    len: usize,
}

impl<T> Vec<T> {
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_vec_new", since = "1.39.0")]
    pub const fn new() -> Self {
        Vec { buf: RawVec::new(), len: 0 }
    }

    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn with_capacity(capacity: usize) -> Self {
        Self::with_capacity_in(capacity, Global)
    }

    #[inline]
    #[stable(feature = "box_vec_non_null", since = "1.99.0")]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    pub const unsafe fn from_parts(ptr: NonNull<T>, length: usize, capacity: usize) -> Self {
        unsafe { Self::from_parts_in(ptr, length, capacity, Global) }
    }
}

impl<T, A: Allocator> Vec<T, A> {
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    pub const fn new_in(alloc: A) -> Self {
        Vec { buf: RawVec::new_in(alloc), len: 0 }
    }

    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn with_capacity_in(capacity: usize, alloc: A) -> Self {
        Vec { buf: RawVec::with_capacity_in(capacity, alloc), len: 0 }
    }

    #[inline]
    #[stable(feature = "allocator_api", since = "1.100.0")]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    pub const unsafe fn from_parts_in(
        ptr: NonNull<T>,
        length: usize,
        capacity: usize,
        alloc: A,
    ) -> Self {
        unsafe { Vec { buf: RawVec::from_nonnull_in(ptr, capacity, alloc), len: length } }
    }

    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_vec_string_slice", since = "1.87.0")]
    pub const fn capacity(&self) -> usize {
        self.buf.capacity()
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn reserve(&mut self, additional: usize) {
        self.buf.reserve(self.len, additional);
    }

    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_vec_string_slice", since = "1.87.0")]
    pub const fn as_mut_ptr(&mut self) -> *mut T {
        self.buf.ptr()
    }

    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    pub const unsafe fn set_len(&mut self, new_len: usize) {
        self.len = new_len;
    }

    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_vec_string_slice", since = "1.87.0")]
    pub const fn len(&self) -> usize {
        let len = self.len;
        unsafe { intrinsics::assume(len <= T::MAX_SLICE_LEN) };
        len
    }

    #[inline]
    unsafe fn append_elements(&mut self, other: *const [T]) {
        self.reserve(other.len());
        // ignore-tidy-undocumented-unsafe
        unsafe {
            self.append_elements_unreserved(other);
        }
    }

    #[inline]
    unsafe fn append_elements_unreserved(&mut self, other: *const [T]) {
        let count = other.len();
        let len = self.len();
        if count > 0 {
            // ignore-tidy-undocumented-unsafe
            unsafe {
                ptr::copy_nonoverlapping(other as *const T, self.as_mut_ptr().add(len), count)
            };
        }
        self.len += count;
    }

    fn extend_desugared<I: Iterator<Item = T>>(&mut self, mut iterator: I) {
        // This is the case for a general iterator.
        //
        // This function should be the moral equivalent of:
        //
        //      for item in iterator {
        //          self.push(item);
        //      }
        while let Some(element) = iterator.next() {
            let len = self.len();
            if len == self.capacity() {
                let (lower, _) = iterator.size_hint();
                self.reserve(lower.saturating_add(1));
            }
            // ignore-tidy-undocumented-unsafe
            unsafe {
                ptr::write(self.as_mut_ptr().add(len), element);
                // Since next() executes user code which can panic we have to bump the length
                // after each step.
                // NB can't overflow since we would have had to alloc the address space
                self.set_len(len + 1);
            }
        }
    }

    fn extend_trusted(&mut self, _iterator: impl iter::TrustedLen<Item = T>) {
        loop {}
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn into_iter(self) -> IntoIter<T, A> {
        loop {}
    }
}
