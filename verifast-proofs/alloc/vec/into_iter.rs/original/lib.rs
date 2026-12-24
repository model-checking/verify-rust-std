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

#[stable(feature = "rust1", since = "1.0.0")]
pub(crate) unsafe trait AsVecIntoIter {
    type Item;
    fn as_into_iter(&mut self) -> &mut into_iter::IntoIter<Self::Item>;
}

#[stable(feature = "rust1", since = "1.0.0")]
pub struct Vec<T, #[stable(feature = "rust1", since = "1.0.0")] A: crate::alloc::Allocator = crate::alloc::Global> {
    buf: raw_vec::RawVec<T, A>,
    len: usize,
}

impl<T, A: crate::alloc::Allocator> Vec<T, A> {
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn new_in(alloc: A) -> Self {
        Self { buf: raw_vec::RawVec::new_in(alloc), len: 0 }
    }
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn into_iter(self) -> into_iter::IntoIter<T, A> {
        loop {}
    }
}

#[derive(Clone, Copy)]
#[repr(align(16))]
pub(crate) struct CopyAlignedZst(pub crate::alloc::Global);

#[derive(Clone, Copy)]
pub(crate) struct CopyNonPow2(pub u8, pub u8, pub u8);

#[derive(Clone, Copy)]
#[repr(C)]
pub(crate) struct CopyPadded(pub u16, pub u8);

#[derive(Clone, Copy)]
#[repr(align(16))]
pub(crate) struct CopyOverAligned(pub u8);
