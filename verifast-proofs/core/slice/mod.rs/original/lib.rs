#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![allow(unexpected_cfgs)]
#![allow(unstable_name_collisions)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![feature(core_intrinsics)]
#![feature(panic_internals)]
#![rustc_coherence_is_core]
#![stable(feature = "rust1", since = "1.0.0")]
mod ub_checks {
    macro_rules! assert_unsafe_precondition {
        ($kind:ident, $message:expr, ($($name:ident:$ty:ty = $arg:expr),*$(,)?) => $e:expr $(,)?) => {
            {
                #[rustc_no_mir_inline]
                #[inline]
                #[rustc_nounwind]
                #[track_caller]
                const fn precondition_check($($name:$ty),*) {
                    if !$e {
                        ::core::panicking::panic_nounwind($message);
                    }
                }
                if crate::ub_checks::$kind() {
                    precondition_check($($arg,)*);
                }
            }
        };
    }
    pub(crate) use assert_unsafe_precondition;
    pub(crate) use core::intrinsics::ub_checks as check_library_ub;
}
mod ptr {
impl<T> *const T {
    #[inline]
    #[unstable(feature = "ptr_cast_array", issue = "144514")]
    pub const fn cast_array<const N: usize>(self) -> *const [T; N] {
        self.cast()
    }
}
impl<T> *mut T {
    #[inline]
    #[unstable(feature = "ptr_cast_array", issue = "144514")]
    pub const fn cast_array<const N: usize>(self) -> *mut [T; N] {
        self.cast()
    }
}
}
mod slice {
use core::intrinsics::unchecked_sub;
use core::slice::{from_raw_parts, from_raw_parts_mut};
use crate::ub_checks::assert_unsafe_precondition;
impl<T> [T] {
    #[inline]
    #[stable(feature = "slice_first_last_chunk", since = "1.77.0")]
    #[rustc_const_stable(feature = "slice_first_last_chunk", since = "1.77.0")]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn first_chunk<const N: usize>(&self) -> Option<&[T; N]> {
        if self.len() < N {
            None
        } else {
            Some(unsafe { &*(self.as_ptr().cast_array()) })
        }
    }
    #[inline]
    #[stable(feature = "slice_first_last_chunk", since = "1.77.0")]
    #[rustc_const_stable(feature = "const_slice_first_last_chunk", since = "1.83.0")]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn first_chunk_mut<const N: usize>(&mut self) -> Option<&mut [T; N]> {
        if self.len() < N {
            None
        } else {
            Some(unsafe { &mut *(self.as_mut_ptr().cast_array()) })
        }
    }
    #[stable(feature = "slice_split_at_unchecked", since = "1.79.0")]
    #[rustc_const_stable(feature = "const_slice_split_at_unchecked", since = "1.77.0")]
    #[inline]
    #[must_use]
    #[track_caller]
    #[cfg_attr(rapx, rapx::verify)]
    #[cfg_attr(rapx, rapx::requires(ValidNum(mid, [0,self.len()])))]
    pub const unsafe fn split_at_unchecked(&self, mid: usize) -> (&[T], &[T]) {
        let len = self.len();
        let ptr = self.as_ptr();
        assert_unsafe_precondition!(
            check_library_ub,
            "slice::split_at_unchecked requires the index to be within the slice",
            (mid: usize = mid, len: usize = len) => mid <= len,
        );
        unsafe { (from_raw_parts(ptr, mid), from_raw_parts(ptr.add(mid), unchecked_sub(len, mid))) }
    }
    #[stable(feature = "slice_split_at_unchecked", since = "1.79.0")]
    #[rustc_const_stable(feature = "const_slice_split_at_mut", since = "1.83.0")]
    #[inline]
    #[must_use]
    #[track_caller]
    #[cfg_attr(rapx, rapx::verify)]
    #[cfg_attr(rapx, rapx::requires(ValidNum(mid, [0,self.len()])))]
    pub const unsafe fn split_at_mut_unchecked(&mut self, mid: usize) -> (&mut [T], &mut [T]) {
        let len = self.len();
        let ptr = self.as_mut_ptr();
        assert_unsafe_precondition!(
            check_library_ub,
            "slice::split_at_mut_unchecked requires the index to be within the slice",
            (mid: usize = mid, len: usize = len) => mid <= len,
        );
        unsafe {
            (
                from_raw_parts_mut(ptr, mid),
                from_raw_parts_mut(ptr.add(mid), unchecked_sub(len, mid)),
            )
        }
    }
}
}
