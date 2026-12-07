// verifast_options{skip_specless_fns ignore_unwind_paths}

#![allow(dead_code)]
#![allow(unused_features)]
#![allow(internal_features)]
#![allow(incomplete_features)]
#![no_std]
#![stable(feature = "rust1", since = "1.0.0")]

#![feature(clone_to_uninit)]
#![feature(const_cmp)]
#![feature(const_convert)]
#![feature(const_default)]
#![feature(const_eval_select)]
#![feature(const_trait_impl)]
#![feature(core_intrinsics)]
#![feature(cstr_bytes)]
#![feature(decl_macro)]
#![feature(derive_const)]
#![feature(intrinsics)]
#![feature(lang_items)]
#![feature(register_tool)]
#![feature(rustc_attrs)]
#![feature(slice_ptr_get)]
#![feature(staged_api)]
#![feature(str_as_str)]
#![feature(temporary_niche_types)]
#![feature(ub_checks)]
#![register_tool(lint)]

pub(crate) use core::cmp;
pub(crate) use core::error;
pub(crate) use core::fmt;
pub(crate) use core::hint;
pub(crate) use core::iter;
pub(crate) use core::marker;
pub(crate) mod num {
    pub(crate) mod niche_types {
        pub(crate) use cstr_niche::UsizeNoHighBitMinusOne;
    }
}
pub(crate) mod ops {
    pub(crate) use core::ops::Index;

    #[derive(Clone, Copy, PartialEq, Eq)]
    pub(crate) struct RangeFrom<Idx> {
        pub(crate) start: Idx,
    }

    impl RangeFrom<usize> {
        #[inline]
        pub(crate) fn from(r: crate::range::RangeFrom<usize>) -> Self {
            RangeFrom { start: r.start }
        }
    }
}
pub(crate) use core::ptr;
pub(crate) mod range {
    #[derive(Clone, Copy, PartialEq, Eq)]
    pub(crate) struct RangeFrom<Idx> {
        pub(crate) start: Idx,
    }
}
pub(crate) use core::str;

pub(crate) mod byte_str {
    use core::fmt;

    #[repr(transparent)]
    pub(crate) struct ByteStr([u8]);

    impl ByteStr {
        pub(crate) fn from_bytes(slice: &[u8]) -> &Self {
            unsafe { &*(slice as *const [u8] as *const Self) }
        }
    }

    impl fmt::Debug for ByteStr {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt::Debug::fmt(&self.0, f)
        }
    }

    impl fmt::Display for ByteStr {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt::Debug::fmt(&self.0, f)
        }
    }
}

pub(crate) mod intrinsics {
    pub(crate) use core::intrinsics::*;

    pub(crate) macro const_eval_select {
        (
            @capture$([$($binders:tt)*])? { $($arg:ident : $ty:ty = $val:expr),* $(,)? } $( -> $ret:ty )? :
            if const
                $(#[$compiletime_attr:meta])* $compiletime:block
            else
                $(#[$runtime_attr:meta])* $runtime:block
        ) => {{
            #[inline]
            $(#[$runtime_attr])*
            fn runtime$(<$($binders)*>)?($($arg: $ty),*) $( -> $ret )? {
                $runtime
            }

            #[inline]
            $(#[$compiletime_attr])*
            const fn compiletime$(<$($binders)*>)?($($arg: $ty),*) $( -> $ret )? {
                $(let _ = $arg;)*
                $compiletime
            }

            const_eval_select(($($val,)*), compiletime, runtime)
        }},
        (
            @capture$([$($binders:tt)*])? { $($arg:ident : $ty:ty),* $(,)? } $( -> $ret:ty )? :
            if const
                $(#[$compiletime_attr:meta])* $compiletime:block
            else
                $(#[$runtime_attr:meta])* $runtime:block
        ) => {
            $crate::intrinsics::const_eval_select!(
                @capture$([$($binders)*])? { $($arg : $ty = $arg),* } $(-> $ret)? :
                if const
                    $(#[$compiletime_attr])* $compiletime
                else
                    $(#[$runtime_attr])* $runtime
            )
        }
    }
}

pub(crate) mod ffi {
    pub(crate) use core::ffi::c_char;
}

pub(crate) mod ub_checks {
    #[unstable(feature = "ub_checks", issue = "none")]
    pub(crate) trait Invariant {
        fn is_safe(&self) -> bool;
    }

    pub(crate) const fn can_dereference<T: ?Sized>(_ptr: *const T) -> bool {
        true
    }
}

pub(crate) mod slice {
    pub(crate) use core::slice::*;

    pub(crate) mod memchr {
        pub(crate) const fn memchr(x: u8, text: &[u8]) -> Option<usize> {
            let mut i: usize = 0;
            let len = text.len();
            let mut found: Option<usize> = None;
            loop {
                if i >= len {
                    break;
                }
                let b = unsafe { *text.as_ptr().add(i) };
                if b == x {
                    found = Some(i);
                    break;
                }
                i += 1;
            }
            found
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
pub mod c_str;

// Verbatim implementation from `library/core/src/clone.rs:684-715` (Challenge 13 Criterion 4),
// checked for exact body equality against `library/core/src/clone.rs` by `verify.sh`.
#[unstable(feature = "clone_to_uninit", issue = "126799")]
unsafe impl core::clone::CloneToUninit for c_str::CStr {
    #[cfg_attr(debug_assertions, track_caller)]
    unsafe fn clone_to_uninit(&self, dest: *mut u8) {
        // SAFETY: For now, CStr is just a #[repr(trasnsparent)] [c_char] with some invariants.
        // And we can cast [c_char] to [u8] on all supported platforms (see: to_bytes_with_nul).
        // The pointer metadata properly preserves the length (so NUL is also copied).
        // See: `cstr_metadata_is_length_with_nul` in tests.
        unsafe { self.to_bytes_with_nul().clone_to_uninit(dest) }
    }
}

extern crate cstr_niche;
