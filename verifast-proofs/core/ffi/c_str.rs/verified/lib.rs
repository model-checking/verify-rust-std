// verifast_options{skip_specless_fns}

// Crate root for verifying library/core/src/ffi/c_str.rs (Challenge 13).
// Everything in this file is SCAFFOLDING: it supplies the `crate::` items that ffi/c_str.rs uses. Where c_str.rs uses a
// core-private item (const_eval_select!, UsizeNoHighBitMinusOne, ByteStr, ub_checks), a local stand-in is given.

#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![allow(unused_imports)]
#![allow(unused_features)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![feature(const_trait_impl)]
#![feature(derive_const)]
#![feature(const_cmp)]
#![feature(const_default)]
#![feature(const_convert)]
#![feature(slice_internals)]
#![feature(slice_ptr_get)]
#![feature(decl_macro)]
#![feature(core_intrinsics)]
#![feature(register_tool)]
#![register_tool(lint)]
#![stable(feature = "rust1", since = "1.0.0")]

mod cmp { pub use core::cmp::*; }
mod error { pub use core::error::*; }
mod fmt { pub use core::fmt::*; }
mod hint { pub use core::hint::*; }
mod iter { pub use core::iter::*; }
mod marker { pub use core::marker::*; }
mod ops { pub use core::ops::*; }
mod ptr { pub use core::ptr::*; }
mod range { pub use core::range::*; }
mod str { pub use core::str::*; }

mod slice {
    pub use core::slice::*;
    pub use core::slice::memchr;
}

mod intrinsics {
    /// Stand-in for core's `const_eval_select!`. At run time the intrinsic calls the `else` block with the captured
    /// values, so this runs that block. The `if const` block runs only in const evaluation, where the compiler's
    /// interpreter checks it for undefined behaviour; c_str.rs has a separately verified copy of the one loop in it
    /// that the challenge names (strlen's).
    pub(crate) macro const_eval_select {
        (
            @capture { $($arg:ident : $ty:ty = $val:expr),* $(,)? } $( -> $ret:ty )? :
            if const
                $compiletime:block
            else
                $runtime:block
        ) => {{
            $(let $arg: $ty = $val;)*
            $runtime
        }},
        (
            @capture { $($arg:ident : $ty:ty),* $(,)? } $( -> $ret:ty )? :
            if const
                $compiletime:block
            else
                $runtime:block
        ) => {{
            $runtime
        }},
    }
}

mod num {
    pub mod niche_types {
        /// Stand-in for core's UsizeNoHighBitMinusOne (a usize in 0..=isize::MAX - 1), with the three methods c_str.rs uses.
        /// `new` is an unsafe fn here only so that its contract needs no proof about ownership; c_str.rs calls it in strlen, an unsafe fn.
        /// Not Copy (core's is): c_str.rs uses each value once, and a Copy struct with an own predicate would need a share
        /// predicate too. The own predicate is the type's range.
        pub struct UsizeNoHighBitMinusOne(usize);

        //@ pred <UsizeNoHighBitMinusOne>.own(t, v) = v.0 <= isize::MAX - 1;

        impl UsizeNoHighBitMinusOne {
            pub const unsafe fn new(val: usize) -> Option<Self>
            //@ req true;
            //@ ens match result { Option::None => val > isize::MAX - 1, Option::Some(r) => val <= isize::MAX - 1 &*& r.0 == val };
            //@ on_unwind_ens false;
            {
                if val <= isize::MAX as usize - 1 { Some(UsizeNoHighBitMinusOne(val)) } else { None }
            }
            pub const unsafe fn new_unchecked(val: usize) -> Self
            //@ req val <= isize::MAX - 1;
            //@ ens result.0 == val;
            //@ on_unwind_ens false;
            {
                UsizeNoHighBitMinusOne(val)
            }
            pub const fn as_inner(self) -> usize
            //@ req thread_token(?t) &*& UsizeNoHighBitMinusOne_own(t, self);
            //@ ens thread_token(t) &*& result == self.0;
            //@ on_unwind_ens false;
            {
                //@ open UsizeNoHighBitMinusOne_own(t, self);
                self.0
            }
        }
    }
}

mod byte_str {
    /// Stand-in for core's ByteStr (only used by the Debug and Display impls, out of scope).
    pub struct ByteStr;
    impl ByteStr {
        pub fn from_bytes(_b: &[u8]) -> &ByteStr { &ByteStr }
    }
    impl core::fmt::Debug for ByteStr {
        fn fmt(&self, _f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result { Ok(()) }
    }
    impl core::fmt::Display for ByteStr {
        fn fmt(&self, _f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result { Ok(()) }
    }
}

mod ub_checks {
    /// Stand-in for verify-rust-std's `ub_checks::Invariant` (library/core/src/ub_checks.rs).
    #[unstable(feature = "ub_checks", issue = "none")]
    pub trait Invariant {
        fn is_safe(&self) -> bool;
    }
    pub fn can_dereference<T: ?Sized>(_p: *const T) -> bool { true }
}

#[stable(feature = "rust1", since = "1.0.0")]
pub mod ffi {
    #[stable(feature = "rust1", since = "1.0.0")]
    pub use core::ffi::c_char;
    #[stable(feature = "rust1", since = "1.0.0")]
    pub mod c_str;
}
