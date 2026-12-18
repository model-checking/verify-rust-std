// verifast_options{skip_specless_fns ignore_unwind_paths}

// Crate root for verifying library/core/src/slice/iter.rs and slice/iter/macros.rs (Challenge 18) with VeriFast.
// Both files come from verify-rust-std main f94155ef. The `crate::` paths they use are re-exported from core below.

#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![allow(unused_imports)]
#![allow(incomplete_features)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![feature(core_intrinsics)]
#![feature(macro_attr)]
#![feature(stmt_expr_attributes)]
#![feature(sized_type_properties)]
#![feature(trusted_len)]
#![feature(trusted_random_access)]
#![feature(exact_size_is_empty)]
#![feature(iter_advance_by)]
#![feature(iter_next_chunk)]
#![feature(negative_impls)]
#![feature(ptr_metadata)]
#![feature(min_specialization)]
#![feature(ptr_cast_array)]
#![feature(raw_slice_split)]
#![feature(slice_ptr_get)]
#![feature(ub_checks)]
#![feature(fn_traits)]
#![feature(unboxed_closures)]
#![stable(feature = "rust1", since = "1.0.0")]

// verify-rust-std's `safety` crate: without cfg(kani) its attributes leave the function as it is.
extern crate self as safety;
macro_rules! requires { attr($($a:tt)*) ($($item:tt)*) => { $($item)* } }
macro_rules! ensures { attr($($a:tt)*) ($($item:tt)*) => { $($item)* } }
pub(crate) use requires;
pub(crate) use ensures;

// Used by the verified version only: `{p}.as_ref()` and `{p}.as_mut()` for a NonNull local `p`, with the body of as_ref /
// as_mut written out, so that VeriFast checks the creation of the reference. The refinement checker inlines the originals.
#[allow(unused_macros)]
macro_rules! nonnull_deref {
    (as_ref, $p:ident) => { &*$p.as_ptr().cast_const() };
    (as_mut, $p:ident) => { &mut *(*(&mut $p)).as_ptr() };
}

mod array {
    pub use core::array::*;
    // SHIM: core::array::iter_next_chunk is private to core. Only `next_chunk` calls it, which Challenge 18 does not
    // list. No spec is given, so no verified function can call it.
    pub(crate) fn iter_next_chunk<T, const N: usize>(
        _iter: &mut impl Iterator<Item = T>,
    ) -> Result<[T; N], IntoIter<T, N>> {
        loop {}
    }
}
mod cmp { pub use core::cmp::*; }
mod fmt { pub use core::fmt::*; }
mod hint { pub use core::hint::*; }
mod intrinsics { pub use core::intrinsics::*; }
mod iter { pub use core::iter::*; }
mod marker { pub use core::marker::*; }
mod mem { pub use core::mem::*; }
mod num { pub use core::num::*; }
mod ptr { pub use core::ptr::*; }
// SHIM: verify-rust-std's additions to core::ub_checks, used only by the `Invariant` impls (Kani contracts). No specs.
#[unstable(feature = "ub_checks", issue = "none")]
pub mod ub_checks {
    pub trait Invariant {
        fn is_safe(&self) -> bool;
    }
    pub fn can_dereference<T: ?Sized>(_ptr: *const T) -> bool { true }
    pub fn can_write<T: ?Sized>(_ptr: *mut T) -> bool { true }
    pub fn same_allocation<T: ?Sized>(_ptr1: *const T, _ptr2: *const T) -> bool { true }
}

mod slice {
    pub use core::slice::{from_raw_parts, from_raw_parts_mut};
    pub mod iter;
}
