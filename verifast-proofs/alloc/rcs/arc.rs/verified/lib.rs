#![no_std]
#![allow(incomplete_features, internal_features)]
#![feature(allocator_ext, cfg_sanitize, generic_atomic, staged_api, rustc_attrs)]
#![feature(cell_get_cloned, clone_to_uninit, coerce_unsized, core_intrinsics)]
#![feature(deref_pure_trait, diagnostic_on_move, dispatch_from_dyn, dropck_eyepatch)]
#![feature(ergonomic_clones, error_generic_member_access, legacy_receiver_trait)]
#![feature(min_specialization, pin_coerce_unsized_trait, ptr_alignment_type)]
#![feature(set_ptr_value, share_trait, trivial_clone, trusted_len, try_trait_v2, try_trait_v2_residual, unsize)]
#![feature(ptr_cast_slice, register_tool, rustdoc_internals, slice_ptr_get, try_blocks)]
#![register_tool(lint)]
#![stable(feature = "rust1", since = "1.0.0")]

// The bundled RustBelt specs use the standard library re-export paths.
// This alias names the no-sync alloc metadata built by the runner.
extern crate alloc as std;
use ::std::{borrow, boxed, string, vec};
mod alloc {
    pub use ::std::alloc::*;
}

mod rc {
    // Both helpers are crate-private in library/alloc/src/rcs/rc.rs.
    #[unsafe(rustc_allow_lifetime_dependent_specialization)]
    pub(crate) trait MarkerEq: PartialEq<Self> {}
    impl<T: ?Sized + Eq> MarkerEq for T {}

    pub(crate) fn is_dangling<T: ?Sized>(ptr: *const T) -> bool
    /*@ req true; @*/
    /*@ ens result == (ptr as usize == usize::MAX); @*/
    /*@ on_unwind_ens false; @*/
    {
        (ptr.cast::<()>()).addr() == usize::MAX
    }
}

mod arc;
