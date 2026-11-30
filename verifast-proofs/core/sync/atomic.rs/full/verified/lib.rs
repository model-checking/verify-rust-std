#![register_tool(lint)]
#![allow(internal_features, incomplete_features)]
#![feature(register_tool, arbitrary_self_types_pointers, core_intrinsics, staged_api, rustc_attrs, cfg_target_has_atomic, decl_macro, impl_restriction, deprecated_suggestion, const_trait_impl, const_atomic, const_convert, const_cmp, const_default, generic_atomic, atomic_volatile)]
#![stable(feature = "rust1", since = "1.0.0")]
#[stable(feature = "rust1", since = "1.0.0")]
pub use std::{cell, fmt, hint, intrinsics, mem, ptr};
pub mod atomic;

#[path = "../shared/atomic_intrinsics.rs"]
mod atomic_intrinsics;

#[path = "../shared/atomic_views_shared.rs"]
mod atomic_views;
