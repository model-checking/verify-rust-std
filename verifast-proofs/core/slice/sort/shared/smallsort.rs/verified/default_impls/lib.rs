#![feature(abort_immediate, core_intrinsics, freeze, rustc_attrs, specialization)]
#![feature(fn_traits, unboxed_closures)]
#![allow(dead_code, incomplete_features, internal_features, unexpected_cfgs)]

pub use std::{hint, mem, ptr};

pub mod intrinsics {
    pub use std::intrinsics::assume;
    pub use std::process::abort_immediate;
}

pub mod slice {
    pub use std::slice::*;

    pub mod sort {
        pub mod shared {
            #[unsafe(rustc_allow_lifetime_dependent_specialization)]
            pub(crate) trait FreezeMarker {}
            impl<T: std::marker::Freeze> FreezeMarker for T {}
        }
    }
}

#[path = "../sort_theory.rs"]
pub mod sort_theory;

pub mod smallsort;

#[path = "../comparator_witnesses.rs"]
mod comparator_witnesses;
