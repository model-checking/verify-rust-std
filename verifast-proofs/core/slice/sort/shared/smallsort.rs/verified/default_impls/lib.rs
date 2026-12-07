#![no_std]
#![allow(dead_code, unused_imports, internal_features, incomplete_features)]
#![feature(specialization)]
#![feature(core_intrinsics)]
#![feature(freeze)]
#![feature(rustc_attrs)]

pub use core::hint;
pub use core::mem;
pub use core::ptr;

pub mod intrinsics {
    pub use core::intrinsics::{abort as abort_immediate, assume};
}

pub mod slice {
    pub use core::slice::{from_raw_parts, from_raw_parts_mut};
    pub mod sort {
        pub mod shared {
            use core::marker::Freeze;
            #[unsafe(rustc_allow_lifetime_dependent_specialization)]
            pub(crate) trait FreezeMarker {}
            impl<T: Freeze> FreezeMarker for T {}
        }
    }
}

pub mod sort_theory;
pub mod smallsort;
