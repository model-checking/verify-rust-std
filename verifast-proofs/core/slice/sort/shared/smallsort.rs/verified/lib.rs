// verifast_options{skip_specless_fns ignore_unwind_paths}

// Crate root for verifying library/core/src/slice/sort/shared/smallsort.rs (Challenge 8) with VeriFast.
// smallsort.rs is copied byte-for-byte into slice/sort/shared/smallsort.rs; the `crate::` paths it
// uses are re-exported from core below, and FreezeMarker is declared as in core's
// slice/sort/shared/mod.rs. No executable code here.

#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![allow(unused_imports)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![feature(specialization)]
#![feature(core_intrinsics)]
#![feature(freeze)]
#![feature(slice_ptr_get)]
#![stable(feature = "rust1", since = "1.0.0")]

mod mem { pub use core::mem::*; }
mod hint { pub use core::hint::*; }
mod intrinsics {
    pub use core::intrinsics::*;
    // TRUSTED SHIM: the toolchain VeriFast 26.10 runs on predates `intrinsics::abort_immediate`
    // (verify-rust-std main, nightly-2026-10-11). Both abort the process without unwinding.
    pub fn abort_immediate() -> !
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens false;
    //@ on_unwind_ens false;
    { core::intrinsics::abort() }
}
mod ptr { pub use core::ptr::*; }

mod slice {
    pub use core::slice::*;
    pub mod sort {
        pub mod shared {
            #[unsafe(rustc_allow_lifetime_dependent_specialization)]
            pub(crate) trait FreezeMarker {}

            impl<T: core::marker::Freeze> FreezeMarker for T {}

            pub mod smallsort;
        }
    }
}
