#![allow(internal_features)]
#![feature(core_intrinsics)]
// Zero-overhead re-exports of `core::pin::Pin` and `core::intrinsics::abort` for VeriFast `-extern_spec`
// (VeriFast 26.10's `std/lib.rsspec` does not yet include `core::pin::Pin` or `core::intrinsics::abort`).
pub use core::intrinsics::abort;
pub use core::pin::Pin;
