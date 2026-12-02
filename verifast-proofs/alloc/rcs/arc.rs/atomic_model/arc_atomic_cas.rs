#![no_std]
#![feature(generic_atomic)]

// Full atomic re-export crate for functions that also call `compare_exchange`,
// `compare_exchange_weak`, or `try_update` (which return `core::result::Result`).
// VeriFast 26.10 `-extern_spec` files cannot reference `std::result::Result`
// from built-in `std/lib.rsspec`, so this crate re-exports `Result` alongside
// `core::sync::atomic`.
pub use ::core::hint::spin_loop;
pub use ::core::ops::ControlFlow;
pub use ::core::result::Result;
pub use ::core::sync::atomic::{Atomic, AtomicUsize, Ordering, fence};
