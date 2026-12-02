#![no_std]
#![feature(generic_atomic)]

// Re-exports `core::sync::atomic` items so VeriFast's `-extern_spec` attaches
// sound concurrent separation-logic specifications to all orderings and
// operations used in `library/alloc/src/rcs/arc.rs` without modifying the
// VeriFast toolchain or `arc.rs`.
pub use ::core::hint::spin_loop;
pub use ::core::sync::atomic::{Atomic, AtomicUsize, Ordering, fence};
