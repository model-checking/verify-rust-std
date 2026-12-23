// A stand-in for library/alloc/src/collections/mod.rs: the library's binary_heap/mod.rs, and alloc's TryReserveError.

pub mod binary_heap;

#[stable(feature = "try_reserve", since = "1.57.0")]
pub use std::collections::TryReserveError;
