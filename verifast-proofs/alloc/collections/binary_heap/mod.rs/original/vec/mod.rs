// A stand-in for library/alloc/src/vec/mod.rs: alloc's own Vec and its iterators. (With `--cfg test`, binary_heap/mod.rs does
// not name the crate-private trait AsVecIntoIter.)

#[stable(feature = "rust1", since = "1.0.0")]
pub use std::vec::*;
