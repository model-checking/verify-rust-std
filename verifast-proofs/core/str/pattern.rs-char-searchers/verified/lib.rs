// verifast_options{skip_specless_fns}

// Crate root for verifying the char searchers in library/core/src/str/pattern.rs (Challenge 20) with VeriFast.
// Eight functions are checked with the paths after a panic in ../verified-unwind, not here (README.md, "Panics").
// str/pattern.rs is a copy of that file (see README.md for the lines that differ). The `crate::` and
// `super::` paths it uses are re-exported from core below. Build for aarch64 with
// `-C target-feature=-neon`, which turns off `simd_contains` / `small_slice_eq` (they need the `safety` crate).

#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![allow(unused_imports)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![feature(pattern)]
#![feature(slice_internals)]
#![feature(portable_simd)]
#![stable(feature = "rust1", since = "1.0.0")]

mod cmp { pub use core::cmp::*; }
mod fmt { pub use core::fmt::*; }
mod convert { pub use core::convert::*; }
mod ops { pub use core::ops::*; }
mod simd { pub use core::simd::*; }
mod slice { pub use core::slice::memchr; }

#[stable(feature = "rust1", since = "1.0.0")]
pub mod str;
