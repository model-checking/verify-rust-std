// verifast_options{skip_specless_fns}

// ../verified, but with `on_unwind_ens false` for every function of the char searchers that has an `on_unwind_ens`, also for
// `MultiCharEq::matches`, the one function that runs the user's pattern. So this copy supposes that the user's pattern
// does not panic, and checks that then no searcher function does (README.md, "Panics"). It is not used for anything else.
// verify-panics.sh checks that nothing but `on_unwind_ens` clauses differs from ../verified.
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
