// verifast_options{skip_specless_fns}

// Crate root for checking the predicate searchers of Challenge 20 on their panic paths (README.md, "Panics").
// str/pattern.rs is ../verified/str/pattern.rs, in which the search methods of `Searcher` and `ReverseSearcher` are
// declared `unsafe fn` (and called in `unsafe {}`), because VeriFast cannot check a safe one that calls user code. It is
// only used for the functions that need this; verify.sh lists every difference. The `crate::` and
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

mod client;
