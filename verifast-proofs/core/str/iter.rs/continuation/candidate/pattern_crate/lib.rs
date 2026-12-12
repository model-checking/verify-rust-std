#![no_std]
#![allow(internal_features, dead_code, unused_imports, unused_features)]
#![feature(staged_api, rustc_attrs, pattern, slice_internals, portable_simd, stmt_expr_attributes, proc_macro_hygiene)]
#![stable(feature = "rust1", since = "1.0.0")]
mod cmp { pub use core::cmp::*; }
mod convert { pub use core::convert::*; }
mod fmt { pub use core::fmt::*; }
mod ops { pub use core::ops::*; }
mod simd { pub use core::simd::*; }
mod slice { pub use core::slice::*; }
#[stable(feature = "rust1", since = "1.0.0")]
pub use core::str::CharIndices;
pub mod pattern;
