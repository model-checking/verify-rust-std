// verifast_options{skip_specless_fns ignore_unwind_paths}

// Crate root for VeriFast on core::num::imp::flt2dec (verify-rust-std Challenge 28). The files under num/imp/ are
// copies of verify-rust-std main 5963c85a, library/core/src/num/imp/. The `crate::` paths they use are re-exported
// from core below.

#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![allow(unused_imports)]
#![allow(unused_features)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![feature(f16)]
#![feature(cfg_target_has_reliable_f16_f128)]
#![feature(core_intrinsics)]
#![feature(ergonomic_clones)]
#![feature(float_masks)]
#![stable(feature = "rust1", since = "1.0.0")]

mod mem { pub use core::mem::*; }
mod cmp { pub use core::cmp::*; }
mod iter { pub use core::iter::*; }
mod ops { pub use core::ops::*; }
mod fmt { pub use core::fmt::*; }
mod clone { pub use core::clone::*; }
mod option { pub use core::option::*; }
mod result { pub use core::result::*; }
mod f64 { pub use core::f64::*; }

mod num {
    pub use core::num::FpCategory;
    pub mod imp {
        pub mod bignum;
        pub mod diy_float;
        pub mod flt2dec;
        pub mod fmt;
        mod traits;
        pub use self::traits::{Float, FloatExt, Int};
    }
}
