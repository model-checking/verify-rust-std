// verifast_options{skip_specless_fns ignore_unwind_paths}

// Crate root for verifying library/core/src/sync/atomic.rs (Challenge 7) with VeriFast.
// sync/atomic.rs is verify-rust-std main f94155ef, blob d388c9d6, byte-for-byte. The `crate::`
// paths it uses are re-exported from core below. No executable code here.

#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![allow(unused_imports)]
#![allow(incomplete_features)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![feature(core_intrinsics)]
#![feature(adt_const_params)]
#![feature(decl_macro)]
#![feature(impl_restriction)]
#![feature(cfg_target_has_atomic)]
#![feature(cfg_target_has_atomic_equal_alignment)]
#![feature(const_trait_impl)]
#![feature(strict_provenance_atomic_ptr)]
#![feature(generic_atomic)]
#![feature(atomic_internals)]
#![feature(register_tool)]
#![feature(const_convert)]
#![feature(arbitrary_self_types_pointers)]
#![feature(deprecated_suggestion)]
#![register_tool(lint)]
#![stable(feature = "rust1", since = "1.0.0")]

mod cell { pub use core::cell::*; }
mod hint { pub use core::hint::*; }
mod intrinsics { pub use core::intrinsics::*; }
mod mem { pub use core::mem::*; }
mod ptr { pub use core::ptr::*; }
mod fmt { pub use core::fmt::*; }
mod panic { pub use core::panic::*; }

#[stable(feature = "rust1", since = "1.0.0")]
pub mod sync {
    pub mod atomic;
}
