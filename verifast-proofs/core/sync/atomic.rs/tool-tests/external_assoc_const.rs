#![no_std]
#![feature(gca_min_const_items, rustc_attrs)]
#![allow(incomplete_features, internal_features)]

// Request a direct associated const in metadata. The generic_const_exprs
// fixture lowers T::N through a separate anonymous constant.
pub trait Kind {
    #[rustc_always_gca]
    const N: usize;
}
impl Kind for *mut u8 { const N: usize = core::gca!(1); }
impl Kind for *const u8 { const N: usize = core::gca!(4); }

pub struct Associated<T: Kind>([u8; core::gca!(T::N)], core::marker::PhantomData<T>);
