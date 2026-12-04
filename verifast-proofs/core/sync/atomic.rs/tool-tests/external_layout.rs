#![no_std]
#![feature(inherent_associated_types, type_alias_impl_trait, generic_const_exprs)]
#![allow(incomplete_features)]

use core::marker::PhantomData;

pub trait Kind {
    type Storage: Copy + Default;
    const N: usize;
}
impl Kind for *mut u8 {
    type Storage = u8;
    const N: usize = 1;
}
impl Kind for *const u8 {
    type Storage = u32;
    const N: usize = 4;
}

pub struct Bridge<T>(PhantomData<T>);
impl<T: Kind> Bridge<T> { pub type Repr = T::Storage; }
pub struct Inherent<T: Kind>(Bridge<T>::Repr);

pub type Hidden<T: Kind> = impl Copy;
#[define_opaque(Hidden)]
pub fn hide<T: Kind>(storage: T::Storage) -> Hidden<T> { storage }
pub struct Opaque<T: Kind>(Hidden<T>);
pub fn opaque_value<T: Kind>() -> impl Copy { T::Storage::default() }

pub const fn width<T: Kind>() -> usize { core::mem::size_of::<T::Storage>() }
pub struct Width<T: Kind>([u8; width::<T>()], PhantomData<T>) where [(); width::<T>()]:;
pub struct Associated<T: Kind>([u8; T::N], PhantomData<T>) where [(); T::N]:;
pub struct Fixed<T>([u8; width::<*mut u8>()], PhantomData<T>);
pub struct Bytes<const N: usize>([u8; N]);

// A foreign trait with the same relative path as core::ptr::metadata::Pointee.
pub mod ptr {
    pub mod metadata {
        pub trait Pointee { type Metadata; }
    }
}
use ptr::metadata::Pointee;

pub struct Marker;
impl Pointee for Marker { type Metadata = u8; }

pub struct Inner<T: Pointee>(T::Metadata);
pub struct Field<T: Pointee>(Inner<T>);
pub struct Bound<T: Pointee<Metadata = u8>>(T);
pub trait Byte: Pointee<Metadata = u8> {}
impl Byte for Marker {}
pub struct Inherited<T: Byte>(T);

pub struct Argument<T>(T);
pub struct Erased<T>(Argument<core::cell::UnsafeCell<T>>);
