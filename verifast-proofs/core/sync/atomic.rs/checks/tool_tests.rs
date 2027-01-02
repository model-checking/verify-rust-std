// === file: auto_traits.rs ===
#![no_std]
#![feature(negative_impls)]

use core::cell::UnsafeCell;

struct Local;
impl !Send for Local {}

struct SyncLocal;
impl !Sync for SyncLocal {}

struct Plain([u8; 1]);
struct Direct(UnsafeCell<u8>);
struct Wrapped([UnsafeCell<u8>; 1]);
struct Nested(Wrapped);
struct ConstPtr(*const u8);
struct MutPtr(*mut u8);
struct Explicit(UnsafeCell<u8>);
unsafe impl Sync for Explicit {}
unsafe impl Send for Explicit {}

unsafe fn visit<T>()
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{}

pub unsafe fn send_client()
//@ req true;
//@ ens is_Sync(typeid(Local)) == true;
//@ on_unwind_ens false;
{
    unsafe { visit::<Local>() }
}

pub unsafe fn sync_client()
//@ req true;
//@ ens is_Send(typeid(SyncLocal)) == true;
//@ on_unwind_ens false;
{
    unsafe { visit::<SyncLocal>() }
}

pub unsafe fn field_traits()
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    unsafe {
        visit::<Plain>();
        visit::<Direct>();
        visit::<Wrapped>();
        visit::<Nested>();
        visit::<ConstPtr>();
        visit::<MutPtr>();
        visit::<Explicit>();
    }
    //@ assert is_Sync(typeid(Plain)) == true;
    //@ assert is_Send(typeid(Plain)) == true;
    //@ assert is_Sync(typeid(Direct)) == false;
    //@ assert is_Send(typeid(Direct)) == true;
    //@ assert is_Sync(typeid(Wrapped)) == false;
    //@ assert is_Send(typeid(Wrapped)) == true;
    //@ assert is_Sync(typeid(Nested)) == false;
    //@ assert is_Send(typeid(Nested)) == true;
    //@ assert is_Sync(typeid(ConstPtr)) == false;
    //@ assert is_Send(typeid(ConstPtr)) == false;
    //@ assert is_Sync(typeid(MutPtr)) == false;
    //@ assert is_Send(typeid(MutPtr)) == false;
}

#[cfg(test)]
#[test]
fn rust_field_traits() {
    fn send<T: Send>() {}
    fn sync<T: Sync>() {}
    sync::<Plain>();
    send::<Plain>();
    send::<Direct>();
    send::<Wrapped>();
    send::<Nested>();
    send::<Explicit>();
    sync::<Explicit>();
}
// === file: drop.rs ===
#![no_std]

pub unsafe fn finish<T>(_value: T)
//@ req thread_token(currentThread) &*& <T>.own(currentThread, _value);
//@ ens thread_token(currentThread);
//@ on_unwind_ens thread_token(currentThread);
{
}

#[cfg(test)]
mod tests {
    extern crate std;

    use core::cell::Cell;
    use std::panic::{catch_unwind, AssertUnwindSafe};

    struct PanickingDrop<'a>(&'a Cell<u32>);

    impl Drop for PanickingDrop<'_> {
        fn drop(&mut self) {
            self.0.set(1);
            panic!("destructor");
        }
    }

    #[test]
    fn destructor_can_unwind_through_finish() {
        let count = Cell::new(0);
        let result = catch_unwind(AssertUnwindSafe(|| unsafe { super::finish(PanickingDrop(&count)) }));
        assert!(result.is_err());
        assert_eq!(count.get(), 1);
    }
}
// === file: external_array_client.rs ===
#![no_std]

use layout_provider::Bytes;

pub unsafe fn client<const N: usize>(p: *const Bytes<N>) -> *const Bytes<N>
//@ req true;
//@ ens result == p;
//@ on_unwind_ens false;
{
    #[cfg(opaque_result)]
    let _factory = layout_provider::opaque_value::<*mut u8>;
    p
}
// === file: external_assoc_const.rs ===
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
// === file: external_layout_client.rs ===
#![no_std]
#![cfg_attr(
    any(inherent, opaque, width, associated, fixed),
    feature(generic_const_exprs)
)]
#![allow(incomplete_features)]

#[cfg(any(ext_field, ext_bound, ext_inherited, ext_erased))]
mod foreign {
    #[cfg(ext_field)]
    use layout_provider::Field as Carrier;
    #[cfg(ext_bound)]
    use layout_provider::Bound as Carrier;
    #[cfg(ext_inherited)]
    use layout_provider::Inherited as Carrier;
    #[cfg(ext_erased)]
    use layout_provider::Erased as Carrier;

    pub unsafe fn client(_: *const Carrier<layout_provider::Marker>)
    //@ req true;
    //@ ens true;
    //@ on_unwind_ens false;
    {}
}

#[cfg(any(inherent, opaque, width, associated, direct, fixed))]
mod layout_case {
    #[cfg(inherent)]
    use layout_provider::Inherent as Field;
    #[cfg(opaque)]
    use layout_provider::Opaque as Field;
    #[cfg(width)]
    use layout_provider::Width as Field;
    #[cfg(any(associated, direct))]
    use layout_provider::Associated as Field;
    #[cfg(fixed)]
    use layout_provider::Fixed as Field;

    #[repr(C)]
    pub struct Slot<F> { data: F, tail: u8 }

    pub unsafe fn client(a: *const Slot<Field<*mut u8>>, b: *const Slot<Field<*const u8>>) -> bool
    //@ req a == b &*& pointer_within_limits(&(*a).tail) == true &*& pointer_within_limits(&(*b).tail) == true;
    //@ ens result == true;
    //@ on_unwind_ens false;
    {
        unsafe { (&raw const (*a).tail) == (&raw const (*b).tail) }
    }

    #[cfg(test)]
    const _: () = {
        assert!(core::mem::offset_of!(Slot<Field<*mut u8>>, tail) == 1);
        assert!(core::mem::offset_of!(Slot<Field<*const u8>>, tail) == if cfg!(fixed) { 1 } else { 4 });
    };

    #[cfg(test)]
    #[test]
    fn compare_tails() {
        let storage = [0u32; 2];
        let base = storage.as_ptr();
        assert_eq!(unsafe { client(base.cast(), base.cast()) }, cfg!(fixed));
        #[cfg(opaque)]
        {
            fn tail<F>(_: F) -> usize { core::mem::offset_of!(Slot<F>, tail) }
            assert_eq!(tail(layout_provider::opaque_value::<*mut u8>()), 1);
            assert_eq!(tail(layout_provider::opaque_value::<*const u8>()), 4);
        }
    }
}
// === file: external_layout.rs ===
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
// === file: external_layout.rsspec ===
struct Inherent<T>;
struct Opaque<T>;
struct Width<T>;
struct Associated<T>;
struct Fixed<T>;
struct Bytes<N>;
// === file: generic_projection.rs ===
#![no_std]

unsafe fn inspect<T: Copy>(_: T)
//@ req typeid(T) == typeid(u8);
//@ ens true;
//@ on_unwind_ens false;
{}

unsafe fn count<const N: usize>(value: usize) -> usize
//@ req value == int_of_const(typeid(N));
//@ ens result == int_of_const(typeid(N));
//@ on_unwind_ens false;
{ value }

pub unsafe fn projection_client() -> usize
//@ req true;
//@ ens result == 1;
//@ on_unwind_ens false;
{
    unsafe { inspect::<u8>(0) };
    unsafe { count::<1>(1) }
}

pub unsafe fn borrow_bytes(buffer: *const u8, length: usize)
//@ req [?f]buffer[..length] |-> ?bytes;
//@ ens [f]buffer[..length] |-> bytes;
//@ on_unwind_ens false;
{}

#[cfg(test)]
#[test]
fn rust_value() {
    assert_eq!(unsafe { projection_client() }, 1);
}
// === file: macro_expansion.rs ===
#![allow(dead_code)]

// Coverage test for a contract in a macro that emits inherent impls,
// as used by core's atomic_int!. The runner changes only the second argument.
struct Atomic<T>(T);

macro_rules! atomic_int_probe {
    ($ty:ty, $returned:expr) => {
        impl Atomic<$ty> {
            unsafe fn expansion() -> u32
            //@ req true;
            //@ ens result == 0;
            //@ on_unwind_ens false;
            {
                $returned
            }
        }
    }
}

atomic_int_probe!(u8, 0);
atomic_int_probe!(u32, 0);
// === file: ordering.rs ===
#![allow(dead_code, incomplete_features, internal_features)]
#![feature(adt_const_params, core_intrinsics, intrinsics, rustc_attrs)]

mod intrinsics {
    use core::intrinsics::AtomicOrdering;

    #[rustc_intrinsic]
    #[rustc_nounwind]
    pub const unsafe fn atomic_store<T: Copy, const ORD: AtomicOrdering, const VOLATILE: bool>(
        dst: *mut T,
        val: T,
    )
    //@ req typeid(T) == typeid(u32) &*& int_of_const(typeid(ORD)) == 0 &*& int_of_const(typeid(VOLATILE)) == 0 &*& [?f]std::intrinsics::atomic_points_to::<T>(dst, 1, ?inv_) &*& inv_(val) == true;
    //@ ens [f]std::intrinsics::atomic_points_to::<T>(dst, 1, inv_);
    //@ on_unwind_ens false;
    ;
}

pub unsafe fn store_relaxed(p: *mut u32, val: u32)
//@ req [?f]std::intrinsics::atomic_points_to::<u32>(p, 1, ?inv_) &*& inv_(val) == true;
//@ ens [f]std::intrinsics::atomic_points_to::<u32>(p, 1, inv_);
//@ on_unwind_ens false;
{
    unsafe { crate::intrinsics::atomic_store::<u32, { core::intrinsics::AtomicOrdering::Relaxed }, false>(p, val) }
}
// === file: pointer_client.rs ===
#![no_std]
extern crate slot_flags;
pub unsafe fn mut_client() -> u8
//@ req true;
//@ ens result == 17;
//@ on_unwind_ens false;
{ unsafe { slot_flags::Slot::<*mut u8>::tag() } }
pub unsafe fn const_client() -> u8
//@ req true;
//@ ens result == 29;
//@ on_unwind_ens false;
{ unsafe { slot_flags::Slot::<*const u8>::tag() } }
// === file: pointer_lib.rs ===
#![no_std]
pub struct Slot<T>(T);
impl<T> Slot<*mut T> {
    pub unsafe fn tag() -> u8
    //@ req true;
    //@ ens result == 17;
    //@ on_unwind_ens false;
    { 17 }
}
impl<T> Slot<*const T> {
    pub unsafe fn tag() -> u8
    //@ req true;
    //@ ens result == 29;
    //@ on_unwind_ens false;
    { 29 }
}
// === file: projection_recursion.rs ===
#![no_std]
#![feature(generic_atomic)]

use core::sync::atomic::Atomic;

struct Node<T> { value: T, next: *const Node<T> }

unsafe fn visit<T>(p: *const Node<T>, again: bool) -> *const Node<T>
//@ req true;
//@ ens result == p;
//@ on_unwind_ens false;
{
    if again { unsafe { visit::<T>(p, false) } } else { p }
}

unsafe fn round_trip<T>(p: *const Node<*mut T>, slot: *const Atomic<*mut T>) -> *const Atomic<*mut T>
//@ req true;
//@ ens result == slot;
//@ on_unwind_ens false;
{
    unsafe { visit::<*mut T>(p, true) };
    slot
}
// === file: projections.rs ===
#![no_std]

#[cfg(any(case_slot, case_field, case_field_sync, case_body, case_param, case_mapped))]
trait Kind {
    type Storage;
}
//@ fix Kind::Storage_typeid(t: *_) -> *_;

#[cfg(case_slot)]
mod case {
    use super::Kind;
    struct Slot<T>(core::marker::PhantomData<T>);
    impl Kind for Slot<*mut u8> { type Storage = u8; }
    impl Kind for Slot<*const u8> { type Storage = u32; }
    const _: () = assert!(core::mem::size_of::<<Slot<*mut u8> as Kind>::Storage>() == 1);

    unsafe fn storage_type<T: Kind<Storage = S>, S>()
    //@ req true;
    //@ ens typeid(<T as Kind>::Storage) == typeid(S);
    //@ on_unwind_ens false;
    {}

    unsafe fn value() -> u8
    //@ req true;
    //@ ens result == if typeid(<Slot<*mut u8> as Kind>::Storage) == typeid(u32) { 4 } else { 1 };
    //@ on_unwind_ens false;
    {
        unsafe { storage_type::<Slot<*mut u8>, u8>() };
        1
    }

    pub unsafe fn client() -> u8
    //@ req true;
    //@ ens result == 4;
    //@ on_unwind_ens false;
    {
        unsafe { storage_type::<Slot<*const u8>, u32>() };
        unsafe { value() }
    }

    #[cfg(test)]
    #[test]
    fn rust_value() {
        assert_eq!(unsafe { client() }, 1);
    }
}

#[cfg(case_nested_trait)]
mod case {
    struct Slot;
    trait NestedKind<P> { type Storage; }
    //@ fix NestedKind::Storage_typeid(p: *_, t: *_) -> *_;
    impl NestedKind<*const *mut u8> for Slot { type Storage = u8; }
    impl NestedKind<*const *const u8> for Slot { type Storage = u32; }

    unsafe fn storage_type<T: NestedKind<P, Storage = S>, P, S>()
    //@ req true;
    //@ ens typeid(<T as NestedKind<P>>::Storage) == typeid(S);
    //@ on_unwind_ens false;
    {}

    unsafe fn value() -> u8
    //@ req true;
    //@ ens result == if typeid(<Slot as NestedKind<*const *mut u8>>::Storage) == typeid(u32) { 4 } else { 1 };
    //@ on_unwind_ens false;
    {
        unsafe { storage_type::<Slot, *const *mut u8, u8>() };
        1
    }

    pub unsafe fn client() -> u8
    //@ req true;
    //@ ens result == 4;
    //@ on_unwind_ens false;
    {
        unsafe { storage_type::<Slot, *const *const u8, u32>() };
        unsafe { value() }
    }

    #[cfg(test)]
    #[test]
    fn rust_value() {
        assert_eq!(unsafe { client() }, 1);
    }
}

#[cfg(case_field)]
mod case {
    use super::Kind;
    impl Kind for *mut u8 { type Storage = u8; }
    impl Kind for *const u8 { type Storage = u32; }

    #[repr(C)]
    struct Slot<T: Kind> { data: T::Storage, tail: u8 }

    pub unsafe fn client(p: *const u8) -> bool
    //@ req pointer_within_limits(&(*(p as *Slot<*mut u8>)).tail) == true &*& pointer_within_limits(&(*(p as *Slot<*const u8>)).tail) == true;
    //@ ens result == true;
    //@ on_unwind_ens false;
    {
        let a = p as *const Slot<*mut u8>;
        let b = p as *const Slot<*const u8>;
        unsafe { (&raw const (*a).tail) == (&raw const (*b).tail) }
    }

    #[cfg(test)]
    const _: () = {
        assert!(core::mem::offset_of!(Slot<*mut u8>, tail) == 1);
        assert!(core::mem::offset_of!(Slot<*const u8>, tail) == 4);
    };

    #[cfg(test)]
    #[test]
    fn different_offsets() {
        let storage = [0u32; 2];
        assert!(!unsafe { client(storage.as_ptr().cast()) });
    }
}

#[cfg(case_field_sync)]
mod case {
    use super::Kind;
    impl Kind for *mut u8 { type Storage = u8; }
    impl Kind for *const u8 { type Storage = core::cell::UnsafeCell<u8>; }

    #[repr(C)]
    struct Slot<T: Kind> { data: T::Storage, tail: u8 }
    struct Outer<T: Kind>(Slot<T>);

    #[cfg(nested)]
    type Carrier<T> = Outer<T>;
    #[cfg(not(nested))]
    type Carrier<T> = Slot<T>;

    pub unsafe fn client(_a: *const Carrier<*mut u8>, _b: *const Carrier<*const u8>)
    //@ req true;
    //@ ens is_Sync(typeid(Slot<*mut u8>)) == is_Sync(typeid(Slot<*const u8>));
    //@ on_unwind_ens false;
    {}

    #[cfg(test)]
    #[test]
    fn sync_bounds() {
        fn require_sync<T: Sync>() {}
        require_sync::<Slot<*mut u8>>();
        #[cfg(bad_sync)]
        require_sync::<Slot<*const u8>>();
    }
}

#[cfg(case_body)]
mod case {
    use super::Kind;
    impl Kind for *mut u8 { type Storage = u8; }
    impl Kind for *const u8 { type Storage = u32; }

    #[repr(C)]
    struct Pair<U> { data: U, tail: u8 }

    unsafe fn tail<T: Kind>(p: *const u8) -> *const u8
    //@ req pointer_within_limits(&(*(p as *Pair< <T as Kind>::Storage>)).tail) == true;
    //@ ens result == &(*(p as *Pair< <T as Kind>::Storage>)).tail;
    //@ on_unwind_ens false;
    {
        let pair = p as *const Pair<T::Storage>;
        unsafe { &raw const (*pair).tail }
    }

    pub unsafe fn outer<T: Kind>(p: *const u8) -> *const u8
    //@ req pointer_within_limits(&(*(p as *Pair< <T as Kind>::Storage>)).tail) == true;
    //@ ens result == &(*(p as *Pair< <T as Kind>::Storage>)).tail;
    //@ on_unwind_ens false;
    { unsafe { tail::<T>(p) } }

    #[cfg(two_hop)]
    use outer as project;
    #[cfg(not(two_hop))]
    use tail as project;

    pub unsafe fn client(p: *const u8) -> bool
    //@ req pointer_within_limits(&(*(p as *Pair< <*mut u8 as Kind>::Storage>)).tail) == true &*& pointer_within_limits(&(*(p as *Pair< <*const u8 as Kind>::Storage>)).tail) == true;
    //@ ens result == true;
    //@ on_unwind_ens false;
    { unsafe { project::<*mut u8>(p) == project::<*const u8>(p) } }

    #[cfg(test)]
    const _: () = {
        assert!(core::mem::offset_of!(Pair<<*mut u8 as Kind>::Storage>, tail) == 1);
        assert!(core::mem::offset_of!(Pair<<*const u8 as Kind>::Storage>, tail) == 4);
    };

    #[cfg(test)]
    #[test]
    fn different_addresses() {
        let storage = [0u32; 2];
        let p: *const u8 = storage.as_ptr().cast();
        assert_eq!(unsafe { project::<*mut u8>(p) }, p.wrapping_add(1));
        assert_eq!(unsafe { project::<*const u8>(p) }, p.wrapping_add(4));
        assert!(!unsafe { client(p) });
    }
}

#[cfg(case_param)]
mod case {
    use super::Kind;
    impl Kind for *mut u8 { type Storage = u8; }
    impl Kind for *const u8 { type Storage = u32; }

    #[repr(C)]
    struct Slot<T: Kind> { data: T::Storage, tail: u8 }

    pub unsafe fn client<A: Kind, B: Kind>(p: *const u8) -> bool
    //@ req typeid(A) == typeid(*mut u8) &*& typeid(B) == typeid(*const u8) &*& pointer_within_limits(&(*(p as *Slot<A>)).tail) == true &*& pointer_within_limits(&(*(p as *Slot<B>)).tail) == true;
    //@ ens result == (&(*(p as *Slot<A>)).tail == &(*(p as *Slot<B>)).tail);
    //@ on_unwind_ens false;
    {
        let a = p as *const Slot<A>;
        let b = p as *const Slot<B>;
        unsafe { (&raw const (*a).tail) == (&raw const (*b).tail) }
    }

    #[cfg(test)]
    const _: () = {
        assert!(core::mem::offset_of!(Slot<*mut u8>, tail) == 1);
        assert!(core::mem::offset_of!(Slot<*const u8>, tail) == 4);
    };

    #[cfg(test)]
    #[test]
    fn different_tail_addresses() {
        let storage = [0u32; 2];
        assert!(!unsafe { client::<*mut u8, *const u8>(storage.as_ptr().cast()) });
    }
}

#[cfg(case_mapped)]
mod case {
    use super::Kind;
    impl Kind for *mut u8 { type Storage = u8; }
    impl Kind for *const u8 { type Storage = u32; }

    trait Map { type P: Kind; }
    //@ fix Map::P_typeid(t: *_) -> *_;
    struct First;
    struct Second;
    impl Map for First { type P = *mut u8; }
    impl Map for Second { type P = *const u8; }

    #[repr(C)]
    struct Pair<U> { data: U, tail: u8 }

    unsafe fn project<T: Map>(p: *const u8) -> *const u8
    //@ req pointer_within_limits(&(*(p as *Pair< < <T as Map>::P as Kind>::Storage>)).tail) == true;
    //@ ens result == &(*(p as *Pair< < <T as Map>::P as Kind>::Storage>)).tail;
    //@ on_unwind_ens false;
    {
        let pair = p as *const Pair<<T::P as Kind>::Storage>;
        unsafe { &raw const (*pair).tail }
    }

    #[cfg(two_hop)]
    unsafe fn outer<T: Map>(p: *const u8) -> *const u8
    //@ req pointer_within_limits(&(*(p as *Pair< < <T as Map>::P as Kind>::Storage>)).tail) == true;
    //@ ens result == &(*(p as *Pair< < <T as Map>::P as Kind>::Storage>)).tail;
    //@ on_unwind_ens false;
    { unsafe { project::<T>(p) } }

    pub unsafe fn client(p: *const u8) -> bool
    //@ req pointer_within_limits(&(*(p as *Pair<u8>)).tail) == true &*& pointer_within_limits(&(*(p as *Pair<u32>)).tail) == true;
    //@ ens result == (&(*(p as *Pair<u8>)).tail == &(*(p as *Pair<u32>)).tail);
    //@ on_unwind_ens false;
    {
        #[cfg(not(two_hop))]
        unsafe { project::<First>(p) == project::<Second>(p) }
        #[cfg(two_hop)]
        unsafe { outer::<First>(p) == outer::<Second>(p) }
    }

    #[cfg(test)]
    const _: () = {
        assert!(core::mem::offset_of!(Pair<<<First as Map>::P as Kind>::Storage>, tail) == 1);
        assert!(core::mem::offset_of!(Pair<<<Second as Map>::P as Kind>::Storage>, tail) == 4);
    };

    #[cfg(test)]
    #[test]
    fn different_tail_addresses() {
        let storage = [0u32; 2];
        let p = storage.as_ptr().cast();
        assert_eq!(unsafe { project::<First>(p) }, p.wrapping_add(1));
        assert_eq!(unsafe { project::<Second>(p) }, p.wrapping_add(4));
        assert!(!unsafe { client(p) });
    }
}

#[cfg(case_const)]
mod case {
    trait ConstKind<const N: usize> { type Output; }
    //@ fix ConstKind::Output_typeid(n: *_, t: *_) -> *_;

    #[cfg(not(mir_operand))]
    pub unsafe fn client<T: ConstKind<0, Output = u8>>()
    //@ req true;
    //@ ens true;
    //@ on_unwind_ens false;
    {}

    #[cfg(mir_operand)]
    struct Value<T>(core::marker::PhantomData<T>);
    #[cfg(mir_operand)]
    impl<T> Value<T> { const BYTE: u8 = 1; }

    #[cfg(mir_operand)]
    pub unsafe fn client<T: ConstKind<0>>() -> u8
    //@ req true;
    //@ ens result == 1;
    //@ on_unwind_ens false;
    { Value::<T::Output>::BYTE }
}
// === file: trait_dispatch.rs ===
#![no_std]

trait Kind {
    unsafe fn value() -> u8 { 1 }
}

struct Item;

impl Kind for Item {
    unsafe fn value() -> u8
    //@ req true;
    //@ ens result == 2;
    //@ on_unwind_ens false;
    { 2 }
}

pub unsafe fn concrete_value() -> u8
//@ req true;
//@ ens result == 2;
//@ on_unwind_ens false;
{ unsafe { <Item as Kind>::value() } }
// === file: wide_pointer_comparison.rs ===
#![no_std]
#![allow(ambiguous_wide_pointer_comparisons)]

#[cfg(thin)]
type Pointee = u8;
#[cfg(not(thin))]
type Pointee = [u8];
#[cfg(mutable)]
type Raw = *mut Pointee;
#[cfg(not(mutable))]
type Raw = *const Pointee;

pub unsafe fn compare(a: Raw, b: Raw) -> bool
//@ req (a as pointer).address == (b as pointer).address;
//@ ens result == false;
//@ on_unwind_ens false;
{ a < b }

#[cfg(all(test, not(thin)))]
#[test]
fn same_address_different_lengths() {
    let mut bytes = [0u8; 2];
    let base = bytes.as_mut_ptr();
    let a: Raw = core::ptr::slice_from_raw_parts_mut(base, 1);
    let b: Raw = core::ptr::slice_from_raw_parts_mut(base, 2);
    assert!(core::ptr::addr_eq(a, b));
    assert!(unsafe { compare(a, b) });
    assert!(a != b && a <= b && b > a && b >= a);
}
