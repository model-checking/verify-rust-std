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
