#![no_std]

use core::ptr::NonNull;
use core::sync::atomic::AtomicUsize;

static FIRST: AtomicUsize = AtomicUsize::new(1);
static SECOND: AtomicUsize = AtomicUsize::new(1);

pub fn same_static() -> bool
/*@ req thread_token(?t); @*/
/*@ ens thread_token(t) &*& result == true; @*/
/*@ on_unwind_ens false; @*/
{
    let a = NonNull::from(&FIRST);
    let b = NonNull::from(&FIRST);
    /*@ assert [_]std::verifast::local_static_origin::<std::sync::atomic::AtomicUsize>("FIRST", b.as_ptr()); @*/
    /*@ leak <&'static std::sync::atomic::AtomicUsize>.own(t, a.as_ptr()); @*/
    /*@ leak <&'static std::sync::atomic::AtomicUsize>.own(t, b.as_ptr()); @*/
    a.as_ptr() as usize == b.as_ptr() as usize
}

unsafe fn convert<'a, T: ?Sized>(x: &'a T) -> NonNull<T>
/*@ req (x as pointer).address != 0 &*& pointer_within_limits(x) == true; @*/
/*@ ens result.as_ptr() as pointer == x as pointer; @*/
/*@ on_unwind_ens false; @*/
{ NonNull::from(x) }
