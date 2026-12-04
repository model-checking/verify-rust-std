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
