// Impls of a specified trait fn for self types that are not structs, which keep the trait fn's promise
// (impl_spec_self_types.rs: impls that do not).

pub unsafe trait One {
    unsafe fn one() -> usize;
    //@ req true;
    //@ ens result == 1;
}

pub enum E {}
pub enum G<T> { A(T), B }
pub struct S { x: u8 }
pub type AliasS = S;

unsafe impl One for E {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 1;
    { 1 }
}

unsafe impl<T> One for G<T> {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 1;
    { 1 }
}

unsafe impl One for AliasS {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 1;
    { 1 }
}

unsafe impl One for u8 {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 1;
    { 1 }
}

unsafe impl<'a> One for &'a u16 {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 1;
    { 1 }
}

unsafe impl One for *mut u8 {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 1;
    { 1 }
}

unsafe impl One for [u8; 4] {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 1;
    { 1 }
}

unsafe impl One for [u8] {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 1;
    { 1 }
}

unsafe impl One for (u8, u16) {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 1;
    { 1 }
}

unsafe fn generic<T: One + ?Sized>() -> usize
//@ req true;
//@ ens result == 1;
{
    T::one()
}

unsafe fn call() -> usize
//@ req true;
//@ ens result == 1;
{
    generic::<E>();
    generic::<(u8, u16)>();
    generic::<[u8; 4]>();
    generic::<*mut u8>()
}

pub unsafe trait Blanket {
    unsafe fn keep(&mut self) -> usize;
    //@ req *self |-> ?v;
    //@ ens *self |-> v &*& result == 1;
}

unsafe impl<T> Blanket for T {
    unsafe fn keep(&mut self) -> usize
    //@ req *self |-> ?v;
    //@ ens *self |-> v &*& result == 1;
    { 1 }
}

fn main() {}
