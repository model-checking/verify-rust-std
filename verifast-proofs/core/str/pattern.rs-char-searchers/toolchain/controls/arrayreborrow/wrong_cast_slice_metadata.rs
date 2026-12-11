#![feature(ptr_cast_slice)]
unsafe fn source_cast<T>(p:*const T, n:usize)->*const [T]
//@ req true;
//@ ens result as *T == p &*& result.len() == n + 1;
//@ on_unwind_ens false;
{ p.cast_slice(n) }
fn main() {}
