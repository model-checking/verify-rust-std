unsafe fn array_len<'a, const N: usize>(x: &mut &'a [u8; N]) -> usize
//@ req *x |-> ?v &*& [_]Array_share::<u8, N>()('a, currentThread, v);
//@ ens *x |-> v &*& [_]Array_share::<u8, N>()('a, currentThread, v);
//@ on_unwind_ens false;
{ x.len() }
fn main() {}
