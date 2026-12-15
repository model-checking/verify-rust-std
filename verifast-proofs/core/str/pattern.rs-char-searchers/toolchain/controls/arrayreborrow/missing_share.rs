unsafe fn array_len<'a, const N: usize>(x: &mut &'a [u8; N]) -> usize
//@ req *x |-> ?v;
//@ ens *x |-> v;
//@ on_unwind_ens false;
{ x.len() }
fn main() {}
