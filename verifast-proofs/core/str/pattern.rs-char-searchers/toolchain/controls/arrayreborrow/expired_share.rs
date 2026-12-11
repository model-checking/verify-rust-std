unsafe fn array_len<'a, const N: usize>(x: &mut &'a [u8; N]) -> usize
//@ req *x |-> ?v &*& [_]Array_share::<u8, N>()(?k, currentThread, v) &*& [_]lifetime_dead_token(k);
//@ ens *x |-> v &*& [_]Array_share::<u8, N>()(k, currentThread, v) &*& [_]lifetime_dead_token(k);
//@ on_unwind_ens false;
{ x.len() }
fn main() {}
