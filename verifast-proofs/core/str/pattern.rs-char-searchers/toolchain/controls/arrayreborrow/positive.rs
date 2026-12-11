unsafe fn primitive_identity<T>(x: *const T) -> *const T
//@ req [_](<T>.share)(?k, ?t, x) &*& [?q]lifetime_token(k);
//@ ens [_](<T>.share)(k, t, x) &*& [q]lifetime_token(k) &*& result == x;
//@ on_unwind_ens false;
{ x }
fn array_len<'a, const N: usize>(x: &mut &'a [u8; N]) -> usize
{ x.len() }
fn main() {}
