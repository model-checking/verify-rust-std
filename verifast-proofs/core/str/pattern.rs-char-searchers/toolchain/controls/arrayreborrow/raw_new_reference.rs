unsafe fn raw_create<'a, T, const N: usize>(p: *mut [T; N]) -> &'a [T; N]
//@ req [_]Array_share::<T, N>()('a, currentThread, p) &*& lifetime_token('a);
//@ ens [_]Array_share::<T, N>()('a, currentThread, p) &*& lifetime_token('a);
//@ on_unwind_ens false;
{ unsafe { &*p } }
fn main() {}
