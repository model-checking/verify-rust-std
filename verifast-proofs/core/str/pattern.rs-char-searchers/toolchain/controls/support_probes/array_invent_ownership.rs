unsafe fn invent<T,const N:usize>(a:[T;N])->[T;N]
//@ req true;
//@ ens <[T;N]>.own(currentThread,result);
{ a }
fn main() {}
