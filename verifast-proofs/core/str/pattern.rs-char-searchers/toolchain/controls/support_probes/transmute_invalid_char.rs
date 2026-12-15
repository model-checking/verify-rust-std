pub unsafe fn invalid(x:u32)->char
//@ req true;
//@ ens true;
{ core::mem::transmute::<u32,char>(x) }
fn main() {}
