unsafe fn generic_array_unsize<T, const N: usize>(p:*const [T;N])->*const [T]
//@ req true;
//@ ens result as *T == p as *T &*& result.len() == int_of_const(typeid(N)) + 1;
//@ on_unwind_ens false;
{ p as *const [T] }
unsafe fn literal_array_unsize<T>(p:*const [T;3])->*const [T]
//@ req true;
//@ ens result as *T == p as *T &*& result.len() == 3;
//@ on_unwind_ens false;
{ p as *const [T] }
fn main() {}
