fn owned<T,const N:usize>(a:[T;N])->[T;N] { a }
fn borrowed<T,const N:usize>(a:&mut [T;N]) {}
fn named<'a,T,const N:usize>(a:&'a mut [T;N]) {
  //@ leak full_borrow(_, _);
}
fn shared<'a,T,const N:usize>(a:&'a [T;N])->&'a [T;N] { a }
fn main() {}
