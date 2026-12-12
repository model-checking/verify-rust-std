/*@
lem array_fbc_roundtrip<T,N>(p:*[T;N])
  req *p |-> ?v &*& <[T;N]>.own(?t,v);
  ens *p |-> ?v1 &*& <[T;N]>.own(t,v1);
{
  close Array_full_borrow_content::<T,N>(t,p)();
  open Array_full_borrow_content::<T,N>(t,p)();
}
@*/
fn main() {}
