#![allow(dead_code)]
pub trait Family { type Item<'a>; }
pub struct Wrap<'a, P: Family> { value: P::Item<'a> }
pub struct Nested<'a, P: Family> { inner: Wrap<'a, P> }
/*@
lem nested_send<'a, P>()
    req is_Send(typeid(Nested<'a, P>)) == true;
    ens is_Send(typeid(<P as Family<'a>>::Item)) == true;
{}
lem nested_sync<'a, P>()
    req is_Sync(typeid(Nested<'a, P>)) == true;
    ens is_Sync(typeid(<P as Family<'a>>::Item)) == true;
{}
@*/
fn main() {}
