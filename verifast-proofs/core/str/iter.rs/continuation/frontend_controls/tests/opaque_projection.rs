#![allow(dead_code)]
pub trait Family { type Item<'a>; }
pub struct Wrap<'a, P: Family> { value: P::Item<'a> }
/*@
lem projection_send<'a, P>()
    req is_Send(typeid(Wrap<'a, P>)) == true;
    ens is_Send(typeid(<P as Family<'a>>::Item)) == true;
{}
lem projection_sync<'a, P>()
    req is_Sync(typeid(Wrap<'a, P>)) == true;
    ens is_Sync(typeid(<P as Family<'a>>::Item)) == true;
{}
@*/
fn main() {}
