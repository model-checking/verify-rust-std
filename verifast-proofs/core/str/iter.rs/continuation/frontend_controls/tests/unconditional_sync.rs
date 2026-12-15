#![allow(dead_code)]
pub trait Family { type Item<'a>; }
pub struct Wrap<'a, P: Family> { value: P::Item<'a> }
/*@
lem no_unconditional_sync<'a, P>()
    req true;
    ens is_Sync(typeid(Wrap<'a, P>)) == true;
{}
@*/
fn main() {}
