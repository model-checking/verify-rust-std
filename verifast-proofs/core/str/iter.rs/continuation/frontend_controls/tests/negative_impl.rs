#![feature(negative_impls)]
#![allow(dead_code)]
pub trait Family { type Item<'a>; }
pub struct Wrap<'a, P: Family> { value: P::Item<'a> }
impl<'a, P: Family> !Send for Wrap<'a, P> {}
/*@
lem no_unconditional_send<'a, P>()
    req true;
    ens is_Send(typeid(Wrap<'a, P>)) == true;
{}
@*/
fn main() {}
