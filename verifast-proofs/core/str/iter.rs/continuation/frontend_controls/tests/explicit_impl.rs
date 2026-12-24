#![allow(dead_code)]
pub trait Family { type Item<'a>; }
pub struct Wrap<'a, P: Family> { value: P::Item<'a> }
// A sound explicit implementation, conditional on the actual field.
unsafe impl<'a, P: Family> Send for Wrap<'a, P> where P::Item<'a>: Send {}
/*@
lem explicit_impl_no_generated_bridge<'a, P>()
    req is_Send(typeid(Wrap<'a, P>)) == true;
    ens is_Send(typeid(<P as Family<'a>>::Item)) == true;
{}
@*/
fn main() {}
