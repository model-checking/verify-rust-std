#![allow(dead_code)]
pub struct Plain { value: u8 }
/*@
lem plain_traits()
    req true;
    ens is_Send(typeid(Plain)) == true &*& is_Sync(typeid(Plain)) == true;
{}
@*/
fn main() {}
