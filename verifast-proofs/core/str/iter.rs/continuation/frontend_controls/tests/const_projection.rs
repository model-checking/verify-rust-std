#![allow(dead_code)]
pub trait Family<const N: usize> { type Item; }
pub struct Wrap<P: Family<1>> { value: <P as Family<1>>::Item }
fn main() {}
