#![allow(dead_code)]
pub trait Family { type Item; }
pub struct Provider {}
impl Family for Provider { type Item = std::cell::UnsafeCell<u8>; }
pub struct Wrap<P: Family> { value: P::Item }
fn main() {}
