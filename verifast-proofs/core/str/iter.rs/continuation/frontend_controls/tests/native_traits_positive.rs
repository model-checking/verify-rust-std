#![allow(dead_code)]
trait Family { type Item<'a>; }
struct Wrap<'a, P: Family> { value: P::Item<'a> }
struct Byte;
impl Family for Byte { type Item<'a> = u8; }
struct Interior;
impl Family for Interior { type Item<'a> = std::cell::Cell<u8>; }
fn needs_send<T: Send>() {}
fn needs_sync<T: Sync>() {}
fn main() {
    needs_send::<Wrap<'static, Byte>>();
    needs_sync::<Wrap<'static, Byte>>();
    needs_send::<Wrap<'static, Interior>>();
}
