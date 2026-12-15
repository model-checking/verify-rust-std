#![allow(dead_code, unused_variables, non_snake_case)]
struct Guard(*mut u32);
impl Drop for Guard {
    fn drop(&mut self) { unsafe { *self.0 = (*self.0).wrapping_add(1); } }
}
fn call_cleanup(p: *mut u32, callback: fn()) {
    nested__VeriFast_wrapper(callback);
    let guard = Guard(p);
    drop(guard);
}
fn drop_cleanup(p: *mut u32, q: *mut u32) {
    let first = Guard(p);
    { let second = Guard(q); }
}
fn assert_cleanup(p: *mut u32, values: &[u8], i: usize) -> u8 {
    let guard = Guard(p);
    let result = values[i];
    drop(guard);
    result
}
fn callback_choice(first: fn(u8) -> u8, second: fn(u8) -> u8, x: u8) -> u8 {
    first(x)
}

fn immutable_reference(x: u64) -> u64 { let y = x; let r = &y; *r }
fn native_mutability(x: u64) -> u64 { let mut y = x; y = y.wrapping_add(1); y }
fn reference_operand(callback: fn(&mut u64), first: &mut u64, second: &mut u64) { callback(first); }

fn invoke__VeriFast_wrapper(callback: fn()) { callback(); }
fn nested__VeriFast_wrapper(callback: fn()) { invoke__VeriFast_wrapper(callback); }
