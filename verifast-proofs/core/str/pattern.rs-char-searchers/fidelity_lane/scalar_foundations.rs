#![allow(dead_code)]
use core::fmt;

const MAX_ONE_B: u32 = 0x80;
const MAX_TWO_B: u32 = 0x800;
const MAX_THREE_B: u32 = 0x10000;

const fn len_utf8(code:u32) -> usize
//@ req true;
//@ ens result == char_len_utf8(code as char);
//@ on_unwind_ens false;
{
    match code {
        ..MAX_ONE_B => 1,
        ..MAX_TWO_B => 2,
        ..MAX_THREE_B => 3,
        _ => 4,
    }
}

pub const unsafe fn source_char_len_utf8(value: char) -> usize
//@ req true;
//@ ens result == char_len_utf8(value);
//@ on_unwind_ens false;
{
    len_utf8(value as u32)
}

// Only the Ok branch is claimed. Both panic helpers have false preconditions,
// and their proof obligation is discharged as unreachable; no error behavior is claimed.
pub unsafe fn source_result_expect<T,E:fmt::Debug>(value:Result<T,E>,msg:&str)->T
//@ req value == std::result::Result::Ok(?v);
//@ ens result == v;
//@ on_unwind_ens false;
{
    match value {
        Ok(t) => t,
        Err(e) => unwrap_failed(msg,e),
    }
}

unsafe fn unwrap_failed<T: fmt::Debug>(_msg:&str,_error:T)->!
//@ req false;
//@ ens false;
//@ on_unwind_ens false;
{
    core::hint::unreachable_unchecked()
}

fn main() {}
