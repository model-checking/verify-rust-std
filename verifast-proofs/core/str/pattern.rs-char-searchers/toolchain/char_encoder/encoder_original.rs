#![allow(dead_code)]
const MAX_ONE_B:u32=0x80;
const MAX_TWO_B:u32=0x800;
const MAX_THREE_B:u32=0x10000;
const TAG_CONT:u8=0b1000_0000;
const TAG_TWO_B:u8=0b1100_0000;
const TAG_THREE_B:u8=0b1110_0000;
const TAG_FOUR_B:u8=0b1111_0000;

 

const fn len_utf8(code:u32)->usize
 
 
 
{
    match code {
        ..MAX_ONE_B => 1,
        ..MAX_TWO_B => 2,
        ..MAX_THREE_B => 3,
        _ => 4,
    }
}

pub const unsafe fn encode_utf8_raw_unchecked(code:u32,dst:*mut u8)
 
 
 
{
    let len = len_utf8(code);
    unsafe {
        if len == 1 {
            *dst = code as u8;
             
             
            return;
        }
        let last1 = (code >> 0 & 0x3F) as u8 | TAG_CONT;
        let last2 = (code >> 6 & 0x3F) as u8 | TAG_CONT;
        let last3 = (code >> 12 & 0x3F) as u8 | TAG_CONT;
        let last4 = (code >> 18 & 0x3F) as u8 | TAG_FOUR_B;
        if len == 2 {
            *dst = last2 | TAG_TWO_B;
            *dst.add(1) = last1;
             
             
            return;
        }
        if len == 3 {
            *dst = last3 | TAG_THREE_B;
            *dst.add(1) = last2;
            *dst.add(2) = last1;
             
             
            return;
        }
        *dst = last4;
        *dst.add(1) = last3;
        *dst.add(2) = last2;
        *dst.add(3) = last1;
         
         
    }
}
 
 
macro_rules! const_panic { ($msg:literal, $($rest:tt)*) => { panic!($msg) }; }

pub const unsafe fn from_utf8_unchecked_mut(v:&mut [u8])->&mut str
 
 
 
{ unsafe { &mut *(v as *mut [u8] as *mut str) } }

pub const unsafe fn encode_utf8_raw(code:u32,dst:&mut [u8])->&mut [u8]
 
 
 
{
    let len = len_utf8(code);
    if dst.len() < len {
        const_panic!(
            "encode_utf8: buffer does not have enough bytes to encode code point",
            "encode_utf8: need {len} bytes to encode U+{code:04X} but buffer has just {dst_len}",
            code: u32 = code,
            len: usize = len,
            dst_len: usize = dst.len(),
        );
    }

     
    unsafe { encode_utf8_raw_unchecked(code, dst.as_mut_ptr()) };

     
    unsafe { core::slice::from_raw_parts_mut(dst.as_mut_ptr(), len) }
}

pub const unsafe fn source_char_encode_utf8(value:char,dst:&mut [u8])->&mut str
 
 
 
{
     
    unsafe { from_utf8_unchecked_mut(encode_utf8_raw(value as u32, dst)) }
}

fn main() {}
