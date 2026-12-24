#![allow(dead_code)]

pub enum IntErrorKind {Empty,InvalidDigit,PosOverflow,NegOverflow,Zero,NotAPowerOfTwo}
pub struct TryFromIntError(IntErrorKind);

pub unsafe fn source_usize_from_u8(small:u8)->usize
 
 
 
{
    debug_assert!(<usize>::MIN as i128 <= <u8>::MIN as i128);
    debug_assert!(<u8>::MAX as u128 <= <usize>::MAX as u128);
    small as usize
}

pub unsafe fn source_u8_into_usize(value:u8)->usize
 
 
 
{
    source_usize_from_u8(value)
}

pub unsafe fn source_u8_try_from_usize(u:usize)->Result<u8,TryFromIntError>
 
 
 
{
    if u > (<u8>::MAX as usize) {
        Err(TryFromIntError(IntErrorKind::PosOverflow))
    } else {
        Ok(u as u8)
    }
}

pub unsafe fn source_usize_try_into_u8(value:usize)->Result<u8,TryFromIntError>
 
 
 
{
    source_u8_try_from_usize(value)
}
fn main() {}
