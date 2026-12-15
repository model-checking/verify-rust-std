#![allow(dead_code)]

use core::slice;
use core::mem;

pub const unsafe fn from_utf8_unchecked(v: &[u8]) -> &str
 
 
 
{
    unsafe { mem::transmute(v) }
}


 
 
pub struct Chars<'a> {
    pub(crate) iter: slice::Iter<'a, u8>,
}

pub struct CharIndices<'a> {
    pub(crate) front_offset: usize,
    pub(crate) iter: Chars<'a>,
}

impl<'a> Chars<'a> {
    pub unsafe fn as_str(&self) -> &'a str
     
     
     
    {

         
        unsafe { from_utf8_unchecked(self.iter.as_slice()) }
    
}


}

impl<'a> CharIndices<'a> {
    pub unsafe fn as_str(&self) -> &'a str
     
     
     
    {

        self.iter.as_str()
    
}

    pub unsafe fn offset(&self) -> usize
     
     
     
    {
        self.front_offset
    }


}



pub unsafe fn chars_length_substitution<'a>(p: *const Chars<'a>) -> usize
 
 
 
{
         
         
         
         
        let original = (*p).iter.len();
         
         
         
         
         
        let replacement = (*p).as_str().len();
         
        assert!(original == replacement);
        replacement
}

pub unsafe fn char_indices_length_substitution<'a>(p: *const CharIndices<'a>) -> usize
 
 
 
{
         
         
         
         
        let original = (*p).iter.iter.len();
         
         
         
         
         
        let replacement = (*p).as_str().len();
         
        assert!(original == replacement);
        replacement
}

fn main() {}
