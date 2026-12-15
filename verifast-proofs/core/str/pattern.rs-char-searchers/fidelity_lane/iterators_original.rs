#![allow(dead_code)]
use core::slice;
#[path="allowed_validations/included.rs"]
mod foundation_validations;
use foundation_validations::{next_code_point,next_code_point_reverse};

pub struct Chars<'a> {
    pub(crate) iter: slice::Iter<'a,u8>,
}

pub struct CharIndices<'a> {
    pub(crate) front_offset: usize,
    pub(crate) iter: Chars<'a>,
}

impl<'a> Chars<'a> {
    pub unsafe fn next(&mut self) -> Option<char>
     
     
     
    {

         
         
        unsafe { next_code_point(&mut self.iter).map(|ch| char::from_u32_unchecked(ch)) }
    
}

    pub unsafe fn next_back(&mut self) -> Option<char>
     
     
     
    {

         
         
        unsafe { next_code_point_reverse(&mut self.iter).map(|ch| char::from_u32_unchecked(ch)) }
    
}
}


impl<'a> CharIndices<'a> {
    pub unsafe fn next(&mut self) -> Option<(usize,char)>
     
     
     
    {

        let pre_len = self.iter.iter.len();
        match self.iter.next() {
            None => None,
            Some(ch) => {
                let index = self.front_offset;
                let len = self.iter.iter.len();
                self.front_offset += pre_len - len;
                Some((index, ch))
            }
        }
    
}

    pub unsafe fn next_back(&mut self) -> Option<(usize,char)>
     
     
     
    {

        self.iter.next_back().map(|ch| {
            let index = self.front_offset + self.iter.iter.len();
            (index, ch)
        })
    
}
}


pub unsafe fn source_str_chars<'a>(haystack: &'a str) -> Chars<'a>
 
 
 
{

        Chars { iter: haystack.as_bytes().iter() }
    
}

pub unsafe fn source_str_char_indices<'a>(haystack: &'a str) -> CharIndices<'a>
 
 
 
{

        CharIndices { front_offset: 0, iter: source_str_chars(haystack) }
    
}
fn main() {}
