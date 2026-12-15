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
    /*@
    req *self |-> ?s0 &*& [?f](s0.iter.as_slice() as *u8)[..s0.iter.as_slice().len()] |-> ?bs &*& is_valid_utf8(bs) == true;
    @*/
    /*@
    ens [f](s0.iter.as_slice() as *u8)[..s0.iter.as_slice().len()] |-> bs &*& *self |-> ?s1 &*&
        match result {
            Option::None => bs == [] &*& s1.iter.as_slice() == s0.iter.as_slice(),
            Option::Some(c) => bs != [] &*& is_unicode_scalar_value(c) == true &*&
                char_utf8(c) == take(utf8_seq_len(head(bs)),bs) &*& char_len_utf8(c) == utf8_seq_len(head(bs)) &*&
                is_valid_utf8(drop(utf8_seq_len(head(bs)),bs)) == true &*& utf8_seq_len(head(bs)) <= s0.iter.as_slice().len() &*&
                s1.iter.as_slice() as *u8 == s0.iter.as_slice() as *u8 + utf8_seq_len(head(bs)) &*&
                s1.iter.as_slice().len() == s0.iter.as_slice().len() - utf8_seq_len(head(bs))
        };
    @*/
    //@ on_unwind_ens false;
    {
        //@ open_points_to(self);
        //@ std::slice::byte_iter_slice_Iter(s0.iter);
        let decoded = unsafe { next_code_point(&mut self.iter) };
        //@ assert (*self).iter |-> ?it1;
        //@ std::slice::byte_iter_slice_Iter(it1);
        //@ close_points_to(self,1);
        match decoded {
            None => None,
            Some(ch) => Some(unsafe { char::from_u32_unchecked(ch) })
        }
    }

    pub unsafe fn next_back(&mut self) -> Option<char>
    /*@
    req *self |-> ?s0 &*& [?f](s0.iter.as_slice() as *u8)[..s0.iter.as_slice().len()] |-> ?bs &*& is_valid_utf8(bs) == true;
    @*/
    /*@
    ens [f](s0.iter.as_slice() as *u8)[..s0.iter.as_slice().len()] |-> bs &*& *self |-> ?s1 &*&
        match result {
            Option::None => bs == [] &*& s1.iter.as_slice() == s0.iter.as_slice(),
            Option::Some(c) => bs != [] &*& is_unicode_scalar_value(c) == true &*&
                s1.iter.as_slice() as *u8 == s0.iter.as_slice() as *u8 &*&
                s1.iter.as_slice().len() == s0.iter.as_slice().len() - char_len_utf8(c) &*&
                char_len_utf8(c) <= s0.iter.as_slice().len() &*&
                drop(s1.iter.as_slice().len(),bs) == char_utf8(c) &*&
                utf8_seq_len(nth(s1.iter.as_slice().len(),bs)) == char_len_utf8(c) &*&
                is_valid_utf8(take(s1.iter.as_slice().len(),bs)) == true
        };
    @*/
    //@ on_unwind_ens false;
    {
        //@ open_points_to(self);
        //@ std::slice::byte_iter_slice_Iter(s0.iter);
        let decoded = unsafe { next_code_point_reverse(&mut self.iter) };
        //@ assert (*self).iter |-> ?it1;
        //@ std::slice::byte_iter_slice_Iter(it1);
        //@ close_points_to(self,1);
        match decoded {
            None => None,
            Some(ch) => Some(unsafe { char::from_u32_unchecked(ch) })
        }
    }
}


impl<'a> CharIndices<'a> {
    pub unsafe fn next(&mut self) -> Option<(usize,char)>
    /*@
    req *self |-> ?s0 &*& [?f](s0.iter.iter.as_slice() as *u8)[..s0.iter.iter.as_slice().len()] |-> ?bs &*&
        is_valid_utf8(bs) == true &*& s0.front_offset + s0.iter.iter.as_slice().len() <= usize::MAX;
    @*/
    /*@
    ens [f](s0.iter.iter.as_slice() as *u8)[..s0.iter.iter.as_slice().len()] |-> bs &*& *self |-> ?s1 &*&
        s1.front_offset + s1.iter.iter.as_slice().len() <= usize::MAX &*&
        match result {
            Option::None => bs == [] &*& s1.front_offset == s0.front_offset &*& s1.iter.iter.as_slice() == s0.iter.iter.as_slice(),
            Option::Some(r) => bs != [] &*& r.0 == s0.front_offset &*& is_unicode_scalar_value(r.1) == true &*&
                char_utf8(r.1) == take(utf8_seq_len(head(bs)),bs) &*& char_len_utf8(r.1) == utf8_seq_len(head(bs)) &*&
                is_valid_utf8(drop(utf8_seq_len(head(bs)),bs)) == true &*&
                s1.front_offset == s0.front_offset + utf8_seq_len(head(bs)) &*&
                s1.iter.iter.as_slice() as *u8 == s0.iter.iter.as_slice() as *u8 + utf8_seq_len(head(bs)) &*&
                s1.iter.iter.as_slice().len() == s0.iter.iter.as_slice().len() - utf8_seq_len(head(bs))
        };
    @*/
    //@ on_unwind_ens false;
    {
        //@ open_points_to(self);
        //@ let br0 = precreate_ref(&(*self).iter.iter);
        //@ init_ref_readonly(br0,1/2);
        //@ close std::slice::elems_alive::<u8>(s0.iter.iter.as_slice() as *u8,s0.iter.iter.as_slice().len(),std::slice::ReadAccess(f,bs));
        let pre_len = self.iter.iter.len();
        //@ open std::slice::elems_alive::<u8>(s0.iter.iter.as_slice() as *u8,s0.iter.iter.as_slice().len(),std::slice::ReadAccess(f,bs));
        //@ end_ref_readonly(br0);
        //@ close_points_to(&(*self).iter,1);
        match self.iter.next() {
            None => {
                //@ open_points_to(&(*self).iter);
                //@ close_points_to(self,1);
                None
            },
            Some(ch) => {
                let index = self.front_offset;
                //@ open_points_to(&(*self).iter);
                //@ array_split(s0.iter.iter.as_slice() as *u8,utf8_seq_len(head(bs)));
                //@ assert (*self).iter.iter |-> ?it1;
                //@ let br1 = precreate_ref(&(*self).iter.iter);
                //@ init_ref_readonly(br1,1/2);
                //@ close std::slice::elems_alive::<u8>(it1.as_slice() as *u8,it1.as_slice().len(),std::slice::ReadAccess(f,drop(utf8_seq_len(head(bs)),bs)));
                let len = self.iter.iter.len();
                //@ open std::slice::elems_alive::<u8>(it1.as_slice() as *u8,it1.as_slice().len(),std::slice::ReadAccess(f,drop(utf8_seq_len(head(bs)),bs)));
                //@ end_ref_readonly(br1);
                //@ array_join(s0.iter.iter.as_slice() as *u8);
                self.front_offset += pre_len - len;
                //@ close_points_to(self,1);
                Some((index,ch))
            }
        }
    }

    pub unsafe fn next_back(&mut self) -> Option<(usize,char)>
    /*@
    req *self |-> ?s0 &*& [?f](s0.iter.iter.as_slice() as *u8)[..s0.iter.iter.as_slice().len()] |-> ?bs &*&
        is_valid_utf8(bs) == true &*& s0.front_offset + s0.iter.iter.as_slice().len() <= usize::MAX;
    @*/
    /*@
    ens [f](s0.iter.iter.as_slice() as *u8)[..s0.iter.iter.as_slice().len()] |-> bs &*& *self |-> ?s1 &*&
        s1.front_offset == s0.front_offset &*& s1.front_offset + s1.iter.iter.as_slice().len() <= usize::MAX &*&
        match result {
            Option::None => bs == [] &*& s1.iter.iter.as_slice() == s0.iter.iter.as_slice(),
            Option::Some(r) => bs != [] &*& is_unicode_scalar_value(r.1) == true &*&
                r.0 == s0.front_offset + s1.iter.iter.as_slice().len() &*&
                s1.iter.iter.as_slice() as *u8 == s0.iter.iter.as_slice() as *u8 &*&
                s1.iter.iter.as_slice().len() == s0.iter.iter.as_slice().len() - char_len_utf8(r.1) &*&
                char_len_utf8(r.1) <= s0.iter.iter.as_slice().len() &*&
                drop(s1.iter.iter.as_slice().len(),bs) == char_utf8(r.1) &*&
                utf8_seq_len(nth(s1.iter.iter.as_slice().len(),bs)) == char_len_utf8(r.1) &*&
                is_valid_utf8(take(s1.iter.iter.as_slice().len(),bs)) == true
        };
    @*/
    //@ on_unwind_ens false;
    {
        //@ open_points_to(self);
        //@ close_points_to(&(*self).iter,1);
        match self.iter.next_back() {
            None => {
                //@ open_points_to(&(*self).iter);
                //@ close_points_to(self,1);
                None
            },
            Some(ch) => {
                //@ assert (*self).iter |-> ?chars1;
                //@ open_points_to(&(*self).iter);
                //@ array_split(s0.iter.iter.as_slice() as *u8,chars1.iter.as_slice().len());
                //@ let br = precreate_ref(&(*self).iter.iter);
                //@ init_ref_readonly(br,1/2);
                //@ close std::slice::elems_alive::<u8>(chars1.iter.as_slice() as *u8,chars1.iter.as_slice().len(),std::slice::ReadAccess(f,take(chars1.iter.as_slice().len(),bs)));
                let index = self.front_offset + self.iter.iter.len();
                //@ open std::slice::elems_alive::<u8>(chars1.iter.as_slice() as *u8,chars1.iter.as_slice().len(),std::slice::ReadAccess(f,take(chars1.iter.as_slice().len(),bs)));
                //@ end_ref_readonly(br);
                //@ array_join(s0.iter.iter.as_slice() as *u8);
                //@ close_points_to(self,1);
                Some((index,ch))
            }
        }
    }
}


pub unsafe fn source_str_chars<'a>(haystack: &'a str) -> Chars<'a>
//@ req true;
//@ ens result.iter.as_slice() as *u8 == haystack as *u8 &*& result.iter.as_slice().len() == haystack.len();
//@ on_unwind_ens false;
{
    let bytes = haystack.as_bytes();
    //@ assert bytes as *u8 == haystack as *u8;
    //@ assert bytes.len() == haystack.len();
    let iter = bytes.iter/*@::<u8,'a>@*/();
    //@ assert iter.as_slice() as *u8 == haystack as *u8;
    Chars { iter }
}

pub unsafe fn source_str_char_indices<'a>(haystack: &'a str) -> CharIndices<'a>
//@ req true;
//@ ens result.iter.iter.as_slice() as *u8 == haystack as *u8 &*& result.iter.iter.as_slice().len() == haystack.len() &*& result.front_offset == 0;
//@ on_unwind_ens false;
{
    let chars = source_str_chars/*@::<'a>@*/(haystack);
    CharIndices { front_offset: 0, iter: chars }
}
fn main() {}
