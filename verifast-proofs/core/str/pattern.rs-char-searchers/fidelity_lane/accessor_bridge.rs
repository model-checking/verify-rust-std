#![allow(dead_code)]

use core::slice;
use core::mem;

pub const unsafe fn from_utf8_unchecked(v: &[u8]) -> &str
//@ req [?f](v as *u8)[..v.len()] |-> ?bs &*& is_valid_utf8(bs) == true;
//@ ens [f](v as *u8)[..v.len()] |-> bs &*& result as *u8 == v as *u8 &*& result.len() == v.len();
//@ on_unwind_ens false;
{
    unsafe { mem::transmute(v) }
}


// Representation and method bodies are extracted from pinned core/src/str/iter.rs.
// Only visibility, unused derives and attributes are omitted in this proof unit.
pub struct Chars<'a> {
    pub(crate) iter: slice::Iter<'a, u8>,
}

pub struct CharIndices<'a> {
    pub(crate) front_offset: usize,
    pub(crate) iter: Chars<'a>,
}

impl<'a> Chars<'a> {
    pub unsafe fn as_str(&self) -> &'a str
    /*@
    req [?f](*self |-> ?s) &*&
        [?q](s.iter.as_slice() as *u8)[..s.iter.as_slice().len()] |-> ?bs &*&
        is_valid_utf8(bs) == true;
    @*/
    /*@
    ens [f](*self |-> s) &*&
        [q](s.iter.as_slice() as *u8)[..s.iter.as_slice().len()] |-> bs &*&
        result as *u8 == s.iter.as_slice() as *u8 &*&
        result.len() == s.iter.as_slice().len();
    @*/
    //@ on_unwind_ens false;
    {
        //@ open_points_to(self);
        //@ let br = precreate_ref(&(*self).iter);
        //@ init_ref_readonly(br, 1/2);
        //@ close std::slice::elems_alive::<u8>(s.iter.as_slice() as *u8,s.iter.as_slice().len(),std::slice::ReadAccess(q,bs));
        let bytes = self.iter.as_slice();
        //@ open std::slice::elems_alive::<u8>(s.iter.as_slice() as *u8,s.iter.as_slice().len(),std::slice::ReadAccess(q,bs));
        return unsafe { from_utf8_unchecked(bytes) }/*@ { end_ref_readonly(br); close_points_to(self, f); } @*/;
    }


}

impl<'a> CharIndices<'a> {
    pub unsafe fn as_str(&self) -> &'a str
    /*@
    req [?f](*self |-> ?s) &*&
        [?q](s.iter.iter.as_slice() as *u8)[..s.iter.iter.as_slice().len()] |-> ?bs &*&
        is_valid_utf8(bs) == true;
    @*/
    /*@
    ens [f](*self |-> s) &*&
        [q](s.iter.iter.as_slice() as *u8)[..s.iter.iter.as_slice().len()] |-> bs &*&
        result as *u8 == s.iter.iter.as_slice() as *u8 &*&
        result.len() == s.iter.iter.as_slice().len();
    @*/
    //@ on_unwind_ens false;
    {
        //@ open_points_to(self);
        //@ close_points_to(&(*self).iter, f);
        //@ let br = precreate_ref(&(*self).iter);
        //@ init_ref_readonly(br, 1/2);
        return self.iter.as_str()/*@ { end_ref_readonly(br); merge_fractions points_to::<Chars<'a>>(&(*self).iter, _); open_points_to(&(*self).iter); close_points_to(self, f); } @*/;
    }

    pub unsafe fn offset(&self) -> usize
    //@ req [?f](*self |-> ?s);
    //@ ens [f](*self |-> s) &*& result == s.front_offset;
    //@ on_unwind_ens false;
    {
        self.front_offset
    }


}



pub unsafe fn chars_length_substitution<'a>(p: *const Chars<'a>) -> usize
/*@
req [?f](*p |-> ?s) &*& [?q](s.iter.as_slice() as *u8)[..s.iter.as_slice().len()] |-> ?bs &*& is_valid_utf8(bs) == true;
@*/
/*@
ens [f](*p |-> s) &*& [q](s.iter.as_slice() as *u8)[..s.iter.as_slice().len()] |-> bs &*& result == s.iter.as_slice().len();
@*/
//@ on_unwind_ens false;
{
        //@ open_points_to(p);
        //@ let br = precreate_ref(&(*p).iter);
        //@ init_ref_readonly(br, 1/2);
        //@ close std::slice::elems_alive::<u8>(s.iter.as_slice() as *u8,s.iter.as_slice().len(),std::slice::ReadAccess(q,bs));
        let original = (*p).iter.len();
        //@ open std::slice::elems_alive::<u8>(s.iter.as_slice() as *u8,s.iter.as_slice().len(),std::slice::ReadAccess(q,bs));
        //@ end_ref_readonly(br);
        //@ close_points_to(p, f);
        //@ let sr = precreate_ref(p);
        //@ init_ref_readonly(sr, 1/2);
        let replacement = (*p).as_str().len();
        //@ end_ref_readonly(sr);
        assert!(original == replacement);
        replacement
}

pub unsafe fn char_indices_length_substitution<'a>(p: *const CharIndices<'a>) -> usize
/*@
req [?f](*p |-> ?s) &*& [?q](s.iter.iter.as_slice() as *u8)[..s.iter.iter.as_slice().len()] |-> ?bs &*& is_valid_utf8(bs) == true;
@*/
/*@
ens [f](*p |-> s) &*& [q](s.iter.iter.as_slice() as *u8)[..s.iter.iter.as_slice().len()] |-> bs &*& result == s.iter.iter.as_slice().len();
@*/
//@ on_unwind_ens false;
{
        //@ open_points_to(p);
        //@ let br = precreate_ref(&(*p).iter.iter);
        //@ init_ref_readonly(br, 1/2);
        //@ close std::slice::elems_alive::<u8>(s.iter.iter.as_slice() as *u8,s.iter.iter.as_slice().len(),std::slice::ReadAccess(q,bs));
        let original = (*p).iter.iter.len();
        //@ open std::slice::elems_alive::<u8>(s.iter.iter.as_slice() as *u8,s.iter.iter.as_slice().len(),std::slice::ReadAccess(q,bs));
        //@ end_ref_readonly(br);
        //@ close_points_to(p, f);
        //@ let sr = precreate_ref(p);
        //@ init_ref_readonly(sr, 1/2);
        let replacement = (*p).as_str().len();
        //@ end_ref_readonly(sr);
        assert!(original == replacement);
        replacement
}

fn main() {}
