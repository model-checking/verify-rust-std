#![allow(dead_code)]
use core::slice;

// The two pointers expose the two shared fields captured by the source closure.
// This conditional proof does not grant the refinement checker unconditional purity.
pub unsafe fn source_back_index_closure<'a>(front_offset:*const usize, iter:*const slice::Iter<'a,u8>, ch:char)->(usize,char)
/*@
req [?f](*front_offset |-> ?offset) &*& [?q](*iter |-> ?it) &*&
    [?b](it.as_slice() as *u8)[..it.as_slice().len()] |-> ?bs &*&
    offset + it.as_slice().len() <= usize::MAX;
@*/
/*@
ens [f](*front_offset |-> offset) &*& [q](*iter |-> it) &*&
    [b](it.as_slice() as *u8)[..it.as_slice().len()] |-> bs &*&
    result.0 == offset + it.as_slice().len() &*& result.1 == ch;
@*/
//@ on_unwind_ens false;
{
    //@ let br = precreate_ref(iter);
    //@ init_ref_readonly(br,1/2);
    //@ close std::slice::elems_alive::<u8>(it.as_slice() as *u8,it.as_slice().len(),std::slice::ReadAccess(b,bs));
    let index = *front_offset + (*iter).len();
    //@ open std::slice::elems_alive::<u8>(it.as_slice() as *u8,it.as_slice().len(),std::slice::ReadAccess(b,bs));
    //@ end_ref_readonly(br);
    (index,ch)
}
pub unsafe fn source_option_map_back<'a>(value:Option<char>,front_offset:*const usize,iter:*const slice::Iter<'a,u8>)->Option<(usize,char)>
/*@
req [?f](*front_offset |-> ?offset) &*& [?q](*iter |-> ?it) &*& [?b](it.as_slice() as *u8)[..it.as_slice().len()] |-> ?bs &*& offset + it.as_slice().len() <= usize::MAX;
@*/
/*@
ens [f](*front_offset |-> offset) &*& [q](*iter |-> it) &*& [b](it.as_slice() as *u8)[..it.as_slice().len()] |-> bs &*&
 match value {
  Option::None=>result==std::option::Option::None,
  Option::Some(c)=>match result { Option::None=>false,Option::Some(r)=>r.0==offset+it.as_slice().len() &*& r.1==c }
 };
@*/
//@ on_unwind_ens false;
{
    match value {
        Some(x)=>Some(source_back_index_closure(front_offset,iter,x)),
        None=>None,
    }
}
fn main() {}
