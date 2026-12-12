pub const unsafe fn from_utf8_unchecked<'a>(v:&'a [u8])->&'a str
//@ req [?f](v as *u8)[..v.len()] |-> ?bs &*& is_valid_utf8(bs) == true;
//@ ens [f](v as *u8)[..v.len()] |-> bs &*& result as *u8 == v as *u8 &*& result.len() == v.len() + 1;
//@ on_unwind_ens false;
{ unsafe { core::mem::transmute::<&'a [u8], &'a str>(v) } }
fn main() {}
