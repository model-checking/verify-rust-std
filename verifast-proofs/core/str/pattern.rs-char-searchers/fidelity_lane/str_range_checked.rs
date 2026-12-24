#![allow(dead_code)]
#![feature(core_intrinsics)]
#![feature(slice_ptr_get)]
#![feature(ptr_cast_slice)]
use core::intrinsics::unchecked_sub;
use core::ops;

pub const unsafe fn source_slice_ptr_as_ptr<T>(value:*const [T])->*const T
//@ req true;
//@ ens result == value as *T;
//@ on_unwind_ens false;
{
    value as *const T
}

pub unsafe fn source_range_get_unchecked(index:ops::Range<usize>, slice:*const str, checks_enabled:bool)->*const str
/*@
req [?f](slice as *u8)[..slice.len()] |-> ?bs &*& 0 <= index.start &*& index.start <= index.end &*& index.end <= slice.len();
@*/
/*@
ens [f](slice as *u8)[..slice.len()] |-> bs &*& result as *u8 == slice as *u8 + index.start &*& result.len() == index.end-index.start;
@*/
//@ on_unwind_ens false;
{
    let slice = slice as *const [u8];
    if checks_enabled {
        let start = index.start;
        let end = index.end;
        let len = slice.len();
        assert!(end >= start && end <= len);
    }
    unsafe {
        let new_len = unchecked_sub(index.end, index.start);
        source_slice_ptr_as_ptr(slice).add(index.start).cast_slice(new_len) as *const str
    }
}

/*@
lem utf8_drop_boundary(bs: list<u8>, j: i32)
    req is_valid_utf8(bs) == true &*& 0 <= j &*& j <= length(bs) &*& is_char_boundary(bs, j) == true;
    ens is_valid_utf8(drop(j, bs)) == true;
{
    match bs {
        nil => {}
        cons(b0, r0) => {
            if j < 1 {
            } else if b0 <= 0x7F {
                utf8_drop_boundary(r0, j - 1);
            } else {
                match r0 {
                    nil => {}
                    cons(b1, r1) => {
                        if b0 <= 0xDF {
                            if 1 < j {
                                assert nth(j - 1, r0) == nth(j - 2, r1);
                                utf8_drop_boundary(r1, j - 2);
                            }
                        } else {
                            match r1 {
                                nil => {}
                                cons(b2, r2) => {
                                    if b0 <= 0xEF {
                                        if 2 < j {
                                            assert nth(j - 1, r0) == nth(j - 2, r1);
                                            assert nth(j - 2, r1) == nth(j - 3, r2);
                                            utf8_drop_boundary(r2, j - 3);
                                        } else if 1 < j {
                                        }
                                    } else {
                                        match r2 {
                                            nil => {}
                                            cons(b3, r3) => {
                                                if 3 < j {
                                                    assert nth(j - 1, r0) == nth(j - 2, r1);
                                                    assert nth(j - 2, r1) == nth(j - 3, r2);
                                                    assert nth(j - 3, r2) == nth(j - 4, r3);
                                                    utf8_drop_boundary(r3, j - 4);
                                                } else if 2 < j {
                                                } else if 1 < j {
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

lem utf8_take_boundary(bs: list<u8>, j: i32)
    req is_valid_utf8(bs) == true &*& 0 <= j &*& j <= length(bs) &*& is_char_boundary(bs, j) == true;
    ens is_valid_utf8(take(j, bs)) == true;
{
    match bs {
        nil => {}
        cons(b0, r0) => {
            if j < 1 {
            } else if b0 <= 0x7F {
                utf8_take_boundary(r0, j - 1);
            } else {
                match r0 {
                    nil => {}
                    cons(b1, r1) => {
                        if b0 <= 0xDF {
                            if 1 < j {
                                assert nth(j - 1, r0) == nth(j - 2, r1);
                                utf8_take_boundary(r1, j - 2);
                            }
                        } else {
                            match r1 {
                                nil => {}
                                cons(b2, r2) => {
                                    if b0 <= 0xEF {
                                        if 2 < j {
                                            assert nth(j - 1, r0) == nth(j - 2, r1);
                                            assert nth(j - 2, r1) == nth(j - 3, r2);
                                            utf8_take_boundary(r2, j - 3);
                                        } else if 1 < j {
                                        }
                                    } else {
                                        match r2 {
                                            nil => {}
                                            cons(b3, r3) => {
                                                if 3 < j {
                                                    assert nth(j - 1, r0) == nth(j - 2, r1);
                                                    assert nth(j - 2, r1) == nth(j - 3, r2);
                                                    assert nth(j - 3, r2) == nth(j - 4, r3);
                                                    utf8_take_boundary(r3, j - 4);
                                                } else if 2 < j {
                                                } else if 1 < j {
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

lem utf8_window_valid(hb: list<u8>, a: i32, b: i32)
    req is_valid_utf8(hb) == true &*& 0 <= a &*& a <= b &*& b <= length(hb) &*&
        is_char_boundary(hb, a) == true &*& is_char_boundary(hb, b) == true;
    ens is_valid_utf8(take(b - a, drop(a, hb))) == true;
{
    utf8_drop_boundary(hb, a);
    let d = drop(a, hb);
    if 0 < b - a && b - a < length(d) {
        nth_drop(b - a, a, hb);
    }
    utf8_take_boundary(d, b - a);
}
@*/

/*@
lem drop_composition<t>(xs:list<t>,a:i32,b:i32)
 req 0<=a &*& 0<=b;
 ens drop(a,drop(b,xs))==drop(a+b,xs);
{
 match xs {nil=>{} cons(x,xt)=>{if b==0 {} else {drop_composition(xt,a,b-1);}}}
}
@*/
pub unsafe fn source_str_get_unchecked(value:&str,index:ops::Range<usize>,checks_enabled:bool)->&str
/*@
req [?f](value as *u8)[..value.len()] |-> ?bs &*& is_valid_utf8(bs)==true &*& value as *u8 as usize!=0 &*&
 index.start<=index.end &*& index.end<=value.len() &*& is_char_boundary(bs,index.start) && is_char_boundary(bs,index.end);
@*/
/*@
ens [f](value as *u8)[..index.start] |-> take(index.start,bs) &*&
 [f](value as *u8+index.start)[..index.end-index.start] |-> take(index.end-index.start,drop(index.start,bs)) &*&
 [f](value as *u8+index.end)[..value.len()-index.end] |-> drop(index.end,bs) &*& result.len()==index.end-index.start;
@*/
//@ on_unwind_ens false;
{
 let target=source_range_get_unchecked(index,value,checks_enabled);
 //@ utf8_window_valid(bs,index.start,index.end);
 //@ array_split(value as *u8,index.start);
 //@ array_split(value as *u8+index.start,index.end-index.start);
 //@ drop_composition(bs,index.end-index.start,index.start);
 unsafe { &*target }
}

fn main() {}
