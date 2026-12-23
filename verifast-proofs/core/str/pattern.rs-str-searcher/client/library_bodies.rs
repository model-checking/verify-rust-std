// Proofs of three library contracts that str/pattern.rs relies on: `str::floor_char_boundary`, `str::ceil_char_boundary`
// and `char::len_utf8`. Like after_panic.rs, this file is not part of the library: `verify.sh` adds it as a module to a copy
// of `verified/`, because the refinement checker accepts no function there that `original/` does not have.
//
// Each function below is core's own code (library/core/src), checked by VeriFast against the contract that VeriFast's
// `bin/rust/std/lib.rsspec` gives the library function of the same name. `verify.sh` checks both texts:
// - the body of each function, without VeriFast's annotations (lines that start with `//@`, and `/*@ ... @*/` blocks), is the
//   body in library/core/src, line for line (and so are the three constants);
// - the contract of each of the three functions is the one in lib.rsspec, line for line (leading spaces aside).
// Core's code sits in methods of `impl str`, `impl u8` and `impl char`, which only core may write. So here each one is a method
// of a small trait implemented for `str`, `u8` or `char`; the body is unchanged, only the fn's first line differs (`unsafe fn`, not
// `pub const fn`). `unsafe` only means that VeriFast checks the body against the contract given, and does not also ask that the
// contract follow from the function's types. `u8::is_utf8_char_boundary`, which the two `str` functions call, is proved the
// same way: core's code, with the contract stated here.

use core::hint::assert_unchecked;

/*@

// Valid UTF-8 does not start with a continuation byte.
lem lb_head_not_tail(bs: list<u8>)
    req is_valid_utf8(bs) == true &*& bs != [];
    ens !is_utf8_tail(head(bs)) &*& !is_utf8_tail(nth(0, bs));
{
    match bs { nil => {} cons(b0, r0) => { if b0 <= 0x7F {} else { match r0 { nil => {} cons(b1, r1) => {} } } } }
}

// In valid UTF-8, three continuation bytes in a row are followed by a byte that is not one (or by the end).
lem lb_three_tails_forward(bs: list<u8>, k: i32)
    req is_valid_utf8(bs) == true &*& 0 <= k &*& k + 3 < length(bs) &*&
        is_utf8_tail(nth(k, bs)) && is_utf8_tail(nth(k + 1, bs)) && is_utf8_tail(nth(k + 2, bs));
    ens !is_utf8_tail(nth(k + 3, bs));
{
    match bs {
        nil => {}
        cons(b0, r0) => {
            if b0 <= 0x7F {
                if k < 1 {} else { lb_three_tails_forward(r0, k - 1); }
            } else {
                match r0 {
                    nil => {}
                    cons(b1, r1) => {
                        if b0 <= 0xDF {
                            if k < 1 { assert false; } else if k < 2 { lb_head_not_tail(r1); assert false; } else { lb_three_tails_forward(r1, k - 2); assert !is_utf8_tail(nth(k + 3, bs)); }
                        } else {
                            match r1 {
                                nil => {}
                                cons(b2, r2) => {
                                    if b0 <= 0xEF {
                                        if k < 1 {} else if k < 2 { lb_head_not_tail(r2); assert nth(3, bs) == nth(0, r2); } else if k < 3 { lb_head_not_tail(r2); assert nth(3, bs) == nth(0, r2); } else { lb_three_tails_forward(r2, k - 3); }
                                    } else {
                                        match r2 {
                                            nil => {}
                                            cons(b3, r3) => {
                                                if k < 1 {} else if k < 2 { lb_head_not_tail(r3); assert nth(4, bs) == nth(0, r3); } else if k < 3 { lb_head_not_tail(r3); assert nth(4, bs) == nth(0, r3); } else if k < 4 { lb_head_not_tail(r3); assert nth(4, bs) == nth(0, r3); } else { lb_three_tails_forward(r3, k - 4); }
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

// In valid UTF-8, three continuation bytes in a row at j, j + 1, j + 2 have a byte before them that is not one.
lem lb_three_tails_backward(bs: list<u8>, j: i32)
    req is_valid_utf8(bs) == true &*& 0 <= j &*& j + 2 < length(bs) &*&
        is_utf8_tail(nth(j, bs)) && is_utf8_tail(nth(j + 1, bs)) && is_utf8_tail(nth(j + 2, bs));
    ens 1 <= j &*& !is_utf8_tail(nth(j - 1, bs));
{
    match bs {
        nil => {}
        cons(b0, r0) => {
            if b0 <= 0x7F {
                if j < 1 {} else { lb_three_tails_backward(r0, j - 1); }
            } else {
                match r0 {
                    nil => {}
                    cons(b1, r1) => {
                        if b0 <= 0xDF {
                            if j < 1 {} else if j < 2 { lb_head_not_tail(r1); } else { lb_three_tails_backward(r1, j - 2); }
                        } else {
                            match r1 {
                                nil => {}
                                cons(b2, r2) => {
                                    if b0 <= 0xEF {
                                        if j < 1 {} else if j < 2 { lb_head_not_tail(r2); assert nth(3, bs) == nth(0, r2); } else if j < 3 { lb_head_not_tail(r2); assert nth(3, bs) == nth(0, r2); } else { lb_three_tails_backward(r2, j - 3); }
                                    } else {
                                        match r2 {
                                            nil => {}
                                            cons(b3, r3) => {
                                                if j < 1 {} else if j < 2 { assert nth(0, bs) == b0; } else if j < 3 { lb_head_not_tail(r3); assert nth(4, bs) == nth(0, r3); } else if j < 4 { lb_head_not_tail(r3); assert nth(4, bs) == nth(0, r3); } else { lb_three_tails_backward(r3, j - 4); }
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

@*/

// library/core/src/char/mod.rs
const MAX_ONE_B: u32 = 0x80;
const MAX_TWO_B: u32 = 0x800;
const MAX_THREE_B: u32 = 0x10000;

/*@
// A trait's contract can speak only of `Self`. So the contract of `LibU8::is_utf8_char_boundary` takes, as an input, the fact
// `[_](<Self>.lb_tail)(self, tail)`: "whether self is a continuation byte is `tail`". For `u8` that fact is `lb_u8_tail`, which
// anyone can make for the true value with `lb_tail_fact`, and which can say nothing else.
type_pred_decl <Self>.lb_tail : pred(Self, bool);
@*/

trait LibU8 {
    unsafe fn is_utf8_char_boundary(self) -> bool;
    //@ req [_](<Self>.lb_tail)(self, ?tail);
    //@ ens result == !tail;
    //@ on_unwind_ens false;
}

/*@
pred lb_u8_tail(b: u8, tail: bool) = tail == is_utf8_tail(b);
type_pred_def <u8>.lb_tail = lb_u8_tail;

lem lb_tail_fact(b: u8)
    req true;
    ens [_]lb_u8_tail(b, is_utf8_tail(b));
{
    close lb_u8_tail(b, is_utf8_tail(b));
    leak lb_u8_tail(b, is_utf8_tail(b));
}
@*/

// library/core/src/num/mod.rs, `impl u8`
impl LibU8 for u8 {
    unsafe fn is_utf8_char_boundary(self) -> bool
    //@ req [_](<u8>.lb_tail)(self, ?tail);
    //@ ens result == !tail;
    //@ on_unwind_ens false;
    {
        //@ open [_]lb_u8_tail(self, tail);
        // This is bit magic equivalent to: b < 128 || b >= 192
        (self as i8) >= -0x40
    }
}

trait LibStr {
    unsafe fn ceil_char_boundary(&self, index: usize) -> usize;
    unsafe fn floor_char_boundary(&self, index: usize) -> usize;
}

// library/core/src/str/mod.rs, `impl str`
impl LibStr for str {
    unsafe fn floor_char_boundary(&self, index: usize) -> usize
    //@ req [?f](self as *u8)[..self.len()] |-> ?bs &*& is_valid_utf8(bs) == true;
    /*@
    ens [f](self as *u8)[..self.len()] |-> bs &*& result <= self.len() &*& is_char_boundary(bs, result) == true &*&
        (index <= self.len() && result <= index || self.len() < index && result == self.len()) &*&
        (!(index <= self.len() && is_char_boundary(bs, index)) || result == index);
    @*/
    //@ on_unwind_ens false;
    {
        if index >= self.len() {
            return self.len();
        }
        //@ lb_tail_fact(nth(index, bs));
        if self.as_bytes()[index].is_utf8_char_boundary() {
            return index;
        }
        // Unlike `ceil_char_boundary`, the loop is unrolled manually to prevent the compiler from
        // generating excessive unrolled loop bodies when `index` is statically known.

        // The first byte of `&str` must always be a char boundary, so we can assume `i > 0` below
        // for any `i` where `self.as_bytes()[i]` is not a char boundary.
        //@ lb_head_not_tail(bs);
        //@ lb_tail_fact(nth(0, bs));
        debug_assert!(self.as_bytes()[0].is_utf8_char_boundary());

        // SAFETY: `self.as_bytes()[0]` is always a char boundary with valid `&str`
        //@ if index < 1 { assert index == 0; }
        unsafe { assert_unchecked(index >= 1) };
        //@ lb_tail_fact(nth(index - 1, bs));
        if self.as_bytes()[index - 1].is_utf8_char_boundary() {
            return index - 1;
        }

        // SAFETY: `self.as_bytes()[0]` is always a char boundary with valid `&str`
        //@ if index < 2 { assert index - 1 == 0; }
        unsafe { assert_unchecked(index >= 2) };
        //@ lb_tail_fact(nth(index - 2, bs));
        if self.as_bytes()[index - 2].is_utf8_char_boundary() {
            return index - 2;
        }

        // `self.as_bytes()[0]` is always a char boundary with valid `&str`
        //@ lb_three_tails_backward(bs, index - 2);
        debug_assert!(index >= 3);
        // The character boundary will be within four bytes of the index
        //@ lb_tail_fact(nth(index - 3, bs));
        debug_assert!(self.as_bytes()[index - 3].is_utf8_char_boundary());
        index - 3
    }

    unsafe fn ceil_char_boundary(&self, index: usize) -> usize
    //@ req [?f](self as *u8)[..self.len()] |-> ?bs &*& is_valid_utf8(bs) == true;
    /*@
    ens [f](self as *u8)[..self.len()] |-> bs &*& result <= self.len() &*& is_char_boundary(bs, result) == true &*&
        (index <= self.len() && index <= result || self.len() < index && result == self.len()) &*&
        (!(index <= self.len() && is_char_boundary(bs, index)) || result == index);
    @*/
    //@ on_unwind_ens false;
    {
        if index >= self.len() {
            self.len()
        } else {
            let mut i = index;
            //@ lb_head_not_tail(bs);
            //@ lb_tail_fact(nth(i, bs));
            while !self.as_bytes()[i].is_utf8_char_boundary() {
                /*@
                inv lifetime_token(func_lft) &*& [f](self as *u8)[..self.len()] |-> bs &*& index <= i &*& i < self.len() &*& i <= index + 3 &*&
                    is_utf8_tail(nth(i, bs)) && is_utf8_tail(nth(index, bs)) &*&
                    (i == index || is_utf8_tail(nth(i - 1, bs)) && (i - 1 == index || is_utf8_tail(nth(i - 2, bs)) &&
                        (i - 2 == index || is_utf8_tail(nth(i - 3, bs)))));
                @*/
                //@ if i == index + 3 { lb_three_tails_forward(bs, index); }
                i += 1;
                //@ lb_tail_fact(nth(i, bs));
                if i >= self.len() {
                    break;
                }
            }

            // The character boundary will be within four bytes of the index
            debug_assert!(i <= index + 3);

            i
        }
    }
}

trait LibChar {
    unsafe fn len_utf8(self) -> usize;
}

// library/core/src/char/methods.rs
const fn len_utf8(code: u32) -> usize
//@ req true;
//@ ens result == if code < 0x80 { 1 } else if code < 0x800 { 2 } else if code < 0x10000 { 3 } else { 4 };
//@ on_unwind_ens false;
{
    match code {
        ..MAX_ONE_B => 1,
        ..MAX_TWO_B => 2,
        ..MAX_THREE_B => 3,
        _ => 4,
    }
}

// library/core/src/char/methods.rs, `impl char`
impl LibChar for char {
    unsafe fn len_utf8(self) -> usize
    //@ req true;
    //@ ens result == char_len_utf8(self);
    //@ on_unwind_ens false;
    {
        len_utf8(self as u32)
    }
}
