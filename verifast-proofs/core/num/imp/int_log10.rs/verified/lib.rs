// verifast_options{skip_specless_fns}

#![no_std]
#![allow(unused_macros)]
#![allow(dead_code)]

use core::hint;

mod num {
    pub use core::num::NonZero;

    pub mod imp {

pub mod int_log10 {
//! These functions compute the integer logarithm of their type, assuming
//! that someone has already checked that the value is strictly positive.

use crate::num::NonZero;

/*@

// ---- Naturals and powers ----

fix nat_plus(a: nat, b: nat) -> nat { match a { zero => b, succ(a0) => succ(nat_plus(a0, b)) } }
fix nat_int(e: nat) -> i32 { match e { zero => 0, succ(e0) => 1 + nat_int(e0) } }
fix pow_nat(b: i32, e: nat) -> i32 { match e { zero => 1, succ(e0) => b * pow_nat(b, e0) } }

fix n8() -> nat { succ(succ(succ(succ(succ(succ(succ(succ(zero)))))))) }
fix n12() -> nat { nat_plus(n8, succ(succ(succ(succ(zero))))) }
fix n17() -> nat { nat_plus(n8, nat_plus(n8, succ(zero))) }
fix n21() -> nat { nat_plus(n8, nat_plus(n8, succ(succ(succ(succ(succ(zero))))))) }

// pow(b, r) is b^r: b multiplied by itself r times, for 0 <= r < 128 (pow_f counts the steps with its fuel).
fix pow_f(b: i32, r: i32, fuel: nat) -> i32 { match fuel { zero => 1, succ(f) => if r <= 0 { 1 } else { b * pow_f(b, r - 1, f) } } }
fix n128() -> nat { nat_plus(n8, nat_plus(n8, nat_plus(n8, nat_plus(n8, nat_plus(n8, nat_plus(n8, nat_plus(n8, nat_plus(n8,
    nat_plus(n8, nat_plus(n8, nat_plus(n8, nat_plus(n8, nat_plus(n8, nat_plus(n8, nat_plus(n8, n8))))))))))))))) }
fix pow(b: i32, r: i32) -> i32 { pow_f(b, r, n128) }

// r is the integer logarithm of n in base b: the greatest r with b^r <= n (as b^(r + 1) > n).
fix is_ilog(b: i32, n: i32, r: i32) -> bool { 0 <= r && pow(b, r) <= n && n < pow(b, r + 1) }

lem nat_int_nonneg(n: nat)
    req true;
    ens 0 <= nat_int(n);
{
    match n {
        zero => {}
        succ(n0) => { nat_int_nonneg(n0); }
    }
}

lem nat_int_plus(a: nat, b: nat)
    req true;
    ens nat_int(nat_plus(a, b)) == nat_int(a) + nat_int(b);
{
    match a {
        zero => {}
        succ(a0) => { nat_int_plus(a0, b); }
    }
}

lem pow2_pos(n: nat)
    req true;
    ens 1 <= pow_nat(2, n);
{
    match n {
        zero => {}
        succ(n0) => { pow2_pos(n0); }
    }
}

// ---- Division ----

// (x / 2) / p == x / (2 * p), for x >= 0 and p >= 1.
lem div2_div(x: i32, p: i32)
    req 0 <= x &*& 1 <= p;
    ens x / 2 / p == x / (2 * p);
{
    div_rem_nonneg(x, 2);
    div_rem_nonneg(x / 2, p);
    div_rem_nonneg_unique(x, 2 * p, x / 2 / p, 2 * (x / 2 % p) + x % 2);
}

// (2 * a + b) / (2 * p) == a / p, for a >= 0, b in {0, 1} and p >= 1.
lem div_twice(a: i32, b: i32, p: i32)
    req 0 <= a &*& 0 <= b &*& b <= 1 &*& 1 <= p;
    ens (2 * a + b) / (2 * p) == a / p;
{
    div_rem_nonneg(a, p);
    div_rem_nonneg_unique(2 * a + b, 2 * p, a / p, 2 * (a % p) + b);
}

// ---- Shifts and bitwise operations (from the one-step facts in VeriFast's prelude_core.rsspec) ----

// x >> k == x / 2^k, for x >= 0.
lem shr_pow(n: nat, x: i32)
    req 0 <= x;
    ens (x >> nat_int(n)) == x / pow_nat(2, n);
{
    match n {
        zero => { shiftright_zero(x); div_rem_nonneg(x, 1); }
        succ(n0) => {
            nat_int_nonneg(n0);
            shiftright_step(x, 1 + nat_int(n0));
            div_rem_nonneg(x, 2);
            shr_pow(n0, x / 2);
            pow2_pos(n0);
            div2_div(x, pow_nat(2, n0));
        }
    }
}

lem bitand_nonneg(m: nat, x: i32, y: i32)
    req 0 <= x &*& 0 <= y;
    ens 0 <= bitand_uintN(x, y, nat_int(m));
{
    match m {
        zero => { bitand_uintN_zero(x, y); }
        succ(m0) => {
            nat_int_nonneg(m0);
            bitand_uintN_step(x, y, 1 + nat_int(m0));
            div_rem_nonneg(x, 2); div_rem_nonneg(y, 2);
            bitand_nonneg(m0, x / 2, y / 2);
            if x % 2 < 1 { assert (x % 2) * (y % 2) == 0; } else if y % 2 < 1 { assert (x % 2) * (y % 2) == 0; } else { assert (x % 2) * (y % 2) == 1; }
        }
    }
}

lem bitxor_nonneg(m: nat, x: i32, y: i32)
    req 0 <= x &*& 0 <= y;
    ens 0 <= bitxor_uintN(x, y, nat_int(m));
{
    match m {
        zero => { bitxor_uintN_zero(x, y); }
        succ(m0) => {
            nat_int_nonneg(m0);
            bitxor_uintN_step(x, y, 1 + nat_int(m0));
            div_rem_nonneg(x, 2); div_rem_nonneg(y, 2);
            div_rem_nonneg(x % 2 + y % 2, 2);
            bitxor_nonneg(m0, x / 2, y / 2);
        }
    }
}

// The bits of x & y above the lowest k = nat_int(n) are the & of the bits of x and y above the lowest k.
lem bitand_high(n: nat, m: nat, x: i32, y: i32)
    req 0 <= x &*& 0 <= y;
    ens bitand_uintN(x, y, nat_int(n) + nat_int(m)) / pow_nat(2, n) == bitand_uintN(x / pow_nat(2, n), y / pow_nat(2, n), nat_int(m));
{
    match n {
        zero => {
            div_rem_nonneg(x, 1); div_rem_nonneg(y, 1);
            bitand_nonneg(m, x, y);
            div_rem_nonneg(bitand_uintN(x, y, nat_int(m)), 1);
        }
        succ(n0) => {
            nat_int_nonneg(n0); nat_int_nonneg(m); pow2_pos(n0);
            bitand_uintN_step(x, y, 1 + nat_int(n0) + nat_int(m));
            div_rem_nonneg(x, 2); div_rem_nonneg(y, 2);
            bitand_high(n0, m, x / 2, y / 2);
            div2_div(x, pow_nat(2, n0)); div2_div(y, pow_nat(2, n0));
            let a = bitand_uintN(x / 2, y / 2, nat_int(n0) + nat_int(m));
            bitand_nonneg(nat_plus(n0, m), x / 2, y / 2);
            nat_int_plus(n0, m);
            if x % 2 < 1 { div_twice(a, 0, pow_nat(2, n0)); } else if y % 2 < 1 { div_twice(a, 0, pow_nat(2, n0)); } else { div_twice(a, 1, pow_nat(2, n0)); }
        }
    }
}

// The same for x ^ y.
lem bitxor_high(n: nat, m: nat, x: i32, y: i32)
    req 0 <= x &*& 0 <= y;
    ens bitxor_uintN(x, y, nat_int(n) + nat_int(m)) / pow_nat(2, n) == bitxor_uintN(x / pow_nat(2, n), y / pow_nat(2, n), nat_int(m));
{
    match n {
        zero => {
            div_rem_nonneg(x, 1); div_rem_nonneg(y, 1);
            bitxor_nonneg(m, x, y);
            div_rem_nonneg(bitxor_uintN(x, y, nat_int(m)), 1);
        }
        succ(n0) => {
            nat_int_nonneg(n0); nat_int_nonneg(m); pow2_pos(n0);
            bitxor_uintN_step(x, y, 1 + nat_int(n0) + nat_int(m));
            div_rem_nonneg(x, 2); div_rem_nonneg(y, 2);
            div_rem_nonneg(x % 2 + y % 2, 2);
            bitxor_high(n0, m, x / 2, y / 2);
            div2_div(x, pow_nat(2, n0)); div2_div(y, pow_nat(2, n0));
            let a = bitxor_uintN(x / 2, y / 2, nat_int(n0) + nat_int(m));
            bitxor_nonneg(nat_plus(n0, m), x / 2, y / 2);
            nat_int_plus(n0, m);
            let t = (x % 2 + y % 2) % 2;
            if t < 1 { div_twice(a, 0, pow_nat(2, n0)); } else { div_twice(a, 1, pow_nat(2, n0)); }
        }
    }
}

lem bitand_zero(m: nat, y: i32)
    req 0 <= y;
    ens bitand_uintN(0, y, nat_int(m)) == 0;
{
    match m {
        zero => { bitand_uintN_zero(0, y); }
        succ(m0) => {
            nat_int_nonneg(m0);
            bitand_uintN_step(0, y, 1 + nat_int(m0));
            div_rem_nonneg(y, 2);
            bitand_zero(m0, y / 2);
        }
    }
}

lem bitxor_zero(m: nat)
    req true;
    ens bitxor_uintN(0, 0, nat_int(m)) == 0;
{
    match m {
        zero => { bitxor_uintN_zero(0, 0); }
        succ(m0) => {
            nat_int_nonneg(m0);
            bitxor_uintN_step(0, 0, 1 + nat_int(m0));
            bitxor_zero(m0);
        }
    }
}

// x & y and x ^ y for x, y < 8, with at least 3 bits.
lem bitand_small(m: nat, x: i32, y: i32)
    req 0 <= x &*& x < 8 &*& 0 <= y &*& y < 8;
    ens bitand_uintN(x, y, 3 + nat_int(m)) == 4 * ((x / 2 / 2) % 2) * ((y / 2 / 2) % 2) + 2 * ((x / 2) % 2) * ((y / 2) % 2) + (x % 2) * (y % 2);
{
    nat_int_nonneg(m);
    bitand_uintN_step(x, y, 3 + nat_int(m));
    div_rem_nonneg(x, 2); div_rem_nonneg(y, 2);
    bitand_uintN_step(x / 2, y / 2, 2 + nat_int(m));
    div_rem_nonneg(x / 2, 2); div_rem_nonneg(y / 2, 2);
    bitand_uintN_step(x / 2 / 2, y / 2 / 2, 1 + nat_int(m));
    div_rem_nonneg(x / 2 / 2, 2); div_rem_nonneg(y / 2 / 2, 2);
    if x / 2 / 2 / 2 >= 1 { assert false; }
    bitand_zero(m, y / 2 / 2 / 2);
}

lem bitxor_small(m: nat, x: i32, y: i32)
    req 0 <= x &*& x < 8 &*& 0 <= y &*& y < 8;
    ens bitxor_uintN(x, y, 3 + nat_int(m)) == 4 * (((x / 2 / 2) % 2 + (y / 2 / 2) % 2) % 2) + 2 * (((x / 2) % 2 + (y / 2) % 2) % 2) + (x % 2 + y % 2) % 2;
{
    nat_int_nonneg(m);
    bitxor_uintN_step(x, y, 3 + nat_int(m));
    div_rem_nonneg(x, 2); div_rem_nonneg(y, 2);
    bitxor_uintN_step(x / 2, y / 2, 2 + nat_int(m));
    div_rem_nonneg(x / 2, 2); div_rem_nonneg(y / 2, 2);
    bitxor_uintN_step(x / 2 / 2, y / 2 / 2, 1 + nat_int(m));
    div_rem_nonneg(x / 2 / 2, 2); div_rem_nonneg(y / 2 / 2, 2);
    if x / 2 / 2 / 2 >= 1 { assert false; }
    if y / 2 / 2 / 2 >= 1 { assert false; }
    bitxor_zero(m);
}

// The facts that the bit tricks of u8_impl and less_than_5 need, for 32-bit operands:
// (x & y) >> 8 == (x / 2^8) & (y / 2^8) (24 bits), and ((x & y) ^ (z & w)) >> 17 == ((x / 2^17) & (y / 2^17)) ^ ((z / 2^17) & (w / 2^17)) (15 bits).
lem and_shr8(x: i32, y: i32)
    req 0 <= x &*& 0 <= y;
    ens (bitand_uintN(x, y, 32) >> 8) == bitand_uintN(x / 256, y / 256, 24);
{
    nat_int_plus(n8, succ(succ(succ(n21)))); nat_int_plus(n8, nat_plus(n8, succ(succ(succ(succ(succ(zero)))))));
    nat_int_plus(n8, succ(succ(succ(succ(succ(zero))))));
    bitand_nonneg(nat_plus(n8, succ(succ(succ(n21)))), x, y);
    shr_pow(n8, bitand_uintN(x, y, 32));
    bitand_high(n8, succ(succ(succ(n21))), x, y);
}

lem andxor_shr17(x: i32, y: i32, z: i32, w: i32)
    req 0 <= x &*& 0 <= y &*& 0 <= z &*& 0 <= w;
    ens (bitxor_uintN(bitand_uintN(x, y, 32), bitand_uintN(z, w, 32), 32) >> 17) ==
        bitxor_uintN(bitand_uintN(x / 131072, y / 131072, 15), bitand_uintN(z / 131072, w / 131072, 15), 15);
{
    nat_int_plus(n8, succ(zero)); nat_int_plus(n8, nat_plus(n8, succ(zero)));
    nat_int_plus(n8, succ(succ(succ(succ(zero)))));
    nat_int_plus(n17, succ(succ(succ(n12))));
    bitand_nonneg(nat_plus(n17, succ(succ(succ(n12)))), x, y);
    bitand_nonneg(nat_plus(n17, succ(succ(succ(n12)))), z, w);
    let a = bitand_uintN(x, y, 32); let b = bitand_uintN(z, w, 32);
    bitxor_nonneg(nat_plus(n17, succ(succ(succ(n12)))), a, b);
    shr_pow(n17, bitxor_uintN(a, b, 32));
    bitxor_high(n17, succ(succ(succ(n12))), a, b);
    bitand_high(n17, succ(succ(succ(n12))), x, y);
    bitand_high(n17, succ(succ(succ(n12))), z, w);
}

@*/

// 0 < val <= u8::MAX
#[inline]
const fn u8_impl(val: u8) -> u32
//@ req true;
//@ ens (val < 10 && result == 0) || (10 <= val && val < 100 && result == 1) || (100 <= val && result == 2);
//@ on_unwind_ens false;
{
    let val = val as u32;

    // For better performance, avoid branches by assembling the solution
    // in the bits above the low 8 bits.

    // Adding c1 to val gives 10 in the top bits for val < 10, 11 for val >= 10
    const C1: u32 = 0b11_00000000 - 10; // 758
    // Adding c2 to val gives 01 in the top bits for val < 100, 10 for val >= 100
    const C2: u32 = 0b10_00000000 - 100; // 412

    // Value of top bits:
    //            +c1  +c2  1&2
    //     0..=9   10   01   00 = 0
    //   10..=99   11   01   01 = 1
    // 100..=255   11   10   10 = 2
    //@ and_shr8(val + 758, val + 412);
    /*@
    if val < 10 {
        div_rem_nonneg_unique(val + 758, 256, 2, val + 246); div_rem_nonneg_unique(val + 412, 256, 1, val + 156);
    } else if val < 100 {
        div_rem_nonneg_unique(val + 758, 256, 3, val - 10); div_rem_nonneg_unique(val + 412, 256, 1, val + 156);
    } else {
        div_rem_nonneg_unique(val + 758, 256, 3, val - 10); div_rem_nonneg_unique(val + 412, 256, 2, val - 100);
    }
    @*/
    //@ bitand_small(n21, (val + 758) / 256, (val + 412) / 256);
    ((val + C1) & (val + C2)) >> 8
}

// 0 < val < 100_000
#[inline]
const unsafe fn less_than_5(val: u32) -> u32
//@ req val < 100000;
//@ ens (val < 10 && result == 0) || (10 <= val && val < 100 && result == 1) || (100 <= val && val < 1000 && result == 2) || (1000 <= val && val < 10000 && result == 3) || (10000 <= val && result == 4);
//@ on_unwind_ens false;
{
    // Similar to u8, when adding one of these constants to val,
    // we get two possible bit patterns above the low 17 bits,
    // depending on whether val is below or above the threshold.
    const C1: u32 = 0b011_00000000000000000 - 10; // 393206
    const C2: u32 = 0b100_00000000000000000 - 100; // 524188
    const C3: u32 = 0b111_00000000000000000 - 1000; // 916504
    const C4: u32 = 0b100_00000000000000000 - 10000; // 514288

    // Value of top bits:
    //                +c1  +c2  1&2  +c3  +c4  3&4   ^
    //         0..=9  010  011  010  110  011  010  000 = 0
    //       10..=99  011  011  011  110  011  010  001 = 1
    //     100..=999  011  100  000  110  011  010  010 = 2
    //   1000..=9999  011  100  000  111  011  011  011 = 3
    // 10000..=99999  011  100  000  111  100  100  100 = 4
    //@ let a1 = val + 393206;
    //@ let a2 = val + 524188;
    //@ let a3 = val + 916504;
    //@ let a4 = val + 514288;
    //@ andxor_shr17(a1, a2, a3, a4);
    /*@
    if val < 10 {
        div_rem_nonneg_unique(a1, 131072, 2, a1 - 262144); div_rem_nonneg_unique(a2, 131072, 3, a2 - 393216);
        div_rem_nonneg_unique(a3, 131072, 6, a3 - 786432); div_rem_nonneg_unique(a4, 131072, 3, a4 - 393216);
    } else if val < 100 {
        div_rem_nonneg_unique(a1, 131072, 3, a1 - 393216); div_rem_nonneg_unique(a2, 131072, 3, a2 - 393216);
        div_rem_nonneg_unique(a3, 131072, 6, a3 - 786432); div_rem_nonneg_unique(a4, 131072, 3, a4 - 393216);
    } else if val < 1000 {
        div_rem_nonneg_unique(a1, 131072, 3, a1 - 393216); div_rem_nonneg_unique(a2, 131072, 4, a2 - 524288);
        div_rem_nonneg_unique(a3, 131072, 6, a3 - 786432); div_rem_nonneg_unique(a4, 131072, 3, a4 - 393216);
    } else if val < 10000 {
        div_rem_nonneg_unique(a1, 131072, 3, a1 - 393216); div_rem_nonneg_unique(a2, 131072, 4, a2 - 524288);
        div_rem_nonneg_unique(a3, 131072, 7, a3 - 917504); div_rem_nonneg_unique(a4, 131072, 3, a4 - 393216);
    } else {
        div_rem_nonneg_unique(a1, 131072, 3, a1 - 393216); div_rem_nonneg_unique(a2, 131072, 4, a2 - 524288);
        div_rem_nonneg_unique(a3, 131072, 7, a3 - 917504); div_rem_nonneg_unique(a4, 131072, 4, a4 - 524288);
    }
    @*/
    //@ bitand_small(n12, a1 / 131072, a2 / 131072);
    //@ bitand_small(n12, a3 / 131072, a4 / 131072);
    //@ bitxor_small(n12, bitand_uintN(a1 / 131072, a2 / 131072, 15), bitand_uintN(a3 / 131072, a4 / 131072, 15));
    (((val + C1) & (val + C2)) ^ ((val + C3) & (val + C4))) >> 17
}

// 0 < val <= u16::MAX
#[inline]
const fn u16_impl(val: u16) -> u32
//@ req true;
//@ ens (val < 10 && result == 0) || (10 <= val && val < 100 && result == 1) || (100 <= val && val < 1000 && result == 2) || (1000 <= val && val < 10000 && result == 3) || (10000 <= val && result == 4);
//@ on_unwind_ens false;
{
    unsafe { less_than_5(val as u32) }
}

// 0 < val <= u32::MAX
#[inline]
const fn u32_impl(mut val: u32) -> u32
//@ req true;
//@ ens (!(val < 10) || result == 0) &*& (!(10 <= val && val < 100) || result == 1) &*& (!(100 <= val && val < 1000) || result == 2) &*& (!(1000 <= val && val < 10000) || result == 3) &*& (!(10000 <= val && val < 100000) || result == 4) &*& (!(100000 <= val && val < 1000000) || result == 5) &*& (!(1000000 <= val && val < 10000000) || result == 6) &*& (!(10000000 <= val && val < 100000000) || result == 7) &*& (!(100000000 <= val && val < 1000000000) || result == 8) &*& (!(1000000000 <= val) || result == 9);
//@ on_unwind_ens false;
{
    //@ let v0 = val;
    let mut log = 0;
    if val >= 100_000 {
        val /= 100_000;
        log += 5;
        //@ div_rem_nonneg(v0, 100000);
    }
    log + unsafe { less_than_5(val) }
}

// 0 < val <= u64::MAX
#[inline]
const fn u64_impl(mut val: u64) -> u32
//@ req true;
//@ ens (!(val < 10) || result == 0) &*& (!(10 <= val && val < 100) || result == 1) &*& (!(100 <= val && val < 1000) || result == 2) &*& (!(1000 <= val && val < 10000) || result == 3) &*& (!(10000 <= val && val < 100000) || result == 4) &*& (!(100000 <= val && val < 1000000) || result == 5) &*& (!(1000000 <= val && val < 10000000) || result == 6) &*& (!(10000000 <= val && val < 100000000) || result == 7) &*& (!(100000000 <= val && val < 1000000000) || result == 8) &*& (!(1000000000 <= val && val < 10000000000) || result == 9) &*& (!(10000000000 <= val && val < 100000000000) || result == 10) &*& (!(100000000000 <= val && val < 1000000000000) || result == 11) &*& (!(1000000000000 <= val && val < 10000000000000) || result == 12) &*& (!(10000000000000 <= val && val < 100000000000000) || result == 13) &*& (!(100000000000000 <= val && val < 1000000000000000) || result == 14) &*& (!(1000000000000000 <= val && val < 10000000000000000) || result == 15) &*& (!(10000000000000000 <= val && val < 100000000000000000) || result == 16) &*& (!(100000000000000000 <= val && val < 1000000000000000000) || result == 17) &*& (!(1000000000000000000 <= val && val < 10000000000000000000) || result == 18) &*& (!(10000000000000000000 <= val) || result == 19);
//@ on_unwind_ens false;
{
    //@ let v0 = val;
    let mut log = 0;
    if val >= 10_000_000_000 {
        val /= 10_000_000_000;
        log += 10;
        //@ div_rem_nonneg(v0, 10000000000);
    }
    //@ let v1 = val;
    if val >= 100_000 {
        val /= 100_000;
        log += 5;
        //@ div_rem_nonneg(v1, 100000);
    }
    log + unsafe { less_than_5(val as u32) }
}

// 0 < val <= u128::MAX
#[inline]
const fn u128_impl(mut val: u128) -> u32
//@ req true;
//@ ens (!(val < 10) || result == 0) &*& (!(10 <= val && val < 100) || result == 1) &*& (!(100 <= val && val < 1000) || result == 2) &*& (!(1000 <= val && val < 10000) || result == 3) &*& (!(10000 <= val && val < 100000) || result == 4) &*& (!(100000 <= val && val < 1000000) || result == 5) &*& (!(1000000 <= val && val < 10000000) || result == 6) &*& (!(10000000 <= val && val < 100000000) || result == 7) &*& (!(100000000 <= val && val < 1000000000) || result == 8) &*& (!(1000000000 <= val && val < 10000000000) || result == 9) &*& (!(10000000000 <= val && val < 100000000000) || result == 10) &*& (!(100000000000 <= val && val < 1000000000000) || result == 11) &*& (!(1000000000000 <= val && val < 10000000000000) || result == 12) &*& (!(10000000000000 <= val && val < 100000000000000) || result == 13) &*& (!(100000000000000 <= val && val < 1000000000000000) || result == 14) &*& (!(1000000000000000 <= val && val < 10000000000000000) || result == 15) &*& (!(10000000000000000 <= val && val < 100000000000000000) || result == 16) &*& (!(100000000000000000 <= val && val < 1000000000000000000) || result == 17) &*& (!(1000000000000000000 <= val && val < 10000000000000000000) || result == 18) &*& (!(10000000000000000000 <= val && val < 100000000000000000000) || result == 19) &*& (!(100000000000000000000 <= val && val < 1000000000000000000000) || result == 20) &*& (!(1000000000000000000000 <= val && val < 10000000000000000000000) || result == 21) &*& (!(10000000000000000000000 <= val && val < 100000000000000000000000) || result == 22) &*& (!(100000000000000000000000 <= val && val < 1000000000000000000000000) || result == 23) &*& (!(1000000000000000000000000 <= val && val < 10000000000000000000000000) || result == 24) &*& (!(10000000000000000000000000 <= val && val < 100000000000000000000000000) || result == 25) &*& (!(100000000000000000000000000 <= val && val < 1000000000000000000000000000) || result == 26) &*& (!(1000000000000000000000000000 <= val && val < 10000000000000000000000000000) || result == 27) &*& (!(10000000000000000000000000000 <= val && val < 100000000000000000000000000000) || result == 28) &*& (!(100000000000000000000000000000 <= val && val < 1000000000000000000000000000000) || result == 29) &*& (!(1000000000000000000000000000000 <= val && val < 10000000000000000000000000000000) || result == 30) &*& (!(10000000000000000000000000000000 <= val && val < 100000000000000000000000000000000) || result == 31) &*& (!(100000000000000000000000000000000 <= val && val < 1000000000000000000000000000000000) || result == 32) &*& (!(1000000000000000000000000000000000 <= val && val < 10000000000000000000000000000000000) || result == 33) &*& (!(10000000000000000000000000000000000 <= val && val < 100000000000000000000000000000000000) || result == 34) &*& (!(100000000000000000000000000000000000 <= val && val < 1000000000000000000000000000000000000) || result == 35) &*& (!(1000000000000000000000000000000000000 <= val && val < 10000000000000000000000000000000000000) || result == 36) &*& (!(10000000000000000000000000000000000000 <= val && val < 100000000000000000000000000000000000000) || result == 37) &*& (!(100000000000000000000000000000000000000 <= val) || result == 38);
//@ on_unwind_ens false;
{
    //@ let v0 = val;
    let mut log = 0;
    if val >= 100_000_000_000_000_000_000_000_000_000_000 {
        val /= 100_000_000_000_000_000_000_000_000_000_000;
        log += 32;
        //@ div_rem_nonneg(v0, 100000000000000000000000000000000);
        return log + u32_impl(val as u32);
    }
    if val >= 10_000_000_000_000_000 {
        val /= 10_000_000_000_000_000;
        log += 16;
        //@ div_rem_nonneg(v0, 10000000000000000);
    }
    log + u64_impl(val as u64)
}

macro_rules! define_unsigned_ilog10 {
    ($($ty:ident => $impl_fn:ident,)*) => {$(
        #[inline]
        pub(in crate::num) const fn $ty(val: NonZero<$ty>) -> u32 {
            let result = $impl_fn(val.get());

            // SAFETY: Integer logarithm is monotonic non-decreasing, so the computed `result` cannot
            // exceed the value produced for the maximum input.
            unsafe { crate::hint::assert_unchecked(result <= const { $impl_fn($ty::MAX) }) };

            result
        }
    )*};
}

#[inline]
pub(in crate::num) const fn u8(val: NonZero<u8>) -> u32
//@ req <std::num::NonZero<u8>>.own(?t, val);
//@ ens is_ilog(10, val.get(), result) == true;
//@ on_unwind_ens false;
{
    //@ leak <std::num::NonZero<u8>>.own(t, val);
    //@ std::num::NonZero_u8_limits(val);
    let result = u8_impl(val.get());

    // SAFETY: Integer logarithm is monotonic non-decreasing, so the computed `result` cannot
    // exceed the value produced for the maximum input.
    unsafe { crate::hint::assert_unchecked(result <= const { u8_impl(u8::MAX) }) };

    result
}
#[inline]
pub(in crate::num) const fn u16(val: NonZero<u16>) -> u32
//@ req <std::num::NonZero<u16>>.own(?t, val);
//@ ens is_ilog(10, val.get(), result) == true;
//@ on_unwind_ens false;
{
    //@ leak <std::num::NonZero<u16>>.own(t, val);
    //@ std::num::NonZero_u16_limits(val);
    let result = u16_impl(val.get());

    // SAFETY: Integer logarithm is monotonic non-decreasing, so the computed `result` cannot
    // exceed the value produced for the maximum input.
    unsafe { crate::hint::assert_unchecked(result <= const { u16_impl(u16::MAX) }) };

    result
}
#[inline]
pub(in crate::num) const fn u32(val: NonZero<u32>) -> u32
//@ req <std::num::NonZero<u32>>.own(?t, val);
//@ ens is_ilog(10, val.get(), result) == true;
//@ on_unwind_ens false;
{
    //@ leak <std::num::NonZero<u32>>.own(t, val);
    //@ std::num::NonZero_u32_limits(val);
    let result = u32_impl(val.get());

    // SAFETY: Integer logarithm is monotonic non-decreasing, so the computed `result` cannot
    // exceed the value produced for the maximum input.
    unsafe { crate::hint::assert_unchecked(result <= const { u32_impl(u32::MAX) }) };

    result
}
#[inline]
pub(in crate::num) const fn u64(val: NonZero<u64>) -> u32
//@ req <std::num::NonZero<u64>>.own(?t, val);
//@ ens is_ilog(10, val.get(), result) == true;
//@ on_unwind_ens false;
{
    //@ leak <std::num::NonZero<u64>>.own(t, val);
    //@ std::num::NonZero_u64_limits(val);
    let result = u64_impl(val.get());

    // SAFETY: Integer logarithm is monotonic non-decreasing, so the computed `result` cannot
    // exceed the value produced for the maximum input.
    unsafe { crate::hint::assert_unchecked(result <= const { u64_impl(u64::MAX) }) };

    result
}
#[inline]
pub(in crate::num) const fn u128(val: NonZero<u128>) -> u32
//@ req <std::num::NonZero<u128>>.own(?t, val);
//@ ens is_ilog(10, val.get(), result) == true;
//@ on_unwind_ens false;
{
    //@ leak <std::num::NonZero<u128>>.own(t, val);
    //@ std::num::NonZero_u128_limits(val);
    let result = u128_impl(val.get());

    // SAFETY: Integer logarithm is monotonic non-decreasing, so the computed `result` cannot
    // exceed the value produced for the maximum input.
    unsafe { crate::hint::assert_unchecked(result <= const { u128_impl(u128::MAX) }) };

    result
}

#[inline]
pub(in crate::num) const fn usize(val: NonZero<usize>) -> u32
//@ req <std::num::NonZero<usize>>.own(?t, val);
//@ ens is_ilog(10, val.get(), result) == true;
//@ on_unwind_ens false;
{
    //@ leak <std::num::NonZero<usize>>.own(t, val);
    //@ std::num::NonZero_usize_limits(val);
    #[cfg(target_pointer_width = "16")]
    let impl_fn = u16;

    #[cfg(target_pointer_width = "32")]
    let impl_fn = u32;

    #[cfg(target_pointer_width = "64")]
    let impl_fn = u64;

    // SAFETY: We have selected the correct `impl_fn`, so the converting `val` to the argument is
    // safe.
    impl_fn(unsafe { NonZero::new_unchecked(val.get() as _) })
}

macro_rules! define_signed_ilog10 {
    ($($ty:ident => $impl_fn:ident,)*) => {$(
        // 0 < val <= $ty::MAX
        #[inline]
        pub(in crate::num) const fn $ty(val: $ty) -> Option<u32> {
            if val > 0 {
                let result = $impl_fn(val.cast_unsigned());

                // SAFETY: Integer logarithm is monotonic non-decreasing, so the computed `result`
                // cannot exceed the value produced for the maximum input.
                unsafe {
                    crate::hint::assert_unchecked(result <= const { $impl_fn($ty::MAX.cast_unsigned()) });
                }

                Some(result)
            } else {
                None
            }
        }
    )*};
}

// 0 < val <= $ty::MAX
#[inline]
pub(in crate::num) const fn i8(val: i8) -> Option<u32>
//@ req thread_token(?t);
//@ ens thread_token(t) &*& <std::option::Option<u32>>.own(t, result) &*& match result { Option::None => val <= 0, Option::Some(r) => 0 < val && is_ilog(10, val, r) };
//@ on_unwind_ens false;
{
    if val > 0 {
        let result = u8_impl(val.cast_unsigned());

        // SAFETY: Integer logarithm is monotonic non-decreasing, so the computed `result`
        // cannot exceed the value produced for the maximum input.
        unsafe {
            crate::hint::assert_unchecked(result <= const { u8_impl(i8::MAX.cast_unsigned()) });
        }

        //@ close u32_own(t, result);
        //@ close <std::option::Option<u32>>.own(t, std::option::Option::Some(result));
        Some(result)
    } else {
        //@ close <std::option::Option<u32>>.own(t, std::option::Option::None);
        None
    }
}
// 0 < val <= $ty::MAX
#[inline]
pub(in crate::num) const fn i16(val: i16) -> Option<u32>
//@ req thread_token(?t);
//@ ens thread_token(t) &*& <std::option::Option<u32>>.own(t, result) &*& match result { Option::None => val <= 0, Option::Some(r) => 0 < val && is_ilog(10, val, r) };
//@ on_unwind_ens false;
{
    if val > 0 {
        let result = u16_impl(val.cast_unsigned());

        // SAFETY: Integer logarithm is monotonic non-decreasing, so the computed `result`
        // cannot exceed the value produced for the maximum input.
        unsafe {
            crate::hint::assert_unchecked(result <= const { u16_impl(i16::MAX.cast_unsigned()) });
        }

        //@ close u32_own(t, result);
        //@ close <std::option::Option<u32>>.own(t, std::option::Option::Some(result));
        Some(result)
    } else {
        //@ close <std::option::Option<u32>>.own(t, std::option::Option::None);
        None
    }
}
// 0 < val <= $ty::MAX
#[inline]
pub(in crate::num) const fn i32(val: i32) -> Option<u32>
//@ req thread_token(?t);
//@ ens thread_token(t) &*& <std::option::Option<u32>>.own(t, result) &*& match result { Option::None => val <= 0, Option::Some(r) => 0 < val && is_ilog(10, val, r) };
//@ on_unwind_ens false;
{
    if val > 0 {
        let result = u32_impl(val.cast_unsigned());

        // SAFETY: Integer logarithm is monotonic non-decreasing, so the computed `result`
        // cannot exceed the value produced for the maximum input.
        unsafe {
            crate::hint::assert_unchecked(result <= const { u32_impl(i32::MAX.cast_unsigned()) });
        }

        //@ close u32_own(t, result);
        //@ close <std::option::Option<u32>>.own(t, std::option::Option::Some(result));
        Some(result)
    } else {
        //@ close <std::option::Option<u32>>.own(t, std::option::Option::None);
        None
    }
}
// 0 < val <= $ty::MAX
#[inline]
pub(in crate::num) const fn i64(val: i64) -> Option<u32>
//@ req thread_token(?t);
//@ ens thread_token(t) &*& <std::option::Option<u32>>.own(t, result) &*& match result { Option::None => val <= 0, Option::Some(r) => 0 < val && is_ilog(10, val, r) };
//@ on_unwind_ens false;
{
    if val > 0 {
        let result = u64_impl(val.cast_unsigned());

        // SAFETY: Integer logarithm is monotonic non-decreasing, so the computed `result`
        // cannot exceed the value produced for the maximum input.
        unsafe {
            crate::hint::assert_unchecked(result <= const { u64_impl(i64::MAX.cast_unsigned()) });
        }

        //@ close u32_own(t, result);
        //@ close <std::option::Option<u32>>.own(t, std::option::Option::Some(result));
        Some(result)
    } else {
        //@ close <std::option::Option<u32>>.own(t, std::option::Option::None);
        None
    }
}
// 0 < val <= $ty::MAX
#[inline]
pub(in crate::num) const fn i128(val: i128) -> Option<u32>
//@ req thread_token(?t);
//@ ens thread_token(t) &*& <std::option::Option<u32>>.own(t, result) &*& match result { Option::None => val <= 0, Option::Some(r) => 0 < val && is_ilog(10, val, r) };
//@ on_unwind_ens false;
{
    if val > 0 {
        let result = u128_impl(val.cast_unsigned());

        // SAFETY: Integer logarithm is monotonic non-decreasing, so the computed `result`
        // cannot exceed the value produced for the maximum input.
        unsafe {
            crate::hint::assert_unchecked(result <= const { u128_impl(i128::MAX.cast_unsigned()) });
        }

        //@ close u32_own(t, result);
        //@ close <std::option::Option<u32>>.own(t, std::option::Option::Some(result));
        Some(result)
    } else {
        //@ close <std::option::Option<u32>>.own(t, std::option::Option::None);
        None
    }
}

/// Instantiate this panic logic once, rather than for all the ilog methods
/// on every single primitive type.
#[cold]
#[track_caller]
pub(in crate::num) const fn panic_for_nonpositive_argument() -> !
//@ req thread_token(?t);
//@ ens false;
//@ on_unwind_ens thread_token(t);
{
    panic!("argument of integer logarithm must be positive")
}

}
    }

    /// The method `ilog10` of `impl NonZero<$Int>` (library/core/src/num/nonzero.rs, unsigned types).
    pub trait NonZeroIlog10 {
        fn ilog10(self) -> u32;
    }

    impl NonZeroIlog10 for NonZero<u8> {
        fn ilog10(self) -> u32
        //@ req <std::num::NonZero<u8>>.own(?t, self);
        //@ ens imp::int_log10::is_ilog(10, self.get(), result) == true;
        //@ on_unwind_ens false;
        {
            imp::int_log10::u8(self)
        }
    }

    impl NonZeroIlog10 for NonZero<u16> {
        fn ilog10(self) -> u32
        //@ req <std::num::NonZero<u16>>.own(?t, self);
        //@ ens imp::int_log10::is_ilog(10, self.get(), result) == true;
        //@ on_unwind_ens false;
        {
            imp::int_log10::u16(self)
        }
    }

    impl NonZeroIlog10 for NonZero<u32> {
        fn ilog10(self) -> u32
        //@ req <std::num::NonZero<u32>>.own(?t, self);
        //@ ens imp::int_log10::is_ilog(10, self.get(), result) == true;
        //@ on_unwind_ens false;
        {
            imp::int_log10::u32(self)
        }
    }

    impl NonZeroIlog10 for NonZero<u64> {
        fn ilog10(self) -> u32
        //@ req <std::num::NonZero<u64>>.own(?t, self);
        //@ ens imp::int_log10::is_ilog(10, self.get(), result) == true;
        //@ on_unwind_ens false;
        {
            imp::int_log10::u64(self)
        }
    }

    impl NonZeroIlog10 for NonZero<u128> {
        fn ilog10(self) -> u32
        //@ req <std::num::NonZero<u128>>.own(?t, self);
        //@ ens imp::int_log10::is_ilog(10, self.get(), result) == true;
        //@ on_unwind_ens false;
        {
            imp::int_log10::u128(self)
        }
    }

    impl NonZeroIlog10 for NonZero<usize> {
        fn ilog10(self) -> u32
        //@ req <std::num::NonZero<usize>>.own(?t, self);
        //@ ens imp::int_log10::is_ilog(10, self.get(), result) == true;
        //@ on_unwind_ens false;
        {
            imp::int_log10::usize(self)
        }
    }


    /// The method `checked_ilog10` of the signed integer types (library/core/src/num/int_macros.rs).
    pub trait SignedCheckedIlog10 {
        fn checked_ilog10(self) -> Option<u32>;
    }

    impl SignedCheckedIlog10 for i8 {
        fn checked_ilog10(self) -> Option<u32>
        //@ req thread_token(?t);
        //@ ens thread_token(t) &*& <std::option::Option<u32>>.own(t, result) &*& match result { Option::None => self <= 0, Option::Some(r) => 0 < self && imp::int_log10::is_ilog(10, self, r) };
        //@ on_unwind_ens false;
        {
            imp::int_log10::i8(self as i8)
        }
    }

    impl SignedCheckedIlog10 for i16 {
        fn checked_ilog10(self) -> Option<u32>
        //@ req thread_token(?t);
        //@ ens thread_token(t) &*& <std::option::Option<u32>>.own(t, result) &*& match result { Option::None => self <= 0, Option::Some(r) => 0 < self && imp::int_log10::is_ilog(10, self, r) };
        //@ on_unwind_ens false;
        {
            imp::int_log10::i16(self as i16)
        }
    }

    impl SignedCheckedIlog10 for i32 {
        fn checked_ilog10(self) -> Option<u32>
        //@ req thread_token(?t);
        //@ ens thread_token(t) &*& <std::option::Option<u32>>.own(t, result) &*& match result { Option::None => self <= 0, Option::Some(r) => 0 < self && imp::int_log10::is_ilog(10, self, r) };
        //@ on_unwind_ens false;
        {
            imp::int_log10::i32(self as i32)
        }
    }

    impl SignedCheckedIlog10 for i64 {
        fn checked_ilog10(self) -> Option<u32>
        //@ req thread_token(?t);
        //@ ens thread_token(t) &*& <std::option::Option<u32>>.own(t, result) &*& match result { Option::None => self <= 0, Option::Some(r) => 0 < self && imp::int_log10::is_ilog(10, self, r) };
        //@ on_unwind_ens false;
        {
            imp::int_log10::i64(self as i64)
        }
    }

    impl SignedCheckedIlog10 for i128 {
        fn checked_ilog10(self) -> Option<u32>
        //@ req thread_token(?t);
        //@ ens thread_token(t) &*& <std::option::Option<u32>>.own(t, result) &*& match result { Option::None => self <= 0, Option::Some(r) => 0 < self && imp::int_log10::is_ilog(10, self, r) };
        //@ on_unwind_ens false;
        {
            imp::int_log10::i128(self as i128)
        }
    }

    impl SignedCheckedIlog10 for isize {
        fn checked_ilog10(self) -> Option<u32>
        //@ req thread_token(?t);
        //@ ens thread_token(t) &*& <std::option::Option<u32>>.own(t, result) &*& match result { Option::None => self <= 0, Option::Some(r) => 0 < self && imp::int_log10::is_ilog(10, self, r) };
        //@ on_unwind_ens false;
        {
            imp::int_log10::i64(self as i64)
        }
    }

}
