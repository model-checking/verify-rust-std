#![allow(dead_code)]
#![feature(core_intrinsics)]
use core::mem::transmute;

pub struct CharTryFromError(());

/*@
fix N0()->nat { zero }
fix N3()->nat { succ(succ(succ(zero))) }
fix N4()->nat { succ(succ(succ(succ(zero)))) }
fix N5()->nat { succ(succ(succ(succ(succ(zero))))) }
fix N6()->nat { succ(succ(succ(succ(succ(succ(zero)))))) }
fix N8()->nat { succ(succ(succ(succ(succ(succ(succ(succ(zero)))))))) }
fix N12()->nat { succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(zero)))))))))))) }
fix N18()->nat { succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(zero)))))))))))))))))) }
fix N32()->nat { succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(zero)))))))))))))))))))))))))))))))) }
fix uint_rep(x:i32,n:nat)->Z {
  match n {zero=>Zsign(false),succ(n0)=>Zdigit(uint_rep(x/2,n0),x%2==1)}
}
fix pad_bits(r:i32,n:nat,hi:Z)->Z {
  match n {zero=>hi,succ(n0)=>Zdigit(pad_bits(r/2,n0,hi),r%2==1)}
}
lem nat_nonnegative(n:nat)
 req true;
 ens 0<=int_of_nat(n);
{match n {zero=>{} succ(n0)=>{nat_nonnegative(n0);}}}
lem positive_integer(d:i32)
 req 0<d;
 ens 1<=d;
{
 int_of_nat_of_int(d);
 match nat_of_int(d) {zero=>{} succ(n0)=>{nat_nonnegative(n0);}}
}
lem small_bit(r:i32)
 req 0<=r &*& r<2;
 ens r==0 || r==1;
{
 positive_integer(2-r);
 if r<=0 {} else {positive_integer(r);}
}
lem pow2_positive(n:nat)
  req true;
  ens 0<pow_nat(2,n);
{ match n {zero=>{} succ(n0)=>{pow2_positive(n0);}} }
lem uint_rep_value(x:i32,n:nat)
  req 0<=x &*& x<pow_nat(2,n);
  ens int_of_Z(uint_rep(x,n))==x;
{
  match n {
    zero=>{}
    succ(n0)=>{pow2_positive(n0);div_rem_nonneg(x,2);small_bit(x%2);uint_rep_value(x/2,n0); if x%2==1 {} else {assert x%2==0;} }
  }
}
lem pad_bits_value(r:i32,n:nat,hi:Z)
  req 0<=r &*& r<pow_nat(2,n);
  ens int_of_Z(pad_bits(r,n,hi))==pow_nat(2,n)*int_of_Z(hi)+r;
{
  match n {
    zero=>{}
    succ(n0)=>{pow2_positive(n0);div_rem_nonneg(r,2);small_bit(r%2);pad_bits_value(r/2,n0,hi); if r%2==1 {} else {assert r%2==0;} }
  }
}
fix N11()->nat {succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(zero)))))))))))}

lem xor_pad_bits_zero(r:i32,n:nat,hi1:Z,hi2:Z)
 req true;
 ens Z_xor(pad_bits(r,n,hi1),pad_bits(0,n,hi2))==pad_bits(r,n,Z_xor(hi1,hi2));
{
 match n {zero=>{} succ(n0)=>{xor_pad_bits_zero(r/2,n0,hi1,hi2); if r%2==1 {} else {}}}
}

lem make_uint_rep(x:i32,n:nat)->Z
 req 0<=x &*& x<pow_nat(2,n);
 ens int_of_Z(result)==x;
{
 match n {
  zero=>{return Zsign(false);}
  succ(n0)=>{
   pow2_positive(n0); div_rem_nonneg(x,2); small_bit(x%2);
   let z=make_uint_rep(x/2,n0);
   if x%2==1 {return Zdigit(z,true);} else {assert x%2==0;return Zdigit(z,false);}
  }
 }
}
lem xor_zero(z:Z)
 req true;
 ens Z_xor(z,Zsign(false))==z;
{match z {Zsign(b)=>{if b {} else {}} Zdigit(z0,b)=>{}}}
lem pad_xor_value(r:i32,n:nat,hi1:Z,hi2:Z)->Z
 req 0<=r &*& r<pow_nat(2,n);
 ens int_of_Z(result)==pow_nat(2,n)*int_of_Z(hi1)+r &*&
     int_of_Z(Z_xor(result,pad_bits(0,n,hi2)))==pow_nat(2,n)*int_of_Z(Z_xor(hi1,hi2))+r;
{
 match n {
  zero=>{return hi1;}
  succ(n0)=>{
   pow2_positive(n0);div_rem_nonneg(r,2);small_bit(r%2);
   let z=pad_xor_value(r/2,n0,hi1,hi2);
   if r%2==1 {return Zdigit(z,true);} else {assert r%2==0;return Zdigit(z,false);}
  }
 }
}
lem scalar_guard_arithmetic(i:u32)
 req is_unicode_scalar_value(i as char)==true;
 ens 0x800 <= (i^0xD800) &*& (i^0xD800)-0x800 < 0x110000-0x800;
{
 div_rem_nonneg(i,2048);
 let d=i/2048;
 let r=i%2048;
 div_rem_nonneg(d,32);
 let h=d/32;
 let p=d%32;
 positive_integer(17-h);
 if h==0 {} else {positive_integer(h);}
 let zh=make_uint_rep(h,N5());
 xor_zero(zh);
 pad_bits_value(p,N5(),zh);
 let hi=pad_bits(p,N5(),zh);
 let maskhi=uint_rep(27,N5());
 let zi=pad_xor_value(r,N11(),hi,maskhi);
 let zm=pad_bits(0,N11(),maskhi);

 if p<1 {
  positive_integer(1-p);
  assert p==0;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+27;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<2 {
  positive_integer(2-p);
  assert p==1;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+26;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<3 {
  positive_integer(3-p);
  assert p==2;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+25;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<4 {
  positive_integer(4-p);
  assert p==3;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+24;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<5 {
  positive_integer(5-p);
  assert p==4;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+31;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<6 {
  positive_integer(6-p);
  assert p==5;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+30;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<7 {
  positive_integer(7-p);
  assert p==6;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+29;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<8 {
  positive_integer(8-p);
  assert p==7;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+28;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<9 {
  positive_integer(9-p);
  assert p==8;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+19;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<10 {
  positive_integer(10-p);
  assert p==9;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+18;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<11 {
  positive_integer(11-p);
  assert p==10;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+17;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<12 {
  positive_integer(12-p);
  assert p==11;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+16;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<13 {
  positive_integer(13-p);
  assert p==12;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+23;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<14 {
  positive_integer(14-p);
  assert p==13;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+22;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<15 {
  positive_integer(15-p);
  assert p==14;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+21;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<16 {
  positive_integer(16-p);
  assert p==15;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+20;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<17 {
  positive_integer(17-p);
  assert p==16;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+11;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<18 {
  positive_integer(18-p);
  assert p==17;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+10;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<19 {
  positive_integer(19-p);
  assert p==18;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+9;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<20 {
  positive_integer(20-p);
  assert p==19;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+8;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<21 {
  positive_integer(21-p);
  assert p==20;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+15;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<22 {
  positive_integer(22-p);
  assert p==21;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+14;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<23 {
  positive_integer(23-p);
  assert p==22;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+13;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<24 {
  positive_integer(24-p);
  assert p==23;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+12;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<25 {
  positive_integer(25-p);
  assert p==24;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+3;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<26 {
  positive_integer(26-p);
  assert p==25;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+2;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<27 {
  positive_integer(27-p);
  assert p==26;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+1;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<28 {
  positive_integer(28-p);
  assert p==27;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+0;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<29 {
  positive_integer(29-p);
  assert p==28;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+7;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<30 {
  positive_integer(30-p);
  assert p==29;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+6;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<31 {
  positive_integer(31-p);
  assert p==30;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+5;
  bitxor_def(i,zi,0xD800,zm);
 } else if p<32 {
  positive_integer(32-p);
  assert p==31;
  assert int_of_Z(Z_xor(hi,maskhi))==32*h+4;
  bitxor_def(i,zi,0xD800,zm);
 } else {}
}
@*/


const unsafe fn source_u32_wrapping_sub(value:u32,rhs:u32)->u32
//@ req rhs <= value;
//@ ens result == value - rhs;
//@ on_unwind_ens false;
{
    core::intrinsics::wrapping_sub(value,rhs)
}

const unsafe fn char_try_from_u32(i:u32)->Result<char,CharTryFromError>
//@ req is_unicode_scalar_value(i as char) == true &*& 0x800 <= (i ^ 0xD800) &*& (i ^ 0xD800) - 0x800 < 0x110000 - 0x800;
//@ ens match result { Result::Ok(c) => c as u32 == i, Result::Err(e) => false };
//@ on_unwind_ens false;
{
    if source_u32_wrapping_sub(i ^ 0xD800, 0x800) >= 0x110000 - 0x800 {
        Err(CharTryFromError(()))
    } else {
        Ok(unsafe { transmute(i) })
    }
}

const unsafe fn source_result_is_ok<T,E>(value:*const Result<T,E>)->bool
//@ req [?f](*value |-> ?r);
//@ ens [f](*value |-> r) &*& match r { Result::Ok(v) => result == true, Result::Err(e) => result == false };
//@ on_unwind_ens false;
{
    matches!(*value,Ok(_))
}

pub const unsafe fn from_u32_unchecked(i:u32)->char
//@ req is_unicode_scalar_value(i as char) == true;
//@ ens result as u32 == i &*& is_unicode_scalar_value(result) == true;
//@ on_unwind_ens false;
{
    //@ scalar_guard_arithmetic(i);
    // The source's unsafe precondition check runs this same predicate.
    let checked = char_try_from_u32(i);
    let valid = source_result_is_ok(&raw const checked);
    assert!(valid);
    unsafe { transmute(i) }
}
pub const unsafe fn source_conversion_with_optional_check(i:u32, checks_enabled:bool)->char
//@ req is_unicode_scalar_value(i as char) == true;
//@ ens result as u32 == i &*& is_unicode_scalar_value(result) == true;
//@ on_unwind_ens false;
{
    if checks_enabled {
        //@ scalar_guard_arithmetic(i);
        let checked = char_try_from_u32(i);
        let valid = source_result_is_ok(&raw const checked);
        assert!(valid);
    }
    unsafe { transmute(i) }
}
fn main() {}

