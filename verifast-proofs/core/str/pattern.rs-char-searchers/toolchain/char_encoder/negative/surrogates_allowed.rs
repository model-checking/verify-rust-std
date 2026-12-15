#![allow(dead_code)]
const MAX_ONE_B:u32=0x80;
const MAX_TWO_B:u32=0x800;
const MAX_THREE_B:u32=0x10000;
const TAG_CONT:u8=0b1000_0000;
const TAG_TWO_B:u8=0b1100_0000;
const TAG_THREE_B:u8=0b1110_0000;
const TAG_FOUR_B:u8=0b1111_0000;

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
lem shift_pad_bits(r:i32,n:nat,hi:Z)
  req true;
  ens Z_shiftright(pad_bits(r,n,hi),n)==hi;
{match n {zero=>{} succ(n0)=>{shift_pad_bits(r/2,n0,hi);}}}
lem shift_right_u32(x:i32,n:nat)
  req 0<=x &*& x<4294967296;
  ens (x >> int_of_nat(n))==x/pow_nat(2,n) &*& 0<=x/pow_nat(2,n) &*& x/pow_nat(2,n)<=x;
{
  pow2_positive(n);
  let d=pow_nat(2,n);
  div_rem_nonneg(x,d);
  let q=x/d;
  let r=x%d;
  uint_rep_value(q,N32());
  let zq=uint_rep(q,N32());
  pad_bits_value(r,n,zq);
  shift_pad_bits(r,n,zq);
  shiftright_def(x,pad_bits(r,n,zq),n);
}
lem mask6(x:i32)
  req 0<=x;
  ens (x&63)==x%64 &*& 0<=x%64 &*& x%64<64;
{bitand_pow_nat(x,N6());div_rem_nonneg(x,64);}

lem tail_tag(x:i32)
 req 0<=x &*& x<64;
 ens (x|128)==x+128;
{
 uint_rep_value(x,N6());
 let z=uint_rep(x,N6());
 bitor_def(x,z,128,Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zsign(false),true),false),false),false),false),false),false),false));
}

lem head2_tag(x:i32)
 req 0<=x &*& x<32;
 ens ((x|128)|192)==x+192;
{
 uint_rep_value(x,N5());
 let z=uint_rep(x,N5());
 bitor_def(x,z,128,Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zsign(false),true),false),false),false),false),false),false),false));
 bitor_def(x|128,Z_or(z,Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zsign(false),true),false),false),false),false),false),false),false)),192,Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zsign(false),true),true),false),false),false),false),false),false));
}

lem head3_tag(x:i32)
 req 0<=x &*& x<16;
 ens ((x|128)|224)==x+224;
{
 uint_rep_value(x,N4());
 let z=uint_rep(x,N4());
 bitor_def(x,z,128,Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zsign(false),true),false),false),false),false),false),false),false));
 bitor_def(x|128,Z_or(z,Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zsign(false),true),false),false),false),false),false),false),false)),224,Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zsign(false),true),true),true),false),false),false),false),false));
}

lem head4_tag(x:i32)
 req 0<=x &*& x<8;
 ens (x|240)==x+240;
{
 uint_rep_value(x,N3());
 let z=uint_rep(x,N3());
 bitor_def(x,z,240,Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zdigit(Zsign(false),true),true),true),true),false),false),false),false));
}

lem mod_small(x:i32,d:i32)
 req 0<=x &*& x<d;
 ens x/d==0 &*& x%d==x;
{div_rem_nonneg_unique(x,d,0,x);}
lem char_encoding_valid(c:char)
  req 0 <= c as u32 &*& c as u32 <= 0x10ffff;
  ens is_valid_utf8(char_utf8(c)) == true &*& length(char_utf8(c)) == char_len_utf8(c) &*& utf8_seq_len(head(char_utf8(c))) == char_len_utf8(c);
{
  let code=c as u32;
  if code < 0x80 {
    positive_integer(128-code);
  } else {
    shift_right_u32(code,N0());
    div_rem_nonneg_unique(code,1,code,0);
    mask6(code);
    positive_integer(64-code%64);
    tail_tag(code%64);
    shift_right_u32(code,N6());
    div_rem_nonneg(code,64);
    if code < 0x800 {
      positive_integer(code/64-1);
      positive_integer(32-code/64);
      mask6(code/64);
      mod_small(code/64,64);
      head2_tag(code/64);
      assert is_valid_utf8(char_utf8(c)) == true;
    } else {
      mask6(code/64);
      positive_integer(64-(code/64)%64);
      tail_tag((code/64)%64);
      shift_right_u32(code,N12());
      div_rem_nonneg(code,4096);
      if code < 0x10000 {
        positive_integer(16-code/4096);
        mask6(code/4096);
        mod_small(code/4096,64);
        head3_tag(code/4096);
        if code/4096==0 {
          positive_integer(code/64-31);
          positive_integer(64-code/64);
          mod_small(code/64,64);
        }
        if code/4096==13 {
          positive_integer(4096-code%4096);
          positive_integer(code/64-831);
          positive_integer(864-code/64);
          div_rem_nonneg_unique(code/64,64,13,code/64-832);
        }
        assert is_valid_utf8(char_utf8(c)) == true;
      } else {
        mask6(code/4096);
        positive_integer(64-(code/4096)%64);
        tail_tag((code/4096)%64);
        shift_right_u32(code,N18());
        div_rem_nonneg(code,262144);
        positive_integer(5-code/262144);
        mask6(code/262144);
        mod_small(code/262144,64);
        head4_tag(code/262144);
        if code/262144==0 {
          positive_integer(code/4096-15);
          positive_integer(64-code/4096);
          mod_small(code/4096,64);
        }
        if code/262144==4 {
          positive_integer(code/4096-255);
          positive_integer(272-code/4096);
          div_rem_nonneg_unique(code/4096,64,4,code/4096-256);
        }
        assert is_valid_utf8(char_utf8(c)) == true;
      }
    }
  }
}

@*/

const fn len_utf8(code:u32)->usize
//@ req true;
//@ ens result == char_len_utf8(code as char);
//@ on_unwind_ens false;
{
    match code {
        ..MAX_ONE_B => 1,
        ..MAX_TWO_B => 2,
        ..MAX_THREE_B => 3,
        _ => 4,
    }
}

pub const unsafe fn encode_utf8_raw_unchecked(code:u32,dst:*mut u8)
//@ req dst[..char_len_utf8(code as char)] |-> ?old;
//@ ens dst[..char_len_utf8(code as char)] |-> char_utf8(code as char);
//@ on_unwind_ens false;
{
    let len = len_utf8(code);
    unsafe {
        if len == 1 {
            *dst = code as u8;
            //@ open array(dst+1,0,_);
            //@ close array(dst+1,0,[]);
            return;
        }
        let last1 = (code >> 0 & 0x3F) as u8 | TAG_CONT;
        let last2 = (code >> 6 & 0x3F) as u8 | TAG_CONT;
        let last3 = (code >> 12 & 0x3F) as u8 | TAG_CONT;
        let last4 = (code >> 18 & 0x3F) as u8 | TAG_FOUR_B;
        if len == 2 {
            *dst = last2 | TAG_TWO_B;
            *dst.add(1) = last1;
            //@ open array(dst+2,0,_);
            //@ close array(dst+2,0,[]);
            return;
        }
        if len == 3 {
            *dst = last3 | TAG_THREE_B;
            *dst.add(1) = last2;
            *dst.add(2) = last1;
            //@ open array(dst+3,0,_);
            //@ close array(dst+3,0,[]);
            return;
        }
        *dst = last4;
        *dst.add(1) = last3;
        *dst.add(2) = last2;
        *dst.add(3) = last1;
        //@ open array(dst+4,0,_);
        //@ close array(dst+4,0,[]);
    }
}
// The panic branch is unreachable under this unit's stated buffer precondition.
// This local macro keeps the source invocation; only its unreachable expansion is abstracted.
macro_rules! const_panic { ($msg:literal, $($rest:tt)*) => { panic!($msg) }; }

pub const unsafe fn from_utf8_unchecked_mut(v:&mut [u8])->&mut str
//@ req [?f](v as *u8)[..v.len()] |-> ?bs &*& slice_ptr_valid::<u8>(v as *u8,v.len()) == true &*& is_valid_utf8(bs) == true;
//@ ens [f](v as *u8)[..v.len()] |-> bs &*& result as *u8 == v as *u8 &*& result.len() == v.len();
//@ on_unwind_ens false;
{ unsafe { &mut *(v as *mut [u8] as *mut str) } }

pub const unsafe fn encode_utf8_raw(code:u32,dst:&mut [u8])->&mut [u8]
//@ req (dst as *u8)[..dst.len()] |-> ?bs0 &*& char_len_utf8(code as char) <= dst.len();
/*@ ens (dst as *u8)[..char_len_utf8(code as char)] |-> char_utf8(code as char) &*&
    (dst as *u8+char_len_utf8(code as char))[..dst.len()-char_len_utf8(code as char)] |-> drop(char_len_utf8(code as char),bs0) &*&
    result as *u8 == dst as *u8 &*& result.len()==char_len_utf8(code as char) &*& slice_ptr_valid::<u8>(result as *u8,result.len()) == true;
@*/
//@ on_unwind_ens false;
{
    //@ open array(dst as *u8,dst.len(),bs0);
    //@ points_to_limits(dst as *u8);
    //@ close array(dst as *u8,dst.len(),bs0);
    //@ array_inv::<u8>();
    //@ align_of_u8();
    //@ div_rem_nonneg_unique((dst as *u8) as usize,1,(dst as *u8) as usize,0);
    //@ assert slice_ptr_valid::<u8>(dst as *u8,dst.len()) == true;
    let len = len_utf8(code);
    if dst.len() < len {
        const_panic!(
            "encode_utf8: buffer does not have enough bytes to encode code point",
            "encode_utf8: need {len} bytes to encode U+{code:04X} but buffer has just {dst_len}",
            code: u32 = code,
            len: usize = len,
            dst_len: usize = dst.len(),
        );
    }
    //@ open array(dst as *u8,dst.len(),bs0);
    //@ close array(dst as *u8,dst.len(),bs0);
    let proof_dst1=dst.as_mut_ptr();
    //@ array_split(dst as *u8,len);
    unsafe { encode_utf8_raw_unchecked(code, proof_dst1) };
    //@ array_join(dst as *u8);
    let proof_dst2=dst.as_mut_ptr();
    //@ array_split(dst as *u8,len);
    unsafe { core::slice::from_raw_parts_mut(proof_dst2, len) }
}

pub const unsafe fn source_char_encode_utf8(value:char,dst:&mut [u8])->&mut str
//@ req (dst as *u8)[..dst.len()] |-> ?bs0 &*& char_len_utf8(value) <= dst.len() &*& is_unicode_scalar_value(value) == true;
/*@ ens (dst as *u8)[..char_len_utf8(value)] |-> char_utf8(value) &*&
    (dst as *u8+char_len_utf8(value))[..dst.len()-char_len_utf8(value)] |-> drop(char_len_utf8(value),bs0) &*&
    result as *u8 == dst as *u8 &*& result.len()==char_len_utf8(value) &*&
    is_valid_utf8(char_utf8(value)) == true &*& utf8_seq_len(head(char_utf8(value)))==char_len_utf8(value);
@*/
//@ on_unwind_ens false;
{
    //@ char_encoding_valid(value);
    unsafe { from_utf8_unchecked_mut(encode_utf8_raw(value as u32, dst)) }
}

fn main() {}
