#!/usr/bin/env python3
from pathlib import Path
import hashlib,json,re
r=Path(__file__).resolve().parent
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
clean=lambda s:re.sub(r'//[^\n]*',' ',re.sub(r'/\*.*?\*/',' ',s,flags=re.S))
def body(s,marker):
 s=clean(s);a=s.index('{',s.index(marker));b=a+1;d=1
 while d:
  if s[b]=='{':d+=1
  elif s[b]=='}':d-=1
  b+=1
 return s[a+1:b-1]
norm=lambda s:re.sub(r'\s+','',clean(s))
unit=r/'scalar_conversion_final.rs';conv=r/'sources/char_convert.rs';num=r/'sources/uint_macros.rs';result=r/'sources/result.rs';ub=r/'sources/ub_checks.rs';u=unit.read_text()
a=norm(body(u,'fn source_u32_wrapping_sub(')).replace('core::','').replace('value','self')
b=norm(body(num.read_text(),'pub const fn wrapping_sub('));assert a==b,(a,b)
a=norm(body(u,'fn source_result_is_ok<')).replace('value','self');b=norm(body(result.read_text(),'pub const fn is_ok('));assert a==b,(a,b)
a=norm(body(u,'fn char_try_from_u32(')).replace('source_u32_wrapping_sub(i^0xD800,0x800)','(i^0xD800).wrapping_sub(0x800)')
b=norm(body(conv.read_text(),'fn char_try_from_u32('));assert a==b,(a,b)
assert 'req is_unicode_scalar_value(i as char) == true;' in u
assert 'if checks_enabled {' in u
assert 'char_try_from_u32(i).is_ok()' in conv.read_text()
assert 'unsafe { super::convert::from_u32_unchecked(i) }' in (r/'sources/char_methods.rs').read_text()
assert not re.search(r'\bassume\s*\(|assume_correct',u)
bitops=r.parent/'toolchain/upstream/bitops.gh';nat=r.parent/'toolchain/upstream/nat.gh'
record={'pinned_commit':'f94155ef2983580c9c012740b75793df2922d2e5','files':{str(p):sha(p) for p in (unit,conv,num,result,ub,r/'sources/char_methods.rs',r/'BITOPS_PORT.rsspec',r/'BITXOR_PORT_ADDITION.rsspec.fragment',bitops,nat)},'source_bound_bodies':['char::from_u32_unchecked public method: exact one-call delegation to checked conversion','u32::wrapping_sub: intrinsic body with receiver parameter exposed','Result::is_ok: exact matches expression, reference exposed as raw proof parameter','char_try_from_u32: exact body modulo call to separately checked u32 wrapper'],'public_conversion_precondition':'is_unicode_scalar_value(i as char)==true; no additional arithmetic hypothesis','native_receipt':'receipts/scalar_conversion_uniform_runtime/RESULT.json','negative_control_receipt':'receipts/scalar_conversion_negative_identity/RESULT.json','arithmetic_facts':'Native proved XOR operand>=0x800 and XOR operand<0x110000 for every Unicode scalar','new_math_trust':'Exact general bitxor_def port from shipped bitops.gh; not a scalar-specific assumed theorem. Port file also retains encoder lane general primitives.','optional_ub_check_composition':'Original macro optionally evaluates a pure scalar-validity check and panics only on failure. Native304 proof independently covers both values of checks_enabled, proves any executed check true and proves scalar transmute validity. The source macro panicking path is unreachable under this precondition; no whole-macro MIR refinement pass claimed.','whole_original_conversion_mir_refinement_pass':False,'independent_native_z3_crosscheck':'receipts/scalar_guard_z3/RESULT.json'}
record.pop('negative_control_receipt',None)
record.pop('independent_native_z3_crosscheck',None)
(r/'CONVERSION_SOURCE_BINDING.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record,indent=2))
