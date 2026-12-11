#!/usr/bin/env python3
from pathlib import Path
import hashlib,json,re
root=Path(__file__).resolve().parent
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
def clean(s):return re.sub(r'//[^\n]*',' ',re.sub(r'/\*.*?\*/',' ',s,flags=re.S))
def body(s,marker):
 s=clean(s);a=s.index('{',s.index(marker));b=a+1;d=1
 while d:
  if s[b]=='{':d+=1
  elif s[b]=='}':d-=1
  b+=1
 return s[a+1:b-1]
def norm(s):return re.sub(r'\s+','',clean(s))
unit=root/'scalar_foundations.rs';methods=root/'sources/char_methods.rs';constants=root/'sources/char_mod.rs';result=root/'sources/result.rs'
u=unit.read_text()
assert norm(body(u,'const fn len_utf8('))==norm(body(methods.read_text(),'\nconst fn len_utf8('))
assert norm(body(u,'fn source_char_len_utf8('))==norm(body(methods.read_text(),'pub const fn len_utf8(').replace('self','value'))
assert norm(body(u,'fn source_result_expect<'))==norm(body(result.read_text(),'pub fn expect(').replace('self','value'))
for name in ('MAX_ONE_B','MAX_TWO_B','MAX_THREE_B'):
 v=lambda s:int(re.search(r'const\s+'+name+r'\s*:\s*u32\s*=\s*([^;]+);',s).group(1).replace('_',''),0)
 assert v(u)==v(constants.read_text())
assert not re.search(r'\bassume\s*\(|assume_correct',u)
record={'pinned_commit':'f94155ef2983580c9c012740b75793df2922d2e5','files':{str(p):sha(p) for p in (unit,methods,constants,result)},'exact_bodies_bound':['char helper len_utf8','char::len_utf8 (receiver renamed to parameter)','Result::expect (receiver renamed to parameter)'],'constant_values_bound':['MAX_ONE_B','MAX_TWO_B','MAX_THREE_B'],'result_expect_scope':'Ok branch only; proves generic payload identity and no unwind. Err helper has verified false precondition and unreachable implementation. No Err behavior or panic internals asserted.','exposure_adjustments':['conditional proof functions marked unsafe','method receivers become free function parameters'],'local_assumptions_count':0}
(root/'SCALAR_SOURCE_BINDING.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record,indent=2))
