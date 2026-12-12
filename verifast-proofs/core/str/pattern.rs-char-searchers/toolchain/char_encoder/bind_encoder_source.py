#!/usr/bin/env python3
"""Bind proof runtime expressions to exact pinned std bodies, then emit a source projection."""
from pathlib import Path
import hashlib,json,re
root=Path(__file__).resolve().parent
sources=root/'sources' if (root/'sources').exists() else root.parent.parent/'fidelity_lane/sources'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def clean(s):return re.sub(r'//[^\n]*',' ',re.sub(r'/\*.*?\*/',' ',s,flags=re.S))
def body_span(s,marker):
 a=s.index('{',s.index(marker));b=a+1;depth=1
 while depth:
  if s[b]=='{':depth+=1
  elif s[b]=='}':depth-=1
  b+=1
 return a+1,b-1
def body(s,marker):
 s=clean(s);a,b=body_span(s,marker);return s[a:b]
def norm(s):return re.sub(r'\s+','',clean(s))
unit=root/'encoder_concrete.rs';methods=sources/'char_methods.rs';constants=sources/'char_mod.rs';converts=sources/'str_converts.rs'
u=unit.read_text();m=methods.read_text();c=constants.read_text();conv=converts.read_text()
assert not re.search(r'\bassume\s*\(|assume_correct',u)
bound=[]
for marker,src,source_marker in [
 ('const fn len_utf8(',m,'\nconst fn len_utf8('),
 ('pub const unsafe fn encode_utf8_raw_unchecked(',m,'pub const unsafe fn encode_utf8_raw_unchecked('),
 ('pub const unsafe fn from_utf8_unchecked_mut(',conv,'pub const unsafe fn from_utf8_unchecked_mut('),
]:
 assert norm(body(u,marker))==norm(body(src,source_marker)),marker
 bound.append(marker)
public=body(m,'pub const fn encode_utf8(self,').replace('self as u32','value as u32')
assert norm(body(u,'pub const unsafe fn source_char_encode_utf8('))==norm(public)
bound.append('char::encode_utf8; alpha-renaming self to value in standalone proof entry')
raw=body(m,'pub const fn encode_utf8_raw(').replace('slice::from_raw_parts_mut','core::slice::from_raw_parts_mut')
current=body(u,'pub const unsafe fn encode_utf8_raw(')
current=current.replace('let proof_dst1=dst.as_mut_ptr();','').replace('let proof_dst2=dst.as_mut_ptr();','')
current=current.replace('code, proof_dst1','code, dst.as_mut_ptr()').replace('proof_dst2, len','dst.as_mut_ptr(), len')
assert norm(current)==norm(raw)
bound.append('char::encode_utf8_raw; two as_mut_ptr expressions lifted to fresh locals; native refinement checked separately')
for name in ['MAX_ONE_B','MAX_TWO_B','MAX_THREE_B','TAG_CONT','TAG_TWO_B','TAG_THREE_B','TAG_FOUR_B']:
 value=lambda s:int(re.search(r'const\s+'+name+r'\s*:\s*u(?:8|32)\s*=\s*([^;]+);',s).group(1).replace('_',''),0)
 assert value(u)==value(c),name
projection=clean(u);a,b=body_span(projection,'pub const unsafe fn encode_utf8_raw(');projection=projection[:a]+raw+projection[b:]
orig=root/'encoder_original.rs';orig.write_text(projection)
files=[unit,orig,methods,constants,converts]
record={
 'pinned_commit':'f94155ef2983580c9c012740b75793df2922d2e5',
 'files':{str(p):sha(p) for p in files},
 'primary_sources':{p.name:json.loads((Path(str(p)+'.json') if Path(str(p)+'.json').exists() else p.with_suffix('.json')).read_text()) for p in [methods,constants,converts]},
 'bound_bodies':bound,
 'proof_precondition':'Allocated mutable byte buffer of length at least char_len_utf8(value), with value a Unicode scalar. A 4-byte buffer satisfies the length requirement for every scalar.',
 'proved_postcondition':'Exact source encoder bytes, unchanged buffer tail, returned data pointer and encoded length, is_valid_utf8 of output, lead-byte sequence length equals encoded length, and no unwind within the precondition.',
 'projection_transforms':['Ghost annotations removed in original projection.','Core path qualification slice::from_raw_parts_mut becomes core::slice::from_raw_parts_mut.','Public safe source functions become unsafe standalone proof entries so sufficient-buffer partial contracts may be stated. Runtime bodies remain source-bound.','char::encode_utf8 receiver self is alpha-renamed to value.','Local const_panic macro preserves invocation but uses panic!(first_message); its branch is unreachable under the proved sufficient-buffer precondition. Short-buffer behavior is not claimed.'],
 'local_assumptions_count':0,
 'arithmetic_TCB':'Three generic bit-operations laws ported verbatim in meaning from pinned VeriFast bitops.gh. No encoder or UTF-8 property is assumed; see ARITHMETIC_TCB.md.',
 'native_refinement_scope':'Projection against proof unit; checks fresh-local lifting. This does not claim whole-crate refinement or out-of-precondition panic-expansion equivalence.'
}
(root/'ENCODER_SOURCE_BINDING.json').write_text(json.dumps(record,indent=2)+'\n')
print('PASS: all five runtime bodies and seven constants source-bound; original projection emitted')
