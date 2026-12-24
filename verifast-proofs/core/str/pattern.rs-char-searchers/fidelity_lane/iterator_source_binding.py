#!/usr/bin/env python3
from pathlib import Path
import hashlib,json,re
root=Path(__file__).resolve().parent
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
def clean(s):
 return re.sub(r'//[^\n]*',' ',re.sub(r'/\*.*?\*/',' ',s,flags=re.S))
def spans(s,marker):
 result=[];pos=0
 while True:
  pos=s.find(marker,pos)
  if pos<0:return result
  left=s.index('{',pos);right=left+1;depth=1
  while depth:
   if s[right]=='{':depth+=1
   elif s[right]=='}':depth-=1
   right+=1
  result.append((left+1,right-1));pos=right

def bodies(s,marker):
 s=clean(s);return [s[a:b] for a,b in spans(s,marker)]
def tokens(s):
 return re.findall(r"(?:[A-Za-z_][A-Za-z_0-9]*|\d+|::|->|=>|[!$%&()*+,\-./:;<=>?@\[\]^{|}~])",clean(s))

pinned=root/'sources/str_iter.rs';unit=root/'iterators_bridge.rs';original=root/'iterators_original.rs'
src=pinned.read_text();new=unit.read_text();old=clean(new)
for name in ('next','next_back'):
 pin_bodies=bodies(src,'fn '+name+'(')[:2]
 unit_spans=spans(old,'pub unsafe fn '+name+'(')
 assert len(pin_bodies)==len(unit_spans)==2
 for (a,b),body in reversed(list(zip(unit_spans,pin_bodies))):old=old[:a]+'\n'+body+'\n'+old[b:]
# Free-function extraction changes only the receiver syntax and delegates to the
# already checked local constructor; native refinement checks let normalization.
str_source=root/'sources/str_mod.rs'
for name,marker in [('chars','source_str_chars'),('char_indices','source_str_char_indices')]:
 body=bodies(str_source.read_text(),'pub fn '+name+'(')[0]
 body=body.replace('self.as_bytes()','haystack.as_bytes()').replace('self.chars()','source_str_chars(haystack)')
 a,b=spans(old,'fn '+marker)[0]
 old=old[:a]+'\n'+body+'\n'+old[b:]
original.write_text(old)
# Capture-free methods plus the forward indexed method have a native MIR bridge.
# The captured reverse-indexed method remains a documented refinement limitation.
for label,content in [('original',old),('verified',clean(new))]:
 a,b=spans(content,'pub unsafe fn next_back(')[1]
 start=content.rfind('pub unsafe fn next_back(',0,a)
 content=content[:start]+content[b+1:]
 (root/('iterators_three_'+label+'.rs')).write_text(content)
validators=root/'allowed_validations/included.rs';vsrc=root/'sources/str_validations.rs'
for name in ('utf8_first_byte','utf8_acc_cont_byte','utf8_is_cont_byte','next_code_point','next_code_point_reverse'):
 assert tokens(bodies(validators.read_text(),'fn '+name)[0])==tokens(bodies(vsrc.read_text(),'fn '+name)[0]),name
assert validators.read_text().count('assume_correct')==5
assert re.search(r'\bassume\s*\(',unit.read_text()) is None
assert re.search(r'assume_correct',unit.read_text()) is None
record={'pinned_commit':'f94155ef2983580c9c012740b75793df2922d2e5','files':{str(p):sha(p) for p in (pinned,unit,original,vsrc,validators,str_source)},'source_bound_original_methods':['Chars::next','Chars::next_back','CharIndices::next','CharIndices::next_back','str::chars','str::char_indices'],'verification_transformations':['Option::map lowered to match; native refinement separately checked','conditional proof methods exposed as unsafe inherent methods in local exact-layout types'],'allowed_validation_body_bindings':['utf8_first_byte','utf8_acc_cont_byte','utf8_is_cont_byte','next_code_point','next_code_point_reverse'],'allowed_local_assume_correct_count':5,'semantic_equivalence_established_by_this_script':False,'native_refinement_limitation':'CharIndices::next_back captures shared field references and calls slice::Iter::len; unconditional readonly inliner rejects possible side effects/panic. No blanket purity exemption added.', 'remaining_nonallowed_imported_contracts':[],'dependency_discharge':{'char::from_u32_unchecked':'CONVERSION_SOURCE_BINDING.json; native304 on frozen integrated runtime','str::as_bytes':'SUPPORT_SOURCE_BINDING.json; native50 on frozen integrated runtime'},'bound_for_char_indices':'front_offset + remaining_byte_length <= usize::MAX; required by original construction and preserved by both iterator directions'}
(root/'ITERATOR_SOURCE_BINDING.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record,indent=2))
