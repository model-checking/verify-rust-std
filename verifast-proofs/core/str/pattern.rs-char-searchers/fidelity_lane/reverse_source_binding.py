#!/usr/bin/env python3
from pathlib import Path
import hashlib,json,re
r=Path(__file__).resolve().parent
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
clean=lambda s:re.sub(r'//[^\n]*',' ',re.sub(r'/\*.*?\*/',' ',s,flags=re.S))
src=r/'sources/str_iter.rs';unit=r/'reverse_closure_bridge.rs'
s=clean(src.read_text());m=re.search(r'self\.iter\.next_back\(\)\.map\(\|ch\|\s*\{(.*?)\}\)',s,re.S);assert m
u=clean(unit.read_text());a=u.index('{',u.index('fn source_back_index_closure'));b=u.index('\n}',a);body=u[a+1:b]
body=body.replace('*front_offset','self.front_offset').replace('(*iter)','self.iter.iter')
norm=lambda x:re.sub(r'\s+','',x)
assert norm(body)==norm(m.group(1)),(body,m.group(1))
opt=r/'sources/option.rs'
o=clean(opt.read_text())
m2=re.search(r'pub const fn map<U, F>.*?\{(.*?)\n    \}',o,re.S);assert m2
a=u.index('{',u.index('fn source_option_map_back'));b=u.index('\n}',a);mapbody=u[a+1:b].replace('value','self').replace('source_back_index_closure(front_offset,iter,x)','f(x)')
assert norm(mapbody)==norm(m2.group(1)),(mapbody,m2.group(1))
record={'pinned_commit':'f94155ef2983580c9c012740b75793df2922d2e5','files':{str(p):sha(p) for p in (src,unit,opt,r/'REVERSE_COMPOSITION.md')},'exact_callback_body_modulo_capture_parameter_substitution':True,'exact_Option_map_body_under_specialized_callback_dispatch':True,'captures':['shared front_offset field reference','shared nested slice::Iter field reference'],'conditional_native_receipt':'receipts/reverse_callback_and_map_uniform/RESULT.json','whole_method_mir_refinement_pass':False}
(r/'REVERSE_SOURCE_BINDING.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record,indent=2))
