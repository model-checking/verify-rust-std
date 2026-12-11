#!/usr/bin/env python3
"""Bind additional foundation bodies to pinned bytes; semantic passes are separate."""
from pathlib import Path
import hashlib,json,re
r=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def clean(s):
 return re.sub(r'//[^\n]*',' ',re.sub(r'/\*.*?\*/',' ',s,flags=re.S))
def body(s,marker):
 s=clean(s);a=s.index('{',s.index(marker));d=1;b=a+1
 while d:
  if s[b]=='{':d+=1
  elif s[b]=='}':d-=1
  b+=1
 return s[a+1:b-1]
norm=lambda s:re.sub(r'\s+','',clean(s))
files=['str_primitives.rs','option_control_flow.rs','numeric_conversions.rs','str_range_raw.rs','str_range_checked.rs','sources/str_mod.rs','sources/str_traits.rs','sources/ptr_const.rs','sources/option.rs','sources/convert_mod.rs','sources/convert_num.rs','sources/num_error.rs','sources/ub_checks.rs']
bindings=[]
sp=(r/'str_primitives.rs').read_text();sm=(r/'sources/str_mod.rs').read_text()
for fn,src,sub in [('source_str_as_bytes','pub const fn as_bytes(',lambda s:s.replace('self','value')),('source_str_len','pub const fn len(',lambda s:s.replace('self.as_bytes()','source_str_as_bytes(value)')),('source_str_is_empty','pub const fn is_empty(',lambda s:s.replace('self.len()','source_str_len(value)'))]:
 assert norm(body(sp,'fn '+fn+'('))==norm(sub(body(sm,src))),fn
 bindings.append({'source':src,'unit':fn,'transform':'receiver alpha-renaming and statically resolved calls to separately checked local body'})
op=(r/'option_control_flow.rs').read_text();osrc=(r/'sources/option.rs').read_text()
for fn,src in [('source_option_branch','fn branch(self)'),('source_option_from_residual','fn from_residual(residual: Option<!>)')]:
 target=body(osrc,src).replace('self','value')
 assert norm(body(op,'fn '+fn+'<'))==norm(target),fn
 bindings.append({'source':src,'unit':fn,'transform':'receiver alpha-renaming only'})
num=(r/'numeric_conversions.rs').read_text();nsrc=(r/'sources/convert_num.rs').read_text();cs=(r/'sources/convert_mod.rs').read_text()
b=body(nsrc[nsrc.index('macro_rules! impl_from {'):],'fn from(small:').replace('$large','usize').replace('$small','u8').replace('Self','usize')
assert norm(body(num,'fn source_usize_from_u8('))==norm(b)
b=body(nsrc[nsrc.index('macro_rules! impl_try_from_upper_bounded'):],'fn try_from(u:').replace('$source','usize').replace('Self','u8')
assert norm(body(num,'fn source_u8_try_from_usize(')).replace('<u8>','u8')==norm(b)
assert 'impl_from!(u8 => usize,' in nsrc
assert '#[cfg(target_pointer_width = "64")]' in nsrc and 'impl_try_from_upper_bounded!(usize => u8, u16, u32);' in nsrc
for fn,marker,sub in [('source_u8_into_usize','fn into(self) -> U',lambda s:s.replace('U::from(self)','source_usize_from_u8(value)')),('source_usize_try_into_u8','fn try_into(self) -> Result<U, U::Error>',lambda s:s.replace('U::try_from(self)','source_u8_try_from_usize(value)'))]:
 assert norm(body(num,'fn '+fn+'('))==norm(sub(body(cs,marker)))
errsrc=(r/'sources/num_error.rs').read_text();enum_body=re.sub(r'#\[[^\]]*\]','',body(errsrc,'pub enum IntErrorKind'))
assert norm(body(num,'pub enum IntErrorKind'))==norm(enum_body).rstrip(',')
assert 'pub struct TryFromIntError(pub(crate) IntErrorKind);' in errsrc
bindings += [{'source':'convert/num.rs impl_from!(u8=>usize)','unit':'source_usize_from_u8','transform':'exact macro expansion for u8/usize'}, {'source':'convert/num.rs 64-bit impl_try_from_upper_bounded!(usize=>u8)','unit':'source_u8_try_from_usize','transform':'exact macro expansion; same six error enum variants/one-field error wrapper'}, {'source':'Into blanket wrapper / TryInto blanket wrapper','unit':'source_u8_into_usize / source_usize_try_into_u8','transform':'concrete trait dispatch to independently checked bodies'}]
raw=(r/'str_range_raw.rs').read_text();ptr=(r/'sources/ptr_const.rs').read_text();traits=(r/'sources/str_traits.rs').read_text()
assert norm(body(raw,'fn source_slice_ptr_as_ptr<'))==norm(body(ptr,'pub const fn as_ptr(self)')).replace('self','value')
b=body(traits[traits.index('SliceIndex<str> for ops::Range<usize>'):],'unsafe fn get_unchecked(')
a=b.index('assert_unsafe_precondition!(');end=a+len('assert_unsafe_precondition!(');d=1
while d:
 if b[end]=='(':d+=1
 elif b[end]==')':d-=1
 end+=1
assert b[end]==';'
macro=b[a:end+1]
assert 'end >= start && end <= len' in macro
b=b[:a]+b[end+1:]
b=b.replace('self.','index.').replace('slice.as_ptr()','source_slice_ptr_as_ptr(slice)')
u=body(raw,'fn source_range_get_unchecked(')
a=u.index('if checks_enabled');start=u.index('{',a);end=start+1;d=1
while d:
 if u[end]=='{':d+=1
 elif u[end]=='}':d-=1
 end+=1
assert 'assert!(end >= start && end <= len)' in u[a:end]
u=u[:a]+u[end:]
assert norm(u)==norm(b),(norm(u),norm(b))
bindings.append({'source':'str/traits.rs Range<usize>::get_unchecked','unit':'source_range_get_unchecked','transform':'receiver/callee alpha-renaming; optional UB-check gate exposed as arbitrary bool; same guard and pointer expressions'})
checked=(r/'str_range_checked.rs').read_text();cb=body(checked,'fn source_str_get_unchecked(')
expected='let target=source_range_get_unchecked(index,value,checks_enabled); unsafe { &*target }'
assert norm(cb)==norm(expected)
assert norm(body(sm,'pub unsafe fn get_unchecked<'))==norm('unsafe { &*i.get_unchecked(self) }')
# Native refinement checks lifting the raw-pointer call before reference formation.
orig=clean(checked);ob=body(orig,'fn source_str_get_unchecked(');orig=orig.replace(ob,'\n unsafe { &*source_range_get_unchecked(index,value,checks_enabled) }\n',1)
(r/'str_range_checked_original.rs').write_text(orig)
for name in ['str_primitives','option_control_flow','numeric_conversions']:
 (r/(name+'_original.rs')).write_text(clean((r/(name+'.rs')).read_text()))
record={'pinned_commit':'f94155ef2983580c9c012740b75793df2922d2e5','files':{x:sha(r/x) for x in files},'source_bound_bodies':bindings,'source_binding_alone_is_semantic_proof':False,'native_receipts':{'str_primitives':'receipts/str_primitives_uniform/RESULT.json','option_control_flow':'receipts/option_control_flow_uniform/RESULT.json','numeric_conversions':'receipts/numeric_conversions_exact_enum_uniform/RESULT.json','raw_str_range':'receipts/str_range_raw_complete/RESULT.json','str_range_wrapper_safety_and_length':'receipts/str_range_checked_wrapper/RESULT.json'},'remaining_composition':{'str_get_unchecked':'Raw range pointer and length exact native67; wrapper memory safety and result length native133 require valid UTF8/non-null source str. Final reference data-pointer identity is the Rust &*p semantic rule; conservative create_str_ref model deliberately does not export it, so no native complete pointer postcondition is claimed. See STR_RANGE_COMPOSITION.md.','option_residual':'Native residual helper requires None, which checked branch exports on Break. Uninhabited Some(!) is not accepted as a valid runtime input; root caller uses the checked branch.','numeric_error_ownership':'Native conversion proves the exact source error marker; exported abstract std TryFromIntError.own follows the actual plain one-field/six-unit-variant source representation. No custom Drop is present.'},'target':'aarch64-unknown-linux-gnu; 64-bit usize; panic=unwind'}
(r/'SUPPORT_SOURCE_BINDING.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record,indent=2))
