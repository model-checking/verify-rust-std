#!/usr/bin/env python3
"""Bind extracted getter bodies and all eight callsite changes to pinned bytes.
This check is not a semantic proof: its output is conjoined with native VeriFast
and native MIR refinement receipts recorded by run_refinement.py.
"""
from pathlib import Path
import hashlib,json,re
ROOT=Path(__file__).resolve().parent
PROJECT=ROOT.parent
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

def clean(s):
    # The checked excerpts contain no quoted strings. Removing doc/block/line
    # comments before balanced-brace extraction avoids braces in documentation.
    s=re.sub(r'/\*.*?\*/',' ',s,flags=re.S)
    s=re.sub(r'//[^\n]*',' ',s)
    return s

def bodies(s,marker):
    s=clean(s); pos=0; found=[]
    while True:
        start=s.find(marker,pos)
        if start<0:return found
        left=s.find('{',start); depth=1; right=left+1
        while depth:
            if s[right]=='{':depth+=1
            elif s[right]=='}':depth-=1
            right+=1
        found.append(s[left+1:right-1]);pos=right

def tokens(s):
    return re.findall(r"(?:[A-Za-z_][A-Za-z_0-9]*|\d+|::|->|=>|[!$%&()*+,\-./:;<=>?@\[\]^{|}~])",clean(s))

pinned=ROOT/'sources/str_iter.rs'
unit=ROOT/'accessor_bridge.rs'
original=ROOT/'accessor_original.rs'
pin=pinned.read_text();new=unit.read_text()
old=new
pin_get=bodies(pin,'pub fn as_str(')[:2]
assert len(pin_get)==2
conversion=root_conversion=ROOT/'sources/str_converts.rs'
assert tokens(bodies(new,'pub const unsafe fn from_utf8_unchecked(')[0])==tokens(bodies(conversion.read_text(),'pub const unsafe fn from_utf8_unchecked(')[0])
new_get=bodies(new,'pub unsafe fn as_str(')
assert len(new_get)==2
# Reconstruct original executable methods with exactly the pinned bodies.
for current,source in zip(new_get,pin_get):
    normalized=current.replace('let bytes = self.iter.as_slice();','').replace('from_utf8_unchecked(bytes)','from_utf8_unchecked(self.iter.as_slice())')
    assert tokens(normalized)==['return']+tokens(source)+[';'],(tokens(normalized),tokens(source))
    # Replace only executable return expressions; leave all proof comments out
    # in the original file. Proof wrapper functions are intentionally identical.
old=clean(new)
for current,source in zip(bodies(old,'pub unsafe fn as_str('),pin_get):
    old=old.replace(current,'\n'+source+'\n',1)
assert tokens(bodies(new,'pub unsafe fn offset(')[0])==tokens(bodies(pin,'pub fn offset(')[0])
for structure in ('Chars','CharIndices'):
    pfields=tokens(bodies(pin,'pub struct '+structure+"<'a>")[0])
    ufields=tokens(bodies(new,'pub struct '+structure+"<'a>")[0])
    # Visibility only: core's pub(super) becomes pub(crate) in the extraction.
    assert ['crate' if t=='super' else t for t in pfields]==ufields
original.write_text(old)

source=ROOT/'sources/pattern.rs'
patched=PROJECT/'original/str/pattern.rs'
a=patched.read_text();b=source.read_text()
assert a.count('iter.as_str().len()')==4
assert a.count(' s.as_str().len()')==4
restored=a.replace('iter.as_str().len()','iter.iter.len()').replace(' s.as_str().len()',' s.iter.iter.len()')
assert restored==b
changes=[]
for lineno,(x,y) in enumerate(zip(b.splitlines(),a.splitlines()),1):
    if x!=y:changes.append({'line':lineno,'source':x.strip(),'replacement':y.strip(),'bridge':'chars_length_substitution' if 'iter.as_str().len()' in y else 'char_indices_length_substitution'})
assert len(changes)==8
receipt={'kind':'source binding; not semantic equivalence by itself','pinned_commit':'f94155ef2983580c9c012740b75793df2922d2e5','files':{str(p):sha(p) for p in (pinned,unit,original,source,patched,conversion)},'getter_bodies_bound':['Chars::as_str','CharIndices::as_str','CharIndices::offset','str::from_utf8_unchecked'],'exact_layout_fields_bound':['Chars','CharIndices'],'original_pattern_restored_byte_exact':True,'eight_adjusted_callsites':changes,'exposure_adjustments':['pub(super) field visibility exposed as pub(crate)','conditional proof method declarations are unsafe; executable getter bodies otherwise pinned','verified tail expressions become return expressions with ghost cleanup; first getter lifts as_slice result into a fresh local; native refinement separately checked']}
(ROOT/'SOURCE_BINDING.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
