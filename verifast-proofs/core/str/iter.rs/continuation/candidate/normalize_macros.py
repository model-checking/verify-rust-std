#!/usr/bin/env python3
"""Guarded deletion of native-token-identical proof-only macro copies.
Input/output paths refer to a tree already normalized by the fresh32 bridge.
No native target function is rewritten except restoring exact identical templates.
"""
from pathlib import Path
import argparse, hashlib,json,re
ap=argparse.ArgumentParser();ap.add_argument('--tree',type=Path,required=True);ap.add_argument('--receipt',type=Path,required=True);a=ap.parse_args()
p=a.tree/'verified/str/iter.rs';s=p.read_text();before=hashlib.sha256(s.encode()).hexdigest()
root=Path(__file__).resolve().parent
base_pattern=root.parent/'pattern_crate/pattern.rs';candidate_pattern=root/'pattern_crate/pattern.rs'
expected_shim='\n// CH22 experiment only: zero-runtime adapter for an explicitly imported module law.\n#[stable(feature = "rust1", since = "1.0.0")]\npub fn require_double_ended_contract<\'a, S: DoubleEndedSearcher<\'a>>() {}\n'
assert hashlib.sha256(base_pattern.read_bytes()).hexdigest()=='fc7b5a29d07f1b219a53f7f57cf8a7299aff21b92bc6bbc876fa1612a493226d'
assert candidate_pattern.read_text()==base_pattern.read_text()+expected_shim
shim_hash=hashlib.sha256(expected_shim.encode()).hexdigest()

# Rust tokens needed by these exact macros. Nested comments, quoted strings, and
# character literals are lexed; lifetime apostrophes remain distinct tokens.
TOKEN=re.compile(r'''(?P<space>\s+)|(?P<line>//[^\n]*)|(?P<block>/\*)|(?P<string>b?"(?:\\.|[^"\\])*")|(?P<char>b?'(?:\\.|[^'\\\n])')|(?P<ident>[A-Za-z_][A-Za-z_0-9]*)|(?P<number>[0-9][A-Za-z_0-9]*)|(?P<punct>.)''',re.S)
def tokens(src):
 out=[];pos=0
 while pos<len(src):
  m=TOKEN.match(src,pos);assert m,(pos,src[pos:pos+20]);pos=m.end()
  if m.lastgroup in ('space','line'):continue
  if m.lastgroup=='block':
   depth=1
   while depth:
    n=re.search(r'/\*|\*/',src[pos:]);assert n,'unterminated block comment'
    tok=n.group();pos+=n.end();depth+=1 if tok=='/*' else -1
   continue
  out.append((m.group(),m.start(),pos))
 return out
def block(name):
 ms=list(re.finditer(r'\bmacro_rules!\s*'+re.escape(name)+r'\s*\{',s));assert len(ms)==1,(name,len(ms))
 m=ms[0];tt=tokens(s[m.start():]);depth=0;started=False
 for tok,lo,hi in tt:
  if tok=='{':depth+=1;started=True
  elif tok=='}':
   depth-=1
   if started and depth==0:return m.start(),m.start()+hi,tt[:tt.index((tok,lo,hi))+1]
 raise AssertionError('missing macro close')
base='generate_pattern_iterators';base_a,base_z,base_t=block(base);canonical=[x[0] for x in base_t]
changes=[];proofs=[]
shim_call=[t[0] for t in tokens("crate::str::pattern::require_double_ended_contract::<P::Searcher<'a>>();")]
expected=list(canonical)
method_starts=[i for i in range(len(expected)-1) if expected[i]=='fn' and expected[i+1]=='next_back']
assert len(method_starts)==2
for start in reversed(method_starts):
 brace=expected.index('{',start)
 expected[brace+1:brace+1]=shim_call

for suffix,pub in [('split','Split'),('matches','Matches'),('match_indices','MatchIndices')]:
 name='generate_public_'+suffix;lo,hi,tt=block(name)
 tt=[base if t[0]==name else t[0] for t in tt]
 assert tt==expected,f'native D macro tokens changed outside the two exact empty-shim calls: {name}'
 proofs.append({'macro':name,'native_token_count':len(tt),'canonical_token_sha256':hashlib.sha256(json.dumps(tt,separators=(',',':')).encode()).hexdigest()})
 changes.append((lo,hi,''))
for lo,hi,value in sorted(changes,reverse=True):s=s[:lo]+value+s[hi:]
for proof in proofs:
 name=proof['macro'];pat=r'\b'+name+r'(?=\s*!)';assert len(re.findall(pat,s))==1,name;s=re.sub(pat,base,s)
p.write_text(s)
a.receipt.write_text(json.dumps({'status':'PASS','operation':'proof macro copies restored after exact empty D-law shim calls are eliminated','extra_trust':'semantic D law imported, not derived','shim_body_sha256':shim_hash,'input_sha256':before,'output_sha256':hashlib.sha256(s.encode()).hexdigest(),'normalizer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'macros':proofs},indent=2)+'\n')
print('PASS: only six calls to the exact empty D-bound shim differ from original native macro tokens')
