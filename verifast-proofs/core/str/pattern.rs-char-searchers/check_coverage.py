#!/usr/bin/env python3
"""Require every Challenge20 body; reject partial runs and in-scope skips."""
import argparse, csv, hashlib, json, re
from pathlib import Path
SEARCHERS = {
 'CharSearcher': "CharSearcher<'a>", 'MultiCharEqSearcher': "MultiCharEqSearcher<'a, C>",
 'CharArraySearcher': "CharArraySearcher<'a, N>", 'CharArrayRefSearcher': "CharArrayRefSearcher<'a, 'b, N>",
 'CharSliceSearcher': "CharSliceSearcher<'a, 'b>", 'CharPredicateSearcher': "CharPredicateSearcher<'a, F>"}
METHODS = ('next','next_match','next_reject','next_back','next_match_back','next_reject_back')
DEFAULTS = ('next_match','next_reject','next_match_back','next_reject_back')
PFX = 'str::pattern::'
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def trait(method): return 'ReverseSearcher' if method.endswith('_back') else 'Searcher'
def concrete(ty,method): return f"{PFX}<{PFX}{ty} as {PFX}{trait(method)}<'a>>::{method}"
def requirements():
 req = {'default.'+m:re.escape(f'{PFX}{trait(m)}::{m}') for m in DEFAULTS}
 for name,ty in SEARCHERS.items():
  direct = METHODS
  if name=='CharSearcher': direct=('next','next_match','next_back','next_match_back')
  if name=='MultiCharEqSearcher': direct=('next','next_back')
  for m in (*direct,'haystack'): req[name+'.'+m]=re.escape(concrete(ty,m))
 ctors={'char':'char','multi':PFX+'MultiCharEqPattern<C>','array':'[char; N]',
        'array_ref':"&'b [char; N]",'slice':"&'b [char]",'predicate':'F'}
 for k,ty in ctors.items(): req['constructor.'+k]=re.escape(f'{PFX}<{ty} as {PFX}Pattern>::into_searcher')
 for k in ('array','array_ref','slice','predicate'):
  pat=re.escape(f'{PFX}<{ctors[k]} as {PFX}MultiCharEq>::matches')
  if k in ('array_ref','slice'): pat=pat.replace(re.escape("&'b "),r"&(?:'[A-Za-z_][A-Za-z0-9_]*\s+)?")
  req['matcher.'+k]=pat
 req['helper.utf8_size']=re.escape(f"{PFX}CharSearcher::<'_>::utf8_size")
 assert len(req)==51
 return req
def check(receipt):
 errors=[]; record=json.loads((receipt/'RESULT.json').read_text())
 logpath=receipt/'verify.log'; log=logpath.read_text()
 for k,want in [('exit_code',0),('source_unchanged',True),('specs_unchanged',True),('allow_assume',False),('ignore_unwind',False),('focus',None)]:
  if record.get(k)!=want: errors.append(f'{k}: expected {want!r}, found {record.get(k)!r}')
 if sha(logpath)!=record.get('log_sha256'): errors.append('native output hash mismatch')
 if not re.search(r'0 errors found \([1-9][0-9]* statements verified\)',log): errors.append('native success marker missing')
 command=record.get('command',[])
 canonical=['-rustc_args','--edition 2021 -C target-feature=-neon --target aarch64-unknown-linux-gnu -C panic=unwind','-skip_specless_fns','-allow_dead_code','-verbose','1','verified/lib.rs']
 if command[1:]!=canonical: errors.append('noncanonical final proof command; no extra bypass/focus options allowed')
 candidate=receipt/'input/candidate'; runtime=receipt/'input/runtime'
 if not candidate.is_dir() or not runtime.is_dir(): errors.append('frozen input snapshot missing')
 else:
  expected_sources={f'{side}/{name}' for side in ('original','verified') for name in ('lib.rs','str/mod.rs','str/pattern.rs')}
  actual_sources={str(p.relative_to(candidate)) for p in candidate.rglob('*.rs')}
  if set(record.get('source_sha256',{}))!=expected_sources or actual_sources!=expected_sources: errors.append('incomplete or unexpected source manifest')
  actual_specs={str(p.relative_to(runtime)) for p in (runtime/'rust').rglob('*') if p.is_file()}
  required_specs={'rust/prelude.rsspec','rust/prelude_core.rsspec','rust/std/lib.rsspec','rust/rust_belt/aliasing.rsspec'}
  if set(record.get('spec_sha256',{}))!=actual_specs or not required_specs.issubset(actual_specs): errors.append('incomplete or unexpected specification manifest')
  binaries=record.get('executable_sha256',{})
  if set(binaries)!={'verifast','refinement-checker','vf-rust-mir-exporter'}: errors.append('incomplete executable manifest')
  for name,digest in binaries.items():
   executable=runtime/name
   if not executable.is_file() or sha(executable)!=digest: errors.append('executable hash mismatch: '+name)
  if binaries.get('verifast')!=record.get('tool_sha256'): errors.append('verifier identity mismatch')
  for base,manifest in ((candidate,record.get('source_sha256',{})),(runtime,record.get('spec_sha256',{}))):
   for name,digest in manifest.items():
    p=base/name
    if not p.is_file() or sha(p)!=digest: errors.append('frozen input hash mismatch: '+name)
  for p in (candidate/'verified').rglob('*.rs'):
   s=p.read_text(); ghosts='\n'.join(a+b for a,b in re.findall(r'/\*@([\s\S]*?)@\*/|//@([^\n]*)',s))
   if re.search(r'\bassume\s*\(|\bassume_correct\b|\ballow_assume\b',ghosts): errors.append('local ghost admission: '+str(p.relative_to(candidate)))
   if re.search(r'ignore_unwind_paths|(?:allow_)?ignore_ref_creation',s): errors.append('source safety suppression: '+str(p.relative_to(candidate)))
 functions=set(re.findall(r"Verifying function '(.*)'",log)); required=requirements(); bodies={}
 for key,pattern in required.items():
  matches=sorted(n for n in functions if re.fullmatch(pattern,n)); bodies[key]=matches
  if len(matches)!=1: errors.append(f'{key}: expected one native body, found {len(matches)}')
 adapters={}
 for key,pattern in required.items():
  if key.startswith('matcher.') or (key.split('.')[0] in SEARCHERS and not key.endswith('.haystack')):
   adapters[key]=pattern+re.escape('#generated_contract_follows_from_spec')
  elif key.startswith('default.'):
   adapters[key]=pattern+re.escape('#spec_follows_from_generated_contract')
 for name in ('Searcher::next','ReverseSearcher::next_back','MultiCharEq::matches'):
  for direction in ('spec_follows_from_generated_contract','generated_contract_follows_from_spec'):
   adapters[name+'#'+direction]=re.escape(PFX+name+'#'+direction)
 assert len(adapters)==44
 adapter_evidence={key:sorted(n for n in functions if re.fullmatch(pattern,n)) for key,pattern in adapters.items()}
 for key,matches in adapter_evidence.items():
  if len(matches)!=1: errors.append(f'{key}: missing/ambiguous native contract compatibility check')
 allowed={f"<str::pattern::StrSearcher<'a, 'b> as str::pattern::{trait(m)}<'a>>::{m}" for m in ('next','next_match','next_back','next_match_back')}
 skips=[]
 for line in log.splitlines():
  if 'impls of specified trait fns skipped' in line or 'UNCHECKED implementations:' in line:
   prefix='nobody checked for ' if 'UNCHECKED' in line else '): '
   if prefix not in line: errors.append('unrecognized skip diagnostic: '+line); continue
   names=re.split(r',\s+(?=<)',line.split(prefix,1)[1]); skips.extend(names)
   errors.extend('unapproved skipped/unchecked implementation: '+n for n in names if n not in allowed)
  elif re.search(r'\b(UNCHECKED|skipped|Skipping)\b',line): errors.append('unrecognized skip diagnostic: '+line)
 slots=[]
 for name in SEARCHERS:
  for method in METHODS:
   key=name+'.'+method; inherited=key not in required
   if inherited: key='default.'+method
   slots.append(dict(searcher=name,method=method,proof_body=bodies[key][0] if bodies[key] else None,inherited_default=inherited,status='PASS' if len(bodies[key])==1 else 'MISSING'))
 return dict(status='PASS' if not errors else 'FAIL',native_receipt_sha256=sha(receipt/'RESULT.json'),native_log_sha256=sha(logpath),statements=record.get('statements',[]),required_runtime_bodies=51,proved_runtime_bodies=sum(len(v)==1 for v in bodies.values()),required_contract_checks=44,proved_contract_checks=sum(len(v)==1 for v in adapter_evidence.values()),contract_checks=adapter_evidence,required_searcher_method_slots=36,method_slots=slots,runtime_bodies=bodies,declared_out_of_scope_skips=sorted(set(skips)),unwind_checked=True,local_proof_admissions_allowed=False,errors=errors)
if __name__=='__main__':
 p=argparse.ArgumentParser(); p.add_argument('receipt',type=Path); p.add_argument('--output',type=Path); a=p.parse_args()
 result=check(a.receipt.resolve()); out=a.output or a.receipt/'COVERAGE.json'; out.write_text(json.dumps(result,indent=2)+'\n')
 with out.with_suffix('.csv').open('w',newline='') as stream:
  w=csv.DictWriter(stream,fieldnames=['searcher','method','proof_body','inherited_default','status']); w.writeheader(); w.writerows(result['method_slots'])
 print(json.dumps({k:result[k] for k in ('status','required_runtime_bodies','proved_runtime_bodies','required_searcher_method_slots','errors')},indent=2))
 raise SystemExit(0 if result['status']=='PASS' else 1)
