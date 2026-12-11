#!/usr/bin/env python3
"""Compare compiler-expanded Rust without weakening native refinement checks.

Expansion leaves unused macro definitions in its textual output. Removing them is
independently checked by exact compiler MIR equality at the same input path.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from proof_environment import environment

p=argparse.ArgumentParser()
p.add_argument('--candidate', default='.')
p.add_argument('--runtime', default='runtime')
p.add_argument('--name', default='expanded_source')
a=p.parse_args()
root=Path(__file__).resolve().parent
candidate=(root/a.candidate).resolve()
work=root/'receipts'/a.name
work.mkdir(parents=True,exist_ok=True)
base,env=environment(root)
sha=lambda b:hashlib.sha256(b).hexdigest()
features=('coverage_attribute, core_intrinsics, derive_clone_copy_internals, '
          'derive_eq_internals, fmt_helpers_for_derive, panic_internals, '
          'structural_match, trivial_clone, non_exhaustive_omitted_patterns_lint')
rust=[str(base/'cargo/bin/rustc'),'--edition','2021','--crate-type=lib',
      '-C','target-feature=-neon','--target','aarch64-unknown-linux-gnu','-C','panic=unwind']
record={'started_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'candidate':str(candidate),'source_sha256':{str(f.relative_to(candidate)):sha(f.read_bytes()) for side in ('original','verified') for f in (candidate/side).rglob('*.rs')},
        'expanded_code_features':features,'sides':[]}

def erase_macro_definitions(text):
    spans=[]
    for m in re.finditer(r'\bmacro_rules!\s+([A-Za-z_][A-Za-z_0-9]*)\s*\{',text):
        if spans and m.start()<spans[-1]['end']: continue
        i=m.end(); depth=1; string=False; escape=False
        while i<len(text) and depth:
            c=text[i]
            if string:
                if escape: escape=False
                elif c=='\\': escape=True
                elif c=='"': string=False
            elif c=='"': string=True
            elif c=='{': depth+=1
            elif c=='}': depth-=1
            i+=1
        if depth: raise ValueError('Unbalanced macro '+m.group(1))
        spans.append({'name':m.group(1),'start':m.start(),'end':i})
    chars=list(text)
    for span in spans:
        for i in range(span['start'],span['end']):
            if chars[i]!='\n': chars[i]=' '
    return ''.join(chars),spans

def name_elided_matcher_lifetimes(text):
    # Rust's elided reference lifetime is an implicit universal parameter.
    # Name it so the source-span matcher can align the impl declarations.
    # The compiler MIR identity check below covers this entire transformation.
    changes=[]
    pairs=[('impl MultiCharEq for &[char] {', "impl<'b> MultiCharEq for &'b [char] {"),
           ('impl<const N : usize> MultiCharEq for &[char; N] {',
            "impl<'b, const N : usize> MultiCharEq for &'b [char; N] {")]
    for before,after in pairs:
        count=text.count(before)
        if count>1: raise ValueError('Ambiguous matcher lifetime normalization')
        if count: text=text.replace(before,after); changes.append({'before':before,'after':after})
    return text,changes

def mir_without_impl_end_columns(text):
    # Naming an elided lifetime changes only an impl declaration's end column.
    # Keep its path, starting line/column and ending line, and every MIR token.
    return re.sub(r'(<impl at [^>\n]*:\d+:\d+: \d+:)\d+(>)',r'\1COLUMN\2',text)

def run(cmd,label):
    r=subprocess.run(cmd,cwd=work,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=180)
    (work/(label+'.stderr.log')).write_text(r.stderr)
    if r.returncode:
        (work/(label+'.stdout.log')).write_text(r.stdout)
        raise RuntimeError(label+' failed: '+r.stderr[-2000:])
    return r.stdout

try:
    for side in ['original','verified']:
        expanded=run(rust+['-Zunpretty=expanded',str(candidate/side/'lib.rs')],side+'_expand')
        (work/(side+'_raw_expanded.rs')).write_text(expanded)
        enabled='#![feature('+features+')]\n'+expanded
        erased,spans=erase_macro_definitions(enabled)
        erased,lifetime_changes=name_elided_matcher_lifetimes(erased)
        probe=work/'compiler_identity.rs'
        probe.write_text(enabled)
        before=run(rust+['-Zunpretty=mir',str(probe)],side+'_mir_before')
        probe.write_text(erased)
        after=run(rust+['-Zunpretty=mir',str(probe)],side+'_mir_after')
        (work/(side+'_before.mir')).write_text(before)
        (work/(side+'_after.mir')).write_text(after)
        raw_exact=before==after
        before_semantic=mir_without_impl_end_columns(before)
        after_semantic=mir_without_impl_end_columns(after)
        exact=before_semantic==after_semantic
        record['sides'].append({'side':side,'removed_unused_macro_definitions':spans,
                               'named_elided_matcher_lifetimes':lifetime_changes,
                               'expanded_sha256':sha(expanded.encode()),'final_sha256':sha(erased.encode()),
                               'compiler_mir_before_sha256':sha(before.encode()),'compiler_mir_after_sha256':sha(after.encode()),
                               'compiler_mir_raw_identical':raw_exact,
                               'mir_metadata_normalization':'impl declaration end-column numbers only',
                               'normalized_before_sha256':sha(before_semantic.encode()),
                               'normalized_after_sha256':sha(after_semantic.encode()),
                               'all_normalizations_compiler_mir_identical':exact})
        if not exact: raise RuntimeError(side+' macro-removal MIR identity failed')
        dest=work/side;dest.mkdir(exist_ok=True);(dest/'lib.rs').write_text(erased)
    cmd=[str(root/a.runtime/'refinement-checker'),'--rustc-args',
         '--edition 2021 -C target-feature=-neon --target aarch64-unknown-linux-gnu -C panic=unwind',
         'original/lib.rs','verified/lib.rs']
    r=subprocess.run(cmd,cwd=work,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=180)
    (work/'refinement.log').write_text(r.stdout)
    record['refinement']={'command':cmd,'exit_code':r.returncode,'log_sha256':sha(r.stdout.encode()),
                          'native_pass':'No refinement errors found' in r.stdout and r.returncode==0}
    record['status']='PASS' if record['refinement']['native_pass'] else 'FAIL'
    print(r.stdout[-5000:])
except Exception as e:
    record['status']='FAIL';record['error']=str(e);print(str(e))
finally:
    record['completed_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat()
    (work/'RESULT.json').write_text(json.dumps(record,indent=2)+'\n')
print(record['status'])
raise SystemExit(0 if record['status']=='PASS' else 1)
