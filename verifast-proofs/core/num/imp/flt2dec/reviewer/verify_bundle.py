#!/usr/bin/env python3
"""Verify packet bytes and execute portable supplemental checks."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

H=Path(__file__).resolve().parent
HEAD='2f509e84cdfe180faf8e611ec154fe1a1f1a95fd'

def req(ok,problem):
    if not ok: raise ValueError(problem)

def sha(path):
    with path.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()

def data(path): return json.loads(path.read_bytes())

def verify_manifest():
    files=set()
    for path in H.rglob('*'):
        req(not path.is_symlink(),'symbolic link in bundle: '+str(path))
        if path.is_file(): files.add(path.relative_to(H).as_posix())
    manifest=data(H/'MANIFEST.json')
    req(manifest.get('schema')=='ch28.pr850.reviewer-bundle.v1' and manifest.get('head')==HEAD,'wrong bundle manifest')
    pins=manifest['files']; expected=set(pins)|{'MANIFEST.json'}
    req(files==expected,f'wrong bundle inventory: {sorted(files ^ expected)[:8]}')
    for name,pin in pins.items():
        p=H/name
        req(p.resolve().is_relative_to(H) and p.stat().st_size==pin['size'] and sha(p)==pin['sha256'],'bundle digest differs: '+name)
    print('PASS_BUNDLE_INVENTORY',len(pins),'pinned files',flush=True)

def run(relative,*opts):
    script=H/relative
    result=subprocess.run([sys.executable,'-B',str(script),*map(str,opts)],cwd=script.parent,check=False)
    req(result.returncode==0,f'{relative} exit {result.returncode}')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo',type=Path,help='Exact public checkout with reachability to the pinned parent')
    p.add_argument('--lean',help='Optional Lean 4.34.1 executable')
    solver=p.add_mutually_exclusive_group()
    solver.add_argument('--is-zero-solver',type=Path,help='Pinned Linux libz3.so for is_zero SMT only')
    solver.add_argument('--z3-exe',type=Path,help='Reviewer-supplied Z3 executable for is_zero SMT only')
    p.add_argument('--manifest-only',action='store_true',help='Check the integrity and exact file set only')
    a=p.parse_args()
    verify_manifest()
    if a.manifest_only: return
    census=data(H/'census/CAPTURED_LOCAL_CENSUS.json'); reference=data(H/'source_map/REFERENCE_MAP.json')
    req(census['commit']==reference['head']==HEAD and census['statements_in_combined_unit']==5857 and
        len(census['named_targets'])==12 and {x['target'] for x in census['named_targets']}==set(reference['targets']),
        'stored source-map or census inventory disagrees')
    repo=a.repo.resolve() if a.repo else None
    if repo is not None:
        with tempfile.TemporaryDirectory(prefix='ch28-review-map-') as name:
            path=Path(name)/'map.json'
            run('source_map/check_source_map.py','--repo',repo,'--output',path)
            live=data(path)
            req({k:v for k,v in live.items() if k!='lexer_version'}=={k:v for k,v in reference.items() if k!='lexer_version'},
                'fresh source map disagrees with packet')
        run('helpers/fill/replay_fill.py','--check-source-only','--checkout',repo)
    else:
        print('SKIPPED fresh source map and source-bound fill check (no --repo)',flush=True)
    iz=[]
    if repo is not None: iz.extend(['--repo',repo])
    if a.is_zero_solver: iz.extend(['--solver',a.is_zero_solver.resolve()])
    if a.z3_exe: iz.extend(['--z3-exe',a.z3_exe.resolve()])
    run('helpers/is_zero/audit_is_zero.py',*iz)
    rp=[]
    if repo is not None: rp.extend(['--checkout',repo])
    if a.lean: rp.extend(['--lean',a.lean])
    run('helpers/rposition/verify.py',*rp)
    print('PASS_PORTABLE_CHECKS; see each lane for fresh vs captured results')

if __name__=='__main__': main()
