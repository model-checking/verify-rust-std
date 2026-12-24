#!/usr/bin/env python3
"""Replay source-bound dependencies using the same final runtime specs."""
import argparse, datetime, hashlib, json, os, re, subprocess, time
from pathlib import Path
from proof_environment import environment
root=Path(__file__).resolve().parent
p=argparse.ArgumentParser(); p.add_argument('--runtime',default='runtime'); p.add_argument('--name',default='final_foundations')
a=p.parse_args(); runtime=(root/a.runtime).resolve(); base,env=environment(root)
plan=json.loads((root/'FOUNDATION_PLAN.json').read_text())
receipt=root/'receipts'/a.name; receipt.mkdir(parents=True,exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
specs={str(p.relative_to(runtime)):sha(p) for p in (runtime/'rust').rglob('*') if p.is_file()}
rustargs='--edition 2021 -C target-feature=-neon --target aarch64-unknown-linux-gnu -C panic=unwind'
results=[]
for case in plan['cases']:
    label=case['name']; kind=case['kind']; start=time.monotonic()
    inputs=[root/x for x in case.get('inputs',[])]
    if kind=='binding': cmd=[os.sys.executable,str(root/case['script'])]
    elif kind=='refinement': cmd=[str(runtime/'refinement-checker'),'--rustc-args',rustargs,*map(str,inputs)]
    elif kind=='native':
        cmd=[str(runtime/'verifast'),'-allow_dead_code','-rustc_args',rustargs]
        if case.get('allow_validations'):
            validator=root/'fidelity_lane/allowed_validations/included.rs'; text=validator.read_text()
            assert text.count('assume_correct')==5 and not re.search(r'\bassume\s*\(',text)
            for source in inputs: assert not re.search(r'\bassume\s*\(|\bassume_correct\b',source.read_text())
            cmd.append('-allow_assume'); inputs.append(validator)
        if case.get('extern_spec'): cmd+=['-extern_spec',case['extern_spec']]
        cmd.append(str(root/case['inputs'][0]))
    else: raise ValueError('Unknown case kind '+kind)
    before={str(p.relative_to(root)):sha(p) for p in inputs}; print('Running '+label,flush=True)
    run=subprocess.run(cmd,cwd=root,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=600)
    log=receipt/(label+'.log'); log.write_text(run.stdout)
    unchanged=all(sha(root/p)==h for p,h in before.items()); passed=run.returncode==0 and unchanged
    if kind=='native': passed=passed and bool(re.search(r'0 errors found \([1-9][0-9]* statements verified\)',run.stdout))
    if kind=='refinement': passed=passed and 'No refinement errors found' in run.stdout
    result=dict(name=label,kind=kind,status='PASS' if passed else 'FAIL',command=cmd,input_sha256=before,
                inputs_unchanged=unchanged,exit_code=run.returncode,elapsed_seconds=time.monotonic()-start,
                log_sha256=sha(log),statements=[int(x) for x in re.findall(r'0 errors found \((\d+) statements verified\)',run.stdout)],
                allowed_validation_assumptions=5 if case.get('allow_validations') else 0)
    results.append(result)
    record=dict(status='RUNNING' if passed else 'FAIL',spec_sha256=specs,
                executable_sha256={n:sha(runtime/n) for n in ('verifast','refinement-checker','vf-rust-mir-exporter')},cases=results)
    (receipt/'RESULT.json').write_text(json.dumps(record,indent=2)+'\n')
    print(result['status']+' '+label+' '+str(result['statements']),flush=True)
    if not passed: print(run.stdout[-5000:]); raise SystemExit(1)
record.update(status='PASS',completed_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
              specs_unchanged=all(sha(runtime/p)==h for p,h in specs.items()))
if not record['specs_unchanged']: record['status']='FAIL'
(receipt/'RESULT.json').write_text(json.dumps(record,indent=2)+'\n')
print(record['status']+' all '+str(len(results))+' foundation checks')
raise SystemExit(0 if record['status']=='PASS' else 1)
