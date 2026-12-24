#!/usr/bin/env python3
"""Freeze and verify one explicitly identified native continuation candidate."""
from pathlib import Path
import argparse, datetime, hashlib, json, os, re, shutil, subprocess, time

p=argparse.ArgumentParser()
p.add_argument('--candidate',type=Path,required=True)
p.add_argument('--runtime',type=Path,required=True)
p.add_argument('--deps',type=Path,required=True)
p.add_argument('--out',type=Path,required=True)
p.add_argument('--focus')
p.add_argument('--check-unwind',action='store_true')
p.add_argument('--reject-assumptions',action='store_true')
p.add_argument('--panic',choices=['unwind','abort'],default='unwind')
p.add_argument('--refine',action='store_true')
p.add_argument('--timeout',type=int,default=1200)
args=p.parse_args()
args.out=args.out.resolve();args.out.mkdir(parents=True,exist_ok=False)
src=args.candidate.resolve();runtime=args.runtime.resolve()
proof=args.out/'proof';shutil.copytree(src,proof)
deps=args.deps.resolve()
env=os.environ.copy()
env['RUSTUP_TOOLCHAIN']='nightly-2026-09-25'
if (deps/'cargo').is_dir():
    env['CARGO_HOME']=str(deps/'cargo')
    env['PATH']=str(deps/'cargo/bin')+os.pathsep+env.get('PATH','')
if (deps/'rustup').is_dir():env['RUSTUP_HOME']=str(deps/'rustup')
for lib in [deps/'verifast/vfdeps-adf88dc/lib',deps/'vfdeps-adf88dc/lib']:
    if lib.is_dir():env['LD_LIBRARY_PATH']=str(lib);break
sha=lambda x:hashlib.sha256(x.read_bytes()).hexdigest()
pattern=proof/'verified/str/pattern.rs'
sources={str(x.relative_to(proof)):sha(x) for folder in ['original','verified'] for x in (proof/folder).rglob('*') if x.is_file()}
tools={n:sha(runtime/n) for n in ['verifast','refinement-checker','vf-rust-mir-exporter']}
specs={str(x.relative_to(runtime)):sha(x) for x in (runtime/'rust').rglob('*') if x.is_file()}
rust_args='--edition 2021 -C target-feature=-neon --target aarch64-unknown-linux-gnu -C panic='+args.panic
cmd=[str(runtime/'verifast'),'-rustc_args',rust_args,'-skip_specless_fns','-allow_dead_code']
if not args.reject_assumptions:cmd.append('-allow_assume')
if not args.check_unwind:cmd.append('-ignore_unwind_paths')
if args.focus:
    lines=pattern.read_text().splitlines();hits=[i+1 for i,l in enumerate(lines) if args.focus in l]
    if len(hits)!=1:raise RuntimeError(('Focus must identify one line',args.focus,hits))
    cmd+=['-focus',f'verified/str/pattern.rs:{hits[0]}']
cmd+=['verified/lib.rs']
result={'started_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'origin':'Attributed continuation of Anthony Gair PR827 f19eca3','sources':sources,'tools':tools,'specs':specs,'focus':args.focus,'unwind_paths_checked':args.check_unwind,'local_assumptions_allowed':not args.reject_assumptions,'results':[],'challenge_complete':False}
result['panic_profile']=args.panic
result['runner_sha256']=sha(Path(__file__))
result['exception_scope_valid']=args.check_unwind or args.panic=='abort'

def save(): (args.out/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
def run(name,command):
    log=args.out/(name+'.log');start=time.monotonic()
    step={'name':name,'command':command,'cwd':str(proof)};result['results'].append(step);save()
    with log.open('w') as stream:
        proc=subprocess.Popen(command,cwd=proof,env=env,stdout=stream,stderr=subprocess.STDOUT)
        last_report=0
        while proc.poll() is None:
            elapsed=time.monotonic()-start
            if elapsed>args.timeout:proc.kill();proc.wait();step['timeout']=True;break
            if elapsed-last_report>=25:
                print(json.dumps({'step':name,'seconds':round(elapsed),'status':'running'}),flush=True);last_report=elapsed
            time.sleep(.5)
    step.update(exit_code=proc.returncode,seconds=time.monotonic()-start,log_sha256=sha(log))
    txt=log.read_text(errors='replace');step['statements']=[int(n) for n in re.findall(r'0 errors found \((\d+) statements verified\)',txt)]
    step['refinement_pass']='No refinement errors found' in txt
    step['native_skipped_lines']=[l for l in txt.splitlines() if ('skipped' in l or 'UNCHECKED' in l) and 'StrSearcher' in l]
    save();print(json.dumps(step),flush=True);print(txt[-2500:],flush=True)
    return step['exit_code']

code=run('verify',cmd)
if args.refine:
    refine_code=run('refinement',[str(runtime/'refinement-checker'),'--rustc-args',rust_args,'original/lib.rs','verified/lib.rs'])
    if refine_code:code=refine_code
result['inputs_unchanged']=all(sha(proof/n)==h for n,h in sources.items())
result['tools_unchanged']=all(sha(runtime/n)==h for n,h in tools.items())
result['specs_unchanged']=all(sha(runtime/n)==h for n,h in specs.items())
result['local_assume_false']=len(re.findall(r'\bassume\s*\(\s*false\s*\)',pattern.read_text()))
result['local_assumed_body']=len(re.findall(r'^\s*//@\s*assume_correct\b',pattern.read_text(),re.M))
if not all(result[k] for k in ['inputs_unchanged','tools_unchanged','specs_unchanged']):code=1
if args.reject_assumptions and (result['local_assume_false'] or result['local_assumed_body']):code=1
if any(r['native_skipped_lines'] for r in result['results']):code=1
result['aggregate_exit_code']=code
result['completed_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat();save()
raise SystemExit(code)
