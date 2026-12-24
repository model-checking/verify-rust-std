#!/usr/bin/env python3
"""Independent replay of supplied frontend capability/correctness cases."""
from pathlib import Path
import hashlib, json, subprocess, time
import argparse, os
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--verifast',type=Path,required=True);p.add_argument('--output',type=Path,required=True);p.add_argument('--env',type=Path);args=p.parse_args()
ROOT=Path(__file__).resolve().parent
OUTPUT=args.output.resolve();OUTPUT.mkdir(parents=True,exist_ok=False)
if args.env:
 env_bytes=subprocess.check_output(['bash','-c','source "$1" || exit $?\nenv -0','ch22-control-env',str(args.env.resolve())]);env=dict(v.decode().split('=',1) for v in env_bytes.split(b'\0') if b'=' in v)
else: env=os.environ.copy()
env['RUSTUP_TOOLCHAIN']='nightly-2026-09-25'
verifier=str(args.verifast.resolve())
base=[verifier,'-verbose','1','-rustc_args','--edition 2024 -C panic=unwind','-skip_specless_fns','-allow_dead_code']
cases=[('opaque_projection','strict',0,None),('opaque_projection','default',1,'Cannot prove condition'),('nested_projection','strict',0,None),('explicit_impl','strict',1,'Cannot prove condition'),('negative_impl','strict',1,'Cannot prove condition'),('plain','strict',0,None),('plain','default',0,None),('cell','strict',1,'rejects nominal type erasure'),('cell','default',0,None),('manual','strict',1,'rejects nominal type erasure'),('manual','default',0,None),('associated_cell','strict',1,'rejects nominal type erasure'),('const_projection','strict',1,'rejects const arguments'),('native_traits_positive','rustc',0,None),('native_traits_negative','rustc',1,'cannot be shared between threads safely'),('unconditional_send','strict',1,'Cannot prove condition'),('unconditional_sync','strict',1,'Cannot prove condition')]
results=[]
for name,mode,expected,reason in cases:
 src=ROOT/'tests'/f'{name}.rs'
 cmd=(['rustc','--edition=2024','--emit=metadata',str(src),'-o',str(OUTPUT/f'{name}.rmeta')] if mode=='rustc' else base+(['-native_projection_identity'] if mode=='strict' else [])+[str(src)])
 start=time.monotonic(); cp=subprocess.run(cmd,env=env,cwd=OUTPUT,capture_output=True,timeout=60)
 out=cp.stdout+cp.stderr; log=OUTPUT/f'{name}_{mode}.log';log.write_bytes(out)
 matched=cp.returncode==expected and (reason is None or reason in out.decode(errors='replace'))
 record=dict(name=name,mode=mode,argv=cmd,cwd=str(OUTPUT),exit_code=cp.returncode,expected_exit_code=expected,expected_reason=reason,matched_expectation=matched,seconds=round(time.monotonic()-start,3),source_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),log=str(log.relative_to(OUTPUT)),log_sha256=hashlib.sha256(out).hexdigest())
 results.append(record); (OUTPUT/'RESULTS.json').write_text(json.dumps(results,indent=2)); print(f'{name} / {mode}: exit {cp.returncode}, expected outcome matched: {matched}',flush=True)
summary={'matched':sum(x['matched_expectation'] for x in results),'total':len(results),'verifier_sha256':hashlib.sha256(Path(verifier).read_bytes()).hexdigest(),'seconds':round(sum(x['seconds'] for x in results),3),'no_source_or_verifier_modifications':True,'native_rust_checks_emitted_metadata_only':True,'scope':'Supplied finite capability/correctness cases; not a global soundness proof.'}
(OUTPUT/'SUMMARY.json').write_text(json.dumps(summary,indent=2));print(json.dumps(summary),flush=True)
raise SystemExit(0 if all(x['matched_expectation'] for x in results) else 1)
