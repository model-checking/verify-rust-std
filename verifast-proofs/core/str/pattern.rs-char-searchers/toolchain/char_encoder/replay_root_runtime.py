from pathlib import Path
import subprocess,hashlib,json,time,datetime,argparse
root=Path(__file__).resolve().parent;ap=argparse.ArgumentParser();ap.add_argument('--runtime',type=Path,default=root.parent.parent/'runtime');args=ap.parse_args();rt=args.runtime.resolve();out=root/'receipts/root_final_runtime';out.mkdir(parents=True,exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
files={str(p.relative_to(rt)):sha(p) for p in (rt/'rust').rglob('*.rsspec')}
cmd=[str(rt/'verifast'),'-allow_dead_code','-rustc_args','--edition 2021 --target aarch64-unknown-linux-gnu -C target-feature=-neon -C panic=unwind',str(root/'encoder_concrete.rs')]
start=time.monotonic();r=subprocess.run(cmd,cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True);dt=time.monotonic()-start;(out/'verify.log').write_text(r.stdout)
record={'completed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'command':cmd,'exit_code':r.returncode,'seconds':dt,'verifier_sha256':sha(rt/'verifast'),'proof_sha256':sha(root/'encoder_concrete.rs'),'specifications':files,'specifications_unchanged':all(sha(rt/p)==h for p,h in files.items()),'log_sha256':hashlib.sha256(r.stdout.encode()).hexdigest(),'diagnostic':next((x for x in r.stdout.splitlines() if 'error:' in x or '0 errors found' in x),r.stdout[-300:])}
(out/'RESULT.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record,indent=2));raise SystemExit(r.returncode)
