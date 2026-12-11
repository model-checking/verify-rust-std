from pathlib import Path
import subprocess,hashlib,json,shutil,time,datetime,argparse
ap=argparse.ArgumentParser();ap.add_argument('source_repo');ap.add_argument('scratch_test_dir');ap.add_argument('receipt_dir');args=ap.parse_args()
root=Path(__file__).resolve().parent;out=Path(args.receipt_dir).resolve();out.mkdir(exist_ok=True,parents=True);script=root/'build-verifast.sh';test=Path(args.scratch_test_dir).resolve();assert not test.exists(),'Use a new empty test path';records=[]
for profile in ['pinned','ports','derived','proofmodes','array-support']:
 cmd=[str(script),'--profile',profile,'--source-only','--source-repo',str(Path(args.source_repo).resolve()),str(test)]
 start=time.monotonic();r=subprocess.run(cmd,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT);dt=time.monotonic()-start;(out/(profile+'.log')).write_text(r.stdout)
 records.append({'profile':profile,'command':cmd,'exit_code':r.returncode,'seconds':dt,'output_sha256':hashlib.sha256(r.stdout.encode()).hexdigest()});print(profile,r.returncode,round(dt,2),flush=True)
 if r.returncode:raise SystemExit(r.stdout)
 if profile=='array-support':
  p=test/'source/bin/rust/prelude_core.rsspec';p.write_bytes(p.read_bytes()+b'\n// deliberate recipe tamper rejection control\n');rr=subprocess.run(cmd,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT);(out/'tamper_rejection.log').write_text(rr.stdout);records.append({'control':'tracked spec alteration must reject','command':cmd,'exit_code':rr.returncode,'output_sha256':hashlib.sha256(rr.stdout.encode()).hexdigest()});assert rr.returncode!=0
 shutil.rmtree(test)
record={'completed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'script_sha256':hashlib.sha256(script.read_bytes()).hexdigest(),'scope':'All five source-only profiles replayed against local mirror of exact public pinned commit. Full dependency bootstrap/build not repeated by new recipe. Existing native builds separately recorded.','runs':records}
(out/'RESULT.json').write_text(json.dumps(record,indent=2)+'\n');shutil.copyfile(out/'RESULT.json',root/'REPRODUCTION_VALIDATION.json')
