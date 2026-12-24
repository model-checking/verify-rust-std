#!/usr/bin/env python3
from pathlib import Path
import subprocess,hashlib,json,time,datetime
root=Path(__file__).resolve().parent
out=root/'receipts';out.mkdir(exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
args='--edition 2021 --target aarch64-unknown-linux-gnu -C target-feature=-neon -C panic=unwind'
base=root/'encoder_concrete.rs';negative=root/'negative';negative.mkdir(exist_ok=True)
p1=negative/'wrong_runtime_tag.rs';p1.write_text(base.read_text().replace('const TAG_TWO_B:u8=0b1100_0000;','const TAG_TWO_B:u8=0b1100_0001;'))
p2=negative/'surrogates_allowed.rs';s=base.read_text();s=s.replace('req is_unicode_scalar_value(c) == true;','req 0 <= c as u32 &*& c as u32 <= 0x10ffff;',1);p2.write_text(s)
cases=[('native_positive',[str(root/'runtime/verifast'),'-allow_dead_code','-rustc_args',args,str(base)],0),('refinement',[str(root/'runtime/refinement-checker'),'--rustc-args',args,str(root/'encoder_original.rs'),str(base)],0),('wrong_runtime_tag',[str(root/'runtime/verifast'),'-allow_dead_code','-rustc_args',args,str(p1)],1),('surrogates_allowed',[str(root/'runtime/verifast'),'-allow_dead_code','-rustc_args',args,str(p2)],1)]
results=[]
for name,cmd,expect in cases:
 before={str(p):sha(p) for p in [base,root/'encoder_original.rs',p1,p2,root/'runtime/verifast',root/'runtime/refinement-checker']}
 start=time.monotonic();r=subprocess.run(cmd,cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True);dt=time.monotonic()-start
 (out/(name+'.log')).write_text(r.stdout)
 rec={'name':name,'command':cmd,'exit_code':r.returncode,'expectation':'success' if expect==0 else 'semantic rejection','seconds':dt,'files_before':before,'files_unchanged':all(sha(Path(p))==h for p,h in before.items()),'log_sha256':hashlib.sha256(r.stdout.encode()).hexdigest()}
 results.append(rec);print(name,r.returncode,round(dt,2),r.stdout[-300:],flush=True)
 if (expect==0 and r.returncode!=0) or (expect!=0 and r.returncode==0):break
record={'completed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'runs':results,'spec_files':{str(p.relative_to(root/'runtime')):sha(p) for p in sorted((root/'runtime/rust').rglob('*.rsspec'))},'no_assume_flags':True,'checks':'Unwind and reference-creation checks retained; allow_dead_code only for provably unreachable insufficient-buffer branch.'}
(out/'RESULT.json').write_text(json.dumps(record,indent=2)+'\n')
if len(results)!=4 or any((r['exit_code']==0)!=(r['expectation']=='success') for r in results):raise SystemExit(1)
