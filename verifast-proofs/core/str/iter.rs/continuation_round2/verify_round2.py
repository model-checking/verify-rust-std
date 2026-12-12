#!/usr/bin/env python3
"""Repository-bound R2 generic repair; preserves and requires the separate R1 gates."""
import argparse, hashlib, importlib.util, json, os, subprocess, sys, time
from pathlib import Path
HERE=Path(__file__).resolve().parent
R1=HERE.parent/'continuation'
PAYLOAD=HERE/'payload'

def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def need(ok,message):
    if not ok:raise ValueError(message)
def load(p):return json.loads(Path(p).read_text())
def load_r1():
    sys.path.insert(0,str(R1))
    spec=importlib.util.spec_from_file_location('r1_verified_driver',R1/'verify.py');module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);return module

def source_checks(profile,r1):
    for path,digest in profile['files'].items():need(sha(HERE/path)==digest,'R2 input changed: '+path)
    manifest=load(PAYLOAD/'PORTABLE_INPUTS.json')
    for path,digest in manifest.items():need(sha(PAYLOAD/path)==digest,'Frozen portable input changed: '+path)
    for path,digest in profile['r1_required_files'].items():need(sha(R1/path)==digest,'Historical R1 input changed: '+path)
    identity=r1.source_checks(load(R1/'PROFILE.json'))
    repo=Path(identity['repository'])
    need(sha(repo/'library/core/src/str/iter.rs')==profile['native_iter_sha256'],'Native iterator source changed')
    need(sha(repo/'library/core/src/str/pattern.rs')==profile['native_pattern_sha256'],'Native Pattern source changed')
    need((repo/'library/core/src/str/iter.rs').read_bytes()==(PAYLOAD/'generic_direct/main/original/str/iter.rs').read_bytes(),'R2 original differs from repository native source')
    return identity

def prior_gates(profile,r1,tools,tools_dir,result_dir):
    r1.tools_check(tools)
    record=load(result_dir/'RECEIPT.json')
    need(record['status']=='PASS_REPOSITORY_CONTINUATION','Historical R1 pipeline did not complete')
    need(record['profile_sha256']==sha(R1/'PROFILE.json'),'R1 receipt names a different profile')
    need(record['tools_receipt_sha256']==sha(tools_dir/'TOOLS.json'),'R1 receipt names different tools')
    for path,digest in load(R1/'PROFILE.json')['source_files'].items():need(sha(result_dir/'source'/path)==digest,'R1 executed input changed: '+path)
    for command in record['commands']:
        need(command['exit_code']==0,'R1 command failed')
        need(sha(result_dir/(command['name']+'.log'))==command['log_sha256'],'R1 log changed: '+command['name'])
    result=record['results']
    need(result['projection_controls']['matched']==result['projection_controls']['total']==17,'R1 frontend gate incomplete')
    need(result['proof_controls']['matched']==result['proof_controls']['total']==3,'R1 proof rejection gate incomplete')
    need(result['refinement_on']==result['refinement_off']=='PASS','R1 refinements incomplete')
    for name,count in [('main_on',2399),('main_off',2399),('composed_clients_on',2506),('composed_clients_off',2506)]:need(result[name]['statements']==count,'R1 proof count differs')
    kernel=load(result_dir/'kernel/RECEIPT.json')
    need(kernel['exit_code']==0 and kernel['harnesses_passed']==2,'R1 fixed32 certificate incomplete')
    need(kernel['source_sha256']==profile['fixed32_source_sha256']==sha(result_dir/'kernel/sum32_fresh_native.rs'),'Fresh prerequisite kernel source differs')
    need(sha(PAYLOAD/'generic_direct/kernel/sum32_fresh_native.rs')==kernel['source_sha256'],'R2 kernel bridge differs from prerequisite')
    return {'receipt_sha256':sha(result_dir/'RECEIPT.json'),'recorded_prior_run_reused':True,'r1_reexecuted_by_this_driver':False,'fixed32_same_exact_source':True,'kernel_receipt_sha256':sha(result_dir/'kernel/RECEIPT.json'),'required_counts':{'main':2399,'clients':2506,'frontend_controls':17,'proof_controls':3,'kernel_harnesses':2}}

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--tools',type=Path);ap.add_argument('--r1-results',type=Path);ap.add_argument('--output',type=Path);ap.add_argument('--source-only',action='store_true');ap.add_argument('--preflight-only',action='store_true');a=ap.parse_args()
    profile=load(HERE/'PROFILE.json');r1=load_r1();source=source_checks(profile,r1)
    if a.source_only:print('PASS_R2_REPOSITORY_SOURCE_BINDING');return
    need(a.tools and a.r1_results and a.output,'Supply --tools, --r1-results and fresh --output')
    tools_dir=a.tools.resolve();result_dir=a.r1_results.resolve();out=a.output.resolve();need(not out.exists(),'Use a fresh output directory');tools=load(tools_dir/'TOOLS.json');prior=prior_gates(profile,r1,tools,tools_dir,result_dir)
    out.mkdir(parents=True)
    env=os.environ.copy();env.update(RUSTUP_HOME=tools['rustup_home'],CARGO_HOME=tools['cargo_home'],RUSTUP_TOOLCHAIN='nightly-2026-09-25');env['PATH']=str(Path(tools['cargo_home'])/'bin')+os.pathsep+env.get('PATH','');env['LD_LIBRARY_PATH']=str(Path(tools['verifast']['base'])/'vfdeps-adf88dc/lib');env['PYTHONDONTWRITEBYTECODE']='1'
    vf=(Path(tools['verifast']['bin'])/'verifast').resolve(strict=True);tool_source=Path(tools['verifast']['source']).resolve()
    cmd=[sys.executable,str(PAYLOAD/'reproduce.py'),'--kind','generic','--verifast',str(vf),'--tool-source',str(tool_source),'--build-receipt',str(tools_dir/'TOOLS.json'),'--output',str(out/'generic')]
    if a.preflight_only:cmd+=['--preflight-only']
    start=time.monotonic();log=out/'generic_driver.log'
    with log.open('wb')as f:cp=subprocess.run(cmd,cwd=HERE,env=env,stdout=f,stderr=subprocess.STDOUT)
    record={'status':'RUNNING','repository':source,'profile_sha256':sha(HERE/'PROFILE.json'),'tools_receipt_sha256':sha(tools_dir/'TOOLS.json'),'prior_gates':prior,'command':cmd,'exit_code':cp.returncode,'seconds':time.monotonic()-start,'driver_log_sha256':sha(log),'scope':'R2 generic direct-reference observation repair only; separate native fieldwise/Char profiles are not run here.','remote_CI_executed':env.get('GITHUB_ACTIONS')=='true','challenge_acceptance_claim':False,'seven_imported_Pattern_laws_remain':True}
    try:
        need(cp.returncode==0,'R2 portable runner failed; inspect retained driver log')
        if a.preflight_only:
            record['status']='PASS_R2_REPOSITORY_PREFLIGHT_NO_NEW_PROOF_RUN';record['preflight_receipt_sha256']=sha(out/'generic/PREFLIGHT_RECEIPT.json')
        else:
            result=load(out/'generic/RECEIPT.json');need(result['status']=='PASS' and result['kind']=='generic','R2 generic runner incomplete');records={x['name']:x for x in result['records']};need(set(records)==set(profile['required_gate_names']),'Missing or unexpected R2 gate')
            for name,count in [('main_on',2404),('main_off',2404),('generic_on',2511),('generic_off',2511)]:need(records[name]['status']=='PASS' and records[name]['exit_code']==0 and records[name]['statements']==[count],'R2 positive gate differs: '+name)
            for name in profile['required_rejections']:need(records[name]['status']=='PASS' and records[name]['exit_code']!=0 and records[name]['expected_error'],'R2 rejection gate incomplete: '+name)
            for item in result['records']:
                need(item['status']=='PASS','R2 command failed: '+item['name']);need(sha(out/'generic'/(item['name']+'.log'))==item['log_sha256'],'R2 log changed: '+item['name'])
            record.update(status='PASS_R2_REPOSITORY_CONTINUATION',generic_receipt_sha256=sha(out/'generic/RECEIPT.json'),results={n:{'status':x['status'],'exit_code':x['exit_code'],'statements':x['statements']}for n,x in records.items()},positive_no_focus=True,positive_no_global_allow_dead_code=True)
        need(source_checks(profile,r1)==source,'Repository source changed during R2 run');need(prior_gates(profile,r1,tools,tools_dir,result_dir)==prior,'Prerequisite evidence changed during R2 run')
    except Exception as exc:
        record.update(status='FAILED',failure=str(exc));(out/'RECEIPT.json').write_text(json.dumps(record,indent=2)+'\n');raise
    (out/'RECEIPT.json').write_text(json.dumps(record,indent=2)+'\n');print(record['status'])
if __name__=='__main__':main()
