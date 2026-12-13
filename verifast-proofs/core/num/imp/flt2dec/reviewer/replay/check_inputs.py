#!/usr/bin/env python3
"""Bind a supplied source-built gate runtime and compiler to exact #850."""
import argparse
import hashlib
import json
from pathlib import Path
import re

P='verifast-proofs/core/num/imp/flt2dec'
HE='2f509e84cdfe180faf8e611ec154fe1a1f1a95fd'
SEL='0b5bbe4dc7122a5d99fb1b073970b8dcb938dac7960e4bdfce3b68e99216c247'
GATE='33e5a61dd098450cddd05bc025fb410abb2d96b8688c697deb13e6cd679af7d0'
ACQUIRE='d702aadcf3ead023512a32807175f17cfa1394f50b38fa353e53a4321732d874'
STATUS='PASS_STRICT_5857_COMPARATOR_SOURCE13_ROUND11_PLUS2'
TOOLS={'verifast','refinement-checker','vf-rust-mir-exporter','libz3.so'}

def req(ok,problem):
    if not ok: raise ValueError(problem)

def hash_file(path):
    with path.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()

def load(path): return json.loads(path.read_bytes())

def pin(path,digest):
    req(path.is_file() and not path.is_symlink() and hash_file(path)==digest,'pin mismatch: '+str(path))

def member(root,name):
    rel=Path(name)
    req(not rel.is_absolute() and '..' not in rel.parts and name, 'invalid manifest member: '+name)
    p=root/rel
    req(p.resolve().is_relative_to(root),'manifest path escape: '+name)
    return p

def tree(root,pins):
    req(root.is_dir(),'missing inventory directory: '+str(root))
    actual={p.relative_to(root).as_posix() for p in root.rglob('*') if p.is_file() or p.is_symlink()}
    req(actual==set(pins), f'inventory differs: {sorted(actual ^ set(pins))[:8]}')
    for name,digest in pins.items(): pin(member(root,name),digest)

def selected_root(checkout):
    proof=checkout.resolve()/P
    p=proof/'strict-native-selection.json'
    pin(p,SEL); s=load(p)
    pin(proof/'ci/public-source-v6/strict_offline_gate.py',GATE)
    pin(proof/'ci/public-source-v6/provision_public_inputs.py',ACQUIRE)
    pin(member(proof,s['candidate']),s['candidate_sha256'])
    pin(member(proof,s['original']),s['original_sha256'])
    for item in s['native_sources']:
        pin(member(checkout.resolve(),item['path']),item['sha256'])
        pin(member(proof,item['snapshot']),item['sha256'])
    req(s['expected_target_count']==12 and s['expected_verified_statements']==5857,'selection denominator drift')
    return proof,s

def check(checkout,gate,compiler):
    proof,s=selected_root(checkout)
    receipt=gate/'RECEIPT.json'; r=load(receipt)
    req(r['status']==STATUS and r['verified_statements']==5857 and r['selected_selection_sha256']==SEL and
        r['script_sha256']==GATE,'unexpected offline receipt or profile')
    models=s['runtime_model_files_sha256']; bins=r['tool_binary_sha256']; pinned_compiler=s['toolchain_files_sha256']
    req(len(models)==109 and len(pinned_compiler)==3395 and set(bins)==TOOLS,'runtime/compilation inventory changed')
    req(bins['libz3.so']=='1837668dc531d14b3a4fffc0b690b77929d29c41868f98a89686f5ff64da95ea','solver pin changed')
    tree(gate/'runtime',{**models,**bins}); tree(compiler,pinned_compiler)
    preflight=gate/'preflight.json'
    pin(preflight,r['preflight_sha256']); req(load(preflight)['routes']['interfaces']==['lo'],'recorded run was not loopback-only')
    for label,row in {**{'build_'+n:v for n,v in r['build_runs'].items()},'verification':r['proof_run'],'comparison':r['comparison_run']}.items():
        for channel in ('stdout','stderr'): pin(gate/(label+'.'+channel),row[channel+'_sha256'])
        req(row['exit_code']==0,'nonzero '+label)
    req(b'0 errors found (5857 statements verified)' in (gate/'verification.stdout').read_bytes() and
        b'No refinement errors found' in (gate/'comparison.stdout').read_bytes(),'raw proof/comparison result mismatch')
    source=gate/'source_controls/receipt.json'; rounds=gate/'round_controls/receipt.json'
    pin(source,r['source_controls_receipt_sha256']); pin(rounds,r['round_controls_receipt_sha256'])
    rs=load(source); rr=load(rounds)
    req(rs['status']=='PASS_SOURCE_6_POS_7_NEG' and len(rs['results'])==13 and all(x['passed'] for x in rs['results']),'source controls fail')
    req(rr['status']=='PASS_STRICT_ROUND_UP_11_PLUS_2' and rr['suite_exit_code']==0 and
        rr['result']['matched_control_count']==11 and len(rr['result']['separate_positive_baseline_checks'])==2,'versioned round controls fail')
    return {'status':'PASS_SOURCE_BUILT_PR850_INPUTS','head':HE,'selection_sha256':SEL,'proof_sha256':s['candidate_sha256'],
            'reference_sha256':s['original_sha256'],'source_built_receipt_sha256':hash_file(receipt),
            'runtime_binaries_sha256':bins,'compiler_files':len(pinned_compiler),'runtime_files':len(models)+len(bins),
            'compiler_manifest_and_runtime_bytes_checked':True,'claim':'Checks local bytes and outputs against the exact gate; not a new verification or a hosted attestation.'}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--checkout',required=True,type=Path)
    ap.add_argument('--checkout-only',action='store_true')
    ap.add_argument('--gate',type=Path); ap.add_argument('--compiler',type=Path); ap.add_argument('--output',type=Path)
    a=ap.parse_args()
    if a.checkout_only:
        _,s=selected_root(a.checkout)
        r={'status':'PASS_EXACT_PR850_CHECKOUT_INPUTS','head':HE,'selection_sha256':SEL,'proof_sha256':s['candidate_sha256']}
    else:
        req(a.gate is not None and a.compiler is not None,'--gate and --compiler are required unless --checkout-only')
        r=check(a.checkout,a.gate.resolve(),a.compiler.resolve())
    encoded=json.dumps(r,sort_keys=True,indent=2)+'\n'
    if a.output:
        with a.output.open('x',encoding='utf-8',newline='\n') as f: f.write(encoded)
    print(encoded,end='')

if __name__=='__main__': main()
