#!/usr/bin/env python3
"""Check production-to-reference source bodies in exact #850 Git objects."""
import argparse
import difflib
import hashlib
import json
from pathlib import Path
import subprocess

import pygments
from pygments.lexers.rust import RustLexer
from pygments.token import Comment

HEAD='2f509e84cdfe180faf8e611ec154fe1a1f1a95fd'
BASE='f94155ef2983580c9c012740b75793df2922d2e5'
TREE='6046e815ac9447b59abbf60c3c8dc99c7d458df2'
P='verifast-proofs/core/num/imp/flt2dec/'
L='library/core/src/num/imp/'
REF='936348ef44b08eaf0f30b05953ee299c052233035b2eccf8cb7548aa805063a9'
SELECT='0b5bbe4dc7122a5d99fb1b073970b8dcb938dac7960e4bdfce3b68e99216c247'

def must(ok,label):
    if not ok: raise ValueError(label)

def sha(b): return hashlib.sha256(b).hexdigest()

def tok(data):
    s=data.decode('utf-8'); line=1; last=0; out=[]
    for pos,k,v in RustLexer().get_tokens_unprocessed(s):
        line+=s.count('\n',last,pos); last=pos
        if not v.strip() or (k in Comment and not k in Comment.Preproc): continue
        out.append((v,line))
    return out

def vals(seq): return [v for v,_ in seq]

def definitions(ts,name):
    out=[]
    for i in range(len(ts)-1):
        if ts[i][0]!='fn' or ts[i+1][0]!=name: continue
        j=i+2
        while j<len(ts) and ts[j][0] not in ('{',';'): j+=1
        must(j<len(ts),'unterminated function declaration '+name)
        if ts[j][0]==';': continue
        depth=1; k=j+1
        while k<len(ts) and depth:
            depth+=int(ts[k][0]=='{')-int(ts[k][0]=='}'); k+=1
        must(depth==0,'unbalanced function body '+name)
        out.append({'line':ts[i][1],'signature':vals(ts[i+2:j]),'body':ts[j:k]})
    return out

def one(seq,label):
    must(len(seq)==1,f'{label}: expected exactly one definition, got {len(seq)}')
    return seq[0]

def contains(h,n): return any(h[i:i+len(n)]==n for i in range(len(h)-len(n)+1))

def compare(native,reference):
    a,b=native['body'],reference['body']; av,bv=vals(a),vals(b); edits=[]
    for op,i,j,k,l in difflib.SequenceMatcher(a=av,b=bv,autojunk=False).get_opcodes():
        if op!='equal':
            edits.append({'from':av[i:j],'to':bv[k:l],'native_line':a[min(i,len(a)-1)][1],'reference_line':b[min(k,len(b)-1)][1]})
    return {'native_declaration_line':native['line'],'reference_declaration_line':reference['line'],
            'native_body_token_sha256':sha(json.dumps(av).encode()),'reference_body_token_sha256':sha(json.dumps(bv).encode()),
            'native_signature_sha256':sha(json.dumps(native['signature']).encode()),'reference_signature_sha256':sha(json.dumps(reference['signature']).encode()),
            'same_body_tokens':av==bv,'diffs':edits}

def main():
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--repo',required=True,type=Path); p.add_argument('--output',type=Path)
    a=p.parse_args(); repo=a.repo.resolve()
    git=['git','-c','safe.directory='+repo.as_posix(),'-C',str(repo)]
    def run(*cmd): return subprocess.check_output(git+list(cmd))
    def blob(path,ref=HEAD): return run('show',ref+':'+path)
    must(run('show','-s','--format=%H %T %P',HEAD).decode().split()==[HEAD,TREE,BASE],'wrong object or ancestry')
    must(not run('diff','--name-only',BASE,HEAD,'--','library'),'production difference')
    r=blob(P+'original/lib.rs'); s=blob(P+'strict-native-selection.json'); sel=json.loads(s)
    must(sha(r)==REF and sha(s)==SELECT,'reference or selection pin failed')
    must(sha(blob(P+sel['candidate']))==sel['candidate_sha256'],'annotated proof pin')
    native={}; files=[]
    for e in sel['native_sources']:
        f,snap,expect=e['path'],e['snapshot'],e['sha256']; raw=blob(f)
        must(raw==blob(f,BASE)==blob(P+snap) and sha(raw)==expect,f+' differs from parent/snapshot')
        native[f]=tok(raw); files.append({'path':f,'snapshot':P+snap,'sha256':expect})
    rt=tok(r); mod=L+'flt2dec/mod.rs'; grisu=L+'flt2dec/strategy/grisu.rs'; dragon=L+'flt2dec/strategy/dragon.rs'
    mods={'grisu':grisu,'dragon':dragon,'flt2dec':mod}
    mul=[([],['fp_mul','(']),(['.','mul','('],[','])]
    norm=[([],['fp_normalize','(']),(['.','normalize','('],[])]
    nto=[([],['crate','::','dependency_helpers','::','fp_normalize_to','(']),(['.','normalize_to','('],[','])]
    adapt={'grisu::format_exact_opt':norm+mul,'grisu::format_shortest_opt':norm+2*nto+3*mul}
    must(len(set(sel['targets']))==len(sel['targets'])==12,'challenge inventory count')
    targets={}
    for name in sel['targets']:
        ns,n=name.split('::'); native_fn=one(definitions(native[mods[ns]],n),name); possible=definitions(rt,n)
        if n in ('format_exact','format_shortest'):
            must(len(possible)==2 and ns in ('grisu','dragon'),'unexpected duplicate '+name)
            tag=f'dragon_{"exact" if n=="format_exact" else "shortest"}_body'
            mark=[line for i,(v,line) in enumerate(rt[:-2]) if v=='mod' and rt[i+1][0]==tag and rt[i+2][0]=='{']
            must(len(mark)==1 and possible[0]['line']<mark[0]<possible[1]['line'],'Dragon module order '+name)
            staged=possible[0 if ns=='grisu' else 1]
        else: staged=one(possible,name)
        check=compare(native_fn,staged)
        must(native_fn['signature']==staged['signature'],'target signature differs at '+name)
        check['signature_tokens_match_checked']=True
        must([(x['from'],x['to']) for x in check['diffs']]==adapt.get(name,[]),'unreviewed token difference at '+name)
        targets[name]={'native_path':mods[ns],**check}
    helpers={}
    for path,n in [(mod,'round_up'),(dragon,'div_2pow10'),(dragon,'mul_pow10'),(L+'flt2dec/estimator.rs','estimate_scaling_factor')]:
        c=compare(one(definitions(native[path],n),n),one(definitions(rt,n),n))
        must(c['same_body_tokens'] and c['native_signature_sha256']==c['reference_signature_sha256'],n+' helper body or signature differs')
        helpers[n]={'native_path':path,'signature_tokens_match_checked':True,**c}
    fp=L+'diy_float.rs'
    for old in ('mul','normalize','normalize_to'):
        new='fp_'+old; aa=one(definitions(native[fp],old),old); bb=one(definitions(rt,new),new)
        ren={'self':'input','Self':'Fp'}; sa=aa['signature']
        must(sa[:2]==['(','self'],old+' native receiver')
        mapped={**aa,'body':[(ren.get(v,v),line) for v,line in aa['body']],
                'signature':['(','input',':','Fp',*[ren.get(t,t) for t in sa[2:]]]}
        c=compare(mapped,bb)
        must(c['same_body_tokens'] and mapped['signature']==bb['signature'],new+' mapped body/receiver signature differs')
        helpers[new]={'native_path':fp,'native_name':old,'applied_receiver_rename':ren,'mapped_signature_checked':True,**c}
    for directive in ('use crate::dependency_helpers::{fp_mul,fp_normalize};','mod dependency_helpers { use core::num::imp::diy_float::Fp;'):
        must(contains(vals(rt),vals(tok(directive.encode()))),'assembly adapter import drift')
    out={'schema':'ch28.pr850.source-map.v1','status':'PASS_EXACT_PINNED_SOURCE_BODY_MAP','head':HEAD,'tree':TREE,'base':BASE,
         'reference_sha256':REF,'selection_sha256':SELECT,'lexer_version':pygments.__version__,'native_snapshots':files,'targets':targets,'helpers':helpers,
         'identical_target_bodies':sum(c['same_body_tokens'] for c in targets.values()),'adapted_target_bodies':sum(not c['same_body_tokens'] for c in targets.values()),
         'limits':'Whitespace/comments removed; exact body/token map and named helper wrappers. Not Rust name/type resolution or a native semantic-equivalence theorem.'}
    must(out['identical_target_bodies']==10 and out['adapted_target_bodies']==2 and len(helpers)==7,'denominator changed')
    if a.output:
        with a.output.open('x',encoding='utf-8',newline='\n') as f: json.dump(out,f,indent=2,sort_keys=True); f.write('\n')
    print(out['status'],'10 identical + 2 adapted target bodies; 7 helper bodies; 5 native/snapshot pins')

if __name__=='__main__': main()
