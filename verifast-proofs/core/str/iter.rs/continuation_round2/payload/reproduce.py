#!/usr/bin/env python3
"""Replay the concrete Char refinement or repaired generic CH22 interface."""
import argparse, hashlib, importlib.util, json, os, re, shlex, shutil, subprocess, time
from pathlib import Path
HERE=Path(__file__).resolve().parent

def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def require(ok,msg):
    if not ok: raise ValueError(msg)
def coverage(s):
    return {'statements':[int(x) for x in re.findall(r'0 errors found \((\d+) statements verified\)',s)],
            'verified_names':re.findall(r"Verifying function '(.*?)'$",s,re.M),
            'prototype_names':re.findall(r"Function '(.*?)': Function prototype implementation check",s)}
def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--kind',choices=['char','generic'],required=True)
    a.add_argument('--verifast',type=Path,required=True)
    a.add_argument('--env',type=Path)
    a.add_argument('--tool-source',type=Path)
    a.add_argument('--build-receipt',type=Path)
    a.add_argument('--output',type=Path,required=True)
    a.add_argument('--mode',choices=['on','off','both'],default='both')
    a.add_argument('--preflight-only',action='store_true')
    a.add_argument('--no-controls',action='store_true')
    a.add_argument('--no-refinement',action='store_true')
    a.add_argument('--resume',action='store_true',help='Reuse only exact successful log/command gates after rechecking source/tool pins')
    a=a.parse_args(); vf=a.verifast.resolve(); out=a.output.resolve()
    require(a.resume or not out.exists(),'Use a fresh output directory');out.mkdir(parents=True,exist_ok=a.resume)
    pins=json.loads((HERE/'PINS.json').read_text());env=os.environ.copy()
    if a.env:
        raw=subprocess.check_output(['bash','-c','source "$1" || exit $?\nenv -0','ch22-round2-env',str(a.env.resolve())])
        env=dict(x.decode().split('=',1) for x in raw.split(b'\0') if b'=' in x)
    def preflight():
        for name,digest in pins['sources'].items():require(sha(HERE/name)==digest,'Source changed: '+name)
        require(bool(a.tool_source)==bool(a.build_receipt),'Source-build mode requires both source and successful build receipt')
        actual={n:sha(vf.parent/n) for n in ['verifast','vf-rust-mir-exporter','refinement-checker']}
        if a.tool_source:
            src=a.tool_source.resolve();require(vf.parent==src/'bin','Verifier is not in the checked source tree')
            tree=subprocess.check_output(['git','-C',str(src),'write-tree'],text=True).strip()
            require(tree==pins['tool_source_trees'][a.kind],'Unrecognized verifier source tree')
            require(subprocess.run(['git','-C',str(src),'diff','--quiet']).returncode==0,'Working source differs from checked tree')
            receipt=json.loads(a.build_receipt.read_text())
            require(receipt.get('status') in {'PASS','PASS_PINNED_TOOLS_BUILT'},'Build receipt did not pass')
            require(all(v in json.dumps(receipt) for v in actual.values()),'Build receipt does not bind actual binaries')
            identity={'mode':'checked-source-build','tree':tree,'build_receipt_sha256':sha(a.build_receipt)}
        else:
            require(actual==pins['binaries'][a.kind],'Use checked-source-build mode for rebuilt tools')
            identity={'mode':'exact-recorded-binaries'}
        runtime={str(p.relative_to(vf.parent)):sha(p) for p in (vf.parent/'rust').rglob('*.rsspec')}
        require(runtime==pins['runtime'],'Actual adjacent runtime differs')
        compiler=subprocess.check_output(['rustc','--version','--verbose'],env=env,text=True)
        require(compiler==pins['rustc_version'],'Compiler version differs')
        spec=importlib.util.spec_from_file_location('native_guard',HERE/'native_source_guard.py')
        m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
        source=m.check(HERE,HERE/'verified/str/pattern.rs')
        return {'verifier':str(vf),'binaries':actual,'runtime_root':str(vf.parent),'runtime':runtime,
                'compiler':compiler,'tool_identity':identity,'native_source_binding':source}
    identity=preflight();(out/'PREFLIGHT_RECEIPT.json').write_text(json.dumps({'status':'PASS',**identity},indent=2)+'\n')
    if a.preflight_only: print('PASS preflight');return
    records=[]
    def run(label,cmd,cwd,expected=None,error=None,body=None):
        log=out/(label+'.log');started=time.monotonic()
        cached=out/(label+'.json')
        if a.resume and cached.exists() and not label.startswith('compile_'):
            old=json.loads(cached.read_text())
            if old['status']=='PASS' and old['command']==[str(x) for x in cmd] and old['cwd']==str(cwd) and old['log_sha256']==sha(log):
                text=log.read_text(errors='replace');cov=coverage(text)
                valid=(not error or (error in text and body in cov['verified_names']+cov['prototype_names']))
                if expected:valid &= cov['statements']==[expected['statements']] and cov['verified_names']==expected['verified_names'] and cov['prototype_names']==expected['prototype_names']
                if valid: records.append(old);return text
        with log.open('w') as stream:
            proc=subprocess.run([str(x) for x in cmd],cwd=cwd,env=env,stdout=stream,stderr=subprocess.STDOUT,timeout=900)
        text=log.read_text(errors='replace');cov=coverage(text)
        ok=proc.returncode==0
        if error:ok=proc.returncode!=0 and error in text and body in cov['verified_names']+cov['prototype_names']
        elif expected:
            ok &= cov['statements']==[expected['statements']]
            ok &= cov['verified_names']==expected['verified_names'] and cov['prototype_names']==expected['prototype_names']
        rec={'name':label,'status':'PASS' if ok else 'FAIL','exit_code':proc.returncode,'seconds':time.monotonic()-started,
             'command':[str(x) for x in cmd],'cwd':str(cwd),'log_sha256':sha(log),'expected_error':error,**cov}
        (out/(label+'.json')).write_text(json.dumps(rec,indent=2)+'\n');records.append(rec)
        require(ok,label+' failed its exact expected gate');return text
    modes=['on','off'] if a.mode=='both' else [a.mode]
    support=out/'support';support.mkdir(exist_ok=a.resume)
    if a.kind=='generic':
        g=HERE/'generic_direct'
        run('compile_safety',['rustc','--crate-type=proc-macro','--crate-name=safety','--out-dir',support,g/'support/safety.rs'],HERE)
        run('compile_pattern',['rustc','--edition=2024','--crate-type=rlib','--crate-name=ch22_pattern','--extern','safety='+str(support/'libsafety.so'),'-o',support/'libch22_pattern.rlib',g/'pattern_crate/lib.rs'],HERE)
    def rust(debug):
        opts=['--edition','2021' if a.kind=='char' else '2024','-C','target-feature=-neon','-C','panic=unwind','-C','debug-assertions='+debug]
        if a.kind=='char':opts+=['--target','aarch64-unknown-linux-gnu']
        else:opts+=['--extern','safety='+str(support/'libsafety.so'),'--extern','ch22_pattern='+str(support/'libch22_pattern.rlib'),'-L','dependency='+str(support)]
        return shlex.join(opts)
    def command(debug,focus=None):
        cmd=[vf,'-verbose','1','-rustc_args',rust(debug),'-skip_specless_fns','-track_ref_mut']
        if a.kind=='generic':cmd+=['-allow_assume','-native_projection_identity','-extern_spec','ch22_pattern='+str(HERE/'generic_direct/pattern.rsspec')]
        if focus:cmd+=['-allow_dead_code','-focus',focus]
        return cmd+['verified/lib.rs']
    gates=[('char',HERE)] if a.kind=='char' else [('main',HERE/'generic_direct/main'),('generic',HERE/'generic_direct/proof')]
    for gate,cwd in gates:
        for debug in modes:run(gate+'_'+debug,command(debug),cwd,pins[gate])
    if not a.no_controls:
        controls=[]
        if a.kind=='char':
            text=(HERE/'verified/str/pattern.rs').read_text();start=text.index('unsafe fn char_refined_two_aliases')
            anchor='    //@ leak type_interp::<CharSearcher<\'a>>();\n    result';pos=text.index(anchor,start)
            mutated=text[:pos]+text[pos:].replace(anchor,anchor.replace('    result','    //@ assert false;\n    result'),1)
            controls=[('false_after_alias_recovery','verified/str/pattern.rs',mutated,'Cannot prove false.','str::pattern::char_refined_two_aliases',start)]
        else:
            text=(HERE/'generic_direct/proof/verified/str/iter.rs').read_text();start=text.index("    fn remainder<'b>(&'b self)")
            pos=text.index('        let outcome = call();',start)
            mutated=text[:pos]+text[pos:].replace('        let outcome = call();','        let outcome = call();\n        assert false;',1)
            controls.append(('false_after_native_remainder','verified/str/iter.rs',mutated,'Cannot prove false.','str::iter::SplitInternal::<\'a, P>::remainder',start))
            extra="\nunsafe fn de_marker_only_control<'a, S: DoubleEndedSearcher<'a>>()\n//@ req thread_token(?t);\n//@ ens thread_token(t);\n//@ on_unwind_ens false;\n{\n    crate::str::pattern::require_double_ended_contract::<S>();\n}\n"
            controls.append(('marker_without_live_state','verified/str/iter.rs',text+extra,'No matching heap chunks: ch22_pattern::pattern::Searcher_state','str::iter::de_marker_only_control',len(text)+1))
            extra="\n/*@\nlem origin_only_observation_control<'a, S>(k: lifetime_t, t: thread_id_t, p: *S, x: *S, h: *str, hb: list<u8>)\n    req [_]ch22_pattern::pattern::Searcher_observation::<'a, S>(k, t, x, h, hb) &*& ref_origin(p) == ref_origin(x);\n    ens [_]ch22_pattern::pattern::Searcher_observation::<'a, S>(k, t, p, h, hb);\n{}\n@*/\n"
            controls.append(('origin_equality_without_transport','verified/str/iter.rs',text+extra,'No matching heap chunks: [_]ch22_pattern::pattern::Searcher_observation','str::iter::origin_only_observation_control',len(text)+5))
            text=(HERE/'generic_direct/proof/verified/str/composed_clients.rs').read_text();start=text.index('fn constructed_split_steps');pos=text.index('    iterator_take_step(it)',start)
            mutated=text[:pos]+text[pos:].replace('    iterator_take_step(it)','    let result = iterator_take_step(it);\n    //@ assert false;\n    result',1)
            controls.append(('false_after_composed_result','verified/str/composed_clients.rs',mutated,'Cannot prove false.','str::composed_clients::constructed_split_steps',start))
        for name,relative,text,error,body,pos in controls:
            root=out/name;source=HERE if a.kind=='char' else HERE/'generic_direct/proof'
            shutil.copytree(source/'verified',root/'verified',dirs_exist_ok=a.resume)
            (root/relative).write_text(text)
            line=text[:pos].count('\n')+1
            run(name,command('on',relative+':'+str(line)),root,error=error,body=body)
    if a.kind=='generic' and not a.no_refinement:
        g=HERE/'generic_direct';norm=out/'normalized'
        run('normalize_kernel',['python3',g/'normalize_bridge.py','--source',g/'main','--out',norm,'--receipt',out/'KERNEL_NORMALIZATION.json','--native-source',g/'kernel/sum32_fresh_native.rs','--native-receipt',g/'kernel/RECEIPT.json'],HERE)
        run('normalize_macros',['python3',g/'normalize_macros.py','--tree',norm,'--receipt',out/'DE_MACRO_NORMALIZATION.json'],HERE)
        for debug in modes:
            text=run('refinement_'+debug,[vf.parent/'refinement-checker','--rustc-args',rust(debug),'original/lib.rs','verified/lib.rs'],norm)
            require('No refinement errors found' in text,'Missing refinement success')
    require(preflight()==identity,'Inputs changed during verification')
    summary={'status':'PASS','kind':a.kind,'identity':identity,'pins_sha256':sha(HERE/'PINS.json'),'records':records,
             'positive_no_focus':True,'positive_no_global_allow_dead_code':True,'track_ref_mut':True,
             'generic_scope':'Eight core Pattern laws remain imported (six lifecycle, L7, and observation rebind). Direct-reference observations require real explicit transport.'}
    (out/'RECEIPT.json').write_text(json.dumps(summary,indent=2)+'\n');print('PASS',a.kind)
if __name__=='__main__':main()
