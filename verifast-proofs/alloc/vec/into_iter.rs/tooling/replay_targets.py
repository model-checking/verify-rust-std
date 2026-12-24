"""Focused native census: a green dependency/helper cannot stand in for a target."""
import argparse, csv, fcntl, hashlib, json, os, pathlib, re, signal, subprocess, time
from proof_profile import snapshot

INTO = 'vec::into_iter::IntoIter::<T, A>::'
ITER = 'vec::into_iter::<vec::into_iter::IntoIter<T, A> as core::iter::Iterator>::'
BACK = 'vec::into_iter::<vec::into_iter::IntoIter<T, A> as core::iter::DoubleEndedIterator>::'
TARGETS = [
 (1,'into_iter.rs','pub fn as_slice',INTO+'as_slice'),
 (2,'into_iter.rs','pub fn as_mut_slice',INTO+'as_mut_slice'),
 (3,'into_iter.rs','pub(super) fn forget_allocation_drop_remaining',INTO+'forget_allocation_drop_remaining'),
 (4,'into_iter.rs','pub(crate) fn into_vecdeque',INTO+'into_vecdeque'),
 (5,'into_iter.rs','    fn next(',ITER+'next'),
 (6,'into_iter.rs','    fn size_hint(',ITER+'size_hint'),
 (7,'into_iter.rs','    fn advance_by',ITER+'advance_by'),
 (8,'into_iter.rs','    fn next_chunk<const',ITER+'next_chunk'),
 (9,'into_iter.rs','    fn fold<B, F>',ITER+'fold'),
 (10,'into_iter.rs','    fn try_fold<B, F, R>',ITER+'try_fold'),
 (11,'into_iter.rs','    unsafe fn __iterator_get_unchecked',ITER+'__iterator_get_unchecked'),
 (12,'into_iter.rs','    fn next_back(',BACK+'next_back'),
 (13,'into_iter.rs','    fn advance_back_by',BACK+'advance_back_by'),
 (14,'into_iter.rs','    fn drop(&mut self) {','vec::into_iter::<vec::into_iter::IntoIter<T, A> as core::ops::Drop>::drop'),
 (15,'extract_if.rs',"    fn next<'s>","vec::extract_if::<vec::extract_if::ExtractIf<'a, T, F, A> as core::iter::Iterator>::next"),
 (16,'spec_extend.rs','    fn spec_extend(&mut self, iterator: IntoIter','vec::spec_extend::<vec::Vec<T, A1> as vec::spec_extend::SpecExtend<T, vec::into_iter::IntoIter<T, A2>>>::spec_extend'),
 (17,'spec_extend.rs',"    fn spec_extend(&mut self, iterator: slice::Iter", "vec::spec_extend::<vec::Vec<T, A> as vec::spec_extend::SpecExtend<&'a T, core::slice::Iter<'a, T>>>::spec_extend"),
 (18,'spec_from_elem.rs','    fn from_elem<A: Allocator>(elem: i8','vec::spec_from_elem::<i8 as vec::spec_from_elem::SpecFromElem>::from_elem'),
 (19,'spec_from_elem.rs','    fn from_elem<A: Allocator>(elem: u8','vec::spec_from_elem::<u8 as vec::spec_from_elem::SpecFromElem>::from_elem'),
 (20,'spec_from_elem.rs','    fn from_elem<A: Allocator>(_elem: ()','vec::spec_from_elem::<() as vec::spec_from_elem::SpecFromElem>::from_elem'),
 (21,'spec_from_iter.rs','    fn from_iter(iterator: IntoIter','vec::spec_from_iter::<vec::Vec<T> as vec::spec_from_iter::SpecFromIter<T, vec::into_iter::IntoIter<T>>>::from_iter'),
 (22,'spec_from_iter_nested.rs','    default fn from_iter','vec::spec_from_iter_nested::<vec::Vec<T> as vec::spec_from_iter_nested::SpecFromIterNested<T, I>>::from_iter'),
]

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--stage',type=pathlib.Path,required=True)
    p.add_argument('--tool',type=pathlib.Path,required=True)
    p.add_argument('--out',type=pathlib.Path,required=True)
    p.add_argument('--ids',default='')
    p.add_argument('--prover',choices=['Redux','Z3v4.5'],default='Redux')
    p.add_argument('--timeout-seconds',type=int,default=300)
    p.add_argument('--mode',choices=['abort','unwind'],default='abort')
    p.add_argument('--assumptions',choices=['none','inherited'],default='none',
                   help='Whether to permit explicitly recorded inherited ghost assume statements')
    a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    allowed={int(x) for x in a.ids.split(',') if x}
    env=os.environ.copy()
    runtime=pathlib.Path(__file__).resolve().parent/'replay_runtime'
    env.update(CARGO_HOME=str(runtime/'cargo'),RUSTUP_HOME=str(runtime/'rustup'),RUSTUP_TOOLCHAIN='nightly-2026-09-25')
    env['PATH']=str(runtime/'cargo/bin')+':'+env['PATH']
    env['LD_LIBRARY_PATH']=str(a.tool.resolve().parent)+':'+str(runtime/'rustup/toolchains/nightly-2026-09-25-x86_64-unknown-linux-gnu/lib')+':'+env.get('LD_LIBRARY_PATH','')
    temporary=pathlib.Path(__file__).resolve().parent/'runtime_tmp'
    temporary.mkdir(exist_ok=True)
    env['TMPDIR']=str(temporary)
    rustargs=f'--edition=2024 --crate-name=alloc --extern=safety=libsafety.so -Cpanic={a.mode} -Awarnings -Zcrate-attr=feature(register_tool) -Zcrate-attr=register_tool(lint) -Aincomplete_include'
    previous=a.out/'receipt.json'
    std_spec=a.tool.resolve().parent/'rust/std/lib.rsspec'
    profile={**snapshot(a.tool,a.stage),'mode':a.mode,'assumptions':a.assumptions,'prover':a.prover,'ocaml_runtime_parameters':env.get('OCAMLRUNPARAM'),'timeout_seconds':a.timeout_seconds}
    if previous.exists() and allowed:
        prior=json.loads(previous.read_text())
        if any(prior.get(key)!=value for key,value in profile.items()):
            raise RuntimeError('Refusing to merge census results from a different tool/specification profile')
    rows=[row for row in json.loads(previous.read_text())['targets'] if allowed and row['id'] not in allowed] if previous.exists() else []
    for number,file,marker,qualified in TARGETS:
        if allowed and number not in allowed:continue
        path=a.stage/'verified/vec'/file
        source=path.read_text();lines=source.splitlines()
        if number in (8,10):
            name='next_chunk' if number==8 else 'try_fold'
            impl=[i for i,line in enumerate(lines) if re.search(r'^impl.*\bIterator for IntoIter<',line)]
            if len(impl)!=1:raise RuntimeError(('Iterator impl',impl))
            end=next(i for i in range(impl[0]+1,len(lines)) if lines[i].startswith('}'))
            found=[i for i in range(impl[0]+1,end) if re.search(r'^\s*fn '+name+r'\b',lines[i])]
        elif number==14:
            impl=[i for i,line in enumerate(lines) if re.search(r'^unsafe impl.*\bDrop for IntoIter<',line)]
            if len(impl)!=1:raise RuntimeError(('Drop impl',impl))
            found=[next(i for i in range(impl[0]+1,len(lines)) if re.search(r'^\s*fn drop\b',lines[i]))]
        else:
            found=[i for i,line in enumerate(lines) if marker in line]
        if len(found)!=1:raise RuntimeError((number,marker,found))
        line=found[0]+1
        row=dict(id=number,target=qualified,source='verified/vec/'+file,line=line,source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),status='NOT_RUN',scope=f'generic arbitrary legal lengths; i8/u8/unit intentional specializations; panic={a.mode}',log='')
        suffix='\n'.join(lines[found[0]:])
        position=0
        for token in re.finditer(r'/\*.*?\*/|//[^\n]*|\{',suffix,re.S):
            if token.group()=='{':
                position=token.start();break
        header=suffix[:position]
        has_contract=bool(re.search(r'(?:/\*@|//@)\s*req\b',header))
        row['native_contract_present']=has_contract
        if not has_contract:
            row['status']='OPEN_NATIVE_CONTRACT_MISSING'
        else:
            log=a.out/f'target_{number:02d}.log'
            cmd=[str(a.tool.resolve()),'-prover',a.prover,'-skip_specless_fns']
            if a.mode=='abort':cmd+=['-ignore_unwind_paths']
            cmd+=['-allow_dead_code']
            if a.assumptions=='inherited':cmd+=['-allow_assume']
            cmd+=['-extern_spec','std=alloc-intrinsics.rsspec','-verbose','1','-rustc_args',rustargs,'-focus',f'verified/vec/{file}:{line}','verified/lib.rs']
            start=time.monotonic();timed_out=False
            with open('/tmp/ch24_vf_792ed0aaf088.lock','a') as lock:
                fcntl.flock(lock,fcntl.LOCK_EX)
                with log.open('w') as stream:
                    result=subprocess.Popen(cmd,cwd=a.stage,env=env,stdout=stream,stderr=subprocess.STDOUT,start_new_session=True)
                    try:result.wait(timeout=a.timeout_seconds)
                    except subprocess.TimeoutExpired:
                        timed_out=True;os.killpg(result.pid,signal.SIGTERM)
                        try:result.wait(timeout=5)
                        except subprocess.TimeoutExpired:
                            os.killpg(result.pid,signal.SIGKILL);result.wait()
            text=log.read_text(errors='replace')
            body=f"Verifying function '{qualified}'" in text
            success=not timed_out and result.returncode==0 and re.search(r'^0 errors found',text,re.M) and body
            infrastructure=timed_out or result.returncode<0 or 'killed with signal' in text or 'No space left on device' in text or 'error while loading shared libraries' in text
            row.update(status='PASS_NATIVE_BODY_'+a.mode.upper() if success else ('BLOCKED_TOOL_RUNTIME' if infrastructure else 'FAIL'),exit_code=result.returncode,timed_out=timed_out,body_seen=body,seconds=round(time.monotonic()-start,3),log=str(log),command=cmd)
            row['diagnostics']=[entry for entry in text.splitlines() if ': error:' in entry or entry.startswith('error:') or 'killed with signal' in entry or 'No space left on device' in entry][:5]
            row['log_sha256']=hashlib.sha256(log.read_bytes()).hexdigest()
            match=re.search(r'0 errors found \((\d+) statements verified\)',text)
            row['statements']=int(match.group(1)) if match else None
        rows.append(row)
        rows.sort(key=lambda row:row['id'])
        if profile!={**snapshot(a.tool,a.stage),'mode':a.mode,'assumptions':a.assumptions,'prover':a.prover,'ocaml_runtime_parameters':env.get('OCAMLRUNPARAM'),'timeout_seconds':a.timeout_seconds}:
            raise RuntimeError('Tool, imported model, source tree, or compiler selection changed during replay')
        (a.out/'receipt.json').write_text(json.dumps({'tool':str(a.tool.resolve()),**profile,'targets':rows},indent=2)+'\n')
        print(number,row['status'],qualified,flush=True)
    columns=['id','target','status','scope','source','line','source_sha256','log']
    with (a.out/'census.csv').open('w',newline='') as stream:
        writer=csv.DictWriter(stream,columns,extrasaction='ignore');writer.writeheader();writer.writerows(rows)
    if not allowed and len(rows)!=22:raise RuntimeError('The complete census must contain exactly 22 targets')
    if any(not row['status'].startswith('PASS_NATIVE_BODY_') for row in rows):raise SystemExit(1)
if __name__=='__main__':main()
