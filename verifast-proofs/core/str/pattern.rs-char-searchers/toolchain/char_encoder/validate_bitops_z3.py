#!/usr/bin/env python3
from pathlib import Path
import ctypes,datetime,hashlib,json,time,os
root=Path(__file__).resolve().parent;out=root/'receipts/z3';out.mkdir(parents=True,exist_ok=True)
libpath=next(Path(p)/'libz3.so' for p in os.environ['LD_LIBRARY_PATH'].split(':') if (Path(p)/'libz3.so').exists())
lib=ctypes.CDLL(str(libpath));V=ctypes.c_void_p
for n,args,ret in [('Z3_mk_config',[],V),('Z3_mk_context',[V],V),('Z3_del_config',[V],None),('Z3_del_context',[V],None),('Z3_eval_smtlib2_string',[V,ctypes.c_char_p],ctypes.c_char_p)]:
 f=getattr(lib,n);f.argtypes=args;f.restype=ret
lib.Z3_get_full_version.restype=ctypes.c_char_p
preamble='(set-logic QF_BV)\n(declare-fun x () (_ BitVec 32))\n(declare-fun n () (_ BitVec 32))\n'
queries={
 'shift_division':('(and (bvult n #x00000020) (not (= (bvlshr x n) (bvudiv x (bvshl #x00000001 n)))))','unsat'),
 'mask6_remainder':('(not (= (bvand x #x0000003f) (bvurem x #x00000040)))','unsat'),
 'continuation_tag':('(and (bvult x #x00000040) (not (= (bvor x #x00000080) (bvadd x #x00000080))))','unsat'),
 'head2_tag':('(and (bvult x #x00000020) (not (= (bvor (bvor x #x00000080) #x000000c0) (bvadd x #x000000c0))))','unsat'),
 'head3_tag':('(and (bvult x #x00000010) (not (= (bvor (bvor x #x00000080) #x000000e0) (bvadd x #x000000e0))))','unsat'),
 'head4_tag':('(and (bvult x #x00000008) (not (= (bvor x #x000000f0) (bvadd x #x000000f0))))','unsat'),
 'head_bound_positive_control':('(and (= x #x00000007) (= (bvor x #x000000f0) (bvadd x #x000000f0)))','sat'),
 'missing_tag_bound_control':('(and (= x #x000000c0) (not (= (bvor x #x000000c0) (bvadd x #x000000c0))))','sat'),
}
results={}
for name,(q,expect) in queries.items():
 smt=preamble+'(assert '+q+')\n(check-sat)\n'+('(get-model)\n' if expect=='sat' else '')
 (out/(name+'.smt2')).write_text(smt);cfg=lib.Z3_mk_config();ctx=lib.Z3_mk_context(cfg);lib.Z3_del_config(cfg)
 start=time.monotonic();raw=lib.Z3_eval_smtlib2_string(ctx,smt.encode()).decode();dt=time.monotonic()-start;lib.Z3_del_context(ctx)
 (out/(name+'.output')).write_text(raw);answer=raw.splitlines()[0].strip();assert answer==expect,(name,answer,expect)
 results[name]={'result':answer,'seconds':dt,'input_sha256':hashlib.sha256(smt.encode()).hexdigest(),'output_sha256':hashlib.sha256(raw.encode()).hexdigest()}
record={'kind':'Independent fixed-width native Z3 corroboration, not an imported VeriFast theorem','completed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'library':str(libpath),'library_sha256':hashlib.sha256(libpath.read_bytes()).hexdigest(),'version':lib.Z3_get_full_version().decode(),'queries':results,'scope':'All32bit patterns under each predicate; shift0..31; byte-tag bounds retained. Generic unbounded laws remain explicit TCB. UTF8 theorem is native-proved separately.','native_assumptions_injected':False}
(out/'RESULT.json').write_text(json.dumps(record,indent=2)+'\n');print({k:v['result'] for k,v in results.items()})
