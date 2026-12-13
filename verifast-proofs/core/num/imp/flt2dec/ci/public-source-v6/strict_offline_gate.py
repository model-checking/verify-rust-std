#!/usr/bin/env python3
"""Private CH28 strict-native offline source build, full proof, and versioned controls.

Inputs are provisioned separately. This script makes no network requests and
never edits the selected checkout or frozen V5 package. It is not hosted CI.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import time
import tomllib

PROOF_REL = Path('verifast-proofs/core/num/imp/flt2dec')
RUST_ARGS = ('--edition 2024 -C target-feature=-neon --target '
             'aarch64-unknown-linux-gnu -C panic=unwind '
             '-C debug-assertions=off -C overflow-checks=off')
PIN = {
 'selection':'0b5bbe4dc7122a5d99fb1b073970b8dcb938dac7960e4bdfce3b68e99216c247',
 'baseline_selection':'2ca5702d07f16ccdb4b6a0f86b3108491a0c50de7063be3eb5e9e788ae8e1288',
 'asset_selection':'fe41f56f6db8ba96d0f42f8245519bd0ef1d6ec8658a3e0b13402388c460831d',
 'proof':'fd1ff2f1b8990c6b15e9785f43048b3f0540ff50bb6e43eb93264e6c4604fd26',
 'original':'936348ef44b08eaf0f30b05953ee299c052233035b2eccf8cb7548aa805063a9',
 'source_manifest':'f17a542309ea1e791c006b1c9b20acb74ad6880729629067a06ee73610f456cd',
 'vfdeps_manifest':'49f9310cd57eb1071955fd1dec6ed897d57c410e75d4d97e5fc851039e7daf45',
 'cargo':'c64b770e3da94247eb299385d55455c22443ba0f150b87f1417f090f7c25245b',
 'exporter_lock':'55d8bee9f71235a5b55ef560e0bd326f80bf1d2354b8e568af5ee7ca97f11e35',
 'decoder_lock':'98d79ae020574b6e88b01062455a70fd5ad2d0a6daa342a1addfda343ccafccf',
 'decoder_git_lock_lf':'f6b5617e147df3fe403c75b16a9500f8a8bbec1f0cc30d345d0c971e07c6b49e',
 'decoder_commit':'2d6606d9b59cd0c88a66729f3f076c10c0c8e0b2',
 'libz3':'1837668dc531d14b3a4fffc0b690b77929d29c41868f98a89686f5ff64da95ea',
 'controls_library':'3726298ca2fbfeebe002f9f138d43ba0635c5f4d710cf85af735b5f3985224ea',
}
TOOL_NAMES = ('verifast','refinement-checker','vf-rust-mir-exporter')

def sha(path:Path)->str:
 with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def checked(path:Path,digest:str,label:str)->None:
 if not path.is_file() or sha(path)!=digest:raise ValueError(f'{label} hash/path mismatch: {path}')
def read(path:Path)->dict:return json.loads(path.read_text(encoding='utf-8'))
def write(path:Path,value:dict)->None:path.write_text(json.dumps(value,indent=2,sort_keys=True)+'\n')
def member(root:Path,relative:str)->Path:
 rel=Path(relative)
 if not relative or rel.is_absolute() or '..' in rel.parts:raise ValueError(f'unsafe manifest path: {relative}')
 p=root/rel
 if not p.resolve().is_relative_to(root.resolve()):raise ValueError(f'manifest escape: {relative}')
 return p
def verify_map(root:Path,mapping:dict[str,str],label:str,generated:tuple[str,...]=())->dict:
 if not root.is_dir():raise ValueError(f'missing {label} root')
 actual={p.relative_to(root).as_posix() for p in root.rglob('*') if p.is_file() or p.is_symlink()}
 missing=set(mapping)-actual;extra=actual-set(mapping)
 unexpected={p for p in extra if not p.startswith(generated)} if generated else extra
 if missing or unexpected:raise ValueError(f'{label} file set: {len(missing)} missing, {len(unexpected)} extra: {sorted(missing|unexpected)[:8]}')
 for name,digest in mapping.items():checked(member(root,name),digest,label+'/'+name)
 return {'listed':len(mapping),'generated_extra':len(extra),'unexpected':len(unexpected)}
def lock_archives(exporter:Path,decoder:Path,cargo_home:Path)->dict[str,str]:
 allowed={}
 for lock in (exporter,decoder):
  for item in tomllib.loads(lock.read_text())['package']:
   if item.get('source','').startswith('registry+'):
    name=f"{item['name']}-{item['version']}.crate";digest=item['checksum']
    if name in allowed and allowed[name]!=digest:raise ValueError('conflicting lock checksums')
    allowed[name]=digest
 files=list((cargo_home/'registry/cache').rglob('*.crate'))
 if len(files)!=24 or len({p.name for p in files})!=24:raise ValueError('not exactly 24 distinct Linux crates')
 found={}
 for p in files:
  if p.is_symlink() or p.name not in allowed or sha(p)!=allowed[p.name]:raise ValueError(f'bad/unlocked crate {p}')
  found[p.name]=sha(p)
 return dict(sorted(found.items()))
def tree_map(root:Path,label:str)->dict[str,str]:
 result={}
 for p in root.rglob('*'):
  if p.is_symlink():raise ValueError(f'{label} symlink: {p}')
  if p.is_file():result[p.relative_to(root).as_posix()]=sha(p)
 return dict(sorted(result.items()))
def fresh_cargo_home(source:Path,out:Path,crates:dict[str,str],
                     exporter_lock:Path,decoder_lock:Path)->Path:
 dest=out/'cargo_home';registry=dest/'registry';registry.mkdir(parents=True)
 for name in ('cache','index'):
  src=source/'registry'/name
  if not src.is_dir():raise ValueError(f'missing Cargo {name}')
  if any(p.is_symlink() for p in src.rglob('*')):raise ValueError(f'Cargo {name} symlink')
  shutil.copytree(src,registry/name)
 if (dest/'config.toml').exists() or (registry/'src').exists() or (dest/'git').exists():
  raise ValueError('fresh Cargo home contains a preexisting source/config override')
 if lock_archives(exporter_lock,decoder_lock,dest)!=crates:
  raise ValueError('fresh Cargo archive copy differs')
 return dest
def no_default_route()->dict:
 v4=Path('/proc/net/route').read_text(errors='replace')
 v6=Path('/proc/net/ipv6_route').read_text(errors='replace')
 # An isolated Linux namespace still exposes its loopback-only IPv6 default
 # route. Reject a default route only when a non-loopback interface owns it.
 if any(len(row.split())>=2 and row.split()[1]=='00000000' and row.split()[0]!='Iface'
        and row.split()[0]!='lo' for row in v4.splitlines()) or any(
        row.split()[:2]==['0'*32,'00'] and row.split()[-1]!='lo'
        for row in v6.splitlines()):
  raise ValueError('offline gate requires network isolation')
 return {'ipv4_route_sha256':hashlib.sha256(v4.encode()).hexdigest(),
         'ipv6_route_sha256':hashlib.sha256(v6.encode()).hexdigest()}
def logged(out:Path,name:str,cmd:list[str],env:dict,seconds:int)->dict:
 start=time.monotonic();stdout=out/(name+'.stdout');stderr=out/(name+'.stderr')
 with stdout.open('wb') as so,stderr.open('wb') as se:
  r=subprocess.run(['timeout','--signal=TERM','--kill-after=5s',str(seconds),*cmd],
                   cwd=out,env=env,stdout=so,stderr=se,check=False)
 row={'command':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-start,
      'stdout_sha256':sha(stdout),'stderr_sha256':sha(stderr)}
 if r.returncode:raise RuntimeError(f'{name} exit {r.returncode}; see {stderr}')
 return row
STRICT_CONTROLS = {'STRICT_ROUND_PROFILE_RPOSITION_V2.json': 'aea352c871107ac819672b37b4009cd969ea61fc0fe83d77db33fdad5152e58b', 'strict_controls.py': '608bc5ac6f8396bc58a52f6fe353989152f9a2f37efd484ac5f8deedcaac5e86'}

def isolated_network():
 interfaces=sorted(row.split(':',1)[0].strip()
                   for row in Path('/proc/net/dev').read_text().splitlines()[2:])
 if interfaces!=['lo']:raise ValueError(f'proof namespace must have loopback only: {interfaces}')
 return {'interfaces':interfaces, **no_default_route()}

def strict_control_module(proof):
 root=proof/'ci/strict-round-controls'
 verify_map(root,STRICT_CONTROLS,'strict round-control overlay')
 p=root/'strict_controls.py'
 spec=importlib.util.spec_from_file_location('ch28_strict_round_controls',p)
 if spec is None or spec.loader is None:raise ValueError('cannot import strict controls')
 m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m

def controls_module():
 p=Path(__file__).with_name('v5_control_library.py');checked(p,PIN['controls_library'],'frozen controls')
 spec=importlib.util.spec_from_file_location('ch28_v5_frozen_execution_controls',p)
 if spec is None or spec.loader is None:raise ValueError('cannot import controls')
 m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m

def archive_decoder(source_root:Path,out:Path)->Path:
 head=subprocess.check_output(['git','-C',str(source_root),'rev-parse','HEAD'],text=True).strip()
 if head!=PIN['decoder_commit']:raise ValueError(f'decoder commit drift: {head}')
 archive=out/'decoder_source.tar'
 with archive.open('wb') as stream:
  subprocess.run(['git','-C',str(source_root),'archive','--format=tar','HEAD'],stdout=stream,check=True)
 dest=out/'decoder_source';dest.mkdir()
 with tarfile.open(archive,'r:') as tar:tar.extractall(dest,filter='data')
 # The selected lock is byte-identical in TOML meaning but CRLF on disk.
 # Gate the public Git LF bytes, then perform only this explicit byte transform.
 lock=dest/'Cargo.lock';checked(lock,PIN['decoder_git_lock_lf'],'public decoder Git lock')
 original=lock.read_bytes()
 if b'\r' in original:raise ValueError('unexpected public decoder lock line endings')
 lock.write_bytes(original.replace(b'\n',b'\r\n'))
 checked(lock,PIN['decoder_lock'],'selected decoder CRLF lock')
 return dest

def main()->None:
 ap=argparse.ArgumentParser(description=__doc__)
 for name in ('checkout-root','source-root','decoder-source-root','compiler-root',
              'vfdeps-root','cargo-home','cargo-executable','out'):
  ap.add_argument('--'+name,type=Path,required=True)
 a=ap.parse_args()
 repo,source_in,decoder_in,compiler,vfdeps,cargo_home,cargo,out=(
  getattr(a,name).resolve() for name in ('checkout_root','source_root','decoder_source_root',
  'compiler_root','vfdeps_root','cargo_home','cargo_executable','out'))
 proof=repo/PROOF_REL
 if os.name!='posix' or os.geteuid()==0:raise ValueError('Linux nonroot runner required')
 routes=isolated_network()
 if out.exists() or any(out==p or out.is_relative_to(p) for p in
                        (repo,source_in,decoder_in,compiler,vfdeps,cargo_home)):
  raise ValueError('fresh output required outside input trees')
 checked(proof/'strict-native-selection.json',PIN['selection'],'proof selection')
 checked(proof/'selection.json',PIN['asset_selection'],'asset selection')
 checked(proof/'promoted-selection.json',PIN['baseline_selection'],'frozen acquisition selection')
 selected=read(proof/'strict-native-selection.json')
 checked(proof/selected['candidate'],PIN['proof'],'selected proof')
 checked(proof/selected['original'],PIN['original'],'selected original')
 if selected['expected_target_count']!=12 or selected['expected_verified_statements']!=5857:
  raise ValueError('target/statement selection drift')
 for item in selected['native_sources']:
  checked(repo/item['path'],item['sha256'],'native source')
  checked(proof/item['snapshot'],item['sha256'],'native source snapshot')
 source_manifest=proof/'tool-source-v5/manifests/FINAL_SOURCE_MANIFEST_V4.json'
 vfdeps_manifest=proof/'tool-source-v5/manifests/dependencies/VFDEPS_FILE_MANIFEST.json'
 checked(source_manifest,PIN['source_manifest'],'source manifest')
 checked(vfdeps_manifest,PIN['vfdeps_manifest'],'VFDeps manifest')
 source_map=read(source_manifest);vfdeps_map=read(vfdeps_manifest)
 models=selected['runtime_model_files_sha256'];compiler_map=selected['toolchain_files_sha256']
 if (len(source_map),len(vfdeps_map),len(models),len(compiler_map))!=(3752,5619,109,3395):
  raise ValueError('source/VFDeps/model/compiler denominator drift')
 inventories={
  'source':verify_map(source_in,source_map,'source',('bin/','src/_build/')),
  'VFDeps':verify_map(vfdeps,vfdeps_map,'VFDeps'),
  'models':verify_map(proof/selected['runtime_models'],models,'models'),
  'compiler':verify_map(compiler,compiler_map,'compiler')}
 checked(vfdeps/'lib/libz3.so',PIN['libz3'],'official VFDeps Z3')
 checked(compiler/'vfdeps-adf88dc/lib/libz3.so',PIN['libz3'],'compiler Z3')
 checked(cargo,PIN['cargo'],'official Cargo')
 exporter_lock=source_in/'src/rust_frontend/vf_mir_exporter/Cargo.lock'
 decoder_lock=decoder_in/'Cargo.lock'
 checked(exporter_lock,PIN['exporter_lock'],'exporter lock')
 checked(decoder_lock,PIN['decoder_lock'],'decoder lock')
 crates=lock_archives(exporter_lock,decoder_lock,cargo_home)
 controls=controls_module()
 strict=strict_control_module(proof)
 out.mkdir(parents=True)
 write(out/'preflight.json',{'schema':'ch28.v6.private-portable-preflight.v1','status':'PASS',
                            'routes':routes,'inventories':inventories,'crate_archive_sha256':crates,
                            'selection_sha256':PIN['selection'],
                            'controls_library_sha256':PIN['controls_library']})
 source=out/'source'
 for name,digest in source_map.items():
  dst=member(source,name);dst.parent.mkdir(parents=True,exist_ok=True)
  shutil.copy2(member(source_in,name),dst);checked(dst,digest,'copied source')
 verify_map(source,source_map,'fresh source')
 decoder=archive_decoder(decoder_in,out)
 decoder_files=tree_map(decoder,'decoder source')
 fresh_cargo=fresh_cargo_home(cargo_home,out,crates,
  source/'src/rust_frontend/vf_mir_exporter/Cargo.lock',decoder/'Cargo.lock')
 rustc=compiler/'rustup/toolchains/nightly-2026-09-25-x86_64-unknown-linux-gnu/bin/rustc'
 if not rustc.is_file():raise ValueError('selected rustc missing')
 toolchain=rustc.parent.parent
 env=os.environ.copy()
 for key in ('RUSTFLAGS','CARGO_ENCODED_RUSTFLAGS','RUSTC_WRAPPER',
             'RUSTC_WORKSPACE_WRAPPER','CAMLRUNPARAM','CAML_LD_LIBRARY_PATH'):
  env.pop(key,None)
 env.update({'RUSTUP_TOOLCHAIN':'nightly-2026-09-25','RUSTUP_AUTO_INSTALL':'0',
             'RUSTUP_HOME':str(compiler/'rustup'),'CARGO_HOME':str(fresh_cargo),
             'CARGO_NET_OFFLINE':'true','RUSTC':str(rustc),
             'CARGO_PROFILE_DEV_DEBUG':'0','CARGO_INCREMENTAL':'0',
             'CAPNP_BIN':str(vfdeps/'bin'),'CAPNP_INCLUDE':str(vfdeps/'include'),
             'CAPNP_INC_DIR':str(vfdeps/'include'),'CAPNP_LIBS':str(vfdeps/'lib'),
             'LD_LIBRARY_PATH':f"{vfdeps/'lib'}:{toolchain/'lib'}",
             'PATH':f"{vfdeps/'bin'}:{compiler/'cargo/bin'}:{env.get('PATH','')}"})
 env['CARGO_TARGET_DIR']=str(out/'exporter_target')
 exporter_run=logged(out,'build_exporter',[str(cargo),'build','--offline','--locked',
  '--manifest-path',str(source/'src/rust_frontend/vf_mir_exporter/Cargo.toml')],env,600)
 exporter=out/'exporter_target/debug/vf_mir_exporter'
 if not exporter.is_file():raise ValueError('missing built exporter')
 env['CARGO_TARGET_DIR']=str(out/'decoder_target')
 decoder_run=logged(out,'build_decoder',[str(cargo),'build','--offline','--locked',
  '--manifest-path',str(decoder/'Cargo.toml')],env,600)
 decoder_binary=out/'decoder_target/debug/capnpc-ocaml-decoder'
 if not decoder_binary.is_file():raise ValueError('missing built decoder')
 if lock_archives(source/'src/rust_frontend/vf_mir_exporter/Cargo.lock',
                 decoder/'Cargo.lock',fresh_cargo)!=crates:raise ValueError('Cargo archive drift')
 if tree_map(decoder,'post-build decoder')!=decoder_files:raise ValueError('decoder source drift')
 ocaml=vfdeps/'lib/ocaml';findlib=out/'findlib.conf'
 findlib.write_text(f"destdir={json.dumps(str(ocaml))}\npath={json.dumps(str(ocaml))}\n"
  'ocamlc="ocamlc.opt"\nocamlopt="ocamlopt.opt"\n'
  'ocamldep="ocamldep.opt"\nocamldoc="ocamldoc.opt"\n',encoding='utf-8')
 env.update({'OCAMLFIND_CONF':str(findlib),'OCAMLLIB':str(ocaml),'OCAMLPATH':str(ocaml),
             'WITHOUT_LABLGTK':'yes','DUNE_CACHE':'disabled',
             'PATH':f"{decoder_binary.parent}:{vfdeps/'bin'}:{compiler/'cargo/bin'}:{os.environ.get('PATH','')}"})
 ocaml_run=logged(out,'build_ocaml',['make','-C',str(source/'src'),
              '../bin/verifast','../bin/refinement-checker'],env,900)
 verifier=source/'bin/verifast';checker=source/'bin/refinement-checker'
 if not verifier.is_file() or not checker.is_file():raise ValueError('missing built OCaml tools')
 verify_map(source,source_map,'post-build source',('bin/','src/_build/'))
 runtime=out/'runtime'
 for name,digest in models.items():
  dst=member(runtime,name);dst.parent.mkdir(parents=True,exist_ok=True)
  shutil.copy2(member(proof/selected['runtime_models'],name),dst);checked(dst,digest,'copied model')
 binary_sources={'verifast':verifier,'refinement-checker':checker,
                 'vf-rust-mir-exporter':exporter,'libz3.so':vfdeps/'lib/libz3.so'}
 binary_sha={}
 for name,path in binary_sources.items():
  dst=runtime/name;shutil.copy2(path,dst)
  if name!='libz3.so':dst.chmod(0o755)
  binary_sha[name]=sha(dst)
 if binary_sha['libz3.so']!=PIN['libz3']:raise ValueError('runtime Z3 drift')
 verify_map(runtime,{**models,**binary_sha},'runtime')
 proof_env=controls.environment(compiler)
 verification=logged(out,'verification',[str(runtime/'verifast'),'-wrapping_arithmetic',
  '-rustc_args',RUST_ARGS,'-allow_dead_code',str(proof/selected['candidate'])],proof_env,300)
 comparison=logged(out,'comparison',[str(runtime/'refinement-checker'),'--rustc-args',
  RUST_ARGS,str(proof/selected['original']),str(proof/selected['candidate'])],proof_env,300)
 m=re.search(r'0 errors found \((\d+) statements verified\)',
             (out/'verification.stdout').read_text(errors='replace'))
 if not m or int(m.group(1))!=5857 or \
  'No refinement errors found' not in (out/'comparison.stdout').read_text(errors='replace'):
  raise ValueError('proof/comparator result mismatch')
 source_controls=controls.source_controls(proof,runtime,proof_env,out/'source_controls')
 rounds=strict.round_controls(proof,runtime,compiler,selected,
  {name:binary_sha[name] for name in TOOL_NAMES},out/'round_controls')
 if source_controls['status']!='PASS_SOURCE_6_POS_7_NEG' or rounds['status']!='PASS_STRICT_ROUND_UP_11_PLUS_2':
  raise ValueError('control suite result mismatch')
 verify_map(source_in,source_map,'post-input source',('bin/','src/_build/'))
 verify_map(vfdeps,vfdeps_map,'post-VFDeps');verify_map(compiler,compiler_map,'post-compiler')
 verify_map(proof/selected['runtime_models'],models,'post-models')
 verify_map(runtime,{**models,**binary_sha},'post-runtime')
 verify_map(proof/'ci/strict-round-controls',STRICT_CONTROLS,'post strict controls')
 if isolated_network()!=routes:raise ValueError('post-run network identity drift')
 if lock_archives(source/'src/rust_frontend/vf_mir_exporter/Cargo.lock',
                 decoder/'Cargo.lock',fresh_cargo)!=crates:raise ValueError('post-Cargo archive drift')
 if tree_map(decoder,'post-gate decoder')!=decoder_files:raise ValueError('post-gate decoder drift')
 checked(proof/'strict-native-selection.json',PIN['selection'],'post-selection')
 checked(proof/selected['candidate'],PIN['proof'],'post-proof')
 checked(proof/selected['original'],PIN['original'],'post-original')
 receipt={'schema':'ch28.strict-native.source-built-gate.v1',
          'status':'PASS_STRICT_5857_COMPARATOR_SOURCE13_ROUND11_PLUS2','public_submission':False,
          'script_sha256':sha(Path(__file__)),'preflight_sha256':sha(out/'preflight.json'),
          'build_runs':{'exporter':exporter_run,'decoder':decoder_run,'ocaml':ocaml_run},
          'proof_run':verification,'comparison_run':comparison,
          'source_controls_receipt_sha256':sha(out/'source_controls/receipt.json'),
          'round_controls_receipt_sha256':sha(out/'round_controls/receipt.json'),
          'tool_binary_sha256':binary_sha,'crate_archive_sha256':crates,
          'decoder_source_files':len(decoder_files),
          'decoder_source_map_sha256':hashlib.sha256(json.dumps(decoder_files,sort_keys=True).encode()).hexdigest(),
          'fresh_cargo_home':str(fresh_cargo),
          'selected_selection_sha256':PIN['selection'],
          'verified_statements':5857,'strict_control_input_sha256':STRICT_CONTROLS,
          'frozen_acquisition_selection_sha256':PIN['baseline_selection'],
          'claim_boundary':'Private parameterized offline source-build gate; public acquisition, accepted-tool eligibility, hosted CI and tool soundness remain separate.'}
 write(out/'RECEIPT.json',receipt)
 print(json.dumps({'status':receipt['status'],'tool_binary_sha256':binary_sha},indent=2))

if __name__=='__main__':main()
