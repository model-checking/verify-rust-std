#!/usr/bin/env python3
"""Prepare the standalone encoder unit using a freshly built supported tool profile."""
from pathlib import Path
import argparse,shutil,subprocess,hashlib,json
ap=argparse.ArgumentParser();ap.add_argument('tool_bin_dir',type=Path);ap.add_argument('destination',type=Path);a=ap.parse_args()
source=Path(__file__).resolve().parent;bins=a.tool_bin_dir.resolve();dest=a.destination.resolve()
assert not dest.exists(),'Destination must be new'
for name in ['verifast','refinement-checker','vf-rust-mir-exporter']:assert (bins/name).is_file(),name
assert (bins/'rust/std/lib.rsspec').is_file(),'Pass the actual source/bin directory, not wrapper bin'
dest.mkdir(parents=True);runtime=dest/'runtime';runtime.mkdir()
for name in ['verifast','refinement-checker','vf-rust-mir-exporter']:shutil.copy2((bins/name).resolve(),runtime/name)
shutil.copytree(bins/'rust',runtime/'rust')
for name in ['encoder_concrete.rs','encoder_original.rs','bitops_port.rsspec','bind_encoder_source.py','run_encoder_receipts.py','validate_bitops_z3.py','ARITHMETIC_TCB.md','ARITHMETIC_PROVENANCE.json','CONCRETE_CHAR_MODEL.patch','nat.rsspec.patch','prelude.rsspec.patch']:
 shutil.copy2(source/name,dest/name)
for name in ['sources','upstream']:shutil.copytree(source/name,dest/name)
for name in ['CONCRETE_CHAR_MODEL.patch','nat.rsspec.patch','prelude.rsspec.patch']:
 subprocess.check_call(['git','apply','--check',str(dest/name)],cwd=runtime)
 subprocess.check_call(['git','apply',str(dest/name)],cwd=runtime)
shutil.copy2(source/'bitops_port.rsspec',runtime/'rust/bitops_port.rsspec')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
record={'base_bin_dir':str(bins),'executable_sha256':{name:sha(runtime/name) for name in ['verifast','refinement-checker','vf-rust-mir-exporter']},'rust_spec_sha256':{str(p.relative_to(runtime)):sha(p) for p in (runtime/'rust').rglob('*.rsspec')},'scope':'Standalone source-bound encoder proof with three explicit generic arithmetic primitive ports. Full integration replay uses the integration frozen runtime instead.'}
(dest/'PREPARED.json').write_text(json.dumps(record,indent=2)+'\n');print(dest)
