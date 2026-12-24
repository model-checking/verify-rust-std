#!/usr/bin/env python3
"""Run the actual verifier and preserve its exact inputs and outcome."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time
from proof_environment import environment

p = argparse.ArgumentParser()
p.add_argument('name')
p.add_argument('--focus', type=int)
p.add_argument('--verbose', action='store_true')
p.add_argument('--verbose-flag', action='append', default=[])
p.add_argument('--allow-assume', action='store_true')
p.add_argument('--ignore-unwind', action='store_true')
p.add_argument('--refinement', action='store_true')
p.add_argument('--candidate', default='.')
p.add_argument('--runtime', default='runtime')
p.add_argument('--snapshot', action='store_true')
args = p.parse_args()
root = Path(__file__).resolve().parent
candidate = (root / args.candidate).resolve()
runtime = (root / args.runtime).resolve()
base, env = environment(root)
receipt = root / 'receipts' / args.name
receipt.mkdir(parents=True, exist_ok=True)
def rust_sources(directory):
    return sorted([*(directory/'original').rglob('*.rs'), *(directory/'verified').rglob('*.rs')])
if args.snapshot:
    frozen_candidate = receipt / 'input' / 'candidate'
    frozen_runtime = receipt / 'input' / 'runtime'
    frozen_candidate.mkdir(parents=True, exist_ok=True)
    frozen_runtime.mkdir(parents=True, exist_ok=True)
    for source in rust_sources(candidate):
        target = frozen_candidate / source.relative_to(candidate)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(source, target)
    shutil.copytree(runtime / 'rust', frozen_runtime / 'rust', dirs_exist_ok=True)
    for name in ('verifast', 'refinement-checker', 'vf-rust-mir-exporter'):
        target = frozen_runtime / name
        if target.exists() or target.is_symlink():
            target.unlink()
        os.link((runtime / name).resolve(strict=True), target)
    candidate, runtime = frozen_candidate, frozen_runtime
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
rust_args = '--edition 2021 -C target-feature=-neon --target aarch64-unknown-linux-gnu -C panic=unwind'
if args.refinement:
    cmd = [str(runtime / 'refinement-checker'), '--rustc-args', rust_args, 'original/lib.rs', 'verified/lib.rs']
else:
    cmd = [str(runtime / 'verifast'), '-rustc_args', rust_args, '-skip_specless_fns', '-allow_dead_code']
    for flag in args.verbose_flag:
        cmd += ['-verbose_flag', flag]
    if args.verbose:
        cmd += ['-verbose', '1']
    if args.allow_assume:
        cmd += ['-allow_assume']
    if args.ignore_unwind:
        cmd += ['-ignore_unwind_paths']
    if args.focus:
        cmd += ['-focus', f'verified/str/pattern.rs:{args.focus}']
    cmd += ['verified/lib.rs']
files = {str(f.relative_to(candidate)): sha(f) for f in rust_sources(candidate)}
specs = {str(f.relative_to(runtime)): sha(f) for f in (runtime / 'rust').rglob('*') if f.is_file()}
record = dict(started_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
              command=cmd, cwd=str(candidate), source_sha256=files, spec_sha256=specs,
              tool_sha256=sha(Path(cmd[0])), focus=args.focus,
              executable_sha256={name:sha(runtime/name) for name in ('verifast','refinement-checker','vf-rust-mir-exporter')},
              allow_assume=args.allow_assume, ignore_unwind=args.ignore_unwind)
(receipt / 'RESULT.json').write_text(json.dumps(record, indent=2) + '\n')
start = time.monotonic()
try:
    result = subprocess.run(cmd, cwd=candidate, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=600)
    log, code = result.stdout, result.returncode
except subprocess.TimeoutExpired as e:
    log = (e.stdout or b'').decode() if isinstance(e.stdout, bytes) else (e.stdout or '')
    log += '\nTIMEOUT after 600 seconds\n'
    code = 124
(receipt / 'verify.log').write_text(log)
record.update(exit_code=code, elapsed_seconds=time.monotonic()-start,
              completed_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
              source_unchanged=all(sha(candidate / f)==s for f,s in files.items()),
              specs_unchanged=all(sha(runtime / f)==s for f,s in specs.items()),
              log_sha256=sha(receipt / 'verify.log'),
              statements=[int(x) for x in re.findall(r'0 errors found \((\d+) statements verified\)', log)])
(receipt / 'RESULT.json').write_text(json.dumps(record, indent=2) + '\n')
lines = [line for line in log.splitlines() if line.strip()]
error = next((i for i,line in enumerate(lines) if 'error:' in line), None)
print('\n'.join(lines[error:error+36] if error is not None else lines[-6:]))
print(json.dumps({k:record[k] for k in ('exit_code','elapsed_seconds','source_unchanged','statements')}, indent=2))
raise SystemExit(code)
