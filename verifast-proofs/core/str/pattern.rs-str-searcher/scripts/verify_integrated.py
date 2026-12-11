#!/usr/bin/env python3
"""Run the frozen strict StrSearcher proof from this repository checkout."""
from pathlib import Path
import argparse
import datetime
import hashlib
import json
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ('verifast', 'refinement-checker', 'vf-rust-mir-exporter')

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def check_inputs():
    manifest = json.loads((ROOT / 'INTEGRATION_MANIFEST.json').read_text())
    for name, expected in manifest['files'].items():
        path = ROOT / name
        if not path.resolve().is_relative_to(ROOT) or sha(path) != expected:
            raise ValueError('Integrated input differs: ' + name)
    profile = json.loads((ROOT / 'STRICT_STATUS.json').read_text())
    for name, expected in profile['sources'].items():
        if sha(ROOT / name) != expected:
            raise ValueError('Strict source differs: ' + name)
    target = ROOT.parents[3] / 'library/core/src/str/pattern.rs'
    if sha(target) != manifest['target_pattern_sha256']:
        raise ValueError('Repository target changed; review and port before verification')
    source = (ROOT / 'original/str/pattern.rs').read_text()
    if source.count('iter.as_str().len()') != 4 or source.count(' s.as_str().len()') != 4:
        raise ValueError('Declared accessor normalization changed')
    source = source.replace('iter.as_str().len()', 'iter.iter.len()').replace(
        ' s.as_str().len()', ' s.iter.iter.len()')
    if source.encode() != target.read_bytes():
        raise ValueError('Original source is not the normalized repository target')
    return profile

def run_logged(command, destination):
    with destination.open('w') as stream:
        result = subprocess.run(command, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT)
    print(destination.read_text(), flush=True)
    if result.returncode:
        raise subprocess.CalledProcessError(result.returncode, command)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tool-build', type=Path)
    parser.add_argument('--out', type=Path)
    parser.add_argument('--check-inputs-only', action='store_true')
    args = parser.parse_args()
    profile = check_inputs()
    if args.check_inputs_only:
        print(json.dumps({'status': 'PASS', 'scope': 'input integrity and target correspondence only',
                          'fresh_native_verification': False}))
        return 0
    if args.tool_build is None or args.out is None:
        parser.error('--tool-build and --out are required for a proof run')
    build = args.tool_build.resolve()
    out = args.out.resolve()
    if out.is_relative_to(ROOT) or out.is_relative_to(build):
        parser.error('Output must be outside the proof checkout and tool build')
    out.mkdir(parents=True, exist_ok=False)
    summary = {'status': 'RUNNING', 'started_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
               'input_manifest_sha256': sha(ROOT / 'INTEGRATION_MANIFEST.json'),
               'local_verification': 'RUNNING', 'tool_approval': 'PENDING',
               'repository_ci': 'NOT_RUN_BY_THIS_LOCAL_RUNNER',
               'committee_acceptance': 'NOT_OBTAINED', 'payment': 'NOT_AWARDED'}
    def save():
        (out / 'SUMMARY.json').write_text(json.dumps(summary, indent=2) + '\n')
    save()
    try:
        runtime = out / 'runtime'
        shutil.copytree(build / 'source/bin', runtime)
        base = json.loads((ROOT / 'BASE_RUNTIME_PROFILE.json').read_text())
        for name, expected in base['specs'].items():
            if sha(runtime / name) != expected:
                raise ValueError('Base runtime specification differs: ' + name)
        shutil.copy2(ROOT / 'trusted_specs/strict_search/lib.rsspec', runtime / 'rust/std/lib.rsspec')
        tools = {}
        for line in (build / 'built-binaries.sha256').read_text().splitlines():
            value, name = line.split()
            if name in tools:
                raise ValueError('Duplicate executable identity: ' + name)
            tools[name] = value
        if set(tools) != set(TOOLS):
            raise ValueError('Build must identify exactly the three required executables')
        tool_manifest = out / 'REBUILT_TOOL_HASHES.json'
        tool_manifest.write_text(json.dumps({'profile_id': 'source-pinned-strsearcher-rebuild-v1',
                                             'tools': tools}, indent=2) + '\n')
        preflight = [sys.executable, str(ROOT / 'scripts/check_strict_profile.py'),
                     '--packet', str(ROOT), '--candidate', str(ROOT), '--runtime', str(runtime),
                     '--expected-tools', str(tool_manifest), '--tool-build', str(build)]
        run_logged(preflight + ['--out', str(out / 'PREFLIGHT.json')], out / 'preflight.log')
        replay = [sys.executable, str(ROOT / 'scripts/replay.py'), '--candidate', str(ROOT),
                  '--runtime', str(runtime), '--deps', str(build), '--out', str(out / 'proof_check'),
                  '--reject-assumptions', '--check-unwind', '--panic', 'unwind', '--refine']
        summary['proof_command'] = replay
        save()
        run_logged(replay, out / 'replay.log')
        run_logged(preflight + ['--receipt', str(out / 'proof_check/RESULT.json'),
                    '--out', str(out / 'POSTFLIGHT.json')], out / 'postflight.log')
        check_inputs()
        summary.update(status='PASS', local_verification='PASS', verified_statements=profile['verified_statements'],
                       source_refinement='PASS', proof_receipt_sha256=sha(out / 'proof_check/RESULT.json'))
    except Exception as error:
        summary.update(status='FAIL', local_verification='FAIL', error=type(error).__name__ + ': ' + str(error))
    summary['completed_utc'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    save()
    print(json.dumps(summary, indent=2))
    return summary['status'] != 'PASS'

if __name__ == '__main__':
    raise SystemExit(main())
