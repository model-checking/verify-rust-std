#!/usr/bin/env python3
"""Bind a strict replay to frozen inputs and a declared tool profile; no prover execution.

Default tools are the archived executables. --expected-tools plus --tool-build
allows a separately declared source-pinned rebuild; this is never described as
historical binary identity, tool soundness, committee approval or a fresh proof.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import shlex
import subprocess
import sys

TOOLS = ('verifast', 'refinement-checker', 'vf-rust-mir-exporter')
RUST_ARGS = ['--edition', '2021', '-C', 'target-feature=-neon', '--target',
             'aarch64-unknown-linux-gnu', '-C', 'panic=unwind']

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def inspect(packet, runtime=None, receipt=None, expected_tools=None, tool_build=None, candidate=None, spec_overlay=None):
    packet = Path(packet).resolve()
    candidate = Path(candidate).resolve() if candidate else packet / 'strict_candidate'
    spec_overlay = Path(spec_overlay).resolve() if spec_overlay else packet / 'trusted_specs/strict_search/lib.rsspec'
    status = json.loads((packet / 'STRICT_STATUS.json').read_text())
    provenance = json.loads((packet / 'tooling/PROVENANCE.json').read_text())
    checks = {}
    def check(name, value):
        checks[name] = bool(value)
    expected = status['executed_tool_binary_hashes']
    profile = 'exact_archived_executable_profile'
    manifest_hash = None
    if expected_tools:
        manifest = json.loads(Path(expected_tools).read_text())
        manifest_hash = sha(expected_tools)
        expected = manifest.get('tools', manifest)
        profile = 'separately_declared_source_pinned_rebuild'
        check('alternate_requires_tool_build', tool_build is not None)
    check('tool_hash_manifest_has_exact_tools', set(expected) == set(TOOLS) and
          all(isinstance(h, str) and re.fullmatch('[0-9a-f]{64}', h) for h in expected.values()))
    check('frozen_status_is_strict', status['status'] == 'NATIVE_UNWIND_PROFILE_PASS')
    check('frozen_source_hashes', all(sha(candidate / n) == h
          for n, h in status['sources'].items()))
    check('frozen_strict_spec_overlay', sha(spec_overlay) == status['specs']['rust/std/lib.rsspec'])
    if tool_build:
        build = Path(tool_build).resolve()
        source = build / 'source'
        def git(*args):
            return subprocess.check_output(['git', '-C', str(source), *args], text=True).strip()
        check('tool_source_head', git('rev-parse', 'HEAD') == provenance['base_release']['commit'])
        # Same stage-tree operation as the native build script; it may add a Git tree
        # object, but does not edit the index, sources, binaries, or frozen packet.
        check('tool_source_index_tree', git('write-tree') == provenance['final_tree'])
        check('tool_source_worktree_clean', subprocess.run(
              ['git', '-C', str(source), 'diff', '--quiet'], check=False).returncode == 0)
        check('tool_build_finished_marker', (build / 'finished').read_text().strip() ==
              provenance['entrypoint']['finished_marker'])
        check('declared_tools_match_build_outputs', all(sha(source / 'bin' / n) == expected[n] for n in TOOLS))
        source_hashes = [line.split(maxsplit=1) for line in
                         (packet / 'tooling/expected-source.sha256').read_text().splitlines() if line.strip()]
        check('tool_critical_sources', all(sha(source / n) == h for h, n in source_hashes))
    if runtime:
        runtime = Path(runtime).resolve()
        check('runtime_tool_identities', all(sha(runtime / n) == expected[n] for n in TOOLS))
        observed_specs = {str(q.relative_to(runtime)): sha(q) for q in (runtime / 'rust').rglob('*') if q.is_file()}
        check('runtime_exact_spec_inventory', observed_specs == status['specs'])
    if receipt:
        receipt = Path(receipt).resolve()
        data = json.loads(receipt.read_text())
        check('receipt_sources', data.get('sources') == status['sources'])
        check('receipt_specs', data.get('specs') == status['specs'])
        check('receipt_tools', data.get('tools') == expected)
        check('whole_source', data.get('focus') is None)
        check('unwind_profile', data.get('panic_profile') == 'unwind' and data.get('unwind_paths_checked') is True)
        check('no_local_admissions', data.get('local_assumptions_allowed') is False and
              data.get('local_assume_false') == 0 and data.get('local_assumed_body') == 0)
        check('inputs_remained_unchanged', all(data.get(k) is True for k in
              ('inputs_unchanged', 'specs_unchanged', 'tools_unchanged')))
        steps = data.get('results', [])
        check('exact_two_steps', [s.get('name') for s in steps] == ['verify', 'refinement'])
        for step in steps:
            name = step.get('name')
            if name not in ('verify', 'refinement'):
                continue
            cmd = step.get('command', [])
            wanted = (['-rustc_args', shlex.join(RUST_ARGS), '-skip_specless_fns', '-allow_dead_code', 'verified/lib.rs']
                      if name == 'verify' else ['--rustc-args', shlex.join(RUST_ARGS), 'original/lib.rs', 'verified/lib.rs'])
            # rustc argument quoting may differ; compare the parsed nested argument.
            args_ok = len(cmd) == len(wanted) + 1 and cmd[1] == wanted[0] and \
                      shlex.split(cmd[2]) == RUST_ARGS and cmd[3:] == wanted[2:]
            check(name + '_exact_command_profile', args_ok and Path(cmd[0]).name ==
                  ('verifast' if name == 'verify' else 'refinement-checker'))
            log = receipt.parent / (name + '.log')
            check(name + '_log_hash', log.is_file() and sha(log) == step.get('log_sha256'))
            text = log.read_text(errors='replace') if log.is_file() else ''
            check(name + '_success', step.get('exit_code') == 0 and not step.get('timeout', False))
            check(name + '_no_recorded_target_skip', step.get('native_skipped_lines') == [])
            if name == 'verify':
                counts = [int(x) for x in re.findall(r'0 errors found \((\d+) statements verified\)', text)]
                check('verified_count_matches_log_and_profile', counts == [status['verified_statements']] == step.get('statements'))
            else:
                check('refinement_success_matches_log', step.get('refinement_pass') is True and
                      'No refinement errors found' in text)
        check('aggregate_success', data.get('aggregate_exit_code') == 0)
    check('runtime_or_receipt_supplied', runtime is not None or receipt is not None)
    return {'status': 'PASS' if all(checks.values()) else 'FAIL', 'checks': checks,
            'tool_profile': profile, 'expected_tools': expected,
            'expected_tool_manifest_sha256': manifest_hash,
            'strict_status_sha256': sha(packet / 'STRICT_STATUS.json'),
            'checker_scope': 'Input/profile/receipt binding only; no native proof was run by this checker.',
            'source_to_binary_compilation_correctness_proved': False,
            'tool_soundness_proved': False, 'committee_accepted': False}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packet', type=Path, required=True)
    parser.add_argument('--candidate', type=Path, help='Directory containing original/ and verified/; default packet/strict_candidate')
    parser.add_argument('--spec-overlay', type=Path, help='Strict std specification; default packet/trusted_specs/strict_search/lib.rsspec')
    parser.add_argument('--runtime', type=Path)
    parser.add_argument('--receipt', type=Path)
    parser.add_argument('--expected-tools', type=Path)
    parser.add_argument('--tool-build', type=Path)
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    try:
        result = inspect(args.packet, args.runtime, args.receipt, args.expected_tools, args.tool_build, args.candidate, args.spec_overlay)
    except (OSError, ValueError, KeyError, IndexError, TypeError, subprocess.SubprocessError) as error:
        result = {'status': 'FAIL', 'error': type(error).__name__ + ': ' + str(error),
                  'checker_scope': 'Input/profile/receipt binding only; no proof execution.'}
    encoded = json.dumps(result, indent=2) + '\n'
    if args.out:
        args.out.write_text(encoded)
    sys.stdout.write(encoded)
    return result['status'] != 'PASS'

if __name__ == '__main__':
    raise SystemExit(main())
