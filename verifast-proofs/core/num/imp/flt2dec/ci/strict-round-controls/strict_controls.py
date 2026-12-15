"""Versioned private-model round-up overlay; never changes the legacy V5 suite."""

import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import sys

HERE = Path(__file__).resolve().parent
PROFILE = HERE / 'STRICT_ROUND_PROFILE_RPOSITION_V2.json'
PROFILE_SHA256 = 'aea352c871107ac819672b37b4009cd969ea61fc0fe83d77db33fdad5152e58b'
STD = 'rust/std/lib.rsspec'
TOOLS = ('verifast', 'refinement-checker', 'vf-rust-mir-exporter')
FILES = ('run_round_up_controls.py', 'controls_manifest.json', 'environment_manifest.json')
POST_FILL_JOIN = b"            tail.fill(b'0');\n            //@ array_join(d as *u8);\n            //@ open round_tail_phase(true,i+1);"
OMITTED = b'            //@ array_join(d as *u8);\n'


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def need(condition, detail):
    if not condition:
        raise ValueError(detail)


def read(path):
    return json.loads(path.read_bytes())


def profile():
    need(sha(PROFILE) == PROFILE_SHA256, 'Versioned strict profile hash differs')
    data = read(PROFILE)
    need(data['schema'] == 'ch28.private.strict-round-up-control-profile.v1' and not data['public_submission'],
         'Unexpected strict profile schema')
    return data


def control_library(proof, selected_profile):
    path = proof / 'ci/public-source-v6/v5_control_library.py'
    need(sha(path) == selected_profile['control_library_sha256'], 'Immutable control helper differs')
    spec = importlib.util.spec_from_file_location('strict_v5_control_library', path)
    lib = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(lib)
    return lib


def hashes(root):
    return {f.relative_to(root).as_posix(): sha(f) for f in root.rglob('*') if f.is_file()}


def member(root, name):
    path = Path(name)
    need(not path.is_absolute() and '..' not in path.parts, f'Invalid relative path: {name}')
    path = (root / path).resolve()
    need(path.is_relative_to(root.resolve()), f'Outside designated root: {name}')
    return path


def round_controls(proof, runtime, compiler, selected, binaries, output):
    """Strict counterpart to V6 round_controls, with a separate legacy witness.

    `binaries` is exact observed hash input from the frozen source-built gate;
    this function verifies those bytes but does not prove their provenance.
    The historical fixed 11+2 gate and positive fixtures remain untouched.
    """
    proof, runtime, compiler, output = (Path(p).resolve() for p in (proof, runtime, compiler, output))
    plan = profile()
    source = proof / 'ci/round-up-controls'
    need(os.geteuid() != 0 and re.findall(r'^\s*(\w+):', Path('/proc/net/dev').read_text(), re.M) == ['lo'],
         'Require an isolated nonroot process')
    need(not output.exists() and not any(output.is_relative_to(p) for p in (proof, runtime, compiler)),
         'Require fresh output outside all input roots')
    need(set(plan['legacy']) == set(FILES), 'Unexpected legacy profile')
    for name in FILES:
        need(sha(source / name) == plan['legacy'][name], f'Historical round-up artifact drift: {name}')
    lib = control_library(proof, plan)
    need(selected['candidate_sha256'] == plan['candidate_sha256'] and
         sha(member(proof, selected['candidate'])) == plan['candidate_sha256'], 'Wrong selected main candidate')
    old_env = read(source / 'environment_manifest.json')
    old_manifest = read(source / 'controls_manifest.json')
    need(len(old_env['runtime_files_sha256']) == 113 and len(old_env['compiler_files_sha256']) == 3395 and
         old_env['compiler_files_sha256'] == selected['toolchain_files_sha256'], 'Unexpected compiler/environment closure')
    old_models = {k: v for k, v in old_env['runtime_files_sha256'].items() if k not in {*TOOLS, 'libz3.so'}}
    expect_models = dict(old_models, **{STD: plan['runtime_std_sha256']})
    need(selected['runtime_model_files_sha256'] == expect_models and len(expect_models) == 109,
         'Strict selection differs from the profile model or an unchanged model')
    need(set(binaries) == set(TOOLS) and all(re.fullmatch(r'[0-9a-f]{64}', binaries[k]) for k in TOOLS),
         'Unexpected selected binary keys or hash')
    need(old_env['runtime_files_sha256']['libz3.so'] == selected['external_runtime_binaries_sha256']['libz3.so'],
         'Z3 pin drift')
    expected_env = copy.deepcopy(old_env)
    expected_runtime = expected_env['runtime_files_sha256']
    expected_runtime.update({STD: plan['runtime_std_sha256'], **binaries})
    need(hashes(runtime) == expected_runtime, 'Runtime identities did not match profile plus explicit tool hashes')
    original_fixtures = hashes(source / 'fixtures')
    need(len(old_manifest['cases']) == 11 and sum(c['positive'] for c in old_manifest['cases']) == 1,
         'Historical case inventory differs')
    retire = plan['retired_case']
    retired, = [c for c in old_manifest['cases'] if c['name'] == retire['name']]
    need(retired['mode'] == 'verify' and not retired['positive'] and
         retired['expected_exit_code'] == retire['legacy_expected_exit_code'], 'Historical retired case differs')
    baseline = old_manifest['positive_baseline']
    candidate_base = baseline['fixtures']['candidate']
    old_body = member(source / 'fixtures', candidate_base['path']).read_bytes()
    need(hashlib.sha256(old_body).hexdigest() == candidate_base['sha256'] and old_body.count(POST_FILL_JOIN) == 1,
         'Unexpected inherited fixture for normal-join discriminator')
    new_body = old_body.replace(POST_FILL_JOIN, POST_FILL_JOIN.replace(OMITTED, b''))
    ghost_erase = lambda b: [l for l in b.splitlines() if not l.lstrip().startswith(b'//@')]
    new_case = plan['replacement']
    need(ghost_erase(old_body) == ghost_erase(new_body) and
         hashlib.sha256(new_body).hexdigest() == new_case['exact_ghost_only_candidate_sha256'],
         'New control changes executable source or differs from reviewed ghost mutation')

    output.mkdir(parents=True, exist_ok=False)
    overlay = output / 'strict_overlay'
    shutil.copytree(source, overlay)
    env_path = overlay / 'environment_manifest.json'
    manifest_path = overlay / 'controls_manifest.json'
    runner = overlay / 'run_round_up_controls.py'
    replacement_path = overlay / 'fixtures' / new_case['name'] / 'candidate.rs'
    replacement_path.parent.mkdir()
    replacement_path.write_bytes(new_body)
    cases = copy.deepcopy(old_manifest)
    replacement = {'name': new_case['name'], 'positive': False, 'mode': 'verify',
                   'fixtures': {'candidate': {'path': f'{new_case["name"]}/candidate.rs', 'sha256': sha(replacement_path)},
                                'original': baseline['fixtures']['original']},
                   'expected_exit_code': new_case['expected_exit_code'],
                   'expected_diagnostics_all': new_case['expected_diagnostics_all']}
    cases['cases'] = [replacement if c['name'] == retire['name'] else c for c in cases['cases']]
    cases['format'] = 'ch28-strict-overlay-round-up-controls-v1'
    n = plan['positive_baseline_statements']
    cases['positive_baseline']['verify_statements'] = n
    cases['positive_baseline']['verification_diagnostic'] = f'0 errors found ({n} statements verified)'
    cases['scope'] = plan['boundary'] + ' frozen_control_audit_sha256 is inherited legacy provenance only, not a seal of this replacement control.'
    lib.write(env_path, expected_env)
    cases['environment_manifest_sha256'] = sha(env_path)
    lib.write(manifest_path, cases)
    runner.write_bytes(lib.replace_token(runner.read_bytes(), plan['legacy']['controls_manifest.json'], sha(manifest_path), 'strict overlay controls pin'))
    config = {'status':'FROZEN_STRICT_OVERLAY_PRE_EXECUTION', 'strict_profile_sha256':PROFILE_SHA256,
              'profile':plan['id'], 'binary_inputs_from_gate':binaries, 'model_file_sha256':expected_runtime[STD],
              'legacy_manifest_pins':plan['legacy'], 'legacy_fixtures':original_fixtures,
              'overlay_manifest_pins':{k:sha(overlay / k) for k in FILES},
              'legacy_negative_not_in_denominator':retired, 'scope':plan['boundary']}
    lib.write(output / 'CONFIG.json', config)

    cmd = [sys.executable, '-B', str(runner), '--runtime-root', str(runtime), '--compiler-root', str(compiler),
           '--fixtures-root', str(overlay / 'fixtures'), '--out', str(output / 'run'), '--timeout-seconds','60']
    result = lib.native_run(cmd, output, lib.environment(compiler), output / 'round_up_suite', 240)
    report_path = output / 'run/result.json'
    report = read(report_path) if report_path.is_file() else {}
    witness = output / 'retired_reachability_witness'
    witness.mkdir()
    witness_rs = witness / 'candidate.rs'
    old_negative = retired['fixtures']['candidate']
    shutil.copyfile(member(overlay / 'fixtures', old_negative['path']), witness_rs)
    need(sha(witness_rs) == old_negative['sha256'], 'Retired fixture differs from frozen bytes')
    cmd_witness = [str(runtime / 'verifast'), '-wrapping_arithmetic', '-rustc_args', lib.RUST_ARGS, '-allow_dead_code', str(witness_rs)]
    witness_result = lib.native_run(cmd_witness, witness, lib.environment(compiler), witness / 'proof', 60)
    printed = witness_result.pop('stdout') + witness_result.pop('stderr')
    t = retire['strict_witness_expected_statements']
    witness_pass = (not witness_result['timed_out'] and witness_result['exit_code'] == retire['strict_witness_expected_exit_code']
                    and f'0 errors found ({t} statements verified)' in printed and sha(witness_rs) == old_negative['sha256'])
    witness_result.update({'passed':witness_pass,'fixture':old_negative,'expected_statement_count':t,
                           'reason':retire['reason'], 'counted_in_11_plus_2':False})
    lib.write(witness / 'receipt.json', witness_result)
    pinned_after = hashes(source / 'fixtures') == original_fixtures and all(sha(source / n) == plan['legacy'][n] for n in FILES)
    pinned_after &= (hashes(runtime) == expected_runtime and profile() == plan and
                     all(sha(overlay / n) == config['overlay_manifest_pins'][n] for n in FILES) and
                     hashes(overlay / 'fixtures') == dict(original_fixtures, **{replacement['fixtures']['candidate']['path']: sha(replacement_path)}) and
                     sha(replacement_path) == new_case['exact_ghost_only_candidate_sha256'])
    results = report.get('results', [])
    positives = report.get('separate_positive_baseline_checks', [])
    passed = (result['exit_code'] == 0 and not result['timed_out'] and report.get('inputs_unchanged') is True
              and report.get('runtime_model_sha256') == plan['runtime_std_sha256'] and report.get('exporter_sha256') == binaries['vf-rust-mir-exporter']
              and report.get('status') == 'PASS_FINAL_PROFILE_ROUND_UP_CONTROLS' and report.get('matched_control_count') == 11
              and [r.get('name') for r in results] == [c['name'] for c in cases['cases']] and all(r.get('expected_outcome') for r in results)
              and len(positives) == 2 and all(r.get('expected_outcome') for r in positives) and witness_pass and pinned_after)
    receipt = {'status':'PASS_STRICT_ROUND_UP_11_PLUS_2' if passed else 'FAIL_STRICT_ROUND_UP_CONTROLS',
               'command':cmd, 'suite_exit_code':result['exit_code'], 'suite_timed_out':result['timed_out'],
               'suite_stdout_sha256':result['stdout_sha256'], 'suite_stderr_sha256':result['stderr_sha256'],
               'strict_profile_sha256':PROFILE_SHA256, 'config_sha256':sha(output/'CONFIG.json'),
               'driver_sha256':sha(Path(__file__)), 'result_sha256':sha(report_path) if report_path.is_file() else None,
               'result':report, 'preserved_legacy_fixture_and_runner_pins':pinned_after,
               'retired_reachability_witness':witness_result, 'retired_witness_receipt_sha256':sha(witness/'receipt.json'),
               'scope':plan['boundary'],'public_submission':False}
    lib.write(output/'receipt.json', receipt)
    return receipt
