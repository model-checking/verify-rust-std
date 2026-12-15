"""Optional #850 verifier oracle; changes one imported ghost postcondition only."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

REL = Path('verifast-proofs/core/num/imp/flt2dec')
HEAD = '2f509e84cdfe180faf8e611ec154fe1a1f1a95fd'
PINS = {
    'strict-native-selection.json': '0b5bbe4dc7122a5d99fb1b073970b8dcb938dac7960e4bdfce3b68e99216c247',
    'verified/lib.rs': 'fd1ff2f1b8990c6b15e9785f43048b3f0540ff50bb6e43eb93264e6c4604fd26',
    'original/lib.rs': '936348ef44b08eaf0f30b05953ee299c052233035b2eccf8cb7548aa805063a9',
    'runtime-models/rust/std/lib.rsspec': '513a717f0286d6673165e65783471c2e0ee5f52740d471c0923ee324e8a35b5b',
    'ci/public-source-v6/strict_offline_gate.py': '33e5a61dd098450cddd05bc025fb410abb2d96b8688c697deb13e6cd679af7d0',
}
MODEL = 'rust/std/lib.rsspec'
STRENGTHENING = b' &*& ssize <= 20 &*& result == forall(take(ssize,sdigits), (eq)(0))'
RUST_ARGS = ('--edition 2024 -C target-feature=-neon --target aarch64-unknown-linux-gnu '
             '-C panic=unwind -C debug-assertions=off -C overflow-checks=off')
GATE = 'PASS_STRICT_5857_COMPARATOR_SOURCE13_ROUND11_PLUS2'
TOOLS = {'verifast', 'refinement-checker', 'vf-rust-mir-exporter', 'libz3.so'}
NIGHTLY = 'nightly-2026-09-25'


def must(ok, why):
    if not ok:
        raise ValueError(why)


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def bytes_sha(b):
    return hashlib.sha256(b).hexdigest()


def checked_repo(repo):
    proof = repo.resolve() / REL
    for path, digest in PINS.items():
        must(sha(proof / path) == digest, f'unexpected #850 byte identity: {path}')
    source = (proof / 'verified/lib.rs').read_bytes().splitlines()
    must(source[5274].strip() == b'let zero=mant.is_zero();' and
         b'assert checked_zero_size <= 20;' in source[5275] and
         b'assert zero == forall(take(checked_zero_size,checked_zero_digits), (eq)(0));' in source[5275],
         'expected live Dragon caller proof use missing')
    model = (proof / 'runtime-models' / MODEL).read_bytes()
    lines = model.splitlines(keepends=True)
    hits = [i for i, line in enumerate(lines) if line.startswith(b"fn is_zero<'a>(self: &'a Big64x20)")]
    must(len(hits) == 1, 'unique Big64x20 model declaration expected')
    i, = hits
    must(lines[i+2].startswith(b'//@ ens ') and lines[i+2].count(STRENGTHENING) == 1 and
         lines[i+3].startswith(b'//@ on_unwind_ens '), 'unexpected normal/unwind shape')
    lines[i+2] = lines[i+2].replace(STRENGTHENING, b'')
    weakened = b''.join(lines)
    must([j for j, (a, b) in enumerate(zip(model.splitlines(), weakened.splitlines(), strict=True)) if a != b] == [i+2],
         'the oracle may edit only the exact normal model line')
    return proof, json.loads((proof/'strict-native-selection.json').read_text(encoding='utf-8')), weakened


def offline_nonroot():
    must(os.name == 'posix' and os.geteuid() != 0, 'use a non-root Linux process')
    nets = {row.split(':', 1)[0].strip() for row in Path('/proc/net/dev').read_text().splitlines()[2:]}
    must(nets == {'lo'}, 'use a loopback-only network namespace')


def verify_hash_map(root, mapping):
    must(set(mapping) == {str(p.relative_to(root)) for p in root.rglob('*') if p.is_file()},
         'runtime file inventory mismatch')
    for rel, digest in mapping.items():
        p = root / rel
        must(p.is_file() and not p.is_symlink() and sha(p) == digest, f'runtime identity mismatch: {rel}')


def env_for(compiler):
    tool = compiler/'rustup/toolchains'/f'{NIGHTLY}-x86_64-unknown-linux-gnu'
    return {
        'HOME': os.environ['HOME'], 'PATH': f'{compiler}/cargo/bin:/usr/bin:/bin',
        'RUSTUP_TOOLCHAIN': NIGHTLY, 'RUSTUP_AUTO_INSTALL': '0', 'CARGO_NET_OFFLINE': 'true',
        'CARGO_HOME': str(compiler/'cargo'), 'RUSTUP_HOME': str(compiler/'rustup'),
        'LD_LIBRARY_PATH': f'{compiler}/vfdeps-adf88dc/lib:{tool}/lib',
        'OCAMLRUNPARAM': 'o=50,v=0x400', 'LC_ALL': 'C',
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo', type=Path, required=True, help='checkout of #850 exact head')
    p.add_argument('--compiler-root', type=Path, required=True, help='selected_compiler from public acquisition')
    p.add_argument('--runtime', type=Path, required=True, help='runtime built by exact #850 offline gate')
    p.add_argument('--gate-receipt', type=Path, required=True, help='RECEIPT.json observed in that local exact gate run')
    p.add_argument('--case', choices=('both','selected','weakened'), default='both',
                   help='run both baselines by default; single-case results are labeled separately')
    a = p.parse_args()
    offline_nonroot()
    proof, selection, weakened = checked_repo(a.repo)
    receipt = json.loads(a.gate_receipt.read_text(encoding='utf-8'))
    must(receipt['status'] == GATE and receipt['verified_statements'] == 5857 and
         receipt['script_sha256'] == PINS['ci/public-source-v6/strict_offline_gate.py'] and
         receipt['selected_selection_sha256'] == PINS['strict-native-selection.json'], 'not the exact #850 gate receipt')
    binaries = receipt['tool_binary_sha256']
    must(set(binaries) == TOOLS and binaries['libz3.so'] == selection['external_runtime_binaries_sha256']['libz3.so'],
         'unexpected built tool inventory / solver')
    expected_runtime = {**selection['runtime_model_files_sha256'], **binaries}
    runtime = a.runtime.resolve()
    verify_hash_map(runtime, expected_runtime)
    compiler = a.compiler_root.resolve()
    for rel, digest in selection['toolchain_files_sha256'].items():
        must(sha(compiler/rel) == digest, f'compiler identity mismatch: {rel}')
    env = env_for(compiler)
    source = proof / 'verified/lib.rs'
    out = {}
    with tempfile.TemporaryDirectory(prefix='ch28-is-zero-caller-') as tmp:
        t = Path(tmp)
        for label in ('selected', 'weakened') if a.case == 'both' else (a.case,):
            rt = t / label
            shutil.copytree(runtime, rt)
            if label == 'weakened':
                (rt / MODEL).write_bytes(weakened)
            observed = {**expected_runtime, MODEL: sha(rt / MODEL)}
            verify_hash_map(rt, observed)
            result = subprocess.run([str(rt/'verifast'), '-wrapping_arithmetic', '-rustc_args',
                                    RUST_ARGS, '-allow_dead_code', str(source)], cwd=t, env=env,
                                    timeout=360, capture_output=True)
            s = (result.stdout + result.stderr).decode(errors='replace')
            if label == 'selected':
                must(result.returncode == 0 and '0 errors found (5857 statements verified)' in s,
                     f'positive baseline failed {result.returncode}: {s[-4000:]}')
                diagnostic = '0 errors found (5857 statements verified)'
            else:
                errors = [line for line in s.splitlines() if ': error:' in line]
                m = re.search(r'\(5276,\d+-\d+\): error: (.+)', s)
                must(result.returncode == 1 and m is not None and
                     m[1].startswith('Assertion might not hold.') and
                     re.search(r'Cannot prove\s+(?:checked_zero_size|mant_size)\w*\s*<=\s*20', m[1]) is not None,
                     f'control did not fail its intended call-site obligation (rc={result.returncode}): {errors}')
                diagnostic = m[1]
            verify_hash_map(rt, observed)
            out[label] = {'exit': result.returncode, 'model_sha256': observed[MODEL],
                          'matched': diagnostic, 'stdout_sha256': bytes_sha(result.stdout),
                          'stderr_sha256': bytes_sha(result.stderr)}
    verify_hash_map(runtime, expected_runtime)
    must(sha(source) == PINS['verified/lib.rs'], 'caller source changed')
    status = {'both':'PASS_EXACT_850_IS_ZERO_MODEL_ABLATION',
              'selected':'PASS_EXACT_850_IS_ZERO_POSITIVE_CASE_ONLY',
              'weakened':'PASS_EXACT_850_IS_ZERO_NEGATIVE_CASE_ONLY'}[a.case]
    print(json.dumps({'status': status, 'head': HEAD,
                      'source_sha256': PINS['verified/lib.rs'], 'built_tool_sha256': binaries,
                      'cases': out, 'scope': 'one normal ghost postcondition; no executable source changes or target execution'}, indent=2))


if __name__ == '__main__':
    main()
