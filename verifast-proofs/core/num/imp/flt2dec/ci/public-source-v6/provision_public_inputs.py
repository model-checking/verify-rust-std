#!/usr/bin/env python3
"""Private CH28 V6 public-input provisioner; no proof or publication.

Run online as an unprivileged Linux user with a fresh --out directory. The
separate offline gate must subsequently run in a network namespace as nonroot.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import time
import tomllib

PROOF_REL = Path('verifast-proofs/core/num/imp/flt2dec')
RUST_MANIFEST_URL = 'https://static.rust-lang.org/dist/2026-09-25/channel-rust-nightly.toml'
RUST_MANIFEST_SHA = 'de893791a35cf258434a767d6d9009c261e052b741f420b99be64907014f5a70'
RUSTUP_URL = 'https://static.rust-lang.org/rustup/archive/1.29.3/x86_64-unknown-linux-gnu/rustup-init'
RUSTUP_SHA = 'b1c8cb14e30889e7e2999e6b69e62d9e9b9ffc0f4df8180564d306d9680e6c55'
VFDEPS_URL = 'https://github.com/verifast/vfdeps/releases/download/25.01/vfdeps-adf88dc-linux.txz'
VFDEPS_ARCHIVE_SHA = '8d022c93d51a1d13ec1e782d767c60462405f6865d5ee416f82d6234e93ee580'
BASE_URL = 'https://github.com/tonygair/verifast.git'
BASE_COMMIT = 'c4b40d56ae6268422b56c8c5ab66d0aded177dc0'
BASE_TREE = '0a762c5a1ca65dfcd316364892109b59fcaa6566'
BASE_ARCHIVE_SHA = '7c6dc92828de97142b519359b24a19f0e6ffa1b160d4d29c3c1e4cb65ba78dd6'
DECODER_URL = 'https://github.com/btj/capnpc-ocaml-decoder.git'
DECODER_COMMIT = '2d6606d9b59cd0c88a66729f3f076c10c0c8e0b2'
DECODER_LOCK_LF_SHA = 'f6b5617e147df3fe403c75b16a9500f8a8bbec1f0cc30d345d0c971e07c6b49e'
DECODER_LOCK_CRLF_SHA = '98d79ae020574b6e88b01062455a70fd5ad2d0a6daa342a1addfda343ccafccf'
SOURCE_RECONSTRUCTOR_SHA = 'cd2f1873cbb53d6d7f0db384c0e3092aafc624abede22e084c29ee906b94d62e'
SOURCE_MANIFEST_SHA = 'f17a542309ea1e791c006b1c9b20acb74ad6880729629067a06ee73610f456cd'
VFDEPS_MANIFEST_SHA = '49f9310cd57eb1071955fd1dec6ed897d57c410e75d4d97e5fc851039e7daf45'
SELECTION_SHA = '2ca5702d07f16ccdb4b6a0f86b3108491a0c50de7063be3eb5e9e788ae8e1288'
ASSET_SELECTION_SHA = 'fe41f56f6db8ba96d0f42f8245519bd0ef1d6ec8658a3e0b13402388c460831d'
EXPORTER_LOCK_SHA = '55d8bee9f71235a5b55ef560e0bd326f80bf1d2354b8e568af5ee7ca97f11e35'
CARGO_SHA = 'c64b770e3da94247eb299385d55455c22443ba0f150b87f1417f090f7c25245b'
LIBZ3_SHA = '1837668dc531d14b3a4fffc0b690b77929d29c41868f98a89686f5ff64da95ea'
COMPONENTS_META = 'rustup/toolchains/nightly-2026-09-25-x86_64-unknown-linux-gnu/lib/rustlib/components'
COMPONENTS_ORDER = (
    'cargo-x86_64-unknown-linux-gnu',
    'llvm-tools-preview-x86_64-unknown-linux-gnu',
    'rust-std-x86_64-unknown-linux-gnu',
    'rust-std-aarch64-unknown-linux-gnu',
    'rustc-x86_64-unknown-linux-gnu',
    'rustc-dev-x86_64-unknown-linux-gnu',
)
COMPONENTS = (
    ('rustc', 'x86_64-unknown-linux-gnu'),
    ('rust-std', 'x86_64-unknown-linux-gnu'),
    ('rust-std', 'aarch64-unknown-linux-gnu'),
    ('rustc-dev', 'x86_64-unknown-linux-gnu'),
    ('llvm-tools-preview', 'x86_64-unknown-linux-gnu'),
    ('cargo', 'x86_64-unknown-linux-gnu'),
)
MIN_FREE_BYTES = 8 * 1024**3


def sha(path: Path) -> str:
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def checked(path: Path, digest: str, label: str) -> None:
    if not path.is_file() or sha(path) != digest:
        raise ValueError(f'{label} missing/hash mismatch: {path}')


def write(path: Path, value: dict) -> None:
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n', encoding='utf-8')


def run(out: Path, name: str, command: list[str], *, cwd: Path | None = None,
        env: dict[str, str] | None = None, limit: int = 1800) -> dict:
    start = time.monotonic()
    stdout, stderr = out / f'{name}.stdout', out / f'{name}.stderr'
    with stdout.open('wb') as so, stderr.open('wb') as se:
        completed = subprocess.run(
            ['timeout', '--signal=TERM', '--kill-after=5s', str(limit), *command],
            cwd=cwd or out, env=env, stdout=so, stderr=se, check=False)
    row = {'command': command, 'exit_code': completed.returncode,
           'seconds': time.monotonic() - start,
           'stdout_sha256': sha(stdout), 'stderr_sha256': sha(stderr)}
    if completed.returncode:
        raise RuntimeError(f'{name} exit {completed.returncode}; see {stderr}')
    return row


def fetch(out: Path, name: str, url: str, digest: str) -> tuple[Path, dict]:
    dest = out / name
    result = run(out, f'download_{name.replace(".", "_")}',
                 ['curl', '--proto', '=https', '--proto-redir', '=https',
                  '--tlsv1.2', '-fL', '--retry', '3', '--max-time', '1800',
                  '--silent', '--show-error', url, '-o', str(dest)], limit=1900)
    checked(dest, digest, name)
    return dest, {'url': url, 'sha256': digest, 'bytes': dest.stat().st_size,
                  'command': result}


def git_checkout(out: Path, name: str, url: str, commit: str,
                 tree: str | None = None) -> tuple[Path, dict]:
    dest = out / name
    dest.mkdir()
    env = os.environ.copy()
    env['GIT_TERMINAL_PROMPT'] = '0'
    result = [run(out, f'{name}_{step}', cmd, env=env, limit=900) for step, cmd in (
        ('init', ['git', '-C', str(dest), 'init', '-q']),
        ('remote', ['git', '-C', str(dest), 'remote', 'add', 'origin', url]),
        ('fetch', ['git', '-C', str(dest), 'fetch', '--no-tags', '--depth=1', 'origin', commit]),
        ('checkout', ['git', '-C', str(dest), 'checkout', '--detach', '-q', 'FETCH_HEAD']),
    )]
    head = subprocess.check_output(['git', '-C', str(dest), 'rev-parse', 'HEAD'], text=True).strip()
    actual_tree = subprocess.check_output(['git', '-C', str(dest), 'rev-parse', 'HEAD^{tree}'], text=True).strip()
    if head != commit or (tree is not None and actual_tree != tree):
        raise ValueError(f'{name} commit/tree mismatch: {head}/{actual_tree}')
    return dest, {'url': url, 'commit': head, 'tree': actual_tree, 'commands': result}


def verify_map(root: Path, mapping: dict[str, str], label: str) -> dict:
    if not root.is_dir():
        raise ValueError(f'{label} root missing: {root}')
    actual = {p.relative_to(root).as_posix() for p in root.rglob('*')
              if p.is_file() or p.is_symlink()}
    expected = set(mapping)
    if actual != expected:
        raise ValueError(f'{label} file set: {len(expected-actual)} missing, {len(actual-expected)} extra')
    symlinks = 0
    for relative, digest in mapping.items():
        p = root / relative
        if not p.resolve().is_relative_to(root.resolve()):
            raise ValueError(f'{label} escaping path: {relative}')
        if p.is_symlink():
            symlinks += 1
        checked(p, digest, f'{label}/{relative}')
    return {'files': len(mapping), 'symlinks': symlinks}


def lock_archives(exporter: Path, decoder: Path, cargo_home: Path) -> dict[str, str]:
    allowed: dict[str, str] = {}
    for lock in (exporter, decoder):
        for item in tomllib.loads(lock.read_text(encoding='utf-8'))['package']:
            if item.get('source', '').startswith('registry+'):
                name = f"{item['name']}-{item['version']}.crate"
                digest = item['checksum']
                if name in allowed and allowed[name] != digest:
                    raise ValueError(f'conflicting lock package: {name}')
                allowed[name] = digest
    files = list((cargo_home / 'registry/cache').rglob('*.crate'))
    if len(files) != 24 or len({p.name for p in files}) != 24:
        raise ValueError(f'expected 24 Linux crate archives, found {len(files)}')
    found = {}
    for path in files:
        if path.is_symlink() or path.name not in allowed or sha(path) != allowed[path.name]:
            raise ValueError(f'unlocked/bad crate: {path}')
        found[path.name] = sha(path)
    return dict(sorted(found.items()))


def registry_file_inventory(root: Path, *, only_crate_archives: bool = False) -> dict[str, str]:
    if not root.is_dir() or root.is_symlink():
        raise ValueError(f'missing/non-directory Cargo registry input: {root}')
    result = {}
    for path in root.rglob('*'):
        if path.is_symlink() or not (path.is_dir() or path.is_file()):
            raise ValueError(f'unexpected Cargo registry input: {path}')
        if path.is_file():
            if only_crate_archives and path.suffix != '.crate':
                raise ValueError(f'non-archive file in Cargo archive cache: {path}')
            result[path.relative_to(root).as_posix()] = sha(path)
    if not result:
        raise ValueError(f'empty Cargo registry input: {root}')
    return dict(sorted(result.items()))


def prepare_cargo_handoff(fetch_home: Path, handoff: Path, exporter: Path,
                          decoder: Path) -> tuple[dict[str, str], dict[str, str], dict[str, str]]:
    # `cargo fetch --locked` itself can unpack crates. Preserve its scratch for
    # audit, but never pass those trees, config or derived Cargo state forward.
    crates = lock_archives(exporter, decoder, fetch_home)
    registry = fetch_home / 'registry'
    handoff_registry = handoff / 'registry'
    handoff_registry.mkdir(parents=True, exist_ok=False)
    cache = registry_file_inventory(registry / 'cache', only_crate_archives=True)
    index = registry_file_inventory(registry / 'index')
    for name in ('cache', 'index'):
        shutil.copytree(registry / name, handoff_registry / name, symlinks=True)
    if ({p.name for p in handoff.iterdir()} != {'registry'} or
            {p.name for p in handoff_registry.iterdir()} != {'cache', 'index'} or
            registry_file_inventory(handoff_registry / 'cache', only_crate_archives=True) != cache or
            registry_file_inventory(handoff_registry / 'index') != index or
            lock_archives(exporter, decoder, handoff) != crates):
        raise ValueError('fresh Cargo handoff differs from its verified cache/index inputs')
    return crates, cache, index


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--checkout-root', required=True, type=Path)
    ap.add_argument('--out', required=True, type=Path)
    args = ap.parse_args()
    checkout, out = args.checkout_root.resolve(), args.out.resolve()
    if os.name != 'posix' or os.geteuid() == 0:
        raise ValueError('Linux nonroot provisioner required')
    if out.exists() or out == checkout or out.is_relative_to(checkout):
        raise ValueError('fresh output required outside checkout')
    if not out.parent.is_dir():
        raise ValueError('output parent must exist')
    free = shutil.disk_usage(out.parent).free
    if free < MIN_FREE_BYTES:
        raise ValueError(f'need at least 8 GiB free before provisioning; got {free}')
    proof = checkout / PROOF_REL
    checked(proof / 'promoted-selection.json', SELECTION_SHA, 'selection')
    checked(proof / 'selection.json', ASSET_SELECTION_SHA, 'asset selection')
    selection = json.loads((proof / 'promoted-selection.json').read_text())
    reconstructor = proof / 'tool-source-v5/reconstruct_source.py'
    checked(reconstructor, SOURCE_RECONSTRUCTOR_SHA, 'source reconstructor')
    source_manifest_path = proof / 'tool-source-v5/manifests/FINAL_SOURCE_MANIFEST_V4.json'
    vfdeps_manifest_path = proof / 'tool-source-v5/manifests/dependencies/VFDEPS_FILE_MANIFEST.json'
    checked(source_manifest_path, SOURCE_MANIFEST_SHA, 'source manifest')
    checked(vfdeps_manifest_path, VFDEPS_MANIFEST_SHA, 'VFDeps manifest')
    source_map = json.loads(source_manifest_path.read_text())
    vfdeps_map = json.loads(vfdeps_manifest_path.read_text())
    compiler_map = selection['toolchain_files_sha256']
    if (len(source_map), len(vfdeps_map), len(compiler_map)) != (3752, 5619, 3395):
        raise ValueError('source/VFDeps/compiler denominator drift')
    out.mkdir()
    logs = out / 'logs'
    logs.mkdir()
    downloads = out / 'downloads'
    downloads.mkdir()
    base, base_info = git_checkout(logs, 'base_checkout', BASE_URL, BASE_COMMIT, BASE_TREE)
    rebuilt = out / 'reconstructed'
    source_run = run(logs, 'reconstruct_source',
                     ['/usr/bin/python3', str(reconstructor), '--base-checkout', str(base),
                      '--out', str(rebuilt)], limit=900)
    source_receipt = rebuilt / 'SOURCE_RECONSTRUCTION_RECEIPT.json'
    source_data = json.loads(source_receipt.read_text())
    if source_data['status'] != 'PASS_EXACT_V3_V2_V4_SOURCE_RECONSTRUCTION' or \
            source_data['base_tar_sha256'] != BASE_ARCHIVE_SHA or \
            source_data['final_source_manifest_sha256'] != SOURCE_MANIFEST_SHA:
        raise ValueError('source reconstruction receipt mismatch')
    source_inventory = verify_map(rebuilt / 'source', source_map, 'reconstructed source')

    vfdeps_archive, vfdeps_fetch = fetch(downloads, 'vfdeps-adf88dc-linux.txz', VFDEPS_URL,
                                         VFDEPS_ARCHIVE_SHA)
    vfdeps_extract = out / 'vfdeps_extract'
    vfdeps_extract.mkdir()
    # The official 25.01 asset is named .txz but its pinned bytes are bzip2.
    # Use stdlib decoding, rather than assuming an external lbzip2 is present.
    with vfdeps_archive.open('rb') as stream:
        signature = stream.read(3)
    if signature != b'BZh':
        raise ValueError('unexpected pinned VFDeps compression signature')
    extract_start = time.monotonic()
    with tarfile.open(vfdeps_archive, mode='r:bz2') as archive:
        archive.extractall(vfdeps_extract, filter='data')
    vfdeps_extract_run = {'mode': 'python-tarfile-r:bz2-data-filter',
                          'seconds': time.monotonic() - extract_start,
                          'archive_sha256': sha(vfdeps_archive)}
    vfdeps = vfdeps_extract / 'vfdeps-adf88dc'
    vfdeps_inventory = verify_map(vfdeps, vfdeps_map, 'official VFDeps')
    checked(vfdeps / 'lib/libz3.so', LIBZ3_SHA, 'official VFDeps Z3')

    rust_manifest, manifest_fetch = fetch(downloads, 'channel-rust-nightly.toml',
                                          RUST_MANIFEST_URL, RUST_MANIFEST_SHA)
    rustup_file, rustup_fetch = fetch(downloads, 'rustup-init', RUSTUP_URL, RUSTUP_SHA)
    manifest = tomllib.loads(rust_manifest.read_text(encoding='utf-8'))
    component_info = []
    for package, target in COMPONENTS:
        item = manifest['pkg'][package]['target'][target]
        if not item['available']:
            raise ValueError(f'unavailable Rust component: {package}/{target}')
        component_info.append({'package': package, 'target': target,
                               'url': item['xz_url'], 'sha256': item['xz_hash']})
    install = out / 'rust_install'
    cargo_bin = install / 'cargo/bin'
    cargo_bin.mkdir(parents=True)
    rustup_home = install / 'rustup'
    rustup_home.mkdir()
    rustup = cargo_bin / 'rustup'
    shutil.copy2(rustup_file, rustup)
    rustup.chmod(0o755)
    shutil.copy2(rustup, cargo_bin / 'rustc')
    shutil.copy2(rust_manifest, install / 'rust-manifest.toml')
    z3_dest = install / 'vfdeps-adf88dc/lib/libz3.so'
    z3_dest.parent.mkdir(parents=True)
    shutil.copy2(vfdeps / 'lib/libz3.so', z3_dest)
    checked(z3_dest, LIBZ3_SHA, 'copied Z3')
    env = os.environ.copy()
    env.update({'RUSTUP_HOME': str(rustup_home), 'CARGO_HOME': str(install / 'cargo'),
                'RUSTUP_DIST_SERVER': 'https://static.rust-lang.org',
                'RUSTUP_AUTO_INSTALL': '0',
                'PATH': f"{cargo_bin}:{env.get('PATH', '')}"})
    rust_install_run = run(logs, 'install_rust', [str(rustup), 'toolchain', 'install',
        'nightly-2026-09-25', '--profile', 'minimal',
        '--component', 'rustc-dev,llvm-tools-preview', '--target',
        'aarch64-unknown-linux-gnu', '--no-self-update'], env=env, limit=1800)
    rust_cargo = rustup_home / 'toolchains/nightly-2026-09-25-x86_64-unknown-linux-gnu/bin/cargo'
    checked(rust_cargo, CARGO_SHA, 'official installed Cargo')
    fresh_meta = install / COMPONENTS_META
    if not fresh_meta.is_file():
        raise ValueError('missing rustup components metadata')
    fresh_lines = fresh_meta.read_text().splitlines()
    if len(fresh_lines) != 6 or len(set(fresh_lines)) != 6 or set(fresh_lines) != set(COMPONENTS_ORDER):
        raise ValueError(f'unexpected rustup component set: {fresh_lines}')
    canonical = ('\n'.join(COMPONENTS_ORDER) + '\n').encode()
    if hashlib.sha256(canonical).hexdigest() != compiler_map[COMPONENTS_META]:
        raise ValueError('canonical metadata digest differs from selection')
    compiler = out / 'selected_compiler'
    compiler.mkdir()
    for relative, digest in compiler_map.items():
        src = install / relative
        if not src.is_file() or not src.resolve().is_relative_to(install.resolve()):
            raise ValueError(f'missing/escaping Rust input: {relative}')
        dst = compiler / relative
        dst.parent.mkdir(parents=True, exist_ok=True)
        if relative == COMPONENTS_META:
            dst.write_bytes(canonical)
            dst.chmod(src.stat().st_mode & 0o777)
        else:
            checked(src, digest, f'fresh Rust component/{relative}')
            shutil.copy2(src, dst)
        checked(dst, digest, f'selected compiler/{relative}')
    compiler_inventory = verify_map(compiler, compiler_map, 'selected compiler')
    checked(compiler / 'vfdeps-adf88dc/lib/libz3.so', LIBZ3_SHA, 'selected Z3')

    decoder, decoder_info = git_checkout(logs, 'decoder_checkout', DECODER_URL, DECODER_COMMIT)
    decoder_lock = decoder / 'Cargo.lock'
    checked(decoder_lock, DECODER_LOCK_LF_SHA, 'public decoder LF lock')
    original_lock = decoder_lock.read_bytes()
    if b'\r' in original_lock:
        raise ValueError('unexpected public decoder lock line endings')
    decoder_lock.write_bytes(original_lock.replace(b'\n', b'\r\n'))
    checked(decoder_lock, DECODER_LOCK_CRLF_SHA, 'selected decoder CRLF lock')
    exporter_lock = rebuilt / 'source/src/rust_frontend/vf_mir_exporter/Cargo.lock'
    checked(exporter_lock, EXPORTER_LOCK_SHA, 'exporter lock')
    cargo_fetch_home = out / 'cargo_fetch_home'
    cargo_fetch_home.mkdir()
    fetch_env = os.environ.copy()
    fetch_env.update({'CARGO_HOME': str(cargo_fetch_home), 'RUSTUP_HOME': str(compiler / 'rustup'),
                      'RUSTUP_TOOLCHAIN': 'nightly-2026-09-25',
                      'RUSTUP_AUTO_INSTALL': '0',
                      'RUSTC': str(compiler / 'rustup/toolchains/nightly-2026-09-25-x86_64-unknown-linux-gnu/bin/rustc'),
                      'CARGO_REGISTRIES_CRATES_IO_PROTOCOL': 'sparse',
                      'PATH': f"{vfdeps / 'bin'}:{compiler / 'cargo/bin'}:{fetch_env.get('PATH', '')}"})
    fetch_exporter = run(logs, 'fetch_exporter', [str(rust_cargo), 'fetch', '--locked',
        '--target', 'x86_64-unknown-linux-gnu', '--manifest-path',
        str(exporter_lock.parent / 'Cargo.toml')], env=fetch_env, limit=600)
    fetch_decoder = run(logs, 'fetch_decoder', [str(rust_cargo), 'fetch', '--locked',
        '--target', 'x86_64-unknown-linux-gnu', '--manifest-path',
        str(decoder / 'Cargo.toml')], env=fetch_env, limit=600)
    cargo_home = out / 'cargo_home'
    crates, cache, index = prepare_cargo_handoff(cargo_fetch_home, cargo_home,
                                                 exporter_lock, decoder_lock)
    # Freeze the handoff, not just each step's immediate output.
    checked(proof / 'promoted-selection.json', SELECTION_SHA, 'post-selection')
    checked(proof / 'selection.json', ASSET_SELECTION_SHA, 'post-asset selection')
    checked(reconstructor, SOURCE_RECONSTRUCTOR_SHA, 'post-reconstructor')
    checked(source_manifest_path, SOURCE_MANIFEST_SHA, 'post-source manifest')
    checked(vfdeps_manifest_path, VFDEPS_MANIFEST_SHA, 'post-VFDeps manifest')
    checked(decoder_lock, DECODER_LOCK_CRLF_SHA, 'post-decoder lock')
    checked(exporter_lock, EXPORTER_LOCK_SHA, 'post-exporter lock')
    checked(rust_cargo, CARGO_SHA, 'post-Cargo binary')
    if verify_map(rebuilt / 'source', source_map, 'post-source') != source_inventory or \
            verify_map(vfdeps, vfdeps_map, 'post-VFDeps') != vfdeps_inventory or \
            verify_map(compiler, compiler_map, 'post-compiler') != compiler_inventory or \
            lock_archives(exporter_lock, decoder_lock, cargo_home) != crates or \
            registry_file_inventory(cargo_home / 'registry/cache', only_crate_archives=True) != cache or \
            registry_file_inventory(cargo_home / 'registry/index') != index:
        raise ValueError('public-input handoff drift')
    receipt = {
        'schema': 'ch28.v6.private-public-input-provision.v2',
        'status': 'PASS_PUBLIC_INPUTS_RECONSTRUCTED_FOR_OFFLINE_GATE',
        'public_submission': False,
        'script_sha256': sha(Path(__file__)),
        'minimum_free_bytes': MIN_FREE_BYTES,
        'free_bytes_before': free,
        'source': {'git': base_info, 'reconstructor_sha256': SOURCE_RECONSTRUCTOR_SHA,
                   'run': source_run, 'receipt_sha256': sha(source_receipt),
                   'inventory': source_inventory},
        'vfdeps': {'download': vfdeps_fetch, 'extract': vfdeps_extract_run,
                   'inventory': vfdeps_inventory},
        'rust': {'manifest': manifest_fetch, 'rustup': rustup_fetch,
                 'component_urls_and_hashes_from_manifest': component_info,
                 'install': rust_install_run, 'fresh_components_lines': fresh_lines,
                 'canonical_components_lines': list(COMPONENTS_ORDER),
                 'compiler_inventory': compiler_inventory,
                 'cargo_sha256': CARGO_SHA},
        'decoder': {'git': decoder_info, 'git_lock_lf_sha256': DECODER_LOCK_LF_SHA,
                    'selected_lock_crlf_sha256': DECODER_LOCK_CRLF_SHA},
        'cargo_prefetch': {'exporter': fetch_exporter, 'decoder': fetch_decoder,
                           'crate_archive_sha256': crates,
                           'fetch_created_unpacked_source': (cargo_fetch_home / 'registry/src').exists(),
                           'handoff_registry_roots': ['cache', 'index'],
                           'handoff_archive_files_sha256': cache,
                           'handoff_sparse_index_sha256': index,
                           'sparse_index_policy': 'Observed and frozen for this handoff, not pinned upstream.'},
        'handoff': {'checkout_root': str(checkout),
                    'source_root': str(rebuilt / 'source'),
                    'decoder_source_root': str(decoder),
                    'compiler_root': str(compiler),
                    'vfdeps_root': str(vfdeps),
                    'cargo_home': str(cargo_home),
                    'cargo_executable': str(rust_cargo)},
        'claim_boundary': 'Fresh public acquisition and exact pinned input closure for private offline gate. It does not execute the proof, attest tool soundness, constitute hosted CI, or establish challenge eligibility.',
    }
    write(out / 'PROVISION_RECEIPT.json', receipt)
    print(json.dumps({'status': receipt['status'],
                      'source_files': source_inventory['files'],
                      'vfdeps_files': vfdeps_inventory['files'],
                      'compiler_files': compiler_inventory['files'],
                      'crate_archives': len(crates)}, indent=2))


if __name__ == '__main__':
    main()
