"""Hash the actual verifier, imported model, compiler selection and input tree."""
from pathlib import Path
import hashlib
import json


def sha(path):
    value = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            value.update(block)
    return value.hexdigest()


def inventory(directory, suffixes):
    directory = Path(directory)
    return {str(path.relative_to(directory)): sha(path)
            for path in sorted(directory.rglob('*'))
            if path.is_file() and path.suffix in suffixes}


def snapshot(tool, stage=None):
    tool = Path(tool).resolve()
    model = inventory(tool.parent / 'rust', {'.rsspec'})
    profile = {
        'verifier_sha256': sha(tool),
        'exporter_sha256': sha(tool.parent / 'vf-rust-mir-exporter'),
        'model_files': model,
        'model_sha256': hashlib.sha256(json.dumps(model, sort_keys=True).encode()).hexdigest(),
    }
    compiler = Path(__file__).resolve().parent / 'replay_runtime/RUNTIME_SELECTION.json'
    native_exporter = tool.parent / 'vf-rust-mir-exporter.native'
    if native_exporter.exists():
        profile['exporter_mode'] = 'fresh-export-then-byte-preserving-spool'
        profile['native_exporter_sha256'] = sha(native_exporter)
    if compiler.exists():
        profile['compiler_selection_sha256'] = sha(compiler)
    if stage is not None:
        stage = Path(stage)
        sources = inventory(stage / 'verified', {'.rs', '.rsspec'})
        profile['source_files'] = sources
        profile['source_tree_sha256'] = hashlib.sha256(json.dumps(sources, sort_keys=True).encode()).hexdigest()
        profile['external_spec_sha256'] = sha(stage / 'alloc-intrinsics.rsspec')
        profile['safety_macro_sha256'] = sha(stage / 'libsafety.so')
    return profile
