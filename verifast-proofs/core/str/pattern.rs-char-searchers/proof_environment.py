"""Task-local, relocatable environment for the pinned Rust/VeriFast build."""
import os
from pathlib import Path
def environment(root):
    base=Path(os.environ.get('C20_DEPS_ROOT',str(Path(root)/'toolchain/build'))).resolve()
    if not (base/'cargo/bin/rustc').is_file():
        raise RuntimeError('Pinned Rust dependencies missing. Build toolchain/build, or set C20_DEPS_ROOT to an existing pinned dependency root.')
    env=dict(os.environ)
    env.update(RUSTUP_HOME=str(base/'rustup'),CARGO_HOME=str(base/'cargo'),
               RUSTUP_TOOLCHAIN='nightly-2026-09-25',LD_LIBRARY_PATH=str(base/'vfdeps-adf88dc/lib'))
    env['PATH']=str(base/'cargo/bin')+os.pathsep+str(base/'bin')+os.pathsep+env.get('PATH','')
    return base,env
