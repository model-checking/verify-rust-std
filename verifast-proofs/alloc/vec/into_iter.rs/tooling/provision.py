#!/usr/bin/env python3
"""Prepare locked public inputs for the CH24 strict replay; do not build or prove."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tarfile
import tomllib


HERE = Path(__file__).resolve().parent
VF_URL = "https://github.com/verifast/verifast.git"
VF_TAG = "refs/tags/26.10"
VF_COMMIT = "f76012fb518703b1d98e243ac4f487f16877cfcb"
DECODER_URL = "https://github.com/btj/capnpc-ocaml-decoder.git"
DECODER_COMMIT = "2d6606d9b59cd0c88a66729f3f076c10c0c8e0b2"
VFDEPS_URL = "https://github.com/verifast/vfdeps/releases/download/25.01/vfdeps-adf88dc-linux.txz"
VFDEPS_SHA = "8d022c93d51a1d13ec1e782d767c60462405f6865d5ee416f82d6234e93ee580"
Z3_SHA = "1837668dc531d14b3a4fffc0b690b77929d29c41868f98a89686f5ff64da95ea"
NIGHTLY = "nightly-2026-09-25"
HOST = "x86_64-unknown-linux-gnu"
RUST_ROOT = "https://static.rust-lang.org"
RUSTUP_URL = f"{RUST_ROOT}/rustup/archive/1.29.3/{HOST}/rustup-init"
RUSTUP_SHA = "b1c8cb14e30889e7e2999e6b69e62d9e9b9ffc0f4df8180564d306d9680e6c55"
CHANNEL_URL = f"{RUST_ROOT}/dist/2026-09-25/channel-rust-nightly.toml"
CHANNEL_SHA = "de893791a35cf258434a767d6d9009c261e052b741f420b99be64907014f5a70"
RUST_FILES = {
    "bin/cargo": "c64b770e3da94247eb299385d55455c22443ba0f150b87f1417f090f7c25245b",
    "bin/rustc": "7033431126d84f3dfbedf1c28518cd043887aefaac0db2dec211ef331a95471b",
    "lib/librustc_driver-d58e90066811bb5c.so": "892e036a701998dd196197e2d1bcd249fd80ade067d42915b7e02ed7dfdef707",
}
EXPORTER_SHA = "55d8bee9f71235a5b55ef560e0bd326f80bf1d2354b8e568af5ee7ca97f11e35"
DECODER_SHA = "f6b5617e147df3fe403c75b16a9500f8a8bbec1f0cc30d345d0c971e07c6b49e"
# Historical diffs strip CR for these stock CRLF files. Restore only verify_expr.ml.
CHECKER_LINE_ENDINGS = {
    "src/verifast.ml": (
        "adbf2c3de02cba7fbdb0b8e203a864e34c1b2ab16de4f6b153477106dbba04d0",
        "fa2866a321419250f8567f4d21eef7417acd36a892bd273e16619855ef35f517", False),
    "src/verifast1.ml": (
        "b1b0ae618bbce1a0bce9714ce10a47dbeb855e919b980b7ce6a70108ff9b91d7",
        "9f1bf7801955635d8be118df60a0f7f4636209e442a0a6af6349868e22c21f49", False),
    "src/verify_expr.ml": (
        "f2a2a32c990219392cff3b1dbc13992567cf9cdc37d29ae3214e4353d81f8150",
        "848aa0f671e661303b3de5ece385a44024ed51fd9dbf14c3777baf7e473caa12", True),
}


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def checked(path, expected):
    actual = sha(path)
    if actual != expected:
        raise ValueError(f"SHA-256 mismatch for {path.name}: {actual}, expected {expected}")
    return actual


def public_env():
    # Do not let the runner's installed toolchain or credentials change input selection.
    names = ("PATH", "HOME", "LANG", "LC_ALL", "SSL_CERT_FILE", "SSL_CERT_DIR", "SYSTEMROOT")
    env = {name: os.environ[name] for name in names if name in os.environ}
    env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull, GIT_TERMINAL_PROMPT="0")
    return env


def run(args, env, *, capture=False, cwd=None):
    return subprocess.run(args, check=True, env=env, text=True, capture_output=capture,
                          timeout=1200, cwd=cwd)


def download(url, dest, expected, env):
    run(["curl", "-q", "--fail", "--silent", "--show-error", "--location", "--proto", "=https",
         "--proto-redir", "=https", "--retry", "3", "--connect-timeout", "30", "--max-time", "420",
         "--output", str(dest), url], env)
    checked(dest, expected)


def checkout(dest, url, ref, expected, env):
    dest.mkdir()
    git = ["git", "-C", str(dest), "-c", "core.autocrlf=false", "-c", "core.hooksPath=/dev/null",
           "-c", "transfer.fsckObjects=true"]
    run([*git, "init", "--quiet"], env)
    run([*git, "fetch", "--no-tags", "--depth", "1", url, ref], env)
    got = run([*git, "rev-parse", "FETCH_HEAD^{commit}"], env, capture=True).stdout.strip()
    if got != expected:
        raise ValueError(f"Unexpected commit for {ref}: {got}")
    run([*git, "checkout", "--detach", "--quiet", expected], env)
    return git


def apply_overlays(source, git, env):
    for path, (preimage, _, _) in CHECKER_LINE_ENDINGS.items():
        p = source / path
        checked(p, preimage)
        p.write_bytes(p.read_bytes().replace(b"\r\n", b"\n"))

    patch_pins = {}
    for name in ("checker.patch", "spec-library.patch"):
        patch = HERE / name
        patch_pins[name] = sha(patch)
        run([*git, "apply", "--check", "--whitespace=nowarn", str(patch)], env)
        run([*git, "apply", "--whitespace=nowarn", str(patch)], env)

    for path, (_, postimage, restore_crlf) in CHECKER_LINE_ENDINGS.items():
        p = source / path
        if restore_crlf:
            data = p.read_bytes()
            if b"\r\n" in data:
                raise ValueError(f"Expected LF-only patched source for {path}")
            p.write_bytes(data.replace(b"\n", b"\r\n"))
        checked(p, postimage)
    return patch_pins


def verify_crates(locks, cargo_home):
    expected = {}
    for lock in locks:
        data = tomllib.loads(lock.read_text(encoding="utf-8"))
        for item in data["package"]:
            if "source" not in item:
                continue  # Package root in the verified Git worktree.
            if item["source"] != "registry+https://github.com/rust-lang/crates.io-index":
                raise ValueError(f"Unexpected Cargo source for {item['name']}")
            name = f"{item['name']}-{item['version']}.crate"
            value = item["checksum"]
            if expected.setdefault(name, value) != value:
                raise ValueError(f"Cargo lock checksums disagree for {name}")
    files = sorted((cargo_home / "registry" / "cache").glob("*/*.crate"))
    if len(files) != len(expected) or {p.name for p in files} != expected.keys():
        raise ValueError("Fetched Cargo archives do not exactly match the two locked inputs")
    return {p.name: checked(p, expected[p.name]) for p in files}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="fresh public-input directory")
    args = parser.parse_args()
    if platform.system() != "Linux" or platform.machine() != "x86_64" or not os.geteuid():
        parser.error("requires a non-root x86_64 Linux runner")
    out = args.out.resolve()
    out.mkdir()
    downloads = out / "downloads"
    downloads.mkdir()
    env = public_env()

    source = out / "source"
    decoder = out / "decoder"
    git = checkout(source, VF_URL, VF_TAG, VF_COMMIT, env)
    patch_pins = apply_overlays(source, git, env)
    checkout(decoder, DECODER_URL, DECODER_COMMIT, DECODER_COMMIT, env)

    exporter_lock = source / "src/rust_frontend/vf_mir_exporter/Cargo.lock"
    decoder_lock = decoder / "Cargo.lock"
    locks = {exporter_lock: EXPORTER_SHA, decoder_lock: DECODER_SHA}
    for lock, digest in locks.items():
        checked(lock, digest)

    vfdeps_archive = downloads / "vfdeps-adf88dc-linux.txz"
    download(VFDEPS_URL, vfdeps_archive, VFDEPS_SHA, env)
    with tarfile.open(vfdeps_archive, "r:bz2") as archive:
        if {Path(m.name).parts[0] for m in archive if Path(m.name).parts} != {"vfdeps-adf88dc"}:
            raise ValueError("Unexpected VFDeps archive root")
        archive.extractall(out, filter="data")
    deps = out / "vfdeps"
    (out / "vfdeps-adf88dc").rename(deps)
    checked(deps / "lib/libz3.so", Z3_SHA)

    channel = downloads / "channel-rust-nightly.toml"
    download(CHANNEL_URL, channel, CHANNEL_SHA, env)
    archive_rustup = downloads / "rustup-init"
    download(RUSTUP_URL, archive_rustup, RUSTUP_SHA, env)
    runtime = out / "replay_runtime"
    cargo_home, rustup_home = runtime / "cargo", runtime / "rustup"
    cargo_bin = cargo_home / "bin"
    cargo_bin.mkdir(parents=True)
    rustup_home.mkdir()
    rustup = cargo_bin / "rustup"
    shutil.copyfile(archive_rustup, rustup)
    rustup.chmod(0o755)
    for name in ("cargo", "rustc"):
        (cargo_bin / name).symlink_to("rustup")
    build_env = dict(env, RUSTUP_HOME=str(rustup_home), CARGO_HOME=str(cargo_home),
                     RUSTUP_DIST_SERVER=RUST_ROOT, RUSTUP_UPDATE_ROOT=f"{RUST_ROOT}/rustup",
                     PATH=f"{cargo_bin}:{deps / 'bin'}:{env.get('PATH', '')}")
    run([str(rustup), "toolchain", "install", NIGHTLY, "--profile", "minimal", "--no-self-update",
         "--component", "rustc-dev,llvm-tools-preview,rust-src", "--target", "aarch64-unknown-linux-gnu"], build_env)
    toolchain = rustup_home / "toolchains" / f"{NIGHTLY}-{HOST}"
    for name, digest in RUST_FILES.items():
        checked(toolchain / name, digest)
    build_env.update(RUSTUP_TOOLCHAIN=NIGHTLY, RUSTUP_AUTO_INSTALL="0", RUSTC=str(toolchain / "bin/rustc"),
                     CARGO_REGISTRIES_CRATES_IO_PROTOCOL="sparse", LD_LIBRARY_PATH=str(toolchain / "lib"))
    for lock in locks:
        run([str(toolchain / "bin/cargo"), "fetch", "--locked", "--manifest-path",
             str(lock.with_name("Cargo.toml"))], build_env, cwd=out)
        checked(lock, locks[lock])
    crates = verify_crates(locks, cargo_home)
    # Cargo fetch may unpack archives; do not hand off pre-expanded crate sources.
    unpacked = cargo_home / "registry" / "src"
    if unpacked.exists():
        shutil.rmtree(unpacked)
    selection = HERE / "RUNTIME_SELECTION.json"
    shutil.copyfile(selection, runtime / selection.name)
    receipt = {"verifast_commit": VF_COMMIT, "verifast_patches": patch_pins,
               "decoder_commit": DECODER_COMMIT, "vfdeps_sha256": VFDEPS_SHA, "z3_sha256": Z3_SHA,
               "rustup_sha256": RUSTUP_SHA, "rust_manifest_sha256": CHANNEL_SHA,
               "rust_selected_files": RUST_FILES, "runtime_selection_sha256": sha(selection),
               "cargo_lock_sha256": {"exporter": EXPORTER_SHA, "decoder": DECODER_SHA},
               "cargo_crates": crates}
    (out / "PROVISION_RECEIPT.json").write_text(json.dumps(receipt, sort_keys=True, indent=2) + "\n")
    print(f"Pinned public build inputs: {out}")


if __name__ == "__main__":
    main()
