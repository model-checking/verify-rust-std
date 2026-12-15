#!/usr/bin/env python3
"""Build pinned repaired VeriFast, its restricted projection profile, and Kani."""
from __future__ import annotations
import argparse, hashlib, json, os, shutil, subprocess, time, urllib.request
from pathlib import Path
HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / "TOOL_SOURCE_PINS.json").read_text())
def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        for b in iter(lambda: f.read(1024 * 1024), b""): h.update(b)
    return h.hexdigest()
def require(condition, message):
    if not condition: raise ValueError(message)
def git(source, *args):
    return subprocess.check_output(["git", "-C", str(source), *args], text=True).strip()
def runtime_files(directory):
    return {str(p.relative_to(directory)): sha(p) for p in (directory / "rust").rglob("*.rsspec")}
def file_tree(directory):
    return {str(p.relative_to(directory)): sha(p) for p in directory.rglob("*") if p.is_file()}
def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path, required=True)
    ap.add_argument("--existing-base", type=Path)
    ap.add_argument("--existing-kani", type=Path)
    ap.add_argument("--existing-cbmc", type=Path)
    a = ap.parse_args(); out = a.output.resolve()
    require(not out.exists(), "Use a fresh output directory"); out.mkdir(parents=True)
    env = os.environ.copy(); env["RUSTUP_TOOLCHAIN"] = "nightly-2026-09-25"
    record = {"status": "RUNNING", "pins_sha256": sha(HERE / "TOOL_SOURCE_PINS.json"), "commands": [],
              "reused_base": bool(a.existing_base), "reused_kani": bool(a.existing_kani), "reused_cbmc": bool(a.existing_cbmc)}
    def save():
        tmp = out / "TOOLS.tmp"; tmp.write_text(json.dumps(record, indent=2) + "\n"); tmp.replace(out / "TOOLS.json")
    def run(name, cmd, cwd=None, command_env=None):
        cmd = [str(x) for x in cmd]; log = out / (name + ".log"); start = time.monotonic()
        with log.open("wb") as f:
            p = subprocess.run(cmd, cwd=cwd or out, env=command_env or env, stdout=f, stderr=subprocess.STDOUT)
        record["commands"].append({"name": name, "command": cmd, "cwd": str(cwd or out), "exit_code": p.returncode,
                                    "seconds": time.monotonic() - start, "log_sha256": sha(log)})
        save(); require(p.returncode == 0, name + " failed; inspect " + str(log))
        return log.read_text(errors="replace")
    try:
        build_verifast(a, out, env, record, run)
        build_kani(a, out, env, record, run)
        record["status"] = "PASS_PINNED_TOOLS_BUILT"; save(); print(record["status"])
    except Exception as error:
        record["status"] = "FAILED"; record["failure"] = str(error); save(); raise

def build_verifast(a, out, env, record, run):
    require(sha(HERE.parent / "build-verifast.sh") == PINS["base_builder_sha256"], "Public base builder changed")
    require(sha(HERE.parent / "verifast-26.10.patch") == PINS["base_patch_sha256"], "Public repair patch changed")
    require(sha(HERE / "native_projection_identity.patch") == PINS["projection_patch_sha256"], "Projection patch changed")
    base = a.existing_base.resolve() if a.existing_base else out / "base"
    if not a.existing_base: run("build_public_base", ["bash", HERE.parent / "build-verifast.sh", base])
    require(git(base / "source", "rev-parse", "HEAD") == PINS["base_release_commit"], "Wrong public release source")
    require(git(base / "source", "write-tree") == PINS["base_patched_tree"], "Wrong repaired source tree")
    require(not git(base / "source", "diff", "--name-only"), "Repaired working files differ from checked index")
    require(runtime_files(base / "source/bin") == PINS["runtime"], "Repaired runtime differs")
    source = out / "source"
    run("init_projection_source", ["git", "init", "--quiet", source])
    run("fetch_projection_base", ["git", "fetch", "--quiet", "--depth", "1", "https://github.com/tonygair/verifast.git", PINS["repaired_commit"]], source)
    run("checkout_projection_base", ["git", "checkout", "--quiet", "--detach", "FETCH_HEAD"], source)
    require(git(source, "rev-parse", "HEAD") == PINS["repaired_commit"], "Wrong repaired fork commit")
    run("apply_projection", ["git", "apply", "--index", HERE / "native_projection_identity.patch"], source)
    require(git(source, "write-tree") == PINS["projection_tree"], "Wrong projection source tree")
    require(not git(source, "diff", "--name-only"), "Projection working files differ from checked index")
    deps = base / "vfdeps-adf88dc"
    env.update({"OCAMLFIND_CONF": str(base / "findlib.conf"), "OCAMLLIB": str(deps / "lib/ocaml"),
                "OCAMLPATH": str(deps / "lib/ocaml"), "CAPNP_BIN": str(deps / "bin"), "CAPNP_INCLUDE": str(deps / "include"),
                "CAPNP_LIBS": str(deps / "lib"), "WITHOUT_LABLGTK": "yes", "LD_LIBRARY_PATH": str(deps / "lib")})
    env["PATH"] = str(base / "decoder/bin") + os.pathsep + str(deps / "bin") + os.pathsep + env.get("PATH", "")
    run("build_projection", ["make", "../bin/verifast"], source / "src")
    for name in ["refinement-checker", "vf-rust-mir-exporter"]:
        src, dst = base / "source/bin" / name, source / "bin" / name
        try: os.link(src, dst)
        except OSError: shutil.copy2(src, dst)
        require(sha(src) == sha(dst), "Linked dependency changed: " + name)
    require(runtime_files(source / "bin") == PINS["runtime"], "Projection runtime differs")
    require("native_projection_identity" in run("projection_cli", [source / "bin/verifast", "-help"]), "Projection CLI unavailable")
    record["rustup_home"] = subprocess.check_output(["rustup", "show", "home"], env=env, text=True).strip()
    record["cargo_home"] = env.get("CARGO_HOME", str(Path.home() / ".cargo"))
    record["verifast"] = {"source": str(source), "source_tree": PINS["projection_tree"], "bin": str(source / "bin"),
        "base": str(base), "runtime": PINS["runtime"], "binaries": {n: sha(source / "bin" / n) for n in ["verifast", "refinement-checker", "vf-rust-mir-exporter"]}}
    run("verifast_rust_version", ["rustc", "-vV"])

def build_kani(a, out, env, record, run):
    kani = a.existing_kani.resolve() if a.existing_kani else out / "kani_source"
    if not a.existing_kani:
        run("init_kani", ["git", "init", "--quiet", kani])
        run("fetch_kani", ["git", "fetch", "--quiet", "--depth", "1", "https://github.com/model-checking/kani.git", PINS["kani_commit"]], kani)
        run("checkout_kani", ["git", "checkout", "--quiet", "--detach", "FETCH_HEAD"], kani)
        run("kani_charon", ["git", "submodule", "update", "--init", "--recursive", "charon"], kani)
    require(git(kani, "rev-parse", "HEAD") == PINS["kani_commit"], "Wrong Kani source commit")
    require(git(kani / "charon", "rev-parse", "HEAD") == PINS["kani_charon_commit"], "Wrong Charon source commit")
    require(not git(kani, "status", "--porcelain"), "Kani source is modified")
    cbmc = a.existing_cbmc.resolve() if a.existing_cbmc else out / "cbmc"
    if not a.existing_cbmc:
        archive = out / "cbmc.deb"
        request = urllib.request.Request(PINS["cbmc_url"], headers={"User-Agent": "CH22-proof-build"})
        with urllib.request.urlopen(request, timeout=180) as incoming, archive.open("wb") as target:
            shutil.copyfileobj(incoming, target)
        require(sha(archive) == PINS["cbmc_sha256"], "CBMC package digest differs")
        run("extract_cbmc", ["dpkg-deb", "-x", archive, cbmc])
    require(run("cbmc_version", [cbmc / "usr/bin/cbmc", "--version"]).strip() == "6.11.0 (cbmc-6.11.0)", "Wrong CBMC version")
    run("kani_rust_toolchain", ["rustup", "toolchain", "install", "nightly-2026-11-21", "--no-self-update", "--profile", "minimal", "--component", "rustc-dev,rust-src,llvm-tools-preview,rustfmt"])
    ke = env.copy(); ke["RUSTUP_TOOLCHAIN"] = "nightly-2026-11-21"
    compiler = Path(subprocess.check_output(["rustup", "which", "rustc"], env=ke, text=True).strip())
    ke["LD_LIBRARY_PATH"] = str(compiler.parent.parent / "lib")
    ke["PATH"] = str(cbmc / "usr/bin") + os.pathsep + ke["PATH"]
    if not a.existing_kani: run("build_kani", ["cargo", "build-dev", "--release"], kani, ke)
    require(not git(kani, "status", "--porcelain"), "Kani source changed during build")
    record["kani"] = {"source": str(kani), "commit": PINS["kani_commit"], "compiler": str(compiler),
        "binaries": {n: sha(kani / "target/release" / n) for n in ["kani-driver", "kani-compiler"]},
        "sysroot": file_tree(kani / "target/kani"), "legacy_libs": file_tree(kani / "target/legacy-libs")}
    record["cbmc"] = {"root": str(cbmc), "binaries": {n: sha(cbmc / "usr/bin" / n) for n in ["cbmc", "goto-instrument", "goto-cc"]}}
    run("kani_version", [kani / "scripts/kani", "--version"], kani, ke)

if __name__ == "__main__": main()
