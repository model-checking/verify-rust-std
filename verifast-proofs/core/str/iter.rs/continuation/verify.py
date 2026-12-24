#!/usr/bin/env python3
"""Repository-bound continuation checks with fresh kernel and proof receipts."""
import argparse, json, os, re, shlex, shutil, subprocess, sys, time
from pathlib import Path
from build_tools import PINS, sha, require, git, runtime_files, file_tree
HERE = Path(__file__).resolve().parent
def checked_log(text, expected):
    count = expected["statements_per_full_run"]
    require(re.findall(r"0 errors found \((\d+) statements verified\)", text) == [str(count)], "Wrong statement count")
    bodies = {m.group(1) for line in text.splitlines() if (m := re.search(r"Verifying function '(.*)'$", line))}
    prototypes = {m.group(1) for line in text.splitlines() if (m := re.search(r"Function '(.*)': Function prototype implementation check$", line))}
    coverage = {}
    for kind, names in expected.items():
        if kind == "statements_per_full_run": continue
        found = prototypes if kind == "required_typed_prototypes" else bodies
        require(isinstance(names, list) and set(names) <= found, "Missing checked " + kind)
        coverage[kind] = {name: True for name in names}
    return {"statements": count, "coverage": coverage}
def runtime_origin(text, directory):
    paths = set(re.findall(r"(/[^\n]*?/rust/[^\n()]*\.rsspec)\(\d+", text))
    require(paths and all(Path(p).resolve().is_relative_to((directory / "rust").resolve()) for p in paths), "Wrong runtime import origin")
    return sorted(paths)
def source_checks(profile):
    for relative, expected in profile["source_files"].items(): require(sha(HERE / relative) == expected, "Changed profile input: " + relative)
    repo = next((p for p in HERE.parents if (p / "library/core/src/str/iter.rs").is_file()), None)
    require(repo is not None, "Run inside verify-rust-std repository")
    native = repo / "library/core/src/str/iter.rs"
    require(sha(native) == profile["native_iter_sha256"], "Repository iter.rs changed")
    require(native.read_bytes() == (HERE / "candidate/proof/original/str/iter.rs").read_bytes(), "Original differs from repository native iter.rs")
    require(sha(repo / "library/core/src/str/pattern.rs") == profile["native_pattern_sha256"], "Repository Pattern source changed")
    return {"repository": str(repo), "head": git(repo, "rev-parse", "HEAD"), "native_iter_sha256": sha(native)}
def tools_check(record):
    require(record["status"] == "PASS_PINNED_TOOLS_BUILT" and record["pins_sha256"] == sha(HERE / "TOOL_SOURCE_PINS.json"), "Invalid tool build")
    vf = record["verifast"]; source = Path(vf["source"]); directory = Path(vf["bin"])
    require(git(source, "write-tree") == PINS["projection_tree"] and not git(source, "diff", "--name-only"), "Verifier source changed")
    require(runtime_files(directory) == PINS["runtime"], "Verifier runtime changed")
    for name, value in vf["binaries"].items(): require(sha(directory / name) == value, "Verifier binary changed")
    ks = Path(record["kani"]["source"])
    require(git(ks, "rev-parse", "HEAD") == PINS["kani_commit"] and not git(ks, "status", "--porcelain"), "Kani source changed")
    for name, value in record["kani"]["binaries"].items(): require(sha(ks / "target/release" / name) == value, "Kani binary changed")
    require(file_tree(ks / "target/kani") == record["kani"]["sysroot"], "Kani sysroot changed")
    require(file_tree(ks / "target/legacy-libs") == record["kani"]["legacy_libs"], "Kani legacy libraries changed")
    for name, value in record["cbmc"]["binaries"].items(): require(sha(Path(record["cbmc"]["root"]) / "usr/bin" / name) == value, "CBMC binary changed")
def main():
    ap = argparse.ArgumentParser(description=__doc__); ap.add_argument("--tools", type=Path); ap.add_argument("--output", type=Path); ap.add_argument("--source-only", action="store_true")
    a = ap.parse_args(); profile = json.loads((HERE / "PROFILE.json").read_text()); identity = source_checks(profile)
    if a.source_only: print("PASS_NATIVE_SOURCE_BINDING"); return
    require(a.tools and a.output, "Supply --tools and --output")
    out = a.output.resolve(); require(not out.exists(), "Use a fresh output directory"); out.mkdir(parents=True)
    tools = json.loads((a.tools.resolve() / "TOOLS.json").read_text()); tools_check(tools)
    env = os.environ.copy(); env.update(RUSTUP_HOME=tools["rustup_home"], CARGO_HOME=tools["cargo_home"], RUSTUP_TOOLCHAIN="nightly-2026-09-25")
    env["PATH"] = str(Path(tools["cargo_home"]) / "bin") + os.pathsep + env.get("PATH", "")
    env["LD_LIBRARY_PATH"] = str(Path(tools["verifast"]["base"]) / "vfdeps-adf88dc/lib")
    record = {"status": "RUNNING", "source": identity, "profile_sha256": sha(HERE / "PROFILE.json"), "tools_receipt_sha256": sha(a.tools / "TOOLS.json"),
              "commands": [], "results": {}, "challenge_acceptance_claim": False}
    def save():
        tmp = out / "RECEIPT.tmp"; tmp.write_text(json.dumps(record, indent=2) + "\n"); tmp.replace(out / "RECEIPT.json")
    def run(name, cmd, cwd=None, command_env=None):
        cmd = [str(x) for x in cmd]; log = out / (name + ".log"); start = time.monotonic()
        with log.open("wb") as f:
            try: p = subprocess.run(cmd, cwd=cwd or out, env=command_env or env, stdout=f, stderr=subprocess.STDOUT, timeout=600)
            except subprocess.TimeoutExpired: f.write(b"\nRUNNER_TIMEOUT\n"); p = subprocess.CompletedProcess(cmd, 124)
        record["commands"].append({"name": name, "command": cmd, "cwd": str(cwd or out), "exit_code": p.returncode,
                                    "seconds": time.monotonic()-start, "log_sha256": sha(log)})
        save(); require(p.returncode == 0, name + " failed; inspect retained log")
        return log.read_text(errors="replace")
    try:
        execute(profile, tools, env, out, record, run, save)
        source_checks(profile); tools_check(tools)
        for path, digest in profile["source_files"].items(): require(sha(out / "source" / path) == digest, "Executed input changed")
        record["status"] = "PASS_REPOSITORY_CONTINUATION"; save(); print(record["status"])
    except Exception as error:
        record["status"] = "FAILED"; record["failure"] = str(error); save(); raise
def execute(profile, tools, env, out, record, run, save):
    staged = out / "source"
    for path in profile["source_files"]:
        target = staged / path; target.parent.mkdir(parents=True, exist_ok=True); shutil.copy2(HERE / path, target)
    candidate = staged / "candidate"; binary = Path(tools["verifast"]["bin"])
    run("projection_controls", [sys.executable, HERE / "frontend_controls/check.py", "--verifast", binary / "verifast", "--output", out / "projection_controls"])
    controls = json.loads((out / "projection_controls/SUMMARY.json").read_text())
    require(controls["matched"] == controls["total"] == 17, "Projection regression failed"); record["results"]["projection_controls"] = controls
    kernel = out / "kernel"; kernel.mkdir(); native = kernel / "sum32_fresh_native.rs"; shutil.copy2(candidate / "kernel/sum32_fresh_native.rs", native)
    ke = env.copy(); ke["RUSTUP_TOOLCHAIN"] = "nightly-2026-11-21"; ke["RUSTFLAGS"] = "--edition=2024"
    ke["LD_LIBRARY_PATH"] = str(Path(tools["kani"]["compiler"]).parent.parent / "lib")
    ke["PATH"] = str(Path(tools["cbmc"]["root"]) / "usr/bin") + os.pathsep + ke["PATH"]
    text = run("fresh_kernel", [Path(tools["kani"]["source"]) / "scripts/kani", native, "-Z", "unstable-options", "-Z", "valid-value-checks", "--output-format=terse", "--jobs=1", "--harness-timeout", "240s", "--cbmc-args", "--object-bits", "12"], kernel, ke)
    require(text.count("VERIFICATION:- SUCCESSFUL") == 2, "Both native kernel harnesses must pass")
    kr = {"source_sha256": sha(native), "exit_code": 0, "kani_source_commit": PINS["kani_commit"], "harnesses_passed": 2, "checks": "Default checks plus valid-value-checks; fixed32 unwind34"}
    (kernel / "RECEIPT.json").write_text(json.dumps(kr, indent=2) + "\n"); record["results"]["fresh_kernel"] = kr; save()
    support = out / "support"; support.mkdir()
    run("compile_safety", ["rustc", "--crate-type=proc-macro", "--crate-name=safety", "--out-dir", support, candidate / "support/safety.rs"])
    safety = support / "libsafety.so"; pattern = support / "libch22_pattern.rlib"
    run("compile_pattern", ["rustc", "--edition=2024", "--crate-type=rlib", "--crate-name=ch22_pattern", "--extern", "safety="+str(safety), "-o", pattern, candidate / "pattern_crate/lib.rs"])
    compiled = {"safety": sha(safety), "pattern": sha(pattern)}; record["compiled_inputs"] = compiled
    run("proof_controls", [sys.executable, staged / "proof_controls/check.py", "--verifast", binary / "verifast", "--candidate", candidate,
                            "--clients", staged / "clients", "--safety", safety, "--pattern", pattern, "--output", out / "proof_controls"])
    rejection = json.loads((out / "proof_controls/SUMMARY.json").read_text())
    require(rejection["status"] == "PASS" and rejection["matched"] == rejection["total"] == 3, "Proof controls failed")
    record["results"]["proof_controls"] = rejection; save()
    def rust_args(debug):
        return shlex.join(["--edition", "2024", "-C", "target-feature=-neon", "-C", "panic=unwind", "-C", "debug-assertions="+debug,
                           "--extern", "safety="+str(safety), "--extern", "ch22_pattern="+str(pattern), "-L", "dependency="+str(support)])
    gates = [{"name": "main", "root": "candidate/proof", "entry": "verified/lib.rs", "coverage": "candidate/EXPECTED_COVERAGE.json"}] + profile["supplemental_gates"]
    for gate in gates:
        expected = json.loads((staged / gate["coverage"]).read_text())
        for debug in ["on", "off"]:
            name = gate["name"]+"_"+debug
            text = run(name, [binary / "verifast", "-verbose", "1", "-rustc_args", rust_args(debug), "-extern_spec", "ch22_pattern="+str(candidate / "pattern.rsspec"),
                             "-skip_specless_fns", "-allow_assume", "-track_ref_mut", "-native_projection_identity", gate["entry"]], staged / gate["root"])
            result = checked_log(text, expected); result["actual_runtime_imports"] = runtime_origin(text, binary); record["results"][name] = result; save()
    normalized = out / "normalized"
    run("kernel_normalization", [sys.executable, candidate / "normalize_bridge.py", "--source", candidate / "proof", "--out", normalized,
                                 "--receipt", out / "KERNEL_NORMALIZATION.json", "--native-source", native, "--native-receipt", kernel / "RECEIPT.json"])
    run("macro_normalization", [sys.executable, candidate / "normalize_macros.py", "--tree", normalized, "--receipt", out / "DE_MACRO_NORMALIZATION.json"])
    require(sha(normalized / "verified/str/iter.rs") == profile["normalized_iter_sha256"], "Normalized source differs")
    expected_normalized = {str(p.relative_to(candidate / "proof")): sha(p) for p in (candidate / "proof").rglob("*.rs")}
    expected_normalized["verified/str/iter.rs"] = profile["normalized_iter_sha256"]
    for debug in ["on", "off"]:
        text = run("refinement_"+debug, [binary / "refinement-checker", "--rustc-args", rust_args(debug), "original/lib.rs", "verified/lib.rs"], normalized)
        require("No refinement errors found" in text, "Missing normalized refinement success"); record["results"]["refinement_"+debug] = "PASS"
    for path, digest in expected_normalized.items(): require(sha(normalized / path) == digest, "Executed normalized source changed")
    require(sha(safety) == compiled["safety"] and sha(pattern) == compiled["pattern"], "Compiled dependencies changed")
    require(sha(native) == kr["source_sha256"], "Kernel source changed during execution")

if __name__ == "__main__": main()
