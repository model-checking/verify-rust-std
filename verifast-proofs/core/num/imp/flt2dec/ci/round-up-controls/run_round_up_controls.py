#!/usr/bin/env python3
"""Replay eleven exact frozen controls and two separate positive baseline checks.

Supply the complete final runtime and compiler roots and a fresh output folder.
Only Python's standard library is needed; no workspace-specific path is used.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
CONTROLS_SHA256 = "bace485f135092403938185464b3071b182b8a1a721f03f1a100cb516437e938"
RUSTC_ARGS = ("--edition 2024 -C target-feature=-neon "
              "--target aarch64-unknown-linux-gnu -C panic=unwind "
              "-C debug-assertions=off -C overflow-checks=off")


def sha(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for data in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(data)
    return digest.hexdigest()


def member(root, name):
    rel = Path(name)
    if rel.is_absolute() or ".." in rel.parts:
        raise ValueError("Manifest path must be relative: " + name)
    return root / rel


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runtime-root", "--runtime", required=True, type=Path)
    parser.add_argument("--compiler-root", "--toolchain-root", required=True, type=Path)
    parser.add_argument("--fixtures-root", type=Path, default=HERE / "fixtures")
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--timeout-seconds", type=int, default=60)
    args = parser.parse_args()
    runtime = args.runtime_root.expanduser().resolve()
    compiler = args.compiler_root.expanduser().resolve()
    fixtures = args.fixtures_root.expanduser().resolve()
    out = args.out.expanduser().resolve()
    if out.exists():
        parser.error("Output directory must be fresh")
    if any(out == root or root in out.parents for root in (runtime, compiler, fixtures)):
        parser.error("Output must be outside runtime, compiler, and fixture roots")
    if args.timeout_seconds < 1:
        parser.error("Timeout must be positive")
    manifest_path = HERE / "controls_manifest.json"
    environment_path = HERE / "environment_manifest.json"
    if sha(manifest_path) != CONTROLS_SHA256:
        parser.error("Frozen control manifest hash differs")
    manifest = json.loads(manifest_path.read_text())
    if sha(environment_path) != manifest["environment_manifest_sha256"]:
        parser.error("Pinned environment manifest hash differs")
    environment = json.loads(environment_path.read_text())
    cases = manifest["cases"]
    if len(cases) != 11 or sum(case["positive"] for case in cases) != 1:
        parser.error("Frozen control set differs")
    if len(environment["runtime_files_sha256"]) != 113 or len(environment["compiler_files_sha256"]) != 3395:
        parser.error("Environment identity closure differs")
    fixture_hashes = {}
    for item in [manifest["positive_baseline"], *cases]:
        for fixture in item["fixtures"].values():
            old = fixture_hashes.setdefault(fixture["path"], fixture["sha256"])
            if old != fixture["sha256"]:
                parser.error("Conflicting fixture identity")
    runner_sha256 = sha(Path(__file__).resolve())

    def fingerprint():
        snapshot, errors = {}, []
        groups = [
            ("runtime", runtime, environment["runtime_files_sha256"]),
            ("compiler", compiler, environment["compiler_files_sha256"]),
            ("fixtures", fixtures, fixture_hashes),
            ("runner", HERE, {Path(__file__).name: runner_sha256,
                               manifest_path.name: CONTROLS_SHA256,
                               environment_path.name: manifest["environment_manifest_sha256"]}),
        ]
        for group, root, expected in groups:
            values = {}
            for name, digest in sorted(expected.items()):
                try:
                    actual = sha(member(root, name))
                except OSError as error:
                    actual = None
                    errors.append({"group": group, "path": name, "error": str(error)})
                values[name] = actual
                if actual != digest:
                    errors.append({"group": group, "path": name,
                                   "expected_sha256": digest, "actual_sha256": actual})
            snapshot[group] = values
        return snapshot, errors

    before, errors = fingerprint()
    out.mkdir(parents=True, exist_ok=False)
    write_json(out / "preflight.json", {
        "status": "PASS" if not errors else "FAILED", "errors": errors,
        "runtime_root": str(runtime), "compiler_root": str(compiler),
        "fixtures_root": str(fixtures), "snapshot": before,
    })
    if errors:
        print("Pinned runtime/compiler/fixture validation failed; no native tool was executed", file=sys.stderr)
        return 2
    env = os.environ.copy()
    cleared = ["CAMLRUNPARAM", "CAML_LD_LIBRARY_PATH", "RUSTFLAGS",
               "CARGO_ENCODED_RUSTFLAGS", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"]
    for name in cleared:
        env.pop(name, None)
    overrides = {
        "RUSTUP_TOOLCHAIN": "nightly-2026-09-25", "RUSTUP_AUTO_INSTALL": "0",
        "CARGO_HOME": str(compiler / "cargo"), "RUSTUP_HOME": str(compiler / "rustup"),
        "LD_LIBRARY_PATH": str(compiler / "vfdeps-adf88dc/lib"),
        "OCAMLRUNPARAM": "o=20,v=0x400",
    }
    env.update(overrides)
    env["PATH"] = str(compiler / "cargo/bin") + os.pathsep + env.get("PATH", "")
    limits = {name: list(resource.getrlimit(getattr(resource, name)))
              for name in ("RLIMIT_AS", "RLIMIT_DATA", "RLIMIT_CPU")}

    def run_case(case, category):
        case_out = out / case["name"]
        case_out.mkdir()
        copies = {}
        for role, fixture in case["fixtures"].items():
            source = member(fixtures, fixture["path"])
            dest = case_out / (role + ".rs")
            shutil.copyfile(source, dest)
            if sha(dest) != fixture["sha256"]:
                raise ValueError("Fixture changed while copying: " + fixture["path"])
            copies[role] = dest
        if case["mode"] == "verify":
            command = [str(runtime / "verifast"), "-wrapping_arithmetic", "-rustc_args",
                       RUSTC_ARGS, "-allow_dead_code", str(copies["candidate"])]
        elif case["mode"] == "refinement":
            command = [str(runtime / "refinement-checker"), "--rustc-args", RUSTC_ARGS,
                       str(copies["original"]), str(copies["candidate"])]
        else:
            raise ValueError("Unknown control mode")
        start = time.monotonic()
        timed_out = False
        try:
            run = subprocess.run(command, cwd=case_out, env=env, capture_output=True,
                                 timeout=args.timeout_seconds)
            code, stdout, stderr = run.returncode, run.stdout, run.stderr
        except subprocess.TimeoutExpired as error:
            timed_out = True
            code, stdout, stderr = 124, error.stdout or b"", error.stderr or b""
        except OSError as error:
            code, stdout, stderr = 126, b"", str(error).encode()
        duration = time.monotonic() - start
        (case_out / "stdout").write_bytes(stdout)
        (case_out / "stderr").write_bytes(stderr)
        combined = (stdout + b"\n" + stderr).decode(errors="replace")
        diagnostics = {marker: marker in combined for marker in case["expected_diagnostics_all"]}
        count = re.search(r"0 errors found \((\d+) statements verified\)", combined)
        statements = int(count.group(1)) if count else None
        copied_inputs_unchanged = all(sha(copies[role]) == fixture["sha256"]
                                     for role, fixture in case["fixtures"].items())
        accepted = (code == case["expected_exit_code"] and all(diagnostics.values())
                    and copied_inputs_unchanged and not timed_out)
        if "expected_statements" in case:
            accepted = accepted and statements == case["expected_statements"]
        receipt = {
            "name": case["name"], "category": category, "mode": case["mode"],
            "command": command, "cwd": str(case_out), "exit_code": code,
            "expected_exit_code": case["expected_exit_code"], "seconds": duration,
            "verified_statements": statements, "diagnostic_matches": diagnostics,
            "expected_outcome": accepted, "timed_out": timed_out,
            "fixtures": case["fixtures"], "copied_inputs_unchanged": copied_inputs_unchanged,
            "stdout_sha256": sha(case_out / "stdout"), "stderr_sha256": sha(case_out / "stderr"),
            "max_child_rss_kib_so_far": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
        }
        write_json(case_out / "receipt.json", receipt)
        print(json.dumps({key: receipt[key] for key in
                          ("name", "exit_code", "verified_statements", "expected_outcome")}), flush=True)
        return receipt

    baseline = manifest["positive_baseline"]
    baseline_results = []
    for mode, marker in [("verify", baseline["verification_diagnostic"]),
                         ("refinement", baseline["comparison_diagnostic"])]:
        case = {"name": "positive_baseline_" + mode, "mode": mode,
                "fixtures": baseline["fixtures"], "expected_exit_code": 0,
                "expected_diagnostics_all": [marker]}
        if mode == "verify":
            case["expected_statements"] = baseline["verify_statements"]
        baseline_results.append(run_case(case, "separate_positive_baseline"))
    results = [run_case(case, "frozen_control") for case in cases]
    after, post_errors = fingerprint()
    unchanged = before == after and not post_errors
    passed = unchanged and all(item["expected_outcome"] for item in baseline_results + results)
    report = {
        "status": "PASS_FINAL_PROFILE_ROUND_UP_CONTROLS" if passed else "FAILED_FINAL_PROFILE_ROUND_UP_CONTROLS",
        "frozen_control_count": 11, "positive_controls": 1, "negative_controls": 10,
        "matched_control_count": sum(item["expected_outcome"] for item in results),
        "separate_positive_baseline_checks": baseline_results, "results": results,
        "inputs_unchanged": unchanged, "post_validation_errors": post_errors,
        "runner_sha256": runner_sha256, "control_manifest_sha256": CONTROLS_SHA256,
        "environment_manifest_sha256": manifest["environment_manifest_sha256"],
        "frozen_control_audit_sha256": manifest["frozen_control_audit_sha256"],
        "runtime_root": str(runtime), "compiler_root": str(compiler),
        "runtime_identity_count": 113, "compiler_identity_count": 3395,
        "runtime_model_sha256": environment["runtime_files_sha256"]["rust/std/lib.rsspec"],
        "exporter_sha256": environment["runtime_files_sha256"]["vf-rust-mir-exporter"],
        "environment_overrides": overrides, "cleared_environment_names": cleared,
        "runner_limits_inherited_by_children": limits,
        "peak_child_rss_kib": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
        "scope": manifest["scope"],
        "signature_rejection_note": "Three exact exit-2 function-signature diagnostics are required; they are not described as exit-1 proof errors.",
    }
    write_json(out / "result.json", report)
    print(json.dumps({key: report[key] for key in
                      ("status", "matched_control_count", "inputs_unchanged", "peak_child_rss_kib")}), flush=True)
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
