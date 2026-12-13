#!/usr/bin/env python3
"""Private fail-closed CH28 V5 source-built-tool proof/control gate.

This proposal is outside the staged PR. It never substitutes built binaries into
the frozen prebuilt selection. The only dynamic identities are the three tools
named by a checked source-build receipt; all proof/model/compiler/control bytes
remain fixed. No network operation is performed by this script.
"""

from __future__ import annotations

import argparse
import copy
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time


PROOF_REL = Path("verifast-proofs/core/num/imp/flt2dec")
PIN = {
    "selection": "fe41f56f6db8ba96d0f42f8245519bd0ef1d6ec8658a3e0b13402388c460831d",
    "promoted": "2ca5702d07f16ccdb4b6a0f86b3108491a0c50de7063be3eb5e9e788ae8e1288",
    "runner": "a41b9a99b889f4c5057533b33e0bfd7bc4e77b56087fc29a646da7356e7d1a23",
    "builder": "c01e5b0910436adccfd5bad6b04eaf4e41553d4e44deb26488fd061f4aa8b6e8",
    "reconstructor": "cd2f1873cbb53d6d7f0db384c0e3092aafc624abede22e084c29ee906b94d62e",
    "final_manifest_v2": "a949d0ca9011477a57fec53fa2f7df52faaa39c69a007f337696579682bb1489",
    "source_audit": "0a82ee7519beb79bf7fa3f602138cadae08e0cbf5a841583516d286cdfb9ac73",
    "round_runner": "bb8c7b953a64b98759107c9381677a77c499e7ed3d28282ac1939d2f03306c3a",
    "round_manifest": "bace485f135092403938185464b3071b182b8a1a721f03f1a100cb516437e938",
    "round_environment": "ef347525e14423582e3ad0e7effb02f2a7843c1d128c680654a82992455df9e5",
    "decoder_lock": "98d79ae020574b6e88b01062455a70fd5ad2d0a6daa342a1addfda343ccafccf",
    "decoder_commit": "2d6606d9b59cd0c88a66729f3f076c10c0c8e0b2",
    "libz3": "1837668dc531d14b3a4fffc0b690b77929d29c41868f98a89686f5ff64da95ea",
    "v4_exporter": "a332468cbc06e775b89542f13e87196d4f82b93b65e943a61d94f0b71d34284e",
    "base_commit": "c4b40d56ae6268422b56c8c5ab66d0aded177dc0",
    "base_tree": "0a762c5a1ca65dfcd316364892109b59fcaa6566",
    "base_archive": "7c6dc92828de97142b519359b24a19f0e6ffa1b160d4d29c3c1e4cb65ba78dd6",
    "vfdeps_manifest": "49f9310cd57eb1071955fd1dec6ed897d57c410e75d4d97e5fc851039e7daf45",
    "cargo_cache_manifest": "a3c13b14694128a5a95079d1e56a0fec5e8fe69a86c6047f7dc49fb630de5ced",
    "compiler_manifest": "4540aeea03680c5e24914d623f75264b9ea683168895c3cc130222ffcab0d141",
    "cargo_executable": "c64b770e3da94247eb299385d55455c22443ba0f150b87f1417f090f7c25245b",
    "v2_patch": "1b656f48db0b0a9a44e7bc895956929f03b9b1094307a0c7fe6507e63aa7c418",
    "v4_patch": "6b3257e14d35e9f245dcb1757b28e1542c98ec26da2abf3b1f128ff8797b3c54",
}
TOOLS = ("verifast", "refinement-checker", "vf-rust-mir-exporter")
NEGATIVE_DIAGNOSTICS = {
    "call_cleanup_omitted": "Unwind actions or inlined caller unwind routes do not match",
    "drop_cleanup_omitted": "Terminator kinds do not match",
    "assert_cleanup_omitted": "Unwind actions or inlined caller unwind routes do not match",
    "nested_wrapper_cleanup_omitted": "Unwind actions or inlined caller unwind routes do not match",
    "wrong_native_mutation": "The constants ScalarInt U64Value 1",
    "wrong_reference_operand": "The addresses being dereferenced are not equal",
    "wrong_callback": "The values of the 0'th operand",
}
RUST_ARGS = ("--edition 2024 -C target-feature=-neon --target aarch64-unknown-linux-gnu "
             "-C panic=unwind -C debug-assertions=off -C overflow-checks=off")


def sha(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def checked(path: Path, expected: str, label: str, *, allow_symlink: bool = False) -> str:
    if not path.is_file() or (path.is_symlink() and not allow_symlink):
        raise ValueError(f"Missing/nonregular {label}: {path}")
    actual = sha(path)
    if actual != expected:
        raise ValueError(f"{label} hash mismatch: {actual} != {expected}")
    return actual


def read(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def write(path: Path, value: dict) -> None:
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def member(root: Path, relative: str) -> Path:
    rel = Path(relative)
    if rel.is_absolute() or ".." in rel.parts or not relative:
        raise ValueError(f"Unsafe manifest path: {relative}")
    path = root / rel
    if not path.resolve().is_relative_to(root.resolve()):
        raise ValueError(f"Manifest path escapes root: {relative}")
    return path


def verify_map(root: Path, expected: dict[str, str], label: str) -> None:
    for relative, digest in expected.items():
        checked(member(root, relative), digest, f"{label}/{relative}", allow_symlink=True)


def import_pinned_runner(proof: Path):
    path = proof / "replay/run_promoted.py"
    checked(path, PIN["runner"], "selected runner")
    spec = importlib.util.spec_from_file_location("ch28_selected_runner_for_fixed_validation", path)
    if spec is None or spec.loader is None:
        raise ValueError("Cannot import pinned selected runner")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def build_provenance(args, proof: Path, selected: dict) -> dict:
    addon = proof / "tool-source-v5"
    checked(addon / "reconstruct_source.py", PIN["reconstructor"], "source reconstructor")
    checked(addon / "build/rebuild_complete_readonly_mut_v1.py", PIN["builder"], "tool builder")
    final_path = addon / "manifests/FINAL_SOURCE_FILE_MANIFEST.json"
    checked(final_path, PIN["final_manifest_v2"], "V2 final source manifest")
    final = read(final_path)
    final["src/rust_frontend/vf_mir_exporter/src/lib.rs"] = PIN["v4_exporter"]
    if len(final) != 3752:
        raise ValueError("Wrong V4 source-file count")

    recon = args.source_reconstruction_root
    recon_receipt_path = recon / "SOURCE_RECONSTRUCTION_RECEIPT.json"
    recon_receipt = read(recon_receipt_path)
    if (recon_receipt.get("status") != "PASS_EXACT_V3_V2_V4_SOURCE_RECONSTRUCTION"
            or recon_receipt.get("base_commit") != PIN["base_commit"]
            or recon_receipt.get("base_tree") != PIN["base_tree"]
            or recon_receipt.get("base_tar_sha256") != PIN["base_archive"]
            or recon_receipt.get("final_source_files") != 3752):
        raise ValueError("Source reconstruction receipt identity mismatch")
    if read(recon / "FINAL_SOURCE_MANIFEST_V4.json") != final:
        raise ValueError("Reconstructed final manifest differs from staged V4 source")
    verify_map(recon / "source", final, "reconstructed source")

    build = args.source_build_root
    build_receipt_path = build / "BUILD_RECEIPT.json"
    receipt = read(build_receipt_path)
    runs = receipt.get("runs", [])
    if (receipt.get("status") != "BUILT"
            or receipt.get("source_inputs_unchanged") is not True
            or [item.get("name") for item in runs] != ["ocaml", "exporter"]
            or any(item.get("exit_code") != 0 for item in runs)
            or set(receipt.get("binary_sha256", {})) != set(TOOLS)):
        raise ValueError("Incomplete or failed source-build receipt")
    if read(build / "FINAL_SOURCE_MANIFEST_WITH_READONLY_REPAIR.json") != final:
        raise ValueError("Built-source manifest differs from staged V4 source")
    preparation = read(build / "SOURCE_PREPARATION.json")
    if (preparation.get("base_commit") != PIN["base_commit"]
            or preparation.get("final_source_files") != 3752
            or preparation.get("base_archive_sha256") != PIN["base_archive"]
            or preparation.get("patch_sha256") != PIN["v2_patch"]
            or preparation.get("readonly_mut_patch_sha256") != PIN["v4_patch"]
            or preparation.get("semantic_compatibility_patches") is not False):
        raise ValueError("Built-source preparation receipt mismatch")
    commands = read(build / "BUILD_COMMANDS.json")
    expected_commands = [
        ["ocaml", ["make", "-C", str(build / "source/src"),
                   "../bin/verifast", "../bin/refinement-checker"]],
        ["exporter", [str(args.cargo_executable), "build", "--offline", "--locked",
                      "--manifest-path", str(build / "source/src/rust_frontend/vf_mir_exporter/Cargo.toml")]],
    ]
    if (commands.get("commands") != expected_commands
            or [(item.get("name"), item.get("command")) for item in runs]
            != [(name, command) for name, command in expected_commands]):
        raise ValueError("Build commands differ from the pinned recipe")
    overrides = commands.get("environment_overrides", {})
    rustc = args.compiler_root / "rustup/toolchains/nightly-2026-09-25-x86_64-unknown-linux-gnu/bin/rustc"
    if (overrides.get("RUSTC") != str(rustc)
            or overrides.get("CARGO_HOME") != str(build / "cargo_home")
            or overrides.get("CARGO_NET_OFFLINE") != "true"
            or overrides.get("PATH", "").split(os.pathsep)[0] != str(args.decoder_executable.parent)
            or overrides.get("CAPNP_BIN") != str(args.vfdeps_root / "bin")):
        raise ValueError("Build environment differs from pinned inputs")
    verify_map(build / "source", final, "built source")
    binaries = {}
    actual_bin_names = {path.name for path in (build / "bin").iterdir() if path.is_file()}
    if actual_bin_names != set(TOOLS):
        raise ValueError(f"Unexpected source-build binary set: {actual_bin_names}")
    for name in TOOLS:
        binaries[name] = checked(build / "bin" / name, receipt["binary_sha256"][name],
                                 f"source-built {name}")

    git_head = subprocess.check_output(
        ["git", "-C", str(args.decoder_source_root), "rev-parse", "HEAD"], text=True
    ).strip()
    if git_head != PIN["decoder_commit"]:
        raise ValueError("Decoder source commit differs")
    checked(args.decoder_source_root / "Cargo.lock", PIN["decoder_lock"], "decoder lockfile")
    if not args.decoder_executable.is_file() or args.decoder_executable.is_symlink():
        raise ValueError("Decoder executable missing or nonregular")
    decoder_sha = sha(args.decoder_executable)
    base_ids = read(addon / "manifests/dependencies/DEPENDENCY_IDENTITIES_V5_DECODER_RESELECTED.json")
    kit_ids = read(args.build_kit / "dependencies/DEPENDENCY_IDENTITIES.json")
    expected_ids = copy.deepcopy(base_ids)
    expected_ids["decoder"]["executable_sha256"] = decoder_sha
    if kit_ids != expected_ids or kit_ids["decoder"]["commit"] != PIN["decoder_commit"]:
        raise ValueError("Build kit differs beyond the one decoder identity")
    reselection = read(args.decoder_reselection_receipt)
    if reselection.get("schema") == "ch28.ci-decoder-reselection.v1":
        if (reselection.get("source_commit") != PIN["decoder_commit"]
                or reselection.get("observed_decoder_sha256") != decoder_sha
                or reselection.get("previous_decoder_sha256") != base_ids["decoder"]["executable_sha256"]
                or reselection.get("changed_json_fields") != ["decoder.executable_sha256"]
                or reselection.get("historical_binary_identity_claimed") is not False):
            raise ValueError("CI decoder-reselection receipt mismatch")
    elif reselection.get("schema") == "ch28.private-decoder-dependency-reselection.v1":
        if (reselection.get("status") != "PASS_DECODER_IDENTITY_RESELECTED_IN_COPY_ONLY"
                or reselection.get("candidate_decoder_sha256") != decoder_sha
                or reselection.get("other_source_kit_files_byte_identical") is not True):
            raise ValueError("Private decoder-reselection receipt mismatch")
    else:
        raise ValueError("Unknown decoder-reselection receipt schema")
    return {
        "source_reconstruction_receipt_sha256": sha(recon_receipt_path),
        "build_receipt_sha256": sha(build_receipt_path),
        "decoder_reselection_receipt_sha256": sha(args.decoder_reselection_receipt),
        "decoder_source_commit": git_head,
        "decoder_executable_sha256": decoder_sha,
        "binary_sha256": binaries,
        "source_file_count": len(final),
        "binary_bit_identity_with_prebuilt": {
            name: binaries[name] == selected["external_runtime_binaries_sha256"][name]
            for name in TOOLS
        },
    }


def fingerprint(repo: Path, proof: Path, build: Path, compiler: Path,
                decoder: Path, selection: dict, binaries: dict) -> dict:
    rows = {
        "selection": sha(proof / "selection.json"),
        "promoted_selection": sha(proof / "promoted-selection.json"),
        "candidate": sha(proof / selection["candidate"]),
        "original": sha(proof / selection["original"]),
        "native": {entry["path"]: sha(repo / entry["path"]) for entry in selection["native_sources"]},
        "models": {name: sha(proof / selection["runtime_models"] / name)
                   for name in selection["runtime_model_files_sha256"]},
        "compiler": {name: sha(compiler / name) for name in selection["toolchain_files_sha256"]},
        "built_binaries": {name: sha(build / "bin" / name) for name in TOOLS},
        "decoder": sha(decoder),
    }
    if rows["selection"] != PIN["selection"] or rows["promoted_selection"] != PIN["promoted"]:
        raise ValueError("Selection drift")
    if any(rows["built_binaries"][name] != binaries[name] for name in TOOLS):
        raise ValueError("Built binary drift")
    if rows["compiler"] != selection["toolchain_files_sha256"]:
        raise ValueError("Compiler closure drift")
    if rows["models"] != selection["runtime_model_files_sha256"]:
        raise ValueError("Model closure drift")
    return rows


def native_run(command: list[str], cwd: Path, env: dict, prefix: Path,
               timeout: int) -> dict:
    started = time.monotonic()
    try:
        result = subprocess.run(command, cwd=cwd, env=env, capture_output=True,
                                timeout=timeout, check=False)
        code, stdout, stderr, timed_out = result.returncode, result.stdout, result.stderr, False
    except subprocess.TimeoutExpired as error:
        code, stdout, stderr, timed_out = 124, error.stdout or b"", error.stderr or b"", True
    except OSError as error:
        code, stdout, stderr, timed_out = 126, b"", str(error).encode(), False
    prefix.with_suffix(".stdout").write_bytes(stdout)
    prefix.with_suffix(".stderr").write_bytes(stderr)
    return {"command": command, "exit_code": code, "timed_out": timed_out,
            "seconds": time.monotonic() - started,
            "stdout_sha256": sha(prefix.with_suffix(".stdout")),
            "stderr_sha256": sha(prefix.with_suffix(".stderr")),
            "stdout": stdout.decode(errors="replace"),
            "stderr": stderr.decode(errors="replace")}


def environment(compiler: Path) -> dict:
    env = os.environ.copy()
    for name in ("CAMLRUNPARAM", "CAML_LD_LIBRARY_PATH", "RUSTFLAGS",
                 "CARGO_ENCODED_RUSTFLAGS", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(name, None)
    env.update(RUSTUP_TOOLCHAIN="nightly-2026-09-25", RUSTUP_AUTO_INSTALL="0",
               CARGO_NET_OFFLINE="true", CARGO_HOME=str(compiler / "cargo"),
               RUSTUP_HOME=str(compiler / "rustup"),
               LD_LIBRARY_PATH=str(compiler / "vfdeps-adf88dc/lib"),
               OCAMLRUNPARAM="o=50,v=0x400")
    env["PATH"] = str(compiler / "cargo/bin") + os.pathsep + env.get("PATH", "")
    return env


def source_controls(proof: Path, runtime: Path, env: dict, output: Path) -> dict:
    audit_path = proof / "audit/normalize-to/source-control-expectations.json"
    checked(audit_path, PIN["source_audit"], "source-control audit")
    cases = read(audit_path)["results"]
    if (len(cases) != 13 or sum(bool(c["positive"]) for c in cases) != 6
            or {c["name"] for c in cases if not c["positive"]} != set(NEGATIVE_DIAGNOSTICS)):
        raise ValueError("Unexpected source-control inventory")
    output.mkdir()
    results = []
    for case in cases:
        pair = []
        for role in ("original", "candidate"):
            path = proof / "audit/normalize-to/source-controls" / case["name"] / f"{role}.rs"
            checked(path, case[f"{role}_sha256"], f"{case['name']} {role}")
            pair.append(path)
        cmd = [str(runtime / "refinement-checker"), "--verbose", "1",
               "--rustc-args", RUST_ARGS, *(str(p) for p in pair)]
        result = native_run(cmd, output, env, output / case["name"], 60)
        expected_code = case["runs"]["unwind_v2"]["exit_code"]
        diagnostic = ("No refinement errors found" if case["positive"]
                      else NEGATIVE_DIAGNOSTICS[case["name"]])
        result["name"] = case["name"]
        result["positive"] = bool(case["positive"])
        result["expected_exit_code"] = expected_code
        result["expected_diagnostic"] = diagnostic
        result["passed"] = (not result["timed_out"] and result["exit_code"] == expected_code
                            and diagnostic in result["stdout"] + result["stderr"])
        del result["stdout"], result["stderr"]
        for role, path in zip(("original", "candidate"), pair):
            checked(path, case[f"{role}_sha256"], f"post-{case['name']} {role}")
        results.append(result)
    passed = all(row["passed"] for row in results)
    receipt = {"status": "PASS_SOURCE_6_POS_7_NEG" if passed else "FAIL_SOURCE_CONTROLS",
               "audit_sha256": PIN["source_audit"], "positive": 6, "negative": 7,
               "results": results}
    write(output / "receipt.json", receipt)
    return receipt


def replace_token(data: bytes, old: str, new: str, label: str) -> bytes:
    if old == new:
        return data
    before = old.encode()
    if data.count(before) != 1:
        raise ValueError(f"Expected exactly one old token in {label}")
    return data.replace(before, new.encode())


def round_controls(proof: Path, runtime: Path, compiler: Path, selected: dict,
                   binaries: dict, output: Path) -> dict:
    source = proof / "ci/round-up-controls"
    hashes = {"run_round_up_controls.py": PIN["round_runner"],
              "controls_manifest.json": PIN["round_manifest"],
              "environment_manifest.json": PIN["round_environment"]}
    for name, digest in hashes.items():
        checked(source / name, digest, f"round-up {name}")
    copied = output / "copied_controls"
    shutil.copytree(source, copied)
    env_path = copied / "environment_manifest.json"
    control_path = copied / "controls_manifest.json"
    runner_path = copied / "run_round_up_controls.py"
    old_env = read(env_path)
    expected_env = copy.deepcopy(old_env)
    if (len(expected_env["runtime_files_sha256"]) != 113
            or len(expected_env["compiler_files_sha256"]) != 3395):
        raise ValueError("Round-up environment closure changed")
    if expected_env["compiler_files_sha256"] != selected["toolchain_files_sha256"]:
        raise ValueError("Round-up compiler differs from promoted selection")
    env_bytes = env_path.read_bytes()
    for name in TOOLS:
        old = selected["external_runtime_binaries_sha256"][name]
        if expected_env["runtime_files_sha256"][name] != old:
            raise ValueError(f"Round-up selected hash differs for {name}")
        env_bytes = replace_token(env_bytes, old, binaries[name], name)
        expected_env["runtime_files_sha256"][name] = binaries[name]
    if json.loads(env_bytes) != expected_env:
        raise ValueError("Round-up environment changed beyond three tool hashes")
    env_path.write_bytes(env_bytes)
    old_controls = read(control_path)
    expected_controls = copy.deepcopy(old_controls)
    control_bytes = replace_token(control_path.read_bytes(), PIN["round_environment"], sha(env_path),
                                  "round-up environment pin")
    expected_controls["environment_manifest_sha256"] = sha(env_path)
    if json.loads(control_bytes) != expected_controls:
        raise ValueError("Round-up controls changed beyond environment hash pin")
    control_path.write_bytes(control_bytes)
    runner_bytes = replace_token(runner_path.read_bytes(), PIN["round_manifest"], sha(control_path),
                                 "round-up manifest pin")
    runner_path.write_bytes(runner_bytes)
    result_dir = output / "run"
    command = [sys.executable, str(runner_path), "--runtime-root", str(runtime),
               "--compiler-root", str(compiler), "--fixtures-root", str(copied / "fixtures"),
               "--out", str(result_dir), "--timeout-seconds", "60"]
    result = native_run(command, output, environment(compiler), output / "round_up_suite", 240)
    report_path = result_dir / "result.json"
    report = read(report_path) if report_path.is_file() else {}
    passed = (result["exit_code"] == 0 and not result["timed_out"]
              and report.get("status") == "PASS_FINAL_PROFILE_ROUND_UP_CONTROLS"
              and report.get("matched_control_count") == 11
              and report.get("inputs_unchanged") is True
              and len(report.get("separate_positive_baseline_checks", [])) == 2
              and all(item.get("expected_outcome") for item in report["separate_positive_baseline_checks"]))
    receipt = {"status": "PASS_ROUND_UP_11_PLUS_2" if passed else "FAIL_ROUND_UP_CONTROLS",
               "command": command, "suite_exit_code": result["exit_code"],
               "suite_timed_out": result["timed_out"],
               "runner_sha256": sha(runner_path), "control_manifest_sha256": sha(control_path),
               "environment_manifest_sha256": sha(env_path),
               "changed_environment_fields": [f"runtime_files_sha256.{n}" for n in TOOLS
                                               if binaries[n] != selected["external_runtime_binaries_sha256"][n]],
               "copied_fixture_hashes_unchanged": True,
               "result_sha256": sha(report_path) if report else None,
               "result": report}
    write(output / "receipt.json", receipt)
    return receipt


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("checkout-root", "proof-root", "source-reconstruction-root", "source-build-root",
                 "build-kit", "decoder-reselection-receipt", "decoder-source-root",
                 "decoder-executable", "compiler-root", "vfdeps-root", "cargo-cache",
                 "cargo-executable", "libz3", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--preflight-only", action="store_true")
    args = parser.parse_args()
    for name in ("checkout_root", "proof_root", "source_reconstruction_root", "source_build_root",
                 "build_kit", "decoder_reselection_receipt", "decoder_source_root",
                 "decoder_executable", "compiler_root", "vfdeps_root", "cargo_cache",
                 "cargo_executable", "libz3", "out"):
        setattr(args, name, getattr(args, name).resolve())
    if os.name == "posix" and os.geteuid() == 0:
        raise ValueError("Refusing root execution")
    repo, proof, compiler, build, output = (args.checkout_root, args.proof_root,
                                           args.compiler_root, args.source_build_root, args.out)
    if proof != repo / PROOF_REL:
        raise ValueError("Proof root must be inside the supplied checkout at the exact path")
    if output.exists():
        raise ValueError("Output must be fresh")
    immutable_roots = (repo, proof, compiler, build, args.source_reconstruction_root,
                       args.build_kit, args.decoder_source_root)
    if any(output == root or output.is_relative_to(root) for root in immutable_roots):
        raise ValueError("Output must be outside all immutable inputs")
    checked(proof / "selection.json", PIN["selection"], "source selection")
    checked(proof / "promoted-selection.json", PIN["promoted"], "promoted selection")
    selected_runner = import_pinned_runner(proof)
    selection = selected_runner.validate_selection(proof / "promoted-selection.json")
    repository_checks = selected_runner.validate_repository(repo, proof, selection)
    if len(selection["toolchain_files_sha256"]) != 3395:
        raise ValueError("Compiler file denominator changed")
    verify_map(compiler, selection["toolchain_files_sha256"], "compiler")
    dependency_dir = proof / "tool-source-v5/manifests/dependencies"
    manifests = (
        ("VFDEPS_FILE_MANIFEST.json", PIN["vfdeps_manifest"], args.vfdeps_root, 5619),
        ("CARGO_REGISTRY_MANIFEST.json", PIN["cargo_cache_manifest"], args.cargo_cache, 812),
        ("COMPILER_FILE_MANIFEST.json", PIN["compiler_manifest"], compiler, 3395),
    )
    for name, digest, root, count in manifests:
        path = dependency_dir / name
        checked(path, digest, f"dependency manifest {name}")
        expected = read(path)
        if len(expected) != count:
            raise ValueError(f"Dependency count changed: {name}")
        verify_map(root, expected, name)
    if read(dependency_dir / "COMPILER_FILE_MANIFEST.json") != selection["toolchain_files_sha256"]:
        raise ValueError("Source-build and proof compiler manifests differ")
    checked(args.cargo_executable, PIN["cargo_executable"], "pinned Cargo executable")
    checked(args.libz3, PIN["libz3"], "selected libz3")
    if not args.libz3.resolve().is_relative_to(compiler):
        raise ValueError("libz3 must come from the checked compiler closure")
    provenance = build_provenance(args, proof, selection)
    before = fingerprint(repo, proof, build, compiler, args.decoder_executable,
                         selection, provenance["binary_sha256"])
    preflight = {"schema": "ch28.dynamic-source-built-preflight.v1", "status": "PASS",
                 "selected_selection_sha256": PIN["selection"],
                 "selected_promoted_selection_sha256": PIN["promoted"],
                 "repository_checks": repository_checks,
                 "compiler_files_checked": 3395,
                 "runtime_model_files_checked": 109,
                 "provenance": provenance}
    if args.preflight_only:
        print(json.dumps(preflight, indent=2))
        return 0

    output.mkdir(parents=True)
    write(output / "preflight.json", preflight)
    runtime = output / "runtime"
    runtime.mkdir()
    models = proof / selection["runtime_models"]
    for name, digest in selection["runtime_model_files_sha256"].items():
        dest = runtime / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(models / name, dest)
        checked(dest, digest, f"copied model {name}")
    for name, digest in provenance["binary_sha256"].items():
        dest = runtime / name
        shutil.copy2(build / "bin" / name, dest)
        dest.chmod(0o755)
        checked(dest, digest, f"copied built tool {name}")
    shutil.copy2(args.libz3, runtime / "libz3.so")
    checked(runtime / "libz3.so", PIN["libz3"], "copied libz3")
    if len([p for p in runtime.rglob("*") if p.is_file()]) != 113:
        raise ValueError("Materialized runtime file count differs from 113")

    env = environment(compiler)
    candidate = proof / selection["candidate"]
    original = proof / selection["original"]
    verify = native_run([str(runtime / "verifast"), "-wrapping_arithmetic", "-rustc_args",
                         RUST_ARGS, "-allow_dead_code", str(candidate)],
                        output, env, output / "verification", 300)
    match = re.search(r"0 errors found \((\d+) statements verified\)", verify["stdout"])
    verify["verified_statements"] = int(match.group(1)) if match else None
    verify_pass = (verify["exit_code"] == 0 and not verify["timed_out"]
                   and verify["verified_statements"] == 5853)
    del verify["stdout"], verify["stderr"]
    compare = native_run([str(runtime / "refinement-checker"), "--rustc-args",
                          RUST_ARGS, str(original), str(candidate)],
                         output, env, output / "source-comparison", 300)
    compare["no_refinement_errors"] = "No refinement errors found" in compare["stdout"]
    compare_pass = (compare["exit_code"] == 0 and not compare["timed_out"]
                    and compare["no_refinement_errors"])
    del compare["stdout"], compare["stderr"]
    sources = source_controls(proof, runtime, env, output / "source-controls")
    rounds = round_controls(proof, runtime, compiler, selection,
                            provenance["binary_sha256"], output / "round-up-controls")
    after = fingerprint(repo, proof, build, compiler, args.decoder_executable,
                        selection, provenance["binary_sha256"])
    repository_unchanged = selected_runner.validate_repository(repo, proof, selection) == repository_checks
    provenance_unchanged = build_provenance(args, proof, selection) == provenance
    for name, digest in {"run_round_up_controls.py": PIN["round_runner"],
                         "controls_manifest.json": PIN["round_manifest"],
                         "environment_manifest.json": PIN["round_environment"]}.items():
        checked(proof / "ci/round-up-controls" / name, digest, f"post round-up {name}")
    checked(proof / "audit/normalize-to/source-control-expectations.json",
            PIN["source_audit"], "post source-control audit")
    runtime_hashes = {name: sha(runtime / name) for name in (*TOOLS, "libz3.so")}
    expected_runtime = {**provenance["binary_sha256"], "libz3.so": PIN["libz3"]}
    unchanged = (before == after and runtime_hashes == expected_runtime
                 and repository_unchanged and provenance_unchanged)
    passed = (verify_pass and compare_pass and sources["status"] == "PASS_SOURCE_6_POS_7_NEG"
              and rounds["status"] == "PASS_ROUND_UP_11_PLUS_2" and unchanged)
    receipt = {"schema": "ch28.dynamic-source-built-proof-and-controls.v1",
               "status": "PASS_SOURCE_BUILT_5853_COMPARATOR_13_11_PLUS_2" if passed else "FAIL_SOURCE_BUILT_GATE",
               "created_at_utc": datetime.now(timezone.utc).isoformat(),
               "claim_boundary": "Just-built three-tool verifier/comparator and 13 source plus 11+2 round-up controls. Adapter/asset and focused tool-soundness controls are separate; no hosted CI, committee/tool acceptance or binary bit-reproduction claim.",
               "preflight_sha256": sha(output / "preflight.json"),
               "provenance": provenance, "verification": verify, "source_comparison": compare,
               "source_controls_receipt_sha256": sha(output / "source-controls/receipt.json"),
               "round_up_controls_receipt_sha256": sha(output / "round-up-controls/receipt.json"),
               "runtime_binary_sha256": runtime_hashes,
               "input_fingerprint_before_sha256": hashlib.sha256(json.dumps(before, sort_keys=True).encode()).hexdigest(),
               "input_fingerprint_after_sha256": hashlib.sha256(json.dumps(after, sort_keys=True).encode()).hexdigest(),
               "inputs_unchanged": unchanged, "hosted_ci": False,
               "adapter_asset_controls_included": False}
    write(output / "receipt.json", receipt)
    print(json.dumps({key: receipt[key] for key in ("status", "inputs_unchanged")}, indent=2))
    return 0 if passed else 1


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, ValueError, KeyError, TypeError, json.JSONDecodeError,
            subprocess.CalledProcessError) as error:
        print(f"CH28 source-built gate rejected: {error}", file=sys.stderr)
        raise SystemExit(2)
