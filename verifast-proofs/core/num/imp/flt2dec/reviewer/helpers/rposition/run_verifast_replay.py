#!/usr/bin/env python3
"""Replay #850 VeriFast and three ghost/spec controls against a bound runtime."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

import verify as kit

HERE = Path(__file__).resolve().parent
COMMON = HERE.parent.parent / "replay/check_inputs.py"
FLAGS = ("--edition 2024 -C target-feature=-neon --target aarch64-unknown-linux-gnu "
         "-C panic=unwind -C debug-assertions=off -C overflow-checks=off")
EXPECTED_END = b"0 errors found (5857 statements verified)"
SEP = b"exported unwind paths retained"
CASE_NAMES = ("positive", *kit.NAMES)
ERROR = re.compile(rb"^.*[/\\]lib\.rs\((\d+),\d+-\d+\): error: (.+)$", re.M)


def require(ok, label):
    if not ok:
        raise ValueError(label)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def dump(path, data):
    with path.open("x", encoding="utf-8", newline="\n") as f:
        json.dump(data, f, indent=2, sort_keys=True)
        f.write("\n")


def nonroot_isolated():
    require(sys.platform.startswith("linux") and os.geteuid() != 0,
            "Run non-root inside a Linux network namespace")
    interfaces = re.findall(r"^\s*(\w+):", Path("/proc/net/dev").read_text(), re.M)
    require(interfaces == ["lo"], "A loopback-only network namespace is required")
    return interfaces


def bind(checkout, compiler, gate, out):
    common = subprocess.run(
        [sys.executable, "-B", str(COMMON), "--checkout", str(checkout),
         "--gate", str(gate), "--compiler", str(compiler), "--output", str(out)],
        check=True, capture_output=True, timeout=360,
    )
    saved = out.read_bytes()
    require(json.loads(common.stdout) == json.loads(saved), "common binding output mismatch")
    result = json.loads(saved)
    require(result["status"] == "PASS_SOURCE_BUILT_PR850_INPUTS" and
            result["head"] == kit.HEAD and result["proof_sha256"] == kit.SOURCE["candidate"][1],
            "common receipt did not bind the exact #850 proof profile")
    return result, sha(saved)


def make_variants(checkout, data):
    check = kit.check_model_observations(data, checkout)
    require(check["checkout_and_ablation_inputs_reconstructed"], "unbound ablation context")
    proof = (checkout / kit.BASE / kit.SOURCE["candidate"][0]).read_bytes()
    std = (checkout / kit.BASE / kit.SOURCE["model"][0]).read_bytes()

    def remove(blob, old, new=b""):
        require(blob.count(old) == 1, "ablation anchor count differs")
        return blob.replace(old, new)

    fresh_length = b" &*& if typeid(T) == typeid(u8) { ch28_reverse_count::<'a,T>(result) == self.len() } else { true }"
    result_bound = (b" &*& if typeid(T) == typeid(u8) { match result { Option::None => true, "
                    b"Option::Some(i) => i < ch28_reverse_count::<'a,T>(old_iter) } } else { true }")
    variants = {
        "positive": (proof, std),
        "without_iter_length": (proof, remove(std, fresh_length)),
        "without_reported_index": (proof, remove(std, result_bound)),
        "beyond_baseline": (remove(proof, b"//@ assert i < d.len();", b"//@ assert i < d.len() - 1;"), std),
    }
    for label, (s, m) in variants.items():
        if label == "positive":
            require((sha(s), sha(m)) == (kit.SOURCE["candidate"][1], kit.SOURCE["model"][1]), "positive input drift")
        else:
            row = data["captured_local_model_checks"]["negative_controls"][label]
            require((sha(s), sha(m)) == (row["source_sha256"], row["model_sha256"]),
                    "ablation input drift: " + label)
    return variants


def run_case(name, variants, compiler, gate, out, data, bins):
    work = out / name
    work.mkdir()
    runtime = work / "runtime"
    shutil.copytree(gate / "runtime", runtime)
    src, model = variants[name]
    crate = work / "lib.rs"
    crate.write_bytes(src)
    model_at = runtime / "rust/std/lib.rsspec"
    require(model_at.is_file() and not model_at.is_symlink() and
            sha(model_at.read_bytes()) == kit.SOURCE["model"][1], "copied model baseline differs")
    model_at.write_bytes(model)
    for name2, expected in bins.items():
        require(sha((runtime/name2).read_bytes()) == expected, "copied tool hash differs: " + name2)
    home = work / "home"
    temp = work / "tmp"
    home.mkdir()
    temp.mkdir()
    env = {
        "HOME": str(home), "TMPDIR": str(temp), "LANG": "C", "LC_ALL": "C",
        "RUSTUP_TOOLCHAIN": "nightly-2026-09-25", "RUSTUP_AUTO_INSTALL": "0",
        "CARGO_NET_OFFLINE": "true", "CARGO_HOME": str(compiler / "cargo"),
        "RUSTUP_HOME": str(compiler / "rustup"),
        "LD_LIBRARY_PATH": str(compiler / "vfdeps-adf88dc/lib"), "OCAMLRUNPARAM": "o=50,v=0x400",
        "PATH": f"{compiler / 'cargo/bin'}:/usr/bin:/bin",
    }
    cmd = [str(runtime / "verifast"), "-wrapping_arithmetic", "-rustc_args",
           FLAGS, "-allow_dead_code", str(crate)]
    with (work / "verification.stdout").open("xb") as stdout, (work / "verification.stderr").open("xb") as stderr:
        run = subprocess.run(
            ["timeout", "--signal=TERM", "--kill-after=5s", "330", *cmd],
            cwd=work, env=env, stdout=stdout, stderr=stderr, timeout=345,
        )
    std_out = (work / "verification.stdout").read_bytes()
    std_err = (work / "verification.stderr").read_bytes()
    require(sha(crate.read_bytes()) == sha(src) and sha(model_at.read_bytes()) == sha(model),
            "scratch proof/model drifted during verification")
    diag = [(int(m[1]), m[2].decode("utf-8", "strict")) for m in ERROR.finditer(std_out + b"\n" + std_err)]
    if name == "positive":
        matched = run.returncode == 0 and EXPECTED_END in std_out and SEP in std_out and not diag
        outcome = {"verified_statements": 5857 if matched else None, "release_unwind_qualifier": SEP in std_out}
    else:
        prior = data["captured_local_model_checks"]["negative_controls"][name]
        matched = run.returncode == 1 and diag == [(prior["line"], prior["diagnostic"])]
        outcome = {"error_line": prior["line"] if matched else None,
                   "error": prior["diagnostic"] if matched else None}
    return {"case": name, "matched": matched, "exit": run.returncode, "result": outcome,
            "proof_sha256": sha(src), "model_sha256": sha(model),
            "stdout_sha256": sha(std_out), "stderr_sha256": sha(std_err)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--checkout", type=Path, required=True)
    p.add_argument("--compiler", type=Path, required=True)
    p.add_argument("--gate", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--jobs", type=int, choices=range(1, 5), default=2)
    a = p.parse_args()
    devices = nonroot_isolated()
    checkout, compiler, gate = (x.resolve(strict=True) for x in (a.checkout, a.compiler, a.gate))
    out = a.out.resolve()
    require(not out.exists() and out.parent.is_dir(), "scratch must be new with an existing parent")
    require(not any(out.is_relative_to(src) for src in (checkout, compiler, gate, HERE.parent.parent)),
            "scratch must be outside all input trees")
    out.mkdir(mode=0o700)
    binding, binding_hash = bind(checkout, compiler, gate, out / "input-binding.json")
    data = json.loads((HERE / "observations.json").read_bytes())
    variants = make_variants(checkout, data)
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        tasks = [pool.submit(run_case, label, variants, compiler, gate, out, data,
                             binding["runtime_binaries_sha256"]) for label in CASE_NAMES]
        results = [f.result() for f in tasks]
    after, after_hash = bind(checkout, compiler, gate, out / "input-binding-after.json")
    require(after == binding and after_hash == binding_hash and nonroot_isolated() == devices,
            "bound compiler or source-built inputs drifted")
    matched = all(r["matched"] for r in results)
    receipt = {
        "status": "PASS_PR850_RPOSITION_POSITIVE_AND_THREE_ABLATIONS" if matched else "FAIL_RPOSITION_CASE_MISMATCH",
        "head": kit.HEAD, "network_interfaces": devices, "compiler_profile": FLAGS,
        "source_built_input_receipt_sha256": binding["source_built_receipt_sha256"],
        "input_binding_sha256": binding_hash, "input_binding_after_sha256": after_hash,
        "runtime_binaries_sha256": binding["runtime_binaries_sha256"],
        "positive_and_negative_results": results, "verifast_replayed": True,
        "comparator": "Validated separate gate baseline; not rerun here",
        "target_program_executed": False,
    }
    dump(out / "RPOSITION_RUNTIME_REPLAY.json", receipt)
    print(json.dumps(receipt, sort_keys=True, indent=2))
    return 0 if matched else 1


if __name__ == "__main__":
    raise SystemExit(main())
