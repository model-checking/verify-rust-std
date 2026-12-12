#!/usr/bin/env python3
"""Mutation controls for the static Challenge 22 primary-review gate."""
from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = next((p for p in HERE.parents if (p / "library/core/src/str/iter.rs").is_file()), None)


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def need(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def run_gate(repo: Path) -> subprocess.CompletedProcess[str]:
    gate = repo / "verifast-proofs/core/str/iter.rs/continuation_round2/review/review_gate.py"
    return subprocess.run([sys.executable, str(gate)], cwd=gate.parent, text=True, capture_output=True)


def update_profile_hash(repo: Path, relative_key: str, actual_path: Path) -> None:
    profile_path = repo / "verifast-proofs/core/str/iter.rs/continuation_round2/review/PROFILE.json"
    profile = json.loads(profile_path.read_text())
    profile["files"][relative_key] = sha(actual_path)
    profile_path.write_text(json.dumps(profile, indent=2) + "\n")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    need(REPO is not None, "Repository root not found")

    baseline = run_gate(REPO)
    need(baseline.returncode == 0 and "PASS_PRIMARY_REVIEW_GATE" in baseline.stdout,
         "Baseline review gate did not pass")

    cases = []
    with tempfile.TemporaryDirectory(prefix="ch22-review-controls-") as temp:
        root = Path(temp)
        for name in ["callback_workflow_leak", "main_false_assumption", "target_row_removed"]:
            dst = root / name
            shutil.copytree(REPO, dst, ignore=shutil.ignore_patterns(".git", "__pycache__", "*.pyc"))
            review = dst / "verifast-proofs/core/str/iter.rs/continuation_round2/review"
            if name == "callback_workflow_leak":
                target = dst / ".github/workflows/verifast-challenge-22-continuation-round2.yml"
                target.write_text(target.read_text() + "\n# native_multichar_field_variance\n")
                update_profile_hash(dst, "../../../../../../.github/workflows/verifast-challenge-22-continuation-round2.yml", target)
                expected = "Prohibited primary token"
            elif name == "main_false_assumption":
                target = dst / "verifast-proofs/core/str/iter.rs/continuation_round2/payload/generic_direct/main/verified/str/iter.rs"
                target.write_text(target.read_text() + "\n//@ #assume false\n")
                update_profile_hash(dst, "../payload/generic_direct/main/verified/str/iter.rs", target)
                ledger_path = review / "ASSUMPTION_LEDGER.json"
                ledger = json.loads(ledger_path.read_text())
                ledger["source"]["main_verified_source_sha256"] = sha(target)
                ledger_path.write_text(json.dumps(ledger, indent=2) + "\n")
                update_profile_hash(dst, "ASSUMPTION_LEDGER.json", ledger_path)
                expected = "Prohibited primary token '#assume false'"
            else:
                target = review / "TARGET_COVERAGE.csv"
                lines = target.read_text().splitlines()
                target.write_text("\n".join(lines[:-1]) + "\n")
                update_profile_hash(dst, "TARGET_COVERAGE.csv", target)
                expected = "Target count changed"
            proc = run_gate(dst)
            combined = proc.stdout + proc.stderr
            need(proc.returncode != 0, f"Mutation unexpectedly passed: {name}")
            need(expected in combined, f"Mutation {name} failed for wrong reason: {combined[-1000:]}")
            cases.append({
                "name": name,
                "status": "PASS_EXPECTED_REJECTION",
                "expected_fragment": expected,
                "exit_code": proc.returncode,
                "output_tail": combined[-1200:],
            })

    receipt = {
        "status": "PASS_REVIEW_GATE_CONTROLS",
        "baseline": "PASS_PRIMARY_REVIEW_GATE",
        "cases": cases,
        "case_count": len(cases),
    }
    out = args.output.resolve()
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(receipt, indent=2) + "\n")
    print(receipt["status"])


if __name__ == "__main__":
    main()
