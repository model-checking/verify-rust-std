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
    if relative_key in profile.get("self_files", {}):
        profile["self_files"][relative_key] = sha(actual_path)
    else:
        profile["files"][relative_key] = sha(actual_path)
    profile_path.write_text(json.dumps(profile, indent=2) + "\n")


def update_mapping_hash(repo: Path, mapping_path: Path) -> None:
    update_profile_hash(repo, "UPSTREAM_PATTERN_CONTRACT_2026_12_12.json", mapping_path)
    review = repo / "verifast-proofs/core/str/iter.rs/continuation_round2/review"
    ledger_path = review / "ASSUMPTION_LEDGER.json"
    ledger = json.loads(ledger_path.read_text())
    ledger["current_upstream_contract_evidence"]["mapping_sha256"] = sha(mapping_path)
    ledger_path.write_text(json.dumps(ledger, indent=2) + "\n")
    update_profile_hash(repo, "ASSUMPTION_LEDGER.json", ledger_path)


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
        for name in ["callback_workflow_leak", "main_false_assumption", "target_row_removed",
                     "same_haystack_mapping_removed", "lifecycle_overclaimed", "double_ended_mapping_removed",
                     "optimized_match_overclaimed", "pinned_target_rebased"]:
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
            elif name == "target_row_removed":
                target = review / "TARGET_COVERAGE.csv"
                lines = target.read_text().splitlines()
                target.write_text("\n".join(lines[:-1]) + "\n")
                update_profile_hash(dst, "TARGET_COVERAGE.csv", target)
                expected = "Target count changed"
            else:
                target = review / "UPSTREAM_PATTERN_CONTRACT_2026_12_12.json"
                mapping = json.loads(target.read_text())
                if name == "same_haystack_mapping_removed":
                    next(x for x in mapping["current_upstream_sources"] if x["id"] == "U1")["observed_fact"] = "Constructor text removed"
                    expected = "Missing same-haystack contract"
                elif name == "lifecycle_overclaimed":
                    mapping["mapped_items"]["Searcher_state_cancel"]["direct_upstream_entailment"] = True
                    expected = "Lifecycle law overclaimed"
                elif name == "double_ended_mapping_removed":
                    del mapping["mapped_items"]["require_double_ended_contract"]
                    expected = "Double-ended mapping missing"
                elif name == "optimized_match_overclaimed":
                    mapping["mapped_items"]["require_double_ended_contract"]["direct_upstream_entailment"] = True
                    expected = "Optimized double-ended law overclaimed"
                else:
                    mapping["pinned_target"]["pattern_rs_sha256"] = "0" * 64
                    expected = "Pinned Pattern source hash changed"
                target.write_text(json.dumps(mapping, indent=2) + "\n")
                update_mapping_hash(dst, target)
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
