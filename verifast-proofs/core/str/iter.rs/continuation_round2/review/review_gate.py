#!/usr/bin/env python3
"""Deterministic audit of the Challenge 22 primary R1/R2 claim boundary."""
from __future__ import annotations

import argparse
import csv
import hashlib
import io
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
R2 = HERE.parent
R1 = R2.parent / "continuation"
REPO = next((p for p in HERE.parents if (p / "library/core/src/str/iter.rs").is_file()), None)


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def need(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def line_hits(path: Path, token: str) -> list[int]:
    return [i for i, line in enumerate(path.read_text().splitlines(), 1) if token in line]


def iter_files(path: Path):
    if path.is_file():
        yield path
        return
    if path.is_dir():
        for p in sorted(path.rglob("*")):
            if not p.is_file() or "__pycache__" in p.parts or p.suffix == ".pyc":
                continue
            if p.suffix not in {".json", ".log", ".zip", ".patch", ".md", ".csv"}:
                yield p


def declaration_line(text_lines: list[str], symbol: str) -> int:
    patterns = [
        re.compile(rf"^\s*(?:lem|fn|pred|unsafe\s+fn)\s+{re.escape(symbol)}(?:\b|<|\()"),
        re.compile(rf"^\s*(?:pred|fn)\s+.*::{re.escape(symbol)}(?:\b|<|\()"),
    ]
    hits = [i for i, line in enumerate(text_lines, 1) if any(p.search(line) for p in patterns)]
    need(len(hits) == 1, f"Expected one declaration of {symbol}, found {hits}")
    return hits[0]


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="Write the machine-readable receipt here")
    return parser.parse_args()


def main() -> dict:
    args = parse_args()
    need(REPO is not None, "Run inside a repository tree containing library/core/src/str/iter.rs")
    profile_path = HERE / "PROFILE.json"
    ledger_path = HERE / "ASSUMPTION_LEDGER.json"
    contract_path = HERE / "UPSTREAM_PATTERN_CONTRACT_2026_12_12.json"
    profile = json.loads(profile_path.read_text())
    ledger = json.loads(ledger_path.read_text())
    contract = json.loads(contract_path.read_text())

    for relative, expected in profile.get("self_files", {}).items():
        need(sha(HERE / relative) == expected, f"Changed review file: {relative}")

    # Frozen review inputs.
    for relative, expected in profile["files"].items():
        p = (HERE / relative).resolve()
        need(p.is_file(), f"Missing review input: {relative}")
        need(sha(p) == expected, f"Changed review input: {relative}")

    r2_profile = json.loads((R2 / "PROFILE.json").read_text())
    for key, expected in profile["expected_profile_flags"].items():
        need(r2_profile.get(key) == expected, f"R2 profile flag differs: {key}")

    spec = R2 / "payload/generic_direct/pattern.rsspec"
    main_src = R2 / "payload/generic_direct/main/verified/str/iter.rs"
    validations = R2 / "payload/generic_direct/main/verified/str/validations.rs"
    spec_lines = spec.read_text().splitlines()
    spec_text = "\n".join(spec_lines)

    # The human-readable ledger must bind the same exact sources.
    need(ledger["source"]["pattern_spec_sha256"] == sha(spec), "Ledger Pattern spec hash differs")
    need(ledger["source"]["main_verified_source_sha256"] == sha(main_src), "Ledger main source hash differs")
    need(ledger["current_upstream_contract_evidence"]["mapping_sha256"] == sha(contract_path),
         "Ledger current-contract mapping hash differs")
    need(contract["status"] == "PINNED_AND_CURRENT_CONTRACT_MAPPED_WITH_EXPLICIT_GAPS",
         "Current-contract mapping status changed")
    sources = {item["id"]: item for item in contract["current_upstream_sources"]}
    need({"U1", "U2", "U3", "U4", "U5", "U6", "U7", "C22"}.issubset(sources),
         "Current-contract source set incomplete")
    need("same string slice" in sources["U1"]["observed_fact"], "Missing same-haystack contract")
    need("same &str" in sources["U2"]["observed_fact"] or "stable" in sources["U2"]["observed_fact"],
         "Missing stable-haystack contract")
    mapped = contract["mapped_items"]
    for symbol in profile["expected_lifecycle_calls"]:
        need(symbol in mapped, f"Lifecycle mapping missing: {symbol}")
        need(mapped[symbol]["classification"] == "proof_lifecycle_resource_law",
             f"Lifecycle classification changed: {symbol}")
        need(mapped[symbol]["direct_upstream_entailment"] is False,
             f"Lifecycle law overclaimed: {symbol}")
    need("require_double_ended_contract" in mapped, "Double-ended mapping missing")
    need(mapped["require_double_ended_contract"]["classification"] == "documented_behavioral_contract",
         "Double-ended classification changed")
    need(mapped["require_double_ended_contract"]["source_ids"] == ["U4"],
         "Double-ended source mapping changed")
    need(mapped["require_double_ended_contract"]["direct_upstream_entailment"] is False,
         "Optimized double-ended law overclaimed")
    need("Searcher_observation_rebind" in mapped, "Observation rebind mapping missing")
    need(mapped["Searcher_observation_rebind"]["classification"] == "proof_lifecycle_resource_law" and
         mapped["Searcher_observation_rebind"]["direct_upstream_entailment"] is False,
         "Observation rebind law overclaimed")
    for optimized in ("Searcher::next_match", "ReverseSearcher::next_match_back"):
        need(mapped[optimized]["direct_upstream_entailment"] is False,
             f"Optimized joint-window contract overclaimed: {optimized}")
    need(mapped["Pattern::into_searcher"]["source_ids"] == ["U1", "U5", "U6", "U7", "C22"],
         "Pattern constructor source mapping changed")
    need(mapped["Searcher::haystack"]["source_ids"] == ["U1", "U2", "U5", "U6", "U7"],
         "Searcher haystack source mapping changed")
    need(contract["pinned_target"]["pattern_rs_sha256"] == sha(REPO / "library/core/src/str/pattern.rs"),
         "Pinned Pattern source hash changed")
    pinned_lines = (REPO / "library/core/src/str/pattern.rs").read_text(encoding="utf-8").splitlines()
    need(pinned_lines[112].strip() == "pub unsafe trait Pattern: Sized {",
         "Pinned unsafe Pattern declaration missing")
    need("same string slice passed to this method" in " ".join(pinned_lines[119:125]),
         "Pinned same-haystack guarantee missing")
    need(ledger["seventh_imported_semantic_law"]["direct_upstream_entailment"] is False,
         "Ledger overclaims optimized double-ended law")
    need(ledger["core_imported_law_count"] == contract["core_imported_law_count"] == 8,
         "Combined core imported-law count changed")

    # Exact six named lifecycle laws and their dependency footprint.
    lifecycle_entries = ledger["six_imported_lifecycle_laws"]
    lifecycle = [entry["symbol"] for entry in lifecycle_entries]
    need(lifecycle == list(profile["expected_lifecycle_calls"]), "Lifecycle law ordering/names changed")
    for entry in lifecycle_entries:
        symbol = entry["symbol"]
        declared = declaration_line(spec_lines, symbol)
        need(declared == entry["declaration_line"], f"Declaration line changed for {symbol}: {declared}")
        hits = line_hits(main_src, symbol)
        need(hits == profile["expected_lifecycle_lines"][symbol], f"Call footprint changed for {symbol}")
        need(hits == entry["primary_call_lines"], f"Ledger call footprint differs for {symbol}")
        need(len(hits) == profile["expected_lifecycle_calls"][symbol] == entry["primary_call_count"],
             f"Call count changed for {symbol}")

    # The seventh imported semantic law is deliberately separate from lifecycle mechanics.
    de_entry = ledger["seventh_imported_semantic_law"]
    de = de_entry["symbol"]
    need(de == "require_double_ended_contract", "Unexpected double-ended semantic symbol")
    declared = declaration_line(spec_lines, de)
    need(declared == de_entry["declaration_line"], f"Double-ended declaration line changed: {declared}")
    de_hits = line_hits(main_src, de)
    need(de_hits == profile["expected_double_ended_lines"] == de_entry["primary_call_lines"],
         "Double-ended law use changed")
    need(len(de_hits) == profile["expected_double_ended_calls"] == de_entry["primary_call_count"],
         "Double-ended law call count changed")

    # Other imported Pattern contracts are explicit, not hidden under the eight-core-law count.
    other = {entry["symbol"]: entry for entry in ledger["other_imported_pattern_contracts"]}
    for symbol in ["init_ref_Searcher", "end_ref_Searcher"]:
        entry = other[symbol]
        declared = declaration_line(spec_lines, symbol)
        need(declared == entry["declaration_line"], f"Declaration line changed for {symbol}")
        hits = line_hits(main_src, symbol)
        need(hits == entry["primary_call_lines"], f"Call footprint changed for {symbol}")
        need(len(hits) == entry["primary_call_count"] == profile["expected_exclusive_reference_calls"][symbol],
             f"Call count changed for {symbol}")
    rebind = other["Searcher_observation_rebind"]
    need(rebind["classification"] == "proof_lifecycle_resource_law" and
         rebind["direct_upstream_entailment"] is False,
         "Observation rebind ledger overclaimed")
    need(declaration_line(spec_lines, rebind["symbol"]) == rebind["declaration_line"],
         "Observation rebind declaration changed")
    rebind_hits = line_hits(main_src, rebind["symbol"])
    need(rebind_hits == rebind["primary_call_lines"] == profile["expected_semantic_rebind_lines"] and
         len(rebind_hits) == rebind["primary_call_count"] == profile["expected_semantic_rebind_calls"] == 1,
         "Observation rebind call footprint changed")
    for signature in profile["required_pattern_contract_fragments"]:
        need(signature in spec_text, f"Required Pattern contract fragment missing: {signature}")

    # Explicit admissions are exactly three validation bodies plus the checked fixed32 bridge.
    expected: dict[Path, list[int]] = {}
    for item in profile["expected_explicit_assume_correct"]:
        p = (HERE / item["path"]).resolve()
        expected[p] = item["lines"]
    actual: dict[Path, list[int]] = {}
    for p in [main_src, validations]:
        hits = line_hits(p, "assume_correct")
        if hits:
            actual[p.resolve()] = hits
    need(actual == expected, f"Explicit assume_correct set changed: {actual}")

    # Prohibit callback-only trusted rule and direct false assumptions from the mandatory source path.
    scanned: list[Path] = []
    for relative in profile["primary_scan_roots"]:
        p = (HERE / relative).resolve()
        need(p.exists(), f"Missing primary scan path: {relative}")
        for f in iter_files(p):
            scanned.append(f)
            text = f.read_text(errors="replace")
            for token in profile["prohibited_primary_tokens"]:
                need(token not in text, f"Prohibited primary token {token!r} in {f.relative_to(REPO)}")

    # The full generic gate uses allow_assume for the exact four admissions, but no global dead-code permission.
    reproduce = (R2 / "payload/reproduce.py").read_text()
    need("'-allow_assume'" in reproduce and "'-native_projection_identity'" in reproduce,
         "Expected generic verifier bridge flags missing")
    need("if focus:cmd+=['-allow_dead_code','-focus',focus]" in reproduce,
         "Control-only focus/dead-code guard changed")
    need("for gate,cwd in gates:" in reproduce, "Positive gate structure changed")
    need("'positive_no_global_allow_dead_code':True" in reproduce,
         "Positive no-global-dead-code receipt field missing")

    workflow = REPO / ".github/workflows/verifast-challenge-22-continuation-round2.yml"
    workflow_text = workflow.read_text()
    need("python3 review/review_gate.py" in workflow_text, "Workflow does not run the review gate")
    need("python3 review/review_controls.py" in workflow_text, "Workflow does not run review-gate controls")
    need("native_multichar_field_variance" not in workflow_text, "Callback verifier leaked into primary workflow")

    # Exact 16 target functions remain members of the main expected coverage list.
    coverage_rows = list(csv.DictReader(io.StringIO((HERE / "TARGET_COVERAGE.csv").read_text())))
    need(len(coverage_rows) == profile["target_count"] == 16, "Target count changed")
    pins = json.loads((R2 / "payload/PINS.json").read_text())
    verified = set(pins["main"]["verified_names"])
    target_names = [row["verified_function"] for row in coverage_rows]
    need(target_names == profile["target_verified_functions"], "Target mapping changed")
    missing = [name for name in target_names if name not in verified]
    need(not missing, "Targets absent from exact main coverage list: " + ", ".join(missing))
    need(pins["main"]["statements"] == profile["expected_counts"]["main"], "Main statement checksum changed")
    need(pins["generic"]["statements"] == profile["expected_counts"]["generic_with_clients"],
         "Client statement checksum changed")

    receipt = {
        "status": "PASS_PRIMARY_REVIEW_GATE",
        "repository_tree_scope": "R1+R2 primary repository profile",
        "review_profile_sha256": sha(profile_path),
        "assumption_ledger_sha256": sha(ledger_path),
        "upstream_contract_mapping_sha256": sha(contract_path),
        "current_upstream_contract_sources": sorted(sources),
        "lifecycle_laws_directly_entailed_by_upstream": 0,
        "pinned_pattern_contract_corroborated_by_current_upstream": True,
        "optimized_joint_history_directly_entailed_by_docs": False,
        "pattern_spec_sha256": sha(spec),
        "main_source_sha256": sha(main_src),
        "primary_files_scanned": len(set(scanned)),
        "six_lifecycle_laws": lifecycle,
        "core_imported_law_count": 8,
        "semantic_rebind_calls": rebind_hits,
        "double_ended_law": de,
        "other_pattern_contract_categories": sorted({entry["category"] for entry in other.values()}),
        "explicit_assume_correct_bodies": 4,
        "callback_field_variance_in_primary": False,
        "targets": 16,
        "main_statements": pins["main"]["statements"],
        "client_statements": pins["generic"]["statements"],
        "positive_global_allow_dead_code": False,
        "remote_ci_executed_by_this_gate": False,
        "challenge_acceptance_claim": False,
    }
    if args.output:
        out = args.output.resolve()
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(json.dumps(receipt, indent=2) + "\n")
    print(receipt["status"])
    return receipt


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print(f"FAIL_PRIMARY_REVIEW_GATE: {exc}", file=sys.stderr)
        raise
