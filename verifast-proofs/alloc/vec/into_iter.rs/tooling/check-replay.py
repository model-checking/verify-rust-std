#!/usr/bin/env python3
"""Check the exact inputs and fresh selected-body receipts for the CH24 source build."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tomllib

HERE = Path(__file__).resolve().parent
SUITE = HERE.parent
PROFILE = json.loads((SUITE / "PROFILE.json").read_bytes())
NIGHTLY = "nightly-2026-09-25-x86_64-unknown-linux-gnu"
LIBZ3 = "1837668dc531d14b3a4fffc0b690b77929d29c41868f98a89686f5ff64da95ea"


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def verify(path, expected):
    got = digest(path)
    if got != expected:
        raise RuntimeError(f"Pin mismatch for {path.name}: {got} != {expected}")


def tree_hash(root, suffixes):
    files = {p.relative_to(root).as_posix(): digest(p) for p in sorted(root.rglob("*"))
             if p.is_file() and p.suffix in suffixes}
    return hashlib.sha256(json.dumps(files, sort_keys=True).encode()).hexdigest()


def preflight(inputs, out):
    runtime = inputs / "replay_runtime"
    compiler = runtime / "rustup/toolchains" / NIGHTLY
    selected = runtime / "RUNTIME_SELECTION.json"
    verify(selected, PROFILE["compiler_selection_sha256"])
    selection = json.loads(selected.read_bytes())
    if selection["toolchain"] != NIGHTLY:
        raise RuntimeError("Unexpected compiler platform")
    # rustup's component ordering and extension bookkeeping depend on installation
    # order. Check that the component set matches, then restore the historical
    # metadata bytes. Compiler binaries and sysroot files are still checked below.
    config = compiler / "lib/rustlib/multirust-config.toml"
    recorded = HERE / "rustup-component-selection.toml"
    config_pin = next(x["sha256"] for x in selection["files"]
                      if x["path"] == "lib/rustlib/multirust-config.toml")
    verify(recorded, config_pin)
    def components(path):
        data = tomllib.loads(path.read_text())
        return (data["config_version"], sorted((x["pkg"], x["target"]) for x in data["components"]))
    if components(config) != components(recorded):
        raise RuntimeError("The installed Rust components do not match the recorded selection")
    config.write_bytes(recorded.read_bytes())
    for item in selection["files"]:
        rel = Path(item["path"])
        if rel.is_absolute() or ".." in rel.parts:
            raise RuntimeError("Invalid compiler manifest path")
        path = compiler / rel
        if path.is_symlink():
            raw = os.fsencode(os.readlink(path))
            size = len(raw)
            got = hashlib.sha256(raw).hexdigest()
        else:
            size = path.stat().st_size
            got = digest(path)
        if (size, got) != (item["bytes"], item["sha256"]):
            raise RuntimeError(f"Compiler input mismatch: {item['path']}")
    src, deps = inputs / "source", inputs / "vfdeps"
    subprocess.run(["sha256sum", "--check", "--quiet", str(HERE / "SOURCE-PATCHED.sha256")],
                   cwd=src, check=True)
    if tree_hash(src / "bin/rust", {".rsspec"}) != PROFILE["model_sha256"]:
        raise RuntimeError("Rust spec library does not match the successful 22-target replay")
    verify(deps / "lib/libz3.so", LIBZ3)
    conf = deps / "etc/findlib.conf"
    prefixes = set(re.findall(r'"([^"\n]+)/lib/ocaml"', conf.read_text()))
    if not prefixes:
        raise RuntimeError("VFDeps findlib metadata does not contain its original prefix")
    # Relocate metadata only, not verifier source.
    for path in (conf, deps / "lib/ocaml/Makefile.config", deps / "lib/ocaml/Z3/META"):
        txt = path.read_text()
        for old in prefixes:
            txt = txt.replace(old, str(deps))
        (out / "findlib.conf" if path == conf else path).write_text(txt)


def exporter(_inputs, out):
    tool = out / "tool"
    native = digest(tool / "vf-rust-mir-exporter.native")
    spool = HERE / "exporter-spool.py"
    verify(spool, PROFILE["exporter_sha256"])
    # The source-rebuilt exporter may have different ELF metadata. Pin the wrapper to
    # the fresh ELF without changing the byte-preserving fresh-export logic.
    text, count = re.subn(r"(?m)^(NATIVE_SHA256 = ')[0-9a-f]{64}(')$", rf"\g<1>{native}\g<2>",
                          spool.read_text())
    if count != 1:
        raise RuntimeError("unexpected exporter wrapper")
    (tool / "vf-rust-mir-exporter").write_text(text)


def validate(_inputs, out):
    tool, stage, replay = (out / n for n in ("tool", "stage", "targets"))
    with (SUITE / "TARGETS.tsv").open(newline="") as f:
        table = {int(x["id"]): x for x in csv.DictReader(f, delimiter="\t")}
    census = json.loads((replay / "BACKED_TARGET_CENSUS.json").read_bytes())
    if census["passed"] != 22 or sorted(table) != list(range(1, 23)) or [
        x["id"] for x in census["results"]
    ] != list(range(1, 23)):
        raise RuntimeError("incomplete or mis-selected 22-target replay")
    for row in census["results"]:
        x = table[row["id"]]
        expected = (x["target"], x["proof_file"], int(x["line"]), x["proof_source_sha256"],
                    int(x["statements"]))
        actual = (row["target"], row["source"], row["line"], row["source_sha256"], row["statements"])
        if actual != expected or row["status"] != "PASS_NATIVE_BODY_UNWIND" or row["exit_code"] != 0:
            raise RuntimeError(f"unexpected result for {x['target']}")
        if not row["native_contract_present"] or not row["body_seen"] or row["timed_out"]:
            raise RuntimeError(f"body or native contract was not checked: {x['target']}")
        verify(Path(row["log"]), row["log_sha256"])
    compiler_pins = ("source_tree_sha256", "compiler_selection_sha256", "model_sha256",
                     "external_spec_sha256", "exporter_mode", "mode", "assumptions")
    binaries = {"verifier_sha256": tool / "verifast", "native_exporter_sha256": tool / "vf-rust-mir-exporter.native",
                "exporter_sha256": tool / "vf-rust-mir-exporter", "safety_macro_sha256": stage / "libsafety.so"}
    hashes = {k: digest(v) for k, v in binaries.items()}
    exporter_count = 0
    for i, expected in enumerate(census["shards"], 1):
        shard = replay / f"shard_{i}"
        receipt = shard / "observed/receipt.json"
        verify(receipt, expected)
        data = json.loads(receipt.read_bytes())
        if any(data[k] != PROFILE[k] for k in compiler_pins) or any(data[k] != v for k, v in hashes.items()):
            raise RuntimeError(f"shard {i} proof scope or rebuilt input drift")
        exports = sorted((shard / "exports").glob("export_*.json"))
        if len(exports) != len(data["targets"]):
            raise RuntimeError(f"shard {i} exported a different number of bodies")
        for path in exports:
            rec = json.loads(path.read_bytes())
            if (rec["native_exit_code"] != 0 or rec["cache_reused"] or rec["exported_bytes"] <= 0
                or rec["native_sha256"] != data["native_exporter_sha256"]
                or rec["exported_bytes"] != rec["replayed_bytes"]
                or rec["exported_sha256"] != rec["replayed_sha256"]):
                raise RuntimeError("MIR did not come from a fresh byte-preserving export")
            exporter_count += 1
    artifacts = {k: {"built": v, "archived": PROFILE[k], "matches_archive": v == PROFILE[k]}
                 for k, v in hashes.items()}
    result = {"status": "PASS_STRICT_22_SELECTED_BODIES", "target_count": 22,
              "fresh_mir_exports": exporter_count, **{k: PROFILE[k] for k in compiler_pins},
              "rebuilt_artifacts_sha256": artifacts, "census_sha256": digest(replay / "BACKED_TARGET_CENSUS.json")}
    (out / "CI_RECEIPT.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2), flush=True)


if __name__ == "__main__":
    commands = {"preflight": preflight, "exporter": exporter, "validate": validate}
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("phase", choices=commands)
    p.add_argument("inputs", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    commands[a.phase](a.inputs.resolve(), a.out.resolve())
