#!/usr/bin/env python3
"""Replay the exact 22 selected targets on the pinned backed caller source."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

assert len(sys.argv) in (5, 6)
tool, reference_driver_dir, stage, out = (Path(a).resolve() for a in sys.argv[1:5])
assert os.geteuid() and not out.is_relative_to(stage)
assert {x.split(":", 1)[0].strip() for x in Path("/proc/net/dev").read_text().splitlines()[2:]} == {"lo"}


def sha(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


tool_pin = sys.argv[5] if len(sys.argv) == 6 else "ce5e5df1e733d22a075864815adcf4aa980101c548356ff53634a34fae7e9548"
assert sha(tool) == tool_pin
out.mkdir()


def shard(index):
    path = out / f"shard_{index}"
    path.mkdir()
    script = (reference_driver_dir / "replay_targets.py").read_bytes()
    old = b"/tmp/ch24_vf_792ed0aaf088.lock"
    assert script.count(old) == 1
    driver = path / "replay_targets.py"
    driver.write_bytes(script.replace(old, str(path / "worker.lock").encode()))
    shutil.copyfile(reference_driver_dir / "proof_profile.py", path / "proof_profile.py")
    (path / "replay_runtime").symlink_to((reference_driver_dir / "replay_runtime").resolve(), target_is_directory=True)
    ids = list(range(index, 23, 3))
    env = dict(os.environ, CH24_EXPORTER_RECEIPT_DIR=str(path / "exports"), OCAMLRUNPARAM="s=256k,o=20,O=40")
    for key in ("CH24_NATIVE_EXPORTER", "GH_TOKEN", "GITHUB_TOKEN", "GITHUB_PAT", "RUSTFLAGS", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(key, None)
    with (path / "driver.log").open("xb") as file:
        run = subprocess.run([sys.executable, "-E", "-s", "-S", "-B", str(driver),
            "--stage", str(stage), "--tool", str(tool), "--out", str(path / "observed"),
            "--mode", "unwind", "--assumptions", "none", "--ids", ",".join(map(str, ids)),
            "--timeout-seconds", "90"], env=env, cwd=path, stdout=file, stderr=subprocess.STDOUT)
    receipt = path / "observed" / "receipt.json"
    data = json.loads(receipt.read_bytes())
    assert run.returncode in (0, 1)
    assert data["verifier_sha256"] == tool_pin and data["assumptions"] == "none" and data["mode"] == "unwind"
    assert sorted(row["id"] for row in data["targets"]) == ids
    return data["source_tree_sha256"], sha(receipt), data["targets"]


with ThreadPoolExecutor(max_workers=3) as pool:
    shards = list(pool.map(shard, range(1, 4)))
assert len({x[0] for x in shards}) == 1
rows = sorted((row for _, _, targets in shards for row in targets), key=lambda row: row["id"])
assert [row["id"] for row in rows] == list(range(1, 23))
passed = sum(row["status"] == "PASS_NATIVE_BODY_UNWIND" and row["body_seen"] for row in rows)
report = {
    "source_tree_sha256": shards[0][0], "verifier_sha256": tool_pin, "passed": passed,
    "shards": [x[1] for x in shards], "results": rows,
}
(out / "BACKED_TARGET_CENSUS.json").write_text(json.dumps(report, indent=2) + "\n")
print("strict selected targets:", passed, "/ 22")
sys.exit(passed != 22)
