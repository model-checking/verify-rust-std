#!/usr/bin/env python3
"""Reconstruct the CH28 V5 tool source from public c4b40 + exact text patches.

No network, verifier execution, or binary promotion occurs here. The caller
supplies either a clean public Git checkout at the pinned commit or the exact
historical Git archive as an offline test input. A fresh output is required.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import subprocess
import tarfile
from datetime import datetime, timezone
from pathlib import Path


HERE = Path(__file__).resolve().parent
BASE_COMMIT = "c4b40d56ae6268422b56c8c5ab66d0aded177dc0"
BASE_TREE = "0a762c5a1ca65dfcd316364892109b59fcaa6566"
BASE_TAR_SHA = "7c6dc92828de97142b519359b24a19f0e6ffa1b160d4d29c3c1e4cb65ba78dd6"
V3_PATCH_SHA = "ca19bff099730a4d28693d90f48b9fae6dcede917e09e97caf25a7ac2cd42286"
V2_PATCH_SHA = "1b656f48db0b0a9a44e7bc895956929f03b9b1094307a0c7fe6507e63aa7c418"
V4_PATCH_SHA = "6b3257e14d35e9f245dcb1757b28e1542c98ec26da2abf3b1f128ff8797b3c54"
V3_EXPORTER_SHA = "b56042683fec473ac5f1480f743f6690f4845f2d0a3a9b4d437063ddb26a2672"
V4_EXPORTER_SHA = "a332468cbc06e775b89542f13e87196d4f82b93b65e943a61d94f0b71d34284e"
EXPORTER = "src/rust_frontend/vf_mir_exporter/src/lib.rs"


def sha(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def read(name: str) -> dict:
    return json.loads((HERE / name).read_text(encoding="utf-8"))


def verify_tree(root: Path, expected: dict[str, str], label: str) -> None:
    actual_paths = {path.relative_to(root).as_posix() for path in root.rglob("*") if path.is_file()}
    if actual_paths != set(expected):
        raise ValueError(f"{label} file set differs: missing={len(set(expected)-actual_paths)}, extra={len(actual_paths-set(expected))}")
    resolved_root = root.resolve()
    for relative, digest in expected.items():
        path = root / relative
        if not path.is_file() or not path.resolve().is_relative_to(resolved_root) or sha(path) != digest:
            raise ValueError(f"{label} hash/path mismatch: {relative}")


def run(command: list[str], cwd: Path, output_prefix: Path) -> None:
    completed = subprocess.run(command, cwd=cwd, capture_output=True, check=False)
    output_prefix.with_suffix(".stdout").write_bytes(completed.stdout)
    output_prefix.with_suffix(".stderr").write_bytes(completed.stderr)
    if completed.returncode:
        raise RuntimeError(f"Command failed ({completed.returncode}): {command}")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    group = ap.add_mutually_exclusive_group(required=True)
    group.add_argument("--base-checkout", type=Path)
    group.add_argument("--base-tar", type=Path)
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()
    out = args.out.resolve()
    if out.exists():
        raise SystemExit("Refusing existing output directory")
    base_manifest_path = HERE / "manifests/BASE_C4B40_FILE_MANIFEST.json"
    final_manifest_path = HERE / "manifests/FINAL_SOURCE_FILE_MANIFEST.json"
    source_audit = read("manifests/REBUILD_SOURCE_AUDIT.json")
    delta = read("receipts/SOURCE_DELTA_RECEIPT.json")
    if (delta["status"] != "PASS_17_OVERLAY_DELTA_ROUNDTRIP" or
            delta["base_commit"] != BASE_COMMIT or delta["base_tree"] != BASE_TREE or
            delta["overlay_count"] != 17 or delta["patch_sha256"] != V3_PATCH_SHA):
        raise SystemExit("Source delta receipt identity mismatch")
    if source_audit["base_commit"] != BASE_COMMIT or source_audit["base_tree"] != BASE_TREE:
        raise SystemExit("Source audit base identity mismatch")
    prep = read("manifests/SOURCE_PREPARATION_C4B40_V2.json")
    if (sha(base_manifest_path) != prep["base_manifest_sha256"] or
            prep["base_archive_sha256"] != BASE_TAR_SHA or
            source_audit["base_files"] != 3750):
        raise SystemExit("Base source manifest/archive identity mismatch")
    base_manifest = read("manifests/BASE_C4B40_FILE_MANIFEST.json")
    final_manifest = read("manifests/FINAL_SOURCE_FILE_MANIFEST.json")
    if (len(base_manifest), len(final_manifest)) != (3750, 3752):
        raise SystemExit("Source manifest file counts drift")
    if sha(final_manifest_path) != source_audit["source_manifest_sha256"]:
        raise SystemExit("Final source manifest hash mismatch")
    v3_patch = HERE / "patches/CH28_V3_17_OVERLAY_DELTA_FROM_C4B40.patch"
    v2_patch = HERE / "patches/UNWIND_CORRESPONDENCE_V2.patch"
    v4_patch = HERE / "patches/READONLY_GHOST_MUT_V1.patch"
    for path, digest in ((v3_patch, V3_PATCH_SHA), (v2_patch, V2_PATCH_SHA), (v4_patch, V4_PATCH_SHA)):
        if sha(path) != digest:
            raise SystemExit(f"Patch identity mismatch: {path.name}")

    out.mkdir(parents=True)
    kit = out / "temporary_kit"
    kit.mkdir()
    archive = kit / "base_c4b40.tar"
    if args.base_checkout is not None:
        checkout = args.base_checkout.resolve()
        head = subprocess.check_output(["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True).strip()
        tree = subprocess.check_output(["git", "-C", str(checkout), "rev-parse", "HEAD^{tree}"], text=True).strip()
        if (head, tree) != (BASE_COMMIT, BASE_TREE):
            raise SystemExit("Public base checkout commit/tree mismatch")
        with archive.open("wb") as stream:
            subprocess.run(["git", "-C", str(checkout), "archive", "--format=tar", "HEAD"],
                           stdout=stream, check=True)
        source_class = "pinned_public_git_checkout"
    else:
        supplied = args.base_tar.resolve()
        if sha(supplied) != BASE_TAR_SHA:
            raise SystemExit("Offline base tar identity mismatch")
        shutil.copy2(supplied, archive)
        source_class = "offline_exact_public_git_archive"
    if sha(archive) != BASE_TAR_SHA:
        raise SystemExit("Generated/public base tar is not the exact archived base")
    source = out / "source"
    source.mkdir()
    with tarfile.open(archive, mode="r:") as tar:
        tar.extractall(source, filter="data")
    verify_tree(source, base_manifest, "base")

    run(["git", "-c", "core.autocrlf=false", "apply", "--check", str(v3_patch)],
        source, out / "v3_check")
    run(["git", "-c", "core.autocrlf=false", "apply", str(v3_patch)],
        source, out / "v3_apply")
    expected_overlay = {entry["path"]: entry["overlay_sha256"] for entry in delta["files"]}
    if len(expected_overlay) != 17 or expected_overlay != source_audit["exact_seventeen_overlay"]:
        raise SystemExit("Overlay manifest/receipt disagree")
    for relative, digest in expected_overlay.items():
        if not (source / relative).is_file() or sha(source / relative) != digest:
            raise SystemExit(f"V3 overlay mismatch: {relative}")
    expected_v3 = dict(base_manifest)
    expected_v3.update(expected_overlay)
    verify_tree(source, expected_v3, "V3 overlay")

    overlay_root = kit / "selected_overlay"
    for relative in expected_overlay:
        dest = overlay_root / relative
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(source / relative, dest)
    run(["patch", "-p1", "--batch", "--forward", "-i", str(v2_patch)],
        source, out / "v2_apply")
    verify_tree(source, final_manifest, "V2 final source")
    if sha(source / EXPORTER) != V3_EXPORTER_SHA:
        raise SystemExit("Unexpected exporter before V4 patch")
    run(["patch", "-p1", "--batch", "--forward", "-i", str(v4_patch)],
        source, out / "v4_apply")
    final_v4 = dict(final_manifest)
    final_v4[EXPORTER] = V4_EXPORTER_SHA
    verify_tree(source, final_v4, "V4 final source")

    # Materialize only the source-build inputs used by the retained V4 recipe.
    materialize = {
        "BASE_C4B40_FILE_MANIFEST.json": "BASE_C4B40_FILE_MANIFEST.json",
        "FINAL_SOURCE_FILE_MANIFEST.json": "FINAL_SOURCE_FILE_MANIFEST.json",
        "SOURCE_PREPARATION_C4B40.json": "SOURCE_PREPARATION_C4B40.json",
        "SOURCE_PREPARATION_C4B40_V2.json": "SOURCE_PREPARATION_C4B40_V2.json",
        "REBUILD_SOURCE_AUDIT.json": "REBUILD_SOURCE_AUDIT.json",
    }
    for source_name, target_name in materialize.items():
        shutil.copy2(HERE / "manifests" / source_name, kit / target_name)
    shutil.copy2(v2_patch, kit / "UNWIND_CORRESPONDENCE_V2.patch")
    dep_dest = kit / "dependencies"
    dep_dest.mkdir()
    for name in ("VFDEPS_FILE_MANIFEST.json", "COMPILER_FILE_MANIFEST.json",
                 "CARGO_REGISTRY_MANIFEST.json", "CARGO_LOCK_DEPENDENCIES.json"):
        shutil.copy2(HERE / "manifests/dependencies" / name, dep_dest / name)
    shutil.copy2(HERE / "manifests/dependencies/DEPENDENCY_IDENTITIES_V5_DECODER_RESELECTED.json",
                 dep_dest / "DEPENDENCY_IDENTITIES.json")
    (out / "FINAL_SOURCE_MANIFEST_V4.json").write_text(json.dumps(final_v4, indent=2) + "\n")
    receipt = {
        "schema": "ch28.private-source-reconstruction-from-text-delta.v1",
        "status": "PASS_EXACT_V3_V2_V4_SOURCE_RECONSTRUCTION",
        "created_at_utc": datetime.now(timezone.utc).isoformat(),
        "public_operations": False,
        "base_commit": BASE_COMMIT,
        "base_tree": BASE_TREE,
        "base_source_class": source_class,
        "base_tar_sha256": sha(archive),
        "base_manifest_sha256": sha(base_manifest_path),
        "exact_v3_delta_sha256": sha(v3_patch),
        "v2_unwind_patch_sha256": sha(v2_patch),
        "v4_readonly_patch_sha256": sha(v4_patch),
        "final_source_files": len(final_v4),
        "final_source_manifest_sha256": sha(out / "FINAL_SOURCE_MANIFEST_V4.json"),
        "temporary_kit": str(kit),
        "source_root": str(source),
        "decoder_identity_class": "V5 source-built decoder reselected; not historical V3 decoder byte identity",
        "claim_boundary": "Exact source reconstruction from public base and reviewable text patches. No binary build, verifier proof, source comparison or tool soundness theorem is claimed by this wrapper.",
    }
    (out / "SOURCE_RECONSTRUCTION_RECEIPT.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": receipt["status"], "final_source_files": len(final_v4),
                      "receipt": str(out / "SOURCE_RECONSTRUCTION_RECEIPT.json")}, indent=2))


if __name__ == "__main__":
    main()
