#!/usr/bin/env python3
"""Stage original/, with-directives/, and verified/ trees for VeriFast & refinement-checker."""
from __future__ import annotations

import pathlib
import shutil
import sys

HERE = pathlib.Path(__file__).resolve().parent


def replace_once(text: str, old: str, new: str, label: str) -> str:
    n = text.count(old)
    if n != 1:
        raise RuntimeError(f"[{label}] expected 1 match, found {n}")
    return text.replace(old, new, 1)


def copy_base(vf_alloc_orig: pathlib.Path, dst: pathlib.Path) -> None:
    shutil.copytree(vf_alloc_orig, dst)
    for rs in dst.rglob("*.rs"):
        t = rs.read_text()
        if "CURRENT_RUSTC_VERSION" in t:
            rs.write_text(t.replace("CURRENT_RUSTC_VERSION", "1.100.0"))


def overlay_tree(stage_root: pathlib.Path, src_dir: pathlib.Path, is_verified: bool) -> None:
    # Overlay the 5 tracked files
    shutil.copy2(src_dir / "vec_deque_mod.rs", stage_root / "collections/vec_deque/mod.rs")
    shutil.copy2(src_dir / "drain.rs", stage_root / "collections/vec_deque/drain.rs")
    shutil.copy2(src_dir / "iter.rs", stage_root / "collections/vec_deque/iter.rs")
    shutil.copy2(src_dir / "iter_mut.rs", stage_root / "collections/vec_deque/iter_mut.rs")
    shutil.copy2(src_dir / "raw_vec_mod.rs", stage_root / "raw_vec/mod.rs")

    if is_verified:
        # 1. Add verifast_options header to lib.rs (no code edits)
        lib_rs = stage_root / "lib.rs"
        lib_rs.write_text("// verifast_options{skip_specless_fns ignore_unwind_paths}\n\n" + lib_rs.read_text())

        # 2. Add handle_alloc_error spec in alloc.rs (0 assume(false); mirrors std/lib.rsspec:1233)
        alloc_rs = stage_root / "alloc.rs"
        alloc_txt = alloc_rs.read_text()
        alloc_txt = replace_once(
            alloc_txt,
            "pub const fn handle_alloc_error(layout: Layout) -> ! {",
            """pub const fn handle_alloc_error(layout: Layout) -> !
//@ req true;
//@ ens false;
//@ on_unwind_ens true;
//@ terminates;
//@ safety_proof { call(); }
//@ assume_correct
{""",
            "alloc_handle_alloc_error",
        )
        alloc_rs.write_text(alloc_txt)


def main() -> int:
    if len(sys.argv) != 3:
        sys.stderr.write("Usage: stage_alloc.py <verifast_home> <stage_dir>\n")
        return 2
    vf_home = pathlib.Path(sys.argv[1])
    stage_dir = pathlib.Path(sys.argv[2])
    vf_alloc_orig = vf_home / "tests/rust/safe_abstraction/vec/original"
    if not vf_alloc_orig.is_dir():
        raise RuntimeError(f"Missing VeriFast alloc base at {vf_alloc_orig}")

    for variant, is_ver in [("original", False), ("with-directives", False), ("verified", True)]:
        dst = stage_dir / variant
        copy_base(vf_alloc_orig, dst)
        overlay_tree(dst, HERE / variant, is_ver)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
