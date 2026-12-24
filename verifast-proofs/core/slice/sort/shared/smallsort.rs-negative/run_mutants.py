#!/usr/bin/env python3
"""Negative mutation and tamper-resistance test suite for `smallsort.rs`.

Copies the verified crates from `../smallsort.rs/` into a temporary directory,
verifies two positive controls (one in `verified/`, one in `verified-defaults/`),
then applies 12 targeted 1-line UB and sorting-correctness mutants and asserts
that stock VeriFast 26.10 rejects every mutant with a genuine verification error
(explicitly rejecting rustc compile errors and VeriFast parse errors as invalid
kills). Finally, checks 2 tamper mutants confirming `refinement-checker` rejects
hidden code changes in both `verified/` and `verified-defaults/`.
"""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class VeriFastMutant:
    name: str
    category: str
    crate_dir: str  # "verified" or "verified-defaults"
    focus_pattern: str  # regex matching the function header line to -focus on
    old: str
    new: str


MUTANTS: list[VeriFastMutant] = [
    # --- Memory-safety / UB mutants (6) ---
    VeriFastMutant(
        name="UB-1-swap-if-less-oob-ptr",
        category="UB",
        crate_dir="verified",
        focus_pattern=r"^unsafe fn swap_if_less<",
        old="let v_b = v_base.add(b_pos);",
        new="let v_b = v_base.add(b_pos + 1);",
    ),
    VeriFastMutant(
        name="UB-2-sort4-stable-write-past-end",
        category="UB",
        crate_dir="verified",
        focus_pattern=r"^pub unsafe fn sort4_stable<",
        old="ptr::copy_nonoverlapping(max, dst.add(3), 1);",
        new="ptr::copy_nonoverlapping(max, dst.add(4), 1);",
    ),
    VeriFastMutant(
        name="UB-3-copy-on-drop-overflow-len",
        category="UB",
        crate_dir="verified",
        focus_pattern=r"^\s+fn drop\(&mut self\)",
        old="ptr::copy_nonoverlapping(self.src, self.dst, self.len);",
        new="ptr::copy_nonoverlapping(self.src, self.dst, self.len + 1);",
    ),
    VeriFastMutant(
        name="UB-4-ssg-with-scratch-missing-guard",
        category="UB",
        crate_dir="verified",
        focus_pattern=r"^fn small_sort_general_with_scratch<",
        old="if scratch.len() < usize_checked_add_16__VeriFast_wrapper(len) {",
        new="if false {",
    ),
    VeriFastMutant(
        name="UB-5-sort9-optimal-weak-len-guard",
        category="UB",
        crate_dir="verified",
        focus_pattern=r"^fn sort9_optimal<",
        old="if v.len() < 9 {",
        new="if v.len() < 8 {",
    ),
    VeriFastMutant(
        name="UB-6-insertion-sort-missing-offset-guard",
        category="UB",
        crate_dir="verified",
        focus_pattern=r"^pub fn insertion_sort_shift_left<",
        old="if offset == 0 || offset > len {",
        new="if false {",
    ),
    # --- Functional sorting-correctness mutants (6) ---
    VeriFastMutant(
        name="SORT-1-swap-if-less-inverted-cmp",
        category="SORT",
        crate_dir="verified",
        focus_pattern=r"^unsafe fn swap_if_less<",
        old="let should_swap = call_is_less__VeriFast_wrapper(is_less, &*v_b, &*v_a);",
        new="let should_swap = !call_is_less__VeriFast_wrapper(is_less, &*v_b, &*v_a);",
    ),
    VeriFastMutant(
        name="SORT-2-sort4-stable-duplicate-hi",
        category="SORT",
        crate_dir="verified",
        focus_pattern=r"^pub unsafe fn sort4_stable<",
        old="ptr::copy_nonoverlapping(lo, dst.add(1), 1);",
        new="ptr::copy_nonoverlapping(hi, dst.add(1), 1);",
    ),
    VeriFastMutant(
        name="SORT-3-merge-up-inverted-cmp",
        category="SORT",
        crate_dir="verified",
        focus_pattern=r"^unsafe fn merge_up<",
        old=(
            "let is_l = !call_is_less_freeze__VeriFast_wrapper(is_less, &*right_src, &*left_src);\n"
            "        //@ end_ref_readonly(r_l);\n"
            "        //@ end_ref_readonly(r_r);\n"
            "        let src = if is_l { left_src } else { right_src };"
        ),
        new=(
            "let is_l = call_is_less_freeze__VeriFast_wrapper(is_less, &*right_src, &*left_src);\n"
            "        //@ end_ref_readonly(r_l);\n"
            "        //@ end_ref_readonly(r_r);\n"
            "        let src = if is_l { left_src } else { right_src };"
        ),
    ),
    VeriFastMutant(
        name="SORT-4-sort9-optimal-reversed-wire",
        category="SORT",
        crate_dir="verified",
        focus_pattern=r"^fn sort9_optimal<",
        old="swap_if_less(v_base, 0, 3, is_less);\n        //@ net_acc_step::<T>(v_base, 9, ord, 0, 3);",
        new="swap_if_less(v_base, 3, 0, is_less);\n        //@ net_acc_step::<T>(v_base, 9, ord, 3, 0);",
    ),
    VeriFastMutant(
        name="SORT-5-sort13-optimal-reversed-wire",
        category="SORT",
        crate_dir="verified",
        focus_pattern=r"^fn sort13_optimal<",
        old="swap_if_less(v_base, 0, 12, is_less);\n        //@ net_acc_step::<T>(v_base, 13, ord, 0, 12);",
        new="swap_if_less(v_base, 12, 0, is_less);\n        //@ net_acc_step::<T>(v_base, 13, ord, 12, 0);",
    ),
    VeriFastMutant(
        name="SORT-6-defaults-fallback-unsorted-offset",
        category="SORT",
        crate_dir="verified-defaults",
        focus_pattern=r"^fn small_sort_fallback<",
        old=(
            "        @*/\n"
            "        insertion_sort_shift_left(v, 1, is_less);"
        ),
        new=(
            "        @*/\n"
            "        insertion_sort_shift_left(v, 2, is_less);"
        ),
    ),
]


def find_line(path: Path, pattern: str) -> int:
    rx = re.compile(pattern)
    matches = [
        idx
        for idx, line in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1)
        if rx.search(line)
    ]
    if len(matches) != 1:
        raise RuntimeError(
            f"Expected exactly 1 match for {pattern!r} in {path}, found {len(matches)}: {matches}"
        )
    return matches[0]


def run_verifast_focus(tmp_root: Path, crate_dir: str, focus_line: int) -> subprocess.CompletedProcess[str]:
    crate = tmp_root / crate_dir
    cmd = [
        "verifast",
        "-rustc_args",
        "--edition 2024",
        "-skip_specless_fns",
        "-ignore_unwind_paths",
        "-allow_assume",
        "-allow_dead_code",
        "-extern_spec",
        f"std={tmp_root / 'std_extra.rsspec'}",
        "-focus",
        f"{crate / 'smallsort.rs'}:{focus_line}",
        str(crate / "lib.rs"),
    ]
    return subprocess.run(cmd, text=True, capture_output=True)


def is_compile_or_parse_error(output: str) -> bool:
    bad_markers = (
        "error[E",
        "aborting due to",
        "Parse error",
        "Lexer error",
        "No such function:",
        "No such variable",
        "Type mismatch",
    )
    return any(m in output for m in bad_markers)


def extract_error_summary(output: str) -> str:
    for line in output.splitlines():
        if "error:" in line:
            return line.strip()
    lines = [l.strip() for l in output.splitlines() if l.strip()]
    return lines[-1] if lines else "(no output)"


def main() -> int:
    t0 = time.monotonic()
    script_dir = Path(__file__).resolve().parent
    src_dir = (script_dir / ".." / "smallsort.rs").resolve()
    if not (src_dir / "verified" / "smallsort.rs").is_file():
        print(f"ERROR: Could not locate {src_dir}", file=sys.stderr)
        return 1

    os.environ["VFVERSION"] = "26.10"

    with tempfile.TemporaryDirectory(prefix="smallsort-negative-") as tmp:
        tmp_root = Path(tmp)
        for name in ("rewritten", "verified", "verified-defaults"):
            shutil.copytree(src_dir / name, tmp_root / name)
        shutil.copy2(src_dir / "std_extra.rsspec", tmp_root / "std_extra.rsspec")

        # 1. Positive controls (untouched proof MUST pass)
        controls = [
            ("POS-verified-swap-if-less", "verified", r"^unsafe fn swap_if_less<"),
            ("POS-defaults-small-sort-fallback", "verified-defaults", r"^fn small_sort_fallback<"),
        ]
        for label, crate_dir, pat in controls:
            line = find_line(tmp_root / crate_dir / "smallsort.rs", pat)
            res = run_verifast_focus(tmp_root, crate_dir, line)
            combined = res.stdout + "\n" + res.stderr
            if res.returncode != 0 or "0 errors found" not in combined:
                print(f"[FAIL] Positive control {label} did not verify!\n{combined}", file=sys.stderr)
                return 1
            print(f"[PASS] {label} (verified cleanly)")

        # 2. VeriFast UB & sorting mutants (MUST fail verification, NOT compile/parse)
        originals = {
            "verified": (tmp_root / "verified" / "smallsort.rs").read_text(encoding="utf-8"),
            "verified-defaults": (tmp_root / "verified-defaults" / "smallsort.rs").read_text(encoding="utf-8"),
        }

        for m in MUTANTS:
            target = tmp_root / m.crate_dir / "smallsort.rs"
            orig_text = originals[m.crate_dir]
            count = orig_text.count(m.old)
            if count != 1:
                print(f"[FAIL] Mutant {m.name}: expected 1 occurrence of pattern, found {count}", file=sys.stderr)
                return 1
            mutated_text = orig_text.replace(m.old, m.new, 1)
            try:
                target.write_text(mutated_text, encoding="utf-8")
                focus_line = find_line(target, m.focus_pattern)
                res = run_verifast_focus(tmp_root, m.crate_dir, focus_line)
                combined = res.stdout + "\n" + res.stderr
                if res.returncode == 0:
                    print(f"[SURVIVED] {m.name} unexpectedly passed VeriFast!", file=sys.stderr)
                    return 1
                if is_compile_or_parse_error(combined):
                    print(
                        f"[INVALID KILL] {m.name} failed with compile/parse error instead of verification error:\n{combined}",
                        file=sys.stderr,
                    )
                    return 1
                print(f"[KILLED] {m.name} ({m.category}): {extract_error_summary(combined)}")
            finally:
                target.write_text(orig_text, encoding="utf-8")

        # 3. Refinement-checker tamper tests (MUST reject hidden code edits in both verified crates)
        tamper_old = "if v.len() < 9 {"
        tamper_new = "if v.len() < 8 {"
        for idx, crate_dir in enumerate(("verified", "verified-defaults"), start=1):
            label = f"TAMPER-{idx}-refinement-{crate_dir}"
            target = tmp_root / crate_dir / "smallsort.rs"
            orig_text = originals[crate_dir]
            if orig_text.count(tamper_old) != 1:
                print(f"[FAIL] {label}: expected 1 occurrence of {tamper_old!r}", file=sys.stderr)
                return 1
            try:
                target.write_text(orig_text.replace(tamper_old, tamper_new, 1), encoding="utf-8")
                res = subprocess.run(
                    [
                        "refinement-checker",
                        "--rustc-args",
                        "--edition 2024",
                        str(tmp_root / "rewritten" / "lib.rs"),
                        str(tmp_root / crate_dir / "lib.rs"),
                    ],
                    text=True,
                    capture_output=True,
                )
                if res.returncode == 0:
                    print(f"[SURVIVED] {label} was NOT rejected by refinement-checker!", file=sys.stderr)
                    return 1
                print(f"[KILLED] {label}: rejected by refinement-checker")
            finally:
                target.write_text(orig_text, encoding="utf-8")

    elapsed = time.monotonic() - t0
    print(
        f"\nAll negative tests passed in {elapsed:.1f}s: "
        f"2/2 positive controls PASS, {len(MUTANTS)}/{len(MUTANTS)} VeriFast mutants KILLED, "
        f"2/2 refinement tampers KILLED."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
