#!/usr/bin/env python3
"""Negative mutation & refinement-rejection test suite for Challenge 8 (smallsort.rs).

Verifies:
1. Positive control (unmutated code passes VeriFast with `0 errors found`).
2. 15 targeted 1-line UB and functional-sorting mutations are genuinely rejected
   by unmodified stock VeriFast 26.10 (explicitly rejecting parse/compile errors).
3. 1 refinement-checker tamper test is rejected when verified/ diverges from
   with-directives/.
"""

import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE = pathlib.Path(__file__).resolve().parent
PROOF_DIR = HERE.parent / "smallsort.rs"
VF_ROOT = HERE.parents[4]  # verifast-proofs/

# Reject compile/parse errors as mutant kills.
INVALID_KILL_PATTERNS = (
    "Parse error",
    "No such function",
    "No such variable",
    "No such inductive",
    "No such struct",
    "Incorrect number of arguments",
    "error[E",
    "aborting due to",
    "rustc failed",
)

# Require a genuine VeriFast verification error.
GENUINE_VF_ERROR_PATTERNS = (
    "Cannot prove",
    "No matching heap chunks",
    "Potential arithmetic overflow",
    "Cannot refine",
    "dead code",
    "error:",
)

# (id, fn_marker, target_snippet, mutant_snippet, category, description)
MUTANTS = [
    (
        "M01",
        "pub fn insertion_sort_shift_left<",
        "                tail = tail.add(1);",
        "                tail = tail.add(2);",
        "UB (OOB pointer arithmetic)",
        "insertion_sort_shift_left steps tail by 2 instead of 1",
    ),
    (
        "M02",
        "pub fn insertion_sort_shift_left<",
        "    if offset == 0 || offset > len {",
        "    if offset > len {",
        "UB (missing precondition guard)",
        "insertion_sort_shift_left omits offset == 0 check",
    ),
    (
        "M03",
        "unsafe fn insert_tail<",
        "        let mut sift = tail.sub(1);",
        "        let mut sift = tail.sub(2);",
        "UB (pointer underflow)",
        "insert_tail subtracts 2 from tail instead of 1",
    ),
    (
        "M04",
        "    fn drop(&mut self)",
        "            ptr::copy_nonoverlapping(self.src, self.dst, self.len);",
        "            ptr::copy_nonoverlapping(self.src, self.dst, self.len + 1);",
        "UB (OOB copy in Drop)",
        "CopyOnDrop::drop copies len + 1 elements instead of len",
    ),
    (
        "M05",
        "unsafe fn swap_if_less<",
        "        let should_swap = call_is_less__VeriFast_wrapper(is_less, &*v_b, &*v_a);",
        "        let should_swap = !call_is_less__VeriFast_wrapper(is_less, &*v_b, &*v_a);",
        "Functional (inverted comparator)",
        "swap_if_less negates comparator result",
    ),
    (
        "M06",
        "unsafe fn swap_if_less<",
        "        ptr::copy(v_a_swap, v_a, 1);",
        "        ptr::copy(v_b_swap, v_a, 1);",
        "Functional (broken permutation)",
        "swap_if_less duplicates v_b_swap into v_a",
    ),
    (
        "M07",
        "pub unsafe fn sort4_stable<",
        "        let a = v_base.add(c1 as usize);",
        "        let a = v_base.add(!c1 as usize);",
        "Functional (broken sort4 ordering)",
        "sort4_stable inverts c1 selection for pointer a",
    ),
    (
        "M08",
        "pub unsafe fn sort4_stable<",
        "        let c2 = call_is_less__VeriFast_wrapper(is_less, &*v_base.add(3), &*v_base.add(2));",
        "        let c2 = call_is_less__VeriFast_wrapper(is_less, &*v_base.add(4), &*v_base.add(2));",
        "UB (OOB read in sort4)",
        "sort4_stable reads v_base.add(4) past 4-element buffer",
    ),
    (
        "M09",
        "unsafe fn merge_up<",
        "        left_src = left_src.add(is_l as usize);",
        "        left_src = left_src.add(!is_l as usize);",
        "Functional/UB (wrong merge_up advance)",
        "merge_up advances left_src on !is_l instead of is_l",
    ),
    (
        "M10",
        "unsafe fn merge_down<",
        "        dst = dst.sub(1);",
        "        dst = dst.sub(2);",
        "UB (wrong merge_down output stride)",
        "merge_down decrements dst by 2 instead of 1",
    ),
    (
        "M11",
        "fn sort9_optimal<",
        "        swap_if_less(v_base, 3, 4, is_less);\n        //@ assert v_base[..9] |-> ?s24;",
        "        swap_if_less(v_base, 4, 3, is_less);\n        //@ assert v_base[..9] |-> ?s24;",
        "Functional (sorting network wire bug)",
        "sort9_optimal reverses wire (3, 4) to (4, 3)",
    ),
    (
        "M12",
        "fn sort13_optimal<",
        "        swap_if_less(v_base, 5, 6, is_less);\n        //@ assert v_base[..13] |-> ?s45;",
        "        swap_if_less(v_base, 6, 5, is_less);\n        //@ assert v_base[..13] |-> ?s45;",
        "Functional (sorting network wire bug)",
        "sort13_optimal reverses wire (5, 6) to (6, 5)",
    ),
    (
        "M13",
        "fn small_sort_general_with_scratch<",
        "    if scratch.len() < len + 16 {",
        "    if scratch.len() < len + 8 {",
        "UB (insufficient scratch guard)",
        "small_sort_general_with_scratch checks len + 8 instead of len + 16",
    ),
    (
        "M14",
        "fn small_sort_network<",
        "    if len > SMALL_SORT_NETWORK_SCRATCH_LEN {",
        "    if len > SMALL_SORT_NETWORK_SCRATCH_LEN + 8 {",
        "UB (stack scratch buffer overflow)",
        "small_sort_network allows len > 32 into 32-element stack array",
    ),
    (
        "M15",
        "unsafe fn bidirectional_merge<",
        "        let mut right = src.add(len_div_2);",
        "        let mut right = src.add(len_div_2 + 1);",
        "UB/Functional (wrong bimerge start)",
        "bidirectional_merge starts right pointer at len_div_2 + 1",
    ),
]


def find_fn_line(src: str, marker: str) -> int:
    for idx, line in enumerate(src.splitlines(), 1):
        if line.startswith(marker):
            return idx
    raise RuntimeError(f"Could not find marker {marker!r}")


def run_vf_focus(lib_path: pathlib.Path, target_file: pathlib.Path, line_no: int) -> tuple[int, str, float]:
    env = os.environ.copy()
    env["VFVERSION"] = "26.10"
    vf_bin = str(VF_ROOT / "verifast")
    t0 = time.monotonic()
    r = subprocess.run(
        [
            vf_bin,
            "-rustc_args",
            "--edition 2024",
            "-skip_specless_fns",
            "-ignore_unwind_paths",
            "-allow_assume",
            "-allow_dead_code",
            "-focus",
            f"{target_file}:{line_no}",
            str(lib_path),
        ],
        env=env,
        capture_output=True,
        text=True,
        timeout=120,
    )
    dt = time.monotonic() - t0
    return r.returncode, r.stdout + "\n" + r.stderr, dt


def extract_error_line(output: str) -> str:
    for line in output.splitlines():
        if "error:" in line:
            return line.strip()
    return output.splitlines()[-1].strip() if output.splitlines() else "(no output)"


def main() -> int:
    src_verified = PROOF_DIR / "verified"
    src_with_dir = PROOF_DIR / "with-directives"
    orig_smallsort = src_verified / "slice/sort/shared/smallsort.rs"
    base_text = orig_smallsort.read_text()

    with tempfile.TemporaryDirectory(prefix="ch8_neg_") as tmp:
        tmp_dir = pathlib.Path(tmp)
        work_verified = tmp_dir / "verified"
        work_with_dir = tmp_dir / "with-directives"
        shutil.copytree(src_verified, work_verified)
        shutil.copytree(src_with_dir, work_with_dir)

        work_lib = work_verified / "lib.rs"
        work_ss = work_verified / "slice/sort/shared/smallsort.rs"

        # 1. Positive control: unmutated code MUST pass.
        ctrl_line = find_fn_line(base_text, "unsafe fn swap_if_less<")
        rc, out, dt = run_vf_focus(work_lib, work_ss, ctrl_line)
        if rc != 0 or "0 errors found" not in out:
            print(f"FAIL: Positive control failed (rc={rc}):\n{out[-1000:]}")
            return 1
        print(f"[PASS] Positive control (unmutated swap_if_less): 0 errors found ({dt:.2f}s)")

        # 2. Run all 15 VeriFast 1-line UB & functional mutants.
        killed = 0
        for mid, marker, target, replacement, category, desc in MUTANTS:
            count = base_text.count(target)
            if count != 1:
                print(f"FAIL: {mid} target matched {count} times (expected 1): {target!r}")
                return 1
            mutated = base_text.replace(target, replacement, 1)
            work_ss.write_text(mutated)
            line_no = find_fn_line(mutated, marker)
            rc, out, dt = run_vf_focus(work_lib, work_ss, line_no)
            if rc == 0 or "0 errors found" in out:
                print(f"[SURVIVED] {mid} ({category}): {desc} -- UNEXPECTED PASS!")
                return 1
            for bad in INVALID_KILL_PATTERNS:
                if bad in out:
                    print(f"[INVALID KILL] {mid} hit {bad!r} instead of verification error:\n{out[-800:]}")
                    return 1
            if not any(pat in out for pat in GENUINE_VF_ERROR_PATTERNS):
                print(f"[INVALID KILL] {mid} missing genuine VeriFast error marker:\n{out[-800:]}")
                return 1
            err_line = extract_error_line(out)
            print(f"[KILLED] {mid} ({dt:.2f}s) | {category} | {desc}\n         -> {err_line}")
            killed += 1

        # Restore unmutated smallsort.rs before M16.
        work_ss.write_text(base_text)

        # 3. M16: refinement-checker tamper rejection test.
        tamper_target = "    size_of::<T>() <= 8 // size_of::<u64>()"
        tamper_mut = "    size_of::<T>() <= 16 // size_of::<u64>()"
        if base_text.count(tamper_target) != 1:
            print("FAIL: M16 tamper target not unique")
            return 1
        work_ss.write_text(base_text.replace(tamper_target, tamper_mut, 1))
        env = os.environ.copy()
        env["VFVERSION"] = "26.10"
        t0 = time.monotonic()
        r = subprocess.run(
            [
                str(VF_ROOT / "refinement-checker"),
                "--rustc-args",
                "--edition 2024",
                str(work_with_dir / "lib.rs"),
                str(work_lib),
            ],
            env=env,
            capture_output=True,
            text=True,
            timeout=60,
        )
        dt = time.monotonic() - t0
        out = r.stdout + "\n" + r.stderr
        if r.returncode == 0 or "No refinement errors found" in out:
            print(f"[SURVIVED] M16 (refinement tamper): refinement-checker unexpectedly passed!")
            return 1
        err_line = next((l.strip() for l in out.splitlines() if "Refinement" in l or "mismatch" in l.lower() or "error" in l.lower() or "Fatal" in l), out.splitlines()[-1].strip())
        print(f"[KILLED] M16 ({dt:.2f}s) | Refinement tamper | verified/ diverges from with-directives/\n         -> {err_line}")

    print(f"\nSUMMARY: Positive control PASSED; {killed}/{len(MUTANTS)} VeriFast mutants KILLED + M16 refinement tamper KILLED (16/16 total).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
