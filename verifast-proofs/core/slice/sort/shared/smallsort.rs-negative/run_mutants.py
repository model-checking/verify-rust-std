#!/usr/bin/env python3
"""Negative mutation, pin-enforcement & refinement-rejection test suite for Challenge 8 (smallsort.rs).

Verifies:
1. Positive controls (unmutated Pass 1 `verified/` and Pass 2 `verified_default/` code
   both pass VeriFast with `0 errors found` and >= 1 verified statement, and `check_pins.py`
   passes on the unmutated proof tree).
2. 20 targeted 1-line UB and functional-sorting mutations across Pass 1 (`verified/`),
   Pass 2 (`verified_default/`), the two-step `[0, len_div_2]` loop, and trait `small_sort`
   impls are genuinely rejected by unmodified stock VeriFast 26.10 (requiring specific
   verification-failure diagnostics and explicitly rejecting parse/syntax/type/compile errors).
3. 2 structural-pin tamper tests (`M21`: planting `mem::forget(gap_guard);` at the end of
   `insert_tail` across all proof trees; `M22`: mutating `[offset0, offset1]` to
   `[offset0, offset0]` in `extend_both_halves__VeriFast_wrapper`) are rejected by `check_pins.py`.
4. 2 refinement-checker tamper tests (Pass 1 `verified/` and Pass 2 `verified_default/`)
   are rejected when verified trees diverge from `with-directives/`.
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

# Reject compile/parse/type errors as mutant kills.
INVALID_KILL_PATTERNS = (
    "Parse error",
    "Syntax error",
    "Type error",
    "Unexpected token",
    "Cannot resolve",
    "No such ",
    "Incorrect number of arguments",
    "error[E",
    "aborting due to",
    "rustc failed",
)

# Require an explicit VeriFast verification-failure diagnostic (no generic `error:` catch-all).
GENUINE_VF_ERROR_PATTERNS = (
    "Cannot prove",
    "No matching heap chunks",
    "Pointer may be out of bounds",
    "Potential arithmetic overflow",
    "Assertion might not hold",
    "Heap chunks leaked",
    "Leakage of heap chunks",
    "Cannot refine",
)

# (id, tree, impl_marker, fn_marker, target_snippet, mutant_snippet, category, description)
MUTANTS = [
    (
        "M01",
        "verified",
        "",
        "pub fn insertion_sort_shift_left<",
        "                tail = tail.add(1);",
        "                tail = tail.add(2);",
        "UB (OOB pointer arithmetic)",
        "insertion_sort_shift_left steps tail by 2 instead of 1",
    ),
    (
        "M02",
        "verified",
        "",
        "pub fn insertion_sort_shift_left<",
        "    if offset == 0 || offset > len {",
        "    if offset > len {",
        "UB (missing precondition guard)",
        "insertion_sort_shift_left omits offset == 0 check",
    ),
    (
        "M03",
        "verified",
        "",
        "unsafe fn insert_tail<",
        "        let mut sift = tail.sub(1);",
        "        let mut sift = tail.sub(2);",
        "UB (pointer underflow)",
        "insert_tail subtracts 2 from tail instead of 1",
    ),
    (
        "M04",
        "verified",
        "",
        "    fn drop(&mut self)",
        "            ptr::copy_nonoverlapping(self.src, self.dst, self.len);",
        "            ptr::copy_nonoverlapping(self.src, self.dst, 2);",
        "UB (OOB copy in Drop)",
        "CopyOnDrop::drop copies 2 elements instead of self.len (OOB when len < 2)",
    ),
    (
        "M05",
        "verified",
        "",
        "unsafe fn swap_if_less<",
        "        let should_swap = call_is_less__VeriFast_wrapper(is_less, &*v_b, &*v_a);",
        "        let should_swap = !call_is_less__VeriFast_wrapper(is_less, &*v_b, &*v_a);",
        "Functional (inverted comparator)",
        "swap_if_less negates comparator result",
    ),
    (
        "M06",
        "verified",
        "",
        "unsafe fn swap_if_less<",
        "        ptr::copy(v_a_swap, v_a, 1);",
        "        ptr::copy(v_b_swap, v_a, 1);",
        "Functional (broken permutation)",
        "swap_if_less duplicates v_b_swap into v_a",
    ),
    (
        "M07",
        "verified",
        "",
        "pub unsafe fn sort4_stable<",
        "        let a = v_base.add(c1 as usize);",
        "        let a = v_base.add(!c1 as usize);",
        "Functional (broken sort4 ordering)",
        "sort4_stable inverts c1 selection for pointer a",
    ),
    (
        "M08",
        "verified",
        "",
        "pub unsafe fn sort4_stable<",
        "        let c2 = call_is_less__VeriFast_wrapper(is_less, &*v_base.add(3), &*v_base.add(2));",
        "        let c2 = call_is_less__VeriFast_wrapper(is_less, &*v_base.add(4), &*v_base.add(2));",
        "UB (OOB read in sort4)",
        "sort4_stable reads v_base.add(4) past 4-element buffer",
    ),
    (
        "M09",
        "verified",
        "",
        "unsafe fn merge_up<",
        "        left_src = left_src.add(is_l as usize);",
        "        left_src = left_src.add(!is_l as usize);",
        "Functional/UB (wrong merge_up advance)",
        "merge_up advances left_src on !is_l instead of is_l",
    ),
    (
        "M10",
        "verified",
        "",
        "unsafe fn merge_down<",
        "        dst = dst.sub(1);",
        "        dst = dst.sub(2);",
        "UB (wrong merge_down output stride)",
        "merge_down decrements dst by 2 instead of 1",
    ),
    (
        "M11",
        "verified",
        "",
        "fn sort9_optimal<",
        "        swap_if_less(v_base, 3, 4, is_less);\n        //@ assert v_base[..9] |-> ?s24;",
        "        swap_if_less(v_base, 4, 3, is_less);\n        //@ assert v_base[..9] |-> ?s24;",
        "Functional (sorting network wire bug)",
        "sort9_optimal reverses wire (3, 4) to (4, 3)",
    ),
    (
        "M12",
        "verified",
        "",
        "fn sort13_optimal<",
        "        swap_if_less(v_base, 5, 6, is_less);\n        //@ assert v_base[..13] |-> ?s45;",
        "        swap_if_less(v_base, 6, 5, is_less);\n        //@ assert v_base[..13] |-> ?s45;",
        "Functional (sorting network wire bug)",
        "sort13_optimal reverses wire (5, 6) to (6, 5)",
    ),
    (
        "M13",
        "verified",
        "",
        "fn small_sort_general_with_scratch<",
        "    if scratch.len() < len + 16 {",
        "    if scratch.len() < len + 8 {",
        "UB (insufficient scratch guard)",
        "small_sort_general_with_scratch checks len + 8 instead of len + 16",
    ),
    (
        "M14",
        "verified",
        "",
        "fn small_sort_network<",
        "    if len > SMALL_SORT_NETWORK_SCRATCH_LEN {",
        "    if len > SMALL_SORT_NETWORK_SCRATCH_LEN + 8 {",
        "UB (stack scratch buffer overflow)",
        "small_sort_network allows len > 32 into 32-element stack array",
    ),
    (
        "M15",
        "verified",
        "",
        "unsafe fn bidirectional_merge<",
        "        let mut right = src.add(len_div_2);",
        "        let mut right = src.add(len_div_2 + 1);",
        "UB/Functional (wrong bimerge start)",
        "bidirectional_merge starts right pointer at len_div_2 + 1",
    ),
    (
        "M16",
        "verified",
        "impl<T: FreezeMarker + CopyMarker> UnstableSmallSortFreezeTypeImpl for T",
        "    fn small_sort<",
        "        } else if (size_of::<T>() * SMALL_SORT_GENERAL_SCRATCH_LEN) <= MAX_STACK_ARRAY_SIZE {\n            small_sort_general(v, is_less);\n        } else {\n            small_sort_fallback(v, is_less);\n        }",
        "        } else if (size_of::<T>() * SMALL_SORT_GENERAL_SCRATCH_LEN) <= MAX_STACK_ARRAY_SIZE {\n            small_sort_general(v, is_less);\n        } else {\n            let _ = (v, is_less);\n        }",
        "Functional (Pass 1 trait impl)",
        "specialized UnstableSmallSortFreezeTypeImpl::small_sort omits fallback sort",
    ),
    (
        "M17",
        "verified_default",
        "impl<T> StableSmallSortTypeImpl for T",
        "    default fn small_sort<",
        "        if v.len() >= 2 {\n            /*@ {\n                match lt_opt {\n                    none => {}\n                    some(lt) => {\n                        length_take(1, vs0);\n                        sorted_by_len_le_1(lt, take(1, vs0));\n                    }\n                }\n            } @*/\n            insertion_sort_shift_left(v, 1, is_less);",
        "        if v.len() >= 3 {\n            /*@ {\n                match lt_opt {\n                    none => {}\n                    some(lt) => {\n                        length_take(1, vs0);\n                        sorted_by_len_le_1(lt, take(1, vs0));\n                    }\n                }\n            } @*/\n            insertion_sort_shift_left(v, 1, is_less);",
        "Functional (Pass 2 default trait impl)",
        "default StableSmallSortTypeImpl::small_sort checks v.len() >= 3 (skips len == 2)",
    ),
    (
        "M18",
        "verified_default",
        "impl<T: FreezeMarker> UnstableSmallSortFreezeTypeImpl for T",
        "    default fn small_sort<",
        "        if (size_of::<T>() * SMALL_SORT_GENERAL_SCRATCH_LEN) <= MAX_STACK_ARRAY_SIZE {\n            small_sort_general(v, is_less);\n        } else {\n            small_sort_fallback(v, is_less);\n        }",
        "        if (size_of::<T>() * SMALL_SORT_GENERAL_SCRATCH_LEN) <= MAX_STACK_ARRAY_SIZE {\n            let _ = (v, is_less);\n        } else {\n            small_sort_fallback(v, is_less);\n        }",
        "Functional (Pass 2 default trait impl)",
        "default UnstableSmallSortFreezeTypeImpl::small_sort omits small_sort_general",
    ),
    (
        "M19",
        "verified",
        "",
        "fn small_sort_general_with_scratch<",
        "        let offset0: usize = 0;\n        extend_both_halves__VeriFast_wrapper(\n            v_base,\n            scratch_base,\n            len,\n            len_div_2,\n            presorted_len,\n            offset0,\n            len_div_2,\n            is_less,\n        );",
        "        let offset0: usize = 0;\n        extend_both_halves__VeriFast_wrapper(\n            v_base,\n            scratch_base,\n            len,\n            len_div_2,\n            presorted_len,\n            offset0,\n            offset0,\n            is_less,\n        );",
        "UB/Functional ([0, len_div_2] -> [0, 0])",
        "small_sort_general_with_scratch passes [0, 0] instead of [0, len_div_2] to extend_both_halves",
    ),
    (
        "M20",
        "verified",
        "",
        "unsafe fn extend_both_halves_steps__VeriFast_wrapper<",
        "    extend_presorted_half__VeriFast_wrapper(\n        v_base,\n        scratch_base,\n        len,\n        len_div_2,\n        presorted_len,\n        offset1,\n        is_less,\n    );",
        "    extend_presorted_half__VeriFast_wrapper(\n        v_base,\n        scratch_base,\n        len,\n        len_div_2,\n        presorted_len,\n        offset0,\n        is_less,\n    );",
        "UB/Functional (two-step loop skips right half)",
        "extend_both_halves_steps repeats offset0 instead of extending offset1 (len_div_2)",
    ),
]


def find_fn_line(src: str, impl_marker: str, fn_marker: str) -> int:
    in_blk = impl_marker == ""
    for idx, line in enumerate(src.splitlines(), 1):
        if not in_blk:
            if line.startswith(impl_marker):
                in_blk = True
            continue
        if line.startswith(fn_marker):
            return idx
    raise RuntimeError(f"Could not find impl={impl_marker!r} fn={fn_marker!r}")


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


def extract_stmts(output: str) -> int:
    m = re.findall(r"0 errors found \((\d+) statements verified\)", output)
    return int(m[-1]) if m else 0


def extract_error_line(output: str) -> str:
    for line in output.splitlines():
        if any(pat in line for pat in GENUINE_VF_ERROR_PATTERNS):
            return line.strip()
    for line in output.splitlines():
        if "error:" in line:
            return line.strip()
    return output.splitlines()[-1].strip() if output.splitlines() else "(no output)"


def main() -> int:
    src_original = PROOF_DIR / "original"
    src_verified = PROOF_DIR / "verified"
    src_verified_def = PROOF_DIR / "verified_default"
    src_with_dir = PROOF_DIR / "with-directives"
    check_pins_py = PROOF_DIR / "check_pins.py"
    base_texts = {
        "original": (src_original / "slice/sort/shared/smallsort.rs").read_text(),
        "with-directives": (src_with_dir / "slice/sort/shared/smallsort.rs").read_text(),
        "verified": (src_verified / "slice/sort/shared/smallsort.rs").read_text(),
        "verified_default": (src_verified_def / "slice/sort/shared/smallsort.rs").read_text(),
    }

    with tempfile.TemporaryDirectory(prefix="ch8_neg_") as tmp:
        tmp_dir = pathlib.Path(tmp)
        work_trees = {
            "original": tmp_dir / "original",
            "with-directives": tmp_dir / "with-directives",
            "verified": tmp_dir / "verified",
            "verified_default": tmp_dir / "verified_default",
        }
        shutil.copytree(src_original, work_trees["original"])
        shutil.copytree(src_with_dir, work_trees["with-directives"])
        shutil.copytree(src_verified, work_trees["verified"])
        shutil.copytree(src_verified_def, work_trees["verified_default"])
        shutil.copy2(PROOF_DIR / "non_vacuity_client.rs", tmp_dir / "non_vacuity_client.rs")
        work_with_dir = work_trees["with-directives"]

        # 1. Positive controls: unmutated Pass 1, Pass 2, and check_pins.py MUST pass.
        for label, tree, imp, fn_m in (
            ("Pass 1 swap_if_less", "verified", "", "unsafe fn swap_if_less<"),
            ("Pass 2 default StableSmallSortTypeImpl::small_sort", "verified_default", "impl<T> StableSmallSortTypeImpl for T", "    default fn small_sort<"),
        ):
            w_lib = work_trees[tree] / "lib.rs"
            w_ss = work_trees[tree] / "slice/sort/shared/smallsort.rs"
            ctrl_line = find_fn_line(base_texts[tree], imp, fn_m)
            rc, out, dt = run_vf_focus(w_lib, w_ss, ctrl_line)
            stmts = extract_stmts(out)
            if rc != 0 or stmts < 1:
                print(f"FAIL: Positive control {label} failed (rc={rc}, stmts={stmts}):\n{out[-1000:]}")
                return 1
            print(f"[PASS] Positive control ({label}): 0 errors found ({stmts} stmts, {dt:.2f}s)")

        t0 = time.monotonic()
        r_pin = subprocess.run(
            [sys.executable, str(check_pins_py), str(tmp_dir)],
            capture_output=True,
            text=True,
            timeout=30,
        )
        dt = time.monotonic() - t0
        if r_pin.returncode != 0:
            print(f"FAIL: Positive control check_pins.py failed:\n{r_pin.stdout}\n{r_pin.stderr}")
            return 1
        print(f"[PASS] Positive control (check_pins.py): {r_pin.stdout.strip()} ({dt:.2f}s)")

        # 2. Run all 20 VeriFast 1-line UB & functional mutants across Pass 1 and Pass 2.
        killed = 0
        for mid, tree, imp_marker, fn_marker, target, replacement, category, desc in MUTANTS:
            base_text = base_texts[tree]
            count = base_text.count(target)
            if count != 1:
                print(f"FAIL: {mid} target matched {count} times in {tree} (expected 1): {target!r}")
                return 1
            mutated = base_text.replace(target, replacement, 1)
            w_lib = work_trees[tree] / "lib.rs"
            w_ss = work_trees[tree] / "slice/sort/shared/smallsort.rs"
            w_ss.write_text(mutated)
            line_no = find_fn_line(mutated, imp_marker, fn_marker)
            rc, out, dt = run_vf_focus(w_lib, w_ss, line_no)
            # Restore immediately so trees stay clean.
            w_ss.write_text(base_text)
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

        # 3. M21 & M22: structural-pin rejection tests via check_pins.py.
        pin_killed = 0

        # M21: plant `mem::forget(gap_guard);` at the end of `insert_tail` across ALL 4 proof copies.
        m21_orig_target = "            if !is_less(&tmp, &*sift) {\n                break;\n            }\n        }\n    }\n}"
        m21_orig_mut = "            if !is_less(&tmp, &*sift) {\n                break;\n            }\n        }\n        mem::forget(gap_guard);\n    }\n}"
        m21_ver_target = "                close_points_to(&gap_guard);\n            } @*/\n        }"
        m21_ver_mut = "                close_points_to(&gap_guard);\n            } @*/\n            mem::forget(gap_guard);\n        }"
        for tree, tgt, rep in (
            ("original", m21_orig_target, m21_orig_mut),
            ("with-directives", m21_orig_target, m21_orig_mut),
            ("verified", m21_ver_target, m21_ver_mut),
            ("verified_default", m21_ver_target, m21_ver_mut),
        ):
            if base_texts[tree].count(tgt) != 1:
                print(f"FAIL: M21 target not unique in {tree}")
                return 1
            (work_trees[tree] / "slice/sort/shared/smallsort.rs").write_text(
                base_texts[tree].replace(tgt, rep, 1)
            )
        t0 = time.monotonic()
        r_m21 = subprocess.run(
            [sys.executable, str(check_pins_py), str(tmp_dir)],
            capture_output=True,
            text=True,
            timeout=30,
        )
        dt = time.monotonic() - t0
        for tree in ("original", "with-directives", "verified", "verified_default"):
            (work_trees[tree] / "slice/sort/shared/smallsort.rs").write_text(base_texts[tree])
        out_m21 = (r_m21.stdout + "\n" + r_m21.stderr).strip()
        if r_m21.returncode == 0 or "insert_tail SHA-256 pin mismatch" not in out_m21:
            print(f"[SURVIVED] M21 (insert_tail mem::forget(gap_guard)): unexpected pass/output:\n{out_m21}")
            return 1
        err_m21 = next((l.strip() for l in out_m21.splitlines() if "ERROR:" in l), out_m21.splitlines()[0])
        print(f"[KILLED] M21 ({dt:.2f}s) | UB (skipped drop guard) | insert_tail plants mem::forget(gap_guard) across all proof copies\n         -> {err_m21}")
        pin_killed += 1

        # M22: tamper with `extend_both_halves__VeriFast_wrapper` bridge body (`[offset0, offset0]`).
        m22_target = "    for offset in [offset0, offset1] {"
        m22_mut = "    for offset in [offset0, offset0] {"
        if base_texts["verified"].count(m22_target) != 1:
            print("FAIL: M22 target not unique in verified")
            return 1
        (work_trees["verified"] / "slice/sort/shared/smallsort.rs").write_text(
            base_texts["verified"].replace(m22_target, m22_mut, 1)
        )
        t0 = time.monotonic()
        r_m22 = subprocess.run(
            [sys.executable, str(check_pins_py), str(tmp_dir)],
            capture_output=True,
            text=True,
            timeout=30,
        )
        dt = time.monotonic() - t0
        (work_trees["verified"] / "slice/sort/shared/smallsort.rs").write_text(base_texts["verified"])
        out_m22 = (r_m22.stdout + "\n" + r_m22.stderr).strip()
        if r_m22.returncode == 0 or "extend_both_halves__VeriFast_wrapper body SHA-256 pin mismatch" not in out_m22:
            print(f"[SURVIVED] M22 (extend_both_halves bridge body tamper): unexpected pass/output:\n{out_m22}")
            return 1
        err_m22 = next((l.strip() for l in out_m22.splitlines() if "ERROR:" in l), out_m22.splitlines()[0])
        print(f"[KILLED] M22 ({dt:.2f}s) | Bridge-body tamper (verified) | extend_both_halves__VeriFast_wrapper loops [offset0, offset0]\n         -> {err_m22}")
        pin_killed += 1

        # 4. M23 & M24: refinement-checker tamper rejection tests (Pass 1 & Pass 2).
        tamper_target = "    size_of::<T>() <= 8 // size_of::<u64>()"
        tamper_mut = "    size_of::<T>() <= 16 // size_of::<u64>()"
        env = os.environ.copy()
        env["VFVERSION"] = "26.10"
        ref_killed = 0
        for mid, tree in (("M23", "verified"), ("M24", "verified_default")):
            base_text = base_texts[tree]
            if base_text.count(tamper_target) != 1:
                print(f"FAIL: {mid} tamper target not unique in {tree}")
                return 1
            w_lib = work_trees[tree] / "lib.rs"
            w_ss = work_trees[tree] / "slice/sort/shared/smallsort.rs"
            w_ss.write_text(base_text.replace(tamper_target, tamper_mut, 1))
            t0 = time.monotonic()
            r = subprocess.run(
                [
                    str(VF_ROOT / "refinement-checker"),
                    "--rustc-args",
                    "--edition 2024",
                    str(work_with_dir / "lib.rs"),
                    str(w_lib),
                ],
                env=env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            dt = time.monotonic() - t0
            w_ss.write_text(base_text)
            out = r.stdout + "\n" + r.stderr
            if r.returncode == 0 or "No refinement errors found" in out:
                print(f"[SURVIVED] {mid} (refinement tamper {tree}): refinement-checker unexpectedly passed!")
                return 1
            err_line = next(
                (l.strip() for l in out.splitlines() if "Refinement" in l or "not equal" in l or "mismatch" in l.lower() or "ERROR:" in l),
                out.splitlines()[-1].strip(),
            )
            print(f"[KILLED] {mid} ({dt:.2f}s) | Refinement tamper ({tree}) | {tree}/ diverges from with-directives/\n         -> {err_line}")
            ref_killed += 1

    total = killed + pin_killed + ref_killed
    print(f"\nSUMMARY: 3/3 positive controls PASSED; {killed}/{len(MUTANTS)} VeriFast mutants KILLED + {pin_killed}/2 structural-pin tampers KILLED + {ref_killed}/2 refinement tampers KILLED ({total}/{len(MUTANTS) + 4} total).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
