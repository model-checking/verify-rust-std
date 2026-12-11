#!/usr/bin/env bash
# Negative soundness and anti-tampering regression suite for Challenge 17 (core::slice).
# Injects 16 genuine UB/safety bugs (must be rejected by VeriFast, not rustc) and
# 5 code-tampering bugs (must be rejected by refinement-checker, not rustc).
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
POS_DIR="$(cd "$SCRIPT_DIR/../mod.rs" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../../.." && pwd)"

# 1. Ensure original/slice/{mod,raw,rotate}.rs match library/core/src/slice/
for f in mod.rs raw.rs rotate.rs; do
  if ! diff -u "$POS_DIR/original/slice/$f" "$REPO_ROOT/library/core/src/slice/$f"; then
    echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
    exit 1
  fi
done

# 2. Build/cache patched VeriFast 26.10 and standalone core sysroot (self-contained for negative CI job)
VF_OUT_DIR="${VF_OUT_DIR:-$HOME/.verifast/toolchains/verifast-26.10-ch17}"
bash "$POS_DIR/verifast-patches/build.sh" "$VF_OUT_DIR"
bash "$POS_DIR/build-sysroot.sh"

TOOLCHAIN="${VF_RUST_TOOLCHAIN:-nightly-2026-09-25}"
RUSTC="$(rustup which --toolchain "$TOOLCHAIN" rustc)"
HOST_TRIPLE="$("$RUSTC" -vV | sed -n 's/^host: //p')"
RUST_TOOLCHAIN_LIB="$("$RUSTC" --print sysroot)/lib"
SYSROOT_DIR="${VF_SYSROOT_DIR:-$REPO_ROOT/library/target/vf_sysroot_slice_mod}"
LIB_DIR="$SYSROOT_DIR/lib/rustlib/$HOST_TRIPLE/lib"
VF_BIN="$VF_OUT_DIR/bin"

export LD_LIBRARY_PATH="$VF_BIN:$RUST_TOOLCHAIN_LIB${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"

python3 - "$POS_DIR" "$VF_BIN" "$LIB_DIR" <<'PY'
import concurrent.futures
import os
import shutil
import subprocess
import sys
import tempfile

pos_dir, vf_bin, lib_dir = sys.argv[1], sys.argv[2], sys.argv[3]

# Each mutant: (id, mode, rel_file, old_snippet, new_snippet, occurrence_index_or_None)
# mode == "vf": must fail VeriFast verification (valid Rust, rejected by VeriFast proof check)
# mode == "rc": must fail refinement-checker (valid Rust, rejected by MIR refinement check)
MUTANTS = [
    # --- 16 VeriFast UB/soundness mutants ---
    (
        "vf_01_split_at_unchecked_oob",
        "vf",
        "verified/slice/mod.rs",
        "unsafe { (from_raw_parts(ptr, mid), from_raw_parts(ptr.add(mid), unchecked_sub(len, mid))) }",
        "unsafe { (from_raw_parts(ptr, mid), from_raw_parts(ptr.add(mid), len)) }",
        None,
    ),
    (
        "vf_02_split_at_mut_unchecked_alias",
        "vf",
        "verified/slice/mod.rs",
        "                from_raw_parts_mut(ptr, mid),\n                from_raw_parts_mut(ptr.add(mid), unchecked_sub(len, mid)),",
        "                from_raw_parts_mut(ptr, mid),\n                from_raw_parts_mut(ptr, unchecked_sub(len, mid)),",
        None,
    ),
    (
        "vf_03_swap_unchecked_oob",
        "vf",
        "verified/slice/mod.rs",
        "ptr::swap(ptr.add(a), ptr.add(b));",
        "ptr::swap(ptr.add(a + 1), ptr.add(b));",
        None,
    ),
    (
        "vf_04_as_chunks_unchecked_bad_len",
        "vf",
        "verified/slice/mod.rs",
        "        // SAFETY: We cast a slice of `new_len * N` elements into\n        // a slice of `new_len` many `N` elements chunks.\n        unsafe { from_raw_parts(self.as_ptr().cast(), new_len) }",
        "        // SAFETY: We cast a slice of `new_len * N` elements into\n        // a slice of `new_len` many `N` elements chunks.\n        unsafe { from_raw_parts(self.as_ptr().cast(), self.len()) }",
        None,
    ),
    (
        "vf_05_first_chunk_mut_off_by_one",
        "vf",
        "verified/slice/mod.rs",
        "        if self.len() < N {\n            None\n        } else {\n            //@ slice_full_borrow_to_prefix_array::<T, N>(k, q, t, self, (strip_pointer_metadata(self as pointer) as *T) as *[T; N]);",
        "        if false && self.len() < N {\n            None\n        } else {\n            //@ slice_full_borrow_to_prefix_array::<T, N>(k, q, t, self, (strip_pointer_metadata(self as pointer) as *T) as *[T; N]);",
        None,
    ),
    (
        "vf_06_as_chunks_zero_chunk_size",
        "vf",
        "verified/slice/mod.rs",
        'assert!(N != 0, "chunk size must be non-zero");',
        '// MUTANT: removed N != 0 check',
        0,
    ),
    (
        "vf_07_as_flattened_zst_overflow",
        "vf",
        "verified/slice/mod.rs",
        '            self.len().checked_mul(N).expect("slice len overflow")',
        '            unsafe { self.len().unchecked_mul(N) }',
        0,
    ),
    (
        "vf_08_as_simd_skip_size_assert",
        "vf",
        "verified/slice/mod.rs",
        "        assert_eq!(size_of::<Simd<T, LANES>>(), size_of::<[T; LANES]>());\n\n        //@ std::simd_align_to_share_sound::<T, LANES>();",
        "        // MUTANT: removed SIMD size assert\n\n        //@ std::simd_align_to_share_sound::<T, LANES>();",
        None,
    ),
    (
        "vf_09_get_disjoint_mut_skip_validation",
        "vf",
        "verified/slice/mod.rs",
        "        get_disjoint_check_valid(&indices, self.len())?;",
        "        // MUTANT: skipped disjointness & bounds validation",
        None,
    ),
    (
        "vf_10_copy_from_slice_skip_len_check",
        "vf",
        "verified/slice/mod.rs",
        "    if dest.len() != src.len() {\n        len_mismatch_fail(dest.len(), src.len());\n    }",
        "    if false && dest.len() != src.len() {\n        len_mismatch_fail(dest.len(), src.len());\n    }",
        None,
    ),
    (
        "vf_11_copy_within_oob_dest",
        "vf",
        "verified/slice/mod.rs",
        "            let dest_ptr = ptr.add(dest);",
        "            let dest_ptr = ptr.add(dest + 1);",
        None,
    ),
    (
        "vf_12_swap_with_slice_skip_len_assert",
        "vf",
        "verified/slice/mod.rs",
        '        assert!(self.len() == other.len(), "destination and source slices have different lengths");',
        '        // MUTANT: removed slice length equality assertion',
        None,
    ),
    (
        "vf_13_binary_search_by_oob_mid",
        "vf",
        "verified/slice/mod.rs",
        "            let mid = base + half;",
        "            let mid = base + size;",
        None,
    ),
    (
        "vf_14_partition_dedup_by_alias",
        "vf",
        "verified/slice/mod.rs",
        "let prev_ptr_write = ptr.add(next_write - 1);",
        "let prev_ptr_write = ptr.add(next_write);",
        None,
    ),
    (
        "vf_15_rotate_gcd_oob",
        "vf",
        "verified/slice/rotate.rs",
        "    let x = unsafe { mid.sub(left) };",
        "    let x = unsafe { mid.sub(left + 1) };",
        None,
    ),
    (
        "vf_16_rotate_swap_oob",
        "vf",
        "verified/slice/rotate.rs",
        "                    ptr::swap_nonoverlapping(mid.sub(right), mid, right);",
        "                    ptr::swap_nonoverlapping(mid.sub(right), mid.add(1), right);",
        None,
    ),
    # --- 5 refinement-checker anti-tampering mutants ---
    (
        "rc_01_revswap_index_tamper",
        "rc",
        "verified/slice/mod.rs",
        "mem::swap(&mut a[i], &mut b[n - 1 - i]);",
        "mem::swap(&mut a[0], &mut b[n - 1 - i]);",
        None,
    ),
    (
        "rc_02_rotate_left_mid_tamper",
        "rc",
        "verified/slice/mod.rs",
        "rotate::ptr_rotate(mid, p.add(mid), k);",
        "rotate::ptr_rotate(mid, p, k);",
        0,
    ),
    (
        "rc_03_copy_from_slice_drop_copy",
        "rc",
        "verified/slice/mod.rs",
        "        ptr::copy_nonoverlapping(src.as_ptr(), dest.as_mut_ptr(), dest.len());",
        "        let _ = (src.as_ptr(), dest.as_mut_ptr(), dest.len());",
        None,
    ),
    (
        "rc_04_swap_with_slice_drop_swap",
        "rc",
        "verified/slice/mod.rs",
        "            ptr::swap_nonoverlapping(self.as_mut_ptr(), other.as_mut_ptr(), self.len());",
        "            let _ = (self.as_mut_ptr(), other.as_mut_ptr(), self.len());",
        None,
    ),
    (
        "rc_05_get_disjoint_mut_bypass_check",
        "rc",
        "verified/slice/mod.rs",
        "        get_disjoint_check_valid(&indices, self.len())?;",
        "        if false { get_disjoint_check_valid(&indices, self.len())?; }",
        None,
    ),
]

def apply_mutation(path, old, new, occ):
    text = open(path).read()
    cnt = text.count(old)
    if occ is None:
        assert cnt == 1, f"Expected 1 occurrence of {old!r} in {path}, found {cnt}"
        text = text.replace(old, new, 1)
    else:
        assert cnt > occ, f"Expected >{occ} occurrences of {old!r} in {path}, found {cnt}"
        parts = text.split(old)
        text = old.join(parts[: occ + 1]) + new + old.join(parts[occ + 1 :])
    open(path, "w").write(text)

def run_mutant(spec):
    mid, mode, rel_file, old, new, occ = spec
    work = tempfile.mkdtemp(prefix=f"ch17_neg_{mid}_")
    try:
        shutil.copytree(os.path.join(pos_dir, "original"), os.path.join(work, "original"))
        shutil.copytree(os.path.join(pos_dir, "verified"), os.path.join(work, "verified"))
        out_dir = os.path.join(work, "out")
        os.makedirs(out_dir)

        target = os.path.join(work, rel_file)
        apply_mutation(target, old, new, occ)

        rustc_args = (
            f"--edition=2024 --crate-type=lib --crate-name=vrs_slice_mod --out-dir {out_dir} "
            f"-C debug-assertions=on "
            f"--extern core={lib_dir}/libcore_noslice.rlib "
            f"--extern safety={lib_dir}/libsafety.so "
            f"-L dependency={lib_dir} -Z force-unstable-if-unmarked -A warnings"
        )

        if mode == "vf":
            cmd = [
                os.path.join(vf_bin, "verifast"),
                "-ignore_unwind_paths",
                "-skip_specless_fns",
                "-extern_spec",
                f"std={os.path.join(work, 'verified', 'std_extra.rsspec')}",
                "-rustc_args",
                rustc_args,
                "verified/lib.rs",
            ]
        else:
            cmd = [
                os.path.join(vf_bin, "refinement-checker"),
                "--rustc-args",
                rustc_args,
                "original/lib.rs",
                "verified/lib.rs",
            ]

        proc = subprocess.run(cmd, cwd=work, capture_output=True, text=True)
        combined = proc.stdout + "\n" + proc.stderr

        # Must fail (non-zero exit), and must NOT be a rustc compilation error!
        if proc.returncode == 0:
            return (mid, False, f"UNEXPECTED PASS (exit 0)! Output tail:\n{combined[-500:]}")
        if "error[E" in combined or "aborting due to" in combined:
            return (mid, False, f"RUSTC COMPILE ERROR (not a verification rejection):\n{combined[-600:]}")
        if mode == "vf":
            if "error:" not in combined:
                return (mid, False, f"NO VERIFAST ERROR MESSAGE:\n{combined[-500:]}")
            err_line = next((l.strip() for l in combined.splitlines() if "error:" in l), "")
            return (mid, True, err_line)
        else:
            err_line = next((l.strip() for l in combined.splitlines() if l.strip()), f"exit {proc.returncode}")
            last_lines = [l.strip() for l in combined.splitlines() if l.strip()][-3:]
            return (mid, True, " | ".join(last_lines))
    finally:
        shutil.rmtree(work, ignore_errors=True)

workers = min(4, max(1, os.cpu_count() or 2))
print(f"Running {len(MUTANTS)} negative mutants with {workers} parallel workers...")
failures = []
with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
    for mid, ok, detail in ex.map(run_mutant, MUTANTS):
        status = "REJECTED (expected)" if ok else "FAILED"
        print(f"  [{status}] {mid}: {detail}")
        if not ok:
            failures.append((mid, detail))

if failures:
    print(f"\nERROR: {len(failures)}/{len(MUTANTS)} negative tests did not behave as expected!", file=sys.stderr)
    sys.exit(1)

print(f"\nNegative suite PASSED: all {len(MUTANTS)}/{len(MUTANTS)} mutants rejected as expected (16 VeriFast UB + 5 refinement-checker anti-tampering).")
PY
