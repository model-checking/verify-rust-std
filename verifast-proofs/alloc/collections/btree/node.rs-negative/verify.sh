#!/usr/bin/env bash
# Negative soundness and anti-tampering regression suite for Challenge 4 (alloc::collections::btree::node).
# Injects 16 bugs that VeriFast must reject (not rustc): 11 memory-safety bugs (out-of-bounds
# accesses, wrong deallocation layouts, vf_01 to vf_11) and 5 bugs that break a B-tree invariant
# stated in a contract without being undefined behavior by themselves (vf_12 to vf_16).
# Also injects 5 code-tampering bugs that refinement-checker must reject (not rustc).
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
POS_DIR="$(cd "$SCRIPT_DIR/../node.rs" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../../../.." && pwd)"

# 1. Ensure original/btree/{node,borrow}.rs match library/alloc/src/collections/btree/
for f in node.rs borrow.rs; do
  if ! diff -u "$POS_DIR/original/btree/$f" "$REPO_ROOT/library/alloc/src/collections/btree/$f"; then
    echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
    exit 1
  fi
done

# 2. Build/cache patched VeriFast 26.10 (self-contained for negative CI job)
VF_OUT_DIR="${VF_OUT_DIR:-$HOME/.verifast/toolchains/verifast-26.10-ch4}"
bash "$POS_DIR/verifast-patches/build.sh" "$VF_OUT_DIR"

TOOLCHAIN="${VF_RUST_TOOLCHAIN:-nightly-2026-09-25}"
RUSTC="$(rustup which --toolchain "$TOOLCHAIN" rustc)"
RUST_TOOLCHAIN_LIB="$("$RUSTC" --print sysroot)/lib"
VF_BIN="$VF_OUT_DIR/bin"

export LD_LIBRARY_PATH="$VF_BIN:$RUST_TOOLCHAIN_LIB${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"

python3 - "$POS_DIR" "$VF_BIN" <<'PY'
import concurrent.futures
import os
import shutil
import subprocess
import sys
import tempfile

pos_dir, vf_bin = sys.argv[1], sys.argv[2]

# Each mutant: (id, mode, rel_file, old_snippet, new_snippet, occurrence_index_or_None)
# mode == "vf": must fail VeriFast verification (valid Rust, rejected by VeriFast proof check)
# mode == "rc": must fail refinement-checker (valid Rust, rejected by MIR refinement check)
MUTANTS = [
    # --- 16 VeriFast mutants: 11 memory-safety (vf_01 to vf_11), 5 contract/invariant (vf_12 to vf_16) ---
    (
        "vf_01_keys_oob_uninit_slice",
        "vf",
        "verified/btree/node.rs",
        "let sub = unsafe { leaf.keys.get_unchecked(..usize::from(leaf.len)) };",
        "let sub = unsafe { leaf.keys.get_unchecked(..usize::from(leaf.len) + 1) };",
        None,
    ),
    (
        "vf_02_descend_oob_edge",
        "vf",
        "verified/btree/node.rs",
        "let edge_ref = unsafe { (*parent_ptr).edges.get_unchecked(self.idx) };",
        "let edge_ref = unsafe { (*parent_ptr).edges.get_unchecked(self.idx + 1) };",
        None,
    ),
    (
        "vf_03_into_kv_oob_key",
        "vf",
        "verified/btree/node.rs",
        "let k_mu_ref = unsafe { leaf.keys.get_unchecked(self.idx) };",
        "let k_mu_ref = unsafe { leaf.keys.get_unchecked(self.idx + 1) };",
        0,
    ),
    (
        "vf_04_pop_internal_level_wrong_layout",
        "vf",
        "verified/btree/node.rs",
        "alloc.deallocate/*@::<A, 'a>@*/(top.cast(), Layout::new::<InternalNode<K, V>>());",
        "alloc.deallocate/*@::<A, 'a>@*/(top.cast(), Layout::new::<LeafNode<K, V>>());",
        None,
    ),
    (
        "vf_05_deallocate_and_ascend_wrong_layout",
        "vf",
        "verified/btree/node.rs",
        "                    node.cast(),\n                    if height > 0 {\n                        Layout::new::<InternalNode<K, V>>()\n                    } else {\n                        Layout::new::<LeafNode<K, V>>()\n                    },",
        "                    node.cast(),\n                    if height == 0 {\n                        Layout::new::<InternalNode<K, V>>()\n                    } else {\n                        Layout::new::<LeafNode<K, V>>()\n                    },",
        None,
    ),
    (
        "vf_06_push_leaf_oob_slot",
        "vf",
        "verified/btree/node.rs",
        "let k_slot = self.key_area_mut/*@::<'a, K, V, marker::Leaf, usize, std::mem::MaybeUninit<K>, 'a>@*/(idx);",
        "let k_slot = self.key_area_mut/*@::<'a, K, V, marker::Leaf, usize, std::mem::MaybeUninit<K>, 'a>@*/(idx + 1);",
        0,
    ),
    (
        "vf_07_slice_insert_oob_copy",
        "vf",
        "verified/btree/node.rs",
        "ptr::copy(slice_ptr.add(idx), slice_ptr.add(idx + 1), len - idx - 1);",
        "ptr::copy(slice_ptr.add(idx), slice_ptr.add(idx + 1), len - idx);",
        None,
    ),
    (
        "vf_08_slice_remove_oob_copy",
        "vf",
        "verified/btree/node.rs",
        "ptr::copy(slice_ptr.add(idx + 1), slice_ptr.add(idx), len - idx - 1);",
        "ptr::copy(slice_ptr.add(idx + 1), slice_ptr.add(idx), len - idx);",
        None,
    ),
    (
        "vf_09_slice_shl_oob_copy",
        "vf",
        "verified/btree/node.rs",
        "ptr::copy(slice_ptr.add(distance), slice_ptr, slice.len() - distance);",
        "ptr::copy(slice_ptr.add(distance), slice_ptr, slice.len());",
        None,
    ),
    (
        "vf_10_slice_shr_oob_copy",
        "vf",
        "verified/btree/node.rs",
        "ptr::copy(slice_ptr, slice_ptr.add(distance), slice.len() - distance);",
        "ptr::copy(slice_ptr, slice_ptr.add(distance), slice.len());",
        None,
    ),
    (
        "vf_11_move_to_slice_skip_len_assert",
        "vf",
        "verified/btree/node.rs",
        "assert!(src.len() == dst.len());",
        "// MUTANT: skipped slice length equality assertion",
        None,
    ),
    (
        "vf_12_do_merge_nodes_skip_parent_links",
        "vf",
        "verified/btree/node.rs",
        "left_node_in.correct_childrens_parent_links_range/*@::<'a, K, V, 'a>@*/(old_left_len + 1..new_left_len + 1);",
        "// MUTANT: skipped updating moved children parent links",
        None,
    ),
    (
        "vf_13_do_merge_nodes_wrong_edge_idx",
        "vf",
        "verified/btree/node.rs",
        "slice_remove_in_array({ p_edges }, parent_idx + 1);",
        "slice_remove_in_array({ p_edges }, parent_idx);",
        None,
    ),
    (
        "vf_14_bulk_steal_left_wrong_new_len",
        "vf",
        "verified/btree/node.rs",
        "let new_right_len = old_right_len + count;",
        "let new_right_len = old_right_len + count + 1;",
        None,
    ),
    (
        "vf_15_bulk_steal_right_wrong_new_len",
        "vf",
        "verified/btree/node.rs",
        "let new_left_len = old_left_len + count;",
        "let new_left_len = old_left_len + count + 1;",
        None,
    ),
    (
        "vf_16_steal_left_wrong_tracked_idx",
        "vf",
        "verified/btree/node.rs",
        "let res = unsafe { Handle::new_edge(self.right_child, 1 + track_right_edge_idx) };",
        "let res = unsafe { Handle::new_edge(self.right_child, track_right_edge_idx) };",
        None,
    ),
    # --- 5 refinement-checker anti-tampering mutants ---
    (
        "rc_01_ascend_height_tamper",
        "rc",
        "verified/btree/node.rs",
        "let h = *self_height_ref + 1;",
        "let h = *self_height_ref;",
        None,
    ),
    (
        "rc_02_pop_internal_level_edge_index_tamper",
        "rc",
        "verified/btree/node.rs",
        "self.node = unsafe { internal_node.edges[0].assume_init_read() };",
        "self.node = unsafe { internal_node.edges[1].assume_init_read() };",
        None,
    ),
    (
        "rc_03_deallocate_drop_tamper",
        "rc",
        "verified/btree/node.rs",
        "                    node.cast(),\n                    if height > 0 {\n                        Layout::new::<InternalNode<K, V>>()\n                    } else {\n                        Layout::new::<LeafNode<K, V>>()\n                    },",
        "                    node.cast(),\n                    if height == 0 {\n                        Layout::new::<InternalNode<K, V>>()\n                    } else {\n                        Layout::new::<LeafNode<K, V>>()\n                    },",
        None,
    ),
    (
        "rc_04_helper_body_tamper",
        "rc",
        "verified/btree/node.rs",
        "let ret = unsafe { slice_remove({ slice }, idx) };",
        "let ret = unsafe { slice_remove({ slice }, 0) };",
        None,
    ),
    (
        "rc_05_range_loop_helper_tamper",
        "rc",
        "verified/btree/node.rs",
        "unsafe { self.correct_edge_parent_link/*@::<'a, K, V, 'static>@*/(i); }",
        "unsafe { self.correct_edge_parent_link/*@::<'a, K, V, 'static>@*/(0); }",
        0,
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
    work = tempfile.mkdtemp(prefix=f"ch4_neg_{mid}_")
    try:
        shutil.copytree(os.path.join(pos_dir, "original"), os.path.join(work, "original"))
        shutil.copytree(os.path.join(pos_dir, "verified"), os.path.join(work, "verified"))
        out_dir = os.path.join(work, "out")
        os.makedirs(out_dir)

        if old is not None:
            target = os.path.join(work, rel_file)
            apply_mutation(target, old, new, occ)

        rustc_args = (
            f"--edition=2024 --crate-type=lib --crate-name=vrs_btree_node --out-dir {out_dir} "
            f"-C debug-assertions=on -A warnings"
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

        if old is None:
            # Baseline: the unmutated proof must pass with exactly this command.
            return (mid, proc.returncode == 0, combined[-600:] if proc.returncode != 0 else "passes unmutated")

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
            last_lines = [l.strip() for l in combined.splitlines() if l.strip()][-3:]
            return (mid, True, " | ".join(last_lines))
    finally:
        shutil.rmtree(work, ignore_errors=True)

# Baselines: without a mutation, both commands must succeed. A mutant's rejection is then
# caused by its mutation and not by an unrelated error in the proof or the toolchain.
for mode in ("vf", "rc"):
    mid, ok, detail = run_mutant((f"baseline_{mode}", mode, None, None, None, None))
    print(f"  [{'OK' if ok else 'FAILED'}] {mid}: {detail}", flush=True)
    if not ok:
        print("\nERROR: the unmutated proof does not pass; the negative suite cannot be evaluated.", file=sys.stderr)
        sys.exit(1)

workers = min(4, max(1, os.cpu_count() or 2))
print(f"Running {len(MUTANTS)} negative mutants with {workers} parallel workers...", flush=True)
failures = []
with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
    for mid, ok, detail in ex.map(run_mutant, MUTANTS):
        status = "REJECTED (expected)" if ok else "FAILED"
        print(f"  [{status}] {mid}: {detail}", flush=True)
        if not ok:
            failures.append((mid, detail))

if failures:
    print(f"\nERROR: {len(failures)}/{len(MUTANTS)} negative tests did not behave as expected!", file=sys.stderr)
    sys.exit(1)

print(f"\nNegative suite PASSED: all {len(MUTANTS)}/{len(MUTANTS)} mutants rejected as expected (16 VeriFast: 11 memory-safety + 5 invariant; 5 refinement-checker anti-tampering).")
PY
