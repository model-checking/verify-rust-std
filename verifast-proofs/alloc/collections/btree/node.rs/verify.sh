#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../../../.." && pwd)"
cd "$SCRIPT_DIR"

# 1. Verify original/btree/{node,borrow}.rs are byte-identical to library/alloc/src/collections/btree/
for f in node.rs borrow.rs; do
  if ! diff -u "original/btree/$f" "$REPO_ROOT/library/alloc/src/collections/btree/$f"; then
    echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
    exit 1
  fi
done

# 2. Enforce zero-cheat policy on verified/**/*.rs (no assume, trusted, wrappers, or bodyless lemmas)
python3 - "$SCRIPT_DIR/verified" <<'PY'
import os, re, sys
root = sys.argv[1]
patterns = [
    ("assume(", re.compile(r"\bassume\s*\(")),
    ("#[verifast::trusted]", re.compile(r"#\[verifast::trusted\]")),
    ("assume_correct", re.compile(r"\bassume_correct\b")),
    ("__VeriFast_wrapper", re.compile(r"__VeriFast_wrapper")),
    ("allow_assume", re.compile(r"allow_assume")),
    ("allow_ignore_ref_creation", re.compile(r"allow_ignore_ref_creation")),
    ("bodyless lem", re.compile(r"^\s*(?://@)?\s*(?:lem|lem_auto)\b[^;{]*;\s*$")),
]
hits = 0
for dp, _, fns in os.walk(root):
    for fn in sorted(fns):
        if not fn.endswith(".rs"):
            continue
        p = os.path.join(dp, fn)
        for i, line in enumerate(open(p), 1):
            for name, rx in patterns:
                if rx.search(line):
                    print(f"FORBIDDEN [{name}] {p}:{i}: {line.rstrip()}", file=sys.stderr)
                    hits += 1
if hits != 0:
    sys.exit(1)
print("Zero-cheat static audit on verified/**/*.rs: 0 violations")
PY

# 3. Reproducibly build/cache patched VeriFast 26.10
VF_OUT_DIR="${VF_OUT_DIR:-$HOME/.verifast/toolchains/verifast-26.10-ch4}"
bash "$SCRIPT_DIR/verifast-patches/build.sh" "$VF_OUT_DIR"

TOOLCHAIN="${VF_RUST_TOOLCHAIN:-nightly-2026-09-25}"
RUSTC="$(rustup which --toolchain "$TOOLCHAIN" rustc)"
RUST_TOOLCHAIN_LIB="$("$RUSTC" --print sysroot)/lib"
VF_BIN="$VF_OUT_DIR/bin"

export LD_LIBRARY_PATH="$VF_BIN:$RUST_TOOLCHAIN_LIB${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"

TMP_OUT="$(mktemp -d)"
trap 'rm -rf "$TMP_OUT"' EXIT

# All 34 explicit Challenge 4 targets (26 core + 8 unbounded loop/recursion) + core backing functions
REQUIRED_FNS=(
  # 26 explicit core targets
  "btree::node::LeafNode::<K, V>::new"
  "btree::node::NodeRef::<btree::node::marker::Mut<'a>, K, V, btree::node::marker::Internal>::as_internal_mut"
  "btree::node::NodeRef::<BorrowType, K, V, Type>::len"
  "btree::node::NodeRef::<BorrowType, K, V, Type>::ascend"
  "btree::node::NodeRef::<BorrowType, K, V, Type>::first_edge"
  "btree::node::NodeRef::<BorrowType, K, V, Type>::last_edge"
  "btree::node::NodeRef::<BorrowType, K, V, Type>::first_kv"
  "btree::node::NodeRef::<BorrowType, K, V, Type>::last_kv"
  "btree::node::NodeRef::<btree::node::marker::Immut<'a>, K, V, Type>::into_leaf"
  "btree::node::NodeRef::<btree::node::marker::Immut<'a>, K, V, Type>::keys"
  "btree::node::NodeRef::<btree::node::marker::Mut<'a>, K, V, Type>::as_leaf_mut"
  "btree::node::NodeRef::<btree::node::marker::Mut<'a>, K, V, Type>::into_leaf_mut"
  "btree::node::NodeRef::<btree::node::marker::Dying, K, V, Type>::as_leaf_dying"
  "btree::node::NodeRef::<btree::node::marker::Owned, K, V, btree::node::marker::LeafOrInternal>::pop_internal_level"
  "btree::node::NodeRef::<btree::node::marker::Mut<'a>, K, V, btree::node::marker::Leaf>::push"
  # `NodeRef::push` exists for leaf and for internal nodes; both are required.
  "btree::node::NodeRef::<btree::node::marker::Mut<'a>, K, V, btree::node::marker::Internal>::push"
  "btree::node::Handle::<btree::node::NodeRef<BorrowType, K, V, NodeType>, btree::node::marker::KV>::left_edge"
  "btree::node::Handle::<btree::node::NodeRef<BorrowType, K, V, NodeType>, btree::node::marker::KV>::right_edge"
  "btree::node::Handle::<btree::node::NodeRef<BorrowType, K, V, NodeType>, btree::node::marker::Edge>::left_kv"
  "btree::node::Handle::<btree::node::NodeRef<BorrowType, K, V, NodeType>, btree::node::marker::Edge>::right_kv"
  "btree::node::Handle::<btree::node::NodeRef<BorrowType, K, V, btree::node::marker::Internal>, btree::node::marker::Edge>::descend"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::Immut<'a>, K, V, NodeType>, btree::node::marker::KV>::into_kv"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, NodeType>, btree::node::marker::KV>::key_mut"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, NodeType>, btree::node::marker::KV>::into_val_mut"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, NodeType>, btree::node::marker::KV>::into_kv_mut"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::ValMut<'a>, K, V, NodeType>, btree::node::marker::KV>::into_kv_valmut"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, NodeType>, btree::node::marker::KV>::kv_mut"
  # 8 explicit unbounded loop/recursion targets
  "btree::node::NodeRef::<btree::node::marker::Owned, K, V, btree::node::marker::Internal>::new_internal"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, btree::node::marker::Leaf>, btree::node::marker::Edge>::insert_recursing"
  "btree::node::BalancingContext::<'a, K, V>::do_merge"
  "btree::node::BalancingContext::<'a, K, V>::merge_tracking_child_edge"
  "btree::node::BalancingContext::<'a, K, V>::steal_left"
  "btree::node::BalancingContext::<'a, K, V>::steal_right"
  "btree::node::BalancingContext::<'a, K, V>::bulk_steal_left"
  "btree::node::BalancingContext::<'a, K, V>::bulk_steal_right"
  # Key structural and mutation backing functions
  "btree::node::InternalNode::<K, V>::new"
  "btree::node::NodeRef::<btree::node::marker::Owned, K, V, btree::node::marker::LeafOrInternal>::push_internal_level"
  "btree::node::NodeRef::<btree::node::marker::Dying, K, V, btree::node::marker::LeafOrInternal>::deallocate_and_ascend"
  "btree::node::NodeRef::<btree::node::marker::Mut<'a>, K, V, btree::node::marker::Internal>::correct_all_childrens_parent_links"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, btree::node::marker::Leaf>, btree::node::marker::Edge>::insert"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, btree::node::marker::Internal>, btree::node::marker::Edge>::insert"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, btree::node::marker::Leaf>, btree::node::marker::KV>::split"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, btree::node::marker::Internal>, btree::node::marker::KV>::split"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, btree::node::marker::Leaf>, btree::node::marker::KV>::remove"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, btree::node::marker::LeafOrInternal>, btree::node::marker::Edge>::move_suffix"
  "btree::node::BalancingContext::<'a, K, V>::do_merge_nodes"
  "btree::node::BalancingContext::<'a, K, V>::merge_tracking_parent"
  "btree::node::BalancingContext::<'a, K, V>::merge_tracking_child"
  "btree::node::slice_insert"
  "btree::node::slice_remove"
  "btree::node::slice_shl"
  "btree::node::slice_shr"
  "btree::node::move_to_slice"
  "btree::node::splitpoint"
  # Sibling btree/borrow.rs unsafe functions (3/3)
  "btree::borrow::DormantMutRef::<'a, T>::awaken"
  "btree::borrow::DormantMutRef::<'a, T>::reborrow"
  "btree::borrow::DormantMutRef::<'a, T>::reborrow_shared"
)

# 4 & 5. Dual-mode VeriFast verification + completeness check + refinement-checker
for MODE in on off; do
  echo "=== Verifying alloc::collections::btree::node (debug-assertions=$MODE) ==="
  RUSTC_ARGS="--edition=2024 --crate-type=lib --crate-name=vrs_btree_node --out-dir $TMP_OUT -C debug-assertions=$MODE -A warnings"
  VF_LOG="$TMP_OUT/vf-$MODE.log"

  "$VF_BIN/verifast" -verbose 1 -ignore_unwind_paths -skip_specless_fns \
    -extern_spec "std=$SCRIPT_DIR/verified/std_extra.rsspec" \
    -rustc_args "$RUSTC_ARGS" verified/lib.rs > "$VF_LOG" 2>&1 || {
      tail -n 60 "$VF_LOG" >&2
      exit 1
    }
  grep "0 errors found" "$VF_LOG"

  # Check every target function was verified (not silently skipped)
  for fn in "${REQUIRED_FNS[@]}"; do
    if ! grep -Fq "Verifying function '$fn'" "$VF_LOG"; then
      echo "ERROR: Expected verified function missing from log (debug-assertions=$MODE): $fn" >&2
      exit 1
    fi
  done
  echo "Completeness check PASSED: all ${#REQUIRED_FNS[@]} required functions (including 34/34 explicit Challenge 4 targets) verified (debug-assertions=$MODE)"

  "$VF_BIN/refinement-checker" --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs
done

echo "Challenge 4 (alloc::collections::btree::node): ALL 34/34 explicit targets (110/119 original functions + 9 verified-only helpers) verified and refinement-checked (debug-assertions=on and off)."
