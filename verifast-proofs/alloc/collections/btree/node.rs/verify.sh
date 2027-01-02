set -e

export VFVERSION=26.10

# This proof needs VeriFast changes that are not yet in a released VeriFast (see README.md), so it is not yet called from
# check-verifast-proofs.sh. Put the `bin` directory of the VeriFast named in README.md on the PATH.
#
# On a host other than aarch64, run with
#   VFTARGET=aarch64-unknown-linux-gnu bash verify.sh
# after `rustup target add aarch64-unknown-linux-gnu` for the toolchain of that VeriFast.

cd "$(dirname "$0")"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }

LIB=../../../../../library/alloc/src/collections/btree
diff original/btree/node.rs $LIB/node.rs || stop "original/btree/node.rs differs from library/alloc/src/collections/btree/node.rs."
# mem.rs has one change, which VeriFast needs: `intrinsics::abort_immediate()` is `intrinsics::abort()` (README.md).
sed 's|intrinsics::abort() // PREP: abort_immediate|intrinsics::abort_immediate()|' original/btree/mem.rs | diff - $LIB/mem.rs \
  || stop "original/btree/mem.rs differs from library/alloc/src/collections/btree/mem.rs by more than the one known line."
echo "ok: original/btree/node.rs is the library's file, and mem.rs differs only in the known line"

for DEBUG in on off; do
  RUSTC_ARGS="--edition 2024 -C debug-assertions=$DEBUG${VFTARGET:+ --target $VFTARGET}"
  OUT=$TMP/verifast-$DEBUG

  verifast -verbose 1 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_dead_code -track_ref_mut verified/lib.rs > "$OUT" 2>&1 \
    || { tail -n 20 "$OUT"; stop "VeriFast refuses the proof (debug assertions $DEBUG)."; }
  grep '^0 errors found' "$OUT" || stop "VeriFast did not report 0 errors (debug assertions $DEBUG)."

  # -skip_specless_fns skips a function without a contract. So each of the 30 functions has to be among the functions that
  # VeriFast says it verifies (`push` twice: for leaves and for inner nodes).
  N=0
  while IFS= read -r FN; do
    grep -qE "Verifying function 'btree::node::(.*::)?$FN'\$" "$OUT" || stop "Not verified (debug assertions $DEBUG): $FN"
    N=$((N + 1))
  done <<'EOF'
LeafNode::<K, V>::new
as_internal_mut
len
ascend
first_edge
last_edge
first_kv
last_kv
as_leaf_mut
into_leaf_mut
as_leaf_dying
push
left_edge
right_edge
left_kv
right_kv
descend
key_mut
into_val_mut
into_kv_mut
kv_mut
new_internal
do_merge
merge_tracking_child_edge
steal_left
steal_right
bulk_steal_left
bulk_steal_right
pop_internal_level
into_kv_valmut
EOF
  [ "$N" = 30 ] || stop "The list of functions has $N names instead of 30."
  [ "$(grep -cE "Verifying function 'btree::node::(.*::)?push'\$" "$OUT")" = 2 ] || stop "push is not verified for both leaves and inner nodes."
  echo "ok: the 30 functions are verified (debug assertions $DEBUG)"

  refinement-checker --rustc-args "$RUSTC_ARGS" --ignore-directives original/lib.rs with-directives/lib.rs > "$TMP/rc1" 2>&1 \
    || { tail -n 20 "$TMP/rc1"; stop "with-directives/ does not refine original/ (debug assertions $DEBUG)."; }
  grep '^No refinement errors found' "$TMP/rc1" || stop "Step 1: the refinement checker did not report success (debug assertions $DEBUG)."
  refinement-checker --rustc-args "$RUSTC_ARGS" with-directives/lib.rs verified/lib.rs > "$TMP/rc2" 2>&1 \
    || { tail -n 20 "$TMP/rc2"; stop "verified/ does not refine with-directives/ (debug assertions $DEBUG)."; }
  grep '^No refinement errors found' "$TMP/rc2" || stop "Step 2: the refinement checker did not report success (debug assertions $DEBUG)."
done

if grep -rnE '(^|[^_[:alnum:]])assume\(|assume_correct' verified; then stop "An assume statement or an assumed function."; fi
echo "ok: no assume statement and no assumed function body"
echo "ALL CHECKS PASSED"
