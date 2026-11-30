#!/bin/sh
# Reject changes to the implementation or the safety text used by the model.
set -eu
proof_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
target=${1:-"$proof_dir/full/source/atomic.rs"}
mkdir -p "$proof_dir/check-logs"
cmp "$target" "$proof_dir/full/source/atomic.rs"
test "$(grep -Ec '^[[:space:]]*#\[rustc_diagnostic_item = ' "$target")" = 4
sed '/^[[:space:]]*#\[rustc_diagnostic_item = /d' "$target" > "$proof_dir/check-logs/normalized-source.rs"
cmp "$proof_dir/check-logs/normalized-source.rs" "$proof_dir/full/base/atomic.rs"
rm "$proof_dir/check-logs/normalized-source.rs"
for document in atomic_load_volatile.md atomic_store_volatile.md; do
    cmp "$proof_dir/full/source/$document" "$proof_dir/full/base/$document"
    cmp "$proof_dir/full/source/$document" "$proof_dir/full/verified/$document"
done
if test "$#" -gt 0; then
    sync_dir=$(CDPATH= cd -- "$(dirname -- "$target")" && pwd)
    for document in atomic_load_volatile.md atomic_store_volatile.md; do
        cmp "$sync_dir/$document" "$proof_dir/full/source/$document"
    done
    cmp "$sync_dir/../intrinsics/mod.rs" "$proof_dir/full/source/safety/intrinsics.rs"
    cmp "$sync_dir/../ptr/mod.rs" "$proof_dir/full/source/safety/pointer.rs"
fi
echo 'Implementation and safety-source guards passed.'
