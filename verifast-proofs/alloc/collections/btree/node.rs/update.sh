#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"

if ! git diff --quiet HEAD -- original verified; then
    printf 'Reconcile local changes in original/ and verified/ before updating.\n' >&2
    exit 1
fi

upstream=../../../../../library/alloc/src/collections/btree
for source in node.rs borrow.rs mem.rs; do
    git merge-file --diff3 "verified/$source" "original/$source" "$upstream/$source"
    cp "$upstream/$source" "original/$source"
done
