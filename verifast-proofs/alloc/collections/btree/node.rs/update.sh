#!/usr/bin/env bash
set -euo pipefail

if ! git diff --quiet .; then
  echo "Working directory not clean. Please stash your changes and try again"
  exit 1
else
  for f in node.rs borrow.rs; do
    UPSTREAM="../../../../../library/alloc/src/collections/btree/$f"
    git merge-file --diff3 "verified/btree/$f" "original/btree/$f" "$UPSTREAM"
    cp "$UPSTREAM" "original/btree/$f"
  done
fi
