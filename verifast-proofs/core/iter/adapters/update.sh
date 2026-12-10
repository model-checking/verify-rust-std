#!/usr/bin/env bash
set -e -x

if ! git diff --quiet .; then
  echo "Working directory not clean. Please stash changes and try again"
  false
else
  UPSTREAM_DIR=../../../../library/core/src/iter/adapters
  for f in array_chunks.rs cloned.rs copied.rs enumerate.rs filter.rs filter_map.rs fuse.rs map.rs map_windows.rs skip.rs step_by.rs take.rs zip.rs; do
    git merge-file --diff3 "verified/iter/adapters/$f" "original/iter/adapters/$f" "$UPSTREAM_DIR/$f"
    cp "$UPSTREAM_DIR/$f" "original/iter/adapters/$f"
  done
fi
