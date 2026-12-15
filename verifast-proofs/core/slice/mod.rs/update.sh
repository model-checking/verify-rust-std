#!/usr/bin/env bash
set -euo pipefail

if ! git diff --quiet .; then
  echo "Working directory not clean. Please stash your changes and try again"
  exit 1
else
  for f in mod.rs raw.rs rotate.rs; do
    UPSTREAM="../../../../library/core/src/slice/$f"
    git merge-file --diff3 "verified/slice/$f" "original/slice/$f" "$UPSTREAM"
    cp "$UPSTREAM" "original/slice/$f"
  done
fi
