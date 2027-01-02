#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
upstream=../../../../library/core/src/slice
if ! git diff --quiet -- . || ! git diff --cached --quiet -- .; then
    echo "Stash or finish local proof edits before updating the snapshots." >&2
    exit 1
fi
TMPDIR_VF=$(mktemp -d)
trap 'rm -rf "$TMPDIR_VF"' EXIT
mkdir "$TMPDIR_VF/iter"
# Prepare both merges before replacing any snapshot.
for f in iter.rs iter/macros.rs; do
    git merge-file -p --diff3 "verified/slice/$f" "original/slice/$f" "$upstream/$f" >"$TMPDIR_VF/$f"
done
for f in iter.rs iter/macros.rs; do
    cp "$TMPDIR_VF/$f" "verified/slice/$f"
    cp "$upstream/$f" "original/slice/$f"
done
