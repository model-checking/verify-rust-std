#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

if ! git diff --quiet HEAD -- original; then
    echo "Preserve tracked local edits under original/ before updating." >&2
    exit 1
fi

src=../../../../library/core/src
for path in lib.rs sync/atomic.rs sync/atomic_load_volatile.md sync/atomic_store_volatile.md intrinsics/mod.rs; do
    dest="original/${path#sync/}"
    mkdir -p "$(dirname "$dest")"
    cp "$src/$path" "$dest"
done

bash check-sources.sh
