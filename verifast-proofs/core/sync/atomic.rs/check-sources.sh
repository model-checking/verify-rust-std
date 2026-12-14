#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=../../../../library/core/src
for path in lib.rs sync/atomic.rs sync/atomic_load_volatile.md sync/atomic_store_volatile.md intrinsics/mod.rs; do
    snapshot=original/${path#sync/}
    if ! cmp "$snapshot" "$src/$path"; then
        echo "::error title=VeriFast source snapshot is out of date::Run verifast-proofs/core/sync/atomic.rs/update.sh and review the proof annotations." >&2
        exit 1
    fi
done
