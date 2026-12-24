#!/bin/sh
set -eu
proof_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
repo_dir=$(CDPATH= cd -- "$proof_dir/../../../.." && pwd)
if test -n "${ATOMIC_VERIFAST:-}"; then
    : "${ATOMIC_REFINEMENT:?set all three explicit tool paths}"
    : "${ATOMIC_RUSTC:?set all three explicit tool paths}"
else
    cache=${ATOMIC_TOOL_CACHE:-"${RUNNER_TEMP:-$repo_dir/work}/atomic-verifast-26.10"}
    sh "$proof_dir/build-linux-tools.sh" "$cache"
    ATOMIC_VERIFAST="$cache/verifast-26.10/bin/verifast-atomic"
    ATOMIC_REFINEMENT="$cache/verifast-26.10/bin/refinement-checker-atomic"
    ATOMIC_RUSTC="$cache/verifast-26.10/bin/rustc-atomic"
    export LD_LIBRARY_PATH="/tmp/vfdeps-adf88dc/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
fi
sh "$proof_dir/run_checks.sh" "$ATOMIC_VERIFAST" "$ATOMIC_REFINEMENT" "$ATOMIC_RUSTC" \
    "$repo_dir/library/core/src/sync/atomic.rs"
