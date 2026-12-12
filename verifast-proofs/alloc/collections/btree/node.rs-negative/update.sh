#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C

neg_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)

if ! git -C "$neg_dir" diff --quiet HEAD -- . || ! git -C "$neg_dir" diff --cached --quiet HEAD -- .; then
    printf 'Reconcile local changes in %s before updating.\n' "$neg_dir" >&2
    exit 1
fi

bash "$neg_dir/verify.sh" --check-patches
