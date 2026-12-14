#!/usr/bin/env bash
# Materialize the strict-only proof source; do not invoke a verifier.
set -euo pipefail

suite=$(cd -- "$(dirname -- "$0")" && pwd)
if [[ $# != 1 ]]; then
    printf 'Usage: %s NEW_DIRECTORY | --check\n' "$0" >&2
    exit 2
fi
if [[ $1 == --check ]]; then
    stage=$(mktemp -d)
    trap 'rm -rf -- "$stage"' EXIT
else
    mkdir -- "$1"
    stage=$(cd -- "$1" && pwd)
fi

cp -R -- "$suite/original" "$stage/original"
cp -R -- "$stage/original" "$stage/with-directives"
cp -R -- "$suite/with-directives/." "$stage/with-directives/"
cp -R -- "$stage/with-directives" "$stage/verified"
cp -R -- "$suite/verified/." "$stage/verified/"
cp -- "$suite/alloc-intrinsics.rsspec" "$stage/"
(cd -- "$stage" && sha256sum --check --quiet "$suite/STRICT_STAGE.sha256")
echo "Strict proof source byte checks passed; no solver invoked"
