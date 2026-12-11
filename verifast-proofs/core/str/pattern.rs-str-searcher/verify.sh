#!/bin/bash
set -euo pipefail
if [ "$#" -ne 2 ]; then
    printf 'usage: bash verify.sh TOOL_BUILD OUTPUT_DIRECTORY\n' >&2
    exit 2
fi
exec python3 "$(dirname "$0")/scripts/verify_integrated.py" --tool-build "$1" --out "$2"
